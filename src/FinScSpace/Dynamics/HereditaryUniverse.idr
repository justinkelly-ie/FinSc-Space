module FinScSpace.Dynamics.HereditaryUniverse

import Control.App
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.HereditaryMSet
import FinScBox.Lenses
import FinScBox.BlackRedZoom
import FinScSpace.Dynamics.Evolution
import FinScSpace.Dynamics.ClosedUniverse

%default total

--------------------------------------------------------------------------------
-- 1. DISJOINT STRUCTURAL SHAPES INSIDE ONE `Configuration` (`PureMultiset`)
--    Five mutually disjoint structural shapes with ZERO synthetic integer tags:
--      1. Active D-Dim Vertex       : positive scalar axis atoms `{ [] : i }` (`isSiteKey`)
--      2. Active Directed Edge      : `{ wrapBox posA : +1, wrapBox posB : -1 }` (`mkEdgeKey`)
--      3. Causal Load Dipole        : `wrapBox (wrapBox loadM)` (`mkLoadKey`)
--      4. Throttle Balance Dipole   : `wrapBox { thrM : -1 }` (`mkThrottleKey`)
--      5. Localized Sub-Config      : `{ wrapBox pos : +1, { pay : -2 } : +2 }` (`mkLocalizedKey`)
--------------------------------------------------------------------------------

||| Pure signed wrapped channel key `wrapBox { m : w }` inside `Configuration`.
public export
mkSignedWrapKey : BoxInt -> Configuration -> Configuration
mkSignedWrapKey w m = wrapBox (singletonHMSet m w)

public export
unpackSignedWrapEntry : Configuration -> Maybe (Configuration, BoxInt)
unpackSignedWrapEntry entry = do
  inner  <- extractWrapBox entry
  (m, w) <- extractHMSetSingleton inner
  if m == emptyHMSet then Nothing else Just (m, w)

||| Decoder for pure signed wrapped keys `mkSignedWrapKey w m`.
public export
unpackSignedWrapKey : BoxInt -> Configuration -> Maybe Configuration
unpackSignedWrapKey expectedW entry = do
  (m, w) <- unpackSignedWrapEntry entry
  if w == expectedW then Just m else Nothing

||| Pure causal interaction-load (`w = +1`) and pacing-throttle (`w = -1`) keys and decoders.
public export
mkLoadKey, mkThrottleKey : Configuration -> Configuration
mkLoadKey     = mkSignedWrapKey (MkBoxInt 1)
mkThrottleKey = mkSignedWrapKey (MkBoxInt (-1))

public export
unpackLoadKey, unpackThrottleKey : Configuration -> Maybe Configuration
unpackLoadKey     = unpackSignedWrapKey (MkBoxInt 1)
unpackThrottleKey = unpackSignedWrapKey (MkBoxInt (-1))

||| Pure localized sub-configuration key `{ wrapBox pos : +1, { payload : -2 } : +2 }` over any `Configuration` site `pos`.
public export
mkLocalizedKey : (pos, payload : Configuration) -> Configuration
mkLocalizedKey pos payload =
  wrapBox (wrapBox pos) <+> scaleM 2 (wrapBox (singletonHMSet payload (MkBoxInt (-2))))

||| Decoder for pure localized sub-configuration keys `mkLocalizedKey` in O(1) outer dispatch.
public export
unpackLocalizedKey : Configuration -> Maybe (Configuration, Configuration)
unpackLocalizedKey = extractSignedPair (MkBoxInt 1) (MkBoxInt 2) (MkBoxInt 1) (MkBoxInt (-2))

||| Extracts and superposes localized sub-configuration payloads at native site key `targetPos : Configuration`
||| (respecting multiplicity weights `w` so opposing entries obey `[] = +[] - []`).
public export
lookupLocalizedAt : (targetPos : Configuration) -> Configuration -> Configuration
lookupLocalizedAt targetPos (MkHMSet b) =
  foldMapBox {m = Configuration}
    (\entry, w =>
       case unpackLocalizedKey entry of
         Just (posM, pay) => if posM == targetPos then scaleM w pay else emptyHMSet
         Nothing          => emptyHMSet)
    b

--------------------------------------------------------------------------------
-- 2. ZERO-TAG ZERO-COPY HEREDITARY ROOT CODEC (`EvolutionState <-> Configuration`)
--------------------------------------------------------------------------------

public export
addBalancedUnitDipole : (posK, negK : Configuration) -> Box BoxInt Configuration -> Box BoxInt Configuration
addBalancedUnitDipole posK negK acc =
  let MkHMSet d = balancedDipoleHMSet posK negK
  in acc <+> d

public export
hasBalancedPartner : (oppK : Configuration) -> (mult : BoxInt) -> Box BoxInt Configuration -> Bool
hasBalancedPartner oppK mult rootBox =
  let expOpp = negWeight mult
  in not (boxIsZero expOpp) && lookupBox oppK rootBox == expOpp

||| Packs diagonal sites (`a == b -> a`) and off-diagonal edges (`mkEdgeKey a b`),
||| optionally keeping only upper-triangle `a < b` when packing symmetric load/throttle channels.
public export
packNestedEntries :
  (symOnly : Bool) ->
  Box (Box BoxInt PureMultiset) PureMultiset ->
  Box BoxInt Configuration
packNestedEntries symOnly =
  foldNestedBox
    (\a, b, w, acc =>
       if a == b then setBox a w acc
       else if not symOnly || a < b then setBox (mkEdgeKey a b) w acc
       else acc)
    BoxLeaf

||| Packs active polarity sites (`a == b -> a`) and balanced directed-edge pairs (`mkEdgeKey a b : +w`, `mkEdgeKey b a : -w`).
public export
packPolarityBox :
  Box BoxInt Configuration ->
  Box (Box BoxInt PureMultiset) PureMultiset ->
  Box BoxInt Configuration
packPolarityBox initBox pol = initBox <+> packNestedEntries False pol

public export
packSymBoxToHMSet : Box (Box BoxInt PureMultiset) PureMultiset -> Configuration
packSymBoxToHMSet = MkHMSet . packNestedEntries True

public export
unpackHMSetToSymBox : Configuration -> Box (Box BoxInt PureMultiset) PureMultiset
unpackHMSetToSymBox (MkHMSet b) =
  foldBox
    (\entry, mult, acc =>
       if isSiteKey entry
         then setNestedBox entry entry mult acc
         else case unpackEdgeKey entry of
                Just (a, b) => addAtSymEdge a b mult acc
                Nothing     => acc)
    BoxLeaf
    b

public export
packSymDipole :
  (Configuration -> Configuration) ->
  Box (Box BoxInt PureMultiset) PureMultiset ->
  Box BoxInt Configuration ->
  Box BoxInt Configuration
packSymDipole mkKey nestedM acc =
  let m = packSymBoxToHMSet nestedM
  in if m == emptyHMSet
       then acc
       else addBalancedUnitDipole (mkKey m) (mkKey (-m)) acc

public export
hasSignedUnitPartner : (oppK : Configuration) -> (mult : BoxInt) -> Box BoxInt Configuration -> Bool
hasSignedUnitPartner oppK mult rootBox =
  (mult == MkBoxInt 1 || mult == MkBoxInt (-1)) &&
  hasBalancedPartner oppK mult rootBox

||| Packs `EvolutionState PureMultiset` cleanly into ONE zero-sum `Configuration` root
||| with ZERO synthetic tags and `O(1)` zero-copy sealing for load and throttle dipoles.
public export
packEvolutionStateToRoot : Box BoxInt Configuration -> EvolutionState PureMultiset -> Configuration
packEvolutionStateToRoot keptBox st =
  let bAct = packPolarityBox keptBox (polarityBox st)
      bLd  = packSymDipole mkLoadKey (loadBox st) bAct
      bThr = packSymDipole mkThrottleKey (throttleBox st) bLd
  in MkHMSet bThr

||| Direct single-pass decoder from `root : Configuration` to `(keptNonField, EvolutionState PureMultiset)`
||| updating only the single target channel per entry (zero per-entry `EvolutionState` / `unionBox` overhead).
public export
unpackRootToEvolutionState : Configuration -> (Box BoxInt Configuration, EvolutionState PureMultiset)
unpackRootToEvolutionState (MkHMSet rootBox) =
  let (kept, pol, ld, thr) =
        foldBox (\entry, mult, (kAcc, pAcc, lAcc, tAcc) =>
                   if isSiteKey entry
                     then (kAcc, addAtNestedBox entry entry mult pAcc, lAcc, tAcc)
                     else case unpackEdgeKey entry of
                            Just (a, b) =>
                              if compare a b == LT
                                then (kAcc, addAtAntisymEdge a b mult pAcc, lAcc, tAcc)
                                else (kAcc, pAcc, lAcc, tAcc)
                            Nothing =>
                              case unpackSignedWrapEntry entry of
                                Just (symM, MkBoxInt 1) =>
                                  (kAcc, pAcc, if mult == MkBoxInt 1 then lAcc <+> unpackHMSetToSymBox symM else lAcc, tAcc)
                                Just (symM, MkBoxInt (-1)) =>
                                  (kAcc, pAcc, lAcc, if mult == MkBoxInt 1 then tAcc <+> unpackHMSetToSymBox symM else tAcc)
                                _ =>
                                  (addAtKeyBox entry mult kAcc, pAcc, lAcc, tAcc))
                (BoxLeaf, BoxLeaf, BoxLeaf, BoxLeaf)
                rootBox
  in (kept, mkEvolutionState pol ld thr)

||| Verifies explicitly that every active edge pair, load dipole, and throttle dipole
||| inside `root` appears with its canonical opposing partner.
public export
verifyRootBalancedDipoles : Configuration -> Bool
verifyRootBalancedDipoles (MkHMSet rootBox) =
  allBox (\entry, mult =>
            isSiteKey entry ||
            case unpackEdgeKey entry of
              Just (a, b) => hasBalancedPartner (mkEdgeKey b a) mult rootBox
              Nothing =>
                case unpackLoadKey entry of
                  Just loadM => hasSignedUnitPartner (mkLoadKey (-loadM)) mult rootBox
                  Nothing =>
                    case unpackThrottleKey entry of
                      Just thrM => hasSignedUnitPartner (mkThrottleKey (-thrM)) mult rootBox
                      Nothing   => True)
         rootBox

||| Model B multi-sweep closed dispatcher unpacking `root` once, running `steps` sweeps, and repacking once.
public export
stepHereditaryStepsWithRoot : (minDim, steps : Nat) -> DynamicsParams -> Configuration -> Configuration
stepHereditaryStepsWithRoot _      Z     _      root = root
stepHereditaryStepsWithRoot minDim steps params root =
  let (kept, st0) = unpackRootToEvolutionState root
      stF         = stepDynamicsStepsWith (pureMSetBasis minDim) steps params st0
  in packEvolutionStateToRoot kept stF

public export
checkTagFreePackUnpackRoundTrip : Bool
checkTagFreePackUnpackRoundTrip =
  let actDp = seedBoundDipole (pureMSetBasis 3) [2, 1, 3] [2, 1, 4] 3
      p0    = mkPureCoord [0, 0, 0]
      p1    = mkPureCoord [1, 0, 1]
      edgeF = setAntisymEdge p1 p0 (MkBoxInt 5) BoxLeaf
      loadB = diagEmbedNested (singletonBox p0 (MkBoxInt 16)) <+> setSymEdge p1 p0 (MkBoxInt 25) BoxLeaf
      thrB  = setSymEdge p0 p1 (MkBoxInt 11) BoxLeaf <+>
              setSymEdge p0 (mkPureCoord [0, 1, 1]) (MkBoxInt (-23)) BoxLeaf
      st0   = mkEvolutionState (polarityBox actDp <+> edgeF) loadB thrB
      root0 = packEvolutionStateToRoot BoxLeaf st0
      st1   = snd (unpackRootToEvolutionState root0)
  in (sumHMSet root0 == 0) &&
     verifyRootBalancedDipoles root0 &&
     isSymNested (loadBox st1) &&
     (treeSizeNonZero (activeAxisAtomsOf (pureMSetBasis 2) (polarityBox st1)) == 3) &&
     (treeSizeNonZero (activeUnitAxesOf (pureMSetBasis 2) (polarityBox st1)) == 6) &&
     (polarityBox st1 == polarityBox st0) &&
     (loadBox st1 == loadBox st0) &&
     (throttleBox st1 == throttleBox st0)

--------------------------------------------------------------------------------
-- 3. MODEL B: CLOSED OPAQUE 0D `Configuration` COMPUTE (`ClosedBox () Configuration`)
--------------------------------------------------------------------------------

||| Boots Model B cleanly from the 0D vacuum root `[]`.
export
bootHereditary0D : App1 e (ClosedBox () Configuration)
bootHereditary0D = bootClosedWith () emptyHMSet

||| Splits a balanced `+1` and `-1` subsystem pair carrying `payload` at native `Configuration` sites `posA` and `posB`.
export
splitHereditaryFromVacuum :
  (posA, posB : Configuration) ->
  (payload    : Configuration) ->
  (1 u        : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
splitHereditaryFromVacuum posA posB payload =
  let delta = balancedDipoleHMSet (mkLocalizedKey posA payload) (mkLocalizedKey posB payload)
  in updateClosedWith (\_, root => root <+> delta)

||| Superposes an arbitrary balanced zero-sum `EvolutionState PureMultiset` directly into `root : Configuration`.
export
injectHereditaryState :
  EvolutionState PureMultiset ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
injectHereditaryState delta =
  updateClosedWith (\_, root => root <+> packEvolutionStateToRoot BoxLeaf delta)

||| Evaluates `steps` blind local evolution sweeps directly inside `root : Configuration`.
export
stepHereditaryStepsWith :
  (minDim, steps : Nat) ->
  DynamicsParams ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryStepsWith minDim steps params =
  updateClosedWith (\_, root => stepHereditaryStepsWithRoot minDim steps params root)

||| Blind local evolution step directly inside `root : Configuration` under explicit `DynamicsParams` and `minDim`.
export
stepHereditaryWith :
  (minDim : Nat) ->
  DynamicsParams ->
  (1 u : ClosedBox () Configuration) ->
  App1 e (ClosedBox () Configuration)
stepHereditaryWith minDim = stepHereditaryStepsWith minDim 1

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME QTT 0 DISJOINT-SHAPE & ZERO-SUM THEOREMS
--------------------------------------------------------------------------------

public export
0 prfFiveShapesDisjoint :
  (let sampleDipole = sampleUnitPairMSet
       site = mkPureCoord [-1, 2, -3]
       edge = mkEdgeKey emptyHMSet (wrapBox (axisAtom 2))
       load = mkLoadKey sampleDipole
       thr  = mkThrottleKey sampleDipole
       loc  = mkLocalizedKey (mkPureCoord [-5, 0, 2]) (scalarKeyHMSet 2)
   in isSiteKey site && isNothing (unpackEdgeKey site) && isNothing (unpackLoadKey site) && isNothing (unpackThrottleKey site) && isNothing (unpackLocalizedKey site) &&
      not (isSiteKey edge) && isNothing (unpackLoadKey edge) && isNothing (unpackThrottleKey edge) && isNothing (unpackLocalizedKey edge) &&
      not (isSiteKey load) && isNothing (unpackEdgeKey load) && isNothing (unpackThrottleKey load) && isNothing (unpackLocalizedKey load) &&
      not (isSiteKey thr)  && isNothing (unpackEdgeKey thr)  && isNothing (unpackLoadKey thr)  && isNothing (unpackLocalizedKey thr) &&
      not (isSiteKey loc)  && isNothing (unpackEdgeKey loc)  && isNothing (unpackLoadKey loc)  && isNothing (unpackThrottleKey loc)) = True
prfFiveShapesDisjoint = Refl

public export
0 prfTagFreeActiveVertexZeroSum :
  (let root0 = packEvolutionStateToRoot BoxLeaf (seedBoundDipole (pureMSetBasis 2) [0, 0] [0, 1] 10)
   in sumHMSet root0 == 0) = True
prfTagFreeActiveVertexZeroSum = Refl
