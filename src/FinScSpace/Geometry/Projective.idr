module FinScSpace.Geometry.Projective

import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.HereditaryMSet
import FinScBox.QuadraticExchange
import FinScSpace.Geometry.Affine

%default total

--------------------------------------------------------------------------------
-- 1. STERLING PROJECTIVE `Proportion` & METRIC-POLYMORPHIC SPREADS
--------------------------------------------------------------------------------

||| Exact division-free projective ratio `[num : den]` in `P^1(Q)`.
||| Invalid degenerate expression `[0 : 0]` fails `isValidProportion` recognition.
public export
record Proportion where
  constructor MkProportion
  propNum : BoxInt
  propDen : BoxInt

||| Sterling recognition predicate excluding `[0 : 0]`.
public export
isValidProportion : Proportion -> Bool
isValidProportion p = not (boxIsZero p.propNum && boxIsZero p.propDen)

||| Recognition predicate for finite affine ratios `[num : den]` (`den /= 0`).
public export
isAffineRatio : Proportion -> Bool
isAffineRatio p = not (boxIsZero p.propDen)

||| Transitive Sterling equality over `P^1(Q)`:
||| valid proportions compare via cross-multiplication; `[0 : 0]` never equates to a valid proportion.
public export
Eq Proportion where
  p1 == p2 =
    case (isValidProportion p1, isValidProportion p2) of
      (True,  True)  => p1.propNum * p2.propDen == p2.propNum * p1.propDen
      (False, False) => True
      _              => False

public export
Show Proportion where
  show p = "(" ++ show p.propNum ++ " : " ++ show p.propDen ++ ")"

public export
normAffineSign : Proportion -> (BoxInt, BoxInt)
normAffineSign (MkProportion n d) = if d < 0 then (negate n, negate d) else (n, d)

||| Exact division-free affine sum (`[0 : 0]` if either operand is non-affine).
public export
addProportion : Proportion -> Proportion -> Proportion
addProportion p1@(MkProportion n1 d1) p2@(MkProportion n2 d2) =
  if not (isAffineRatio p1 && isAffineRatio p2)
    then MkProportion 0 0
    else if d1 == d2
      then MkProportion (n1 + n2) d1
      else MkProportion (n1 * d2 + n2 * d1) (d1 * d2)

public export
subProportion : Proportion -> Proportion -> Proportion
subProportion p1 (MkProportion n2 d2) = addProportion p1 (MkProportion (negate n2) d2)

public export
cmpAffineProportion : Proportion -> Proportion -> Maybe Ordering
cmpAffineProportion p1 p2 =
  if not (isAffineRatio p1 && isAffineRatio p2)
    then Nothing
    else let (n1, d1) = normAffineSign p1
             (n2, d2) = normAffineSign p2
         in Just (compare (n1 * d2) (n2 * d1))

public export
propLt : Proportion -> Proportion -> Bool
propLt p1 p2 = cmpAffineProportion p1 p2 == Just LT

public export
propLe : Proportion -> Proportion -> Bool
propLe p1 p2 =
  case cmpAffineProportion p1 p2 of
    Just LT => True
    Just EQ => True
    _       => False

public export
propGt : Proportion -> Proportion -> Bool
propGt p1 p2 = propLt p2 p1

public export
propGe : Proportion -> Proportion -> Bool
propGe p1 p2 = propLe p2 p1

||| Rational spread between vectors `u, v` under any `SymForm` metric `g`:
||| `s_g(u, v) = det(Gram_g(u, v)) / (Q_g(u) * Q_g(v))`.
public export
spreadBetween : Ord k => Maxel BoxInt k k SymForm -> Box BoxInt k -> Box BoxInt k -> Proportion
spreadBetween g u v =
  let gm = gramMaxel2 g u v
      qU = lookupMaxel FZ FZ gm
      qV = lookupMaxel (FS FZ) (FS FZ) gm
  in MkProportion (detMaxel2 gm) (qU * qV)

||| Three vertex spreads `(s1, s2, s3)` opposite sides `(v2 - v1, v2, v1)` under metric `g`.
public export
triangleSpreads : Ord k => Maxel BoxInt k k SymForm -> (v1, v2 : Box BoxInt k) -> (Proportion, Proportion, Proportion)
triangleSpreads g v1 v2 =
  let v3 = subM v2 v1
  in (spreadBetween g v2 v3, spreadBetween g v1 v3, spreadBetween g v1 v2)

||| Rational cross `c_g(u, v) = (<u, v>_g)^2 / (Q_g(u) * Q_g(v)) = 1 - s_g(u, v)` (`= gamma^2` under `redMetric`).
public export
crossBetween : Ord k => Maxel BoxInt k k SymForm -> Box BoxInt k -> Box BoxInt k -> Proportion
crossBetween g u v =
  let gm  = gramMaxel2 g u v
      g01 = lookupMaxel FZ (FS FZ) gm
      qU  = lookupMaxel FZ FZ gm
      qV  = lookupMaxel (FS FZ) (FS FZ) gm
  in MkProportion (g01 * g01) (qU * qV)

||| Intrinsic spread computed purely from triangle quadrances `(q1, q2, q3)` (coordinate-free).
public export
spreadFromQuadrances : (q1, q2, q3 : BoxInt) -> Proportion
spreadFromQuadrances q1 q2 q3 = MkProportion (archimedesQuadrea q1 q2 q3) (4 * q1 * q2)

||| Exact denominator-cleared test for Wildberger's Triple Spread Law across three affine `Proportion`s.
public export
isTripleSpreadClosed : Proportion -> Proportion -> Proportion -> Bool
isTripleSpreadClosed s1@(MkProportion n1 d1) s2@(MkProportion n2 d2) s3@(MkProportion n3 d3) =
  isAffineRatio s1 && isAffineRatio s2 && isAffineRatio s3 &&
  let a = n1 * d2 * d3
      b = n2 * d1 * d3
      c = n3 * d1 * d2
  in archimedesQuadrea a b c == 4 * n1 * n2 * n3 * d1 * d2 * d3

--------------------------------------------------------------------------------
-- 2. COMPILE-TIME `QTT 0` UNIVERSAL SPREAD LAW, CROSS LAW & TRIPLE SPREAD LAW
--------------------------------------------------------------------------------

||| Universal `QTT 0` proof of the **Spread Law** and **Cross Law** in arbitrary dimension and
||| under ANY symmetric bilinear metric `g` (`Z[g11, g12, g22]`):
|||   `4 * det(Gram_i) == A(Q1, Q2, Q3)` for all three vertices `i in {1, 2, 3}`,
|||   `(s1 / Q1 == s2 / Q2)` cleared of denominators, and
|||   `(Q1 + Q2 - Q3)^2 == 4 * Q1 * Q2 * (1 - s3)`.
public export
0 prfSpreadAndCrossLawUniversal :
  (let g11   = polyVar {n = 3} FZ
       g12   = polyVar {n = 3} (FS FZ)
       g22   = polyVar {n = 3} (FS (FS FZ))
       q1    = g11
       q2    = g22
       q3    = g11 - 2 * g12 + g22
       n3    = q1 * q2 - sq g12
       n2    = q1 * q3 - sq (g12 - g11)
       n1    = q2 * q3 - sq (g22 - g12)
       quadA = archimedesQuadrea q1 q2 q3
       cross = q1 + q2 - q3
   in (4 * n1 == quadA) &&
      (4 * n2 == quadA) &&
      (4 * n3 == quadA) &&
      (sq cross == 4 * (q1 * q2 - n3))) = True
prfSpreadAndCrossLawUniversal = Refl

||| Universal `QTT 0` proof of Wildberger's **Triple Spread Law** in BOTH Blue (Euclidean)
||| and Red (Minkowski Special Relativity / Einstein velocity addition) geometries over `Z[u, v]`:
||| `archimedesQuadrea s2 s3 s1 == 4 s1 s2 s3` cleared of common denominator `(1 + sig u^2)(1 + sig v^2)`.
public export
0 prfTripleSpreadBlueAndRedUniversal :
  (let u  = polyVar {n = 2} FZ
       v  = polyVar {n = 2} (FS FZ)
       aB = sq (v - u)
       bB = sq v * (1 + sq u)
       cB = sq u * (1 + sq v)
       aR = negate (sq (v - u))
       bR = negate (sq v) * (1 - sq u)
       cR = negate (sq u) * (1 - sq v)
   in (archimedesQuadrea bB cB aB == 4 * aB * sq u * sq v) &&
      (archimedesQuadrea bR cR aR == 4 * aR * sq u * sq v)) = True
prfTripleSpreadBlueAndRedUniversal = Refl

--------------------------------------------------------------------------------
-- 3. UNIFIED METRIC-PARAMETERIZED `Rotor` (`SO(3; Q)` & `SO(1, 2; Q)` DIHEDRONS)
--------------------------------------------------------------------------------

||| Half-stored antisymmetric cross-product `Maxel` `[v]_x` over `Fin 3`.
public export
skewMaxel3 : Box BoxInt (Fin 3) -> Maxel BoxInt (Fin 3) (Fin 3) AntisymForm
skewMaxel3 v =
  let t = lookupBox FZ v
      r = lookupBox (FS FZ) v
      s = lookupBox (FS (FS FZ)) v
  in fromListMaxel [(FZ, FS FZ, negate s), (FZ, FS (FS FZ), r), (FS FZ, FS (FS FZ), negate t)]

||| Half-stored symmetric 3D Householder mean-reflection `Maxel` (scaled by 3): `2 J_3 - 3 I_3`.
public export
meanReflectionScaled3 : Maxel BoxInt (Fin 3) (Fin 3) SymForm
meanReflectionScaled3 =
  fromListMaxel [(FZ, FS FZ, 2), (FZ, FS (FS FZ), 2), (FS FZ, FS (FS FZ), 2)] <+>
  diagEmbedMaxel (vec3Box (-1) (-1) (-1))

public export
skewMaxelG : Maxel BoxInt (Fin 3) (Fin 3) SymForm -> Box BoxInt (Fin 3) -> Maxel BoxInt (Fin 3) (Fin 3) GeneralForm
skewMaxelG g v = composeMaxel (toGeneralMaxel g) (toGeneralMaxel (skewMaxel3 v))

||| Scaled `3x3` orthogonal/Lorentz action `Maxel` from `(x, v)` preserving `Q_g` up to `(x^2 + Q_g(v))^2`.
public export
frameActionMaxel3 : Maxel BoxInt (Fin 3) (Fin 3) SymForm -> BoxInt -> Box BoxInt (Fin 3) -> Maxel BoxInt (Fin 3) (Fin 3) GeneralForm
frameActionMaxel3 g x v =
  let gv   = actMaxelR g v
      base = (x * x) - (v <.> gv)
      id3  = toGeneralMaxel (diagEmbedMaxel (vec3Box base base base))
      symP = MkMaxel (scaleM (MkBoxInt 2) (v >< gv))
      skwP = scaleM (MkBoxInt 2 * x) (skewMaxelG g v)
  in id3 <+> symP <+> skwP

||| Five-way causal classification of a `2x2` `Maxel` frame.
public export
data CausalLorentzType
  = EllipticSpatialRotation
  | HyperbolicLorentzBoost
  | ParabolicNullRotation
  | InvolutionHalfTurn
  | SingularNullRotor

public export
Eq CausalLorentzType where
  EllipticSpatialRotation == EllipticSpatialRotation = True
  HyperbolicLorentzBoost  == HyperbolicLorentzBoost  = True
  ParabolicNullRotation   == ParabolicNullRotation   = True
  InvolutionHalfTurn      == InvolutionHalfTurn      = True
  SingularNullRotor       == SingularNullRotor       = True
  _                       == _                       = False

public export
Show CausalLorentzType where
  show EllipticSpatialRotation = "EllipticSpatialRotation"
  show HyperbolicLorentzBoost  = "HyperbolicLorentzBoost"
  show ParabolicNullRotation   = "ParabolicNullRotation"
  show InvolutionHalfTurn      = "InvolutionHalfTurn"
  show SingularNullRotor       = "SingularNullRotor"

--------------------------------------------------------------------------------
-- 4. 2x2 DIHEDRON `Maxel`, `D (x) D` QUATERNION `AntisymForm`, & `QTT 0` PROOFS
--------------------------------------------------------------------------------

public export
unitMatI2, unitMatJ, unitMatR, unitMatS : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
unitMatI2 = toGeneralMaxel (blueMetric {n = 2})
unitMatJ  = fromListMaxel [(FZ, FS FZ, -1), (FS FZ, FZ, 1)]
unitMatR  = toGeneralMaxel greenMetric2
unitMatS  = toGeneralMaxel (redMetric {n = 2})

||| `2x2` Dihedron `Maxel` `x * I2 + t * J + r * R + s * S = [[x+s, r-t], [r+t, x-s]]`.
public export
dihedron2 : (x, t, r, s : BoxInt) -> Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
dihedron2 x t r s =
  scaleM x unitMatI2 <+> scaleM t unitMatJ <+> scaleM r unitMatR <+> scaleM s unitMatS

||| Parabolic nilpotent generator `epsilon = R - J` (`epsilon^2 == emptyMaxel`).
public export
epsilonDihedronMaxel2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
epsilonDihedronMaxel2 = subM unitMatR unitMatJ

||| Exact `2x2` adjugate `[[d, -b], [-c, a]]` (`D * adjugateMaxel2 D == detMaxel2 D * I2`).
public export
adjugateMaxel2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm -> Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
adjugateMaxel2 m =
  fromListMaxel
    [ (FZ, FZ, lookupMaxel (FS FZ) (FS FZ) m)
    , (FZ, FS FZ, negate (lookupMaxel FZ (FS FZ) m))
    , (FS FZ, FZ, negate (lookupMaxel (FS FZ) FZ m))
    , (FS FZ, FS FZ, lookupMaxel FZ FZ m)
    ]

||| Five-way causal classification of a `2x2` Dihedron `Maxel` via `detMaxel2` and `traceMaxel`.
public export
classifyDihedron2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm -> CausalLorentzType
classifyDihedron2 d =
  let det = detMaxel2 d
      tr  = traceMaxel d
  in if boxIsZero det then SingularNullRotor
     else if boxIsZero tr then InvolutionHalfTurn
     else if 4 * det > tr * tr then EllipticSpatialRotation
     else if 4 * det < tr * tr then HyperbolicLorentzBoost
     else ParabolicNullRotation

||| Light-cone coordinate box `{ { [] : t + x } : 1, { [] : t - x } : 1 }` in `PureMultiset`.
public export
lightConeBoxHMSet : (t, x : BoxInt) -> PureMultiset
lightConeBoxHMSet t x =
  wrapBox (scalarKeyHMSet (t + x)) <+> wrapBox (scalarKeyHMSet (t - x))

||| Scale-free projective signed trace invariant `sgn(tr) * tr^2 / (dim * tr(W * adj(W)))`
||| of any `dim`-dimensional `Maxel BoxInt a a GeneralForm` Wilson loop.
public export
wilsonSignedTraceMaxelProp :
  Ord a =>
  (dim : BoxInt) ->
  (adj : Maxel BoxInt a a GeneralForm -> Maxel BoxInt a a GeneralForm) ->
  Maxel BoxInt a a GeneralForm ->
  Proportion
wilsonSignedTraceMaxelProp dim adj w =
  let tr  = traceMaxel w
      nrm = traceMaxel (composeMaxel w (adj w))
  in MkProportion (tr * abs tr) (dim * nrm)

||| Quaternion units `{i, j, k}` embedded inside coupled Dihedron pair `D (x) D` as half-stored `AntisymForm` `Maxel`s.
public export
quatUnitI, quatUnitJ, quatUnitK : Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) AntisymForm
quatUnitI = toAntisymMaxel (kroneckerMaxel (negM unitMatJ) unitMatS)
quatUnitJ = toAntisymMaxel (kroneckerMaxel unitMatI2 unitMatJ)
quatUnitK = toAntisymMaxel (kroneckerMaxel unitMatJ unitMatR)

public export
0 prfBlueRotorQuadranceAndReflection :
  (let v1 = vec3Box 1 0 0
       m1 = frameActionMaxel3 blueMetric 1 v1
       v0 = vec3Box 3 (-2) 5
       w0 = actMaxelR m1 v0
       n1 = 1 + metricQuadrance blueMetric v1
   in (metricQuadrance blueMetric w0 == n1 * n1 * metricQuadrance blueMetric v0) &&
      isSymMaxel FinScSpace.Geometry.Projective.meanReflectionScaled3 &&
      (actMaxelR (toGeneralMaxel FinScSpace.Geometry.Projective.meanReflectionScaled3)
                 (actMaxelR (toGeneralMaxel FinScSpace.Geometry.Projective.meanReflectionScaled3) v0)
       == scaleM (MkBoxInt 9) v0)) = True
prfBlueRotorQuadranceAndReflection = Refl

public export
0 prfRedBoostFromPythTriple :
  (let mB   = frameActionMaxel3 redMetric 9 (vec3Box 0 0 (-3))
       wB   = actMaxelR mB (vec3Box 1 0 0)
   in (wB == vec3Box 90 54 0) &&
      (MkProportion (lookupBox (FS FZ) wB) (lookupBox FZ wB) == MkProportion 3 5)) = True
prfRedBoostFromPythTriple = Refl

public export
0 prfDihedronMaxel2IsoAndNilpotent :
  (let d1  = dihedron2 2 0 1 0
       d2  = dihedron2 3 0 0 (-1)
       d12 = composeMaxel d2 d1
   in (detMaxel2 d1 == 3) &&
      (detMaxel2 d12 == detMaxel2 d1 * detMaxel2 d2) &&
      (composeMaxel FinScSpace.Geometry.Projective.epsilonDihedronMaxel2
                    FinScSpace.Geometry.Projective.epsilonDihedronMaxel2 == emptyMaxel)) = True
prfDihedronMaxel2IsoAndNilpotent = Refl

public export
0 prfWignerThomasPrecession :
  (let d1  = dihedron2 3 0 0 (-1)
       d2  = dihedron2 2 0 1 0
       p12 = composeMaxel d1 d2
       p21 = composeMaxel d2 d1
       t12 = lookupMaxel (FS FZ) FZ p12 - lookupMaxel FZ (FS FZ) p12
       t21 = lookupMaxel (FS FZ) FZ p21 - lookupMaxel FZ (FS FZ) p21
   in (t12 /= 0) && (t12 == negate t21)) = True
prfWignerThomasPrecession = Refl

public export
0 prfQuaternionFromDihedronTensor :
  (let gi   = toGeneralMaxel FinScSpace.Geometry.Projective.quatUnitI
       gj   = toGeneralMaxel FinScSpace.Geometry.Projective.quatUnitJ
       gk   = toGeneralMaxel FinScSpace.Geometry.Projective.quatUnitK
       negI = scaleM (MkBoxInt (-1)) (kroneckerMaxel FinScSpace.Geometry.Projective.unitMatI2
                                                      FinScSpace.Geometry.Projective.unitMatI2)
   in isCanonicalMaxel FinScSpace.Geometry.Projective.quatUnitI &&
      (maxelNodeCount FinScSpace.Geometry.Projective.quatUnitI == 2) &&
      (composeMaxel gi gi == negI) &&
      (composeMaxel gj gj == negI) &&
      (composeMaxel gk gk == negI) &&
      (composeMaxel gi gj == gk)) = True
prfQuaternionFromDihedronTensor = Refl
