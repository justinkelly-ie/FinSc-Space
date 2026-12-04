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

||| Rational spread between vectors `u, v` under any symmetric nested `Box` metric `g`:
||| `s_g(u, v) = (Q_g(u) Q_g(v) - (<u, v>_g)^2) / (Q_g(u) * Q_g(v))`.
public export
spreadBetween : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> Box BoxInt k -> Proportion
spreadBetween g u v =
  let qU = metricQuadrance g u
      qV = metricQuadrance g v
      uv = metricDot g u v
  in MkProportion (qU * qV - uv * uv) (qU * qV)

||| Three vertex spreads `(s1, s2, s3)` opposite sides `(v2 - v1, v2, v1)` under metric `g`.
public export
triangleSpreads : Ord k => Box (Box BoxInt k) k -> (v1, v2 : Box BoxInt k) -> (Proportion, Proportion, Proportion)
triangleSpreads g v1 v2 =
  let v3 = subM v2 v1
  in (spreadBetween g v2 v3, spreadBetween g v1 v3, spreadBetween g v1 v2)

||| Rational cross `c_g(u, v) = (<u, v>_g)^2 / (Q_g(u) * Q_g(v)) = 1 - s_g(u, v)` (`= gamma^2` under `redMetric`).
public export
crossBetween : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> Box BoxInt k -> Proportion
crossBetween g u v =
  let qU = metricQuadrance g u
      qV = metricQuadrance g v
      uv = metricDot g u v
  in MkProportion (uv * uv) (qU * qV)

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

||| Antisymmetric cross-product nested `Box` `[v]_x` over `Fin 3`.
public export
skewBox3 : Box BoxInt (Fin 3) -> Box (Box BoxInt (Fin 3)) (Fin 3)
skewBox3 v =
  let t = lookupBox FZ v
      r = lookupBox (FS FZ) v
      s = lookupBox (FS (FS FZ)) v
  in fromListAntisymNested [(FZ, FS FZ, negate s), (FZ, FS (FS FZ), r), (FS FZ, FS (FS FZ), negate t)]

||| Symmetric 3D Householder mean-reflection nested `Box` (scaled by 3): `2 J_3 - 3 I_3`.
public export
meanReflectionScaled3 : Box (Box BoxInt (Fin 3)) (Fin 3)
meanReflectionScaled3 =
  fromListSymNested [(FZ, FS FZ, 2), (FZ, FS (FS FZ), 2), (FS FZ, FS (FS FZ), 2)] <+>
  diagEmbedNested (vec3Box (-1) (-1) (-1))

public export
skewBoxG : Box (Box BoxInt (Fin 3)) (Fin 3) -> Box BoxInt (Fin 3) -> Box (Box BoxInt (Fin 3)) (Fin 3)
skewBoxG g v = composeNested g (skewBox3 v)

||| Scaled `3x3` orthogonal/Lorentz action nested `Box` from `(x, v)` preserving `Q_g` up to `(x^2 + Q_g(v))^2`.
public export
frameActionBox3 : Box (Box BoxInt (Fin 3)) (Fin 3) -> BoxInt -> Box BoxInt (Fin 3) -> Box (Box BoxInt (Fin 3)) (Fin 3)
frameActionBox3 g x v =
  let gv   = actNestedR g v
      base = (x * x) - (v <.> gv)
      id3  = scaleM base (blueMetric {n = 3})
      symP = scaleM (MkBoxInt 2) (v >< gv)
      skwP = scaleM (MkBoxInt 2 * x) (skewBoxG g v)
  in id3 <+> symP <+> skwP

||| Five-way causal classification of a `2x2` nested `Box` frame.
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
-- 4. 2x2 DIHEDRON NESTED `Box`, `D (x) D` QUATERNION, & `QTT 0` PROOFS
--------------------------------------------------------------------------------

public export
unitMatI2, unitMatJ, unitMatR, unitMatS : Box (Box BoxInt (Fin 2)) (Fin 2)
unitMatI2 = blueMetric {n = 2}
unitMatJ  = setAntisymEdge FZ (FS FZ) (-1) BoxLeaf
unitMatR  = greenMetric2
unitMatS  = redMetric {n = 2}

||| `2x2` Dihedron nested `Box` `x * I2 + t * J + r * R + s * S = [[x+s, r-t], [r+t, x-s]]`.
public export
dihedron2 : (x, t, r, s : BoxInt) -> Box (Box BoxInt (Fin 2)) (Fin 2)
dihedron2 x t r s =
  scaleM x unitMatI2 <+> scaleM t unitMatJ <+> scaleM r unitMatR <+> scaleM s unitMatS

||| Parabolic nilpotent generator `epsilon = R - J` (`epsilon^2 == BoxLeaf`).
public export
epsilonDihedron2 : Box (Box BoxInt (Fin 2)) (Fin 2)
epsilonDihedron2 = subM unitMatR unitMatJ

||| Exact `2x2` adjugate via Cayley-Hamilton `tr(M) * I2 - M` (`D * adjugateBox2 D == detBox2 D * I2`).
public export
adjugateBox2 : Box (Box BoxInt (Fin 2)) (Fin 2) -> Box (Box BoxInt (Fin 2)) (Fin 2)
adjugateBox2 m = subM (scaleM (traceNested m) unitMatI2) m

||| Five-way causal classification of a `2x2` Dihedron nested `Box` via `detBox2` and `traceNested`.
public export
classifyDihedron2 : Box (Box BoxInt (Fin 2)) (Fin 2) -> CausalLorentzType
classifyDihedron2 d =
  let det = detBox2 d
      tr  = traceNested d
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
||| of any `dim`-dimensional nested `Box (Box BoxInt a) a` Wilson loop.
public export
wilsonSignedTraceBoxProp :
  Ord a =>
  (dim : BoxInt) ->
  (adj : Box (Box BoxInt a) a -> Box (Box BoxInt a) a) ->
  Box (Box BoxInt a) a ->
  Proportion
wilsonSignedTraceBoxProp dim adj w =
  let tr  = traceNested w
      nrm = traceNested (composeNested w (adj w))
  in MkProportion (tr * abs tr) (dim * nrm)

||| Quaternion units `{i, j, k}` embedded inside coupled Dihedron pair `D (x) D` as antisymmetric nested `Box`es.
public export
quatUnitI, quatUnitJ, quatUnitK : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
quatUnitI = kroneckerNested (negM unitMatJ) unitMatS
quatUnitJ = kroneckerNested unitMatI2 unitMatJ
quatUnitK = kroneckerNested unitMatJ unitMatR

public export
0 prfBlueRotorQuadranceAndReflection :
  (let v1 = vec3Box 1 0 0
       m1 = frameActionBox3 blueMetric 1 v1
       v0 = vec3Box 3 (-2) 5
       w0 = actNestedR m1 v0
       n1 = 1 + metricQuadrance blueMetric v1
   in (metricQuadrance blueMetric w0 == n1 * n1 * metricQuadrance blueMetric v0) &&
      isSymNested FinScSpace.Geometry.Projective.meanReflectionScaled3 &&
      (actNestedR FinScSpace.Geometry.Projective.meanReflectionScaled3
                  (actNestedR FinScSpace.Geometry.Projective.meanReflectionScaled3 v0)
       == scaleM (MkBoxInt 9) v0)) = True
prfBlueRotorQuadranceAndReflection = Refl

public export
0 prfRedBoostFromPythTriple :
  (let mB   = frameActionBox3 redMetric 9 (vec3Box 0 0 (-3))
       wB   = actNestedR mB (vec3Box 1 0 0)
   in (wB == vec3Box 90 54 0) &&
      (MkProportion (lookupBox (FS FZ) wB) (lookupBox FZ wB) == MkProportion 3 5)) = True
prfRedBoostFromPythTriple = Refl

public export
0 prfDihedronBox2DetAndNilpotent :
  (let d1  = dihedron2 2 0 1 0
       d2  = dihedron2 3 0 0 (-1)
       d12 = composeNested d2 d1
   in (detBox2 d1 == 3) &&
      (detBox2 d12 == detBox2 d1 * detBox2 d2) &&
      (composeNested FinScSpace.Geometry.Projective.epsilonDihedron2
                     FinScSpace.Geometry.Projective.epsilonDihedron2 == BoxLeaf)) = True
prfDihedronBox2DetAndNilpotent = Refl

public export
0 prfWignerThomasPrecession :
  (let d1  = dihedron2 3 0 0 (-1)
       d2  = dihedron2 2 0 1 0
       p12 = composeNested d1 d2
       p21 = composeNested d2 d1
       t12 = lookupNestedBox (FS FZ) FZ p12 - lookupNestedBox FZ (FS FZ) p12
       t21 = lookupNestedBox (FS FZ) FZ p21 - lookupNestedBox FZ (FS FZ) p21
   in (t12 /= 0) && (t12 == negate t21)) = True
prfWignerThomasPrecession = Refl

public export
0 prfQuaternionFromDihedronTensor :
  (let gi   = FinScSpace.Geometry.Projective.quatUnitI
       gj   = FinScSpace.Geometry.Projective.quatUnitJ
       gk   = FinScSpace.Geometry.Projective.quatUnitK
       negI = scaleM (MkBoxInt (-1)) (kroneckerNested FinScSpace.Geometry.Projective.unitMatI2
                                                      FinScSpace.Geometry.Projective.unitMatI2)
   in isCanonicalNestedBox gi &&
      isAntisymNested gi &&
      (nestedNodeCount gi == 4) &&
      (composeNested gi gi == negI) &&
      (composeNested gj gj == negI) &&
      (composeNested gk gk == negI) &&
      (composeNested gi gj == gk)) = True
prfQuaternionFromDihedronTensor = Refl

public export
checkDihedronZ2AndCaretLaw : Bool
checkDihedronZ2AndCaretLaw =
  let d1  = dihedron2 2 1 3 (-1)
      d2  = dihedron2 5 (-2) 1 4
      p1  = partitionDiagOffNested d1
      p2  = partitionDiagOffNested d2
      dd  = snd (partitionDiagOffNested (composeNested (fst p1) (fst p2))) == BoxLeaf
      oo  = snd (partitionDiagOffNested (composeNested (snd p1) (snd p2))) == BoxLeaf
      do_ = fst (partitionDiagOffNested (composeNested (fst p1) (snd p2))) == BoxLeaf
      od  = fst (partitionDiagOffNested (composeNested (snd p1) (fst p2))) == BoxLeaf
      x   = polyX
      xIn = scaleChildrenHMSet (-1) x
      rD  = diagEmbedNested (fromListBox [(the (Fin 2) FZ, MkBoxInt 2), (the (Fin 2) (FS FZ), MkBoxInt 3)])
      rC  = composeNested unitMatR rD == composeNested (adjugateBox2 rD) unitMatR
      lc0 = lightConeBoxHMSet 3 3
      lc1 = lightConeBoxHMSet 3 2
      n0  = caretNestedHMSet lc0 lc0
      n1  = caretNestedHMSet lc1 lc1
  in dd && oo && do_ && od && rC &&
     (x * xIn == 1) &&
     (fst n0 /= emptyHMSet) &&
     (fst n1 == emptyHMSet) &&
     (snd n1 == caretHMSet lc1 lc1)

public export
0 prfDihedronZ2AndCaretLaw : FinScSpace.Geometry.Projective.checkDihedronZ2AndCaretLaw = True
prfDihedronZ2AndCaretLaw = Refl
