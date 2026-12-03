module FinScSpace.Algebra.MultisetAlgebra

import FinScBox
import FinScSpace.Geometry.Projective

%default total

--------------------------------------------------------------------------------
-- 1. `hyperOp` CARET (`^`) BILINEAR PAIRING & DIAGONAL / OFF-DIAGONAL SPLITS
--------------------------------------------------------------------------------

||| Light-cone coordinate pair `{ { [] : t + x } : 1, { [] : t - x } : 1 }` in `PureMultiset`.
public export
lightConeBoxHMSet : (t, x : BoxInt) -> PureMultiset
lightConeBoxHMSet t x =
  wrapBox (scalarKeyHMSet (t + x)) <+> wrapBox (scalarKeyHMSet (t - x))

||| Self-Caret pairing `m ^ m` via Level-2 `hyperOp` (`caretHMSet`).
||| On a light-cone box `[u, v]` (`u = t + x, v = t - x`), cross-terms yield `u * v = t^2 - x^2`.
public export
selfCaretHMSet : PureMultiset -> PureMultiset
selfCaretHMSet m = caretHMSet m m

||| Scales every monomial exponent `x^k -> x^(d * k)` in a `PureMultiset` polynomial via `caretHMSet` (`hyperOp 2`).
public export
scaleExponentsHMSet : Nat -> PureMultiset -> PureMultiset
scaleExponentsHMSet d p = caretHMSet p (wrapBox (scalarKeyHMSet (cast d)))

||| Partitions any `Maxel c k k form` into disjoint diagonal (`M_diag`) and off-diagonal (`M_off`) sectors.
public export
partitionDiagOffMaxel : Eq k => Maxel c k k form -> (Maxel c k k form, Maxel c k k form)
partitionDiagOffMaxel m = (filterMaxel (==) m, offDiagMaxel m)

||| Partitions a `PureMultiset` into null (`[]`, lightlike) vs. non-null (interior) support via `partitionBox`.
public export
partitionNullInteriorHMSet : PureMultiset -> (PureMultiset, PureMultiset)
partitionNullInteriorHMSet (MkHMSet b) =
  let (nullB, intB) = partitionBox (\k => k == emptyHMSet) b
  in (MkHMSet nullB, MkHMSet intB)

--------------------------------------------------------------------------------
-- 2. PURE `Maxel` GAUGE & WILSON-LOOP HOLONOMY (NO `Rotor` / `Fin 4`)
--------------------------------------------------------------------------------

||| Algebraic gauge transformation `U_{uv} -> V_u * U_{uv} * adj(V_v)` over any `Maxel BoxInt a a GeneralForm`.
public export
gaugeTransformMaxel :
  Ord a =>
  (adj : Maxel BoxInt a a GeneralForm -> Maxel BoxInt a a GeneralForm) ->
  (k -> Maxel BoxInt a a GeneralForm) ->
  (k -> k -> Maxel BoxInt a a GeneralForm) ->
  k -> k -> Maxel BoxInt a a GeneralForm
gaugeTransformMaxel adj gaugeAt linkAt u v =
  composeMaxel (gaugeAt u) (composeMaxel (linkAt u v) (adj (gaugeAt v)))

||| Ordered `Maxel` product along a path `u -> vs -> vEnd` via `composeMaxel`.
public export
pathHolonomyMaxel :
  Ord a =>
  (k -> k -> Maxel BoxInt a a GeneralForm) ->
  k -> List k -> k -> Maxel BoxInt a a GeneralForm
pathHolonomyMaxel linkAt u []        vEnd = linkAt u vEnd
pathHolonomyMaxel linkAt u (v :: vs) vEnd =
  composeMaxel (linkAt u v) (pathHolonomyMaxel linkAt v vs vEnd)

||| Closed Wilson-loop `Maxel` holonomy `base -> vs -> base`.
public export
wilsonLoopMaxel :
  Ord a =>
  (k -> k -> Maxel BoxInt a a GeneralForm) ->
  k -> List k -> Maxel BoxInt a a GeneralForm
wilsonLoopMaxel linkAt base vs = pathHolonomyMaxel linkAt base vs base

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
