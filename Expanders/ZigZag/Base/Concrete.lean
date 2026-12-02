import Expanders.ZigZag.Base.Iteration
import Expanders.ZigZag.Regularize

/-!
# The RVW base graph from an abstract `(q², q)`-cloud (RVW §5.1, affine-plane form)

`Expanders.ZigZag.Base.Iteration` builds a Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the
zig-zag graph product, and new constant-degree expanders") base graph (`RVWBaseGraph`) from a
degree-`q` seed on `q⁴ = (q*q)*(q*q)` vertices that is connected and has a self-loop at every vertex
(`HasSelfLoops`).  The affine-plane cloud `AP_q = affinePlane F` is, however, a degree-`q` graph on
**`q²` vertices** (`Fin (q*q)`), and it does not have a self-loop at every vertex: its rotation map
sends `((a,b), t=0) ↦ ((0,-b), a)`.  What it does satisfy is the weaker non-bipartiteness condition
`SqConnPreserved` (every walk lifts to a square walk).

This file builds the RVW base graph **directly from such a `(q², q)`-cloud `C`**, taking the
cloud's three combinatorial facts as hypotheses (so it is independent of the affine-plane
connectivity proof):

* `lambda2 C ≤ μ`                                   — the spectral bound of the cloud;
* `(toConstraintGraph C).adjCountMatrix.IsIrreducible` — connectivity;
* `SqConnPreserved C`                               — non-bipartiteness (lifts to squares).

## The recursion (1 tensor + 6 zig-zags + 1 final square)

With the cloud `C : RotationGraph (Fin (q*q)) q` (degree `q`, `q²` vertices):

* `apc C 0     = tensorGraph C C`        : degree `q*q = q²`, vertices `(q²)² = q⁴`;
* `apc C (i+1) = zigzag (apc C i) C`     : degree `(deg C)² = q*q`, vertices `× q²`.

The zig-zag's second factor is the cloud `C` itself (vertex type `Fin (q*q)`), so the first
factor `apc C i` must have degree `q*q`; the tensor gives that, and each zig-zag preserves it
(`D₂² = q²`).  Each zig-zag multiplies the vertex count by `|Fin (q*q)| = q²`, so

  `card (apc C i) = q⁴ · (q²)^i = q^{4 + 2i}`,    and we want `q^16`, i.e. `i = 6`.

So `apc C 6` has `q^16` vertices and degree `q² = q*q`.  Finally
`H = sq (apc C 6)` has degree `(q*q)² = q⁴ =: D` and the same `q^16 = (q⁴)⁴ = D⁴`
vertices — exactly the shape `RotationGraph (Fin ((D*D)*(D*D))) D`.  Being a square it has a
self-loop at every vertex (`hasSelfLoops_sq`).

## Eigenvalue bounds (cloud bound `lambda2 C ≤ μ`)

`lambda2 (apc C 0) ≤ μ` (`lambda2_tensorGraph_le`), and each zig-zag adds `μ + μ²`
(`zigzag_lambda2_bound`, `lambda2 C ≤ μ`), giving `lambda2 (apc C i) ≤ μ + i(μ+μ²)`
(`lambda2_apc_le`); then `lambda2 (sq (apc C 6)) ≤ (μ + 6(μ+μ²))²`, which is `≤ 1/5` for
`μ ≤ 1/50`.

## Connectivity

* `apc C i` is connected: the tensor base because `sq (tensorGraph C C)` is connected
  (`dartReaches_sq_tensorGraph_of_forall`; `C` itself need not have self-loops, but `sq C`
  does), and each zig-zag via `isIrreducible_zigzag_of_sqConnPreserved`, which takes
  `SqConnPreserved C` in place of `HasSelfLoops C`.
* `apc C i` has an odd closed walk through every vertex (`HasOddLoop`, via
  `hasOddLoop_tensorGraph` and `hasOddLoop_zigzag`), so it is `SqConnPreserved`
  (non-bipartite).
* `H = sq (apc C 6)` is connected via `isIrreducible_sq_of_isIrreducible` (using
  `SqConnPreserved (apc C 6)`) and has self-loops via `hasSelfLoops_sq`.

The main results are `rvwBaseConcrete` and `exists_supply_of_cloud`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

/-! ## Zig-zag connectivity from `SqConnPreserved` of the cloud

The zig-zag connectivity lemma `dartReaches_zigzag_of_forall` assumes `HasSelfLoops G₂` only
to obtain `∀ a b, DartReaches (sq G₂) a b`.  Here that intermediate property is supplied directly
by `SqConnPreserved G₂` together with irreducibility of `G₂`, so the within-cloud walks use the
same helper lemmas without a self-loop assumption on the cloud itself. -/

section ZigzagSqConnPreserved

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}

/-- **Connectivity of `zigzag G₁ G₂`** taking `SqConnPreserved G₂` instead of
`HasSelfLoops G₂`.  The proof follows `dartReaches_zigzag_of_forall`; the `sq G₂`-connectivity
on cloud labels that it needs comes from `SqConnPreserved G₂` applied to the
`G₂`-connectivity. -/
theorem dartReaches_zigzag_of_sqConnPreserved (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqcp₂ : SqConnPreserved G₂)
    (h₁ : ∀ a b : V₁, DartReaches G₁ a b)
    (h₂ : ∀ a b : Fin D₁, DartReaches G₂ a b)
    (a b : V₁ × Fin D₁) :
    DartReaches (zigzag G₁ G₂) a b := by
  obtain ⟨v, k⟩ := a
  obtain ⟨w, l⟩ := b
  -- `sq G₂` is strongly connected on cloud labels: G₂-walks lift to `sq G₂`-walks by the
  -- supplied parity property `SqConnPreserved G₂`.
  have hsqconn : ∀ x y : Fin D₁, DartReaches (sq G₂) x y := fun x y =>
    hsqcp₂ x y (h₂ x y)
  -- walk the base vertex `v → w`, landing at some cloud label `l₀`
  obtain ⟨l₀, hbase⟩ := dartReaches_zigzag_baseWalk hD₂ G₁ G₂ hsqconn (h₁ v w) k
  -- then fix the cloud label `l₀ → l` within the cloud at `w`
  have hfix : DartReaches (zigzag G₁ G₂) (w, l₀) (w, l) :=
    dartReaches_zigzag_within hD₂ G₁ G₂ w (hsqconn l₀ l)
  exact Relation.TransGen.trans hbase hfix

/-- **Connectivity of `zigzag G₁ G₂`, matrix form**, from connectivity of both factors and
`SqConnPreserved G₂`. -/
theorem isIrreducible_zigzag_of_sqConnPreserved (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqcp₂ : SqConnPreserved G₂)
    (h₁ : (toConstraintGraph G₁).adjCountMatrix.IsIrreducible)
    (h₂ : (toConstraintGraph G₂).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (zigzag G₁ G₂)).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches] at h₁ h₂ ⊢
  exact dartReaches_zigzag_of_sqConnPreserved hD₂ G₁ G₂ hsqcp₂ h₁ h₂

end ZigzagSqConnPreserved

/-! ## Connectivity of the tensor base without self-loops in the cloud

The affine-plane cloud need not have self-loops.  We instead work with `sq C`: from
`SqConnPreserved C` and irreducibility, `sq C` is connected and has self-loops
(`hasSelfLoops_sq`).  A square step of a tensor product moves its two coordinates
independently, so `sq (tensorGraph C C)` can be treated as the tensor of two copies of the
connected graph `sq C`, and the coordinates can be moved one at a time. -/

section TensorSqConnectivity

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Dart-step characterization of the tensor product.**  A tensor dart moves each
coordinate by an independent factor dart. -/
theorem dartAdj_tensorGraph_iff {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (v v' : V) (w w' : W) :
    DartAdj (tensorGraph G H) (v, w) (v', w') ↔ DartAdj G v v' ∧ DartAdj H w w' := by
  constructor
  · rintro ⟨m, hm⟩
    rw [tensorGraph_rot_fst, Prod.mk.injEq] at hm
    exact ⟨⟨(finProdFinEquiv.symm m).1, hm.1⟩, ⟨(finProdFinEquiv.symm m).2, hm.2⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    rw [tensorGraph_rot_fst]
    simp only [Equiv.symm_apply_apply]
    rw [Prod.mk.injEq]; exact ⟨hi, hj⟩

/-- **A `sq`-tensor dart is an independent pair of `sq`-factor darts.**  Because a `sq`-step
runs the graph twice and tensor darts act coordinatewise, `DartAdj (sq (tensorGraph G H))`
on `(v,w) → (v'',w'')` is exactly `DartAdj (sq G) v v''` together with `DartAdj (sq H) w w''`. -/
theorem dartAdj_sq_tensorGraph_iff {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (v v'' : V) (w w'' : W) :
    DartAdj (sq (tensorGraph G H)) (v, w) (v'', w'') ↔
      DartAdj (sq G) v v'' ∧ DartAdj (sq H) w w'' := by
  rw [dartAdj_sq_iff]
  constructor
  · rintro ⟨⟨v', w'⟩, h1, h2⟩
    rw [dartAdj_tensorGraph_iff] at h1 h2
    exact ⟨(dartAdj_sq_iff G v v'').mpr ⟨v', h1.1, h2.1⟩,
      (dartAdj_sq_iff H w w'').mpr ⟨w', h1.2, h2.2⟩⟩
  · rintro ⟨hv, hw⟩
    obtain ⟨v', hv1, hv2⟩ := (dartAdj_sq_iff G v v'').mp hv
    obtain ⟨w', hw1, hw2⟩ := (dartAdj_sq_iff H w w'').mp hw
    exact ⟨(v', w'),
      (dartAdj_tensorGraph_iff G H v v' w w').mpr ⟨hv1, hw1⟩,
      (dartAdj_tensorGraph_iff G H v' v'' w' w'').mpr ⟨hv2, hw2⟩⟩

/-- First-coordinate `sq`-tensor reachability, fixing the second coordinate via an `sq H`
self-loop. -/
theorem dartReaches_sq_tensorGraph_left {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hHself : HasSelfLoops (sq H))
    {v v' : V} (w : W) (h : DartReaches (sq G) v v') :
    DartReaches (sq (tensorGraph G H)) (v, w) (v', w) := by
  induction h with
  | single hvv' =>
    exact Relation.TransGen.single
      ((dartAdj_sq_tensorGraph_iff G H _ _ _ _).mpr ⟨hvv', hHself w⟩)
  | tail _ hlast ih =>
    exact Relation.TransGen.tail ih
      ((dartAdj_sq_tensorGraph_iff G H _ _ _ _).mpr ⟨hlast, hHself w⟩)

/-- Second-coordinate `sq`-tensor reachability, fixing the first coordinate via an `sq G`
self-loop. -/
theorem dartReaches_sq_tensorGraph_right {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hGself : HasSelfLoops (sq G))
    (v : V) {w w' : W} (h : DartReaches (sq H) w w') :
    DartReaches (sq (tensorGraph G H)) (v, w) (v, w') := by
  induction h with
  | single hww' =>
    exact Relation.TransGen.single
      ((dartAdj_sq_tensorGraph_iff G H _ _ _ _).mpr ⟨hGself v, hww'⟩)
  | tail _ hlast ih =>
    exact Relation.TransGen.tail ih
      ((dartAdj_sq_tensorGraph_iff G H _ _ _ _).mpr ⟨hGself v, hlast⟩)

/-- **Strong `sq`-connectivity of the tensor product** from `sq`-connectivity of both factors
and self-loops in their squares (which `SqConnPreserved` + irreducibility supply).  Move the
first coordinate, then the second, each time holding the other fixed via a `sq`-self-loop. -/
theorem dartReaches_sq_tensorGraph_of_forall {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (hGself : HasSelfLoops (sq G)) (hHself : HasSelfLoops (sq H))
    (hG : ∀ a b : V, DartReaches (sq G) a b) (hH : ∀ a b : W, DartReaches (sq H) a b)
    (a b : V × W) : DartReaches (sq (tensorGraph G H)) a b := by
  obtain ⟨v, w⟩ := a
  obtain ⟨v', w'⟩ := b
  have step1 : DartReaches (sq (tensorGraph G H)) (v, w) (v', w) :=
    dartReaches_sq_tensorGraph_left G H hHself w (hG v v')
  have step2 : DartReaches (sq (tensorGraph G H)) (v', w) (v', w') :=
    dartReaches_sq_tensorGraph_right G H hGself v' (hH w w')
  exact Relation.TransGen.trans step1 step2

end TensorSqConnectivity

/-! ## The odd-loop invariant and its propagation

To square the final iterate `H = sq (apc C 6)` and keep it connected we need
`SqConnPreserved (apc C 6)`.  The invariant maintained along the recursion is the
existence of an **odd closed walk through every vertex** (`HasOddLoop`), exactly the
hypothesis `sqReaches_of_reaches_oddLoop` takes.  It is implied by `SqConnPreserved` + positive
degree, it implies `SqConnPreserved`, and it propagates through the zig-zag from an odd loop in
the first factor (generalizing `oddLoop_zigzag`, which uses a first-factor *self-loop*). -/

section OddLoop

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- **An odd closed walk through every vertex.**  `HasOddLoop G` asserts that for every vertex
`v` there are `y, z` with an even `sq G`-walk `v → y`, one `G`-edge `y → z`, and an even
`sq G`-walk `z → v`; this is the hypothesis `sqReaches_of_reaches_oddLoop` uses to remove the
parity obstruction. -/
def HasOddLoop (G : RotationGraph V D) : Prop :=
  ∀ v : V, ∃ y z : V,
    DartReaches (sq G) v y ∧ DartAdj G y z ∧ DartReaches (sq G) z v

/-- **`HasOddLoop ⟹ SqConnPreserved`.**  Every `G`-walk lifts to a square walk, using the odd
loop at its target via `sqReaches_of_reaches_oddLoop`. -/
theorem sqConnPreserved_of_hasOddLoop (G : RotationGraph V D) (h : HasOddLoop G) :
    SqConnPreserved G := by
  intro a b hab
  exact sqReaches_of_reaches_oddLoop G hab (h b)

/-- **`SqConnPreserved` + positive degree ⟹ `HasOddLoop`.**  For a neighbour `u` of `v`,
`SqConnPreserved` lifts the even walk `v → u → v` and the one-edge walk `u → v` to square
walks; together with the edge `v → u` they form the odd loop at `v`. -/
theorem hasOddLoop_of_sqConnPreserved (hD : 0 < D) (G : RotationGraph V D)
    (hsqcp : SqConnPreserved G) :
    HasOddLoop G := by
  intro v
  -- a neighbour `u` of `v` (degree positive)
  set u : V := (G.rot (v, ⟨0, hD⟩)).1 with hu
  have hvu : DartAdj G v u := ⟨⟨0, hD⟩, rfl⟩
  -- `G`-walks `v → u → v` (length 2, even) and `u → v` (length 1, odd)
  have hwalk_vuv : DartReaches G v v :=
    Relation.TransGen.tail (Relation.TransGen.single hvu) (dartAdj_symm G hvu)
  have hwalk_uv : DartReaches G u v := Relation.TransGen.single (dartAdj_symm G hvu)
  -- lift both via the parity property
  refine ⟨v, u, hsqcp v v hwalk_vuv, hvu, hsqcp u v hwalk_uv⟩

end OddLoop

/-! ## `HasOddLoop` of the tensor base and the zig-zag step -/

section OddLoopProducts

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **`HasOddLoop` of the tensor product** from `HasOddLoop` in the first factor plus strong
`sq`-connectivity of `H` and self-loops in `sq` of both factors.  The odd loop's single edge in
the first coordinate is paired with an arbitrary `H`-edge in the second; the two `sq`-walks
move each coordinate back via the strong `sq`-connectivity. -/
theorem hasOddLoop_tensorGraph {Dg Dh : ℕ} (hDh : 0 < Dh)
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (hGodd : HasOddLoop G)
    (hGsqself : HasSelfLoops (sq G)) (hHsqself : HasSelfLoops (sq H))
    (hHsq : ∀ a b : W, DartReaches (sq H) a b) :
    HasOddLoop (tensorGraph G H) := by
  rintro ⟨v, w⟩
  obtain ⟨y, z, hvy, hyz, hzv⟩ := hGodd v
  -- the lone first-coordinate edge `y → z`, paired with an arbitrary second-coordinate edge
  -- `w → w'` (degree `Dh > 0`)
  set w' : W := (H.rot (w, ⟨0, hDh⟩)).1 with hw'
  have hww' : DartAdj H w w' := ⟨⟨0, hDh⟩, rfl⟩
  have hedge : DartAdj (tensorGraph G H) (y, w) (z, w') :=
    (dartAdj_tensorGraph_iff G H y z w w').mpr ⟨hyz, hww'⟩
  refine ⟨(y, w), (z, w'), ?_, hedge, ?_⟩
  · -- `(v,w) → (y,w)` square walk: first coord `v → y` (sq), second held by `sq H` loop
    exact dartReaches_sq_tensorGraph_left G H hHsqself w hvy
  · -- `(z,w') → (v,w)` square walk: first coord `z → v`, second coord `w' → w`
    have h1 : DartReaches (sq (tensorGraph G H)) (z, w') (v, w') :=
      dartReaches_sq_tensorGraph_left G H hHsqself w' hzv
    have h2 : DartReaches (sq (tensorGraph G H)) (v, w') (v, w) :=
      dartReaches_sq_tensorGraph_right G H hGsqself v (hHsq w' w)
    exact Relation.TransGen.trans h1 h2

end OddLoopProducts

section OddLoopZigzag

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}

/-- **Lifting a single `sq G₁`-dart to a `sq (zigzag)` square walk.**  A `sq G₁`-dart
`v → v''` is two `G₁`-edges `v → v' → v''`; each is realized by one cross zig-zag dart (after
within-cloud alignment), and the two cross darts compose into a single `sq (zigzag)`-dart, so
the whole lift is an even (square) walk landing at some cloud label `l`. -/
theorem sqReaches_zigzag_g1SqDart (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b)
    {v v'' : V₁} (h : DartAdj (sq G₁) v v'') (k : Fin D₁) :
    ∃ l : Fin D₁, DartReaches (sq (zigzag G₁ G₂)) (v, k) (v'', l) := by
  -- a `sq G₁`-dart `v → v''` is two `G₁`-edges `v → v' → v''` at labels `a`, `b`.
  obtain ⟨v', ⟨a, ha⟩, ⟨b, hb⟩⟩ := (dartAdj_sq_iff G₁ v v'').mp h
  -- align the cloud label to a `G₂`-neighbour `k₀` of `a`, then take cross dart 1 to `(v', l₁)`
  set k₀ : Fin D₁ := (G₂.rot (a, ⟨0, hD₂⟩)).1 with hk0
  have hk0a : DartAdj G₂ k₀ a := dartAdj_symm G₂ ⟨⟨0, hD₂⟩, hk0.symm⟩
  have halign1 : DartReaches (sq (zigzag G₁ G₂)) (v, k) (v, k₀) :=
    dartReaches_sq_zigzag_within hD₂ G₁ G₂ v (hsqconn k k₀)
  obtain ⟨l₁, hcross1⟩ := dartAdj_zigzag_cross hD₂ G₁ G₂ v hk0a
  rw [ha] at hcross1
  -- align within the cloud at `v'` to a `G₂`-neighbour `m₀` of `b`, then cross dart 2
  set m₀ : Fin D₁ := (G₂.rot (b, ⟨0, hD₂⟩)).1 with hm0
  have hm0b : DartAdj G₂ m₀ b := dartAdj_symm G₂ ⟨⟨0, hD₂⟩, hm0.symm⟩
  have halign2 : DartReaches (sq (zigzag G₁ G₂)) (v', l₁) (v', m₀) :=
    dartReaches_sq_zigzag_within hD₂ G₁ G₂ v' (hsqconn l₁ m₀)
  obtain ⟨l₂, hcross2⟩ := dartAdj_zigzag_cross hD₂ G₁ G₂ v' hm0b
  rw [hb] at hcross2
  -- push the cross-1 edge through the even align-2 `sq`-walk, leaving a trailing edge `p → (v',m₀)`
  obtain ⟨p, hsqp, hpedge⟩ :=
    push_edge_through_sq (zigzag G₁ G₂) hcross1 halign2
  -- pair the trailing edge `p → (v',m₀)` with cross-2 `(v',m₀) → (v'',l₂)` into one `sq`-dart
  have hsqstep : DartAdj (sq (zigzag G₁ G₂)) p (v'', l₂) :=
    (dartAdj_sq_iff (zigzag G₁ G₂) p (v'', l₂)).mpr ⟨(v', m₀), hpedge, hcross2⟩
  -- concatenate: the first alignment, the `sq`-walk to `p`, and the paired `sq`-dart
  refine ⟨l₂, ?_⟩
  exact Relation.TransGen.tail (Relation.TransGen.trans halign1 hsqp) hsqstep

/-- **Lifting a `sq G₁`-walk to a `sq (zigzag)` square walk.**  Chains
`sqReaches_zigzag_g1SqDart` along a `sq G₁`-walk. -/
theorem sqReaches_zigzag_baseSqWalk (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b)
    {v w : V₁} (h : DartReaches (sq G₁) v w) (k : Fin D₁) :
    ∃ l : Fin D₁, DartReaches (sq (zigzag G₁ G₂)) (v, k) (w, l) := by
  induction h generalizing k with
  | @single w hvw =>
    exact sqReaches_zigzag_g1SqDart hD₂ G₁ G₂ hsqconn hvw k
  | @tail x w _ hlast ih =>
    obtain ⟨l₁, hl₁⟩ := ih k
    obtain ⟨l₂, hl₂⟩ := sqReaches_zigzag_g1SqDart hD₂ G₁ G₂ hsqconn hlast l₁
    exact ⟨l₂, Relation.TransGen.trans hl₁ hl₂⟩

/-- **`HasOddLoop` of the zig-zag product** from an odd loop in the first factor `G₁` and
strong `sq`-connectivity of `G₂`.  Generalizes `oddLoop_zigzag` (which used a first-factor
*self-loop*): the single `G₁`-edge `y → z` of the base odd loop is realized by a single cross
zig-zag dart, and both `sq G₁`-walks are lifted to zig-zag square walks. -/
theorem hasOddLoop_zigzag (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hG₁odd : HasOddLoop G₁)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b) :
    HasOddLoop (zigzag G₁ G₂) := by
  rintro ⟨b_v, b_k⟩
  obtain ⟨y, z, hby, hyz, hzv⟩ := hG₁odd b_v
  -- realize the lone base edge `y → z` by a cross zig-zag dart out of `(y, ·)`
  obtain ⟨zt, hz_t⟩ := hyz
  set k₀ : Fin D₁ := (G₂.rot (zt, ⟨0, hD₂⟩)).1 with hk0
  have hk0zt : DartAdj G₂ k₀ zt := dartAdj_symm G₂ ⟨⟨0, hD₂⟩, hk0.symm⟩
  obtain ⟨l, hcross⟩ := dartAdj_zigzag_cross hD₂ G₁ G₂ y hk0zt
  rw [hz_t] at hcross
  refine ⟨(y, k₀), (z, l), ?_, hcross, ?_⟩
  · -- `(b_v, b_k) → (y, k₀)` square walk: lift the base `sq G₁`-walk `b_v → y`, then align
    -- the cloud label to `k₀` within the cloud at `y`.
    obtain ⟨m, hbase⟩ := sqReaches_zigzag_baseSqWalk hD₂ G₁ G₂ hsqconn hby b_k
    have halign : DartReaches (sq (zigzag G₁ G₂)) (y, m) (y, k₀) :=
      dartReaches_sq_zigzag_within hD₂ G₁ G₂ y (hsqconn m k₀)
    exact Relation.TransGen.trans hbase halign
  · -- `(z, l) → (b_v, b_k)` square walk: lift the base `sq G₁`-walk `z → b_v`, then align.
    obtain ⟨m, hbase⟩ := sqReaches_zigzag_baseSqWalk hD₂ G₁ G₂ hsqconn hzv l
    have halign : DartReaches (sq (zigzag G₁ G₂)) (b_v, m) (b_v, b_k) :=
      dartReaches_sq_zigzag_within hD₂ G₁ G₂ b_v (hsqconn m b_k)
    exact Relation.TransGen.trans hbase halign

end OddLoopZigzag

/-! ## The `(q², q)`-cloud iteration -/

section Iterate

variable {q : ℕ}

/-- The vertex type of the `i`-th cloud iterate `apc C i`.  `apc C 0 = tensorGraph C C` has
vertex type `Fin (q*q) × Fin (q*q)`; each `apc C (i+1) = zigzag (apc C i) C` appends a
`Fin (q*q)` factor (the cloud's vertex/label count). -/
abbrev apcVtype (q : ℕ) : ℕ → Type
  | 0 => Fin (q * q) × Fin (q * q)
  | (i + 1) => apcVtype q i × Fin (q * q)

instance apcVtype_fintype (q : ℕ) : ∀ i, Fintype (apcVtype q i)
  | 0 => by dsimp [apcVtype]; infer_instance
  | (i + 1) => by dsimp [apcVtype]; have := apcVtype_fintype q i; infer_instance

instance apcVtype_decEq (q : ℕ) : ∀ i, DecidableEq (apcVtype q i)
  | 0 => by dsimp [apcVtype]; infer_instance
  | (i + 1) => by dsimp [apcVtype]; have := apcVtype_decEq q i; infer_instance

/-- **The cloud iterate** built from a degree-`q` cloud `C` on `Fin (q*q)`:
`apc C 0 = tensorGraph C C` and `apc C (i+1) = zigzag (apc C i) C`.  Every iterate is
`(q*q)`-regular (the tensor of two degree-`q` graphs, then each zig-zag has degree
`(deg C)² = q*q`).  The second factor `C` lives on `Fin (q*q)`, matching the first factor's
degree `q*q`, so the zig-zag types line up. -/
noncomputable def apc (C : RotationGraph (Fin (q * q)) q) :
    ∀ i, RotationGraph (apcVtype q i) (q * q)
  | 0 => tensorGraph C C
  | (i + 1) => zigzag (apc C i) C

@[simp] lemma apc_zero (C : RotationGraph (Fin (q * q)) q) :
    apc C 0 = tensorGraph C C := rfl

@[simp] lemma apc_succ (C : RotationGraph (Fin (q * q)) q) (i : ℕ) :
    apc C (i + 1) = zigzag (apc C i) C := rfl

/-- **Vertex count of the iterate.**  `apc C 0 = tensorGraph C C` has `(q*q)² = (q*q)^2`
vertices; each zig-zag multiplies by `|Fin (q*q)| = q*q`, so `apc C i` has `(q*q)^(i+2)`
vertices. -/
lemma card_apcVtype (q : ℕ) : ∀ i, Fintype.card (apcVtype q i) = (q * q) ^ (i + 2)
  | 0 => by
    show Fintype.card (Fin (q * q) × Fin (q * q)) = (q * q) ^ (0 + 2)
    rw [Fintype.card_prod, Fintype.card_fin]; ring
  | (i + 1) => by
    show Fintype.card (apcVtype q i × Fin (q * q)) = (q * q) ^ (i + 1 + 2)
    rw [Fintype.card_prod, Fintype.card_fin, card_apcVtype q i]; ring

/-! ### Eigenvalue bound for the cloud iterate -/

/-- **Spectral bound of the iterate.**  With cloud bound `lambda2 C ≤ μ`, `0 < q` and
`0 ≤ μ`, `lambda2 (apc C i) ≤ μ + i·(μ + μ²)`.  (The base `tensorGraph C C` is `≤ μ`; each
zig-zag adds `μ + μ²`.) -/
lemma lambda2_apc_le (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    {μ : ℝ} (hμ : lambda2 C ≤ μ) (hμ0 : 0 ≤ μ) :
    ∀ i, lambda2 (apc C i) ≤ μ + (i : ℝ) * (μ + μ ^ 2)
  | 0 => by
    have : Nonempty (Fin (q * q)) := ⟨⟨0, Nat.mul_pos hq hq⟩⟩
    have hbase : lambda2 (tensorGraph C C) ≤ max (lambda2 C) (lambda2 C) :=
      lambda2_tensorGraph_le hq hq C C
    rw [max_self] at hbase
    have : lambda2 (apc C 0) ≤ μ := le_trans hbase hμ
    simpa using this
  | (i + 1) => by
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have ih := lambda2_apc_le hq C hμ hμ0 i
    -- λ(zigzag (apc C i) C) ≤ λ(apc C i) + μ + μ².
    have hzz : lambda2 (apc C (i + 1))
        ≤ (μ + (i : ℝ) * (μ + μ ^ 2)) + μ + μ ^ 2 := by
      rw [apc_succ]
      exact zigzag_lambda2_bound hqq hq (apc C i) C ih hμ
    have hpush : (μ + (i : ℝ) * (μ + μ ^ 2)) + μ + μ ^ 2
        = μ + ((i + 1 : ℕ) : ℝ) * (μ + μ ^ 2) := by push_cast; ring
    rw [hpush] at hzz
    exact hzz

/-! ### Connectivity of the cloud iterate

We prove by induction the joint statement "`apc C i` is irreducible **and** has an odd loop
through every vertex (`HasOddLoop`)".  `HasOddLoop` implies `SqConnPreserved` (so squaring
preserves connectivity), which is what the final `sq` needs. -/

/-- Strong `sq`-connectivity of the cloud `sq C`, from the cloud's parity property and
irreducibility (`sq C` is connected because every `C`-walk lifts to a `sq C`-walk). -/
lemma cloud_sq_strongConn (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    ∀ a b : Fin (q * q), DartReaches (sq C) a b := by
  rw [isIrreducible_iff_dartReaches] at hCirr
  exact fun a b => hCsqcp a b (hCirr a b)

/-- **Joint connectivity + odd-loop invariant for the cloud iterate.**  If the cloud `C` (a
degree-`q`, `q²`-vertex graph) is irreducible with the parity property `SqConnPreserved`, then
every iterate `apc C i` is irreducible and has an odd loop through every vertex. -/
lemma isIrreducible_and_hasOddLoop_apc (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    ∀ i, (toConstraintGraph (apc C i)).adjCountMatrix.IsIrreducible ∧ HasOddLoop (apc C i)
  | 0 => by
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have hCsq : ∀ a b : Fin (q * q), DartReaches (sq C) a b :=
      cloud_sq_strongConn C hCsqcp hCirr
    have hCsqself : HasSelfLoops (sq C) := hasSelfLoops_sq hq C
    -- `tensorGraph C C` is strongly `sq`-connected, hence irreducible.
    have hTsq : ∀ a b : Fin (q * q) × Fin (q * q),
        DartReaches (sq (tensorGraph C C)) a b :=
      dartReaches_sq_tensorGraph_of_forall C C hCsqself hCsqself hCsq hCsq
    rw [apc_zero]
    refine ⟨?_, ?_⟩
    · rw [isIrreducible_iff_dartReaches]
      exact fun a b => dartReaches_of_sqReaches (tensorGraph C C) (hTsq a b)
    · -- the cloud `C` has an odd loop (parity property + degree), lifts to the tensor.
      have hCodd : HasOddLoop C := hasOddLoop_of_sqConnPreserved hq C hCsqcp
      exact hasOddLoop_tensorGraph hq C C hCodd hCsqself hCsqself hCsq
  | (i + 1) => by
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    obtain ⟨hirr_i, hodd_i⟩ := isIrreducible_and_hasOddLoop_apc hq C hCsqcp hCirr i
    have hCsq : ∀ a b : Fin (q * q), DartReaches (sq C) a b :=
      cloud_sq_strongConn C hCsqcp hCirr
    rw [apc_succ]
    refine ⟨?_, ?_⟩
    · -- zig-zag of two connected graphs, second factor `C` non-bipartite (`SqConnPreserved`).
      exact isIrreducible_zigzag_of_sqConnPreserved hq (apc C i) C hCsqcp hirr_i hCirr
    · -- odd loop propagates from the first factor's odd loop.
      exact hasOddLoop_zigzag hq (apc C i) C hodd_i hCsq

/-- **Irreducibility of the iterate.** -/
lemma isIrreducible_apc (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) (i : ℕ) :
    (toConstraintGraph (apc C i)).adjCountMatrix.IsIrreducible :=
  (isIrreducible_and_hasOddLoop_apc hq C hCsqcp hCirr i).1

/-- **Parity property of the iterate** (`SqConnPreserved`, from `HasOddLoop`). -/
lemma sqConnPreserved_apc (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) (i : ℕ) :
    SqConnPreserved (apc C i) :=
  sqConnPreserved_of_hasOddLoop (apc C i)
    (isIrreducible_and_hasOddLoop_apc hq C hCsqcp hCirr i).2

end Iterate

/-! ## The base graph `H = sq (apc C 6)` and its properties

`D := q⁴ = (q*q)*(q*q)`.  `apc C 6` is `(q*q)`-regular on `(q*q)^8 = q^16` vertices; squaring
gives `H = sq (apc C 6)`, which is `(q*q)*(q*q) = D`-regular on the same `(q*q)^8 = D⁴`
vertices — exactly the `RotationGraph (Fin ((D*D)*(D*D))) D` shape, after reindexing.  Being a
square, `H` has a self-loop at every vertex. -/

section BaseConstruction

variable {q : ℕ}

/-- The degree `D := (q*q)*(q*q) = q⁴` of the base graph. -/
abbrev Dvalc (q : ℕ) : ℕ := (q * q) * (q * q)

/-- The pre-transport base graph `sq (apc C 6)`: `(q⁴ = (q*q)*(q*q))`-regular on
`apcVtype q 6`, which has `(q⁴)⁴ = (q*q)^8` vertices. -/
noncomputable def baseGraphPreC (C : RotationGraph (Fin (q * q)) q) :
    RotationGraph (apcVtype q 6) (Dvalc q) :=
  sq (apc C 6)

/-- The pre-transport base graph has `Dvalc q ^ 4 = (q*q)^8` vertices. -/
lemma card_baseGraphPreC_vtype (q : ℕ) :
    Fintype.card (apcVtype q 6) = (Dvalc q) ^ 4 :=
  (card_apcVtype q 6).trans (by show (q * q) ^ (6 + 2) = ((q * q) * (q * q)) ^ 4; ring)

/-- The vertex equivalence transporting `apcVtype q 6` onto
`Fin ((Dvalc q * Dvalc q) * (Dvalc q * Dvalc q))` (`= Fin ((Dvalc q)⁴)`), the vertex type
demanded by `RVWBaseGraph (Dvalc q)`. -/
noncomputable def baseVtypeEquivC (q : ℕ) :
    apcVtype q 6 ≃ Fin ((Dvalc q * Dvalc q) * (Dvalc q * Dvalc q)) :=
  (Fintype.equivFin (apcVtype q 6)).trans
    (finCongr (by rw [card_baseGraphPreC_vtype]; ring))

/-- **The transported base graph** `RotationGraph (Fin ((D*D)*(D*D))) D` with `D = q⁴`. -/
noncomputable def baseGraphC (C : RotationGraph (Fin (q * q)) q) :
    RotationGraph (Fin ((Dvalc q * Dvalc q) * (Dvalc q * Dvalc q))) (Dvalc q) :=
  reindex (baseVtypeEquivC q) (baseGraphPreC C)

/-! ### Spectral bound of `baseGraphPreC`

`lambda2 (apc C 6) ≤ μ + 6(μ+μ²)`, so `lambda2 (sq (apc C 6)) ≤ (μ + 6(μ+μ²))²`.  For
`μ ≤ 1/50`, `μ + 6(μ+μ²) ≤ 7/50 + 6/2500 = 356/2500`, whose square is `< 1/5`. -/

/-- The numerical step: if `0 ≤ a ≤ μ + 6(μ+μ²)` and `0 ≤ μ ≤ 1/50`, then `a² ≤ 1/5`. -/
lemma sq_apc_bound_le {a μ : ℝ} (ha : a ≤ μ + 6 * (μ + μ ^ 2)) (ha0 : 0 ≤ a)
    (hμ0 : 0 ≤ μ) (hμ50 : μ ≤ 1 / 50) : a ^ 2 ≤ 1 / 5 := by
  -- `μ ≤ 1/50 ⟹ μ² ≤ 1/2500`; `a ≤ μ + 6μ + 6μ² = 7μ + 6μ² ≤ 7/50 + 6/2500 = 356/2500`.
  have hμsq : μ ^ 2 ≤ 1 / 2500 := by nlinarith [hμ0, hμ50]
  have hlin : a ≤ 356 / 2500 := by nlinarith [ha, hμ50, hμsq]
  -- `(356/2500)² = 126736/6250000 ≤ 1/5 = 1250000/6250000`.
  nlinarith [hlin, ha0]

/-- **Spectral bound of the squared iterate.**  `lambda2 (sq (apc C 6)) ≤ 1/5` when `0 < q`
and the cloud satisfies `lambda2 C ≤ μ` with `0 ≤ μ ≤ 1/50`. -/
lemma lambda2_baseGraphPreC_le (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    {μ : ℝ} (hμ : lambda2 C ≤ μ) (hμ0 : 0 ≤ μ) (hμ50 : μ ≤ 1 / 50) :
    lambda2 (baseGraphPreC C) ≤ 1 / 5 := by
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hit : lambda2 (apc C 6) ≤ μ + 6 * (μ + μ ^ 2) := by
    have h := lambda2_apc_le hq C hμ hμ0 6
    have he : μ + ((6 : ℕ) : ℝ) * (μ + μ ^ 2) = μ + 6 * (μ + μ ^ 2) := by push_cast; ring
    rw [he] at h; exact h
  have hsq : lambda2 (baseGraphPreC C) ≤ (lambda2 (apc C 6)) ^ 2 :=
    lambda2_sq_le hqq (apc C 6)
  have hnn : 0 ≤ lambda2 (apc C 6) := lambda2_nonneg _
  exact le_trans hsq (sq_apc_bound_le hit hnn hμ0 hμ50)

/-- `baseGraphPreC C` has self-loops (it is a square). -/
lemma hasSelfLoops_baseGraphPreC (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q) :
    HasSelfLoops (baseGraphPreC C) :=
  hasSelfLoops_sq (Nat.mul_pos hq hq) (apc C 6)

/-- `baseGraphPreC C` is irreducible: it is the square of the connected iterate `apc C 6`,
which satisfies `SqConnPreserved` (`sqConnPreserved_apc`). -/
lemma isIrreducible_baseGraphPreC (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (baseGraphPreC C)).adjCountMatrix.IsIrreducible :=
  isIrreducible_sq_of_isIrreducible (apc C 6)
    (sqConnPreserved_apc hq C hCsqcp hCirr 6)
    (isIrreducible_apc hq C hCsqcp hCirr 6)

/-! ### The properties transferred to `baseGraphC` -/

/-- **Spectral bound of the reindexed base graph:** `lambda2 (baseGraphC C) ≤ 1/5` when `0 < q`
and `lambda2 C ≤ μ` with `0 ≤ μ ≤ 1/50`. -/
lemma lambda2_baseGraphC_le (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    {μ : ℝ} (hμ : lambda2 C ≤ μ) (hμ0 : 0 ≤ μ) (hμ50 : μ ≤ 1 / 50) :
    lambda2 (baseGraphC C) ≤ 1 / 5 := by
  rw [baseGraphC, lambda2_reindex]
  exact lambda2_baseGraphPreC_le hq C hμ hμ0 hμ50

/-- The reindexed base graph `baseGraphC C` has a self-loop at every vertex. -/
lemma hasSelfLoops_baseGraphC (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q) :
    HasSelfLoops (baseGraphC C) :=
  hasSelfLoops_reindex (baseVtypeEquivC q) (baseGraphPreC C) (hasSelfLoops_baseGraphPreC hq C)

/-- The reindexed base graph `baseGraphC C` is irreducible, for an irreducible cloud with
`SqConnPreserved C`. -/
lemma isIrreducible_baseGraphC (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (baseGraphC C)).adjCountMatrix.IsIrreducible :=
  isIrreducible_reindex (baseVtypeEquivC q) (baseGraphPreC C)
    (isIrreducible_baseGraphPreC hq C hCsqcp hCirr)

/-! ## An `RVWBaseGraph` (and an edge-expander supply) from an abstract cloud -/

/-- **The RVW base graph from an abstract `(q², q)`-cloud.**  Given a cloud `C` (a degree-`q`
rotation graph on `Fin (q*q)`, i.e. `q²` vertices) that is irreducible (`hCirr`),
non-bipartite (`hCsqcp : SqConnPreserved C`), and has spectral bound `lambda2 C ≤ μ ≤ 1/50`
(with `0 ≤ μ`), with `0 < q`, the cloud iterate `apc C 6` (`1` tensor + `6` zig-zags) squared
and reindexed onto `Fin (D⁴)` (`D := q⁴`) is an `RVWBaseGraph D`.

Iteration count: `apc C 6 = zigzag (… zigzag (tensorGraph C C) C …) C` (6 zig-zags after the
tensor); one final `sq` makes `H = sq (apc C 6)`.  Threshold `μ ≤ 1/50` gives
`lambda2 (apc C 6) ≤ μ + 6(μ+μ²) ≤ 356/2500` and `lambda2 H ≤ (356/2500)² < 1/5`. -/
noncomputable def rvwBaseConcrete (hq : 0 < q) (C : RotationGraph (Fin (q * q)) q)
    {μ : ℝ} (hμ : lambda2 C ≤ μ) (hμ0 : 0 ≤ μ) (hμ50 : μ ≤ 1 / 50)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    RVWBaseGraph (Dvalc q) where
  graph := baseGraphC C
  lambda2_le := lambda2_baseGraphC_le hq C hμ hμ0 hμ50
  hasSelfLoops := hasSelfLoops_baseGraphC hq C
  isIrreducible := isIrreducible_baseGraphC hq C hCsqcp hCirr

/-- **The edge-expander supply from an abstract cloud.**  Composing `rvwBaseConcrete` with
`exists_relaxedEdgeExpanderSupply_of_rvwBaseGraph`: for `q ≥ 2`, a `(q², q)` cloud with
`lambda2 C ≤ μ`, `0 ≤ μ ≤ 1/50`, that is irreducible and non-bipartite gives an
`EdgeExpanderSupply Unit` (built from the RVW family of the degree-`q⁴` base graph). -/
theorem exists_supply_of_cloud {q : ℕ} (hq : 2 ≤ q) (C : RotationGraph (Fin (q * q)) q)
    {μ : ℝ} (hμ : lambda2 C ≤ μ) (hμ0 : 0 ≤ μ) (hμ50 : μ ≤ 1 / 50)
    (hCsqcp : SqConnPreserved C)
    (hCirr : (toConstraintGraph C).adjCountMatrix.IsIrreducible) :
    Nonempty (EdgeExpanderSupply Unit) := by
  have hD : 2 ≤ Dvalc q := by
    have : 2 ≤ q * q := le_trans hq (Nat.le_mul_of_pos_left q (by omega))
    calc 2 ≤ q * q := this
      _ ≤ (q * q) * (q * q) := Nat.le_mul_of_pos_left _ (by positivity)
  exact exists_relaxedEdgeExpanderSupply_of_rvwBaseGraph hD
    (rvwBaseConcrete (by omega) C hμ hμ0 hμ50 hCsqcp hCirr)

end BaseConstruction

end Expanders.ZigZag
