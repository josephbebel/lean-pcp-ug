import PCP.MRTwoQuery.Section10.LDTBridge
import PCP.MRTwoQuery.HadLRConstruction
import PCP.MRTwoQuery.Section10.BalancedCurves
import PCP.MRLowDegree.SpacePoint.Randomization.Averaging
import PCP.MRAlmostLinear.Curve.Interpolation
import PCP.MRAlmostLinear.Curve.Balancing

/-!
# Section 10: the Reed–Muller left/point reader and left reader (Lemmas 8.1 and 8.2)

This file builds the manifold-vs-point Reed–Muller constructions of §10 of Moshkovitz–Raz,
"Two query PCP with sub-constant error".

* Construction 1 gives the Reed–Muller left+point reader (RM-LPR) of Lemma 8.1;
  the output is `section10_lemma81Output`, over the algorithm `section10RMLPRAlgorithm`.
* Construction 2, with balanced curves (`PCP.MRTwoQuery.Section10.BalancedCurves`) and a
  subfield sampler, gives the Reed–Muller left reader (RM-LR) of Lemma 8.2; the outputs are
  `section10_lemma82Output` and `section10_lemma82BalancedMaxDegreeOutput`.

The construction parallels the Hadamard construction of §11
(`PCP.MRTwoQuery.HadLRConstruction`, Lemma 8.3), with the low-degree test in place of the
linearity test.

## Construction 1

A left vertex is `⟨i, x, y₁, y₂⟩ ∈ [N] × (F^m)³`.  The curve `c_{i,x}` (`section10Curve`,
built from `ppcptoInterpolatingCurve`) passes through the `k` points of tuple `i` and the
free anchor `x`; the manifold is `μ_a(t,t₀,t₁,t₂) = t₀·c_{i,x}(t) + t₁·y₁ + t₂·y₂`.  An edge
is a left vertex with a label `(t, t₀, t₁, t₂)`, `t₀ ≠ 0`, `t` outside the curve nodes, and
its right endpoint is the point `μ_a(t,t₀,t₁,t₂) ∈ F^m`.  The left vertex carries a
4-variate polynomial of degree `≤ (k+1)·d'` (the restriction of the source polynomial to
`μ_a`), the right vertex a field value.

## Soundness

The list-decoding clause comes from the Theorem 18 low-degree-test list
(`theorem18_exists_candidates_for_all_oracles`) through
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`
(`PCP.MRTwoQuery.Section10.LDTBridge`), with three reader-specific inputs:

* `coverBad`: a satisfied edge reading no listed message lies in the outside-list event or
  the restriction-mismatch event;
* Proposition 10.0.1 (the outside-list event): a random edge is aligned with the Figure-8
  manifold-vs-point test through a probabilistic oracle, using that `c_{i,x}(t)` is uniform
  for uniform `x` (Proposition 4.1);
* Proposition 10.0.2 (the mismatch event): Schwartz–Zippel for the degree-`≤ (k+1)·d'`
  restricted polynomials.

The remaining sections assemble the uniform structure, the per-tuple
`LeftPointReaderLDRC`, the algorithm `section10RMLPRAlgorithm` with its structural bounds,
and the Lemma 8.1 and Lemma 8.2 outputs.
-/

namespace PCP.MRTwoQuery
open Probability
section

open DHK DHK.HadLintest

noncomputable section

/-! ## The manifold-vs-point graph (Construction 1) -/

/-- §10 left vertices `⟨i, x, y₁, y₂⟩ ∈ [N] × (F^m)³`. -/
abbrev Section10Left (F : Type) (m N : ℕ) :=
  Fin N × (Fin m → F) × (Fin m → F) × (Fin m → F)

/-- §10 right vertices: ambient points `p ∈ F^m`. -/
abbrev Section10Right (F : Type) (m : ℕ) := Fin m → F

/-- §10 edge label `(t, t₀, t₁, t₂)` with `t₀ ≠ 0` (the constraint `t ∉ {q₁,…,q_k}` is
imposed on the edge set below). -/
abbrev Section10Label (F : Type) [Zero F] := F × {t₀ : F // t₀ ≠ 0} × F × F

/-- The degree-`k` interpolating curve `c_{i,x}` through the tuple points
`x_{i,0},…,x_{i,k-1}` (at scalars `q₀,…,q_{k-1}`) and the free point `x` (at scalar `q_k`).
Built from `ppcptoInterpolatingCurve`. -/
def section10Curve {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (a : Section10Left F m N) (t : F) : Fin m → F :=
  PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1))) scalars
    (fun node : Fin (k + 1) =>
      if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) t

/-- The §10 manifold `μ_a(t,t₀,t₁,t₂) = t₀·c_{i,x}(t) + t₁·y₁ + t₂·y₂ ∈ F^m`: the
degree-`(k+1)` 4-variate manifold whose evaluation at the edge label is the
queried ambient point (the right vertex). -/
def section10Manifold {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (a : Section10Left F m N) (label : Section10Label F) : Fin m → F :=
  fun s =>
    label.2.1.1 * section10Curve scalars tuple a label.1 s +
      label.2.2.1 * a.2.2.1 s + label.2.2.2 * a.2.2.2 s

/-- The tuple associator `tup(a) = i`. -/
def section10TupleIndex {F : Type} {m N : ℕ} (a : Section10Left F m N) : Fin N := a.1

/-- The curve passes through the `j`-th tuple point at scalar `q_j` (`j < k`), the
Construction-1 tuple-evaluation property, from
`ppcptoInterpolatingCurve_eval_node`. -/
theorem section10Curve_eval_tupleNode {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) (j : Fin k) :
    section10Curve scalars tuple a (scalars j.castSucc) = tuple a.1 j := by
  have hmem : j.castSucc ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
  have hkey :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node (Finset.univ : Finset (Fin (k + 1)))
      scalars
      (fun node : Fin (k + 1) =>
        if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1)
      (hscalars.injOn) hmem
  simp only [section10Curve, hkey]
  have hlt : ((j.castSucc : Fin (k + 1)) : ℕ) < k := by
    simp only [Fin.val_castSucc]; exact j.2
  simp

/-! ### Edge type, projections, and cardinality

The §10 manifold-vs-point graph at the level of carrier types: left vertices `Section10Left`,
edge labels `Section10Label` (carrying the `t₀ ≠ 0` constraint in their subtype), and edges
`Section10Edge = left × label`.  The constraint `t ∉ {q₀,…,q_{k-1}}` (the curve nodes) is
imposed on the edge set via the fiber subtype `{e // section10EdgeLeft e = a}`, as in
`section11EdgeFiberEquiv` for §11.  The right endpoint of an edge is the manifold evaluation
`μ_a` at the label (`section10EdgeRight`). -/

/-- §10 edges: a left vertex paired with an edge label `(t, t₀, t₁, t₂)` with
`t₀ ≠ 0`.  The curve-node exclusion `t ∉ {q₀,…,q_{k-1}}` is imposed on the edge
set (the fiber subtype), not on the bare edge type, as for
`Section11HadLREdge`. -/
abbrev Section10Edge (F : Type) [Zero F] (m N _k : ℕ) : Type :=
  Section10Left F m N × Section10Label F

/-- The left endpoint of a §10 edge sample. -/
def section10EdgeLeft {F : Type} [Zero F] {m N k : ℕ}
    (e : Section10Edge F m N k) : Section10Left F m N :=
  e.1

/-- The edge label `(t, t₀, t₁, t₂)` of a §10 edge sample. -/
def section10EdgeLabel {F : Type} [Zero F] {m N k : ℕ}
    (e : Section10Edge F m N k) : Section10Label F :=
  e.2

/-- The right endpoint (queried ambient point) of a §10 edge is the manifold
evaluation `μ_a(t,t₀,t₁,t₂)` at the edge label. -/
def section10EdgeRight {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (e : Section10Edge F m N k) : Fin m → F :=
  section10Manifold scalars tuple e.1 e.2

@[simp]
theorem section10EdgeLeft_mk {F : Type} [Zero F] {m N k : ℕ}
    (a : Section10Left F m N) (label : Section10Label F) :
    section10EdgeLeft (F := F) (m := m) (N := N) (k := k) (a, label) = a :=
  rfl

@[simp]
theorem section10EdgeLabel_mk {F : Type} [Zero F] {m N k : ℕ}
    (a : Section10Left F m N) (label : Section10Label F) :
    section10EdgeLabel (F := F) (m := m) (N := N) (k := k) (a, label) = label :=
  rfl

/-- The cardinality of `Fˣ`-many nonzero scalars is `|F| - 1`. -/
theorem section10_nonzeroScalar_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {t₀ : F // t₀ ≠ 0} = Fintype.card F - 1 := by
  classical
  have hzero : Fintype.card {t₀ : F // t₀ = 0} = 1 :=
    Fintype.card_subtype_eq (0 : F)
  rw [show Fintype.card {t₀ : F // t₀ ≠ 0} =
      Fintype.card F - Fintype.card {t₀ : F // t₀ = 0} from
    Fintype.card_subtype_compl (p := fun t₀ : F => t₀ = 0)]
  rw [hzero]

/-- The §10 left-side size: `|A| = N · |F|^(3m)`. -/
@[simp]
theorem section10_left_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m N : ℕ} :
    Fintype.card (Section10Left F m N) =
      N * Fintype.card F ^ (3 * m) := by
  classical
  simp only [Section10Left, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin]
  rw [show 3 * m = m + m + m by ring, pow_add, pow_add]
  ring

/-- The §10 label-set size: `|label| = |F| · (|F|-1) · |F| · |F|`. -/
@[simp]
theorem section10_label_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Section10Label F) =
      Fintype.card F * (Fintype.card F - 1) * Fintype.card F * Fintype.card F := by
  classical
  simp only [Section10Label, Fintype.card_prod, section10_nonzeroScalar_card]
  ring

/-- Total §10 edge count `|E| = |A| · |label|` (the curve-node exclusion lives on
the fiber subtype, so the *bare* edge type is the full product). -/
@[simp]
theorem section10_edge_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ} :
    Fintype.card (Section10Edge F m N k) =
      Fintype.card (Section10Left F m N) * Fintype.card (Section10Label F) := by
  simp [Section10Edge, Fintype.card_prod]

/-- The constrained label set: labels whose `t` coordinate avoids the `k` curve
nodes `q₀,…,q_{k-1}` (the only constraint NOT already in `Section10Label`). -/
def section10ConstrainedLabel {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F) : Type :=
  {label : Section10Label F //
    label.1 ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ}

instance section10ConstrainedLabel_fintype {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (scalars : Fin (k + 1) → F) :
    Fintype (section10ConstrainedLabel scalars) := by
  unfold section10ConstrainedLabel; infer_instance

/-- Outgoing edges from a fixed left vertex `a` are exactly the constrained labels
(those with `t ∉ {q₀,…,q_{k-1}}`).  The `t₀ ≠ 0` clause is already part of the
label subtype, so the equiv only filters the curve-node exclusion, as in
`section11EdgeFiberEquiv`. -/
def section10EdgeFiberEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (a : Section10Left F m N) :
    {e : Section10Edge F m N k // section10EdgeLeft e = a ∧
        e.2.1 ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ} ≃
      section10ConstrainedLabel scalars where
  toFun e := ⟨e.1.2, e.2.2⟩
  invFun label := ⟨(a, label.1), rfl, label.2⟩
  left_inv e := by
    rcases e with ⟨e, hleft, hnode⟩
    rcases e with ⟨a', label⟩
    simp only [section10EdgeLeft] at hleft
    subst hleft
    rfl
  right_inv label := rfl

/-- The *bare* outgoing-edge fiber from a fixed left vertex `a` is exactly the full
label set (the bare edge type imposes no curve-node exclusion). -/
def section10BareEdgeFiberEquiv
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (a : Section10Left F m N) :
    {e : Section10Edge F m N k // section10EdgeLeft e = a} ≃ Section10Label F where
  toFun e := e.1.2
  invFun label := ⟨(a, label), rfl⟩
  left_inv e := by
    rcases e with ⟨e, hleft⟩
    rcases e with ⟨a', label⟩
    simp only [section10EdgeLeft] at hleft
    subst hleft
    rfl
  right_inv label := rfl

/-- The bare left-degree of the §10 graph is the full label-set cardinality
`|F|·(|F|-1)·|F|·|F|` (the curve-node exclusion is NOT on the bare edge type). -/
@[simp]
theorem section10_bareLeftDegree_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (a : Section10Left F m N) :
    Fintype.card {e : Section10Edge F m N k // section10EdgeLeft e = a} =
      Fintype.card (Section10Label F) :=
  Fintype.card_congr (section10BareEdgeFiberEquiv (F := F) (m := m) (k := k) (N := N) a)

/-- The number of *constrained* labels (`t ∉ {q₀,…,q_{k-1}}`, `t₀ ≠ 0`) is
`(|F|-k)·(|F|-1)·|F|·|F|`, when the `k` curve nodes `q₀,…,q_{k-1}` are distinct
(`hscalars` injective).  This is the §10 left degree after the curve-node
exclusion. -/
theorem section10_constrainedLabel_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    Fintype.card (section10ConstrainedLabel scalars) =
      (Fintype.card F - k) * (Fintype.card F - 1) *
        Fintype.card F * Fintype.card F := by
  classical
  -- The constrained labels split as (constrained `t`) × `t₀≠0` × `t₁` × `t₂`.
  have hnodes : (Finset.image (fun j : Fin k => scalars j.castSucc)
      (Finset.univ : Finset (Fin k))).card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.castSucc_injective k (hscalars hab)
  -- Card of the allowed `t` values (= |F| - k).
  have htcard :
      Fintype.card {t : F //
          t ∉ Finset.image (fun j : Fin k => scalars j.castSucc)
            (Finset.univ : Finset (Fin k))} = Fintype.card F - k := by
    rw [Fintype.card_subtype_compl
      (p := fun t : F => t ∈ Finset.image (fun j : Fin k => scalars j.castSucc)
        (Finset.univ : Finset (Fin k)))]
    rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, hnodes]
  -- Re-express the constrained labels as a 4-fold product subtype.
  have hequiv : section10ConstrainedLabel scalars ≃
      ({t : F //
          t ∉ Finset.image (fun j : Fin k => scalars j.castSucc)
            (Finset.univ : Finset (Fin k))} ×
        {t₀ : F // t₀ ≠ 0} × F × F) :=
    { toFun := fun label => ⟨⟨label.1.1, label.2⟩, label.1.2⟩
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun label => by rfl
      right_inv := fun p => by rfl }
  rw [Fintype.card_congr hequiv]
  simp only [Fintype.card_prod, htcard, section10_nonzeroScalar_card]
  ring

/-- When the `k` curve nodes `q₀,…,q_{k-1}` are distinct (`hscalars` injective),
the tuple arity `k` is `< |F|` (the `k` distinct nodes embed into `F`). -/
theorem section10_constrainedLabel_tupleArity_lt_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    k < Fintype.card F := by
  classical
  have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
  -- The `k+1` distinct scalars embed into `F`, so `k+1 ≤ |F|`, hence `k < |F|`.
  have hcard : Fintype.card (Fin (k + 1)) ≤ Fintype.card F :=
    Fintype.card_le_of_injective scalars hscalars
  rw [Fintype.card_fin] at hcard
  omega

/-! ### The constrained edge type (curve-node exclusion on the edge set)

The graph the reader uses is built on the constrained edge type
`section10ConstrainedEdge scalars`: edges whose label `t`-coordinate avoids the `k` curve
nodes `q₀,…,q_{k-1}`.  On the bare edge type `Section10Edge` the right degree depends on the
right vertex (the edges with `t = q_j` concentrate on the tuple points, see
`section10_rightDegreeAt_zero_ge` below); on the constrained edge set the graph is
right-regular, `rightDegreeAt b = degRight`. -/

/-- §10 *constrained* edges: bare edges whose label `t`-coordinate avoids the `k`
curve nodes `q₀,…,q_{k-1}`.  The `t₀ ≠ 0` clause is already part
of `Section10Label`; this subtype adds the curve-node exclusion. -/
def section10ConstrainedEdge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N k : ℕ} (scalars : Fin (k + 1) → F) : Type :=
  {e : Section10Edge F m N k //
    e.2.1 ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ}

instance section10ConstrainedEdge_fintype {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m N k : ℕ} (scalars : Fin (k + 1) → F) :
    Fintype (section10ConstrainedEdge (m := m) (N := N) scalars) := by
  unfold section10ConstrainedEdge; infer_instance

/-- The underlying bare edge of a §10 constrained edge. -/
def section10ConstrainedEdgeToEdge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N k : ℕ} (scalars : Fin (k + 1) → F)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Section10Edge F m N k :=
  e.1

/-- The left endpoint of a constrained §10 edge. -/
def section10ConstrainedEdgeLeft {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N k : ℕ} (scalars : Fin (k + 1) → F)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Section10Left F m N :=
  section10EdgeLeft e.1

/-- The edge label `(t, t₀, t₁, t₂)` of a constrained §10 edge. -/
def section10ConstrainedEdgeLabel {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m N k : ℕ} (scalars : Fin (k + 1) → F)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Section10Label F :=
  section10EdgeLabel e.1

/-- The right endpoint (manifold point `μ_a`) of a constrained §10 edge. -/
def section10ConstrainedEdgeRight {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Fin m → F :=
  section10EdgeRight scalars tuple e.1

/-- The constrained edge set is `Section10Left × section10ConstrainedLabel`:
each left vertex is paired with a constrained label. -/
def section10ConstrainedEdgeEquiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) :
    section10ConstrainedEdge (m := m) (N := N) scalars ≃
      Section10Left F m N × section10ConstrainedLabel scalars where
  toFun e := (e.1.1, ⟨e.1.2, e.2⟩)
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv e := by rfl
  right_inv p := by rfl

/-- The §10 constrained edge count `|E_c| = N·|F|^{3m}·(|F|−k)·(|F|−1)·|F|²`
(the §10 edge cardinality after the curve-node
exclusion), when the `k` curve nodes are distinct. -/
theorem section10_constrainedEdge_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) =
      N * Fintype.card F ^ (3 * m) *
        ((Fintype.card F - k) * (Fintype.card F - 1) *
          Fintype.card F * Fintype.card F) := by
  classical
  rw [Fintype.card_congr (section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars),
    Fintype.card_prod, section10_left_card,
    section10_constrainedLabel_card scalars hscalars]

/-- The outgoing-edge fiber from a fixed left vertex `a` in the *constrained*
edge set is exactly the constrained labels.  This is the §10 left-degree
fiber (after the curve-node exclusion). -/
def section10ConstrainedLeftFiberEquiv {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (a : Section10Left F m N) :
    {e : section10ConstrainedEdge (m := m) (N := N) scalars //
        section10ConstrainedEdgeLeft scalars e = a} ≃
      section10ConstrainedLabel scalars where
  toFun e := ⟨e.1.1.2, e.1.2⟩
  invFun label := ⟨⟨(a, label.1), label.2⟩, rfl⟩
  left_inv e := by
    rcases e with ⟨⟨⟨a', label⟩, hnode⟩, hleft⟩
    simp only [section10ConstrainedEdgeLeft, section10EdgeLeft] at hleft
    subst hleft
    rfl
  right_inv label := rfl

/-- The §10 constrained left-degree is the constrained-label cardinality
`(|F|−k)·(|F|−1)·|F|·|F|`. -/
@[simp]
theorem section10_constrainedLeftDegree_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (a : Section10Left F m N) :
    Fintype.card {e : section10ConstrainedEdge (m := m) (N := N) scalars //
        section10ConstrainedEdgeLeft scalars e = a} =
      Fintype.card (section10ConstrainedLabel scalars) :=
  Fintype.card_congr
    (section10ConstrainedLeftFiberEquiv (m := m) (k := k) (N := N) scalars a)

/-! ### The bare bipartite constraint graph

The §10 manifold-vs-point graph at the `BipartiteConstraintGraph` (Definition 6.1) level for
a fixed tuple and fixed (injective) scalar nodes, with unit alphabets `SigmaA = SigmaB = Unit`
and trivial satisfaction `sat ≡ True`.  The Reed–Muller decoded alphabets and the
`proj`/`evalPoint` structure of the `LeftTuplePointEvaluationGraph` come with the uniform
structure below.  This fixes the carriers `A = Section10Left`, `B = Section10Right`,
`Edge = Section10Edge`, `Omega = Section10Label`. -/

/-- The §10 bare bipartite constraint graph (Definition 6.1) for a fixed tuple and
fixed scalar nodes: left vertices `Section10Left`, right vertices `Section10Right`
(ambient points `F^m`), edges `Section10Edge`, labels `Section10Label`, and the
manifold-valued right map `section10EdgeRight`.  Alphabets, `sat` and `proj` are
trivial. -/
def section10BareGraph {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) :
    BipartiteConstraintGraph where
  A := Section10Left F m N
  B := Section10Right F m
  Edge := Section10Edge F m N k
  Omega := Section10Label F
  SigmaA := Unit
  SigmaB := Unit
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeEdge := inferInstance
  fintypeOmega := inferInstance
  fintypeSigmaA := inferInstance
  fintypeSigmaB := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  left := section10EdgeLeft
  right := section10EdgeRight scalars tuple
  sat := fun _ _ => True
  label := section10EdgeLabel
  proj := fun _ _ _ => ()

@[simp]
theorem section10BareGraph_left {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (e : Section10Edge F m N k) :
    (section10BareGraph scalars tuple).left e = section10EdgeLeft e :=
  rfl

@[simp]
theorem section10BareGraph_right {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (e : Section10Edge F m N k) :
    (section10BareGraph scalars tuple).right e = section10EdgeRight scalars tuple e :=
  rfl

@[simp]
theorem section10BareGraph_label {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (e : Section10Edge F m N k) :
    (section10BareGraph scalars tuple).label e = section10EdgeLabel e :=
  rfl

/-- The §10 graph is left-regular: every left vertex has the same bare degree,
namely the full label-set cardinality. -/
theorem section10BareGraph_leftDegreeAt {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) :
    (section10BareGraph scalars tuple).leftDegreeAt a =
      Fintype.card (Section10Label F) := by
  unfold BipartiteConstraintGraph.leftDegreeAt
  simp only [section10BareGraph]
  exact section10_bareLeftDegree_card (F := F) (m := m) (k := k) (N := N) a

/-! ## The low-degree-test soundness events (§10.2)

The three reader-specific events required by
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`
(`PCP.MRTwoQuery.Section10.LDTBridge`), and the three bounds matching its hypotheses:

* `coverBad`: the deterministic read-identity cover (the no-read bad event is covered by the
  outside-list event ∪ the restriction-mismatch event);
* `section10_mismatchBound`: Proposition 10.0.2, via Schwartz–Zippel on the
  degree-`≤ (k+1)·d'` 4-variate manifold-restriction polynomials;
* `section10_marginalOutsideTransfer`: Proposition 10.0.1, the manifold/oracle alignment,
  built from the deterministic `section10_outsideEvent_imp_evalEvent` and the
  random-choice marginal `section10_eventProb_randomEvent_eq_evalEvent`.

The events are stated over the read/satisfy data of a §10 edge:

* `satE : Section10Edge → Prop`: the edge is satisfied under the fixed `CA, CB`;
* `tupleReadsE : Section10Edge → D.Decoded → Prop`: the A-side tuple-read of a candidate
  message `f` (`∀ j, eval_j = f(tuple j)`);
* `pointValE : Section10Edge → F`: the B-side point value `f_B(b)` along the edge.

A candidate message `f` is read along the edge iff its A-side tuple-read holds and its point
value matches: `f_B(b) = f.1(b)`.  This is the `LeftTuplePointEvaluationGraph.EdgeReads`
shape (tuple-read ∧ point-read), so the concrete reader instantiates these predicates
directly. -/

end

/-! ### The manifold-restriction polynomial (4-variate, degree `≤ (k+1)·D`)

`f_{|μ_a}(t,t₀,t₁,t₂) = f(t₀·c_{i,x}(t) + t₁·y₁ + t₂·y₂)` as a 4-variate
polynomial.  Coordinate `s` is substituted by
`X₁·c_{i,x}(t)_s + X₂·(y₁)_s + X₃·(y₂)_s`, where the curve coordinate
`c_{i,x}(t)_s` is the degree-`≤ k` Lagrange polynomial in `t = X₀`.  Each
substituted coordinate then has degree `≤ k+1`, so restricting a degree-`≤ D`
ambient polynomial yields total degree `≤ D·(k+1)` (Schwartz–Zippel input for
Proposition 10.0.2). -/

noncomputable section

open scoped BigOperators

/-- The `s`-coordinate of the §10 manifold as a 4-variate polynomial in
`(t,t₀,t₁,t₂) = (X₀,X₁,X₂,X₃)`:
`X₁·c_{i,x}(t)_s + X₂·(y₁)_s + X₃·(y₂)_s`.  The curve
coordinate is the degree-`≤ k` Lagrange polynomial in `X₀`. -/
def section10ManifoldCoordPoly {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (a : Section10Left F m N) (s : Fin m) : MvPolynomial (Fin 4) F :=
  MvPolynomial.X 1 *
      MvPolynomial.aeval
        (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F))
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
          (Finset.univ : Finset (Fin (k + 1))) scalars
          (fun node : Fin (k + 1) =>
            if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s) +
    MvPolynomial.X 2 * MvPolynomial.C (a.2.2.1 s) +
      MvPolynomial.X 3 * MvPolynomial.C (a.2.2.2 s)

/-- The total degree of each manifold coordinate polynomial is at most `k+1`:
the curve coordinate has degree `≤ k`, multiplied by `X₁` gives `≤ k+1`; the
two linear terms have degree `≤ 1 ≤ k+1`. -/
theorem section10ManifoldCoordPoly_totalDegree_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) (s : Fin m) :
    (section10ManifoldCoordPoly scalars tuple a s).totalDegree ≤ k + 1 := by
  classical
  set curve :=
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
      (Finset.univ : Finset (Fin (k + 1))) scalars
      (fun node : Fin (k + 1) =>
        if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s with hcurve
  -- The curve coordinate has degree ≤ (k+1) - 1 = k.
  have hcurveDeg : curve.totalDegree ≤ k := by
    have h :=
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
        (Finset.univ : Finset (Fin (k + 1))) scalars
        (fun node : Fin (k + 1) =>
          if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1)
        (hscalars.injOn) s
    simpa [hcurve] using h
  -- Substituting `X 0` for the single variable preserves the degree bound.
  set curveSub :=
    MvPolynomial.aeval
      (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F)) curve with hcurveSub
  have hcurveSubDeg : curveSub.totalDegree ≤ k := by
    have hcoord :
        ∀ _i : Fin 1,
          ((fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F)) _i).totalDegree
            ≤ 1 := by
      intro _i; simp
    calc
      curveSub.totalDegree ≤ curve.totalDegree * 1 :=
        PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
          (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F)) hcoord curve
      _ ≤ k := by simpa using hcurveDeg
  -- Term `X 1 * curveSub` has degree ≤ 1 + k = k + 1.
  have hterm0 :
      (MvPolynomial.X 1 * curveSub : MvPolynomial (Fin 4) F).totalDegree ≤ k + 1 := by
    calc
      (MvPolynomial.X 1 * curveSub).totalDegree ≤
          (MvPolynomial.X 1 : MvPolynomial (Fin 4) F).totalDegree + curveSub.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + k := by
        gcongr
        · simp
      _ = k + 1 := by ring
  -- The two affine terms have degree ≤ 1 ≤ k + 1.
  have hterm1 :
      ((MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) F) *
        MvPolynomial.C (a.2.2.1 s)).totalDegree ≤ k + 1 := by
    calc
      ((MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) F) *
            MvPolynomial.C (a.2.2.1 s)).totalDegree ≤
          (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) F).totalDegree +
            (MvPolynomial.C (a.2.2.1 s) : MvPolynomial (Fin 4) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ k + 1 := by simp
  have hterm2 :
      ((MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) F) *
        MvPolynomial.C (a.2.2.2 s)).totalDegree ≤ k + 1 := by
    calc
      ((MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) F) *
            MvPolynomial.C (a.2.2.2 s)).totalDegree ≤
          (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) F).totalDegree +
            (MvPolynomial.C (a.2.2.2 s) : MvPolynomial (Fin 4) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ k + 1 := by simp
  -- Sum of three terms each of degree ≤ k+1 has degree ≤ k+1.
  show ((MvPolynomial.X 1 : MvPolynomial (Fin 4) F) * curveSub +
      MvPolynomial.X (2 : Fin 4) * MvPolynomial.C (a.2.2.1 s) +
        MvPolynomial.X (3 : Fin 4) * MvPolynomial.C (a.2.2.2 s)).totalDegree ≤ k + 1
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hterm0 hterm1)) hterm2)

/-- The §10 4-variate manifold restriction `f_{|μ_a}` of an ambient polynomial
`P`: substitute coordinate `s` by `section10ManifoldCoordPoly`. -/
def section10ManifoldRestrictionPoly {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (a : Section10Left F m N) (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin 4) F :=
  MvPolynomial.aeval (section10ManifoldCoordPoly scalars tuple a) P

/-- Restricting a degree-`≤ D` ambient polynomial to the §10 manifold yields a
4-variate polynomial of total degree `≤ D·(k+1)` (the
Schwartz–Zippel degree input for Proposition 10.0.2). -/
theorem section10ManifoldRestrictionPoly_totalDegree_le {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N)
    (P : MvPolynomial (Fin m) F) :
    (section10ManifoldRestrictionPoly scalars tuple a P).totalDegree ≤
      P.totalDegree * (k + 1) := by
  exact PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (section10ManifoldCoordPoly scalars tuple a)
    (fun s => section10ManifoldCoordPoly_totalDegree_le scalars hscalars tuple a s) P

end

/-! ### The three §10 LDT events and their bounds

A `Section10ReadData` bundle carries the per-edge data that the
fixed assignments `C_A, C_B` of Definition 6.6 induce:

* `satE e`        — "the edge `e` is satisfied" under `C_A, C_B`;
* `tupleReadsE e f`— the A-side tuple-read of a candidate function `f`
  (`∀ j, eval_j = f(tuple j)`, the `LeftComposableEvaluationGraph.VertexReads`
  condition, paper Definition 6.3);
* `pointArg e`    — the B-vertex point `b` of the edge (the manifold point `μ_a`);
* `pointVal e`    — the B-side point value `f_B(b)` along the edge.

A candidate `f : F^m → F` is *read* iff its tuple-read holds and its point value
matches (`f_B(b) = f(b)`), which is exactly `LeftTuplePointEvaluationGraph.EdgeReads`
(tuple-read ∧ point-read).  The events below match the three predicate slots of
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`. -/

/-- The per-edge read/satisfy data of a §10 RM-LPR reader under fixed assignments
`C_A, C_B` (Definition 6.6).  The concrete reader instantiates it from the
`LeftTuplePointEvaluationGraph` carrier.

The edge carrier `E` is abstract (with `[Fintype E]`); the reader uses the constrained edge
type `section10ConstrainedEdge scalars`, and the reasoning here only uses the read/satisfy
projections. -/
structure Section10ReadData (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m k N : ℕ) (E : Type) [Fintype E] where
  /-- "Edge is satisfied" under the fixed `C_A, C_B`. -/
  satE : E → Prop
  /-- A-side tuple-read of a candidate function `f`. -/
  tupleReadsE : E → (Section10Right F m → F) → Prop
  /-- The B-vertex point `b` of the edge (the manifold point `μ_a`). -/
  pointArg : E → Section10Right F m
  /-- The B-side point value `f_B(b)` along the edge. -/
  pointVal : E → F

namespace Section10ReadData

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
variable {E : Type} [Fintype E]
variable (R : Section10ReadData F m k N E)

/-- The §10 "edge reads `f`" predicate (the read condition of
Definition 6.6): the A-side tuple-read of `f` holds and the B-side point value
matches `f` at the edge's point. -/
def readsE (e : E) (f : Section10Right F m → F) : Prop :=
  R.tupleReadsE e f ∧ R.pointVal e = f (R.pointArg e)

/-- The bad event (the `edgeBad` event of
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`, i.e. the bad event of the
`listDecoding` field): the edge is satisfied yet reads none of the listed candidate messages
("satisfied although `C_A(a) ∉ {f_{j|μ_a}}`"). -/
def edgeBad (messages : List (Section10Right F m → F))
    (e : E) : Prop :=
  R.satE e ∧ ∀ f ∈ messages, ¬ R.readsE e f

/-- The outside-list event (Proposition 10.0.1): the edge is satisfied, yet the
B-side point value `f_B(b)` matches none of the listed candidate evaluations at
the point `b` ("`f_B(b) ∉ {f_1(b),…,f_l(b)}`"). -/
def outsideEvent (messages : List (Section10Right F m → F))
    (e : E) : Prop :=
  R.satE e ∧ ∀ f ∈ messages, R.pointVal e ≠ f (R.pointArg e)

/-- The restriction-mismatch event (Proposition 10.0.2): the edge is satisfied,
the B-side point value matches some listed candidate at the point `b`, yet the
A-side tuple-read fails for *every* candidate whose point value matches
("`C_A(a) ∉ {f_{j|μ_a}}` while `f_B(b) ∈ {f_j(b)}`"). -/
def mismatchEvent (messages : List (Section10Right F m → F))
    (e : E) : Prop :=
  R.satE e ∧
    (∃ f ∈ messages, R.pointVal e = f (R.pointArg e)) ∧
      ∀ f ∈ messages, R.pointVal e = f (R.pointArg e) → ¬ R.tupleReadsE e f

/-- **Proposition 10.0.1 / 10.0.2 cover (deterministic).** The no-read bad event
is covered by the outside-list event together with the restriction-mismatch
event.  This is a pure logical identity on the read structure (no probability),
matching the `coverBad` hypothesis of
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`. -/
theorem coverBad (messages : List (Section10Right F m → F))
    (e : E) :
    R.edgeBad messages e → R.outsideEvent messages e ∨ R.mismatchEvent messages e := by
  classical
  rintro ⟨hsat, hnoread⟩
  by_cases hany : ∃ f ∈ messages, R.pointVal e = f (R.pointArg e)
  · -- Some candidate matches at the point ⇒ the mismatch event.
    refine Or.inr ⟨hsat, hany, ?_⟩
    intro f hf hmatch htuple
    -- `f` is read (tuple-read ∧ point-match), contradicting the no-read hypothesis.
    exact hnoread f hf ⟨htuple, hmatch⟩
  · -- No candidate matches at the point ⇒ the outside-list event.
    refine Or.inl ⟨hsat, ?_⟩
    intro f hf hmatch
    exact hany ⟨f, hf, hmatch⟩

/-- The per-candidate "matched-yet-mismatched" event for a fixed listed
candidate `f`: the edge is satisfied, its point value matches `f` at the point,
but the A-side tuple-read of `f` fails. -/
def candidateMismatch (f : Section10Right F m → F) (e : E) : Prop :=
  R.satE e ∧ R.pointVal e = f (R.pointArg e) ∧ ¬ R.tupleReadsE e f

/-- The restriction-mismatch event is contained in the union, over the listed
candidates, of the per-candidate matched-yet-mismatched events.  This is the
deterministic reduction feeding the Schwartz–Zippel union bound of
Proposition 10.0.2. -/
theorem mismatchEvent_imp_exists_candidateMismatch
    (messages : List (Section10Right F m → F)) (e : E) :
    R.mismatchEvent messages e →
      ∃ f, f ∈ messages ∧ R.candidateMismatch f e := by
  rintro ⟨hsat, ⟨f, hf, hmatch⟩, hmis⟩
  exact ⟨f, hf, hsat, hmatch, hmis f hf hmatch⟩

/-- Union bound for Proposition 10.0.2: the mismatch-event probability is
at most the sum, over the listed candidates, of the per-candidate
matched-yet-mismatched probabilities.  The per-candidate Schwartz–Zippel
fraction (`section10_zeroProb_le`) is supplied by the concrete reader. -/
theorem eventProb_mismatchEvent_le_sum
    (messages : List (Section10Right F m → F)) :
    Probability.eventProb (fun e : E => R.mismatchEvent messages e) ≤
      ∑ f ∈ messages.toFinset,
        Probability.eventProb (fun e : E => R.candidateMismatch f e) := by
  classical
  -- The mismatch event implies the existence of a matched-yet-mismatched
  -- candidate among the finite set `messages.toFinset`.
  have hmono :
      Probability.eventProb (fun e : E => R.mismatchEvent messages e) ≤
        Probability.eventProb (fun e : E =>
          ∃ f : messages.toFinset, R.candidateMismatch (f : Section10Right F m → F) e) := by
    apply Probability.eventProb_mono
    intro e he
    obtain ⟨f, hf, hcand⟩ := R.mismatchEvent_imp_exists_candidateMismatch messages e he
    exact ⟨⟨f, by simpa using hf⟩, hcand⟩
  -- Finite union bound over the candidate subtype.
  have hunion :
      Probability.eventProb (fun e : E =>
          ∃ f : messages.toFinset, R.candidateMismatch (f : Section10Right F m → F) e) ≤
        ∑ f : messages.toFinset,
          Probability.eventProb (fun e : E =>
            R.candidateMismatch (f : Section10Right F m → F) e) :=
    Probability.eventProb_exists_le_sum
      (fun f : messages.toFinset => fun e : E =>
        R.candidateMismatch (f : Section10Right F m → F) e)
  refine hmono.trans (hunion.trans ?_)
  -- Reindex the subtype sum as a `Finset` sum.
  rw [Finset.sum_coe_sort messages.toFinset
    (fun f => Probability.eventProb (fun e : E => R.candidateMismatch f e))]

end Section10ReadData

/-! ### Schwartz–Zippel mismatch core (Proposition 10.0.2)

The probability that a fixed nonzero degree-`≤ (k+1)·d'` 4-variate polynomial
vanishes on a uniformly random label is `≤ (k+1)·d' / |F|` (Schwartz–Zippel).
For each candidate `f` whose point value matches, the difference
`C_A(a) - f_{|μ_a}` is such a polynomial; agreement at the label forces a
vanishing, so the per-candidate mismatch fraction is `≤ (k+1)·d' / |F|`.
Union-bounding over the `l ≤ 2/δ` candidates yields the
`mismatchConstant · δ` bound of Proposition 10.0.2. -/

noncomputable section

open scoped BigOperators

/-- Schwartz–Zippel core for Proposition 10.0.2: a fixed nonzero 4-variate
polynomial of total degree `≤ (k+1)·d'` vanishes on a uniformly random
`(t,t₀,t₁,t₂) ∈ F^4` with probability `≤ (k+1)·d' / |F|`. -/
theorem section10_zeroProb_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k d' : ℕ} (Q : MvPolynomial (Fin 4) F) (hQ : Q ≠ 0)
    (hdeg : Q.totalDegree ≤ (k + 1) * d') :
    Probability.eventProb (fun x : Fin 4 → F => MvPolynomial.eval x Q = 0) ≤
      ((k + 1) * d' : ℝ) / (Fintype.card F : ℝ) := by
  have h := PCP.mvPolynomial_zero_eventProb_le_degree_div_card
    (K := F) (n := 4) (d := (k + 1) * d') Q hQ hdeg
  have hcast : (((k + 1) * d' : ℕ) : ℝ) = ((k + 1) * d' : ℝ) := by push_cast; ring
  rwa [hcast] at h

/-- **Proposition 10.0.2 (mismatch bound), reduction form.** Given (i) the
per-candidate Schwartz–Zippel fraction bound `perCandidate` (each listed
candidate's matched-yet-mismatched probability is `≤ schwartzZippelFraction`),
(ii) the candidate-count bound `count` (`|messages.toFinset| ≤ listBound`), and
(iii) the absorbed-constant inequality `habsorb`
(`listBound · schwartzZippelFraction ≤ mismatchConstant · δ`), the
restriction-mismatch event probability is at most `mismatchConstant · δ`.

This is the finite-probability assembly of Proposition 10.0.2 from the
Schwartz–Zippel core `section10_zeroProb_le`: the union bound
`eventProb_mismatchEvent_le_sum` is composed with the per-candidate fraction and
the Plotkin list bound.  The concrete reader supplies (i)–(iii) for the §10 manifold
restriction (each `perCandidate` instance is an application of
`section10_zeroProb_le` to `C_A(a) - f_{|μ_a}`). -/
theorem section10_mismatchBound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} {E : Type} [Fintype E] (R : Section10ReadData F m k N E)
    (messages : List (Section10Right F m → F))
    {schwartzZippelFraction listBound mismatchConstant δ : ℝ}
    (hfrac_nonneg : 0 ≤ schwartzZippelFraction)
    (perCandidate :
      ∀ f ∈ messages.toFinset,
        Probability.eventProb (fun e : E => R.candidateMismatch f e) ≤
          schwartzZippelFraction)
    (count : (messages.toFinset.card : ℝ) ≤ listBound)
    (habsorb : listBound * schwartzZippelFraction ≤ mismatchConstant * δ) :
    Probability.eventProb (fun e : E => R.mismatchEvent messages e) ≤
      mismatchConstant * δ := by
  classical
  have hstep1 :
      Probability.eventProb (fun e : E => R.mismatchEvent messages e) ≤
        ∑ f ∈ messages.toFinset,
          Probability.eventProb (fun e : E => R.candidateMismatch f e) :=
    R.eventProb_mismatchEvent_le_sum messages
  have hstep2 :
      (∑ f ∈ messages.toFinset,
          Probability.eventProb (fun e : E => R.candidateMismatch f e)) ≤
        ∑ _f ∈ messages.toFinset, schwartzZippelFraction :=
    Finset.sum_le_sum perCandidate
  have hstep3 :
      (∑ _f ∈ messages.toFinset, schwartzZippelFraction) =
        (messages.toFinset.card : ℝ) * schwartzZippelFraction := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hstep4 :
      (messages.toFinset.card : ℝ) * schwartzZippelFraction ≤
        listBound * schwartzZippelFraction :=
    mul_le_mul_of_nonneg_right count hfrac_nonneg
  calc
    Probability.eventProb (fun e : E => R.mismatchEvent messages e) ≤
        ∑ f ∈ messages.toFinset,
          Probability.eventProb (fun e : E => R.candidateMismatch f e) := hstep1
    _ ≤ ∑ _f ∈ messages.toFinset, schwartzZippelFraction := hstep2
    _ = (messages.toFinset.card : ℝ) * schwartzZippelFraction := hstep3
    _ ≤ listBound * schwartzZippelFraction := hstep4
    _ ≤ mismatchConstant * δ := habsorb

/-! ### The §10 edge → manifold-nonzero correspondence (Proposition 10.0.1)

The reduction of Proposition 10.0.1 to the Figure-8 manifold-vs-point test runs as follows.

* `section10EdgeToManifoldNonzero` sends a §10 edge
  `e = (⟨i,x,y₁,y₂⟩, (t,t₀,t₁,t₂))` (with `t₀ ≠ 0`) to the Figure-8 nonzero manifold LDT
  sample `R' = (t₀, z := c_{i,x}(t), y₁, y₂, t₁, t₂)`.  Here `K = F` (the paper sets
  `𝕂 = 𝔽` for Lemma 8.1), so the embedded subfield directions are the field directions.
* `section10EdgeToManifoldNonzero_query`: the manifold query point of the image is the
  edge's right endpoint `μ_a(t,t₀,t₁,t₂) = section10EdgeRight e`, since the sampler's
  `t₀·z + t₁·y₁ + t₂·y₂` with `z = c_{i,x}(t)` is the §10 manifold point.
* `section10_outsideEvent_imp_manifoldNonzero`: pointwise, if a §10 edge is in the reader's
  outside-list event, then its image accepts and is in the manifold outside-list event.
  Hence `eventProb_edge(outsideEvent) ≤ eventProb_edge(E ∘ φ)`.
* `section10_curve_pushforward_eventProb_eq`: over the uniform constrained edge sample
  (`t ∉ {q₀..q_{k-1}}`, `t₀ ≠ 0`), the law of `(z,y₁,y₂,t₀,t₁,t₂)` under `φ` is the Figure-8
  nonzero sampler, i.e. `eventProb_edge(G ∘ φ) = eventProb_R G` for every manifold event
  `G`.  The proof reshapes `e ↦ ((rest),(i,t)),x`, averages over the anchor `x` using
  `section10_curve_randomAnchor_eventProb_eq` (Proposition 4.1) so that `c_{i,x}(t)` becomes
  a uniform base point `z`, drops the average over the dummy curve parameters `(i,t)`, and
  reassembles `(t₀,y₁,y₂,t₁,t₂)` and `z` into the Figure-8 sample.

Together these give the bound `eventProb_edge(outsideEvent) ≤
manifoldNonzeroOutsideListAcceptProb` of Proposition 10.0.1 for an oracle satisfying the
acceptance hypothesis of `section10_outsideEvent_imp_manifoldNonzero`; the next section
replaces that hypothesis by a probabilistic oracle.

The pushforward identity needs the constrained edge type: with edges `t = q_j` allowed, the
curve point would concentrate on the tuple points. -/

/-- **§10 edge → manifold-nonzero sample map** (`K = F`).  Sends a §10 edge
`e = (⟨i,x,y₁,y₂⟩, (t,t₀,t₁,t₂))` to the Figure-8 nonzero manifold LDT sample
`(t₀, z := c_{i,x}(t), y₁, y₂, t₁, t₂)` (oracle view together
with the trivariate parameter).  The `t₀ ≠ 0` clause of the §10 label supplies
the nonzero unit. -/
def section10EdgeToManifoldNonzero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (e : Section10Edge F m N k) :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m :=
  (Units.mk0 e.2.2.1.1 e.2.2.1.2,
    (section10Curve scalars tuple e.1 e.2.1, e.1.2.2.1, e.1.2.2.2, e.2.2.2.1,
      e.2.2.2.2))

/-- **The manifold query of the image is the §10 right endpoint.**
The Figure-8 nonzero manifold query point of `section10EdgeToManifoldNonzero e`
equals the §10 edge's right endpoint `μ_a(t,t₀,t₁,t₂) = section10EdgeRight e`:
the manifold sampler computes `t₀·z + t₁·y₁ + t₂·y₂` with
`z = c_{i,x}(t)`, exactly the §10 manifold point.  This is the geometric
identity aligning the §10 edge with the MR manifold-vs-point test. -/
theorem section10EdgeToManifoldNonzero_query {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (e : Section10Edge F m N k) :
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := F) (F := F) (m := m)
        (section10EdgeToManifoldNonzero scalars tuple e) =
      section10EdgeRight scalars tuple e := by
  classical
  funext s
  -- Unfold both sides to the coordinate sum `t₀·c(t)_s + t₁·y₁_s + t₂·y₂_s`.
  simp only [section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery,
    PCP.MRLowDegree.ReedMuller.manifoldQuery, PCP.MRLowDegree.ReedMuller.manifoldNonzeroToFull,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂, section10EdgeRight, section10Manifold,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
  -- The embedded subfield directions are the field directions (`K = F`).
  have hy₁ : PCP.MRLowDegree.ReedMuller.embeddedDirection (K := F) (F := F) (m := m) e.1.2.2.1 =
      e.1.2.2.1 := by
    funext i; simp [PCP.MRLowDegree.ReedMuller.embeddedDirection]
  have hy₂ : PCP.MRLowDegree.ReedMuller.embeddedDirection (K := F) (F := F) (m := m) e.1.2.2.2 =
      e.1.2.2.2 := by
    funext i; simp [PCP.MRLowDegree.ReedMuller.embeddedDirection]
  rw [hy₁, hy₂]

/-- **§10 curve-point uniformity**.  For one fixed tuple
index `i`, one fixed non-forced scalar `t` (avoiding the `k` curve nodes
`q₀,…,q_{k-1}`), and a uniformly random anchor point `x ∈ 𝔽^m`, the sampled
base point `c_{i,x}(t)` is uniform on `𝔽^m`: every event on `c_{i,x}(t)` has the
same probability as the same event on a uniform point.  This is
`balancedCurve_randomAnchor_eventProb_eq` (Proposition 4.1 in indexed-node
shape). -/
theorem section10_curve_randomAnchor_eventProb_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) (tuple : Fin N → Fin k → (Fin m → F))
    (i : Fin N)
    (t : {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
    (E : (Fin m → F) → Prop) [DecidablePred E] :
    Probability.eventProb (fun x : Fin m → F =>
        E (section10Curve scalars (fun j s => tuple j s)
            (i, x, (0 : Fin m → F), (0 : Fin m → F)) t.1)) =
      Probability.eventProb E := by
  classical
  -- `section10Curve` over the anchor `x` is exactly the balanced random-anchor
  -- curve; reuse the indexed-node curve uniformity (Proposition 4.1).
  exact PCP.MRAlmostLinear.balancedCurve_randomAnchor_eventProb_eq
    scalars hscalars (fun i j s => tuple i j s) i t E

/-- The curve `c_{i,x}(t)` ignores the `y₁,y₂` slots of the left vertex (it only
reads the tuple index `i` and the anchor `x`).  Used to align the §10 edge sample
with the curve-uniformity primitive (which fixes `y₁ = y₂ = 0`). -/
theorem section10Curve_indep_y {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (x y₁ y₂ : Fin m → F) (t : F) :
    section10Curve scalars tuple (i, x, y₁, y₂) t =
      section10Curve scalars tuple (i, x, (0 : Fin m → F), (0 : Fin m → F)) t :=
  rfl

/-- **The constrained §10 edge sample reshaped for the curve-uniformity
pushforward.**  A constrained edge `e = (⟨i,x,y₁,y₂⟩,(t,t₀,t₁,t₂))` (`t ∉ {q₀..q_{k-1}}`)
is reshaped to `((t₀, y₁, y₂, t₁, t₂), (i, ⟨t,hc⟩)), x)`: the manifold-rest block
`(t₀,y₁,y₂,t₁,t₂)` (everything passed through to the Figure-8 sample except the
base point `z = c_{i,x}(t)`), then the *dummy* curve parameters `(i, t)` (which the
pushed-forward event sees only through `z`), then the anchor `x`.  This isolates
`x` as the inner average for `section10_curve_randomAnchor_eventProb_eq`. -/
def section10ReshapeEquiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) :
    section10ConstrainedEdge (m := m) (N := N) scalars ≃
      ((({t₀ : F // t₀ ≠ 0} × (Fin m → F) × (Fin m → F) × F × F) ×
          (Fin N × {t : F //
            t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ})) ×
        (Fin m → F)) where
  toFun e :=
    (((e.1.2.2.1, e.1.1.2.2.1, e.1.1.2.2.2, e.1.2.2.2.1, e.1.2.2.2.2),
        (e.1.1.1, ⟨e.1.2.1, e.2⟩)),
      e.1.1.2.1)
  invFun p :=
    ⟨((p.1.2.1, p.2, p.1.1.2.1, p.1.1.2.2.1),
        (p.1.2.2.1, p.1.1.1, p.1.1.2.2.2.1, p.1.1.2.2.2.2)), p.1.2.2.2⟩
  left_inv e := by rfl
  right_inv p := by rfl

/-- **The Figure-8 nonzero manifold sample reshaped** to match the
pushed-forward §10 edge marginal: the manifold-rest block `(t₀,y₁,y₂,t₁,t₂)` first
(with `t₀` viewed as a nonzero element, paired with `Fˣ` via `Units.mk0`), then the
base point `z` last.  Re-assembles the uniform `(t₀,y₁,y₂,t₁,t₂)`-marginal with the
uniform base point produced by the curve-uniformity step. -/
def section10ManifoldReshapeEquiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ≃
      (({t₀ : F // t₀ ≠ 0} × (Fin m → F) × (Fin m → F) × F × F) × (Fin m → F)) where
  toFun R :=
    ((⟨R.1.1, R.1.ne_zero⟩, R.2.2.1, R.2.2.2.1, R.2.2.2.2.1, R.2.2.2.2.2), R.2.1)
  invFun q :=
    (Units.mk0 q.1.1.1 q.1.1.2, (q.2, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2))
  left_inv := by intro R; ext <;> simp
  right_inv := by intro q; ext <;> simp

/-- **The curve-uniformity pushforward** (Proposition 10.0.1's distributional core).
For every manifold event `G`, the probability of `G ∘ φ` over the uniform constrained §10
edge sample (`φ = section10EdgeToManifoldNonzero`, the curve-base-point map) equals the
probability of `G` over the uniform Figure-8 nonzero manifold sample.

The proof is an index chase: reshape the edge into `((rest), (i,t)), x`;
average over the anchor `x` (innermost) and apply `section10_curve_randomAnchor_eventProb_eq`
to replace `c_{i,x}(t)` by a uniform base point `z`; the residual average over the
dummy curve parameters `(i,t)` then drops (the integrand no longer depends on them);
finally re-assemble the manifold rest `(t₀,y₁,y₂,t₁,t₂)` and the uniform `z` into the
Figure-8 sample. -/
theorem section10_curve_pushforward_eventProb_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) (tuple : Fin N → Fin k → (Fin m → F))
    (hN : 0 < N)
    (G : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m → Prop) [DecidablePred G] :
    Probability.eventProb (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
        G (section10EdgeToManifoldNonzero scalars tuple e.1)) =
      Probability.eventProb G := by
  classical
  -- Reshape the edge into `((rest), (i,t)), x`.
  rw [Probability.eventProb_equiv (section10ReshapeEquiv scalars)
    (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
      G (section10EdgeToManifoldNonzero scalars tuple e.1))
    (fun p => G (section10EdgeToManifoldNonzero scalars tuple
      ((section10ReshapeEquiv scalars).symm p).1))
    (fun e => by simp only [Equiv.symm_apply_apply])]
  -- Average over the anchor `x` (innermost), then over `(rest, (i,t))`.
  rw [Probability.eventProb_prod_eq_avg_right]
  -- Curve uniformity: replace `c_{i,b}(t)` by a uniform base point `p`.
  have hstep :
      E[fun a : ({t₀ : F // t₀ ≠ 0} × (Fin m → F) × (Fin m → F) × F × F) ×
          (Fin N × {t : F //
            t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ}) =>
        Probability.eventProb fun b => G (section10EdgeToManifoldNonzero scalars tuple
          ((section10ReshapeEquiv scalars).symm (a, b)).1)] =
      E[fun a : ({t₀ : F // t₀ ≠ 0} × (Fin m → F) × (Fin m → F) × F × F) ×
          (Fin N × {t : F //
            t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ}) =>
        Probability.eventProb (fun p : Fin m → F =>
          G (Units.mk0 a.1.1.1 a.1.1.2,
            (p, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2)))] := by
    apply Probability.avg_eq_of_const
    intro a
    exact section10_curve_randomAnchor_eventProb_eq scalars hscalars tuple a.2.1
      ⟨a.2.2.1, a.2.2.2⟩
      (fun p => G (Units.mk0 a.1.1.1 a.1.1.2,
        (p, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2)))
  rw [hstep]
  -- The integrand no longer depends on the dummy curve parameters `(i,t)`; drop them.
  have avg_prod_fst :
      ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ),
        Probability.avg (fun a : α × β => f a.1) = Probability.avg f := by
    intro α β _ _ _ f
    unfold Probability.avg
    rw [Fintype.card_prod, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, Nat.cast_mul]
    have hb : (Fintype.card β : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
    field_simp
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty {t : F //
      t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ} := by
    have hlt : k < Fintype.card F :=
      section10_constrainedLabel_tupleArity_lt_card scalars hscalars
    have hcard :
        (Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ).card <
          Fintype.card F :=
      lt_of_le_of_lt Finset.card_image_le (by simpa using hlt)
    have hcard' :
        (Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ).card <
          (Finset.univ : Finset F).card := by
      simpa using hcard
    obtain ⟨t, ht⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hcard'
    exact ⟨⟨t, ht.2⟩⟩
  rw [avg_prod_fst (fun rest : {t₀ : F // t₀ ≠ 0} × (Fin m → F) × (Fin m → F) × F × F =>
    Probability.eventProb (fun p : Fin m → F =>
      G (Units.mk0 rest.1.1 rest.1.2,
        (p, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2))))]
  -- Re-assemble the manifold rest `(t₀,y₁,y₂,t₁,t₂)` with the uniform base point `z`
  -- into the Figure-8 nonzero sample: `eventProb G = avg_rest (eventProb_z (G ∘ …))`.
  rw [Probability.eventProb_equiv section10ManifoldReshapeEquiv G
    (fun q => G (section10ManifoldReshapeEquiv.symm q))
    (fun R => by simp only [Equiv.symm_apply_apply]),
    Probability.eventProb_prod_eq_avg_right]
  rfl

/-- **The pointwise edge → manifold-nonzero implication** (the deterministic half of
Proposition 10.0.1).  If a §10 edge `e` is in the reader's outside-list event (satisfied, yet
`f_B(b) ∉ {f_j(b)}`), then the Figure-8 nonzero manifold LDT sample
`φ(e) = section10EdgeToManifoldNonzero e` both accepts (the oracle answer matches `B` at the
queried point) and lies in the manifold outside-list event.

It uses only the geometric query match (`section10EdgeToManifoldNonzero_query`, `b = μ_a`)
and the two encoding identities taken as hypotheses (a satisfied edge has oracle answer
`f_B(b)`, and the reader value is the `B`-value), which the encoding of the concrete reader
supplies. -/
theorem section10_outsideEvent_imp_manifoldNonzero {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N d₀ : ℕ} {E : Type} [Fintype E]
    (R : Section10ReadData F m k N E)
    (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (toEdge : E → Section10Edge F m N k)
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (A : PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle F F m d₀)
    (candidates : Finset (MvPolynomial (Fin m) F))
    -- The reader's point argument is the edge's right endpoint `b = μ_a`.
    (hpointArg : ∀ e, R.pointArg e = section10EdgeRight scalars tuple (toEdge e))
    -- The reader's point value is the B-side field value at that point.
    (hpointVal : ∀ e, R.pointVal e = B (section10EdgeRight scalars tuple (toEdge e)))
    -- Satisfied edge ⟹ the oracle answer matches `B` at the queried point
    -- (the §10 encoding's "every edge satisfied reads `f`").
    (hsatAccept : ∀ e, R.satE e →
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue (K := F) (F := F) (m := m) A
          (section10EdgeToManifoldNonzero scalars tuple (toEdge e)) =
        B (section10EdgeRight scalars tuple (toEdge e)))
    -- The listed messages cover the manifold candidates at the queried point:
    -- a candidate `P` with `B(b) = P(b)` would give a listed `f` with `f_B(b) = f(b)`.
    (hcover : ∀ (e : Section10Edge F m N k) (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P →
        ∃ f ∈ messages, f (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P)
    (e : E) :
    R.outsideEvent messages e →
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B A
          (section10EdgeToManifoldNonzero scalars tuple (toEdge e)) ∧
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
          candidates (section10EdgeToManifoldNonzero scalars tuple (toEdge e)) := by
  classical
  rintro ⟨hsat, houtside⟩
  -- The geometric query match: `manifoldNonzeroQuery (φ e) = b = section10EdgeRight e`.
  have hquery := section10EdgeToManifoldNonzero_query scalars tuple (toEdge e)
  refine ⟨?_, ?_⟩
  · -- Acceptance: oracle answer = `B(b)` (from `hsatAccept`), and `B(query) = B(b)`.
    show PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue (K := F) (F := F) (m := m) A
        (section10EdgeToManifoldNonzero scalars tuple (toEdge e)) =
      B (PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := F) (F := F) (m := m)
          (section10EdgeToManifoldNonzero scalars tuple (toEdge e)))
    rw [hquery, hsatAccept e hsat]
  · -- Outside list: every candidate `P` disagrees with `B` at `b = query`.
    intro P hP
    rw [hquery]
    intro hagree
    -- A matching candidate would yield a listed `f` with `f_B(b) = f(b)`, but the
    -- reader's outside-list event says `f_B(b) = B(b) ≠ f(b)` for every listed `f`.
    obtain ⟨f, hf, hfval⟩ := hcover (toEdge e) P hP hagree
    have hne := houtside f hf
    rw [hpointArg e, hpointVal e] at hne
    exact hne (by rw [hfval, ← hagree])

/-! ### The §10 probabilistic oracle (Proposition 10.0.1)

The deterministic `section10_outsideEvent_imp_manifoldNonzero` above takes a hypothesis
`hsatAccept` that no deterministic oracle depending only on the view can satisfy: the
manifold oracle reads only the view `(z,y₁,y₂)`, but `z = c_{i,x}(t)` is reached from many
left vertices `a = (i,x,y₁,y₂)` carrying different `σ_a = CA(a)`.  The paper handles this
with a probabilistic oracle ("a probabilistic oracle `A` ... implicitly defined by the
procedure").

This block constructs that oracle, as in §11 (`section11ProbabilisticOracle`).  The curve is
affine in the free anchor `x`, so a `choice : view → (i,t)` recovers `x = c⁻¹·(z − offset)`
and the oracle answers with `CA(a)` restricted along the manifold.  Averaging over a random
`choice` (the marginal `eventProb_randomFunction_evalAt_event_eq_product`) gives the inline
sampler, and Theorem 18's bound for all oracles `A` applies to each fixed choice.

The first lemma is the affine recovery: at a non-forced scalar `t`, the §10 curve
`c_{i,x}(t)` is `c·x + offset` with `c ≠ 0`, so `x` is recoverable. -/

/-- The Lagrange coefficient of the free anchor node `q_k` in the §10 curve at a
scalar `t`.  Nonzero exactly when `t` avoids the `k` forced curve nodes
`q₀,…,q_{k-1}` (it may equal `q_k` itself, where the coefficient is `1`). -/
def section10CurveAnchorCoeff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F) (t : F) : F :=
  Polynomial.eval t
    (Lagrange.basis (Finset.univ : Finset (Fin (k + 1))) scalars (Fin.last k))

/-- The free-anchor coefficient is nonzero for non-forced `t` (`t ∉ {q₀,…,q_{k-1}}`):
the only non-anchor nodes are the forced scalars, which `t` avoids. -/
theorem section10CurveAnchorCoeff_ne_zero {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (t : {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) :
    section10CurveAnchorCoeff scalars t.1 ≠ 0 := by
  classical
  refine PCP.MRAlmostLinear.PpcptoRandomCurve.eval_lagrange_basis_ne_zero_of_notMem_erase
    (Finset.univ : Finset (Fin (k + 1))) scalars (fun a _ b _ hab => hscalars hab)
    (Finset.mem_univ _) ?_
  intro i _hi hineq hteq
  -- A non-anchor node `i ≠ Fin.last k` is a forced node `q_j`; `t` avoids those.
  have hlt : (i : ℕ) < k := by
    have hle : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
    have hne : (i : ℕ) ≠ k := by
      intro hval; exact hineq (Fin.ext (by simpa using hval))
    omega
  apply t.2
  unfold PCP.MRAlmostLinear.ppcptoForcedScalars
  refine Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, ?_⟩
  rw [hteq]; exact congrArg scalars (Fin.ext rfl)

/-- The offset of the §10 curve at scalar `t` (the contribution of the fixed
tuple nodes `q₀,…,q_{k-1}`).  Together with `section10CurveAnchorCoeff`, this
expresses the curve as the affine image `coeff·x + offset` of the free anchor
`x = a.2.1`. -/
def section10CurveOffset {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) (t : F) :
    Fin m → F :=
  fun s =>
    ∑ u ∈ (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k),
      (if hnode : (u : ℕ) < k then tuple a.1 ⟨u, hnode⟩ else a.2.1) s *
        Polynomial.eval t (Lagrange.basis (Finset.univ : Finset (Fin (k + 1))) scalars u)

/-- **The §10 curve is affine in the free anchor `x = a.2.1`.**  At every scalar `t`,
`c_{i,x}(t) = section10CurveAnchorCoeff·x + section10CurveOffset`, with
`section10CurveAnchorCoeff ≠ 0` for non-forced `t`.  So given the view base point
`z = c_{i,x}(t)`, the anchor is `x = coeff⁻¹·(z − offset)`; the paper's "for a uniformly
distributed `x`, `c_{i,x}(t)` is uniform" runs through this affine bijection. -/
theorem section10Curve_eq_anchorCoeff_smul_add_offset {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) (t : F) :
    section10Curve scalars tuple a t =
      section10CurveAnchorCoeff scalars t • a.2.1 +
        section10CurveOffset scalars tuple a t := by
  classical
  have hnode :
      (fun node : Fin (k + 1) =>
          if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) =
        (fun u : Fin (k + 1) =>
          if u = Fin.last k then a.2.1
          else if hnode : (u : ℕ) < k then tuple a.1 ⟨u, hnode⟩ else a.2.1) := by
    funext node
    by_cases hlast : node = Fin.last k
    · subst node
      simp [Fin.last]
    · have hlt : (node : ℕ) < k := by
        have hle : (node : ℕ) ≤ k := Nat.le_of_lt_succ node.isLt
        have hne : (node : ℕ) ≠ k := fun hval => hlast (Fin.ext (by simpa using hval))
        omega
      simp [hlast, hlt]
  have haffine :=
    PCP.MRAlmostLinear.PpcptoRandomCurve.ppcptoAnchorCurve_eq_smul_add_indexed
      (K := F) (σ := Fin m)
      (nodes := (Finset.univ : Finset (Fin (k + 1)))) (coord := scalars)
      (anchor := Fin.last k) (Finset.mem_univ _)
      (fixedPoint := fun u : Fin (k + 1) =>
        if hnode : (u : ℕ) < k then tuple a.1 ⟨u, hnode⟩ else a.2.1)
      (anchorPoint := a.2.1) (t := t)
  unfold section10Curve
  rw [hnode, haffine]
  funext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, section10CurveAnchorCoeff,
    section10CurveOffset, mul_comm]

/-- The §10 curve offset depends only on the tuple index `a.1`, not on the free
anchor `a.2.1` (every node in the sum is a forced node `q_j`, `j < k`).  This
makes the view-recovery `x = coeff⁻¹·(z − offset(i,t))` well-defined from `(i,t)`
and the view base point `z` alone. -/
theorem section10CurveOffset_indep_anchor {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (x x' y₁ y₂ y₁' y₂' : Fin m → F)
    (t : F) :
    section10CurveOffset scalars tuple (i, x, y₁, y₂) t =
      section10CurveOffset scalars tuple (i, x', y₁', y₂') t := by
  classical
  unfold section10CurveOffset
  funext s
  apply Finset.sum_congr rfl
  intro u hu
  have hune : u ≠ Fin.last k := (Finset.mem_erase.mp hu).1
  have hlt : (u : ℕ) < k := by
    have hle : (u : ℕ) ≤ k := Nat.le_of_lt_succ u.isLt
    have hne : (u : ℕ) ≠ k := fun hval => hune (Fin.ext (by simpa using hval))
    omega
  simp [hlt]

/-- **The free anchor recovered from the view base point.**  Given
the tuple index `i`, a non-forced scalar `t`, and the curve base point
`z = c_{i,x}(t)`, this returns the unique anchor `x` (the affine bijection of
`section10Curve_eq_anchorCoeff_smul_add_offset`). -/
def section10AnchorOfView {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (t : F) (z : Fin m → F) :
    Fin m → F :=
  (section10CurveAnchorCoeff scalars t)⁻¹ •
    (z - section10CurveOffset scalars tuple (i, (0 : Fin m → F),
      (0 : Fin m → F), (0 : Fin m → F)) t)

/-- The anchor recovery is a left inverse of `x ↦ c_{i,x}(t)` for non-forced `t`:
recovering from `c_{i,x}(t)` returns `x`.  This affine bijection underlies the uniformity of
the curve point and the probabilistic-oracle alignment. -/
theorem section10AnchorOfView_curve {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N)
    (t : {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) (x y₁ y₂ : Fin m → F) :
    section10AnchorOfView scalars tuple i t.1
        (section10Curve scalars tuple (i, x, y₁, y₂) t.1) = x := by
  classical
  have hcoeff : section10CurveAnchorCoeff scalars t.1 ≠ 0 :=
    section10CurveAnchorCoeff_ne_zero scalars hscalars t
  unfold section10AnchorOfView
  rw [section10Curve_eq_anchorCoeff_smul_add_offset]
  rw [section10CurveOffset_indep_anchor scalars tuple i x (0 : Fin m → F) y₁ y₂
    (0 : Fin m → F) (0 : Fin m → F) t.1]
  -- `coeff⁻¹ • (coeff • x + offset − offset) = x`.
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcoeff, one_smul]

/-- The `Fin 4 → Fin 3` substitution that fixes the curve parameter `t` in
coordinate `0` and reindexes `(X₁,X₂,X₃) ↦ (X₀,X₁,X₂)`.  Restricting a 4-variate
polynomial along it yields the trivariate local oracle polynomial
`p*(t₀,t₁,t₂) = CA(a)(t,t₀,t₁,t₂)`. -/
def section10FixCurveParam {F : Type} [Field F] (t : F) :
    Fin 4 → MvPolynomial (Fin 3) F :=
  fun i =>
    if i = 0 then MvPolynomial.C t
    else if i = 1 then MvPolynomial.X 0
    else if i = 2 then MvPolynomial.X 1
    else MvPolynomial.X 2

/-- Each coordinate of `section10FixCurveParam` has total degree `≤ 1` (a constant
or a single variable), so restriction never raises degree. -/
theorem section10FixCurveParam_totalDegree_le {F : Type} [Field F] (t : F) (i : Fin 4) :
    (section10FixCurveParam (F := F) t i).totalDegree ≤ 1 := by
  unfold section10FixCurveParam
  by_cases h0 : i = 0
  · simp [h0, MvPolynomial.totalDegree_C]
  · by_cases h1 : i = 1
    · simp [h1, MvPolynomial.totalDegree_X]
    · by_cases h2 : i = 2
      · simp [h2, MvPolynomial.totalDegree_X]
      · simp [h0, h1, h2, MvPolynomial.totalDegree_X]

/-- The 4-vector `(t, t₀, t₁, t₂)` obtained by prepending the curve parameter `t`
to the trivariate parameter `(t₀,t₁,t₂)`.  This is the §10 label point at which
the oracle answer must match the source word. -/
def section10ParamPrepend {F : Type} (t : F) (params : Fin 3 → F) : Fin 4 → F :=
  fun i =>
    if i = 0 then t
    else if i = 1 then params 0
    else if i = 2 then params 1
    else params 2

/-- Evaluating the curve-parameter restriction of `P` at `(t₀,t₁,t₂)` recovers
`P` at the 4-vector `(t,t₀,t₁,t₂)` — exactly the §10 label point.  This is the
identity behind acceptance: the oracle answer equals `CA(a)` read at the label. -/
theorem section10FixCurveParam_eval {F : Type} [Field F]
    (t : F) (params : Fin 3 → F) (P : MvPolynomial (Fin 4) F) :
    MvPolynomial.eval params
        (MvPolynomial.aeval (section10FixCurveParam (F := F) t) P) =
      MvPolynomial.eval (section10ParamPrepend (F := F) t params) P := by
  classical
  rw [← MvPolynomial.aeval_eq_eval (section10ParamPrepend (F := F) t params),
    ← MvPolynomial.aeval_eq_eval params, MvPolynomial.comp_aeval_apply]
  have hsub :
      (fun i : Fin 4 => MvPolynomial.aeval params (section10FixCurveParam (F := F) t i)) =
        section10ParamPrepend (F := F) t params := by
    funext i
    fin_cases i <;>
      simp [section10FixCurveParam, section10ParamPrepend, MvPolynomial.aeval_X]
  rw [hsub]

/-- **The §10 probabilistic manifold oracle** (the §10 analog of
`section11ProbabilisticOracle`).  At a manifold view `(z,y₁,y₂)`, a `choice` function picks a
tuple index `i` and a non-forced scalar `t`; the left vertex `a = (i, x, y₁, y₂)` is
reconstructed by recovering the free anchor `x = section10AnchorOfView i t z` (the affine curve
bijection); the oracle answers with the trivariate restriction
`p*(t₀,t₁,t₂) = polyOf(a)(t,t₀,t₁,t₂)` (the curve parameter `t` fixed,
`section10FixCurveParam`).

`polyOf` is the per-left-vertex decoded 4-variate polynomial (e.g. the witness of
`CA(a) : Σ_A.Decoded`), with a uniform degree bound `≤ d'`; the oracle inherits
that bound through `section10FixCurveParam_totalDegree_le`. -/
def section10ProbabilisticOracle {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
      Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) :
    PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle F F m d' where
  poly := fun view =>
    let i := (choice view).1
    let t := ((choice view).2 : F)
    let a : Section10Left F m N :=
      (i, section10AnchorOfView scalars tuple i t view.1, view.2.1, view.2.2)
    MvPolynomial.aeval (section10FixCurveParam (F := F) t) (polyOf a)
  degree_le := by
    intro view
    refine le_trans
      (PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
        (section10FixCurveParam (F := F) _)
        (fun i => section10FixCurveParam_totalDegree_le (F := F) _ i) (polyOf _)) ?_
    simpa using hdeg _

/-- **The oracle answer at a nonzero manifold sample.**  Reading
the probabilistic oracle at sample `R` returns `polyOf(a)` evaluated at the
4-vector `(t, t₀, t₁, t₂)` — the §10 label point — where `(i,t)` is the choice at
`R`'s view and `a` is the recovered left vertex.  This is the algebraic core of
the acceptance alignment (`p*(t₀,t₁,t₂) = CA(a)(t,t₀,t₁,t₂)`). -/
theorem section10ProbabilisticOracle_value {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
      Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
    (R : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m) :
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue (K := F) (F := F) (m := m)
        (section10ProbabilisticOracle scalars tuple polyOf hdeg choice) R =
      MvPolynomial.eval
        (section10ParamPrepend
          (F := F) ((choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)).2 : F)
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam R))
        (polyOf
          ((choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)).1,
            section10AnchorOfView scalars tuple
              (choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)).1
              ((choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)).2 : F)
              (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).1,
            (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).2.1,
            (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).2.2)) := by
  classical
  unfold PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue section10ProbabilisticOracle
  simp only
  rw [section10FixCurveParam_eval]

/-- **The edge-consistent acceptance value.**  If the oracle's `choice` returns the edge's
own tuple index and scalar at the view of the pushed-forward sample `φ(e)` (the §10 edge `e`
mapped by `section10EdgeToManifoldNonzero`), then the oracle answer equals `polyOf(e.1)` read
at the §10 label point `(t,t₀,t₁,t₂)`.  When `polyOf(a)` is the decoded `CA(a)`, this is the
§10 `proj`, so a satisfied edge is accepted; this replaces the hypothesis `hsatAccept`
(the anchor recovery `section10AnchorOfView_curve` pins the recovered vertex to the edge's
own `a`). -/
theorem section10ProbabilisticOracle_value_of_edgeConsistent {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) (tuple : Fin N → Fin k → (Fin m → F))
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
      Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
    (e : Section10Edge F m N k)
    (ht : e.2.1 ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars)
    (hchoice :
      choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e)) =
        (e.1.1, ⟨e.2.1, ht⟩)) :
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue (K := F) (F := F) (m := m)
        (section10ProbabilisticOracle scalars tuple polyOf hdeg choice)
        (section10EdgeToManifoldNonzero scalars tuple e) =
      MvPolynomial.eval
        (section10ParamPrepend (F := F) e.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10EdgeToManifoldNonzero scalars tuple e)))
        (polyOf e.1) := by
  classical
  rw [section10ProbabilisticOracle_value scalars tuple polyOf hdeg choice]
  -- The view of `φ(e)` is `(c_{i,x}(t), y₁, y₂)`; the choice returns `(i, t)`.
  have hview :
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e) =
        (section10Curve scalars tuple e.1 e.2.1, e.1.2.2.1, e.1.2.2.2) := by
    simp [section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.manifoldNonzeroView_eq,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂]
  rw [hchoice]
  -- The recovered anchor is the edge's own free point `x = e.1.2.1`.
  have hanchor :
      section10AnchorOfView scalars tuple e.1.1 e.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10EdgeToManifoldNonzero scalars tuple e)).1 = e.1.2.1 := by
    rw [hview]
    -- `view.1 = c_{i,x}(t)` and the anchor recovery left-inverts the curve.
    have := section10AnchorOfView_curve scalars hscalars tuple e.1.1
      ⟨e.2.1, ht⟩ e.1.2.1 e.1.2.2.1 e.1.2.2.2
    simpa [section10Curve_indep_y] using this
  -- Reassemble the recovered left vertex as the edge's own `a`.
  have ha :
      ((e.1.1 : Fin N),
        section10AnchorOfView scalars tuple e.1.1 e.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10EdgeToManifoldNonzero scalars tuple e)).1,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e)).2.1,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e)).2.2) = e.1 := by
    rw [hanchor, hview]
  rw [ha]

/-! ### The §10 random-choice marginal

The §10 analog of the §11 chain
`section11_eventProb_inlineReadOutsideHeavyCandidates_le_two_delta`.

The averaging lemma is `eventProb_randomFunction_evalAt_event_eq_product`, instantiated at
`X := ManifoldLDTView F F m`, `Y := Section10OracleChoiceValue` (the hidden `(i,t)`),
`Z := ManifoldLDTNonzeroSample F F m`, `index := manifoldNonzeroView`.

The vertex `a` is never recovered deterministically from the view: `(i,t)` is the summed
product coordinate of the marginal and is carried explicitly.  Per-fiber consistency is the
equivalence `section10EdgeChoiceEquiv`, sending each constrained edge to its own
`(sample, (i,t))`; the curve base point `z = c_{i,x}(t)` is an affine bijection of the
anchor `x`. -/

/-- The §10 hidden oracle choice value `(i, t)` (the §11 analog
`Section11OracleChoiceValue`): a tuple index together with a non-forced scalar. -/
abbrev Section10OracleChoiceValue (F : Type) [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (N : ℕ) :=
  Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}

/-- **The curve recovers the view base point.**  For a non-forced
`t`, the curve `c_{i,x}(t)` evaluated at the anchor recovered from a base point `z`
returns `z`: the anchor recovery `section10AnchorOfView` is a *right* inverse of the
affine curve `x ↦ c_{i,x}(t)` (companion of the left inverse
`section10AnchorOfView_curve`).  This is the bijectivity that makes the edge ↔
`(sample, (i,t))` factorization an equivalence. -/
theorem section10Curve_anchorOfView {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N)
    (t : {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) (z y₁ y₂ : Fin m → F) :
    section10Curve scalars tuple
        (i, section10AnchorOfView scalars tuple i t.1 z, y₁, y₂) t.1 = z := by
  classical
  have hcoeff : section10CurveAnchorCoeff scalars t.1 ≠ 0 :=
    section10CurveAnchorCoeff_ne_zero scalars hscalars t
  rw [section10Curve_eq_anchorCoeff_smul_add_offset]
  rw [section10CurveOffset_indep_anchor scalars tuple i
    (section10AnchorOfView scalars tuple i t.1 z) (0 : Fin m → F) y₁ y₂
    (0 : Fin m → F) (0 : Fin m → F) t.1]
  unfold section10AnchorOfView
  rw [smul_smul, mul_inv_cancel₀ hcoeff, one_smul, sub_add_cancel]

/-- **The §10 constrained edge factors as `(sample, (i,t))`.**  A constrained edge
`e = (⟨i,x,y₁,y₂⟩,(t,t₀,t₁,t₂))` is in bijection with the pair of
  * the Figure-8 nonzero manifold sample `φ(e) = (t₀, c_{i,x}(t), y₁, y₂, t₁, t₂)`, and
  * its own hidden choice value `(i, t)`,
because for a fixed `(i,t)` the curve `x ↦ c_{i,x}(t)` is an affine bijection of the
free anchor (`section10AnchorOfView_curve` / `section10Curve_anchorOfView`).

This is the §10 analog of `section11LinTestInlineSampleEquiv`.  The `(i,t)` coordinate is the
second product factor, so the vertex `a` is never recovered from the manifold view. -/
def section10EdgeChoiceEquiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) :
    section10ConstrainedEdge (m := m) (N := N) scalars ≃
      PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
        Section10OracleChoiceValue F scalars N where
  toFun e :=
    (section10EdgeToManifoldNonzero scalars tuple e.1,
      (e.1.1.1, ⟨e.1.2.1, e.2⟩))
  invFun p :=
    ⟨((p.2.1, section10AnchorOfView scalars tuple p.2.1 p.2.2.1 p.1.2.z,
        p.1.2.y₁, p.1.2.y₂),
      (p.2.2.1, ⟨p.1.1.1, p.1.1.ne_zero⟩, p.1.2.t₁, p.1.2.t₂)),
      p.2.2.2⟩
  left_inv e := by
    rcases e with ⟨⟨⟨i, x, y₁, y₂⟩, ⟨t, ⟨t₀, ht₀⟩, t₁, t₂⟩⟩, hc⟩
    have ht : t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars := by
      simpa [PCP.MRAlmostLinear.ppcptoForcedScalars] using hc
    -- The base point of `φ(e)` is `c_{i,x}(t)`; its anchor recovers `x`.
    have hanchor :
        section10AnchorOfView scalars tuple i t
            (section10Curve scalars tuple (i, x, y₁, y₂) t) = x := by
      have := section10AnchorOfView_curve scalars hscalars tuple i ⟨t, ht⟩ x y₁ y₂
      simpa [section10Curve_indep_y] using this
    apply Subtype.ext
    simp only [section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂, hanchor,
      Units.val_mk0]
  right_inv p := by
    rcases p with ⟨R, ⟨i, t, ht⟩⟩
    -- The recovered anchor pushes back to the same base point `z = R.2.z`.
    have hz :
        section10Curve scalars tuple
            (i, section10AnchorOfView scalars tuple i t R.2.z, (0 : Fin m → F),
              (0 : Fin m → F)) t = R.2.z := by
      have := section10Curve_anchorOfView scalars hscalars tuple i ⟨t, ht⟩
        R.2.z R.2.y₁ R.2.y₂
      simpa [section10Curve_indep_y] using this
    cases R with
    | mk u rest =>
      cases rest with
      | mk z rest2 =>
        simp only [PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z] at hz
        ext <;>
          simp [section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z,
            PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂,
            PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂,
            section10Curve_indep_y, congrFun hz]

/-- **The manifold accept ∧ outside event with the choice value inlined** (the §10 analog
of `section11RandomOracleEvalReadOutsideEvent`).  At a manifold sample `R` and a fixed choice
value `(i,t)`, the constructed oracle answers `polyOf(a)` at the §10 label point
(where `a = (i, anchorOfView i t R.z, y₁, y₂)`), and the event asserts that this
answer matches `B` at the manifold query and that `R` lies outside the candidate
list.  This is the per-sample content the probabilistic oracle reads, with `(i,t)` carried
explicitly. -/
def section10RandomOracleEvalReadOutsideEvent {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (_hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (sample : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
      Section10OracleChoiceValue F scalars N) : Prop :=
  let R := sample.1
  let i := sample.2.1
  let t := (sample.2.2 : F)
  let a : Section10Left F m N :=
    (i, section10AnchorOfView scalars tuple i t (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).1,
      (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).2.1,
      (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R).2.2)
  (MvPolynomial.eval
      (section10ParamPrepend (F := F) t (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam R))
      (polyOf a) =
    B (PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := F) (F := F) (m := m) R)) ∧
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B candidates R

/-- For a fixed choice-function oracle, the manifold accept ∧ outside event at `R`
only uses the choice made at `R`'s view, and is the inlined eval event (the §10 analog of
`section11ProbabilisticOracle_lineEvent_iff_evalEvent`), by
`section10ProbabilisticOracle_value`. -/
theorem section10ProbabilisticOracle_event_iff_evalEvent {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
      Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
    (R : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m) :
    (PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B
        (section10ProbabilisticOracle scalars tuple polyOf hdeg choice) R ∧
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
        candidates R) ↔
      section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg candidates
        (R, choice (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)) := by
  unfold PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts
    section10RandomOracleEvalReadOutsideEvent
  rw [section10ProbabilisticOracle_value scalars tuple polyOf hdeg choice]

/-- The non-forced-scalar subtype is nonempty when the `k` curve nodes are distinct
(`k < |F|`), so there is room for a non-node scalar.  Reuses the count argument from
`section10_curve_pushforward_eventProb_eq`. -/
theorem section10_choiceValue_nonempty {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} := by
  classical
  have hlt : k < Fintype.card F :=
    section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  have hcard :
      (PCP.MRAlmostLinear.ppcptoForcedScalars scalars).card < Fintype.card F := by
    rw [PCP.MRAlmostLinear.ppcptoForcedScalars_card scalars hscalars]; exact hlt
  have hcard' :
      (PCP.MRAlmostLinear.ppcptoForcedScalars scalars).card < (Finset.univ : Finset F).card := by
    simpa using hcard
  obtain ⟨t, ht⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcard'
  exact ⟨⟨t, ht.2⟩⟩

/-- **The §10 random-choice marginal** (the analog of the §11 marginal step in the proof of
`section11_eventProb_inlineReadOutsideHeavyCandidates_le_two_delta`).  The constructed
probabilistic oracle's manifold accept ∧ outside event, sampled over a uniform random choice
function `choice` together with a uniform manifold sample `R`, has the same probability as
the inlined eval event sampled over an independent uniform `(R, (i,t))`.

The hidden `(i,t)` is marginalized out of the uniform random function `choice`, by
`eventProb_randomFunction_evalAt_event_eq_product` instantiated at
`X := ManifoldLDTView`, `Y := ChoiceValue`, `Z := ManifoldLDTNonzeroSample`,
`index := manifoldNonzeroView`.  The sampled index is not injective (several left vertices
share a view), which is the case the lemma handles. -/
theorem section10_eventProb_randomEvent_eq_evalEvent {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {m k N d' : ℕ} [Nonempty (Fin N)]
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (fun s :
        (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
            Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
          PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B
          (section10ProbabilisticOracle scalars tuple polyOf hdeg s.1) s.2 ∧
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
          candidates s.2) =
      Probability.eventProb (fun s :
        PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
          Section10OracleChoiceValue F scalars N =>
        section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg
          candidates s) := by
  classical
  have : Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} :=
    section10_choiceValue_nonempty scalars hscalars
  -- Rewrite the random event as the eval event evaluated at the sampled choice.
  have hpoint :
      (fun s :
          (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
              Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
            PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B
            (section10ProbabilisticOracle scalars tuple polyOf hdeg s.1) s.2 ∧
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
            candidates s.2) =
        fun s =>
          section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg
            candidates
            (s.2, s.1 (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView s.2)) := by
    funext s
    exact propext
      (section10ProbabilisticOracle_event_iff_evalEvent scalars tuple B polyOf hdeg
        candidates s.1 s.2)
  rw [hpoint]
  exact
    eventProb_randomFunction_evalAt_event_eq_product
      (X := PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m)
      (Y := Section10OracleChoiceValue F scalars N)
      (Z := PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m)
      (fun R => PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)
      (fun R cv =>
        section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg
          candidates (R, cv))

/-- **The §10 outside event implies the inlined eval event with the edge's own `(i,t)`.**
This is the deterministic half of the marginal transfer (the analog of
`section10_outsideEvent_imp_manifoldNonzero` for the constructed eval event, whose choice
value `(i,t)` is carried by the edge).  The oracle reads `polyOf(e.1)` at the §10 label point
because the choice value `(e's i, e's t)` recovers the edge's own anchor
(`section10AnchorOfView_curve`).

On a satisfied edge the answer `polyOf(e.1)` at the label equals `B(b)` by the encoding
identity `hencoding`; the outside-list half is the candidate-cover argument. -/
theorem section10_outsideEvent_imp_evalEvent {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N d' : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) (tuple : Fin N → Fin k → (Fin m → F))
    (R : Section10ReadData F m k N (section10ConstrainedEdge (m := m) (N := N) scalars))
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hpointArg : ∀ e, R.pointArg e = section10EdgeRight scalars tuple e.1)
    (hpointVal : ∀ e, R.pointVal e = B (section10EdgeRight scalars tuple e.1))
    (hencoding : ∀ (e : section10ConstrainedEdge (m := m) (N := N) scalars), R.satE e →
      MvPolynomial.eval
        (section10ParamPrepend (F := F) e.1.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10EdgeToManifoldNonzero scalars tuple e.1)))
        (polyOf e.1.1) =
        B (section10EdgeRight scalars tuple e.1))
    (hcover : ∀ (e : Section10Edge F m N k) (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P →
        ∃ f ∈ messages, f (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars)
    (he2 : e.1.2.1 ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars) :
    R.outsideEvent messages e →
      section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg candidates
        (section10EdgeToManifoldNonzero scalars tuple e.1, (e.1.1.1, ⟨e.1.2.1, he2⟩)) := by
  classical
  rintro ⟨hsat, houtside⟩
  -- The query of `φ(e)` is the edge's right endpoint `b = μ_a`.
  have hquery := section10EdgeToManifoldNonzero_query scalars tuple e.1
  -- The recovered left vertex (built from the edge's own `(i,t)`) is `e.1.1`.
  have hview :
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e.1) =
        (section10Curve scalars tuple e.1.1 e.1.2.1, e.1.1.2.2.1, e.1.1.2.2.2) := by
    simp [section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.manifoldNonzeroView_eq,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂]
  have hanchor :
      section10AnchorOfView scalars tuple e.1.1.1 e.1.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10EdgeToManifoldNonzero scalars tuple e.1)).1 = e.1.1.2.1 := by
    rw [hview]
    have := section10AnchorOfView_curve scalars hscalars tuple e.1.1.1
      ⟨e.1.2.1, he2⟩ e.1.1.2.1 e.1.1.2.2.1 e.1.1.2.2.2
    simpa [section10Curve_indep_y] using this
  have ha :
      ((e.1.1.1 : Fin N),
        section10AnchorOfView scalars tuple e.1.1.1 e.1.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10EdgeToManifoldNonzero scalars tuple e.1)).1,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e.1)).2.1,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10EdgeToManifoldNonzero scalars tuple e.1)).2.2) = e.1.1 := by
    rw [hanchor, hview]
  refine ⟨?_, ?_⟩
  · -- Acceptance: the inlined answer is `polyOf(e.1.1)` at the label = `B(b) = B(query)`.
    show MvPolynomial.eval
        (section10ParamPrepend (F := F) e.1.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10EdgeToManifoldNonzero scalars tuple e.1)))
        (polyOf _) = B (PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := F) (F := F) (m := m)
            (section10EdgeToManifoldNonzero scalars tuple e.1))
    rw [ha, hquery]
    exact hencoding e hsat
  · -- Outside list: every candidate disagrees with `B` at `b = query`.
    intro P hP
    rw [hquery]
    intro hagree
    obtain ⟨f, hf, hfval⟩ := hcover e.1 P hP hagree
    have hne := houtside f hf
    rw [hpointArg e, hpointVal e] at hne
    exact hne (by rw [hfval, ← hagree])

/-- **Proposition 10.0.1, with the choice averaged.**  The §10 edge outside-list event
probability is bounded by the average, over a uniform random choice function `choice`, of
the constructed probabilistic oracle's Figure-8 nonzero LDT outside-list acceptance
probability.

The hidden `(i,t)` is summed over its fiber (the `Probability.avg (fun choice => …)` on the
right), with per-fiber consistency from `section10EdgeChoiceEquiv` (each edge carries its own
`(i,t)`); no acceptance or recovery hypothesis is needed.  The chain is
  edge-outside  ≤  evalEvent over `(R,(i,t))`        [equiv, `section10_outsideEvent_imp_evalEvent`]
              =  randomEvent over `(choice,R)`        [marginal `…_randomEvent_eq_evalEvent`]
              =  AVG_choice  acceptProb(oracle choice). [`eventProb_prod_eq_avg_left`]
Theorem 18, which holds for every oracle `A`, bounds each `acceptProb(oracle choice)` by
`errorConstant·δ`, hence the average too. -/
theorem section10_marginalOutsideTransfer {F : Type} [Field F]
    [Fintype F] [DecidableEq F] [Fintype Fˣ] {m k N d' : ℕ} [Nonempty (Fin N)]
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (R : Section10ReadData F m k N (section10ConstrainedEdge (m := m) (N := N) scalars))
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10Left F m N → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hpointArg : ∀ e, R.pointArg e = section10EdgeRight scalars tuple e.1)
    (hpointVal : ∀ e, R.pointVal e = B (section10EdgeRight scalars tuple e.1))
    (hencoding : ∀ (e : section10ConstrainedEdge (m := m) (N := N) scalars), R.satE e →
      MvPolynomial.eval
        (section10ParamPrepend (F := F) e.1.2.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10EdgeToManifoldNonzero scalars tuple e.1)))
        (polyOf e.1.1) =
        B (section10EdgeRight scalars tuple e.1))
    (hcover : ∀ (e : Section10Edge F m N k) (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P →
        ∃ f ∈ messages, f (section10EdgeRight scalars tuple e) =
          MvPolynomial.eval (section10EdgeRight scalars tuple e) P) :
    Probability.eventProb (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
        R.outsideEvent messages e) ≤
      Probability.avg (fun choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
          Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := F) (F := F) (m := m) B
          (section10ProbabilisticOracle scalars tuple polyOf hdeg choice)
          candidates) := by
  classical
  have : Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} :=
    section10_choiceValue_nonempty scalars hscalars
  set equiv := section10EdgeChoiceEquiv scalars hscalars tuple with hequiv_def
  -- Re-express the edge outside event over `(R,(i,t))`.
  have hstep1 :
      Probability.eventProb (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
          R.outsideEvent messages e) =
        Probability.eventProb (fun s :
            PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
              Section10OracleChoiceValue F scalars N =>
          R.outsideEvent messages (equiv.symm s)) :=
    Probability.eventProb_equiv equiv
      (fun e => R.outsideEvent messages e)
      (fun s => R.outsideEvent messages (equiv.symm s))
      (fun e => by simp only [Equiv.symm_apply_apply])
  -- The outside event implies the inlined eval event with the edge's
  -- own `(i,t)` (carried by the equiv image), by `section10_outsideEvent_imp_evalEvent`.
  have hstep2 :
      Probability.eventProb (fun s :
          PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
            Section10OracleChoiceValue F scalars N =>
          R.outsideEvent messages (equiv.symm s)) ≤
        Probability.eventProb (fun s :
          PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
            Section10OracleChoiceValue F scalars N =>
          section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg
            candidates s) := by
    refine Probability.eventProb_mono ?_
    intro s hout
    have he2 : (equiv.symm s).1.2.1 ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars := by
      have := (equiv.symm s).2
      simpa [PCP.MRAlmostLinear.ppcptoForcedScalars] using this
    have himp :=
      section10_outsideEvent_imp_evalEvent scalars hscalars tuple R messages B polyOf
        hdeg candidates hpointArg hpointVal hencoding hcover (equiv.symm s) he2 hout
    -- The equiv image of `equiv.symm s` is `s`, so the eval event lands at `s`.
    have hkey :
        (section10EdgeToManifoldNonzero scalars tuple (equiv.symm s).1,
            ((equiv.symm s).1.1.1, ⟨(equiv.symm s).1.2.1, he2⟩)) = s := by
      have hkey0 :
          (section10EdgeToManifoldNonzero scalars tuple (equiv.symm s).1,
              ((equiv.symm s).1.1.1, ⟨(equiv.symm s).1.2.1, (equiv.symm s).2⟩)) = s := by
        change equiv (equiv.symm s) = s
        exact Equiv.apply_symm_apply equiv s
      simpa using hkey0
    rwa [hkey] at himp
  -- The eval event probability equals the random-event probability.
  have hstep3 :
      Probability.eventProb (fun s :
          PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m ×
            Section10OracleChoiceValue F scalars N =>
          section10RandomOracleEvalReadOutsideEvent scalars tuple B polyOf hdeg
            candidates s) =
        Probability.eventProb (fun s :
            (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
                Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
              PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B
            (section10ProbabilisticOracle scalars tuple polyOf hdeg s.1) s.2 ∧
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
            candidates s.2) :=
    (section10_eventProb_randomEvent_eq_evalEvent scalars hscalars tuple B polyOf hdeg
      candidates).symm
  -- Peel the choice into a per-choice average of accept probs.
  have hstep4 :
      Probability.eventProb (fun s :
          (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
              Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
            PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample F F m =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := F) (F := F) (m := m) B
            (section10ProbabilisticOracle scalars tuple polyOf hdeg s.1) s.2 ∧
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := F) (F := F) (m := m) B
            candidates s.2) =
        Probability.avg (fun choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
            Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
            (K := F) (F := F) (m := m) B
            (section10ProbabilisticOracle scalars tuple polyOf hdeg choice)
            candidates) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    rfl
  rw [hstep1]
  exact hstep2.trans (hstep3.trans hstep4).le

end

/-! ## RM encoding maps

The input-specific encoding maps of Construction 1, packaged below into the per-tuple
`LeftPointReaderLDRC` whose `listDecoding` field comes from the soundness events through
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`.

The §10 alphabets are concrete Reed–Muller `FunctionDomain`s:

* `Σ_A = reedMullerFunctionDomain F 4 ((k+1)·d) d'`, the dimension-`4` manifold alphabet
  (encoding degree `(k+1)·d`, decoding degree `d'`), whose decoded messages are
  degree-`≤ d'` 4-variate polynomial evaluation tables;
* `Σ_B`, the B-side point value: the paper's `Σ_B` over `{1}`, represented here by the field
  value in `F` through the association `pointAssoc := id`.

The encoding maps below are the evaluation maps used by `proj`, `eval` and `evalp`
(Construction 1).  They are stated for the manifold-restriction polynomial so that the
algorithm can use the degree bound `section10ManifoldRestrictionPoly_totalDegree_le`. -/

noncomputable section

open scoped BigOperators

/-- The §10 label `(t,t₀,t₁,t₂)` as an evaluation point in `F^4 = Fin 4 → F`
(`label(e) = (t,t₀,t₁,t₂) ∈ Ω = F^w`, `w = 4`). -/
def section10LabelPoint {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (label : Section10Label F) : Fin 4 → F :=
  fun i => if i = 0 then label.1
           else if i = 1 then label.2.1.1
           else if i = 2 then label.2.2.1
           else label.2.2.2

/-- The tuple-node evaluation point `p_j = (q_j, 1, 0, 0) ∈ F^4` ("the tuple `tup(a)` is on
the manifold `μ_a` in positions `p_1,…,p_k`").  Here `q_j = scalars j.castSucc` is the `j`-th
curve node. -/
def section10TupleNodePoint {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F) (j : Fin k) : Fin 4 → F :=
  fun i => if i = 0 then scalars j.castSucc
           else if i = 1 then (1 : F)
           else 0

/-- The `s`-coordinate of the §10 manifold polynomial, evaluated at the
tuple-node point `p_j = (q_j, 1, 0, 0)`, recovers the curve coordinate
`c_{i,x}(q_j)_s`, which by the interpolation property equals the `j`-th tuple
coordinate `(tuple a.1 j) s`. -/
theorem section10ManifoldCoordPoly_eval_tupleNode {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N) (j : Fin k)
    (s : Fin m) :
    MvPolynomial.eval (section10TupleNodePoint scalars j)
        (section10ManifoldCoordPoly scalars tuple a s) =
      (tuple a.1 j) s := by
  classical
  -- The node point sends `X 0 ↦ q_j`, `X 1 ↦ 1`, `X 2 ↦ 0`, `X 3 ↦ 0`.
  have h0 : section10TupleNodePoint scalars j (0 : Fin 4) = scalars j.castSucc := by
    simp [section10TupleNodePoint]
  have h1 : section10TupleNodePoint scalars j (1 : Fin 4) = (1 : F) := by
    simp [section10TupleNodePoint]
  have h2 : section10TupleNodePoint scalars j (2 : Fin 4) = (0 : F) := by
    simp [section10TupleNodePoint]
  have h3 : section10TupleNodePoint scalars j (3 : Fin 4) = (0 : F) := by
    simp [section10TupleNodePoint]
  -- Evaluate: `1 · (curve coord at q_j) + 0 + 0`.
  have hcurve :
      MvPolynomial.eval (fun _ : Fin 1 => scalars j.castSucc)
          (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
            (Finset.univ : Finset (Fin (k + 1))) scalars
            (fun node : Fin (k + 1) =>
              if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s) =
        (tuple a.1 j) s := by
    have hmem : j.castSucc ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
    have hkey :=
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_eval_node
        (Finset.univ : Finset (Fin (k + 1))) scalars
        (fun node : Fin (k + 1) =>
          if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1)
        (hscalars.injOn) hmem s
    rw [hkey]
    have hlt : ((j.castSucc : Fin (k + 1)) : ℕ) < k := by
      simp only [Fin.val_castSucc]; exact j.2
    simp
  simp only [section10ManifoldCoordPoly, map_add, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, h1, h2, h3]
  -- `aeval (fun _ => X 0)` then `eval node` evaluates the single-variable curve at `q_j`.
  have : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F))
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
          (Finset.univ : Finset (Fin (k + 1))) scalars
          (fun node : Fin (k + 1) =>
            if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s)) =
      MvPolynomial.eval (fun _ : Fin 1 => scalars j.castSucc)
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
          (Finset.univ : Finset (Fin (k + 1))) scalars
          (fun node : Fin (k + 1) =>
            if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s) := by
    rw [← MvPolynomial.aeval_eq_eval (section10TupleNodePoint scalars j),
      MvPolynomial.comp_aeval_apply,
      ← MvPolynomial.aeval_eq_eval (fun _ : Fin 1 => scalars j.castSucc)]
    congr 1
    ext i
    fin_cases i
    simp [h0]
  rw [this, hcurve]
  ring

/-- **RM left restriction encoder.** Restrict the degree-`≤ d` source
polynomial `P` to the §10 manifold `μ_a`, yielding the degree-`≤ (k+1)·d`
4-variate decoded message `C_A(a) = f_{|μ_a}` (Construction-1
`Encoding`).  The witness uses `section10ManifoldRestrictionPoly` and its degree
bound, landing in the dimension-`4` decoding-degree-`d'` RM target alphabet. -/
def section10LeftRestrictionEncoded {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    (reedMullerFunctionDomain F 4 ((k + 1) * d) d' hdd').Decoded :=
  reedMullerDecodedEval hdd'
    (section10ManifoldRestrictionPoly scalars tuple a P)
    (le_trans
      (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple a P)
      (by
        calc P.totalDegree * (k + 1) ≤ d * (k + 1) := by
              exact Nat.mul_le_mul_right _ hP
          _ = (k + 1) * d := by ring
          _ ≤ d' := hdd'))

/-- **RM projection map.** `proj(a, σ_a, ξ) = σ_a(ξ)`:
the projected B-alphabet value is the manifold polynomial `σ_a` (a `Σ_A`-decoded
degree-`≤ d'` 4-variate evaluation table) read at the label point
`ξ = (t,t₀,t₁,t₂) ∈ F^4`.  Here `σ_a` is presented as its 4-variate evaluation
table; the projection is the table read at `section10LabelPoint`. -/
def section10Proj {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (σ_a : (Fin 4 → F) → F) (label : Section10Label F) : F :=
  σ_a (section10LabelPoint label)

@[simp]
theorem section10Proj_apply {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (σ_a : (Fin 4 → F) → F) (label : Section10Label F) :
    section10Proj σ_a label = σ_a (section10LabelPoint label) :=
  rfl

/-- **RM tuple evaluator.** `eval(a, σ_a)_j = σ_a(p_j)`:
the `j`-th tuple evaluation is the manifold polynomial `σ_a` read at the
tuple-node point `p_j = (q_j, 1, 0, 0) ∈ F^4`.  By the curve-node identity
`section10Curve_eval_tupleNode`, `μ_a(p_j) = c_{i,x}(q_j) = x_{i,j} = tuple a.1 j`,
so this evaluates the source polynomial at the `j`-th tuple point when `σ_a` is
the manifold restriction. -/
def section10Eval {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F)
    (σ_a : (Fin 4 → F) → F) (j : Fin k) : F :=
  σ_a (section10TupleNodePoint scalars j)

@[simp]
theorem section10Eval_apply {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F)
    (σ_a : (Fin 4 → F) → F) (j : Fin k) :
    section10Eval scalars σ_a j = σ_a (section10TupleNodePoint scalars j) :=
  rfl

/-- **RM point evaluator.** `evalp(b, σ_b) = f_B(b)`:
with `pointAssoc = id` on `F^m`, the point evaluation is the field value the
B-side decoded message takes at the point.  Here a B-side decoded message is a
`Section10Right`-indexed field function (the source `D.Decoded` evaluation
table), so the point value is the table read at the point. -/
def section10PointEval {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (σ_b : Section10Right F m → F) (b : Section10Right F m) : F :=
  σ_b b

@[simp]
theorem section10PointEval_apply {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (σ_b : Section10Right F m → F) (b : Section10Right F m) :
    section10PointEval σ_b b = σ_b b :=
  rfl

/-- **Encoding correctness (tuple read).** Evaluating the manifold restriction
of `P` at the `j`-th tuple-node point recovers `P` evaluated at the `j`-th tuple
coordinate `x_{i,j} = tuple a.1 j` ("every edge `e` is satisfied
and reads `f`").  This is the `eval` half of the Construction-1 `Encoding`. -/
theorem section10ManifoldRestrictionPoly_eval_tupleNode {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N)
    (P : MvPolynomial (Fin m) F) (j : Fin k) :
    MvPolynomial.eval (section10TupleNodePoint scalars j)
        (section10ManifoldRestrictionPoly scalars tuple a P) =
      MvPolynomial.eval (tuple a.1 j) P := by
  classical
  rw [section10ManifoldRestrictionPoly,
    ← MvPolynomial.aeval_eq_eval (section10TupleNodePoint scalars j),
    MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.aeval_eq_eval (tuple a.1 j)]
  have hfun :
      (fun s => MvPolynomial.aeval (section10TupleNodePoint scalars j)
          (section10ManifoldCoordPoly scalars tuple a s)) =
        (tuple a.1 j) := by
    funext s
    rw [MvPolynomial.aeval_eq_eval]
    exact section10ManifoldCoordPoly_eval_tupleNode scalars hscalars tuple a j s
  rw [hfun]

/-- **Encoding correctness (point read).** Evaluating the manifold restriction of
`P` at the label point recovers `P` evaluated at the manifold point
`μ_a(t,t₀,t₁,t₂)` — the right-vertex point `b = section10EdgeRight` of the edge
(the `evalp` / point half of the `Encoding`).  This shows the
projected restriction value matches the source polynomial's value at the queried
point, so the encoding reads `f` along every edge. -/
theorem section10ManifoldRestrictionPoly_eval_labelPoint {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (a : Section10Left F m N)
    (P : MvPolynomial (Fin m) F) (label : Section10Label F) :
    MvPolynomial.eval (section10LabelPoint label)
        (section10ManifoldRestrictionPoly scalars tuple a P) =
      MvPolynomial.eval (section10Manifold scalars tuple a label) P := by
  classical
  rw [section10ManifoldRestrictionPoly,
    ← MvPolynomial.aeval_eq_eval (section10LabelPoint label),
    MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.aeval_eq_eval (section10Manifold scalars tuple a label)]
  have hfun :
      (fun s => MvPolynomial.aeval (section10LabelPoint label)
          (section10ManifoldCoordPoly scalars tuple a s)) =
        section10Manifold scalars tuple a label := by
    funext s
    -- The manifold coordinate poly evaluated at the label point is the manifold's
    -- `s`-coordinate `t₀·c(t)_s + t₁·y₁_s + t₂·y₂_s = μ_a(label)_s`.
    rw [MvPolynomial.aeval_eq_eval]
    have h0 : section10LabelPoint label (0 : Fin 4) = label.1 := by
      simp [section10LabelPoint]
    have h1 : section10LabelPoint label (1 : Fin 4) = label.2.1.1 := by
      simp [section10LabelPoint]
    have h2 : section10LabelPoint label (2 : Fin 4) = label.2.2.1 := by
      simp [section10LabelPoint]
    have h3 : section10LabelPoint label (3 : Fin 4) = label.2.2.2 := by
      simp [section10LabelPoint]
    -- The curve coordinate substitution `aeval (fun _ => X 0)` evaluated at the
    -- label point evaluates the single-variable curve at `t = label.1`.
    have hcurveSub :
        MvPolynomial.eval (section10LabelPoint label)
            (MvPolynomial.aeval
              (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 4) F))
              (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
                (Finset.univ : Finset (Fin (k + 1))) scalars
                (fun node : Fin (k + 1) =>
                  if hnode : (node : ℕ) < k then tuple a.1 ⟨node, hnode⟩ else a.2.1) s)) =
          section10Curve scalars tuple a label.1 s := by
      rw [← MvPolynomial.aeval_eq_eval (section10LabelPoint label),
        MvPolynomial.comp_aeval_apply, section10Curve,
        PCP.MRAlmostLinear.ppcptoInterpolatingCurve,
        ← MvPolynomial.aeval_eq_eval (fun _ : Fin 1 => label.1)]
      congr 1
      ext i
      fin_cases i
      simp [MvPolynomial.aeval_X, h0]
    simp only [section10ManifoldCoordPoly, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, h1, h2, h3, hcurveSub, section10Manifold]
  rw [hfun]

end

/-! ## The per-tuple `LeftPointReaderLDRC`

The §10 manifold-vs-point graph as the per-tuple `LeftPointReaderLDRC` of Construction 1,
over the concrete Reed–Muller alphabets:

* source `D = reedMullerFunctionDomain F m d d'`;
* left alphabet `Σ_A = reedMullerFunctionDomain F 4 ((k+1)·d) d'` (the dimension-`4`
  manifold alphabet, encoding degree `(k+1)·d`, decoding degree `d'`);
* right alphabet `Target = Σ_B = fieldValueFunctionDomain F` (the paper's one-point
  field-value domain, Def 7.2).

The graph maps are the encoding maps above: `tupleIndex = section10TupleIndex`, `proj`
evaluates the manifold polynomial at the label point (`section10Proj`), `eval` evaluates it at
the tuple-node points (`section10Eval`), `point = id` and `evalPoint = section10PointEval` (the
field-value read).  The `listDecoding` field comes from the soundness events through
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`, with the three reader hypotheses
`outsideTransfer`, `mismatchBound`, `coverBad` and the Theorem 18 package. -/

noncomputable section

open scoped BigOperators

/-- The §10 left alphabet `Σ_A`: the dim-`4` Reed–Muller domain with encoding
degree `(k+1)·d` and decoding degree `d'` (Construction 1, "Alphabets"). -/
abbrev section10SigmaA {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (k d d' : ℕ) (hkdd' : (k + 1) * d ≤ d') : FunctionDomain :=
  reedMullerFunctionDomain F 4 ((k + 1) * d) d' hkdd'

/-- The §10 source domain `D = reedMullerFunctionDomain F m d d'`. -/
abbrev section10SourceDomain {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m d d' : ℕ) (hdd' : d ≤ d') : FunctionDomain :=
  reedMullerFunctionDomain F m d d' hdd'

/-- The §10 right alphabet `Σ_B = Target`: the one-point field-value domain. -/
abbrev section10Target {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    FunctionDomain :=
  fieldValueFunctionDomain F

/-- The §10 base bipartite constraint graph at the decoded-alphabet level
(`ComposableConstraintGraph Σ_A Σ_B`, Definition 6.5).  Left vertices, right
vertices (ambient points), edges and labels are the carriers above; `sat ≡ True`
(Construction 1), and `proj a σ ξ = fieldValueDecoded (σ.1(ξ))` evaluates the
manifold polynomial `σ` at the label point. -/
def section10ComposableGraph {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) :
    ComposableConstraintGraph (section10SigmaA (F := F) k d d' hkdd') (section10Target (F := F)) where
  A := Section10Left F m N
  B := Section10Right F m
  Edge := section10ConstrainedEdge (m := m) (N := N) scalars
  Omega := Section10Label F
  fintypeA := inferInstance
  fintypeB := inferInstance
  fintypeEdge := inferInstance
  fintypeOmega := inferInstance
  decEqA := inferInstance
  decEqB := inferInstance
  left := section10ConstrainedEdgeLeft scalars
  right := section10ConstrainedEdgeRight scalars tuple
  sat := fun _ _ => True
  label := section10ConstrainedEdgeLabel scalars
  proj := fun _ σ ξ => fieldValueDecoded (section10Proj σ.1 ξ)

/-- **Right-vertex determinacy for the point reader.**  In the §10 RM-LPR (point reader)
graph, the right endpoint of a constrained edge `e` is a function of its `(left e, label e)`
pair alone: `right e = μ_{left e}(label e)`, the manifold evaluated at the label point.  The
§10 edge is its `(left, label)` pair (`Edge = Left × Label`, with the curve-node exclusion
attached as a `Subtype` proof that the right map ignores), so the right map
`section10ConstrainedEdgeRight = section10Manifold ∘ (left, label)` reads only those two
components.  This determinacy fails for an arbitrary `ComposableConstraintGraph`, and holds
by `rfl` for the §10 point reader. -/
theorem section10ComposableGraph_right_eq_manifold_of_left_label {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (e : (section10ComposableGraph d d' hkdd' scalars tuple).Edge) :
    (section10ComposableGraph d d' hkdd' scalars tuple).right e =
      section10Manifold scalars tuple
        ((section10ComposableGraph d d' hkdd' scalars tuple).left e)
        ((section10ComposableGraph d d' hkdd' scalars tuple).label e) :=
  rfl

/-- **Right-vertex determinacy, factored form.**  The §10 right map factors through
`(left, label)`: any two constrained edges with the same `(left, label)` pair (even with
different curve-node-exclusion proofs) have the same right vertex.  Equivalently,
`right e = g (left e) (label e)` with `g a ξ := μ_a(ξ)`. -/
theorem section10ComposableGraph_right_determined {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (tuple : Fin N → Fin k → (Fin m → F))
    (e₁ e₂ : (section10ComposableGraph d d' hkdd' scalars tuple).Edge)
    (hleft : (section10ComposableGraph d d' hkdd' scalars tuple).left e₁ =
      (section10ComposableGraph d d' hkdd' scalars tuple).left e₂)
    (hlabel : (section10ComposableGraph d d' hkdd' scalars tuple).label e₁ =
      (section10ComposableGraph d d' hkdd' scalars tuple).label e₂) :
    (section10ComposableGraph d d' hkdd' scalars tuple).right e₁ =
      (section10ComposableGraph d d' hkdd' scalars tuple).right e₂ := by
  rw [section10ComposableGraph_right_eq_manifold_of_left_label,
    section10ComposableGraph_right_eq_manifold_of_left_label, hleft, hlabel]

/-- The §10 left composable evaluation graph (Definition 6.5, left form): the
base graph (over the constrained edge type) plus the tuple associator
`tupleIndex a = i` and the tuple evaluator `eval a σ j = σ.1(p_j)`
(`section10Eval`).  The left-degree regularity follows from
`section10_constrainedLeftDegree_card` (the constrained left degree
`|section10ConstrainedLabel|`), and the tuple-index regularity
from the `(F^m)^3`-fiber count. -/
def section10LeftComposableGraph {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) :
    LeftComposableEvaluationGraph
      (section10SourceDomain m d d' (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'))
      (section10SigmaA (F := F) k d d' hkdd') (section10Target (F := F)) k N tuple where
  graph := section10ComposableGraph d d' hkdd' scalars tuple
  tupleIndex := fun a => section10TupleIndex a
  eval := fun _a σ j => section10Eval (F := F) scalars σ.1 j
  evaluatorDegree := Fintype.card (section10ConstrainedLabel scalars)
  tupleMultiplicity := Fintype.card ((Fin m → F) × (Fin m → F) × (Fin m → F))
  tupleMultiplicity_pos := by
    classical
    have : Nonempty ((Fin m → F) × (Fin m → F) × (Fin m → F)) := by
      refine ⟨⟨0, 0, 0⟩⟩
    exact Fintype.card_pos
  evaluatorDegree_eq := by
    intro a
    -- The §10 constrained left degree is the constrained-label cardinality
    -- (the left degree after the curve-node exclusion).
    show ComposableConstraintGraph.leftDegreeAt _ a = _
    unfold ComposableConstraintGraph.leftDegreeAt
    exact section10_constrainedLeftDegree_card (F := F) (m := m) (k := k) (N := N)
      scalars a
  tupleIndex_regular := by
    intro i
    -- Pin the subtype `Fintype` instance to the one inferred by the typing rules
    -- (`instDecidableEqFin`-based), so `Fintype.card_congr` elaborates against it.
    let : Fintype {a : (section10ComposableGraph d d' hkdd' scalars tuple).A //
        section10TupleIndex a = i} :=
      @Subtype.fintype _ _ (fun a => instDecidableEqFin N (section10TupleIndex a) i)
        (section10ComposableGraph d d' hkdd' scalars tuple).fintypeA
    -- Fibres of `tupleIndex = a.1` are the `(x,y₁,y₂) ∈ (F^m)³` factors.
    refine Fintype.card_congr ?_
    exact
      { toFun := fun a => a.1.2
        invFun := fun p => ⟨(i, p), rfl⟩
        left_inv := by
          rintro ⟨⟨i', p⟩, hi⟩
          simp only [section10TupleIndex] at hi
          subst hi
          rfl
        right_inv := by intro p; rfl }

/-- The §10 right degree `degright = (|A|/|B|)·degleft = N·|F|^{2m}·degleft`
(Construction-1 "Right degree").  Here `degleft` is the
constrained left degree `(|F|−k)·(|F|−1)·|F|·|F|` (the curve-node exclusion lives
on the edge set), so `degRight` is `N·|F|^{2m}·|section10ConstrainedLabel|`. -/
def section10RightDegree {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (m N : ℕ) (scalars : Fin (k + 1) → F) : ℕ :=
  N * Fintype.card F ^ (2 * m) * Fintype.card (section10ConstrainedLabel scalars)

/-! ### The bare-edge right degree depends on `b`

`LeftTuplePointEvaluationGraph.pointDegree_eq` demands the exact, `b`-independent equality
`rightDegreeAt b = pointDegree`.  For the bare edge type (`Section10Edge`, where `t` ranges
over all of `F`) this equality is false: for `t = q_j` (`j < k`) the curve value
`c_{i,x}(q_j) = tuple i j` is constant in `x`, so the edges `(⟨i,x,y₁,y₂⟩, (q_j, t₀, 0, 0))`
all hit the single point `t₀ · tuple i j`.  The lemma below shows this for the zero tuple
over the bare graph (`section10BareGraph`): it injects `Section10Left × {t₀ ≠ 0}` (the
`(q₀, t₀, 0, 0)` edges, all with right endpoint `0`) into the `b = 0` fiber, giving
`rightDegreeAt 0 ≥ N·|F|^{3m}·(|F|−1)`, which exceeds the right-degree constant once `m ≥ 4`.

This is why the reader's graph (`section10TuplePointGraph`) is built on the constrained edge
type `section10ConstrainedEdge scalars`, which imposes `t ∉ {q₀,…,q_{k-1}}` on the edge set
and removes the `t = q_j` edges.  Over the constrained edges the right regularity
`rightDegreeAt b = section10RightDegree m N scalars = N·|F|^{2m}·|section10ConstrainedLabel|`
holds. -/

/-- **The bare graph is not right-regular.**  For the zero tuple, the `b = 0` fiber of the
§10 bare bipartite graph (`section10BareGraph`, whose edge type is the full `Section10Edge`,
without the curve-node exclusion) contains an injected copy of `Section10Left × {t₀ ≠ 0}`
(the `(q₀, t₀, 0, 0)` edges, all of which map to the right endpoint `0`).  Hence
`rightDegreeAt 0 ≥ N·|F|^{3m}·(|F|−1)`, which exceeds the right-degree constant once `m ≥ 4`.
So the curve-node exclusion has to be imposed on the edge set; the reader's graph
(`section10TuplePointGraph`) uses the constrained edge type. -/
theorem section10_rightDegreeAt_zero_ge
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hk : 0 < k) :
    N * Fintype.card F ^ (3 * m) * (Fintype.card F - 1) ≤
      (section10BareGraph (N := N) scalars
          (fun _ _ => (0 : Fin m → F))).rightDegreeAt
        (0 : Section10Right F m) := by
  classical
  set tuple : Fin N → Fin k → (Fin m → F) := fun _ _ => (0 : Fin m → F) with htuple
  -- Injection `Section10Left × {t₀≠0} ↪ {e // section10EdgeRight tuple e = 0}`.
  have hinj :
      Fintype.card (Section10Left F m N × {t₀ : F // t₀ ≠ 0}) ≤
        Fintype.card {e : Section10Edge F m N k //
          section10EdgeRight scalars tuple e = (0 : Section10Right F m)} := by
    refine Fintype.card_le_of_injective
      (fun p =>
        ⟨(p.1, (scalars (⟨0, hk⟩ : Fin k).castSucc, p.2, 0, 0)), ?_⟩) ?_
    · -- `μ_a(q₀, t₀, 0, 0) = t₀ · c_{i,x}(q₀) + 0 + 0 = t₀ · tuple i 0 = 0`.
      show section10EdgeRight scalars tuple
        (p.1, (scalars (⟨0, hk⟩ : Fin k).castSucc, p.2, 0, 0)) = 0
      funext s
      simp only [section10EdgeRight, section10Manifold]
      rw [section10Curve_eval_tupleNode scalars hscalars tuple p.1 ⟨0, hk⟩]
      simp [htuple]
    · -- Distinct `(a, t₀)` give distinct edges (the label `t₀` slot is injective).
      rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨ha, _, ht, _⟩ := h
      subst ha
      subst ht
      rfl
  -- Compute `|Section10Left × {t₀≠0}| = N·|F|^{3m}·(|F|−1)`.
  have hcard :
      Fintype.card (Section10Left F m N × {t₀ : F // t₀ ≠ 0}) =
        N * Fintype.card F ^ (3 * m) * (Fintype.card F - 1) := by
    rw [Fintype.card_prod, section10_left_card, section10_nonzeroScalar_card]
  unfold BipartiteConstraintGraph.rightDegreeAt
  simp only [section10BareGraph]
  show N * Fintype.card F ^ (3 * m) * (Fintype.card F - 1) ≤
      Fintype.card {e : Section10Edge F m N k //
        section10EdgeRight scalars tuple e = (0 : Section10Right F m)}
  rw [← hcard]
  exact hinj

/-! ### The Lagrange free-point bijection and the right-degree count

The graph's right map is `μ_a(label)_s = t₀·c_{i,x}(t)_s + t₁·y₁_s + t₂·y₂_s`.
For a fixed left tuple index `i`, a fixed constrained label `(t,t₀,t₁,t₂)`
(`t ∉ {q₀,…,q_{k-1}}`, `t₀ ≠ 0`), the map `(x,y₁,y₂) ↦ μ_a` is a surjection onto
`F^m` whose every fiber has size exactly `|F|^{2m}` (the `(y₁,y₂)` factors are
free, and for each `(y₁,y₂)` there is exactly one `x` because `x ↦ c_{i,x}(t)` is
an `F`-affine bijection of `F^m`).  The affine bijectivity rests on the
free-node Lagrange basis value `L_k(t) = eval_t(basis univ scalars q_k)` being
nonzero, which holds for every constrained `t` (it equals `1` when `t = q_k` and
is a nonzero `nodal·weight·inv` value otherwise). -/

/-- The free-node Lagrange basis coefficient `L_k(t) = eval_t(ℓ_{q_k})`: the value
at the curve parameter `t` of the Lagrange basis polynomial attached to the FREE
node `q_k = scalars (Fin.last k)`.  It is the coefficient of the free point `x` in
the affine map `x ↦ c_{i,x}(t)`. -/
def section10FreeBasisCoeff {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (t : F) : F :=
  Polynomial.eval t (Lagrange.basis (Finset.univ : Finset (Fin (k + 1))) scalars
    (Fin.last k))

/-- **Free-node basis nonvanishing.** For a constrained curve
parameter `t ∉ {q₀,…,q_{k-1}}` (with the `k+1` nodes distinct), the free-node
Lagrange basis value `L_k(t)` is nonzero.  When `t = q_k` it equals `1`
(`eval_basis_self`); otherwise `t` avoids all nodes, so the basis value is a
nonzero `nodal·weight·inv` product. -/
theorem section10FreeBasisCoeff_ne_zero {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) {t : F}
    (ht : t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ) :
    section10FreeBasisCoeff scalars t ≠ 0 := by
  classical
  unfold section10FreeBasisCoeff
  by_cases htlast : t = scalars (Fin.last k)
  · -- `t = q_k`: the free-node basis value is `1`.
    subst htlast
    rw [Lagrange.eval_basis_self hscalars.injOn (Finset.mem_univ _)]
    exact one_ne_zero
  · -- `t ≠ q_k` and `t ∉ {q₀,…,q_{k-1}}`, so `t ≠ q_j` for all nodes `j`.
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), t ≠ scalars j := by
      intro j _
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', hj'⟩ | hjlast
      · subst hj'
        intro hcontra
        exact ht (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hcontra.symm⟩)
      · subst hjlast; exact htlast
    rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ (Fin.last k))
      (hall (Fin.last k) (Finset.mem_univ _))]
    refine mul_ne_zero ?_ ?_
    · -- `nodal univ scalars` is nonzero at `t` since `t` avoids all nodes.
      rw [Lagrange.eval_nodal]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro j hj
      exact sub_ne_zero_of_ne (hall j hj)
    · refine mul_ne_zero ?_ ?_
      · exact Lagrange.nodalWeight_ne_zero hscalars.injOn (Finset.mem_univ _)
      · exact inv_ne_zero (sub_ne_zero_of_ne (htlast))

/-- **The affine form of the curve in the free point `x`.** The §10
curve coordinate is `c_{i,x}(t)_s = (∑_{node ≠ q_k} r(node)_s · ℓ_node(t)) +
x_s · L_k(t)`, where the first summand is independent of the free point `x` (it
only involves the tuple-node values `r(node) = tuple i ⟨node⟩` for `node ≠ q_k`).
This isolates `x_s · L_k(t)` as the `x`-dependent part. -/
theorem section10Curve_affine_in_freePoint {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (x y₁ y₂ : Fin m → F)
    (t : F) (s : Fin m) :
    section10Curve scalars tuple (i, x, y₁, y₂) t s =
      (∑ node ∈ (Finset.univ.erase (Fin.last k)),
          (if hnode : (node : ℕ) < k then tuple i ⟨node, hnode⟩ else x) s *
            Polynomial.eval t (Lagrange.basis Finset.univ scalars node)) +
        x s * section10FreeBasisCoeff scalars t := by
  classical
  unfold section10Curve PCP.MRAlmostLinear.ppcptoInterpolatingCurve
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial section10FreeBasisCoeff
  rw [MvPolynomial.eval_toMvPolynomial, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last k))]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Fin.val_last, lt_irrefl,
    dite_eq_right, not_false_iff]
  rw [add_comm]

/-- **The free-point difference identity.** Changing only the free
point `x → x'` shifts the curve by `(x_s − x'_s) · L_k(t)` in coordinate `s`. -/
theorem section10Curve_freePoint_sub {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (x x' y₁ y₂ y₁' y₂' : Fin m → F)
    (t : F) (s : Fin m) :
    section10Curve scalars tuple (i, x, y₁, y₂) t s -
        section10Curve scalars tuple (i, x', y₁', y₂') t s =
      (x s - x' s) * section10FreeBasisCoeff scalars t := by
  classical
  rw [section10Curve_affine_in_freePoint, section10Curve_affine_in_freePoint]
  -- The two erased sums agree: every erased node is `< k`, so the `else`-branch
  -- (`x` vs `x'`) is dead code, making the constant parts identical.
  have hsum :
      (∑ node ∈ (Finset.univ.erase (Fin.last k)),
          (if hnode : (node : ℕ) < k then tuple i ⟨node, hnode⟩ else x) s *
            Polynomial.eval t (Lagrange.basis Finset.univ scalars node)) =
        (∑ node ∈ (Finset.univ.erase (Fin.last k)),
          (if hnode : (node : ℕ) < k then tuple i ⟨node, hnode⟩ else x') s *
            Polynomial.eval t (Lagrange.basis Finset.univ scalars node)) := by
    apply Finset.sum_congr rfl
    intro node hnode
    rw [Finset.mem_erase] at hnode
    have hlt : (node : ℕ) < k := by
      rcases Fin.eq_castSucc_or_eq_last node with ⟨j, hj⟩ | hlast
      · subst hj; simp only [Fin.val_castSucc]; exact j.2
      · exact absurd hlast hnode.1
    rw [dite_eq_left hlt, dite_eq_left hlt]
  rw [hsum]
  ring

/-- **The free-point bijection.** For a fixed tuple index `i`, fixed
auxiliary points `y₁,y₂`, and a constrained curve parameter `t ∉ {q₀,…,q_{k-1}}`,
the map `x ↦ c_{i,x}(t)` is a bijection of `F^m`.  Injectivity follows from the
free-point difference identity together with `L_k(t) ≠ 0`; on the finite set
`F^m` injectivity is bijectivity. -/
theorem section10Curve_freePoint_bijective {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (y₁ y₂ : Fin m → F) {t : F}
    (ht : t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ) :
    Function.Bijective
      (fun x : Fin m → F => section10Curve scalars tuple (i, x, y₁, y₂) t) := by
  classical
  have hL : section10FreeBasisCoeff scalars t ≠ 0 :=
    section10FreeBasisCoeff_ne_zero scalars hscalars ht
  rw [Finite.injective_iff_bijective.symm]
  intro x x' hxx'
  funext s
  have hcoord : section10Curve scalars tuple (i, x, y₁, y₂) t s =
      section10Curve scalars tuple (i, x', y₁, y₂) t s := congrFun hxx' s
  have hsub := section10Curve_freePoint_sub scalars tuple i x x' y₁ y₂ y₁ y₂ t s
  rw [hcoord, sub_self] at hsub
  have := (mul_eq_zero.mp hsub.symm).resolve_right hL
  exact sub_eq_zero.mp this

/-- The free-point bijection of `section10Curve_freePoint_bijective` packaged as an
`Equiv` of `F^m`, for use in the right-degree fiber count.  Its inverse recovers
the unique free point `x` from a prescribed curve value. -/
noncomputable def section10CurveFreePointEquiv {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (i : Fin N) (y₁ y₂ : Fin m → F) {t : F}
    (ht : t ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ) :
    (Fin m → F) ≃ (Fin m → F) :=
  Equiv.ofBijective
    (fun x : Fin m → F => section10Curve scalars tuple (i, x, y₁, y₂) t)
    (section10Curve_freePoint_bijective scalars hscalars tuple i y₁ y₂ ht)

/-- **The per-point right-degree fiber bijection.** For a fixed right
vertex `b ∈ F^m`, the edges of the §10 constrained graph that map to `b` are in
bijection with `Fin N × constrainedLabel × (F^m)²`: the data `(i, label, y₁, y₂)`
determine a unique free point `x` via the affine curve bijection (the value at
the curve parameter `t` must equal `t₀⁻¹·(b − t₁·y₁ − t₂·y₂)`).  This is the
right-regularity core: every fiber has the same size, regardless of `b`. -/
noncomputable def section10RightDegreeFiberEquiv {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (b : Section10Right F m) :
    {e : section10ConstrainedEdge (m := m) (N := N) scalars //
        section10ConstrainedEdgeRight scalars tuple e = b} ≃
      (Fin N × section10ConstrainedLabel scalars × (Fin m → F) × (Fin m → F)) where
  toFun e :=
    (e.1.1.1.1, ⟨e.1.1.2, e.1.2⟩, e.1.1.1.2.2.1, e.1.1.1.2.2.2)
  invFun p :=
    -- The data `(i, label, y₁, y₂)`; reconstruct the unique `x` from the
    -- constraint `μ = b`, i.e. `c_{i,x}(t) = t₀⁻¹·(b − t₁·y₁ − t₂·y₂)`.
    ⟨⟨((p.1,
        (section10CurveFreePointEquiv scalars hscalars tuple p.1 p.2.2.1 p.2.2.2
            p.2.1.2).symm
          (fun s => (p.2.1.1.2.1.1)⁻¹ *
            (b s - p.2.1.1.2.2.1 * p.2.2.1 s - p.2.1.1.2.2.2 * p.2.2.2 s)),
        p.2.2.1, p.2.2.2), p.2.1.1), p.2.1.2⟩, by
      -- The right endpoint is `b` by construction.
      show section10ConstrainedEdgeRight scalars tuple _ = b
      funext s
      simp only [section10ConstrainedEdgeRight, section10EdgeRight,
        section10Manifold]
      have hcurve :
          section10Curve scalars tuple
              (p.1,
                (section10CurveFreePointEquiv scalars hscalars tuple p.1 p.2.2.1
                    p.2.2.2 p.2.1.2).symm
                  (fun s => (p.2.1.1.2.1.1)⁻¹ *
                    (b s - p.2.1.1.2.2.1 * p.2.2.1 s - p.2.1.1.2.2.2 * p.2.2.2 s)),
                p.2.2.1, p.2.2.2)
              p.2.1.1.1 s =
            (p.2.1.1.2.1.1)⁻¹ *
              (b s - p.2.1.1.2.2.1 * p.2.2.1 s - p.2.1.1.2.2.2 * p.2.2.2 s) := by
        simpa only [section10CurveFreePointEquiv, Equiv.ofBijective_apply] using
          congrFun ((section10CurveFreePointEquiv scalars hscalars tuple p.1
            p.2.2.1 p.2.2.2 p.2.1.2).apply_symm_apply
            (fun s => (p.2.1.1.2.1.1)⁻¹ *
              (b s - p.2.1.1.2.2.1 * p.2.2.1 s - p.2.1.1.2.2.2 * p.2.2.2 s))) s
      rw [hcurve]
      have ht0 : (p.2.1.1.2.1.1 : F) ≠ 0 := p.2.1.1.2.1.2
      field_simp
      ring⟩
  left_inv := by
    rintro ⟨⟨⟨⟨i, x, y₁, y₂⟩, label⟩, hnode⟩, hright⟩
    -- The forward/back round-trip must recover the same `x`; this is exactly the
    -- injectivity of the affine curve bijection at the prescribed value.
    have ht0 : (label.2.1.1 : F) ≠ 0 := label.2.1.2
    apply Subtype.ext
    apply Subtype.ext
    simp only [Prod.mk.injEq, true_and, and_true]
    -- Recover `x` from the constraint `μ = b`.
    have hval :
        section10Curve scalars tuple (i, x, y₁, y₂) label.1 =
          fun s => (label.2.1.1)⁻¹ * (b s - label.2.2.1 * y₁ s - label.2.2.2 * y₂ s) := by
      funext s
      have hr : section10ConstrainedEdgeRight scalars tuple
          ⟨((i, x, y₁, y₂), label), hnode⟩ = b := hright
      have hrs := congrFun hr s
      simp only [section10ConstrainedEdgeRight, section10EdgeRight,
        section10Manifold] at hrs
      field_simp
      linear_combination hrs
    apply (section10CurveFreePointEquiv scalars hscalars tuple i y₁ y₂
      hnode).symm_apply_eq.mpr
    simp only [section10CurveFreePointEquiv, Equiv.ofBijective_apply]
    rw [hval]
  right_inv := by
    rintro ⟨i, label, y₁, y₂⟩
    rfl

/-- **The §10 right regularity.**  Over the constrained edge set, every right vertex `b`
has the same degree `N·|F|^{2m}·|constrainedLabel|`, the `b`-independent value
`section10RightDegree`.  This gives `pointDegree_eq` (the `t = q_j` edges are excluded). -/
theorem section10_constrainedRightDegree_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) (b : Section10Right F m) :
    Fintype.card {e : section10ConstrainedEdge (m := m) (N := N) scalars //
        section10ConstrainedEdgeRight scalars tuple e = b} =
      section10RightDegree (F := F) m N scalars := by
  classical
  rw [Fintype.card_congr
    (section10RightDegreeFiberEquiv scalars hscalars tuple b)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  unfold section10RightDegree
  rw [show 2 * m = m + m by ring, pow_add]
  ring

/-- The §10 left+point tuple-evaluation graph (Definition 6.6, left form): the left
composable evaluation graph plus `point(b) = b` (`pnt(b) = b`), `evalp(b, σ_b) = f_B(b)` (the
field value), and `pointMultiplicity = 1` (each ambient point is exactly one `B` vertex).

The base graph uses the constrained edge type `section10ConstrainedEdge scalars` (the
curve-node exclusion `t ∉ {q₀,…,q_{k-1}}` is on the edge set), so the `pointDegree_eq` field
(right regularity, `rightDegreeAt b = section10RightDegree m N scalars`) holds; over the bare
graph it fails (`section10_rightDegreeAt_zero_ge`).  Its proof is the Lagrange-bijection and
linear-fiber count `section10_constrainedRightDegree_eq`. -/
def section10TuplePointGraph {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F)) :
    LeftTuplePointEvaluationGraph
      (section10SourceDomain m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'))
      (section10SigmaA (F := F) k d d' hkdd') (section10Target (F := F)) k N tuple where
  base := section10LeftComposableGraph d d' hkdd' scalars tuple
  point := fun b => b
  evalPoint := fun _b σ_b => fieldValueOfDecoded σ_b
  pointDegree := section10RightDegree (F := F) m N scalars
  pointMultiplicity := 1
  pointMultiplicity_pos := Nat.one_pos
  pointDegree_eq := by
    intro b
    -- Right regularity over the constrained edge set: the `t = q_j` edges, which make
    -- the bare graph irregular (`section10_rightDegreeAt_zero_ge`), are excluded, and
    -- `rightDegreeAt b = section10RightDegree m N scalars` is the Lagrange free-point
    -- bijection and linear-fiber count `section10_constrainedRightDegree_eq`.
    show (section10ComposableGraph d d' hkdd' scalars tuple).rightDegreeAt b = _
    unfold ComposableConstraintGraph.rightDegreeAt
    exact section10_constrainedRightDegree_eq scalars hscalars tuple b
  point_regular := by
    intro p
    classical
    -- `point = id`, so the fibre over `p` is the singleton `{p}`.
    convert Fintype.card_subtype_eq p using 2
    rfl

/-- The §10 list bound profile `l_max(δ) = 2/δ` (Lemma 8.1, `twoOverDeltaListMax`). -/
noncomputable def section10TwoOverDeltaListBoundProfile : ListBoundProfile where
  bound := twoOverDeltaListMax
  positive := fun δ hδ _ => by
    unfold twoOverDeltaListMax
    positivity
  decreasing := fun {δ₁ δ₂} hδ₁ hδ₁₂ _ => by
    unfold twoOverDeltaListMax
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact hδ₁₂

/-- The §10 RM-LPR quality `(δ_min, l_max) = (rmLeftPointReaderDeltaMin source k, 2/δ)`
(Lemma 8.1). -/
noncomputable def section10Quality (source : ReedMullerDomainProfile) (k : ℕ)
    (hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin source k)
    (hdeltaMin_lt_one : rmLeftPointReaderDeltaMin source k < 1) : LDRCQuality where
  deltaMin := rmLeftPointReaderDeltaMin source k
  listMax := section10TwoOverDeltaListBoundProfile
  deltaMin_pos := hdeltaMin_pos
  deltaMin_lt_one := hdeltaMin_lt_one

/-- **Average of a uniformly bounded family.**  If `f c ≤ B` for every `c` in a
nonempty finite index, then the uniform average `Probability.avg f ≤ B`.  This is the
constant-bound half of `avg_le_avg`, used to peel a uniform `∀ A` Theorem-18
outside-list bound across the random-choice average of the §10 marginal: each
choice's constructed oracle is bounded by `mrErr·δ` (Theorem 18's `∀ A`), hence so
is their average. -/
theorem section10_avg_le_const_of_forall_le {C : Type*} [Fintype C] [Nonempty C]
    {f : C → ℝ} {B : ℝ} (h : ∀ c, f c ≤ B) : Probability.avg f ≤ B := by
  classical
  have hle : Probability.avg f ≤ Probability.avg (fun _ : C => B) := Probability.avg_le_avg' h
  have hconst : Probability.avg (fun _ : C => B) = B := by
    unfold Probability.avg
    have hcard : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp
  rwa [hconst] at hle

/-! ### The §10.2.2 list-decoding clause from Theorem 18

The `listDecoding` field of `section10LeftPointReader` comes from the Theorem 18
candidate list (`ldtCandidateListPackage_of_theorem18`) through
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`.

The instantiation `K = F` is the paper's choice `𝕂 = 𝔽` for Lemma 8.1.  That lemma takes the
three §10 reader events (`outsideTransfer`, `mismatchBound`, `coverBad`) and the parameter
hypotheses of Theorem 18 (`hm3`, `hd0`, `hK`, `hFreg`, `hPatchedStable`, `hδ_bound`,
`hfield`). -/

/-- **The §10.2.2 list-decoding clause from Theorem 18.**  Given a fixed target assignment
`CB` (the word `B`), for each source assignment `CA` a family of Figure-8 manifold oracles
`oracleOf CA`, the parameter hypotheses of Theorem 18, and the reader events, this produces
the `listDecoding` clause: a single message list (depending only on `B`) of length `≤ 2/δ`
whose no-read bad event has probability `≤ soundnessConstant·δ`, for every `CA`.

The proof applies `theorem18_exists_candidates_for_all_oracles` with `K = F` (the paper's
choice `𝕂 = 𝔽` for Lemma 8.1): the candidate list `Qs` depends only on `B`, while the `O(δ)`
outside-list bound holds for every oracle, which is why the same list works against every
source assignment.  The three reader events (`outsideTransfer`, `mismatchBound`, `coverBad`)
are hypotheses. -/
theorem section10_listDecodingClause_of_theorem18
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {m : ℕ} (d d' : ℕ) (hdd' : d ≤ d')
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad outsideEvent mismatchEvent :
      TargetDec →
        List (reedMullerFunctionDomain F m d d' hdd').Decoded →
          SigmaADec → Edge → Prop)
    (source : ReedMullerDomainProfile) (k' : ℕ)
    (soundnessConstant mismatchConstant : ℝ)
    (CB : TargetDec)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    -- The oracle is a family indexed by the random choice: for each
    -- source assignment `CA` and each value of the averaged `choice`, a Figure-8
    -- manifold oracle.  The hidden `(i,t)` lives in `Choice` and is averaged over,
    -- never recovered deterministically (`outsideTransfer` below bounds by the average,
    -- not by a single oracle).
    (Choice : Type) [Fintype Choice] [Nonempty Choice]
    (oracleOf :
      SigmaADec → Choice → PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle F F m d')
    {δ : ℝ}
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d')
    (hK : 281474976710656 ≤ Fintype.card F)
    (hFreg : 1048576 * m * d' ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable F F d')
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_bound : PCP.MRLowDegree.mrTheorem21DeltaLowerBound F F m d' ≤ δ)
    (hfield : PCP.MRLowDegree.formalMR21QuarticFieldBudget F F m d')
    -- Proposition 10.0.1 in averaged form: the outside-list event is
    -- bounded by the average over the random choice of the per-choice manifold
    -- outside-list acceptance probability (the conclusion of the marginal
    -- `section10_marginalOutsideTransfer`).  Because Theorem 18's outside bound holds
    -- for every oracle (`∀ A`), each per-choice term — and hence the average — is
    -- `≤ mrErr·δ` (`section10_avg_le_const_of_forall_le`).
    (outsideTransfer :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec),
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB
                (reedMullerCandidateMessages hdd' candidates hdeg) CA e) ≤
          Probability.avg (fun c : Choice =>
            PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
              (K := F) (F := F) (m := m) B (oracleOf CA c) candidates))
    (mismatchBound :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec),
        (candidates.card : ℝ) ≤ 2 / δ →
        @Probability.eventProb Edge _
            (fun e : Edge =>
              mismatchEvent CB
                (reedMullerCandidateMessages hdd' candidates hdeg) CA e) ≤
          mismatchConstant * δ)
    (coverBad :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec) (e : Edge),
        edgeBad CB (reedMullerCandidateMessages hdd' candidates hdeg) CA e →
          outsideEvent CB
              (reedMullerCandidateMessages hdd' candidates hdeg) CA e ∨
            mismatchEvent CB
              (reedMullerCandidateMessages hdd' candidates hdeg) CA e)
    (hsound : PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant ≤ soundnessConstant) :
    LDTListDecodingClause (reedMullerFunctionDomain F m d d' hdd')
      Edge SigmaADec TargetDec edgeBad
      (rmLeftPointReaderDeltaMin source k') soundnessConstant
      twoOverDeltaListMax CB δ := by
  classical
  intro _hδ_min _hδ_lt
  -- The Theorem 18 candidate list (`K = F`), from
  -- `theorem18_exists_candidates_for_all_oracles`.
  -- `rmLeftPointReaderDeltaMin` carries the (8,4) coefficients, so
  -- `hδ_bound` is directly the required `mrTheorem21DeltaLowerBound ≤ δ`.
  obtain ⟨Qs, hdeg, _hcomplete, hcard, houtside⟩ :=
    theorem18_exists_candidates_for_all_oracles
      (K := F) (F := F) (m := m) (d0 := d')
      hm3 hd0 hK hFreg hPatchedStable B hδ_pos hδ_lt_one hδ_bound hfield
  refine ⟨reedMullerCandidateMessages hdd' Qs hdeg, ?_, ?_⟩
  · -- The `2/δ` Plotkin bound transfers verbatim through the length-preserving map.
    rw [reedMullerCandidateMessages_length, twoOverDeltaListMax]
    exact_mod_cast hcard
  · -- Per-`CA`: cover the no-read bad event by `outsideEvent ∨ mismatchEvent`,
    -- bound each, and absorb the constants.
    intro CA
    have hδ_nonneg : (0 : ℝ) ≤ δ := le_of_lt hδ_pos
    set msgs := reedMullerCandidateMessages hdd' Qs hdeg with hmsgs
    have hcover :
        @Probability.eventProb Edge _ (fun e : Edge => edgeBad CB msgs CA e) ≤
          @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) :=
      Probability.eventProb_mono (fun e => coverBad Qs hdeg CA e)
    have hor :
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) ≤
          @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) +
            @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) :=
      Probability.eventProb_or_le _ _
    have houtsideCA :
        @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) ≤
          PCP.MRLowDegree.mrTheorem21ErrorConstant * δ := by
      -- Average the per-oracle Theorem-18 bound (`∀ A`) across the random choice:
      -- each `oracleOf CA c` is bounded by `mrErr·δ`, hence so is the average; the
      -- §10 marginal `outsideTransfer` then bounds the outside event by that average.
      refine (outsideTransfer Qs hdeg CA).trans ?_
      exact section10_avg_le_const_of_forall_le
        (fun c => houtside (oracleOf CA c))
    have hmismatchCA :
        @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) ≤
          mismatchConstant * δ :=
      mismatchBound Qs hdeg CA hcard
    calc
      @Probability.eventProb Edge _ (fun e : Edge => edgeBad CB msgs CA e)
          ≤ @Probability.eventProb Edge _
              (fun e : Edge =>
                outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) := hcover
      _ ≤ @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) +
            @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) := hor
      _ ≤ PCP.MRLowDegree.mrTheorem21ErrorConstant * δ + mismatchConstant * δ :=
            add_le_add houtsideCA hmismatchCA
      _ = (PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant) * δ := by ring
      _ ≤ soundnessConstant * δ := mul_le_mul_of_nonneg_right hsound hδ_nonneg

/-- Balanced §10 list-decoding clause from Theorem 18, with the balanced-curve
additive loss kept explicitly.  This is the `K ⊆ F` analog of
`section10_listDecodingClause_of_theorem18`: the outside-list probability is
allowed to land at the average Figure-8 outside acceptance plus `ε`, and the
caller supplies the paper's absorption `ε ≤ balanceConstant * δ`. -/
theorem section10_balancedListDecodingClause_of_theorem18
    {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {m : ℕ} (d d' : ℕ) (hdd' : d ≤ d')
    (Edge : Type) [Fintype Edge]
    (SigmaADec TargetDec : Type)
    (edgeBad outsideEvent mismatchEvent :
      TargetDec →
        List (reedMullerFunctionDomain F m d d' hdd').Decoded →
          SigmaADec → Edge → Prop)
    (deltaMin soundnessConstant mismatchConstant balanceConstant ε : ℝ)
    (CB : TargetDec)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (Choice : Type) [Fintype Choice] [Nonempty Choice]
    (oracleOf :
      SigmaADec → Choice → PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle K F m d')
    {δ : ℝ}
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d')
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d' ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d')
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_dominates : deltaMin ≤ δ → PCP.MRLowDegree.mrTheorem21DeltaLowerBound K F m d' ≤ δ)
    (hfield : PCP.MRLowDegree.formalMR21QuarticFieldBudget K F m d')
    (outsideTransfer :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec),
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB
                (reedMullerCandidateMessages hdd' candidates hdeg) CA e) ≤
          Probability.avg (fun c : Choice =>
            PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
              (K := K) (F := F) (m := m) B (oracleOf CA c) candidates) + ε)
    (mismatchBound :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec),
        (candidates.card : ℝ) ≤ 2 / δ →
        @Probability.eventProb Edge _
            (fun e : Edge =>
              mismatchEvent CB
                (reedMullerCandidateMessages hdd' candidates hdeg) CA e) ≤
          mismatchConstant * δ)
    (coverBad :
      ∀ (candidates : Finset (MvPolynomial (Fin m) F))
        (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
        (CA : SigmaADec) (e : Edge),
        edgeBad CB (reedMullerCandidateMessages hdd' candidates hdeg) CA e →
          outsideEvent CB
              (reedMullerCandidateMessages hdd' candidates hdeg) CA e ∨
            mismatchEvent CB
              (reedMullerCandidateMessages hdd' candidates hdeg) CA e)
    (hbalance_absorb : deltaMin ≤ δ → ε ≤ balanceConstant * δ)
    (hsound :
      PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant + balanceConstant ≤
        soundnessConstant) :
    LDTListDecodingClause (reedMullerFunctionDomain F m d d' hdd')
      Edge SigmaADec TargetDec edgeBad
      deltaMin soundnessConstant twoOverDeltaListMax CB δ := by
  classical
  intro hδ_min _hδ_lt
  -- The balanced Theorem 18 candidate list (`𝕂 ⊊ 𝔽`), from
  -- `theorem18_exists_candidates_for_all_oracles`.
  -- `rmLeftReaderDeltaMin` carries the (8,4) coefficients, so
  -- `hδ_dominates hδ_min` is directly the required `mrTheorem21DeltaLowerBound ≤ δ`.
  obtain ⟨Qs, hdeg, _hcomplete, hcard, houtside⟩ :=
    theorem18_exists_candidates_for_all_oracles
      (K := K) (F := F) (m := m) (d0 := d')
      hm3 hd0 hK hFreg hPatchedStable B hδ_pos hδ_lt_one
      (hδ_dominates hδ_min) hfield
  refine ⟨reedMullerCandidateMessages hdd' Qs hdeg, ?_, ?_⟩
  · rw [reedMullerCandidateMessages_length, twoOverDeltaListMax]
    exact_mod_cast hcard
  · intro CA
    have hδ_nonneg : (0 : ℝ) ≤ δ := le_of_lt hδ_pos
    set msgs := reedMullerCandidateMessages hdd' Qs hdeg with hmsgs
    have hcover :
        @Probability.eventProb Edge _ (fun e : Edge => edgeBad CB msgs CA e) ≤
          @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) :=
      Probability.eventProb_mono (fun e => coverBad Qs hdeg CA e)
    have hor :
        @Probability.eventProb Edge _
            (fun e : Edge =>
              outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) ≤
          @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) +
            @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) :=
      Probability.eventProb_or_le _ _
    have havgCA :
        Probability.avg (fun c : Choice =>
            PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
              (K := K) (F := F) (m := m) B (oracleOf CA c) Qs) ≤
          PCP.MRLowDegree.mrTheorem21ErrorConstant * δ :=
      section10_avg_le_const_of_forall_le (fun c => houtside (oracleOf CA c))
    have houtsideCA :
        @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) ≤
          PCP.MRLowDegree.mrTheorem21ErrorConstant * δ + ε := by
      refine (outsideTransfer Qs hdeg CA).trans ?_
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right havgCA ε
    have hmismatchCA :
        @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) ≤
          mismatchConstant * δ :=
      mismatchBound Qs hdeg CA hcard
    have hbalanceCA : ε ≤ balanceConstant * δ :=
      hbalance_absorb hδ_min
    calc
      @Probability.eventProb Edge _ (fun e : Edge => edgeBad CB msgs CA e)
          ≤ @Probability.eventProb Edge _
              (fun e : Edge =>
                outsideEvent CB msgs CA e ∨ mismatchEvent CB msgs CA e) := hcover
      _ ≤ @Probability.eventProb Edge _ (fun e : Edge => outsideEvent CB msgs CA e) +
            @Probability.eventProb Edge _ (fun e : Edge => mismatchEvent CB msgs CA e) := hor
      _ ≤ (PCP.MRLowDegree.mrTheorem21ErrorConstant * δ + ε) + mismatchConstant * δ :=
            add_le_add houtsideCA hmismatchCA
      _ ≤ (PCP.MRLowDegree.mrTheorem21ErrorConstant * δ + balanceConstant * δ) +
            mismatchConstant * δ := by
            have hmain :=
              add_le_add_left hbalanceCA (PCP.MRLowDegree.mrTheorem21ErrorConstant * δ)
            have hmain' := add_le_add_right hmain (mismatchConstant * δ)
            simpa [add_comm, add_left_comm, add_assoc] using hmain'
      _ = (PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant + balanceConstant) * δ := by
            ring
      _ ≤ soundnessConstant * δ := mul_le_mul_of_nonneg_right hsound hδ_nonneg

/-! ### The §10 graph's bad event as `Section10ReadData`

The `listDecoding` bad event for `section10TuplePointGraph` is
`SatisfiesEdgeUnder CA CB e ∧ ∀ f ∈ messages, ¬ EdgeReadsUnder CA CB e f`.  It is identified
with `Section10ReadData.edgeBad` for the read data induced by the fixed assignments
`(CA, CB)`, so the deterministic cover `Section10ReadData.coverBad` applies.  This is
definitional unfolding of the §10 graph maps (`section10Proj`, `section10Eval`, `evalPoint`). -/

/-- The §10 read data induced by a source assignment `CA` and target assignment
`CB` over the §10 tuple+point graph (Definition 6.6, the fixed-`C_A,C_B` read
structure).  `satE` is the graph's edge satisfaction; `tupleReadsE e f` is the
A-side tuple read; `pointArg e = b = μ_a`; `pointVal e = f_B(b)`. -/
def section10ReadDataOf {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded) :
    Section10ReadData F m k N (section10ConstrainedEdge (m := m) (N := N) scalars) where
  satE := fun e =>
    (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.SatisfiesEdgeUnder
      CA CB e
  tupleReadsE := fun e f =>
    ∀ j : Fin k,
      (CA (section10ConstrainedEdgeLeft scalars e)).1 (section10TupleNodePoint scalars j) =
        f (tuple (section10ConstrainedEdgeLeft scalars e).1 j)
  pointArg := fun e => section10ConstrainedEdgeRight scalars tuple e
  pointVal := fun e =>
    fieldValueOfDecoded (CB (section10ConstrainedEdgeRight scalars tuple e))

/-- The §10 graph's `listDecoding` bad-event predicate equals
`Section10ReadData.edgeBad` for the induced read data, with the listed `D.Decoded`
messages projected to their underlying functions.  Pure definitional unfolding of
the §10 evaluation maps. -/
theorem section10_edgeBad_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) :
    ((section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.SatisfiesEdgeUnder
        CA CB e ∧
      ∀ f, f ∈ messages →
        ¬ (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).EdgeReadsUnder CA CB e f) ↔
    (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).edgeBad
      (messages.map (fun f => f.1)) e := by
  classical
  -- `EdgeReadsUnder CA CB e f` is definitionally `readsE e f.1` (tuple read via
  -- `section10Eval`, point read via `evalPoint = fieldValueOfDecoded`).
  constructor
  · rintro ⟨hsat, hnoread⟩
    refine ⟨hsat, ?_⟩
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    intro hreads
    obtain ⟨htuple, hpoint⟩ := hreads
    exact hnoread f hf ⟨htuple, hpoint⟩
  · rintro ⟨hsat, hnoread⟩
    refine ⟨hsat, ?_⟩
    intro f hf hreads
    obtain ⟨htuple, hpoint⟩ := hreads
    exact hnoread f.1 (List.mem_map_of_mem hf) ⟨htuple, hpoint⟩

/-- The §10 abstract `edgeBad` predicate (the `listDecoding` field's bad event):
the edge is satisfied yet reads none of the listed `D.Decoded` messages. -/
def section10EdgeBadPred {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Prop :=
  (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.SatisfiesEdgeUnder
      CA CB e ∧
    ∀ f, f ∈ messages →
      ¬ (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).EdgeReadsUnder CA CB e f

/-- The §10 abstract outside-list event (Proposition 10.0.1), stated through the
induced read data `section10ReadDataOf`. -/
def section10OutsidePred {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Prop :=
  (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).outsideEvent
    (messages.map (fun f => f.1)) e

/-- The §10 abstract restriction-mismatch event (Proposition 10.0.2), stated
through the induced read data `section10ReadDataOf`. -/
def section10MismatchPred {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) : Prop :=
  (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).mismatchEvent
    (messages.map (fun f => f.1)) e

/-- The §10 deterministic cover for the abstract predicates: the no-read bad event
is covered by the outside-list event ∪ the restriction-mismatch event.  Combines
the bad-event identity `section10_edgeBad_eq` with the read-identity cover
`Section10ReadData.coverBad`. -/
theorem section10_coverBad_pred {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) :
    section10EdgeBadPred d d' hkdd' scalars hscalars tuple CB messages CA e →
      section10OutsidePred d d' hkdd' scalars hscalars tuple CB messages CA e ∨
        section10MismatchPred d d' hkdd' scalars hscalars tuple CB messages CA e := by
  intro hbad
  have hbad' := (section10_edgeBad_eq d d' hkdd' scalars hscalars tuple CA CB messages e).mp hbad
  exact (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).coverBad
    (messages.map (fun f => f.1)) e hbad'

/-! ### The constructed word and oracle, and the encoding identity

The §10 word `B` and the per-`CA` probabilistic oracle family are defined here, and the
encoding identity `hencoding` is proved from the §10 graph's `SatisfiesEdgeUnder` constraint
(`sat = True`, `proj a σ ξ = fieldValueDecoded(σ.1(ξ))`).  This lets
`section10_marginalOutsideTransfer` prove `outsideTransfer` for the concrete reader. -/

/-- The §10 word `B(b) = CB(b)` induced by a target assignment `CB`: the decoded
right-side field value at the ambient point `b`. -/
def section10WordOf {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded) :
    PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F :=
  fun b => fieldValueOfDecoded (CB b)

/-- The per-left-vertex decoded 4-variate polynomial witness of `CA(a) : Σ_A.Decoded`
(`section10SigmaA.Decoded = reedMullerFunctionDomain F 4 _ d'`): a degree-`≤ d'`
polynomial whose evaluation table is exactly `(CA a).1`. -/
noncomputable def section10PolyOf {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) : MvPolynomial (Fin 4) F :=
  Classical.choose (CA a).2

/-- The decoded polynomial of `CA(a)` has total degree `≤ d'`. -/
theorem section10PolyOf_totalDegree_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) :
    (section10PolyOf d d' hkdd' scalars hscalars tuple CA a).totalDegree ≤ d' :=
  (Classical.choose_spec (CA a).2).1

/-- `(CA a).1` is the evaluation table of `section10PolyOf CA a`. -/
theorem section10PolyOf_eval {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) (x : Fin 4 → F) :
    (CA a).1 x =
      MvPolynomial.eval x (section10PolyOf d d' hkdd' scalars hscalars tuple CA a) := by
  have hsp := (Classical.choose_spec (CA a).2).2
  have := congrFun hsp x
  simpa [section10PolyOf] using this

/-- The per-`CA` Figure-8 manifold oracle family: the §10 probabilistic oracle whose
per-left-vertex polynomial is the decoded `CA(a)` witness `section10PolyOf`. -/
noncomputable def section10OracleFamilyOf {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
      Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) :
    PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle F F m d' :=
  section10ProbabilisticOracle scalars tuple
    (section10PolyOf d d' hkdd' scalars hscalars tuple CA)
    (section10PolyOf_totalDegree_le d d' hkdd' scalars hscalars tuple CA)
    choice

/-- **The §10 label-point / manifold-param identity.**  The §10 label point
`(t,t₀,t₁,t₂) = section10LabelPoint (label e)` equals the manifold parameter point
`section10ParamPrepend t (manifoldNonzeroParam φ(e))`: the manifold sampler's
`(t₀,t₁,t₂)` are exactly the edge label's `(t₀,t₁,t₂)`.  This aligns the §10 proj
read at the label point with the oracle's manifold read at the param point. -/
theorem section10LabelPoint_eq_paramPrepend {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (scalars : Fin (k + 1) → F)
    (tuple : Fin N → Fin k → (Fin m → F)) (e : Section10Edge F m N k) :
    section10LabelPoint (section10EdgeLabel e) =
      section10ParamPrepend (F := F) e.2.1
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
          (section10EdgeToManifoldNonzero scalars tuple e)) := by
  classical
  funext i
  fin_cases i <;>
    simp [section10LabelPoint, section10ParamPrepend, section10EdgeLabel,
      section10EdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_zero,
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_one, PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_two,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂]

/-- The `0`-coordinate of the §10 tuple-node point `p_j = (q_j,1,0,0)` is the
`j`-th curve node `q_j = scalars j.castSucc`. -/
theorem section10TupleNodePoint_zero {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (scalars : Fin (k + 1) → F) (j : Fin k) :
    section10TupleNodePoint scalars j (0 : Fin 4) = scalars j.castSucc := by
  simp [section10TupleNodePoint]

/-- The `0`-coordinate of the §10 label point `(t,t₀,t₁,t₂)` is the curve scalar
`t = label.1`. -/
theorem section10LabelPoint_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (label : Section10Label F) :
    section10LabelPoint label (0 : Fin 4) = label.1 := by
  simp [section10LabelPoint]

/-- **Ancestor-point distinctness on §10 edges.**  On a constrained §10 edge `e` (whose curve
scalar `t = e.1.2.1` avoids the `k` curve nodes `q₀,…,q_{k-1}`), the tuple-node evaluation
point `p_j = (q_j,1,0,0)` and the edge's label point `(t,t₀,t₁,t₂)` are distinct.  They differ
at the `0`-coordinate: the tuple node reads `q_j = scalars j.castSucc` (a curve node), while
the constrained edge's label reads `t ∉ {q₀,…,q_{k-1}}`.  This is the coordinate-`0`
distinctness of ancestor points (`hdistinct`) that is carried through the §12 and §16
compositions. -/
theorem section10TupleNodePoint_ne_constrainedLabelPoint {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m N k : ℕ} (scalars : Fin (k + 1) → F)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars) (j : Fin k) :
    section10TupleNodePoint scalars j ≠
      section10LabelPoint (section10ConstrainedEdgeLabel scalars e) := by
  classical
  -- The curve scalar `t = e.1.2.1` avoids the curve nodes.
  have ht : e.1.2.1 ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ :=
    e.2
  -- If the points were equal they would agree at coordinate `0`.
  intro heq
  have hcoord := congrArg (fun p => p (0 : Fin 4)) heq
  rw [section10TupleNodePoint_zero] at hcoord
  -- `section10ConstrainedEdgeLabel e = section10EdgeLabel e.1 = e.1.2`, so its
  -- `0`-coordinate is `e.1.2.1 = t`.
  have hlabel0 : section10LabelPoint (section10ConstrainedEdgeLabel scalars e)
      (0 : Fin 4) = e.1.2.1 := by
    rw [section10LabelPoint_zero]; rfl
  rw [hlabel0] at hcoord
  -- Then `q_j = t`, contradicting `t ∉ {q₀,…,q_{k-1}}`.
  exact ht (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hcoord⟩)

/-- **The §10 encoding identity** (the input of Proposition 10.0.1).  On a satisfied edge
`e`, the decoded polynomial `section10PolyOf CA e.1.1` read at the §10 label point equals the
§10 word `B = section10WordOf CB` at the right endpoint.  This follows from the §10 graph's
satisfaction constraint `SatisfiesEdgeUnder CA CB e` (which says
`fieldValueDecoded(proj) = CB(right e)`), not from an assumption about the oracle's
acceptance.  It is the hypothesis `hencoding` of `section10_marginalOutsideTransfer`. -/
theorem section10_encoding_of_satisfies {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars)
    (hsat : (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).satE e) :
    MvPolynomial.eval
      (section10ParamPrepend (F := F) e.1.2.1
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
          (section10EdgeToManifoldNonzero scalars tuple e.1)))
      (section10PolyOf d d' hkdd' scalars hscalars tuple CA e.1.1) =
      section10WordOf d d' hkdd' scalars hscalars tuple CB
        (section10EdgeRight scalars tuple e.1) := by
  classical
  -- `satE e` is `SatisfiesEdgeUnder CA CB e`, i.e. `True ∧ proj = CB(right e)`.
  have hproj : section10Proj (CA (section10ConstrainedEdgeLeft scalars e)).1
      (section10ConstrainedEdgeLabel scalars e) = fieldValueOfDecoded (CB
        (section10ConstrainedEdgeRight scalars tuple e)) := by
    have hsat' := hsat.2
    -- `proj a σ ξ = fieldValueDecoded(section10Proj σ.1 ξ)`; strip `fieldValueDecoded`.
    have := congrArg fieldValueOfDecoded hsat'
    simpa [section10TuplePointGraph, section10LeftComposableGraph,
      section10ComposableGraph, ComposableConstraintGraph.proj,
      section10ConstrainedEdgeLeft, section10ConstrainedEdgeLabel,
      section10ConstrainedEdgeRight, fieldValueOfDecoded, fieldValueDecoded] using this
  -- `section10Proj σ ξ = σ (section10LabelPoint ξ)`.
  rw [← section10LabelPoint_eq_paramPrepend scalars tuple e.1,
    ← section10PolyOf_eval d d' hkdd' scalars hscalars tuple CA e.1.1]
  -- The edge's left vertex `section10ConstrainedEdgeLeft e = e.1.1`, label = `e.1.2`.
  have hleft : section10ConstrainedEdgeLeft scalars e = e.1.1 := rfl
  have hlabel : section10ConstrainedEdgeLabel scalars e = section10EdgeLabel e.1 := rfl
  rw [hleft] at hproj
  show (CA e.1.1).1 (section10LabelPoint (section10EdgeLabel e.1)) = _
  rw [show section10LabelPoint (section10EdgeLabel e.1) =
        section10LabelPoint (section10ConstrainedEdgeLabel scalars e) from by rw [hlabel],
    show (CA e.1.1).1 (section10LabelPoint (section10ConstrainedEdgeLabel scalars e)) =
        section10Proj (CA e.1.1).1 (section10ConstrainedEdgeLabel scalars e) from rfl,
    hproj]
  rfl

/-! ### The per-candidate Schwartz–Zippel lemma

For each listed candidate `P` (decoded message `f = eval · P`, degree `≤ d'`) and
each left vertex `a`, the difference polynomial
`D_a(P) = section10PolyOf CA a - section10ManifoldRestrictionPoly a P` is a fixed
degree-`≤ (k+1)·d'` 4-variate polynomial.  On the per-candidate matched-yet-mismatched
event:
* `D_a(P) ≠ 0`: at the tuple node `p_j = (q_j,1,0,0)` the two summands disagree
  because `¬ tupleReadsE e f` gives `(CA a).1(p_j) ≠ f(tuple a j)`;
* `eval (labelPoint (label e)) D_a(P) = 0`: the §10 encoding identity and the
  point-match `pointVal = f(pointArg)` force the two summands to agree.

So `candidateMismatch f e` implies the random label point is a zero of the fixed
nonzero `D_a(P)`, and Schwartz–Zippel (`section10_zeroProb_le`) bounds that fraction.
A scaling by the number of constrained labels transports the bound to the constrained edge
set. -/

noncomputable section

open scoped BigOperators
open Probability

/-- The §10 per-candidate difference polynomial `D_a(P) = C_A(a) - f_{|μ_a}`: the decoded
`section10PolyOf CA a` minus the candidate's manifold restriction
`section10ManifoldRestrictionPoly a P`.  Its zeros on the random label point are exactly the
matched-yet-mismatched edges. -/
noncomputable def section10DiffPoly {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin 4) F :=
  section10PolyOf d d' hkdd' scalars hscalars tuple CA a -
    section10ManifoldRestrictionPoly scalars tuple a P

/-- **Degree bound.** The §10 difference polynomial has total degree
`≤ (k+1)·d'` (the Schwartz–Zippel degree budget): both summands are bounded
(`section10PolyOf` by `d' ≤ (k+1)·d'`, the manifold restriction by `d'·(k+1)`). -/
theorem section10DiffPoly_totalDegree_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d') :
    (section10DiffPoly d d' hkdd' scalars hscalars tuple CA a P).totalDegree ≤
      (k + 1) * d' := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · -- `section10PolyOf` has degree `≤ d' ≤ (k+1)·d'`.
    refine (section10PolyOf_totalDegree_le d d' hkdd' scalars hscalars tuple CA a).trans ?_
    calc d' = 1 * d' := (one_mul d').symm
      _ ≤ (k + 1) * d' := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k))
  · -- `section10ManifoldRestrictionPoly a P` has degree `≤ P.totalDegree·(k+1) ≤ d'·(k+1)`.
    refine (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple a P).trans ?_
    calc P.totalDegree * (k + 1) ≤ d' * (k + 1) := Nat.mul_le_mul_right _ hP
      _ = (k + 1) * d' := Nat.mul_comm _ _

/-- **Nonvanishing.** If a candidate `P`'s
A-side tuple read fails at left vertex `a` (`¬ tupleReadsE e f` for
`f = eval · P`), then the difference polynomial is nonzero: at some tuple node
`p_j = (q_j,1,0,0)` the decoded table `(CA a).1(p_j) = eval p_j (polyOf)` and the
candidate's restriction `eval p_j (restr) = eval (tuple a j) P = f(tuple a j)`
disagree, so `eval p_j D_a(P) ≠ 0`, hence `D_a(P) ≠ 0`. -/
theorem section10DiffPoly_ne_zero_of_not_tupleReads {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10Left F m N) (P : MvPolynomial (Fin m) F)
    (hnotread : ¬ (∀ j : Fin k,
        (CA a).1 (section10TupleNodePoint scalars j) =
          MvPolynomial.eval (tuple a.1 j) P)) :
    section10DiffPoly d d' hkdd' scalars hscalars tuple CA a P ≠ 0 := by
  classical
  -- A witnessing tuple node where the two summands differ.
  obtain ⟨j, hj⟩ := not_forall.mp hnotread
  -- `eval p_j (polyOf) = (CA a).1 p_j` and `eval p_j (restr) = eval (tuple a j) P`.
  have hpoly : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10PolyOf d d' hkdd' scalars hscalars tuple CA a) =
      (CA a).1 (section10TupleNodePoint scalars j) :=
    (section10PolyOf_eval d d' hkdd' scalars hscalars tuple CA a _).symm
  have hrestr : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10ManifoldRestrictionPoly scalars tuple a P) =
      MvPolynomial.eval (tuple a.1 j) P :=
    section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars tuple a P j
  -- `eval p_j D = (CA a).1 p_j - eval (tuple a j) P ≠ 0`.
  intro hzero
  apply hj
  have hevalD : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10DiffPoly d d' hkdd' scalars hscalars tuple CA a P) = 0 := by
    rw [hzero]; simp
  rw [section10DiffPoly, map_sub, hpoly, hrestr] at hevalD
  exact (@sub_eq_zero F _ _ _).mp hevalD

/-- **Vanishing at the random label point.** On a matched-yet-mismatched
edge `e` (`satE e` and `pointVal e = f(pointArg e)` for `f = eval · P`,
`a = e.1.1`), the difference polynomial vanishes at the §10 label point: the §10
encoding identity gives `eval (labelPoint) (polyOf) = pointVal e`, and the
restriction identity gives `eval (labelPoint) (restr) = eval (pointArg e) P =
f(pointArg e)`; the point-match forces these equal. -/
theorem section10DiffPoly_eval_labelPoint_eq_zero {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars)
    (P : MvPolynomial (Fin m) F)
    (hsat : (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).satE e)
    (hmatch : (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).pointVal e =
      MvPolynomial.eval
        ((section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).pointArg e) P) :
    MvPolynomial.eval (section10LabelPoint (section10EdgeLabel e.1))
        (section10DiffPoly d d' hkdd' scalars hscalars tuple CA e.1.1 P) = 0 := by
  classical
  -- `eval (labelPoint) (polyOf) = section10WordOf CB (right) = pointVal e`.
  have hpoly : MvPolynomial.eval (section10LabelPoint (section10EdgeLabel e.1))
      (section10PolyOf d d' hkdd' scalars hscalars tuple CA e.1.1) =
      (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).pointVal e := by
    have henc := section10_encoding_of_satisfies d d' hkdd' scalars hscalars tuple
      CA CB e hsat
    rw [section10LabelPoint_eq_paramPrepend scalars tuple e.1]
    rw [henc]
    rfl
  -- `eval (labelPoint) (restr) = eval (manifold) P = eval (pointArg e) P`.
  have hrestr : MvPolynomial.eval (section10LabelPoint (section10EdgeLabel e.1))
      (section10ManifoldRestrictionPoly scalars tuple e.1.1 P) =
      MvPolynomial.eval
        ((section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).pointArg e) P := by
    rw [section10ManifoldRestrictionPoly_eval_labelPoint scalars tuple e.1.1 P]
    rfl
  rw [section10DiffPoly, map_sub, hpoly, hrestr, hmatch, sub_self]

/-- **`candidateMismatch` ⊆ {the label point is a zero of `D`}.**  On the per-candidate
matched-yet-mismatched event for `f = eval · P`, the difference polynomial `D_{e.1.1}(P)` is
nonzero (`section10DiffPoly_ne_zero_of_not_tupleReads`) and vanishes at the random label
point (`section10DiffPoly_eval_labelPoint_eq_zero`). -/
theorem section10_candidateMismatch_imp_labelPoint_zero {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (e : section10ConstrainedEdge (m := m) (N := N) scalars)
    (P : MvPolynomial (Fin m) F)
    (hcand : (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).candidateMismatch
      (fun x => MvPolynomial.eval x P) e) :
    section10DiffPoly d d' hkdd' scalars hscalars tuple CA e.1.1 P ≠ 0 ∧
      MvPolynomial.eval (section10LabelPoint (section10EdgeLabel e.1))
        (section10DiffPoly d d' hkdd' scalars hscalars tuple CA e.1.1 P) = 0 := by
  obtain ⟨hsat, hmatch, hnotread⟩ := hcand
  -- `tupleReadsE` unfolds to the tuple-node equation at `e.1.1`.
  refine ⟨section10DiffPoly_ne_zero_of_not_tupleReads d d' hkdd' scalars hscalars tuple
    CA e.1.1 P ?_,
    section10DiffPoly_eval_labelPoint_eq_zero d d' hkdd' scalars hscalars tuple
      CA CB e P hsat hmatch⟩
  -- `¬ tupleReadsE` is exactly the failed tuple-node equation.
  exact hnotread

/-- The §10 constrained-label predicate on `F^4`: `x₁ ≠ 0` (`t₀ ≠ 0`) and `x₀`
avoids the `k` curve nodes (`t ∉ {q₀,…,q_{k-1}}`).  This is the image of
`section10ConstrainedLabel` under `section10LabelPoint`. -/
def section10F4Good {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (x : Fin 4 → F) : Prop :=
  x 1 ≠ 0 ∧
    x 0 ∉ Finset.image (fun j : Fin k => scalars j.castSucc) Finset.univ

instance section10F4Good_decidablePred {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (scalars : Fin (k + 1) → F) :
    DecidablePred (section10F4Good (k := k) scalars) := by
  unfold section10F4Good; intro x; infer_instance

/-- The §10 constrained labels are exactly the `F^4` points satisfying
`section10F4Good` (`t₀ ≠ 0`, `t ∉ {q_j}`), via `section10LabelPoint`.  This lets
the constrained-label Schwartz–Zippel scaling reduce to the ambient `F^4`
subtype-preimage lemma. -/
def section10ConstrainedLabelF4Equiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (scalars : Fin (k + 1) → F) :
    section10ConstrainedLabel scalars ≃
      {x : Fin 4 → F // section10F4Good (k := k) scalars x} where
  toFun label :=
    ⟨section10LabelPoint label.1,
      by
        refine ⟨?_, ?_⟩
        · -- `x 1 = t₀ ≠ 0`.
          show section10LabelPoint label.1 1 ≠ 0
          have h1 : section10LabelPoint label.1 1 = label.1.2.1.1 := by
            simp [section10LabelPoint]
          rw [h1]; exact label.1.2.1.2
        · -- `x 0 = t ∉ {q_j}`.
          show section10LabelPoint label.1 0 ∉ _
          have h0 : section10LabelPoint label.1 0 = label.1.1 := by
            simp [section10LabelPoint]
          rw [h0]; exact label.2⟩
  invFun x :=
    ⟨(x.1 0, ⟨x.1 1, x.2.1⟩, x.1 2, x.1 3),
      by
        -- `t = x 0 ∉ {q_j}`.
        exact x.2.2⟩
  left_inv label := by
    apply Subtype.ext
    -- `Section10Label` reconstructed from `(t, t₀, t₁, t₂)` is the original label.
    obtain ⟨⟨t, ⟨t₀, ht₀⟩, t₁, t₂⟩, hnode⟩ := label
    simp [section10LabelPoint]
  right_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [section10LabelPoint]

/-- **Constrained-label scaling.** The §10 per-vertex Schwartz–Zippel scaling for a
fixed left vertex `a` and fixed nonzero degree-`≤ (k+1)·d'` polynomial `Q`: the
probability that the constrained label's `section10LabelPoint` is a zero of `Q`
is at most `(|F|⁴ / |constrainedLabel|)·((k+1)·d'/|F|)`.  The constrained-label
event is transported to the `F^4` subtype `{x // section10F4Good x}` and bounded
by `eventProb_subtype_preimage_le_card_div_card_subtype_mul` composed with
`section10_zeroProb_le`. -/
theorem section10_constrainedLabel_zeroProb_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} {d' : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars)
    (Q : MvPolynomial (Fin 4) F) (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ (k + 1) * d') :
    Probability.eventProb (fun label : section10ConstrainedLabel scalars =>
        MvPolynomial.eval (section10LabelPoint label.1) Q = 0) ≤
      ((Fintype.card F : ℝ) ^ 4 /
          (Fintype.card (section10ConstrainedLabel scalars) : ℝ)) *
        (((k + 1) * d' : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  -- Transport the constrained-label event to the `F^4` subtype `{x // Good x}`.
  have htransport :
      Probability.eventProb (fun label : section10ConstrainedLabel scalars =>
          MvPolynomial.eval (section10LabelPoint label.1) Q = 0) =
        Probability.eventProb (fun x : {x : Fin 4 → F // section10F4Good (k := k) scalars x} =>
          MvPolynomial.eval x.1 Q = 0) := by
    refine Probability.eventProb_equiv (section10ConstrainedLabelF4Equiv (k := k) scalars)
      (fun label => MvPolynomial.eval (section10LabelPoint label.1) Q = 0)
      (fun x => MvPolynomial.eval x.1 Q = 0) ?_
    intro label
    rfl
  rw [htransport]
  -- The subtype-preimage scaling: `Ω = Fin 4 → F`, `Good = section10F4Good`.
  have hΩ_pos : 0 < Fintype.card (Fin 4 → F) := Fintype.card_pos
  have hGood_pos : 0 < Fintype.card {x : Fin 4 → F // section10F4Good (k := k) scalars x} := by
    rw [← Fintype.card_congr (section10ConstrainedLabelF4Equiv (k := k) scalars)]
    -- `|constrainedLabel| = (|F|−k)·(|F|−1)·|F|·|F| > 0` since `k < |F|` and `1 < |F|`.
    rw [section10_constrainedLabel_card scalars hscalars]
    have hlt := section10_constrainedLabel_tupleArity_lt_card scalars hscalars
    have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
    have h1 : 0 < Fintype.card F - k := by omega
    have h2 : 0 < Fintype.card F - 1 := by omega
    have h3 : 0 < Fintype.card F := by omega
    positivity
  have hscale :=
    PCP.MRLowDegree.eventProb_subtype_preimage_le_card_div_card_subtype_mul
      (Ω := Fin 4 → F) (section10F4Good (k := k) scalars)
      (fun x => MvPolynomial.eval x Q = 0) hΩ_pos hGood_pos
  -- The full `F^4` event is bounded by Schwartz–Zippel.
  have hSZ := section10_zeroProb_le (k := k) (d' := d') Q hQ hdeg
  -- `|Fin 4 → F| = |F|^4` and `|{x // Good}| = |constrainedLabel|`.
  have hcardΩ : (Fintype.card (Fin 4 → F) : ℝ) = (Fintype.card F : ℝ) ^ 4 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hcardGood :
      (Fintype.card {x : Fin 4 → F // section10F4Good (k := k) scalars x} : ℝ) =
        (Fintype.card (section10ConstrainedLabel scalars) : ℝ) := by
    rw [← Fintype.card_congr (section10ConstrainedLabelF4Equiv (k := k) scalars)]
  calc
    Probability.eventProb (fun x : {x : Fin 4 → F // section10F4Good (k := k) scalars x} =>
          MvPolynomial.eval x.1 Q = 0)
        ≤ (Fintype.card (Fin 4 → F) : ℝ) /
            (Fintype.card {x : Fin 4 → F // section10F4Good (k := k) scalars x} : ℝ) *
            Probability.eventProb (fun x : Fin 4 → F => MvPolynomial.eval x Q = 0) := hscale
    _ ≤ (Fintype.card (Fin 4 → F) : ℝ) /
            (Fintype.card {x : Fin 4 → F // section10F4Good (k := k) scalars x} : ℝ) *
            (((k + 1) * d' : ℝ) / (Fintype.card F : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hSZ
          apply div_nonneg <;> positivity
    _ = ((Fintype.card F : ℝ) ^ 4 /
            (Fintype.card (section10ConstrainedLabel scalars) : ℝ)) *
          (((k + 1) * d' : ℝ) / (Fintype.card F : ℝ)) := by
          rw [hcardΩ, hcardGood]

/-- The §10 per-candidate Schwartz–Zippel fraction (Proposition 10.0.2): the
constrained-label zero-probability of a degree-`≤ (k+1)·d'` polynomial is at most
`((k+1)·d'·|F|) / ((|F|−k)·(|F|−1))`.  This is the scaling form
`(|F|⁴/|constrainedLabel|)·((k+1)·d'/|F|)` with
`|constrainedLabel| = (|F|−k)·(|F|−1)·|F|²`.  Matched to the first branch
`√((d'·(k+1))/(|F|−k))` of `rmLeftPointReaderDeltaMin`. -/
def section10SchwartzZippelFraction {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (k d' : ℕ) : ℝ :=
  ((k + 1) * d' * Fintype.card F : ℝ) /
    ((Fintype.card F - k : ℝ) * (Fintype.card F - 1 : ℝ))

/-- The scaling form of the §10 Schwartz–Zippel fraction equals the closed form
`section10SchwartzZippelFraction`, when `k < |F|` and `1 < |F|`. -/
theorem section10_szFraction_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {d' : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) :
    ((Fintype.card F : ℝ) ^ 4 /
        (Fintype.card (section10ConstrainedLabel scalars) : ℝ)) *
      (((k + 1) * d' : ℝ) / (Fintype.card F : ℝ)) =
      section10SchwartzZippelFraction (F := F) k d' := by
  classical
  have hlt := section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [section10_constrainedLabel_card scalars hscalars, section10SchwartzZippelFraction]
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hFkne : (Fintype.card F - k : ℝ) ≠ 0 := by
    have : (k : ℝ) < Fintype.card F := by exact_mod_cast hlt
    have : (0 : ℝ) < Fintype.card F - k := by linarith
    exact ne_of_gt this
  have hF1ne : (Fintype.card F - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hF1
    have : (0 : ℝ) < Fintype.card F - 1 := by linarith
    exact ne_of_gt this
  -- `((|F|−k)(|F|−1)|F|·|F| : ℕ) : ℝ = (|F|−k : ℝ)(|F|−1 : ℝ)|F|²`.
  have hcastk : ((Fintype.card F - k : ℕ) : ℝ) = (Fintype.card F : ℝ) - k := by
    have : k ≤ Fintype.card F := le_of_lt hlt
    push_cast [Nat.cast_sub this]; ring
  have hcast1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    have : 1 ≤ Fintype.card F := le_of_lt hF1
    push_cast [Nat.cast_sub this]; ring
  push_cast [hcastk, hcast1]
  field_simp

/-- **The per-candidate Schwartz–Zippel lemma** (the core of Proposition 10.0.2).  For a
listed candidate `P` (decoded message `f = eval · P`, degree `≤ d'`), the probability over the
§10 constrained edge set that `f` is matched-yet-mismatched is at most
`section10SchwartzZippelFraction`.

The `candidateMismatch` event implies that the random label point is a zero of the fixed
difference polynomial `D_a(P)`, which is nonzero (from `¬ tupleReadsE`, at the tuple node
`(q_j,1,0,0)`) and vanishes at the random label (from `pointVal = f(pointArg)` and the §10
encoding identity).  Schwartz–Zippel and the constrained-label scaling give the bound. -/
theorem section10_perCandidate_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ} [Nonempty (Fin N)] (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d') :
    Probability.eventProb (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
        (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB).candidateMismatch
          (fun x => MvPolynomial.eval x P) e) ≤
      section10SchwartzZippelFraction (F := F) k d' := by
  classical
  have : Nonempty (Section10Left F m N) := ⟨⟨Classical.arbitrary _, 0, 0, 0⟩⟩
  -- Transport the constrained-edge event to `Section10Left × constrainedLabel`.
  set R := section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB
  have htransport :
      Probability.eventProb (fun e : section10ConstrainedEdge (m := m) (N := N) scalars =>
          R.candidateMismatch (fun x => MvPolynomial.eval x P) e) =
        Probability.eventProb (fun p : Section10Left F m N × section10ConstrainedLabel scalars =>
          R.candidateMismatch (fun x => MvPolynomial.eval x P)
            ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm p)) := by
    refine Probability.eventProb_equiv (section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars)
      (fun e => R.candidateMismatch (fun x => MvPolynomial.eval x P) e)
      (fun p => R.candidateMismatch (fun x => MvPolynomial.eval x P)
        ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm p)) ?_
    intro e
    exact Iff.rfl
  rw [htransport]
  -- Product fiber bound: bound each `a`-fiber by the SZ fraction.
  refine eventProb_prod_le_of_right_fiber_bound _ ?_
  intro a
  -- For fixed `a`, the difference polynomial `D = D_a(P)`.
  set D := section10DiffPoly d d' hkdd' scalars hscalars tuple CA a P with hD
  by_cases hDzero : D = 0
  · -- If `D = 0`, no constrained label can be a mismatch
    -- (`section10_candidateMismatch_imp_labelPoint_zero` would force `D ≠ 0`),
    -- so the fiber event is empty.
    have hempty :
        Probability.eventProb (fun label : section10ConstrainedLabel scalars =>
            R.candidateMismatch (fun x => MvPolynomial.eval x P)
              ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm
                (a, label))) = 0 := by
      have : (fun label : section10ConstrainedLabel scalars =>
          R.candidateMismatch (fun x => MvPolynomial.eval x P)
            ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm
              (a, label))) = fun _ => False := by
        funext label
        simp only [eq_iff_iff, iff_false]
        intro hcand
        have hkey := section10_candidateMismatch_imp_labelPoint_zero d d' hkdd'
          scalars hscalars tuple CA CB
          ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm (a, label))
          P hcand
        -- The edge's left vertex is `a`, so `D_{e.1.1} = D_a = D = 0`, contradiction.
        exact hkey.1 hDzero
      rw [this]; exact Probability.eventProb_false
    rw [hempty]
    unfold section10SchwartzZippelFraction
    apply div_nonneg
    · have hF0 : (0 : ℝ) ≤ Fintype.card F := by positivity
      positivity
    · have hlt := section10_constrainedLabel_tupleArity_lt_card scalars hscalars
      have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hk : (k : ℝ) ≤ Fintype.card F := by exact_mod_cast le_of_lt hlt
      have h1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast le_of_lt hF1
      have : (0 : ℝ) ≤ (Fintype.card F - k : ℝ) := by linarith
      have : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith
      positivity
  · -- If `D ≠ 0`, the fiber event ⊆ {labelPoint is a zero of `D`}; apply SZ.
    have hmono :
        Probability.eventProb (fun label : section10ConstrainedLabel scalars =>
            R.candidateMismatch (fun x => MvPolynomial.eval x P)
              ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm
                (a, label))) ≤
          Probability.eventProb (fun label : section10ConstrainedLabel scalars =>
            MvPolynomial.eval (section10LabelPoint label.1) D = 0) := by
      apply Probability.eventProb_mono
      intro label hcand
      have hkey := section10_candidateMismatch_imp_labelPoint_zero d d' hkdd'
        scalars hscalars tuple CA CB
        ((section10ConstrainedEdgeEquiv (m := m) (k := k) (N := N) scalars).symm (a, label))
        P hcand
      -- The edge's left vertex is `a`, its label is `label.1`.
      exact hkey.2
    refine hmono.trans ?_
    have hdeg : D.totalDegree ≤ (k + 1) * d' :=
      section10DiffPoly_totalDegree_le d d' hkdd' scalars hscalars tuple CA a P hP
    have hSZ := section10_constrainedLabel_zeroProb_le scalars hscalars D hDzero hdeg
    refine hSZ.trans ?_
    rw [section10_szFraction_eq scalars hscalars]

end

/-- **The deltaMin first-branch squared bound.**  When `δ` is at
least the §10 threshold `rmLeftPointReaderDeltaMin source k`, and the source profile
agrees with the concrete field/degree (`source.fieldCard = |F|`,
`source.decodingDegree = d'`), the first `max`-branch `√((d'·(k+1))/(|F|−k))`
squares to the Schwartz–Zippel ratio: `(k+1)·d'/((|F|:ℝ)−k) ≤ δ²`. -/
theorem section10_deltaMin_sq_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k d' : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source : ReedMullerDomainProfile) {δ : ℝ}
    (hfc : source.fieldCard = Fintype.card F) (hdd : source.decodingDegree = d')
    (hδ_min : rmLeftPointReaderDeltaMin source k ≤ δ) :
    (((k + 1) * d' : ℕ) : ℝ) / ((Fintype.card F : ℝ) - k) ≤ δ ^ 2 := by
  classical
  have hk_lt : k < Fintype.card F :=
    section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  -- The first branch `√A ≤ rmLeftPointReaderDeltaMin source k ≤ δ`.
  have hbranch :
      Real.sqrt
        (((source.decodingDegree * (k + 1) : ℕ) : ℝ) /
          ((source.fieldCard - k : ℕ) : ℝ)) ≤ δ := by
    refine le_trans ?_ hδ_min
    unfold rmLeftPointReaderDeltaMin
    exact le_max_left _ _
  have hnum : ((source.decodingDegree * (k + 1) : ℕ) : ℝ) = (((k + 1) * d' : ℕ) : ℝ) := by
    rw [hdd]; push_cast; ring
  have hden : ((source.fieldCard - k : ℕ) : ℝ) = (Fintype.card F : ℝ) - k := by
    rw [hfc]
    have : k ≤ Fintype.card F := le_of_lt hk_lt
    push_cast [Nat.cast_sub this]; ring
  rw [hnum, hden] at hbranch
  -- The radicand is nonnegative.
  have hrad_nonneg : (0 : ℝ) ≤ (((k + 1) * d' : ℕ) : ℝ) / ((Fintype.card F : ℝ) - k) := by
    have hkR : (k : ℝ) < Fintype.card F := by exact_mod_cast hk_lt
    apply div_nonneg
    · positivity
    · linarith
  -- `δ ≥ √(rad) ≥ 0`, so `rad = (√rad)² ≤ δ²`.
  calc (((k + 1) * d' : ℕ) : ℝ) / ((Fintype.card F : ℝ) - k)
      = (Real.sqrt ((((k + 1) * d' : ℕ) : ℝ) / ((Fintype.card F : ℝ) - k))) ^ 2 := by
        rw [Real.sq_sqrt hrad_nonneg]
    _ ≤ δ ^ 2 := by
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbranch 2

/-- **The Schwartz–Zippel absorption `habsorb`.**  With the deltaMin first-branch squared
bound `(k+1)·d'/((|F|:ℝ)−k) ≤ δ²`, the `2/δ` list bound, and the floor
`4 ≤ mismatchConstant`, the list-times-fraction product absorbs into `mismatchConstant·δ`:
`(2/δ)·section10SchwartzZippelFraction ≤ mismatchConstant·δ`.  The Schwartz–Zippel scaling
factor `2|F|/(|F|−1) ≤ 4` is controlled by the field floor `hK`. -/
theorem section10_mismatch_habsorb {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k d' : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source : ReedMullerDomainProfile) {δ mismatchConstant : ℝ}
    (hfc : source.fieldCard = Fintype.card F) (hdd : source.decodingDegree = d')
    (hδ_min : rmLeftPointReaderDeltaMin source k ≤ δ) (hδ_pos : 0 < δ)
    (hK : 281474976710656 ≤ Fintype.card F)
    (hmc : 4 ≤ mismatchConstant) :
    (2 / δ) * section10SchwartzZippelFraction (F := F) k d' ≤ mismatchConstant * δ := by
  classical
  have hk_lt : k < Fintype.card F :=
    section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  have hkR : (k : ℝ) < Fintype.card F := by exact_mod_cast hk_lt
  have hFR : (281474976710656 : ℝ) ≤ Fintype.card F := by exact_mod_cast hK
  have hFk_pos : (0 : ℝ) < (Fintype.card F : ℝ) - k := by linarith
  have hF1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  -- `δ² ≥ (k+1)·d'/((|F|:ℝ)−k)`.
  have hδsq := section10_deltaMin_sq_ge scalars hscalars source hfc hdd hδ_min
  have hnumcast : (((k + 1) * d' : ℕ) : ℝ) = ((k : ℝ) + 1) * (d' : ℝ) := by push_cast; ring
  rw [hnumcast] at hδsq
  have hnum_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 1) * (d' : ℝ) := by positivity
  have hmc_nonneg : (0 : ℝ) ≤ mismatchConstant := le_trans (by norm_num) hmc
  unfold section10SchwartzZippelFraction
  -- Reduce to `2·SZ ≤ mismatchConstant·δ·δ` via `0 < δ`.
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ_pos]
  -- `2 * SZ = 2|F|/(|F|−1) · (ratio)` and `2|F|/(|F|−1) ≤ 4 ≤ mismatchConstant`.
  have hfactor : (2 : ℝ) * (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ≤ 4 := by
    rw [div_le_iff₀ hF1_pos]; linarith
  have hSZ_eq :
      2 * (((k : ℝ) + 1) * (d' : ℝ) * (Fintype.card F : ℝ) /
          (((Fintype.card F : ℝ) - k) * ((Fintype.card F : ℝ) - 1))) =
        ((2 : ℝ) * (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
          (((k : ℝ) + 1) * (d' : ℝ) / ((Fintype.card F : ℝ) - k)) := by
    field_simp
  rw [hSZ_eq]
  -- `factor · ratio ≤ 4 · ratio ≤ mismatchConstant · ratio ≤ mismatchConstant · δ² = mc·δ·δ`.
  have hratio_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 1) * (d' : ℝ) / ((Fintype.card F : ℝ) - k) :=
    div_nonneg hnum_nonneg (le_of_lt hFk_pos)
  calc ((2 : ℝ) * (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
          (((k : ℝ) + 1) * (d' : ℝ) / ((Fintype.card F : ℝ) - k))
      ≤ mismatchConstant *
          (((k : ℝ) + 1) * (d' : ℝ) / ((Fintype.card F : ℝ) - k)) := by
        apply mul_le_mul_of_nonneg_right (le_trans hfactor hmc) hratio_nonneg
    _ ≤ mismatchConstant * δ ^ 2 := by
        apply mul_le_mul_of_nonneg_left hδsq hmc_nonneg
    _ = mismatchConstant * δ * δ := by ring

theorem mem_reedMullerCandidateMessages_map_iff {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m d d' : ℕ} (hdd : d ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (f : (Fin m → F) → F) :
    f ∈ (reedMullerCandidateMessages hdd candidates hdeg).map (fun g => g.1) ↔
      ∃ P ∈ candidates, f = fun x => MvPolynomial.eval x P := by
  classical
  constructor
  · intro hf
    obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hf
    unfold reedMullerCandidateMessages at hg
    obtain ⟨P, _, hPg⟩ := List.mem_map.mp hg
    refine ⟨P.1, P.2, ?_⟩
    rw [← hgf, ← hPg]
    rfl
  · rintro ⟨P, hP, rfl⟩
    refine List.mem_map.mpr ⟨reedMullerDecodedEval hdd P (hdeg P hP), ?_, rfl⟩
    unfold reedMullerCandidateMessages
    exact List.mem_map.mpr ⟨⟨P, hP⟩, by simp, rfl⟩

/-- **Proposition 10.0.1 for the concrete reader.**  For the constructed word
`section10WordOf CB` and the per-`CA` Figure-8 oracle family `section10OracleFamilyOf CA`, the
§10 reader outside-list event probability is bounded by the average over the random choice of
the family's manifold outside-list acceptance probability.  This is
`section10_marginalOutsideTransfer` instantiated with `B = section10WordOf CB`,
`polyOf = section10PolyOf CA` (degree `≤ d'`), `hencoding = section10_encoding_of_satisfies`
(from the graph's satisfaction constraint), and the deterministic point and cover facts.  The
hidden `(i,t)` is summed over its fiber. -/
theorem section10_outsideTransfer_marginal {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {m k N : ℕ} [Nonempty (Fin N)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded) :
    @Probability.eventProb (section10ConstrainedEdge (m := m) (N := N) scalars) _
        (fun e =>
          section10OutsidePred d d' hkdd' scalars hscalars tuple CB
            (reedMullerCandidateMessages
              (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
              candidates hdeg) CA e) ≤
      Probability.avg (fun choice : PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
          Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := F) (F := F) (m := m)
          (section10WordOf d d' hkdd' scalars hscalars tuple CB)
          (section10OracleFamilyOf d d' hkdd' scalars hscalars tuple CA choice)
          candidates) := by
  classical
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr inferInstance
  -- The §10 outside predicate is the read-data outside event with the decoded
  -- messages, so the goal is exactly `section10_marginalOutsideTransfer` for the
  -- induced read data, the constructed word/polyOf, and the encoding identity.
  let D := section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB
  have hdd : d ≤ d' := (Nat.le_mul_of_pos_left d (Nat.succ_pos k)).trans hkdd'
  let messages := (reedMullerCandidateMessages hdd candidates hdeg).map (fun f => f.1)
  apply section10_marginalOutsideTransfer scalars hscalars tuple D messages
    (section10WordOf d d' hkdd' scalars hscalars tuple CB)
    (section10PolyOf d d' hkdd' scalars hscalars tuple CA)
    (section10PolyOf_totalDegree_le d d' hkdd' scalars hscalars tuple CA)
    candidates
    -- `pointArg e = section10EdgeRight e.1` (definitional).
    (fun e => rfl)
    -- `pointVal e = B (section10EdgeRight e.1) = fieldValueOfDecoded (CB right)`.
    (fun e => rfl)
    -- `hencoding`: the encoding identity from the satisfaction constraint.
    (fun e hsat => section10_encoding_of_satisfies d d' hkdd' scalars hscalars tuple
      CA CB e hsat)
    -- `hcover`: a candidate `P` is read by its own decoded message `fun x => eval x P`.
    (fun _ P hP _ =>
      ⟨fun x => MvPolynomial.eval x P,
        (mem_reedMullerCandidateMessages_map_iff hdd candidates hdeg _).mpr ⟨P, hP, rfl⟩,
        rfl⟩)

/-- **The parameter hypotheses of the §10 list-decoding clause.**  The word
`B = section10WordOf CB`, the per-`CA` Figure-8 oracle family `section10OracleFamilyOf CA`,
the deterministic cover (`section10_coverBad_pred`), Proposition 10.0.1
(`section10_outsideTransfer_marginal`) and Proposition 10.0.2
(`section10_mismatchBound_discharged`) are all defined or proved in this file.  This structure
only collects the numerical hypotheses:

* the hypotheses of `theorem18_exists_candidates_for_all_oracles`
  (`hm3`, `hd0`, `hK`, `hFreg`, `hPatchedStable`, `hfield`) and the threshold domination
  `hδ_dominates`;
* the consistency conditions `hsource_fieldCard`, `hsource_decodingDegree` (the abstract
  source profile agrees with the concrete field and decoding degree), used by the deltaMin
  first-branch Schwartz–Zippel absorption; and
* the floor `hmismatchConstant : 4 ≤ mismatchConstant`. -/
structure Section10ListDecodingData {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (source : ReedMullerDomainProfile) (soundnessConstant : ℝ) where
  /-- The restriction-mismatch absorbed constant (Schwartz–Zippel). -/
  mismatchConstant : ℝ
  /-- Theorem 18 hypothesis: `m ≥ 3`. -/
  hm3 : 3 ≤ m
  /-- Theorem 18 hypothesis: decoding degree `≥ 1`. -/
  hd0 : 1 ≤ d'
  /-- Field-cardinality floor `2^48 ≤ |F|`, used by the list-decoding clause and by the
  Schwartz–Zippel mismatch bound `section10_mismatchBound_discharged`. -/
  hK : 281474976710656 ≤ Fintype.card F
  /-- Theorem 18 hypothesis: the field-regularity floor. -/
  hFreg : 1048576 * m * d' ≤ Fintype.card F
  /-- Theorem 18 hypothesis: patched stability. -/
  hPatchedStable : Theorem18PatchedStable F F d'
  /-- Theorem 18 hypothesis: the quartic field budget. -/
  hfield : PCP.MRLowDegree.formalMR21QuarticFieldBudget F F m d'
  /-- The §10 threshold dominates the Theorem 18 lower bound on the admissible range. -/
  hδ_dominates :
    ∀ δ : ℝ, rmLeftPointReaderDeltaMin source k ≤ δ →
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound F F m d' ≤ δ
  /-- The soundness-constant slack `mrErr + mismatchConstant ≤ soundnessConstant`. -/
  hsound : PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant ≤ soundnessConstant
  /-- Consistency condition: the abstract source-profile field cardinality is the
  concrete `|F|` (feeds the deltaMin first-branch Schwartz–Zippel absorber). -/
  hsource_fieldCard : source.fieldCard = Fintype.card F
  /-- Consistency condition: the abstract source-profile decoding degree is the
  concrete `d'` (feeds the deltaMin first-branch Schwartz–Zippel absorber). -/
  hsource_decodingDegree : source.decodingDegree = d'
  /-- The absorbed-constant floor `4 ≤ mismatchConstant` (with `hK`, this dominates
  the `2|F|/(|F|−1)` Schwartz–Zippel scaling factor). -/
  hmismatchConstant : 4 ≤ mismatchConstant

/-- Lift a mismatch bound for candidate polynomials to their decoded message list. -/
theorem section10_mismatchBound_of_candidateEvaluations
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N d d' : ℕ} {E : Type} [Fintype E]
    (D : Section10ReadData F m k N E) (hdd : d ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    {frac listBound mismatchConstant δ : ℝ} (hfrac : 0 ≤ frac)
    (hper : ∀ P ∈ candidates,
      Probability.eventProb (fun e => D.candidateMismatch (fun x => MvPolynomial.eval x P) e) ≤ frac)
    (hcard : (candidates.card : ℝ) ≤ listBound)
    (habsorb : listBound * frac ≤ mismatchConstant * δ) :
    Probability.eventProb (fun e => D.mismatchEvent
      ((reedMullerCandidateMessages hdd candidates hdeg).map (fun f => f.1)) e) ≤
      mismatchConstant * δ := by
  classical
  let messages := (reedMullerCandidateMessages hdd candidates hdeg).map (fun f => f.1)
  apply section10_mismatchBound D messages hfrac _ _ habsorb
  · intro f hf
    obtain ⟨P, hP, rfl⟩ := (mem_reedMullerCandidateMessages_map_iff hdd candidates hdeg f).mp
      (List.mem_toFinset.mp hf)
    exact hper P hP
  · have hlen : messages.length = candidates.card :=
      (List.length_map _).trans (reedMullerCandidateMessages_length hdd candidates hdeg)
    have hcount : messages.toFinset.card ≤ candidates.card :=
      (List.toFinset_card_le messages).trans_eq hlen
    exact (Nat.cast_le.mpr hcount).trans hcard

set_option maxHeartbeats 1600000 in
/-- **Proposition 10.0.2 for the concrete reader.**  The §10 reader restriction-mismatch
event probability is bounded by `mismatchConstant·δ` for any candidate set of size `≤ 2/δ`.
The proof combines `section10_mismatchBound` (the union bound), the per-candidate
Schwartz–Zippel lemma `section10_perCandidate_le` (each candidate's matched-yet-mismatched
probability is `≤ section10SchwartzZippelFraction`), the `2/δ` list bound, and the deltaMin
first-branch absorption `section10_mismatch_habsorb`. -/
theorem section10_mismatchBound_discharged {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {m k N : ℕ} [Nonempty (Fin N)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuple : Fin N → Fin k → (Fin m → F))
    (source : ReedMullerDomainProfile) {δ mismatchConstant : ℝ}
    (hfc : source.fieldCard = Fintype.card F) (hdd : source.decodingDegree = d')
    (hδ_min : rmLeftPointReaderDeltaMin source k ≤ δ) (hδ_pos : 0 < δ)
    (hK : 281474976710656 ≤ Fintype.card F) (hmc : 4 ≤ mismatchConstant)
    (CB : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
      (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : (section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (hcard_le : (candidates.card : ℝ) ≤ 2 / δ) :
    @Probability.eventProb (section10ConstrainedEdge (m := m) (N := N) scalars) _
        (fun e =>
          section10MismatchPred d d' hkdd' scalars hscalars tuple CB
            (reedMullerCandidateMessages
              (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
              candidates hdeg) CA e) ≤
      mismatchConstant * δ := by
  classical
  have hdd0 : d ≤ d' := le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'
  -- The per-candidate Schwartz–Zippel fraction is nonnegative.
  have hk_lt : k < Fintype.card F :=
    section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  have hfrac_nonneg : (0 : ℝ) ≤ section10SchwartzZippelFraction (F := F) k d' := by
    unfold section10SchwartzZippelFraction
    have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hkR : (k : ℝ) < Fintype.card F := by exact_mod_cast hk_lt
    have h1R : (1 : ℝ) < Fintype.card F := by exact_mod_cast hF1
    apply div_nonneg
    · positivity
    · have : (0 : ℝ) ≤ (Fintype.card F - k : ℝ) := by linarith
      have : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith
      positivity
  -- Absorb: `(2/δ)·SZ ≤ mismatchConstant·δ`.
  have habsorb :
      (2 / δ) * section10SchwartzZippelFraction (F := F) k d' ≤ mismatchConstant * δ :=
    section10_mismatch_habsorb scalars hscalars source hfc hdd hδ_min hδ_pos hK hmc
  exact section10_mismatchBound_of_candidateEvaluations
    (section10ReadDataOf d d' hkdd' scalars hscalars tuple CA CB) hdd0 candidates hdeg hfrac_nonneg
    (fun P hP => section10_perCandidate_le d d' hkdd' scalars hscalars tuple CA CB P (hdeg P hP))
    hcard_le habsorb

/-- **The §10 per-tuple `LeftPointReaderLDRC`.**  The manifold-vs-point RM-LPR reader for
one fixed `k`-tuple input (Construction 1, the input-specific part).  Carriers: source
`D = reedMullerFunctionDomain F m d d'`, left alphabet `Σ_A = section10SigmaA`, right alphabet
`Σ_B = fieldValueFunctionDomain F`; the `evalGraph` is `section10TuplePointGraph`.

The `encoding` field (Construction 1 "Encoding": `C_A(a) = f_{|μ_a}`, `C_B(b) = f(b)`, every
edge satisfied and reads `f`) is proved from the correctness identities
`section10ManifoldRestrictionPoly_eval_tupleNode` / `_eval_labelPoint`.  The `listDecoding`
field (the §10.2.2 list-decoding clause) is `section10_listDecodingClause_of_theorem18`, which
applies Theorem 18 (`theorem18_exists_candidates_for_all_oracles`) through
`ldtCandidateList_to_reedMullerClause_of_two_event_cover`, with Proposition 10.0.1 from
`section10_outsideTransfer_marginal` and Proposition 10.0.2 from
`section10_mismatchBound_discharged`.  The `ldData` bundle (`Section10ListDecodingData`)
supplies the numerical hypotheses. -/
def section10LeftPointReader {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Fˣ]
    {m k N : ℕ} [Nonempty (Fin N)] (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source : ReedMullerDomainProfile)
    (hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin source k)
    (hdeltaMin_lt_one : rmLeftPointReaderDeltaMin source k < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (tuple : Fin N → Fin k → (Fin m → F))
    (ldData : Section10ListDecodingData d d' hkdd' scalars hscalars tuple source
      soundnessConstant) :
    LeftPointReaderLDRC
      (section10SourceDomain m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'))
      (section10Target (F := F)) k N tuple where
  SigmaA := section10SigmaA (F := F) k d d' hkdd'
  evalGraph := section10TuplePointGraph d d' hkdd' scalars hscalars tuple
  quality := section10Quality source k hdeltaMin_pos hdeltaMin_lt_one
  soundnessConstant := soundnessConstant
  soundnessConstant_pos := hsoundnessConstant_pos
  encoding := by
    classical
    -- Construction-1 `Encoding`: `C_A(a) = f_{|μ_a}` (restriction), `C_B(b) = f(b)`.
    intro f
    obtain ⟨P, hPdeg, hPeq⟩ := f.2
    -- Left assignment: the manifold restriction of `P`, landing in `Σ_A,enc`.
    refine ⟨fun a =>
        ⟨fun x : Fin 4 → F =>
            MvPolynomial.eval x (section10ManifoldRestrictionPoly scalars tuple a P),
          ⟨section10ManifoldRestrictionPoly scalars tuple a P,
            le_trans
              (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple a P)
              (by
                calc P.totalDegree * (k + 1) ≤ d * (k + 1) := by
                      exact Nat.mul_le_mul_right _ hPdeg
                  _ = (k + 1) * d := by ring),
            rfl⟩⟩,
      fun b => fieldValueDecoded (f.1 b), ?_⟩
    intro e
    -- The restriction's evaluation table reads `f` at the label point and tuple
    -- nodes; everything reduces to the correctness identities.
    refine ⟨⟨trivial, ?_⟩, ?_, ?_⟩
    · -- proj = fieldValueDecoded(restriction(labelPoint(label e))) = C_B(right e).
      simp only [section10TuplePointGraph, section10LeftComposableGraph,
        section10ComposableGraph, section10Proj, section10ConstrainedEdgeLabel,
        section10ConstrainedEdgeLeft, section10ConstrainedEdgeRight,
        section10EdgeLabel, section10EdgeLeft, section10EdgeRight,
        FunctionDomain.encodedToDecoded, fieldValueDecoded]
      rw [section10ManifoldRestrictionPoly_eval_labelPoint, hPeq]
    · -- Tuple read via `section10ManifoldRestrictionPoly_eval_tupleNode`.
      intro j
      simp only [section10TuplePointGraph, section10LeftComposableGraph,
        section10ComposableGraph, section10Eval, section10ConstrainedEdgeLeft,
        section10EdgeLeft, section10TupleIndex, FunctionDomain.encodedToDecoded]
      rw [section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars, hPeq]
    · -- Point read: `evalp(b, C_B(b)) = f(b)`.
      simp only [section10TuplePointGraph, section10LeftComposableGraph,
        section10ComposableGraph, LeftTuplePointEvaluationGraph.PointVertexReads,
        section10ConstrainedEdgeRight, section10EdgeRight,
        FunctionDomain.encodedToDecoded, fieldValueOfDecoded, fieldValueDecoded]
  listDecoding := by
    -- The §10.2.2 list-decoding clause, from `section10_listDecodingClause_of_theorem18`.
    -- The three abstract events are the §10 graph predicates (`section10EdgeBadPred`,
    -- `section10OutsidePred`, `section10MismatchPred`); the deterministic cover is
    -- `section10_coverBad_pred`; `outsideTransfer` and `mismatchBound` are supplied below; the
    -- Theorem 18 parameter hypotheses come from `ldData`.
    intro CB δ hδ_min hδ_lt
    have hδ_pos : 0 < δ := lt_of_lt_of_le hdeltaMin_pos hδ_min
    -- The random-choice fiber is nonempty (a non-forced scalar exists, `N ≥ 1`).
    have : Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} :=
      section10_choiceValue_nonempty scalars hscalars
    have : Nonempty (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
        Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) :=
      ⟨fun _ => Classical.arbitrary _⟩
    -- The clause from Theorem 18 (the `δ_min`/`l_max` shape matches `quality`).
    exact
      section10_listDecodingClause_of_theorem18
        (F := F) (m := m) (d := d) (d' := d')
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
        (section10ConstrainedEdge (m := m) (N := N) scalars)
        ((section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.A →
          (section10SigmaA (F := F) k d d' hkdd').Decoded)
        ((section10TuplePointGraph d d' hkdd' scalars hscalars tuple).base.graph.B →
          (section10Target (F := F)).Decoded)
        (section10EdgeBadPred d d' hkdd' scalars hscalars tuple)
        (section10OutsidePred d d' hkdd' scalars hscalars tuple)
        (section10MismatchPred d d' hkdd' scalars hscalars tuple)
        source k soundnessConstant ldData.mismatchConstant CB
        (section10WordOf d d' hkdd' scalars hscalars tuple CB)
        (PCP.MRLowDegree.ReedMuller.ManifoldLDTView F F m →
          Fin N × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
        (fun CA => section10OracleFamilyOf d d' hkdd' scalars hscalars tuple CA)
        ldData.hm3 ldData.hd0 ldData.hK ldData.hFreg
        ldData.hPatchedStable hδ_pos hδ_lt (ldData.hδ_dominates δ hδ_min)
        ldData.hfield
        -- Proposition 10.0.1: the averaged §10 marginal.
        (fun candidates hdeg CA =>
          section10_outsideTransfer_marginal d d' hkdd' scalars hscalars tuple CB
            candidates hdeg CA)
        -- Proposition 10.0.2: the Schwartz–Zippel
        -- restriction-mismatch bound, from `section10_mismatchBound`, the per-candidate
        -- SZ lemma, the `2/δ` list bound, and `δ² ≥ (k+1)·d'/(|F|−k)` for `δ ≥ δ_min`.
        (fun candidates hdeg CA hcard_le =>
          section10_mismatchBound_discharged d d' hkdd' scalars hscalars tuple source
            ldData.hsource_fieldCard ldData.hsource_decodingDegree hδ_min hδ_pos
            ldData.hK ldData.hmismatchConstant CB candidates hdeg CA hcard_le)
        (fun candidates hdeg CA e =>
          section10_coverBad_pred d d' hkdd' scalars hscalars tuple CB _ CA e)
        ldData.hsound hδ_min hδ_lt

end

/-! ## The algorithm (`RMLeftPointReaderConstructionAlgorithm`)

The per-tuple `section10LeftPointReader` packaged into one
`RMLeftPointReaderConstructionAlgorithm`, the §10 analog of `section11HadLRAlgorithm`.  The
carriers `A = Section10Left`, `B = Section10Right`, `Ω = Section10Label`, and the left alphabet
`Σ_A = section10SigmaA` are tuple-independent (the manifold shape depends only on
`⟨i,x,y₁,y₂⟩`, not on the tuple values), so every uniform-structure equivalence is
`Equiv.refl` and every uniformity law is `rfl`.

The per-tuple `listDecoding` proof applies Theorem 18 with the hypotheses from `ldData`.  The
right-regularity law `output_rightDegree_eq` uses the constrained graph's `pointDegree_eq`,
proved by `section10_constrainedRightDegree_eq`; it depends on excluding the curve-node edges
(see `section10_rightDegreeAt_zero_ge`).  The four structural bound lemmas follow the
algorithm. -/

noncomputable section

open scoped BigOperators

/-- The §10 RM-LPR structural parameters, the cardinalities of the constrained graph.
`degLeft` is the constrained left-degree `|section10ConstrainedLabel|` (the left degree after
the curve-node exclusion); `degRight` is the §10 right degree `section10RightDegree`; `size`
is the total `|A|+|B|+|E_c|` over the constrained edge set; `block = (k+1)·d` is the target
encoding degree. -/
def section10RMLPRParams (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) {k : ℕ} {N : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) [Nonempty (Fin N)] :
    EdgeReaderStructuralParameters where
  size :=
    Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
      Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars)
  block := (k + 1) * d
  degLeft := Fintype.card (section10ConstrainedLabel scalars)
  degRight := section10RightDegree (F := F) m N scalars
  size_pos := by
    classical
    have : 0 < Fintype.card (Section10Right F m) := Fintype.card_pos
    omega
  degLeft_pos := by
    classical
    rw [section10_constrainedLabel_card scalars hscalars]
    -- `|section10ConstrainedLabel| = (|F|−k)·(|F|−1)·|F|·|F|`.  A field has `≥ 2`
    -- elements, and the `k` distinct curve nodes force `k < |F|`.
    have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hk_lt : k < Fintype.card F :=
      section10_constrainedLabel_tupleArity_lt_card scalars hscalars
    have h1 : 0 < Fintype.card F - k := by omega
    have h2 : 0 < Fintype.card F - 1 := by omega
    positivity
  degRight_pos := by
    classical
    have hN : 0 < N := by
      have h := Fintype.card_pos (α := Fin N)
      rwa [Fintype.card_fin] at h
    have hF : 0 < Fintype.card F := Fintype.card_pos
    have hlabel : 0 < Fintype.card (section10ConstrainedLabel scalars) := by
      rw [section10_constrainedLabel_card scalars hscalars]
      have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hk_lt : k < Fintype.card F :=
        section10_constrainedLabel_tupleArity_lt_card scalars hscalars
      have h1 : 0 < Fintype.card F - k := by omega
      have h2 : 0 < Fintype.card F - 1 := by omega
      positivity
    unfold section10RightDegree
    have : 0 < Fintype.card F ^ (2 * m) := pow_pos hF _
    positivity

/--
**Lemma 8.1 construction algorithm** (§10): the §10 manifold-vs-point RM-LPR reader, packaged
as a single `RMLeftPointReaderConstructionAlgorithm`.

The uniform structure is the tuple-independent identification of the §10 carriers
(`A = Section10Left`, `B = Section10Right`, `Ω = Section10Label`, `Σ_A =
section10SigmaA`); every equiv is `Equiv.refl` and every uniformity law is `rfl`.
The source-code relative distance is the Schwartz–Zippel bound `distance_eventProb_le`.
The right-regularity law `output_rightDegree_eq` reduces to the per-tuple graph's
`pointDegree_eq`, proved over the constrained edge set
(`section10_constrainedRightDegree_eq`); the per-tuple `listDecoding` soundness comes from
Theorem 18 (`section10_listDecodingClause_of_theorem18`), and the per-tuple `ldData` bundle
supplies its numerical hypotheses.
-/
def section10RMLPRAlgorithm {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Fˣ]
    {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source target : ReedMullerDomainProfile)
    (hsource_fieldCard : source.fieldCard = Fintype.card F)
    (hsource_decodingDegree : source.decodingDegree = d')
    (hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin source k)
    (hdeltaMin_lt_one : rmLeftPointReaderDeltaMin source k < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_nonneg : 0 ≤ soundnessConstant)
    (hsoundnessConstant_pos : 0 < soundnessConstant)
    (ldData : ∀ tuple : Fin N → Fin k → (Fin m → F),
      Section10ListDecodingData d d' hkdd' scalars hscalars tuple source soundnessConstant)
    [Nonempty (Fin N)] [Nonempty (Section10Right F m)] :
    RMLeftPointReaderConstructionAlgorithm where
  sourceDomain :=
    section10SourceDomain m d d'
      (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
  targetDomain := section10Target (F := F)
  source := source
  target := target
  tupleArity := k
  tupleCount := N
  params := section10RMLPRParams F m d scalars hscalars
  quality := section10Quality source k hdeltaMin_pos hdeltaMin_lt_one
  instanceOf := fun tuple =>
    section10LeftPointReader d d' hkdd' scalars hscalars source
      hdeltaMin_pos hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos tuple
      (ldData tuple)
  uniform :=
    { sigmaA := section10SigmaA (F := F) k d d' hkdd'
      A := Section10Left F m N
      B := Section10Right F m
      Omega := Section10Label F
      fintypeA := inferInstance
      fintypeB := inferInstance
      fintypeOmega := inferInstance
      decEqA := inferInstance
      decEqB := inferInstance
      decEqOmega := inferInstance
      aEquiv := fun _ => Equiv.refl _
      bEquiv := fun _ => Equiv.refl _
      sigmaAEquiv := fun _ => Equiv.refl _
      sigmaAEncodedEquiv := fun _ => Equiv.refl _
      sigmaAEncodedEquiv_decoded := fun _ _ => rfl
      labelEquiv := fun _ => Equiv.refl _
      pointAssoc := fun b => b
      pointAssoc_uniform := fun _ _ => rfl
      proj := fun a σ ξ =>
        fieldValueDecoded (section10Proj (F := F) σ.1 ξ)
      proj_uniform := fun _ _ _ _ => rfl }
  output_sigmaA_eq := fun _ => rfl
  output_sigmaA_transport_uniform := fun _ _ => rfl
  output_sat_trivial := fun _ _ _ => trivial
  soundnessConstant := soundnessConstant
  soundnessConstant_nonneg := hsoundnessConstant_nonneg
  output_soundnessConstant_le := fun _ => le_refl _
  sourcePointNonempty := by
    classical
    exact ⟨(0 : Fin m → F)⟩
  sourceDecodedNonempty := by
    classical
    -- The zero polynomial's evaluation table is a decoded source message.
    refine ⟨⟨fun _ => (0 : F), ⟨0, ?_, ?_⟩⟩⟩
    · simp
    · funext x; simp
  uniformANonempty := by
    classical
    have hN : Nonempty (Fin N) := inferInstance
    exact ⟨(Classical.arbitrary (Fin N), 0, 0, 0)⟩
  sourceCodeRelativeDistance := (source.decodingDegree : ℝ) / (source.fieldCard : ℝ)
  sourceCodeRelativeDistance_nonneg := by
    have h0 : (0 : ℝ) ≤ (source.decodingDegree : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ (source.fieldCard : ℝ) := by positivity
    positivity
  sourceCodeRelativeDistance_le := le_refl _
  source_code_relative_distance := by
    classical
    -- Two distinct decoded source messages are degree-`≤ d'` polynomials; they
    -- agree on at most a `d'/|F|` fraction of points (Schwartz–Zippel).
    intro f g hfg
    obtain ⟨P, hPdeg, hPeq⟩ := f.2
    obtain ⟨Q, hQdeg, hQeq⟩ := g.2
    have hPQ : P ≠ Q := by
      intro h
      apply hfg
      apply Subtype.ext
      rw [hPeq, hQeq, h]
    have hbound :=
      Codes.ReedMuller.distance_eventProb_le (K := F) (n := m) (d := d')
        hPQ hPdeg hQdeg
    have hRHS : (d' : ℝ) / (Fintype.card F : ℝ) =
        (source.decodingDegree : ℝ) / (source.fieldCard : ℝ) := by
      rw [hsource_decodingDegree, hsource_fieldCard]
    rw [hRHS] at hbound
    have heq :
        (fun p : (section10SourceDomain m d d'
            (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Point =>
          f.1 p = g.1 p) =
          (fun x : Fin m → F =>
            MvPolynomial.eval x P = MvPolynomial.eval x Q) := by
      rw [hPeq, hQeq]; rfl
    rw [show
        (fun p : (section10SourceDomain m d d'
            (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Point =>
          f.1 p = g.1 p) =
          (fun x : Fin m → F =>
            MvPolynomial.eval x P = MvPolynomial.eval x Q) from heq]
    exact hbound
  pointAssociationMultiplicity := 1
  pointAssociationMultiplicity_pos := Nat.one_pos
  output_pointAssociation_regular := by
    intro tuple p
    classical
    -- `point = id`, so the fibre over `p` is the singleton `{p}`.
    let fiberPoint :
        {b //
          (section10LeftPointReader d d' hkdd' scalars hscalars source hdeltaMin_pos
              hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos tuple
              (ldData tuple)).evalGraph.point b = p} :=
      ⟨p, rfl⟩
    have : Unique
        {b //
          (section10LeftPointReader d d' hkdd' scalars hscalars source hdeltaMin_pos
              hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos tuple
              (ldData tuple)).evalGraph.point b = p} :=
      ⟨⟨fiberPoint⟩, fun b => by
        apply Subtype.ext
        change
          (section10LeftPointReader d d' hkdd' scalars hscalars source hdeltaMin_pos
              hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos tuple
              (ldData tuple)).evalGraph.point b.1 = p
        exact b.2⟩
    exact Fintype.card_unique
  output_quality_eq := fun _ => rfl
  output_size_le := fun _ => le_refl _
  output_leftDegree_eq := by
    intro tuple a
    -- The §10 left degree is the constrained label-set cardinality (the left degree
    -- after the curve-node exclusion).
    show ComposableConstraintGraph.leftDegreeAt _ a = _
    unfold ComposableConstraintGraph.leftDegreeAt section10RMLPRParams
    exact section10_constrainedLeftDegree_card (F := F) (m := m) (k := k) (N := N)
      scalars a
  output_rightDegree_eq := by
    intro tuple b
    -- The §10 right degree law reduces to the per-tuple graph's `pointDegree_eq`
    -- (right regularity over the constrained edge set, proved by
    -- `section10_constrainedRightDegree_eq` inside `section10TuplePointGraph`).
    have h :=
      (section10LeftPointReader (F := F) d d' hkdd' scalars hscalars source
          hdeltaMin_pos hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos
          tuple (ldData tuple)).evalGraph.pointDegree_eq b
    -- `pointDegree = section10RightDegree m N scalars = params.degRight`.
    exact h
  -- Def 7.5(4) for the §8.1/§10 base: the §10 left tuple evaluator is point
  -- evaluation `section10Eval scalars σ.1 j = σ.1 (section10TupleNodePoint scalars j)`
  -- (`section10LeftComposableGraph.eval`), so this is `rfl`; the low-degree test enters only
  -- through the separate `listDecoding` field (Theorem 18).
  leftEvalPoints := fun _ _ j => section10TupleNodePoint (F := F) scalars j
  leftEvalValueEquiv := fun _ => Equiv.refl F
  eval_leftEvalPoints := fun _ _ _ _ => rfl
  -- Uniformity: the §10 base `leftEvalPoints` ignores the query vertex (`rfl`).
  leftEvalPoints_aIndep := fun _ _ _ _ => rfl
  -- Uniformity: the §10 base uniform value transport is the identity on `F`
  -- (`leftEvalValueEquiv = Equiv.refl F`, `output_sigmaA_eq = rfl`), so the cast factor is `rfl`.
  leftEvalValueEquiv_uniform := Equiv.refl F
  leftEvalValueEquiv_uniform_eq := fun _ => rfl
  -- Def 7.5(5) ancestor points: the §10 base `proj a σ ξ = fieldValueDecoded
  -- (section10Proj σ.1 ξ)` and `section10Proj σ.1 ξ = σ.1 (section10LabelPoint ξ)`, so the
  -- per-point projection law is `rfl` with the read point `section10LabelPoint ξ` and encode
  -- `fieldValueDecoded`.  Distinct from `leftEvalPoints`'s `section10TupleNodePoint`.
  leftProjPoints := fun _ _ ξ => section10LabelPoint (F := F) ξ
  leftProjEncode := fun _ v => fieldValueDecoded v
  proj_leftProjValue := fun _ _ _ _ => rfl
  -- Def 7.6(2) for the §8.1/§10 base: the §10 point evaluator is the field-value read
  -- (`evalPoint b X = fieldValueOfDecoded X`), `leftEvalValueEquiv = Equiv.refl F`,
  -- so the point-eval field-value law is `rfl`; the extractor `fieldValueOfDecoded` is injective
  -- on the one-point field domain via `fieldValue_decoded_eq_iff_value`.
  pointEvalValueExtract := fun _ X => fieldValueOfDecoded X
  evalPoint_pointEvalValue := fun _ _ _ => rfl
  pointEvalValueExtract_inj := fun _ X X' h =>
    (fieldValue_decoded_eq_iff_value X X').mpr h
  -- §10 point-extractor ∘ proj-encode = id: `fieldValueOfDecoded (fieldValueDecoded v) = v`.
  pointEvalValueExtract_leftProjEncode := fun _ v => fieldValueOfDecoded_fieldValueDecoded v

/-- **Coordinate-0 distinctness of the §10 RM-LPR ancestor points.**  For the §10 RM-LPR
algorithm `section10RMLPRAlgorithm`, the Def 7.5(4) tuple-evaluation point
`leftEvalPoints a j` (the curve tuple node `p_j = (q_j,1,0,0)`) and the Def 7.5(5) ancestor
projection point `leftProjPoints a' (label e)` (the label point of the constrained edge `e`,
whose curve scalar is `t ∉ {q_0,…,q_{k-1}}`) differ at coordinate `0`: the node reads the curve
node `q_j`, the constrained label reads `t ∉ {q_j}`.  This is
`section10TupleNodePoint_ne_constrainedLabelPoint`, and it supplies the distinctness hypothesis
`hdistinct` of the §9.3 reconstruction (the paper's Prop 18.4). -/
theorem section10RMLPRAlgorithm_leftEvalProj_coord0_distinct {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {m k N : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source target : ReedMullerDomainProfile)
    (hsource_fieldCard : source.fieldCard = Fintype.card F)
    (hsource_decodingDegree : source.decodingDegree = d')
    (hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin source k)
    (hdeltaMin_lt_one : rmLeftPointReaderDeltaMin source k < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_nonneg : 0 ≤ soundnessConstant)
    (hsoundnessConstant_pos : 0 < soundnessConstant)
    (ldData : ∀ tuple : Fin N → Fin k → (Fin m → F),
      Section10ListDecodingData d d' hkdd' scalars hscalars tuple source soundnessConstant)
    [Nonempty (Fin N)] [Nonempty (Section10Right F m)]
    (tuple : Fin (section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).tupleCount →
      Fin (section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).tupleArity →
      (section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).sourceDomain.Point)
    (a a' : ((section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).instanceOf
          tuple).evalGraph.base.graph.A)
    (j : Fin (section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).tupleArity)
    (e : ((section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).instanceOf
          tuple).evalGraph.base.graph.Edge) :
    ((section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).leftEvalPoints
          tuple a j) (0 : Fin 4) ≠
      ((section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).leftProjPoints
          tuple a' (((section10RMLPRAlgorithm d d' hkdd' scalars hscalars source target
        hsource_fieldCard hsource_decodingDegree hdeltaMin_pos hdeltaMin_lt_one
        soundnessConstant hsoundnessConstant_nonneg hsoundnessConstant_pos ldData).instanceOf
          tuple).evalGraph.base.graph.label e)) (0 : Fin 4) := by
  -- `leftEvalPoints a j = section10TupleNodePoint scalars j`,
  -- `leftProjPoints a' (label e) = section10LabelPoint (section10ConstrainedEdgeLabel scalars e)`.
  show section10TupleNodePoint (F := F) scalars j (0 : Fin 4) ≠
    section10LabelPoint (F := F) (section10ConstrainedEdgeLabel scalars e) (0 : Fin 4)
  -- Generalize `j`/`e` to their reducibly-normal types (`Fin k`,
  -- `section10ConstrainedEdge scalars`) so the coordinate rewrites match.
  have h : ∀ (j' : Fin k) (e' : section10ConstrainedEdge (m := m) (N := N) scalars),
      section10TupleNodePoint (F := F) scalars j' (0 : Fin 4) ≠
        section10LabelPoint (F := F) (section10ConstrainedEdgeLabel scalars e')
          (0 : Fin 4) := by
    intro j' e'
    rw [section10TupleNodePoint_zero]
    have hlabel0 : section10LabelPoint (F := F) (section10ConstrainedEdgeLabel scalars e')
        (0 : Fin 4) = e'.1.2.1 := by
      rw [section10LabelPoint_zero]; rfl
    rw [hlabel0]
    intro hcoord
    exact e'.2 (Finset.mem_image.2 ⟨j', Finset.mem_univ j', hcoord⟩)
  exact h j e

/-! ### The four `Lemma81RMLPRConstructionOutput` structural bounds -/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m k N : ℕ}

/-- The §10 left side `|A| = N·|F|^{3m}` is `≤ N·|F|^{c·m}` with `c = 3` (a
`Real.rpow` cast). -/
theorem section10_left_card_rpow_bound :
    ((Fintype.card (Section10Left F m N) : ℕ) : ℝ) ≤
      (N : ℝ) * Real.rpow (Fintype.card F : ℝ) (3 * (m : ℝ)) := by
  have hcard : Fintype.card (Section10Left F m N) = N * Fintype.card F ^ (3 * m) :=
    section10_left_card
  have hrpow : ((Fintype.card F : ℝ)).rpow (3 * (m : ℝ)) =
      (Fintype.card F : ℝ) ^ (3 * m) := by
    rw [show (3 : ℝ) * (m : ℝ) = ((3 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (3 * m)
  rw [hrpow]
  apply le_of_eq
  calc ((Fintype.card (Section10Left F m N) : ℕ) : ℝ)
      = ((N * Fintype.card F ^ (3 * m) : ℕ) : ℝ) := by rw [hcard]
    _ = (N : ℝ) * (Fintype.card F : ℝ) ^ (3 * m) := by push_cast; ring

/-- The §10 total edge count `|E| = |A|·|label| ≤ N·|F|^{3m}·|F|^4`. -/
theorem section10_edge_card_le_pow :
    Fintype.card (Section10Edge F m N k) ≤
      N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := by
  classical
  rw [section10_edge_card, section10_left_card, section10_label_card]
  have hlabel :
      Fintype.card F * (Fintype.card F - 1) * Fintype.card F * Fintype.card F ≤
        Fintype.card F ^ 4 := by
    calc
      Fintype.card F * (Fintype.card F - 1) * Fintype.card F * Fintype.card F
          ≤ Fintype.card F * Fintype.card F * Fintype.card F * Fintype.card F := by
            gcongr; omega
      _ = Fintype.card F ^ 4 := by ring
  calc
    N * Fintype.card F ^ (3 * m) *
          (Fintype.card F * (Fintype.card F - 1) * Fintype.card F * Fintype.card F)
        ≤ N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := by gcongr
    _ = N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := rfl

/-- The §10 constrained edge count `|E_c| ≤ |E| ≤ N·|F|^{3m}·|F|^4` (the
curve-node exclusion only shrinks the bare edge set). -/
theorem section10_constrainedEdge_card_le_pow {scalars : Fin (k + 1) → F} :
    Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) ≤
      N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := by
  classical
  refine le_trans (Fintype.card_subtype_le _) ?_
  exact section10_edge_card_le_pow (F := F) (m := m) (k := k) (N := N)

/-- **The §10 size bound.** `size = |A|+|B|+|E_c| ≤ (3+|F|^4)·N·|F|^{3m}`,
hence `≤ C·N·|F|^{c·m}` for `C = 3+|F|^4`, `c = 3` (over the constrained edge
set). -/
theorem section10RMLPRAlgorithm_size_bound
    {scalars : Fin (k + 1) → F}
    [Nonempty (Fin N)] :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (Fintype.card F : ℝ) (c * (m : ℝ)) := by
  classical
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hN : 0 < N := by
    have h := Fintype.card_pos (α := Fin N); rwa [Fintype.card_fin] at h
  refine ⟨3 + (Fintype.card F : ℝ) ^ 4, 3, by positivity, by norm_num, ?_⟩
  have hrpow : ((Fintype.card F : ℝ)).rpow (3 * (m : ℝ)) =
      (Fintype.card F : ℝ) ^ (3 * m) := by
    rw [show (3 : ℝ) * (m : ℝ) = ((3 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (3 * m)
  rw [hrpow]
  have hright : Fintype.card (Section10Right F m) = Fintype.card F ^ m := by
    simp [Section10Right, Fintype.card_fin]
  have hleft : Fintype.card (Section10Left F m N) = N * Fintype.card F ^ (3 * m) :=
    section10_left_card
  have hmono : Fintype.card F ^ m ≤ Fintype.card F ^ (3 * m) := by
    apply Nat.pow_le_pow_right hF; omega
  have hone : 1 ≤ Fintype.card F ^ (3 * m) := Nat.one_le_pow _ _ hF
  have hedge :=
    section10_constrainedEdge_card_le_pow (F := F) (m := m) (k := k) (N := N)
      (scalars := scalars)
  have hnatbound :
      (Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) ≤
        N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) := by
    calc
      Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
            Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars)
          ≤ N * Fintype.card F ^ (3 * m) + Fintype.card F ^ m +
              N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := by
            rw [hleft, hright]; gcongr
      _ ≤ N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) := by
            nlinarith [hN, hmono, hone]
  calc
    ((Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) : ℝ)
        ≤ ((N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) : ℕ) : ℝ) := by
          exact_mod_cast hnatbound
    _ = (3 + (Fintype.card F : ℝ) ^ 4) * (N : ℝ) * (Fintype.card F : ℝ) ^ (3 * m) := by
          push_cast; ring

/-- **The §10 size bound with the exponent cap `c ≤ 6`.**  The same bound as
`section10RMLPRAlgorithm_size_bound`, also recording `c ≤ 6` for the per-`m` field exponent.
The §10 base has the witness `c = 3` (the `|F|^{3m}` left-vertex factor); the cap is used by
`lemma92_size_bridge_capped` in the §9.2 size bounds. -/
theorem section10RMLPRAlgorithm_size_bound_capped
    {scalars : Fin (k + 1) → F}
    [Nonempty (Fin N)] :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ c ≤ 6 ∧
      C ≤ 4 * (Fintype.card F : ℝ) ^ 4 ∧
      ((Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (Fintype.card F : ℝ) (c * (m : ℝ)) := by
  obtain ⟨C, c, hC, hc, hbound⟩ :=
    section10RMLPRAlgorithm_size_bound (F := F) (m := m) (k := k) (N := N) (scalars := scalars)
  -- The base witness is `c = 3`; reconstruct it directly so the literal cap `3 ≤ 6` is provable.
  -- The field-absorbed constant bound `C = 3+|F|^4 ≤ 4·|F|^4` exposes the `|F|`-power factor,
  -- which the §9.2 size bound folds into a field exponent.
  have hCbound : 3 + (Fintype.card F : ℝ) ^ 4 ≤ 4 * (Fintype.card F : ℝ) ^ 4 := by
    have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
      calc (1 : ℝ) = (1 : ℝ) ^ 4 := (one_pow _).symm
        _ ≤ (Fintype.card F : ℝ) ^ 4 := by gcongr
    nlinarith [hge1]
  refine ⟨3 + (Fintype.card F : ℝ) ^ 4, 3, by positivity, by norm_num, by norm_num, hCbound, ?_⟩
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hN : 0 < N := by
    have h := Fintype.card_pos (α := Fin N); rwa [Fintype.card_fin] at h
  have hrpow : ((Fintype.card F : ℝ)).rpow (3 * (m : ℝ)) =
      (Fintype.card F : ℝ) ^ (3 * m) := by
    rw [show (3 : ℝ) * (m : ℝ) = ((3 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (3 * m)
  rw [hrpow]
  have hright : Fintype.card (Section10Right F m) = Fintype.card F ^ m := by
    simp [Section10Right, Fintype.card_fin]
  have hleft : Fintype.card (Section10Left F m N) = N * Fintype.card F ^ (3 * m) :=
    section10_left_card
  have hmono : Fintype.card F ^ m ≤ Fintype.card F ^ (3 * m) := by
    apply Nat.pow_le_pow_right hF; omega
  have hone : 1 ≤ Fintype.card F ^ (3 * m) := Nat.one_le_pow _ _ hF
  have hedge :=
    section10_constrainedEdge_card_le_pow (F := F) (m := m) (k := k) (N := N)
      (scalars := scalars)
  have hnatbound :
      (Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) ≤
        N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) := by
    calc
      Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
            Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars)
          ≤ N * Fintype.card F ^ (3 * m) + Fintype.card F ^ m +
              N * Fintype.card F ^ (3 * m) * Fintype.card F ^ 4 := by
            rw [hleft, hright]; gcongr
      _ ≤ N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) := by
            nlinarith [hN, hmono, hone]
  calc
    ((Fintype.card (Section10Left F m N) + Fintype.card (Section10Right F m) +
          Fintype.card (section10ConstrainedEdge (m := m) (N := N) scalars) : ℕ) : ℝ)
        ≤ ((N * Fintype.card F ^ (3 * m) * (3 + Fintype.card F ^ 4) : ℕ) : ℝ) := by
          exact_mod_cast hnatbound
    _ = (3 + (Fintype.card F : ℝ) ^ 4) * (N : ℝ) * (Fintype.card F : ℝ) ^ (3 * m) := by
          push_cast; ring

/-- **The §10 block bound.** `block = (k+1)·d ≤ C·(k+enc+2)^p·log|F|`.
With `p = 2`, `C = 1/log|F|`, and `(k+1)·d ≤ (k+enc+2)²` (since `k+1 ≤ k+enc+2`
and `d ≤ source.encodingDegree ≤ k+enc+2` when `d = source.encodingDegree`). -/
theorem section10RMLPRAlgorithm_block_bound
    (source : ReedMullerDomainProfile) (d : ℕ) (hd : d = source.encodingDegree) :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      (((k + 1) * d : ℕ) : ℝ) ≤
        C * Real.rpow (((k + source.encodingDegree + 2 : ℕ) : ℝ)) p *
          PCP.logNatSize source.fieldCard := by
  have hpos : 0 < PCP.logNatSize source.fieldCard := logNatSize_pos _
  refine ⟨1 / PCP.logNatSize source.fieldCard, 2, by positivity, by norm_num, ?_⟩
  have hrpow : ((((k + source.encodingDegree + 2 : ℕ) : ℝ))).rpow (2 : ℝ) =
      (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) :=
    Real.rpow_natCast _ 2
  rw [hrpow]
  -- `(k+1)·d ≤ (k+enc+2)²`.
  have hnat : (k + 1) * d ≤ (k + source.encodingDegree + 2) ^ 2 := by
    subst hd
    calc (k + 1) * source.encodingDegree
        ≤ (k + source.encodingDegree + 2) * (k + source.encodingDegree + 2) := by
          apply Nat.mul_le_mul <;> omega
      _ = (k + source.encodingDegree + 2) ^ 2 := by ring
  have hcast : (((k + 1) * d : ℕ) : ℝ) ≤
      (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) := by
    have := hnat
    calc (((k + 1) * d : ℕ) : ℝ)
        ≤ (((k + source.encodingDegree + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ = (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) := by push_cast; ring
  calc (((k + 1) * d : ℕ) : ℝ)
      ≤ (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) := hcast
    _ = (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) * 1 := by ring
    _ = (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) *
          (PCP.logNatSize source.fieldCard / PCP.logNatSize source.fieldCard) := by
        rw [div_self (ne_of_gt hpos)]
    _ = 1 / PCP.logNatSize source.fieldCard *
          (((k + source.encodingDegree + 2 : ℕ) : ℝ)) ^ (2 : ℕ) *
          PCP.logNatSize source.fieldCard := by ring

/-- **The §10 left-degree bound.** `degLeft = |constrainedLabel| =
(|F|−k)·(|F|-1)·|F|·|F| ≤ |F|^4`, hence `≤ C·|F|^c` for `C = 1`, `c = 4` (over the
constrained label set). -/
theorem section10RMLPRAlgorithm_degLeft_bound
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((Fintype.card (section10ConstrainedLabel scalars) : ℕ) : ℝ) ≤
        C * Real.rpow (Fintype.card F : ℝ) c := by
  classical
  have hF : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
  have hrpow : ((Fintype.card F : ℝ)).rpow (4 : ℝ) = (Fintype.card F : ℝ) ^ (4 : ℕ) :=
    Real.rpow_natCast _ 4
  rw [hrpow, one_mul]
  have hle : Fintype.card (section10ConstrainedLabel scalars) ≤ Fintype.card F ^ 4 := by
    rw [section10_constrainedLabel_card scalars hscalars]
    calc
      (Fintype.card F - k) * (Fintype.card F - 1) * Fintype.card F * Fintype.card F
          ≤ Fintype.card F * Fintype.card F * Fintype.card F * Fintype.card F := by
            gcongr <;> omega
      _ = Fintype.card F ^ 4 := by ring
  calc ((Fintype.card (section10ConstrainedLabel scalars) : ℕ) : ℝ)
      ≤ ((Fintype.card F ^ 4 : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (Fintype.card F : ℝ) ^ (4 : ℕ) := by push_cast; ring

/-- **The §10 right-degree bound.** `degRight = N·|F|^{2m}·|label| ≤
N·|F|^{2m}·|F|^4 = N·|F|^{2m+4}`, hence `≤ C·N·|F|^{c·m}` with `C = |F|^4` and `c = 3`
(absorbing `|F|^4` into `C` and using `c·m = 3m ≥ 2m`). -/
theorem section10RMLPRAlgorithm_degRight_bound
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars)
    [Nonempty (Fin N)] :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((section10RightDegree (F := F) m N scalars : ℕ) : ℝ) ≤
        C * (N : ℝ) * Real.rpow (Fintype.card F : ℝ) (c * (m : ℝ)) := by
  classical
  have hF : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨(Fintype.card F : ℝ) ^ 4, 2, by positivity, by norm_num, ?_⟩
  have hrpow : ((Fintype.card F : ℝ)).rpow (2 * (m : ℝ)) =
      (Fintype.card F : ℝ) ^ (2 * m) := by
    rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  rw [hrpow]
  -- `degRight = N·|F|^{2m}·|constrainedLabel| ≤ N·|F|^{2m}·|F|^4`.
  have hlabel : Fintype.card (section10ConstrainedLabel scalars) ≤ Fintype.card F ^ 4 := by
    rw [section10_constrainedLabel_card scalars hscalars]
    calc
      (Fintype.card F - k) * (Fintype.card F - 1) * Fintype.card F * Fintype.card F
          ≤ Fintype.card F * Fintype.card F * Fintype.card F * Fintype.card F := by
            gcongr <;> omega
      _ = Fintype.card F ^ 4 := by ring
  have hnatbound :
      section10RightDegree (F := F) m N scalars ≤
        N * Fintype.card F ^ (2 * m) * Fintype.card F ^ 4 := by
    unfold section10RightDegree
    gcongr
  calc ((section10RightDegree (F := F) m N scalars : ℕ) : ℝ)
      ≤ ((N * Fintype.card F ^ (2 * m) * Fintype.card F ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast hnatbound
    _ = (Fintype.card F : ℝ) ^ 4 * (N : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) := by
        push_cast; ring

end

/-! ### The §10 Lemma 8.1 output

`section10_lemma81Output` packages the §10 algorithm (`section10RMLPRAlgorithm`) into
`Lemma81RMLPRConstructionOutput`.  The numerical hypotheses of the low-degree test are the
`ldData` family (`Section10ListDecodingData`) supplied by the caller; the list-decoding clause
itself comes from `theorem18_exists_candidates_for_all_oracles`.  The remaining fields (the
`*_eq` equalities, the four structural bounds, `output_rightDegree_eq` via the constrained
graph's `pointDegree_eq`) are proved here. -/

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- The §10 Lemma 8.1 target Reed–Muller domain `D₁ = ⟨F, 4, (k+1)·d, d'⟩`. -/
def section10TargetProfile (input : Lemma81RMLPRConstructionInput) :
    ReedMullerDomainProfile where
  fieldCard := input.source.fieldCard
  dimension := 4
  encodingDegree := (input.tupleArity + 1) * input.source.encodingDegree
  decodingDegree := input.source.decodingDegree
  one_lt_fieldCard := input.source.one_lt_fieldCard
  encodingDegree_pos :=
    Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
  encodingDegree_le_decodingDegree := input.decodingDegree_condition
  decodingDegree_lt_fieldCard := input.source.decodingDegree_lt_fieldCard

/--
**Lemma 8.1 output** (§10).  Given the concrete field realization (`F`, `hcard`,
`hsourceDomain`), the §10 curve scalars (`scalars`, injective), a positive soundness constant,
and the per-tuple `Section10ListDecodingData` family `ldData` (the numerical hypotheses of the
low-degree test), this assembles the `Lemma81RMLPRConstructionOutput`.

The four structural bounds are the `section10RMLPRAlgorithm_*_bound` lemmas;
`output_rightDegree_eq` is the constrained-graph right regularity `pointDegree_eq`; the
`δ_min`/`l_max`/target equalities are `rfl`.  The per-tuple `listDecoding` clause comes from
`theorem18_exists_candidates_for_all_oracles`.
-/
def section10_lemma81Output
    (input : Lemma81RMLPRConstructionInput)
    (hcard : Fintype.card F = input.source.fieldCard)
    (hsourceDomain :
      input.sourceDomain =
        reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
          input.source.decodingDegree input.source.encodingDegree_le_decodingDegree)
    (scalars : Fin (input.tupleArity + 1) → F)
    (hscalars : Function.Injective scalars)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (tupleCount_pos : 0 < input.tupleCount)
    (ldData : ∀ tuple : Fin input.tupleCount → Fin input.tupleArity →
        (Fin input.source.dimension → F),
      Section10ListDecodingData
        (m := input.source.dimension) (k := input.tupleArity) (N := input.tupleCount)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars hscalars tuple input.source
        soundnessConstant) :
    Lemma81RMLPRConstructionOutput input := by
  classical
  have : Nonempty (Fin input.tupleCount) := ⟨⟨0, tupleCount_pos⟩⟩
  have : Nonempty (Section10Right F input.source.dimension) :=
    ⟨fun _ => (0 : F)⟩
  have hkdd' : (input.tupleArity + 1) * input.source.encodingDegree ≤
      input.source.decodingDegree := input.decodingDegree_condition
  have hdimpos : 0 < input.source.dimension := by
    have := input.dimension_gt_four; omega
  have hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin input.source input.tupleArity :=
    rmLeftPointReaderDeltaMin_pos input.source input.tupleArity hdimpos
  -- The §10 algorithm.
  let algorithm :=
    section10RMLPRAlgorithm
      (m := input.source.dimension) (k := input.tupleArity) (N := input.tupleCount)
      input.source.encodingDegree input.source.decodingDegree hkdd'
      scalars hscalars input.source (section10TargetProfile input)
      hcard.symm rfl hdeltaMin_pos input.deltaMin_lt_one
      soundnessConstant (le_of_lt hsoundnessConstant_pos) hsoundnessConstant_pos
      ldData
  refine
    { algorithm := algorithm
      sourceDomain_eq := ?_
      source_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      target_fieldCard_eq := rfl
      target_dimension_eq := rfl
      target_encodingDegree_eq := rfl
      target_decodingDegree_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun _ => rfl
      size_bound := ?_
      size_bound_cap := ?_
      block_bound := ?_
      degLeft_bound := ?_
      degRight_bound := ?_ }
  · -- `algorithm.sourceDomain = section10SourceDomain dim enc dec = input.sourceDomain`.
    show section10SourceDomain (F := F) input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree =
      input.sourceDomain
    rw [hsourceDomain]
  · -- `algorithm.params.size` is defeq to the constrained-edge sum; rewrite `|F|`.
    rw [← hcard]
    exact section10RMLPRAlgorithm_size_bound (F := F) (m := input.source.dimension)
      (k := input.tupleArity) (N := input.tupleCount) (scalars := scalars)
  · -- Capped size witness (`c = 3 ≤ 6`); same `|F|`-rewrite as the uncapped field.
    rw [← hcard]
    exact section10RMLPRAlgorithm_size_bound_capped (F := F) (m := input.source.dimension)
      (k := input.tupleArity) (N := input.tupleCount) (scalars := scalars)
  · -- `algorithm.params.block = (k+1)·d`.
    exact section10RMLPRAlgorithm_block_bound (k := input.tupleArity)
      input.source input.source.encodingDegree rfl
  · -- `algorithm.params.degLeft = |constrainedLabel|`; rewrite `|F|`.
    rw [← hcard]
    exact section10RMLPRAlgorithm_degLeft_bound (F := F)
      (k := input.tupleArity) (scalars := scalars) hscalars
  · -- `algorithm.params.degRight = section10RightDegree`; rewrite `|F|`.
    rw [← hcard]
    exact section10RMLPRAlgorithm_degRight_bound (F := F) (m := input.source.dimension)
      (k := input.tupleArity) (N := input.tupleCount) (scalars := scalars) hscalars

end

/-! ### The §10 Lemma 8.2 output (subfield-sampler RM-LR)

`section10_lemma82Output` derives Lemma 8.2 from the §10 RM-LPR construction: the RM-LR reader
is the RM-LPR reader without the point-evaluation read
(`RMLeftPointReaderConstructionAlgorithm.toLeftReader`).  The `δ_min` formula and
`l_max(δ) = 2/δ` carry over (the subfield only enters the second `δ_min` branch, as `1/|K|` in
place of `1/|F|`, which is the difference between `rmLeftReaderDeltaMin` and
`rmLeftPointReaderDeltaMin`; both reduce to the same `section10Quality`).  The only structural
difference is the size and right-degree bounds, which the paper inflates by the
subfield-sampler factor `|K|^{2m}` (and the `+|F|^m` sampler-anchor term).  Since `1 < |K|`
gives `|K|^{2m} ≥ 1` and `N ≤ N + |F|^m`, the §10 bounds imply them. -/

noncomputable section

open scoped BigOperators
open Probability

/-- The §10→§8.2 size/degRight absorption: a bound of the §10 shape
`C·N·|F|^{cm}` is dominated by the §8.2 shape
`C·(N + |F|^{m})·|F|^{cm}·|K|^{2m}`, because `N ≤ N + |F|^m` and `|K|^{2m} ≥ 1`. -/
theorem section10_subfieldFactor_absorb
    {S C N FpowM Fpowcm Kpow2m : ℝ}
    (hC : 0 < C) (hN : 0 ≤ N) (hFpowM : 0 ≤ FpowM) (hFpowcm : 0 ≤ Fpowcm)
    (hKpow : 1 ≤ Kpow2m)
    (hS : S ≤ C * N * Fpowcm) :
    S ≤ C * (N + FpowM) * Fpowcm * Kpow2m := by
  have hbase : C * N * Fpowcm ≤ C * (N + FpowM) * Fpowcm * Kpow2m := by
    have h1 : C * N * Fpowcm ≤ C * (N + FpowM) * Fpowcm := by
      apply mul_le_mul_of_nonneg_right _ hFpowcm
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
      linarith
    have h2 : C * (N + FpowM) * Fpowcm ≤ C * (N + FpowM) * Fpowcm * Kpow2m := by
      have hnn : 0 ≤ C * (N + FpowM) * Fpowcm := by
        apply mul_nonneg _ hFpowcm
        apply mul_nonneg (le_of_lt hC); linarith
      nlinarith [hnn, hKpow]
    linarith
  linarith

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- For a finite field `F` and `1 < |K|`, the subfield power `|K|^{2m}` is `≥ 1`
as a `Real.rpow`. -/
theorem one_le_subfieldCard_rpow
    {K : Type} [Fintype K] (hK : 1 < Fintype.card K) (m : ℕ) :
    (1 : ℝ) ≤ Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
  have hbase : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Nat.one_le_of_lt hK
  have hexp : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  exact Real.one_le_rpow hbase hexp

end

/-! ### The §10 Lemma 8.2 target profile and relaxed-threshold quality -/

/-- The §10 Lemma 8.2 target Reed–Muller domain `D₁ = ⟨F, 4, (k+1)·d, d'⟩`
(identical to the Lemma 8.1 target; the RM-LR construction reaches the same target). -/
def section10TargetProfile82 (input : Lemma82RMLRConstructionInput) :
    ReedMullerDomainProfile where
  fieldCard := input.source.fieldCard
  dimension := 4
  encodingDegree := (input.tupleArity + 1) * input.source.encodingDegree
  decodingDegree := input.source.decodingDegree
  one_lt_fieldCard := input.source.one_lt_fieldCard
  encodingDegree_pos :=
    Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
  encodingDegree_le_decodingDegree := input.decodingDegree_condition
  decodingDegree_lt_fieldCard := input.source.decodingDegree_lt_fieldCard

/-- The Lemma 8.2 relaxed-threshold quality: the §10 list-bound profile
`l_max(δ) = 2/δ` with the displayed RM-LR threshold `rmLeftReaderDeltaMin` (which
dominates the §10 RM-LPR internal threshold `rmLeftPointReaderDeltaMin`, so the
positivity is inherited; smallness `< 1` is supplied by the input). -/
noncomputable def section10Quality82 (source : ReedMullerDomainProfile)
    (subfieldCard k : ℕ)
    (hsub_pos : 0 < subfieldCard) (hcard : subfieldCard ≤ source.fieldCard)
    (hdim : 0 < source.dimension)
    (hlt : rmLeftReaderDeltaMin source subfieldCard k < 1) : LDRCQuality where
  deltaMin := rmLeftReaderDeltaMin source subfieldCard k
  listMax := section10TwoOverDeltaListBoundProfile
  deltaMin_pos :=
    lt_of_lt_of_le (rmLeftPointReaderDeltaMin_pos source k hdim)
      (rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin source subfieldCard k hsub_pos hcard)
  deltaMin_lt_one := hlt

/-! ### The balanced-curve max-degree RM-LR

`section10_lemma82Output` uses the §10 point-reader graph, whose right side is exactly
regular after the constrained-label exclusion.  The Construction 2 balanced-curve graph has a
smaller left side `[N] × [C] × K^m × K^m`; its right degrees are tuple-dependent and only
bounded by a max-degree parameter.  The definitions below assemble that graph as a
`MaxDegreeRMLeftReaderConstructionAlgorithm`.
-/

/-- View a balanced §10 left vertex as the corresponding Construction 1 left vertex over `F`. -/
def section10BalancedLeftAsSection10Left
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (a : Section10BalancedLeft K m N C) : Section10Left F m N :=
  (section10BalancedTupleIndex a,
    choice.anchorPoint tuple (section10BalancedTupleIndex a) (section10BalancedCurveIndex a),
    section10BalancedEmbedDirection (section10BalancedDirection₁ a),
    section10BalancedEmbedDirection (section10BalancedDirection₂ a))

/-- A balanced curve is the Construction 1 curve of the associated left vertex. -/
theorem section10BalancedCurve_eq_section10Curve_asLeft
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (a : Section10BalancedLeft K m N C) (t : F) :
    choice.curve tuple (section10BalancedTupleIndex a, section10BalancedCurveIndex a) t =
      section10Curve scalars tuple (section10BalancedLeftAsSection10Left choice tuple a) t :=
  rfl

/-- A balanced manifold point is the Construction 1 manifold point of the associated left vertex. -/
theorem section10BalancedManifoldPoint_eq_section10Manifold_asLeft
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (a : Section10BalancedLeft K m N C) (label : Section10BalancedLabel F) :
    section10BalancedManifoldPoint choice tuple a label =
      section10Manifold scalars tuple
        (section10BalancedLeftAsSection10Left choice tuple a) label :=
  rfl

/-- The tuple-index fibre size of the balanced Construction-2 left side. -/
theorem section10Balanced_tupleIndex_card
    {K : Type} [Fintype K] {m N C : ℕ} (i : Fin N) :
    Fintype.card {a : Section10BalancedLeft K m N C // section10BalancedTupleIndex a = i} =
      C * Fintype.card K ^ (2 * m) := by
  classical
  rw [Fintype.card_congr
    { toFun := fun a => (section10BalancedCurveIndex a.1,
          section10BalancedDirection₁ a.1, section10BalancedDirection₂ a.1)
      invFun := fun p => ⟨(i, p.1, p.2.1, p.2.2), rfl⟩
      left_inv := by
        rintro ⟨⟨i', j, y₁, y₂⟩, hi⟩
        simp only [section10BalancedTupleIndex] at hi
        subst hi
        rfl
      right_inv := by
        intro p
        rfl }]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [show 2 * m = m + m by ring, pow_add]

/-- The balanced Construction-2 composable graph with tuple-dependent right degrees. -/
noncomputable def section10BalancedComposableGraph
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F) :
    ComposableConstraintGraph (section10SigmaA (F := F) k d d' hkdd')
      (section10Target (F := F)) := by
  classical
  exact
    { A := Section10BalancedLeft K m N C
      B := Section10BalancedRight F m
      Edge := Section10BalancedEdge K F m N C scalars
      Omega := Section10BalancedLabel F
      fintypeA := inferInstance
      fintypeB := inferInstance
      fintypeEdge := inferInstance
      fintypeOmega := inferInstance
      decEqA := inferInstance
      decEqB := inferInstance
      left := section10BalancedEdgeLeft
      right := section10BalancedEdgeRight choice tuple
      sat := fun _ _ => True
      label := fun e => (section10BalancedEdgeLabel e).1
      proj := fun _ σ ξ => fieldValueDecoded (section10Proj (F := F) σ.1 ξ) }

/-- The balanced Construction-2 left evaluation graph. -/
noncomputable def section10BalancedLeftComposableGraph
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F) :
    LeftComposableEvaluationGraph
      (section10SourceDomain m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'))
      (section10SigmaA (F := F) k d d' hkdd') (section10Target (F := F)) k N tuple := by
  classical
  exact
    { graph := section10BalancedComposableGraph d d' hkdd' scalars choice tuple
      tupleIndex := fun a => section10BalancedTupleIndex a
      eval := fun _a σ j => section10Eval (F := F) scalars σ.1 j
      evaluatorDegree := section10BalancedLeftDegree scalars
      tupleMultiplicity := C * Fintype.card K ^ (2 * m)
      tupleMultiplicity_pos := by
        have hK : 0 < Fintype.card K := Fintype.card_pos
        exact Nat.mul_pos hC_pos (pow_pos hK _)
      evaluatorDegree_eq := by
        intro a
        show ComposableConstraintGraph.leftDegreeAt _ a = _
        unfold ComposableConstraintGraph.leftDegreeAt
        exact section10Balanced_leftDegree_card (K := K) (F := F)
          (m := m) (N := N) (C := C) scalars a
      tupleIndex_regular := by
        intro i
        exact section10Balanced_tupleIndex_card i }

/-- Structural parameters for the balanced max-degree Lemma 8.2 graph. -/
def section10BalancedRMLRParams
    (K F : Type) [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    (m N C d : ℕ) {k : ℕ} (scalars : Fin (k + 1) → F)
    (hscalars : Function.Injective scalars) : EdgeReaderStructuralParameters where
  size := section10BalancedGraphSize K F m N C scalars
  block := (k + 1) * d
  degLeft := section10BalancedLeftDegree scalars
  degRight := section10BalancedGraphSize K F m N C scalars
  size_pos := by
    classical
    unfold section10BalancedGraphSize
    have hB : 0 < Fintype.card (Section10BalancedRight F m) := Fintype.card_pos
    omega
  degLeft_pos := by
    classical
    exact section10BalancedLeftDegree_pos (F := F) scalars hscalars
      (section10_constrainedLabel_tupleArity_lt_card (F := F) scalars hscalars)
  degRight_pos := by
    classical
    unfold section10BalancedGraphSize
    have hB : 0 < Fintype.card (Section10BalancedRight F m) := Fintype.card_pos
    omega

/-- The balanced Construction-2 left degree is polynomially bounded by `|F|`. -/
theorem section10BalancedLeftDegree_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((section10BalancedLeftDegree scalars : ℕ) : ℝ) ≤
        C * Real.rpow (Fintype.card F : ℝ) c := by
  classical
  refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
  have hrpow : Real.rpow (Fintype.card F : ℝ) (4 : ℝ) =
      (Fintype.card F : ℝ) ^ (4 : ℕ) :=
    Real.rpow_natCast _ 4
  rw [hrpow, one_mul]
  have hle : section10BalancedLeftDegree scalars ≤ Fintype.card F ^ 4 := by
    unfold section10BalancedLeftDegree
    calc
      Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ Fintype.card (Section10BalancedLabel F) :=
            section10BalancedConstrainedLabel_card_le scalars
      _ = Fintype.card F * (Fintype.card F - 1) *
            Fintype.card F * Fintype.card F := section10BalancedLabel_card
      _ ≤ Fintype.card F ^ 4 := by
            calc
              Fintype.card F * (Fintype.card F - 1) *
                    Fintype.card F * Fintype.card F
                  ≤ Fintype.card F * Fintype.card F *
                      Fintype.card F * Fintype.card F := by
                    gcongr
                    omega
              _ = Fintype.card F ^ 4 := by ring
  calc ((section10BalancedLeftDegree scalars : ℕ) : ℝ)
      ≤ ((Fintype.card F ^ 4 : ℕ) : ℝ) := by exact_mod_cast hle
    _ = (Fintype.card F : ℝ) ^ (4 : ℕ) := by push_cast; ring

/--
For `C = |F|^m`, the balanced Construction-2 graph size has the Lemma 8.2
max-degree asymptotic shape.
-/
theorem section10BalancedGraphSize_fieldPow_bound
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m N k : ℕ} (scalars : Fin (k + 1) → F) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((section10BalancedGraphSize K F m N (Fintype.card F ^ m) scalars : ℕ) : ℝ) ≤
        C * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) c *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
  classical
  let M : ℕ :=
    (N + Fintype.card F ^ m) * Fintype.card F ^ (m + 4) *
      Fintype.card K ^ (2 * m)
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hFpow_le : Fintype.card F ^ m ≤ Fintype.card F ^ (m + 4) :=
    Nat.pow_le_pow_right hF (by omega)
  have hKpow_pos : 0 < Fintype.card K ^ (2 * m) := pow_pos hK _
  have hFpowBig_pos : 0 < Fintype.card F ^ (m + 4) := pow_pos hF _
  have hlabel_le :
      Fintype.card (Section10BalancedConstrainedLabel scalars) ≤
        Fintype.card F ^ 4 := by
    calc
      Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ Fintype.card (Section10BalancedLabel F) :=
            section10BalancedConstrainedLabel_card_le scalars
      _ = Fintype.card F * (Fintype.card F - 1) *
            Fintype.card F * Fintype.card F := section10BalancedLabel_card
      _ ≤ Fintype.card F ^ 4 := by
            calc
              Fintype.card F * (Fintype.card F - 1) *
                    Fintype.card F * Fintype.card F
                  ≤ Fintype.card F * Fintype.card F *
                      Fintype.card F * Fintype.card F := by
                    gcongr
                    omega
              _ = Fintype.card F ^ 4 := by ring
  have hleft_le :
      Fintype.card (Section10BalancedLeft K m N (Fintype.card F ^ m)) ≤ M := by
    rw [section10BalancedLeft_card]
    dsimp [M]
    have hfactor :
        N * Fintype.card F ^ m ≤
          (N + Fintype.card F ^ m) * Fintype.card F ^ (m + 4) :=
      Nat.mul_le_mul (Nat.le_add_right N (Fintype.card F ^ m)) hFpow_le
    exact Nat.mul_le_mul_right _ hfactor
  have hright_le :
      Fintype.card (Section10BalancedRight F m) ≤ M := by
    have hright : Fintype.card (Section10BalancedRight F m) = Fintype.card F ^ m := by
      simp [Section10BalancedRight]
    rw [hright]
    dsimp [M]
    calc
      Fintype.card F ^ m
          ≤ N + Fintype.card F ^ m := Nat.le_add_left _ _
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ (m + 4) :=
            Nat.le_mul_of_pos_right _ hFpowBig_pos
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ (m + 4) *
            Fintype.card K ^ (2 * m) :=
            Nat.le_mul_of_pos_right _ hKpow_pos
  have hedge_le :
      Fintype.card (Section10BalancedEdge K F m N (Fintype.card F ^ m) scalars) ≤
        M := by
    rw [section10BalancedEdge_card, section10BalancedLeft_card]
    dsimp [M]
    calc
      N * Fintype.card F ^ m * Fintype.card K ^ (2 * m) *
            Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ N * Fintype.card F ^ m * Fintype.card K ^ (2 * m) *
              Fintype.card F ^ 4 := by
            gcongr
      _ = N * Fintype.card F ^ (m + 4) * Fintype.card K ^ (2 * m) := by
            have hpow : Fintype.card F ^ m * Fintype.card F ^ 4 =
                Fintype.card F ^ (m + 4) := by rw [← pow_add]
            rw [← hpow]
            ring
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ (m + 4) *
            Fintype.card K ^ (2 * m) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ (Nat.le_add_right N (Fintype.card F ^ m))
  have hnat :
      section10BalancedGraphSize K F m N (Fintype.card F ^ m) scalars ≤ 3 * M := by
    unfold section10BalancedGraphSize
    omega
  refine ⟨3, ((m + 4 : ℕ) : ℝ), by norm_num, by positivity, ?_⟩
  have hFm : Real.rpow (Fintype.card F : ℝ) (m : ℝ) =
      (Fintype.card F : ℝ) ^ m :=
    Real.rpow_natCast _ m
  have hFbig : Real.rpow (Fintype.card F : ℝ) ((m + 4 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ (m + 4) :=
    Real.rpow_natCast _ (m + 4)
  have hKbig : Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) =
      (Fintype.card K : ℝ) ^ (2 * m) := by
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  calc
    ((section10BalancedGraphSize K F m N (Fintype.card F ^ m) scalars : ℕ) : ℝ)
        ≤ ((3 * M : ℕ) : ℝ) := by exact_mod_cast hnat
    _ =
        3 * ((N : ℝ) + (Fintype.card F : ℝ) ^ m) *
          (Fintype.card F : ℝ) ^ (m + 4) *
          (Fintype.card K : ℝ) ^ (2 * m) := by
          dsimp [M]
          push_cast
          ring
    _ =
        3 * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) ((m + 4 : ℕ) : ℝ) *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
          rw [hFm, hFbig, hKbig]

/--
For an arbitrary curve multiplicity `C` whose product with the tuple count is
controlled by `N * C ≤ N + |F|^(m+2)` (the Lemma 10.1 ceiling choice
`C = ⌈|F|^m/(εCurve² N)⌉` with `εCurve = 1/|F|` gives this bound), the
balanced Construction-2 graph size has the Lemma 8.2 max-degree asymptotic shape
`O((N + |F|^m) · |F|^c · |K|^(2m))`.

This generalizes `section10BalancedGraphSize_fieldPow_bound`; the bound is stated directly in
terms of the product hypothesis.
-/
theorem section10BalancedGraphSize_genC_bound
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m N k C : ℕ} (scalars : Fin (k + 1) → F)
    (hNC : N * C ≤ N + Fintype.card F ^ (m + 2)) :
    ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧
      ((section10BalancedGraphSize K F m N C scalars : ℕ) : ℝ) ≤
        A * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) c *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
  classical
  let M : ℕ :=
    (N + Fintype.card F ^ m) * Fintype.card F ^ 6 *
      Fintype.card K ^ (2 * m)
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hKpow_pos : 0 < Fintype.card K ^ (2 * m) := pow_pos hK _
  have hFpowBig_pos : 0 < Fintype.card F ^ 6 := pow_pos hF _
  -- `N * C ≤ N + |F|^(m+2) ≤ (N + |F|^m) * |F|^2`.
  have hNC' : N * C ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 2 := by
    refine le_trans hNC ?_
    have h1 : N ≤ N * Fintype.card F ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hF 2)
    have h2 : Fintype.card F ^ (m + 2) = Fintype.card F ^ m * Fintype.card F ^ 2 := by
      rw [← pow_add]
    calc
      N + Fintype.card F ^ (m + 2)
          ≤ N * Fintype.card F ^ 2 + Fintype.card F ^ m * Fintype.card F ^ 2 := by
            rw [h2]; exact Nat.add_le_add h1 le_rfl
      _ = (N + Fintype.card F ^ m) * Fintype.card F ^ 2 := by ring
  have hlabel_le :
      Fintype.card (Section10BalancedConstrainedLabel scalars) ≤
        Fintype.card F ^ 4 := by
    calc
      Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ Fintype.card (Section10BalancedLabel F) :=
            section10BalancedConstrainedLabel_card_le scalars
      _ = Fintype.card F * (Fintype.card F - 1) *
            Fintype.card F * Fintype.card F := section10BalancedLabel_card
      _ ≤ Fintype.card F ^ 4 := by
            calc
              Fintype.card F * (Fintype.card F - 1) *
                    Fintype.card F * Fintype.card F
                  ≤ Fintype.card F * Fintype.card F *
                      Fintype.card F * Fintype.card F := by
                    gcongr
                    omega
              _ = Fintype.card F ^ 4 := by ring
  have hleft_le :
      Fintype.card (Section10BalancedLeft K m N C) ≤ M := by
    rw [section10BalancedLeft_card]
    dsimp [M]
    -- `N*C*|K|^(2m) ≤ (N+|F|^m)*|F|^2*|K|^(2m) ≤ (N+|F|^m)*|F|^6*|K|^(2m)`.
    have hfactor :
        N * C ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 := by
      refine le_trans hNC' ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hF (by omega))
    exact Nat.mul_le_mul_right _ hfactor
  have hright_le :
      Fintype.card (Section10BalancedRight F m) ≤ M := by
    have hright : Fintype.card (Section10BalancedRight F m) = Fintype.card F ^ m := by
      simp [Section10BalancedRight]
    rw [hright]
    dsimp [M]
    calc
      Fintype.card F ^ m
          ≤ N + Fintype.card F ^ m := Nat.le_add_left _ _
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 :=
            Nat.le_mul_of_pos_right _ hFpowBig_pos
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 *
            Fintype.card K ^ (2 * m) :=
            Nat.le_mul_of_pos_right _ hKpow_pos
  have hedge_le :
      Fintype.card (Section10BalancedEdge K F m N C scalars) ≤ M := by
    rw [section10BalancedEdge_card, section10BalancedLeft_card]
    dsimp [M]
    -- `N*C*|K|^(2m)*|label| ≤ (N+|F|^m)*|F|^2*|K|^(2m)*|F|^4 = (N+|F|^m)*|F|^6*|K|^(2m)`.
    calc
      N * C * Fintype.card K ^ (2 * m) *
            Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 2 *
              Fintype.card K ^ (2 * m) * Fintype.card F ^ 4 := by
            gcongr
      _ = (N + Fintype.card F ^ m) * Fintype.card F ^ 6 *
            Fintype.card K ^ (2 * m) := by ring
  have hnat :
      section10BalancedGraphSize K F m N C scalars ≤ 3 * M := by
    unfold section10BalancedGraphSize
    omega
  refine ⟨3, ((6 : ℕ) : ℝ), by norm_num, by positivity, ?_⟩
  have hFm : Real.rpow (Fintype.card F : ℝ) (m : ℝ) =
      (Fintype.card F : ℝ) ^ m :=
    Real.rpow_natCast _ m
  have hFbig : Real.rpow (Fintype.card F : ℝ) ((6 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ 6 :=
    Real.rpow_natCast _ 6
  have hKbig : Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) =
      (Fintype.card K : ℝ) ^ (2 * m) := by
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  calc
    ((section10BalancedGraphSize K F m N C scalars : ℕ) : ℝ)
        ≤ ((3 * M : ℕ) : ℝ) := by exact_mod_cast hnat
    _ =
        3 * ((N : ℝ) + (Fintype.card F : ℝ) ^ m) *
          (Fintype.card F : ℝ) ^ 6 *
          (Fintype.card K : ℝ) ^ (2 * m) := by
          dsimp [M]
          push_cast
          ring
    _ =
        3 * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) ((6 : ℕ) : ℝ) *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
          rw [hFm, hFbig, hKbig]

/-- **The §10 balanced graph-size bound with the exponent cap `c ≤ 6`.**

The same bound as `section10BalancedGraphSize_genC_bound`, also recording `c ≤ 6` for the
field exponent.  The witness is `c = 6` (the `|F|^6` constrained-label / left-vertex factor).
The §9.1/§9.2 size bounds (`lemma91_size_bridge_capped`, `lemma92_size_bridge_capped`) use the
cap to get `cOuter ≤ 12` (`= c₁ + c₂`); the cap is stated for the same `c` as the bound. -/
theorem section10BalancedGraphSize_genC_bound_capped
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m N k C : ℕ} (scalars : Fin (k + 1) → F)
    (hNC : N * C ≤ N + Fintype.card F ^ (m + 2)) :
    ∃ A c : ℝ, 0 < A ∧ 0 ≤ c ∧ c ≤ 6 ∧
      A ≤ 3 ∧
      ((section10BalancedGraphSize K F m N C scalars : ℕ) : ℝ) ≤
        A * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) c *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
  classical
  let M : ℕ :=
    (N + Fintype.card F ^ m) * Fintype.card F ^ 6 *
      Fintype.card K ^ (2 * m)
  have hF : 0 < Fintype.card F := Fintype.card_pos
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hKpow_pos : 0 < Fintype.card K ^ (2 * m) := pow_pos hK _
  have hFpowBig_pos : 0 < Fintype.card F ^ 6 := pow_pos hF _
  have hNC' : N * C ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 2 := by
    refine le_trans hNC ?_
    have h1 : N ≤ N * Fintype.card F ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hF 2)
    have h2 : Fintype.card F ^ (m + 2) = Fintype.card F ^ m * Fintype.card F ^ 2 := by
      rw [← pow_add]
    calc
      N + Fintype.card F ^ (m + 2)
          ≤ N * Fintype.card F ^ 2 + Fintype.card F ^ m * Fintype.card F ^ 2 := by
            rw [h2]; exact Nat.add_le_add h1 le_rfl
      _ = (N + Fintype.card F ^ m) * Fintype.card F ^ 2 := by ring
  have hlabel_le :
      Fintype.card (Section10BalancedConstrainedLabel scalars) ≤
        Fintype.card F ^ 4 := by
    calc
      Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ Fintype.card (Section10BalancedLabel F) :=
            section10BalancedConstrainedLabel_card_le scalars
      _ = Fintype.card F * (Fintype.card F - 1) *
            Fintype.card F * Fintype.card F := section10BalancedLabel_card
      _ ≤ Fintype.card F ^ 4 := by
            calc
              Fintype.card F * (Fintype.card F - 1) *
                    Fintype.card F * Fintype.card F
                  ≤ Fintype.card F * Fintype.card F *
                      Fintype.card F * Fintype.card F := by
                    gcongr
                    omega
              _ = Fintype.card F ^ 4 := by ring
  have hleft_le :
      Fintype.card (Section10BalancedLeft K m N C) ≤ M := by
    rw [section10BalancedLeft_card]
    dsimp [M]
    have hfactor :
        N * C ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 := by
      refine le_trans hNC' ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hF (by omega))
    exact Nat.mul_le_mul_right _ hfactor
  have hright_le :
      Fintype.card (Section10BalancedRight F m) ≤ M := by
    have hright : Fintype.card (Section10BalancedRight F m) = Fintype.card F ^ m := by
      simp [Section10BalancedRight]
    rw [hright]
    dsimp [M]
    calc
      Fintype.card F ^ m
          ≤ (N + Fintype.card F ^ m) := Nat.le_add_left _ _
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 :=
            Nat.le_mul_of_pos_right _ hFpowBig_pos
      _ ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 6 * Fintype.card K ^ (2 * m) :=
            Nat.le_mul_of_pos_right _ hKpow_pos
  have hedge_le :
      Fintype.card (Section10BalancedEdge K F m N C scalars) ≤ M := by
    rw [section10BalancedEdge_card, section10BalancedLeft_card]
    dsimp [M]
    calc
      N * C * Fintype.card K ^ (2 * m) *
            Fintype.card (Section10BalancedConstrainedLabel scalars)
          ≤ (N + Fintype.card F ^ m) * Fintype.card F ^ 2 *
              Fintype.card K ^ (2 * m) * Fintype.card F ^ 4 := by
            gcongr
      _ = (N + Fintype.card F ^ m) * Fintype.card F ^ 6 *
            Fintype.card K ^ (2 * m) := by ring
  have hnat :
      section10BalancedGraphSize K F m N C scalars ≤ 3 * M := by
    unfold section10BalancedGraphSize
    omega
  refine ⟨3, ((6 : ℕ) : ℝ), by norm_num, by positivity, by norm_num, by norm_num, ?_⟩
  have hFm : Real.rpow (Fintype.card F : ℝ) (m : ℝ) =
      (Fintype.card F : ℝ) ^ m :=
    Real.rpow_natCast _ m
  have hFbig : Real.rpow (Fintype.card F : ℝ) ((6 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ 6 :=
    Real.rpow_natCast _ 6
  have hKbig : Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) =
      (Fintype.card K : ℝ) ^ (2 * m) := by
    rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ (2 * m)
  calc
    ((section10BalancedGraphSize K F m N C scalars : ℕ) : ℝ)
        ≤ ((3 * M : ℕ) : ℝ) := by exact_mod_cast hnat
    _ =
        3 * ((N : ℝ) + (Fintype.card F : ℝ) ^ m) *
          (Fintype.card F : ℝ) ^ 6 *
          (Fintype.card K : ℝ) ^ (2 * m) := by
          dsimp [M]
          push_cast
          ring
    _ =
        3 * ((N : ℝ) + Real.rpow (Fintype.card F : ℝ) (m : ℝ)) *
          Real.rpow (Fintype.card F : ℝ) ((6 : ℕ) : ℝ) *
          Real.rpow (Fintype.card K : ℝ) (2 * (m : ℝ)) := by
          rw [hFm, hFbig, hKbig]

/--
Balanced Construction-2 list-decoding hypotheses for Lemma 8.2.

The numerical hypotheses of the balanced-curve RM-LR soundness proof.  The §10 point reader
uses the `K = F` specialization `Section10ListDecodingData`; the balanced reader applies the
Theorem 18 candidate-list theorem over the subfield pair `K ⊆ F` and absorbs the balanced-curve
additive error `ε` into the `soundnessConstant * δ` budget.
-/
structure Section10BalancedListDecodingData
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source : ReedMullerDomainProfile) (soundnessConstant ε : ℝ) where
  /-- The restriction-mismatch absorbed constant (Schwartz-Zippel). -/
  mismatchConstant : ℝ
  /-- The absorbed constant for the balanced-curve additive error. -/
  balanceConstant : ℝ
  /-- Theorem 18 hypothesis: `m ≥ 3`. -/
  hm3 : 3 ≤ m
  /-- Theorem 18 hypothesis: decoding degree `≥ 1`. -/
  hd0 : 1 ≤ d'
  /-- Subfield-cardinality floor `2^48 ≤ |K|`.  It also gives the ambient-field floor
  `2^48 ≤ |F|` (as `|K| ≤ |F|`), and is used by the balanced Schwartz–Zippel mismatch bound
  `section10Balanced_mismatchBound_discharged`. -/
  hK : 281474976710656 ≤ Fintype.card K
  /-- Theorem 18 hypothesis: the ambient-field regularity floor. -/
  hFreg : 1048576 * m * d' ≤ Fintype.card F
  /-- Theorem 18 hypothesis: the manifold-degree budget `|𝔽|² < 8·|𝕂|·d'²` for the pair
  `𝕂 ⊊ 𝔽`. -/
  hMD : (Fintype.card F) ^ 2 < 8 * Fintype.card K * d' ^ 2
  /-- Theorem 18 hypothesis: patched stability. -/
  hPatchedStable : Theorem18PatchedStable K F d'
  /-- Theorem 18 hypothesis: the quartic field budget. -/
  hfield : PCP.MRLowDegree.formalMR21QuarticFieldBudget K F m d'
  /-- The balanced §10 threshold dominates the Theorem 18 lower bound on the admissible range. -/
  hδ_dominates :
    ∀ δ : ℝ, rmLeftReaderDeltaMin source (Fintype.card K) k ≤ δ →
      PCP.MRLowDegree.mrTheorem21DeltaLowerBound K F m d' ≤ δ
  /-- The balanced-curve additive error is absorbed into the displayed `δ` budget. -/
  hbalance_absorb :
    ∀ {δ : ℝ}, rmLeftReaderDeltaMin source (Fintype.card K) k ≤ δ →
      ε ≤ balanceConstant * δ
  /-- Soundness slack after the Theorem 18, mismatch, and balancing losses are summed. -/
  hsound :
    PCP.MRLowDegree.mrTheorem21ErrorConstant + mismatchConstant + balanceConstant ≤
      soundnessConstant
  /-- Consistency condition: the abstract source-profile field cardinality is
  the concrete ambient-field cardinality. -/
  hsource_fieldCard : source.fieldCard = Fintype.card F
  /-- Consistency condition: the abstract source-profile decoding degree is the concrete `d'`. -/
  hsource_decodingDegree : source.decodingDegree = d'
  /-- The absorbed-constant floor for the Schwartz-Zippel mismatch estimate. -/
  hmismatchConstant : 4 ≤ mismatchConstant
  /-- Nonnegativity of the balancing absorbed constant. -/
  hbalanceConstant_nonneg : 0 ≤ balanceConstant

/-- Balanced §10 edge → Figure-8 nonzero manifold sample.  The base point is the
chosen balanced curve value, and the two manifold directions are the sampled
subfield directions from the left vertex. -/
noncomputable def section10BalancedEdgeToManifoldNonzero
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m :=
  (Units.mk0 e.2.1.2.1.1 e.2.1.2.1.2,
    (choice.curve tuple
      (section10BalancedTupleIndex e.1, section10BalancedCurveIndex e.1) e.2.1.1,
      section10BalancedDirection₁ e.1, section10BalancedDirection₂ e.1,
      e.2.1.2.2.1, e.2.1.2.2.2))

/-- The Figure-8 query of the balanced edge sample is exactly the balanced graph
right endpoint. -/
theorem section10BalancedEdgeToManifoldNonzero_query
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) :
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := K) (F := F) (m := m)
        (section10BalancedEdgeToManifoldNonzero choice tuple e) =
      section10BalancedEdgeRight choice tuple e := by
  classical
  funext s
  simp only [section10BalancedEdgeToManifoldNonzero,
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery, PCP.MRLowDegree.ReedMuller.manifoldQuery,
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroToFull, section10BalancedEdgeRight,
    section10BalancedManifoldPoint, section10BalancedEmbedDirection,
    PCP.MRLowDegree.ReedMuller.embeddedDirection, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0]

/-- Balanced-curve event transfer.  Any event depending on the sampled curve
point and independent auxiliary randomness is bounded by its uniform-point
probability plus the chosen balance error. -/
theorem section10BalancedCurve_eventProb_le_uniform_add
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    [Nonempty (Fin N)] [Nonempty (Fin C)]
    [Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}]
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (Aux : Type) [Fintype Aux]
    (E : (Fin m → F) → Aux → Prop) :
    Probability.eventProb (fun sample :
        ((Fin N × Fin C) ×
            {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) × Aux =>
        E (choice.curve tuple sample.1.1 sample.1.2.1) sample.2) ≤
      Probability.eventProb (fun sample : (Fin m → F) × Aux => E sample.1 sample.2) + ε := by
  classical
  have : Nonempty (Fin m → F) := ⟨fun _ => 0⟩
  let point :
      (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} →
        Fin m → F :=
    fun sample => choice.curve tuple sample.1 sample.2.1
  have hpush :=
    PCP.MRAlmostLinear.eventProb_sampledPoint_prod_le_uniform_add_l1DistanceToUniform
      (Sample :=
        (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars})
      (Point := Fin m → F) (Aux := Aux) point E
  have hbalanced := choice.balanced tuple
  exact hpush.trans (by
    simpa [point, add_comm, add_left_comm, add_assoc] using
      add_le_add_right hbalanced
        (Probability.eventProb (fun sample : (Fin m → F) × Aux => E sample.1 sample.2)))

/-- The balanced §10 word induced by a target assignment. -/
def section10BalancedWordOf
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded) :
    PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F :=
  fun b => fieldValueOfDecoded (CB b)

/-- The decoded 4-variate polynomial attached to a balanced left vertex. -/
noncomputable def section10BalancedPolyOf
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) : MvPolynomial (Fin 4) F :=
  Classical.choose (CA a).2

/-- The balanced decoded polynomial has degree at most `d'`. -/
theorem section10BalancedPolyOf_totalDegree_le
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) :
    (section10BalancedPolyOf d d' hkdd' CA a).totalDegree ≤ d' :=
  (Classical.choose_spec (CA a).2).1

/-- The balanced decoded table is evaluation of `section10BalancedPolyOf`. -/
theorem section10BalancedPolyOf_eval
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) (x : Fin 4 → F) :
    (CA a).1 x = MvPolynomial.eval x (section10BalancedPolyOf d d' hkdd' CA a) := by
  have hsp := (Classical.choose_spec (CA a).2).2
  have := congrFun hsp x
  simpa [section10BalancedPolyOf] using this

/-- The balanced label point is the manifold parameter point of the balanced
edge-to-nonzero sample with the curve parameter prepended. -/
theorem section10BalancedLabelPoint_eq_paramPrepend
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) :
    section10LabelPoint (section10BalancedEdgeLabel e).1 =
      section10ParamPrepend (F := F) (section10BalancedEdgeLabel e).1.1
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
          (section10BalancedEdgeToManifoldNonzero choice tuple e)) := by
  classical
  funext i
  fin_cases i <;>
    simp [section10LabelPoint, section10ParamPrepend, section10BalancedEdgeLabel,
      section10BalancedEdgeToManifoldNonzero, PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_zero,
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_one, PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam_two,
      PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂]

/-- Balanced encoding identity from graph satisfaction.  On a satisfied balanced
edge, the decoded A-side polynomial evaluated at the edge label is the B-side
word value at the balanced right endpoint. -/
theorem section10Balanced_encoding_of_satisfies
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (e : Section10BalancedEdge K F m N C scalars)
    (hsat :
      (section10BalancedLeftComposableGraph d d' hkdd' scalars
        hC_pos choice tuple).graph.SatisfiesEdgeUnder CA CB e) :
    MvPolynomial.eval
        (section10ParamPrepend (F := F) (section10BalancedEdgeLabel e).1.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10BalancedEdgeToManifoldNonzero choice tuple e)))
        (section10BalancedPolyOf d d' hkdd' CA (section10BalancedEdgeLeft e)) =
      section10BalancedWordOf (F := F) CB
        (section10BalancedEdgeRight choice tuple e) := by
  classical
  have hproj : section10Proj (CA (section10BalancedEdgeLeft e)).1
      (section10BalancedEdgeLabel e).1 =
        fieldValueOfDecoded (CB (section10BalancedEdgeRight choice tuple e)) := by
    have hsat' := hsat.2
    have := congrArg fieldValueOfDecoded hsat'
    simpa [section10BalancedLeftComposableGraph, section10BalancedComposableGraph,
      section10Proj, fieldValueOfDecoded, fieldValueDecoded] using this
  rw [← section10BalancedLabelPoint_eq_paramPrepend choice tuple e,
    ← section10BalancedPolyOf_eval d d' hkdd' CA (section10BalancedEdgeLeft e)]
  exact hproj

/-- Balanced per-candidate difference polynomial
`C_A(a) - P|_{mu_a}`. -/
noncomputable def section10BalancedDiffPoly
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin 4) F :=
  section10BalancedPolyOf d d' hkdd' CA a -
    section10ManifoldRestrictionPoly scalars tuple
      (section10BalancedLeftAsSection10Left choice tuple a) P

/-- Degree bound for the balanced per-candidate difference polynomial. -/
theorem section10BalancedDiffPoly_totalDegree_le
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d') :
    (section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA a P).totalDegree ≤
      (k + 1) * d' := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (section10BalancedPolyOf_totalDegree_le d d' hkdd' CA a).trans ?_
    calc d' = 1 * d' := (one_mul d').symm
      _ ≤ (k + 1) * d' := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k))
  · refine (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple
      (section10BalancedLeftAsSection10Left choice tuple a) P).trans ?_
    calc P.totalDegree * (k + 1) ≤ d' * (k + 1) := Nat.mul_le_mul_right _ hP
      _ = (k + 1) * d' := Nat.mul_comm _ _

/-- If the balanced A-side tuple read of candidate `P` fails at `a`, then the
balanced difference polynomial is nonzero. -/
theorem section10BalancedDiffPoly_ne_zero_of_not_tupleReads
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (a : Section10BalancedLeft K m N C) (P : MvPolynomial (Fin m) F)
    (hnotread : ¬ (∀ j : Fin k,
        (CA a).1 (section10TupleNodePoint scalars j) =
          MvPolynomial.eval (tuple (section10BalancedTupleIndex a) j) P)) :
    section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA a P ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp hnotread
  have hpoly : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10BalancedPolyOf d d' hkdd' CA a) =
      (CA a).1 (section10TupleNodePoint scalars j) :=
    (section10BalancedPolyOf_eval d d' hkdd' CA a _).symm
  have hrestr : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10ManifoldRestrictionPoly scalars tuple
        (section10BalancedLeftAsSection10Left choice tuple a) P) =
      MvPolynomial.eval (tuple (section10BalancedTupleIndex a) j) P := by
    simpa [section10BalancedLeftAsSection10Left, section10BalancedTupleIndex] using
      section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars tuple
        (section10BalancedLeftAsSection10Left choice tuple a) P j
  intro hzero
  apply hj
  have hevalD : MvPolynomial.eval (section10TupleNodePoint scalars j)
      (section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA a P) = 0 := by
    rw [hzero]; simp
  rw [section10BalancedDiffPoly, map_sub, hpoly, hrestr] at hevalD
  exact (@sub_eq_zero F _ _ _).mp hevalD

/-- On a satisfied balanced edge whose B-side value matches candidate `P` at the
right endpoint, the balanced difference polynomial vanishes at the edge label. -/
theorem section10BalancedDiffPoly_eval_labelPoint_eq_zero
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (e : Section10BalancedEdge K F m N C scalars)
    (P : MvPolynomial (Fin m) F)
    (hsat :
      (section10BalancedLeftComposableGraph d d' hkdd' scalars
        hC_pos choice tuple).graph.SatisfiesEdgeUnder CA CB e)
    (hmatch :
      fieldValueOfDecoded (CB (section10BalancedEdgeRight choice tuple e)) =
        MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P) :
    MvPolynomial.eval (section10LabelPoint (section10BalancedEdgeLabel e).1)
        (section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA
          (section10BalancedEdgeLeft e) P) = 0 := by
  classical
  have hpoly : MvPolynomial.eval (section10LabelPoint (section10BalancedEdgeLabel e).1)
      (section10BalancedPolyOf d d' hkdd' CA (section10BalancedEdgeLeft e)) =
      fieldValueOfDecoded (CB (section10BalancedEdgeRight choice tuple e)) := by
    have henc := section10Balanced_encoding_of_satisfies d d' hkdd' scalars hC_pos
      choice tuple CA CB e hsat
    rw [section10BalancedLabelPoint_eq_paramPrepend choice tuple e]
    exact henc
  have hrestr : MvPolynomial.eval (section10LabelPoint (section10BalancedEdgeLabel e).1)
      (section10ManifoldRestrictionPoly scalars tuple
        (section10BalancedLeftAsSection10Left choice tuple (section10BalancedEdgeLeft e)) P) =
      MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P := by
    rw [section10ManifoldRestrictionPoly_eval_labelPoint scalars tuple
      (section10BalancedLeftAsSection10Left choice tuple (section10BalancedEdgeLeft e)) P]
    rw [← section10BalancedManifoldPoint_eq_section10Manifold_asLeft choice tuple
      (section10BalancedEdgeLeft e) (section10BalancedEdgeLabel e).1]
    rfl
  rw [section10BalancedDiffPoly, map_sub, hpoly, hrestr, hmatch, sub_self]

/-- The balanced §10 read data induced by fixed source and target assignments. -/
noncomputable def section10BalancedReadDataOf
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded) :
    Section10ReadData F m k N (Section10BalancedEdge K F m N C scalars) where
  satE := fun e =>
    (section10BalancedLeftComposableGraph d d' hkdd' scalars
      hC_pos choice tuple).graph.SatisfiesEdgeUnder CA CB e
  tupleReadsE := fun e f =>
    ∀ j : Fin k,
      (CA (section10BalancedEdgeLeft e)).1 (section10TupleNodePoint scalars j) =
        f (tuple (section10BalancedTupleIndex (section10BalancedEdgeLeft e)) j)
  pointArg := fun e => section10BalancedEdgeRight choice tuple e
  pointVal := fun e => fieldValueOfDecoded (CB (section10BalancedEdgeRight choice tuple e))

/-- The balanced target-reader bad event: the edge is satisfied but no listed
message is read by the A-side tuple evaluator. -/
def section10BalancedEdgeBadPred
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : Section10BalancedEdge K F m N C scalars) : Prop :=
  (section10BalancedLeftComposableGraph d d' hkdd' scalars
      hC_pos choice tuple).graph.SatisfiesEdgeUnder CA CB e ∧
    ∀ f, f ∈ messages →
      ¬ (section10BalancedLeftComposableGraph d d' hkdd' scalars
          hC_pos choice tuple).EdgeReadsUnder CA CB e f

/-- The balanced outside-list event, stated through the induced read data
`section10BalancedReadDataOf`. -/
def section10BalancedOutsidePred
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : Section10BalancedEdge K F m N C scalars) : Prop :=
  (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB).outsideEvent
    (messages.map (fun f => f.1)) e

/-- The balanced restriction-mismatch event, stated through the induced read data
`section10BalancedReadDataOf`. -/
def section10BalancedMismatchPred
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : Section10BalancedEdge K F m N C scalars) : Prop :=
  (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB).mismatchEvent
    (messages.map (fun f => f.1)) e

/-- Deterministic balanced two-event cover.  A target-reader bad edge either has
its B-side value outside the global list, or it matches a listed point value but
the A-side tuple restriction fails for every matching candidate. -/
theorem section10Balanced_coverBad_pred
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (messages :
      List (section10SourceDomain (F := F) m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : Section10BalancedEdge K F m N C scalars) :
    section10BalancedEdgeBadPred d d' hkdd' scalars hC_pos choice tuple CB messages CA e →
      section10BalancedOutsidePred d d' hkdd' scalars hC_pos choice tuple CB messages CA e ∨
        section10BalancedMismatchPred d d' hkdd' scalars hC_pos choice tuple CB messages CA e := by
  classical
  intro hbad
  let R := section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB
  have hreadBad : R.edgeBad (messages.map (fun f => f.1)) e := by
    refine ⟨hbad.1, ?_⟩
    intro f hf hread
    obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hf
    apply hbad.2 g hg
    subst f
    exact hread.1
  exact R.coverBad (messages.map (fun f => f.1)) e hreadBad

/-- Balanced per-candidate mismatch implies the sampled label is a zero of a
nonzero balanced difference polynomial. -/
theorem section10Balanced_candidateMismatch_imp_labelPoint_zero
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (e : Section10BalancedEdge K F m N C scalars)
    (P : MvPolynomial (Fin m) F)
    (hcand : (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple
      CA CB).candidateMismatch (fun x => MvPolynomial.eval x P) e) :
    section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA
        (section10BalancedEdgeLeft e) P ≠ 0 ∧
      MvPolynomial.eval (section10LabelPoint (section10BalancedEdgeLabel e).1)
        (section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA
          (section10BalancedEdgeLeft e) P) = 0 := by
  obtain ⟨hsat, hmatch, hnotread⟩ := hcand
  refine ⟨?_, ?_⟩
  · exact section10BalancedDiffPoly_ne_zero_of_not_tupleReads d d' hkdd' scalars
      hscalars choice tuple CA (section10BalancedEdgeLeft e) P hnotread
  · exact section10BalancedDiffPoly_eval_labelPoint_eq_zero d d' hkdd' scalars hC_pos
      choice tuple CA CB e P hsat hmatch

/-- Balanced per-candidate Schwartz-Zippel bound for the restriction-mismatch
event. -/
theorem section10Balanced_perCandidate_le
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} [Nonempty (Section10BalancedLeft K m N C)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d') :
    Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
        (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple
          CA CB).candidateMismatch (fun x => MvPolynomial.eval x P) e) ≤
      section10SchwartzZippelFraction (F := F) k d' := by
  classical
  set R := section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB
  refine eventProb_prod_le_of_right_fiber_bound _ ?_
  intro a
  set D := section10BalancedDiffPoly d d' hkdd' scalars choice tuple CA a P with hD
  by_cases hDzero : D = 0
  · have hempty :
        Probability.eventProb (fun label : Section10BalancedConstrainedLabel scalars =>
            R.candidateMismatch (fun x => MvPolynomial.eval x P) (a, label)) = 0 := by
      have : (fun label : Section10BalancedConstrainedLabel scalars =>
          R.candidateMismatch (fun x => MvPolynomial.eval x P) (a, label)) =
            fun _ => False := by
        funext label
        simp only [eq_iff_iff, iff_false]
        intro hcand
        have hkey := section10Balanced_candidateMismatch_imp_labelPoint_zero d d' hkdd'
          scalars hscalars hC_pos choice tuple CA CB (a, label) P hcand
        exact hkey.1 hDzero
      rw [this]
      exact Probability.eventProb_false
    rw [hempty]
    unfold section10SchwartzZippelFraction
    apply div_nonneg
    · positivity
    · have hlt := section10_constrainedLabel_tupleArity_lt_card scalars hscalars
      have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hk : (k : ℝ) ≤ Fintype.card F := by exact_mod_cast le_of_lt hlt
      have h1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast le_of_lt hF1
      have : (0 : ℝ) ≤ (Fintype.card F - k : ℝ) := by linarith
      have : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith
      positivity
  · have hmono :
        Probability.eventProb (fun label : Section10BalancedConstrainedLabel scalars =>
            R.candidateMismatch (fun x => MvPolynomial.eval x P) (a, label)) ≤
          Probability.eventProb (fun label : Section10BalancedConstrainedLabel scalars =>
            MvPolynomial.eval (section10LabelPoint label.1) D = 0) := by
      apply Probability.eventProb_mono
      intro label hcand
      have hkey := section10Balanced_candidateMismatch_imp_labelPoint_zero d d' hkdd'
        scalars hscalars hC_pos choice tuple CA CB (a, label) P hcand
      exact hkey.2
    refine hmono.trans ?_
    have hdeg : D.totalDegree ≤ (k + 1) * d' :=
      section10BalancedDiffPoly_totalDegree_le d d' hkdd' scalars hscalars choice
        tuple CA a P hP
    have hSZ := section10_constrainedLabel_zeroProb_le scalars hscalars D hDzero hdeg
    refine hSZ.trans ?_
    rw [section10_szFraction_eq scalars hscalars]

/-- Every function extracted from the Reed-Muller candidate message list satisfies
the balanced per-candidate Schwartz-Zippel bound. -/
theorem section10Balanced_candidateMessages_perCandidate
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} [Nonempty (Section10BalancedLeft K m N C)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded) :
    ∀ f ∈
        ((reedMullerCandidateMessages
          (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
          candidates hdeg).map (fun f => f.1)).toFinset,
      Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
          (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple
            CA CB).candidateMismatch f e) ≤
        section10SchwartzZippelFraction (F := F) k d' := by
  classical
  intro f hf
  rw [List.mem_toFinset] at hf
  obtain ⟨g, hg_mem, hgf⟩ := List.mem_map.mp hf
  rw [reedMullerCandidateMessages, List.mem_map] at hg_mem
  obtain ⟨P, hP_mem, hPg⟩ := hg_mem
  have hfeq : f = fun x => MvPolynomial.eval x P.1 := by
    rw [← hgf, ← hPg]
    rfl
  rw [hfeq]
  exact section10Balanced_perCandidate_le d d' hkdd' scalars hscalars hC_pos
    choice tuple CA CB P.1 (hdeg P.1 P.2)

/-- The balanced Reed-Muller candidate messages, given a name so that the balanced
Proposition 10.0.2 statements need not spell out the candidate-list expression. -/
noncomputable def section10BalancedCandidateMessages
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d') :
    List (section10SourceDomain (F := F) m d d'
      (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')).Decoded :=
  reedMullerCandidateMessages
    (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd') candidates hdeg

/-- The balanced candidate functions extracted from the named decoded-message list. -/
noncomputable def section10BalancedCandidateMessageFunctions
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d') :
    List (Section10Right F m → F) :=
  (section10BalancedCandidateMessages d d' hkdd' candidates hdeg).map (fun f => f.1)

/-- The balanced restriction-mismatch event for the named Reed-Muller candidate list. -/
def section10BalancedMismatchEventOfCandidates
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (e : Section10BalancedEdge K F m N C scalars) : Prop :=
  (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB).mismatchEvent
    (section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg) e

/-- The named balanced candidate-message list has no more distinct functions than
the candidate polynomial set has elements. -/
theorem section10BalancedCandidateMessageFunctions_card_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d') :
    ((section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg).toFinset.card
        : ℝ) ≤
      (candidates.card : ℝ) := by
  classical
  have hlen :
      (section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg).length =
        candidates.card := by
    simp only [section10BalancedCandidateMessageFunctions,
      section10BalancedCandidateMessages]
    exact (List.length_map _).trans
      (reedMullerCandidateMessages_length _ candidates hdeg)
  calc
    ((section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg).toFinset.card
        : ℝ)
        ≤ ((section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg).length :
            ℝ) := by
          exact_mod_cast List.toFinset_card_le _
    _ = (candidates.card : ℝ) := by rw [hlen]

/-- Nonnegativity of the §10 Schwartz-Zippel fraction under the balanced scalar
injectivity hypothesis. -/
theorem section10Balanced_schwartzZippelFraction_nonneg
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k d' : ℕ} (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    (0 : ℝ) ≤ section10SchwartzZippelFraction (F := F) k d' := by
  classical
  unfold section10SchwartzZippelFraction
  have hk_lt : k < Fintype.card F :=
    section10_constrainedLabel_tupleArity_lt_card scalars hscalars
  have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hkR : (k : ℝ) < Fintype.card F := by exact_mod_cast hk_lt
  have h1R : (1 : ℝ) < Fintype.card F := by exact_mod_cast hF1
  apply div_nonneg
  · positivity
  · have hFk : (0 : ℝ) ≤ (Fintype.card F - k : ℝ) := by linarith
    have hFone : (0 : ℝ) ≤ (Fintype.card F - 1 : ℝ) := by linarith
    positivity

/-- The named balanced message functions satisfy the per-candidate
Schwartz-Zippel estimate `section10Balanced_perCandidate_le`. -/
theorem section10Balanced_candidateMessages_perCandidate_named
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} [Nonempty (Section10BalancedLeft K m N C)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded) :
    ∀ f ∈ (section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg).toFinset,
      Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
          (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple
            CA CB).candidateMismatch f e) ≤
        section10SchwartzZippelFraction (F := F) k d' := by
  simpa [section10BalancedCandidateMessageFunctions, section10BalancedCandidateMessages]
    using section10Balanced_candidateMessages_perCandidate d d' hkdd' scalars
      hscalars hC_pos choice tuple CB candidates hdeg CA

/-- **Balanced Proposition 10.0.2, discharged.**  For the balanced Construction-2
graph, the restriction-mismatch probability of the named Reed-Muller candidate
list is at most `mismatchConstant * δ`.  The proof is the same finite union-bound
assembly as `section10_mismatchBound_discharged`, with the balanced
per-candidate Schwartz-Zippel lemma supplying each summand. -/
theorem section10Balanced_mismatchBound_discharged
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} [Nonempty (Section10BalancedLeft K m N C)]
    (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (source : ReedMullerDomainProfile) {δ mismatchConstant : ℝ}
    (hfc : source.fieldCard = Fintype.card F) (hdd : source.decodingDegree = d')
    (hδ_min : rmLeftPointReaderDeltaMin source k ≤ δ) (hδ_pos : 0 < δ)
    (hFbig : 281474976710656 ≤ Fintype.card F) (hmc : 4 ≤ mismatchConstant)
    (CB : Section10BalancedRight F m → (section10Target (F := F)).Decoded)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hdeg : ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d')
    (CA : Section10BalancedLeft K m N C →
      (section10SigmaA (F := F) k d d' hkdd').Decoded)
    (hcard_le : (candidates.card : ℝ) ≤ 2 / δ) :
    Probability.eventProb
        (section10BalancedMismatchEventOfCandidates d d' hkdd' scalars hC_pos
          choice tuple CB candidates hdeg CA) ≤
      mismatchConstant * δ := by
  classical
  exact section10_mismatchBound
    (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB)
    (section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg)
    (section10Balanced_schwartzZippelFraction_nonneg scalars hscalars)
    (section10Balanced_candidateMessages_perCandidate_named d d' hkdd' scalars
      hscalars hC_pos choice tuple CB candidates hdeg CA)
    (le_trans
      (section10BalancedCandidateMessageFunctions_card_le d d' hkdd' candidates hdeg)
      hcard_le)
    (section10_mismatch_habsorb scalars hscalars source hfc hdd hδ_min hδ_pos hFbig hmc)

/-! ### Balanced K,F oracle alignment for the Construction-2 outside event -/

/-- Hidden balanced-oracle choice value: tuple index, balanced-curve index, and a
non-forced curve scalar. -/
structure Section10BalancedOracleChoiceValue
    (F : Type) [Zero F] [DecidableEq F] {k : ℕ}
    (scalars : Fin (k + 1) → F) (N C : ℕ) where
  tupleIndex : Fin N
  curveIndex : Fin C
  t : {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}
deriving Fintype

/-- Auxiliary randomness in the Figure-8 nonzero sample, separated from the
balanced curve choice. -/
structure Section10BalancedOracleAux (K F : Type) [Fintype K] [Fintype F]
    [DecidableEq F] [Zero F] (m : ℕ) where
  t₀ : {t₀ : F // t₀ ≠ 0}
  y₁ : Fin m → K
  y₂ : Fin m → K
  t₁ : F
  t₂ : F
deriving Fintype

/-- A nonempty balanced choice value, from nonempty tuple/curve index sets and
the usual non-forced-scalar existence. -/
theorem section10BalancedOracleChoiceValue_nonempty
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k N C : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars) :
    Nonempty (Section10BalancedOracleChoiceValue F scalars N C) := by
  classical
  have : Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} :=
    section10_choiceValue_nonempty scalars hscalars
  exact ⟨{ tupleIndex := Classical.arbitrary (Fin N)
           curveIndex := Classical.arbitrary (Fin C)
           t := Classical.arbitrary _ }⟩

/-- The balanced curve point determined by a hidden oracle choice value. -/
noncomputable def section10BalancedChoicePoint
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (cv : Section10BalancedOracleChoiceValue F scalars N C) :
    Fin m → F :=
  choice.curve tuple (cv.tupleIndex, cv.curveIndex) cv.t.1

/-- Hidden balanced choices compatible with a displayed curve point.  When the
point has no preimage under the balanced curve sampler this type falls back to
all choices, so a deterministic view-to-choice oracle can be total on every
Figure-8 view. -/
abbrev Section10BalancedViewFiberChoice
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (z : Fin m → F) :=
  { cv : Section10BalancedOracleChoiceValue F scalars N C //
    (∃ cv' : Section10BalancedOracleChoiceValue F scalars N C,
        section10BalancedChoicePoint choice tuple cv' = z) →
      section10BalancedChoicePoint choice tuple cv = z }

/-- The conditional hidden-choice fiber over every displayed balanced curve
point is nonempty: use an actual preimage when it exists, and otherwise use the
fallback branch. -/
theorem section10BalancedViewFiberChoice_nonempty
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (z : Fin m → F) :
    Nonempty (Section10BalancedViewFiberChoice choice tuple z) := by
  classical
  by_cases hpre :
      ∃ cv' : Section10BalancedOracleChoiceValue F scalars N C,
        section10BalancedChoicePoint choice tuple cv' = z
  · obtain ⟨cv, hcv⟩ := hpre
    exact ⟨⟨cv, fun _ => hcv⟩⟩
  · have : Nonempty (Section10BalancedOracleChoiceValue F scalars N C) :=
      section10BalancedOracleChoiceValue_nonempty scalars hscalars
    exact ⟨⟨Classical.arbitrary _, fun h => False.elim (hpre h)⟩⟩

/-- A deterministic balanced conditional oracle chooses, for every Figure-8
view, one hidden balanced curve choice compatible with the displayed base point
when such a choice exists. -/
abbrev Section10BalancedConditionalChoiceFn
    (K F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F) :=
  (view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m) →
    Section10BalancedViewFiberChoice choice tuple view.1

/-- Product presentation of a hidden balanced choice. -/
def section10BalancedOracleChoiceValueEquiv
    {F : Type} [Zero F] [DecidableEq F] {k N C : ℕ}
    (scalars : Fin (k + 1) → F) :
    Section10BalancedOracleChoiceValue F scalars N C ≃
      (Fin N × Fin C) × {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} where
  toFun cv := ((cv.tupleIndex, cv.curveIndex), cv.t)
  invFun sample :=
    { tupleIndex := sample.1.1
      curveIndex := sample.1.2
      t := sample.2 }
  left_inv := by
    intro cv
    cases cv
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨i, c⟩, t⟩
    rfl

/-- The supported base points of the balanced hidden-choice map. -/
abbrev Section10BalancedSupportedPoint
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F) :=
  {z : Fin m → F // ∃ cv : Section10BalancedOracleChoiceValue F scalars N C,
    section10BalancedChoicePoint choice tuple cv = z}

/-- Hidden choices over a supported displayed base point, without the fallback
branch needed for total view-to-choice functions. -/
abbrev Section10BalancedSupportedFiberChoice
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (z : Section10BalancedSupportedPoint choice tuple) :=
  {cv : Section10BalancedOracleChoiceValue F scalars N C //
    section10BalancedChoicePoint choice tuple cv = z.1}

/-- On supported points, the total view-fiber choice type is equivalent to the
plain preimage fiber. -/
def section10BalancedSupportedFiberChoiceEquivView
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (z : Section10BalancedSupportedPoint choice tuple) :
    Section10BalancedSupportedFiberChoice choice tuple z ≃
      Section10BalancedViewFiberChoice choice tuple z.1 where
  toFun cv := ⟨cv.1, fun _ => cv.2⟩
  invFun cv := ⟨cv.1, cv.2 z.2⟩
  left_inv := by
    intro cv
    cases cv
    rfl
  right_inv := by
    intro cv
    cases cv
    rfl

/-- The supported point/auxiliary fiber used for conditional balanced resampling. -/
abbrev Section10BalancedConditionalFiber
    (K F : Type) [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    (m : ℕ) {k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F) :=
  Section10BalancedSupportedPoint choice tuple × Section10BalancedOracleAux K F m

/-- Conditional-resampling fiber key: keep the displayed balanced point and all
Figure-8 auxiliary randomness, and forget only which hidden choice produced it. -/
noncomputable def section10BalancedConditionalKey
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (sample : Section10BalancedOracleChoiceValue F scalars N C ×
      Section10BalancedOracleAux K F m) :
    Section10BalancedConditionalFiber K F m choice tuple :=
  (⟨section10BalancedChoicePoint choice tuple sample.1, ⟨sample.1, rfl⟩⟩, sample.2)

/-- The Figure-8 view displayed by a carried balanced choice and auxiliary sample. -/
noncomputable def section10BalancedConditionalView
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (sample : Section10BalancedOracleChoiceValue F scalars N C ×
      Section10BalancedOracleAux K F m) :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m :=
  (section10BalancedChoicePoint choice tuple sample.1, sample.2.y₁, sample.2.y₂)

/-- The Figure-8 nonzero sample obtained from a base point and balanced auxiliary
randomness. -/
noncomputable def section10BalancedSampleOfPointAux
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m : ℕ}
    (z : Fin m → F) (aux : Section10BalancedOracleAux K F m) :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m :=
  (Units.mk0 aux.t₀.1 aux.t₀.2, (z, aux.y₁, aux.y₂, aux.t₁, aux.t₂))

/-- The balanced oracle choice carried by an edge. -/
def section10BalancedEdgeChoice
    {K F : Type} [Zero F] [DecidableEq F] {m k N C : ℕ}
    {scalars : Fin (k + 1) → F}
    (e : Section10BalancedEdge K F m N C scalars) :
    Section10BalancedOracleChoiceValue F scalars N C where
  tupleIndex := section10BalancedTupleIndex (section10BalancedEdgeLeft e)
  curveIndex := section10BalancedCurveIndex (section10BalancedEdgeLeft e)
  t := ⟨(section10BalancedEdgeLabel e).1.1, (section10BalancedEdgeLabel e).2⟩

/-- The balanced auxiliary randomness carried by an edge. -/
def section10BalancedEdgeAux
    {K F : Type} [Fintype K] [Fintype F] [Zero F] [DecidableEq F] {m k N C : ℕ}
    {scalars : Fin (k + 1) → F}
    (e : Section10BalancedEdge K F m N C scalars) :
    Section10BalancedOracleAux K F m where
  t₀ := (section10BalancedEdgeLabel e).1.2.1
  y₁ := section10BalancedDirection₁ (section10BalancedEdgeLeft e)
  y₂ := section10BalancedDirection₂ (section10BalancedEdgeLeft e)
  t₁ := (section10BalancedEdgeLabel e).1.2.2.1
  t₂ := (section10BalancedEdgeLabel e).1.2.2.2

/-- Balanced edges factor as the hidden curve choice together with the nonzero
manifold auxiliary randomness. -/
def section10BalancedEdgeChoiceAuxEquiv
    {K F : Type} [Fintype K] [Fintype F] [Zero F] [DecidableEq F] {m k N C : ℕ}
    (scalars : Fin (k + 1) → F) :
    Section10BalancedEdge K F m N C scalars ≃
      Section10BalancedOracleChoiceValue F scalars N C ×
        Section10BalancedOracleAux K F m where
  toFun e := (section10BalancedEdgeChoice e, section10BalancedEdgeAux e)
  invFun s :=
    ((s.1.tupleIndex, s.1.curveIndex, s.2.y₁, s.2.y₂),
      ⟨(s.1.t.1, s.2.t₀, s.2.t₁, s.2.t₂), s.1.t.2⟩)
  left_inv := by
    intro e
    rcases e with ⟨⟨i, c, y₁, y₂⟩, ⟨⟨t, t₀, t₁, t₂⟩, ht⟩⟩
    simp [section10BalancedEdgeChoice, section10BalancedEdgeAux,
      section10BalancedEdgeLeft, section10BalancedEdgeLabel, section10BalancedTupleIndex,
      section10BalancedCurveIndex, section10BalancedDirection₁, section10BalancedDirection₂]
  right_inv := by
    intro s
    rcases s with ⟨⟨i, c, ⟨t, ht⟩⟩, ⟨t₀, y₁, y₂, t₁, t₂⟩⟩
    rfl

/-- The `Choice × Aux` reconstruction of an edge gives the same Figure-8 sample
as `section10BalancedEdgeToManifoldNonzero`. -/
theorem section10BalancedSampleOf_edge_eq
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) :
    section10BalancedSampleOfPointAux
        (choice.curve tuple
          ((section10BalancedEdgeChoice e).tupleIndex,
            (section10BalancedEdgeChoice e).curveIndex)
          (section10BalancedEdgeChoice e).t.1)
        (section10BalancedEdgeAux e) =
      section10BalancedEdgeToManifoldNonzero choice tuple e := by
  rcases e with ⟨⟨i, c, y₁, y₂⟩, ⟨⟨t, t₀, t₁, t₂⟩, ht⟩⟩
  rcases t₀ with ⟨t₀, ht₀⟩
  rfl

/-- The left vertex recovered from the balanced edge sample and the edge's own
choice value is exactly the edge's left endpoint. -/
theorem section10BalancedEdgeChoice_view_left
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (e : Section10BalancedEdge K F m N C scalars) :
    let cv := section10BalancedEdgeChoice e
    (cv.tupleIndex, cv.curveIndex,
      (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
        (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.1,
      (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
        (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.2) =
      section10BalancedEdgeLeft e := by
  rcases e with ⟨⟨i, c, y₁, y₂⟩, ⟨⟨t, t₀, t₁, t₂⟩, ht⟩⟩
  simp [section10BalancedEdgeChoice, section10BalancedEdgeToManifoldNonzero,
    section10BalancedEdgeLeft, section10BalancedTupleIndex, section10BalancedCurveIndex,
    section10BalancedDirection₁, section10BalancedDirection₂,
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroView_eq, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂]

/-- Balanced view-only probabilistic oracle.  A choice function assigns to each
manifold view `(z,y₁,y₂)` a hidden balanced curve `(i,c,t)`; the oracle reads the
decoded polynomial attached to `(i,c,y₁,y₂)` with the curve parameter fixed to `t`. -/
noncomputable def section10BalancedProbabilisticOracle
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C) :
    PCP.MRLowDegree.ReedMuller.LowDegreeManifoldLDTOracle K F m d' where
  poly := fun view =>
    let cv := choiceFn view
    let a : Section10BalancedLeft K m N C :=
      (cv.tupleIndex, cv.curveIndex, view.2.1, view.2.2)
    MvPolynomial.aeval (section10FixCurveParam (F := F) cv.t.1) (polyOf a)
  degree_le := by
    intro view
    refine le_trans
      (PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
        (section10FixCurveParam (F := F) _)
        (fun i => section10FixCurveParam_totalDegree_le (F := F) _ i) (polyOf _)) ?_
    simpa using hdeg _

/-- The answer of the balanced view-only oracle at a nonzero manifold sample `R`: with
`(i,c,t)` the choice made at `R`'s view `(z,y₁,y₂)`, it is `polyOf (i,c,y₁,y₂)` evaluated at
the 4-vector `(t,t₀,t₁,t₂)`. -/
theorem section10BalancedProbabilisticOracle_value
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C)
    (R : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m) :
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue (K := K) (F := F) (m := m)
        (section10BalancedProbabilisticOracle polyOf hdeg choiceFn) R =
      let view := PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R
      let cv := choiceFn view
      MvPolynomial.eval
        (section10ParamPrepend (F := F) cv.t.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam R))
        (polyOf (cv.tupleIndex, cv.curveIndex, view.2.1, view.2.2)) := by
  classical
  unfold PCP.MRLowDegree.ReedMuller.manifoldNonzeroOracleValue
    section10BalancedProbabilisticOracle
  simp only
  rw [section10FixCurveParam_eval]

/-- Inlined balanced oracle accept-and-outside event with a carried choice value. -/
def section10BalancedRandomOracleEvalReadOutsideEvent
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (_hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (sample : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m ×
      Section10BalancedOracleChoiceValue F scalars N C) : Prop :=
  let R := sample.1
  let view := PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R
  let cv := sample.2
  (MvPolynomial.eval
      (section10ParamPrepend (F := F) cv.t.1
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam R))
      (polyOf (cv.tupleIndex, cv.curveIndex, view.2.1, view.2.2)) =
    B (PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := K) (F := F) (m := m) R)) ∧
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
      candidates R

/-- For a fixed balanced choice-function oracle, accept-and-outside is exactly the
inlined event evaluated at the choice made for the sampled view. -/
theorem section10BalancedProbabilisticOracle_event_iff_evalEvent
    {K F : Type} [Field K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C)
    (R : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m) :
    (PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
        (section10BalancedProbabilisticOracle polyOf hdeg choiceFn) R ∧
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
        candidates R) ↔
      section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
        (R, choiceFn (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)) := by
  unfold PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts
    section10BalancedRandomOracleEvalReadOutsideEvent
  rw [section10BalancedProbabilisticOracle_value polyOf hdeg choiceFn]

/-- Balanced random-function marginal: averaging over a random view-to-choice
function is the same as sampling an independent carried choice value. -/
theorem section10Balanced_eventProb_randomEvent_eq_evalEvent
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [DecidableEq K] [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F}
    (hscalars : Function.Injective scalars)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (fun s :
        (PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
            Section10BalancedOracleChoiceValue F scalars N C) ×
          PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          (section10BalancedProbabilisticOracle polyOf hdeg s.1) s.2 ∧
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
          candidates s.2) =
      Probability.eventProb (fun s :
        PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m ×
          Section10BalancedOracleChoiceValue F scalars N C =>
        section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates s) := by
  classical
  have : Nonempty (Section10BalancedOracleChoiceValue F scalars N C) :=
    section10BalancedOracleChoiceValue_nonempty scalars hscalars
  have hpoint :
      (fun s :
          (PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
              Section10BalancedOracleChoiceValue F scalars N C) ×
            PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
            (section10BalancedProbabilisticOracle polyOf hdeg s.1) s.2 ∧
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
            candidates s.2) =
        fun s =>
          section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
            (s.2, s.1 (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView s.2)) := by
    funext s
    exact propext
      (section10BalancedProbabilisticOracle_event_iff_evalEvent B polyOf hdeg
        candidates s.1 s.2)
  rw [hpoint]
  exact
    eventProb_randomFunction_evalAt_event_eq_product
      (X := PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m)
      (Y := Section10BalancedOracleChoiceValue F scalars N C)
      (Z := PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m)
      (fun R => PCP.MRLowDegree.ReedMuller.manifoldNonzeroView R)
      (fun R cv =>
        section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates (R, cv))

/-- Independent balanced eval-event probability equals the average Figure-8
outside-list acceptance probability of the balanced view-only oracle family. -/
theorem section10Balanced_eventProb_evalEvent_eq_avg
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [DecidableEq K] [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F}
    (hscalars : Function.Injective scalars)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (fun s :
        PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m ×
          Section10BalancedOracleChoiceValue F scalars N C =>
        section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates s) =
      Probability.avg (fun choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
          Section10BalancedOracleChoiceValue F scalars N C =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B
          (section10BalancedProbabilisticOracle polyOf hdeg choiceFn)
          candidates) := by
  classical
  have : Nonempty (Section10BalancedOracleChoiceValue F scalars N C) :=
    section10BalancedOracleChoiceValue_nonempty scalars hscalars
  calc
    Probability.eventProb (fun s :
        PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m ×
          Section10BalancedOracleChoiceValue F scalars N C =>
        section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates s)
        =
      Probability.eventProb (fun s :
          (PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
              Section10BalancedOracleChoiceValue F scalars N C) ×
            PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
            (section10BalancedProbabilisticOracle polyOf hdeg s.1) s.2 ∧
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
            candidates s.2) := by
          exact (section10Balanced_eventProb_randomEvent_eq_evalEvent hscalars B
            polyOf hdeg candidates).symm
    _ =
      Probability.avg (fun choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
          Section10BalancedOracleChoiceValue F scalars N C =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B
          (section10BalancedProbabilisticOracle polyOf hdeg choiceFn)
          candidates) := by
          rw [Probability.eventProb_prod_eq_avg_right]
          rfl

/-- The product of a uniform base point and balanced auxiliary randomness is
equivalent to the standard nonzero Figure-8 manifold sample. -/
noncomputable def section10BalancedPointAuxEquiv
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m : ℕ} :
    PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m × Section10BalancedOracleAux K F m ≃
      PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m where
  toFun sample := section10BalancedSampleOfPointAux sample.1 sample.2
  invFun R :=
    (R.2.z,
      { t₀ := ⟨(R.1 : F), R.1.ne_zero⟩
        y₁ := R.2.y₁
        y₂ := R.2.y₂
        t₁ := R.2.t₁
        t₂ := R.2.t₂ })
  left_inv := by
    intro sample
    rcases sample with ⟨z, ⟨t₀, y₁, y₂, t₁, t₂⟩⟩
    rcases t₀ with ⟨t₀, ht₀⟩
    rfl
  right_inv := by
    intro R
    rcases R with ⟨t₀, z, y₁, y₂, t₁, t₂⟩
    ext <;> rfl

/-- The inlined balanced accept-and-outside event for a fixed deterministic
view-to-hidden-choice oracle, expressed over a separately supplied base point
and Figure-8 auxiliary randomness. -/
def section10BalancedChoiceFnEvalReadOutsideEventAtPoint
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C)
    (sample : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m × Section10BalancedOracleAux K F m) :
    Prop :=
  let view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m :=
    (sample.1, sample.2.y₁, sample.2.y₂)
  section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
    (section10BalancedSampleOfPointAux sample.1 sample.2, choiceFn view)

/-- The fixed-choice-function point/auxiliary event is exactly the usual
nonzero Figure-8 outside-list acceptance event for the corresponding
view-only oracle. -/
theorem section10Balanced_choiceFnEvalAtPoint_eventProb_eq_manifold
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F}
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C) :
    Probability.eventProb
        (section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
          choiceFn) =
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B
        (section10BalancedProbabilisticOracle polyOf hdeg choiceFn)
        candidates := by
  classical
  refine Probability.eventProb_equiv
    (section10BalancedPointAuxEquiv (K := K) (F := F) (m := m))
    (section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
      choiceFn)
    (fun R : PCP.MRLowDegree.ReedMuller.ManifoldLDTNonzeroSample K F m =>
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
        (section10BalancedProbabilisticOracle polyOf hdeg choiceFn) R ∧
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B
        candidates R) ?_
  intro sample
  rcases sample with ⟨z, ⟨t₀, y₁, y₂, t₁, t₂⟩⟩
  rcases t₀ with ⟨t₀, ht₀⟩
  simpa [section10BalancedChoiceFnEvalReadOutsideEventAtPoint,
    section10BalancedPointAuxEquiv, section10BalancedSampleOfPointAux,
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb,
    PCP.MRLowDegree.ReedMuller.manifoldNonzeroView_eq, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.z,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.y₂,
    PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₁, PCP.MRLowDegree.ReedMuller.ManifoldLDTRest.t₂] using
      (section10BalancedProbabilisticOracle_event_iff_evalEvent B polyOf hdeg
        candidates choiceFn
        (section10BalancedSampleOfPointAux (K := K) (F := F) (m := m) z
          { t₀ := ⟨t₀, ht₀⟩
            y₁ := y₁
            y₂ := y₂
            t₁ := t₁
            t₂ := t₂ })).symm

/-- Fixed-oracle balanced-curve transfer.  Once a deterministic view-to-choice
oracle has been fixed, the event depends on the balanced hidden curve only
through its sampled base point.  The balancing curve hypothesis therefore
transfers it to the uniform nonzero Figure-8 sampler with the additive `ε`
loss. -/
theorem section10Balanced_choiceFn_curveEvent_le_manifold_add
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m →
      Section10BalancedOracleChoiceValue F scalars N C) :
    Probability.eventProb (fun sample :
        ((Fin N × Fin C) ×
            {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
          Section10BalancedOracleAux K F m =>
        section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
          choiceFn
          (choice.curve tuple sample.1.1 sample.1.2.1, sample.2)) ≤
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B
        (section10BalancedProbabilisticOracle polyOf hdeg choiceFn)
        candidates + ε := by
  classical
  have : Nonempty {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars} :=
    section10_choiceValue_nonempty scalars hscalars
  have htransfer :=
    section10BalancedCurve_eventProb_le_uniform_add
      (choice := choice) (tuple := tuple)
      (Aux := Section10BalancedOracleAux K F m)
      (E := fun z aux =>
        section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
          choiceFn (z, aux))
  exact htransfer.trans_eq (by
    rw [section10Balanced_choiceFnEvalAtPoint_eventProb_eq_manifold B polyOf hdeg
      candidates choiceFn])

/-- The displayed Figure-8 view attached to a supported conditional fiber. -/
noncomputable def section10BalancedConditionalFiberView
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (fiber : Section10BalancedConditionalFiber K F m choice tuple) :
    PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m :=
  (fiber.1.1, fiber.2.y₁, fiber.2.y₂)

/-- Conditional deterministic balanced event over the hidden-choice/auxiliary
sample space.  The deterministic oracle is view-indexed, but its value at the
sample's displayed view is constrained to lie over the same balanced base point. -/
def section10BalancedConditionalEvalReadOutsideEvent
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple)
    (sample :
      Section10BalancedOracleChoiceValue F scalars N C ×
        Section10BalancedOracleAux K F m) : Prop :=
  let fiber := section10BalancedConditionalKey choice tuple sample
  section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
    (section10BalancedSampleOfPointAux fiber.1.1 fiber.2,
      (choiceFn (section10BalancedConditionalFiberView choice tuple fiber)).1)

/-- The conditional deterministic event over `ChoiceValue × Aux` is bounded by
the fixed-oracle Figure-8 outside-list probability plus the balanced-curve loss. -/
theorem section10Balanced_conditionalEval_eventProb_le_manifold_add
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple) :
    Probability.eventProb (section10BalancedConditionalEvalReadOutsideEvent choice tuple B
        polyOf hdeg candidates choiceFn) ≤
      PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B
        (section10BalancedProbabilisticOracle polyOf hdeg (fun view => (choiceFn view).1))
        candidates + ε := by
  classical
  let e :
      Section10BalancedOracleChoiceValue F scalars N C ×
          Section10BalancedOracleAux K F m ≃
        ((Fin N × Fin C) ×
            {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
          Section10BalancedOracleAux K F m :=
    Equiv.prodCongr
      (section10BalancedOracleChoiceValueEquiv (F := F) (k := k) (N := N) (C := C)
        scalars)
      (Equiv.refl (Section10BalancedOracleAux K F m))
  have hequiv :
      Probability.eventProb (section10BalancedConditionalEvalReadOutsideEvent choice tuple B
          polyOf hdeg candidates choiceFn) =
        Probability.eventProb (fun sample :
            ((Fin N × Fin C) ×
                {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
              Section10BalancedOracleAux K F m =>
            section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
              (fun view => (choiceFn view).1)
              (choice.curve tuple sample.1.1 sample.1.2.1, sample.2)) := by
    refine Probability.eventProb_equiv e
      (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
        candidates choiceFn)
      (fun sample :
          ((Fin N × Fin C) ×
              {t : F // t ∉ PCP.MRAlmostLinear.ppcptoForcedScalars scalars}) ×
            Section10BalancedOracleAux K F m =>
          section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
            (fun view => (choiceFn view).1)
            (choice.curve tuple sample.1.1 sample.1.2.1, sample.2)) ?_
    intro sample
    rcases sample with ⟨⟨i, c, t⟩, aux⟩
    unfold section10BalancedConditionalEvalReadOutsideEvent
      section10BalancedConditionalKey section10BalancedConditionalFiberView
      section10BalancedChoicePoint
    rfl
  rw [hequiv]
  exact section10Balanced_choiceFn_curveEvent_le_manifold_add hscalars choice tuple B
    polyOf hdeg candidates (fun view => (choiceFn view).1)

/-- The correlated balanced inlined event: sample a balanced curve choice and the
independent Figure-8 auxiliary randomness, set `z` to the chosen balanced-curve
point, and evaluate the carried-choice oracle event. -/
def section10BalancedCorrelatedEvalReadOutsideEvent
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (sample :
      Section10BalancedOracleChoiceValue F scalars N C ×
        Section10BalancedOracleAux K F m) : Prop :=
  section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
    (section10BalancedSampleOfPointAux
      (choice.curve tuple (sample.1.tupleIndex, sample.1.curveIndex) sample.1.t.1)
      sample.2,
      sample.1)

/-- Evaluation event obtained by fixing one hidden choice in a displayed
conditional fiber. -/
def section10BalancedEvalReadOutsideEventAtFiberChoice
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1) : Prop :=
  section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
    (section10BalancedSampleOfPointAux fiber.1.1 fiber.2, cv.1)

/-- If the carried sample lies in a conditional fiber, its displayed view is the
fiber's displayed view. -/
theorem section10BalancedConditionalView_eq_of_key
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (sample : Section10BalancedOracleChoiceValue F scalars N C ×
      Section10BalancedOracleAux K F m)
    (hkey : section10BalancedConditionalKey choice tuple sample = fiber) :
    section10BalancedConditionalView choice tuple sample =
      section10BalancedConditionalFiberView choice tuple fiber := by
  classical
  have hleft :
      (section10BalancedConditionalKey choice tuple sample).1 = fiber.1 :=
    congrArg Prod.fst hkey
  have hright :
      (section10BalancedConditionalKey choice tuple sample).2 = fiber.2 :=
    congrArg Prod.snd hkey
  have hpoint :
      section10BalancedChoicePoint choice tuple sample.1 = fiber.1.1 :=
    congrArg Subtype.val hleft
  have haux : sample.2 = fiber.2 := by
    simpa [section10BalancedConditionalKey] using hright
  apply Prod.ext
  · funext i
    exact congrFun hpoint i
  · apply Prod.ext
    · funext i
      exact congrFun (congrArg (fun aux : Section10BalancedOracleAux K F m => aux.y₁)
        haux) i
    · funext i
      exact congrFun (congrArg (fun aux : Section10BalancedOracleAux K F m => aux.y₂)
        haux) i

/-- A sample in a conditional fiber is equivalently a hidden choice compatible
with that fiber's displayed point. -/
noncomputable def section10BalancedConditionalFiberSampleEquiv
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (fiber : Section10BalancedConditionalFiber K F m choice tuple) :
    {sample : Section10BalancedOracleChoiceValue F scalars N C ×
        Section10BalancedOracleAux K F m //
      section10BalancedConditionalKey choice tuple sample = fiber} ≃
      Section10BalancedViewFiberChoice choice tuple fiber.1.1 where
  toFun sample :=
    ⟨sample.1.1, fun _ => by
      have hleft :
          (section10BalancedConditionalKey choice tuple sample.1).1 = fiber.1 :=
        congrArg Prod.fst sample.2
      exact congrArg Subtype.val hleft⟩
  invFun cv :=
    ⟨(cv.1, fiber.2), by
      apply Prod.ext
      · apply Subtype.ext
        exact cv.2 fiber.1.2
      · rfl⟩
  left_inv := by
    intro sample
    apply Subtype.ext
    have haux : sample.1.2 = fiber.2 := by
      simpa [section10BalancedConditionalKey] using congrArg Prod.snd sample.2
    apply Prod.ext
    · rfl
    · exact haux.symm
  right_inv := by
    intro cv
    cases cv
    rfl

/-- The correlated carried-choice event, restricted to one conditional fiber,
is the event attached to the corresponding compatible hidden choice. -/
theorem section10BalancedCorrelated_event_fiberSampleEquiv
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (sample :
      {sample : Section10BalancedOracleChoiceValue F scalars N C ×
          Section10BalancedOracleAux K F m //
        section10BalancedConditionalKey choice tuple sample = fiber}) :
    section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg candidates
        sample.1 ↔
      section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
        candidates fiber
        (section10BalancedConditionalFiberSampleEquiv choice tuple fiber sample) := by
  classical
  have hleft :
      (section10BalancedConditionalKey choice tuple sample.1).1 = fiber.1 :=
    congrArg Prod.fst sample.2
  have hright :
      (section10BalancedConditionalKey choice tuple sample.1).2 = fiber.2 :=
    congrArg Prod.snd sample.2
  have hpoint :
      section10BalancedChoicePoint choice tuple sample.1.1 = fiber.1.1 :=
    congrArg Subtype.val hleft
  have haux : sample.1.2 = fiber.2 := by
    simpa [section10BalancedConditionalKey] using hright
  unfold section10BalancedCorrelatedEvalReadOutsideEvent
    section10BalancedEvalReadOutsideEventAtFiberChoice
  change
    section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
        (section10BalancedSampleOfPointAux
          (section10BalancedChoicePoint choice tuple sample.1.1) sample.1.2,
          sample.1.1) ↔
      section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
        (section10BalancedSampleOfPointAux fiber.1.1 fiber.2, sample.1.1)
  rw [hpoint, haux]

/-- On a fixed conditional fiber, using a fixed compatible hidden choice is the
same event as evaluating that fiber choice directly. -/
theorem section10BalancedConditionalAtChoice_event_of_key
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1)
    (sample : Section10BalancedOracleChoiceValue F scalars N C ×
      Section10BalancedOracleAux K F m)
    (hkey : section10BalancedConditionalKey choice tuple sample = fiber) :
    section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
        (fun _view => cv.1)
        (section10BalancedChoicePoint choice tuple sample.1, sample.2) ↔
      section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
        candidates fiber cv := by
  classical
  have hleft :
      (section10BalancedConditionalKey choice tuple sample).1 = fiber.1 :=
    congrArg Prod.fst hkey
  have hright :
      (section10BalancedConditionalKey choice tuple sample).2 = fiber.2 :=
    congrArg Prod.snd hkey
  have hpoint :
      section10BalancedChoicePoint choice tuple sample.1 = fiber.1.1 :=
    congrArg Subtype.val hleft
  have haux : sample.2 = fiber.2 := by
    simpa [section10BalancedConditionalKey] using hright
  unfold section10BalancedChoiceFnEvalReadOutsideEventAtPoint
    section10BalancedEvalReadOutsideEventAtFiberChoice
  rw [hpoint, haux]

/-- Named conditional fiber mass for the balanced hidden-choice sampler.  The
definition keeps the classical decidable equality instance for the dependent
fiber type out of the statements of the theorems that use it. -/
noncomputable def section10BalancedConditionalFiberEventMass
    {K F : Type} [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    {m k N C : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (E :
      Section10BalancedOracleChoiceValue F scalars N C ×
        Section10BalancedOracleAux K F m → Prop)
    (fiber : Section10BalancedConditionalFiber K F m choice tuple) : ℝ := by
  classical
  exact PCP.MRLowDegree.fiberEventMass (section10BalancedConditionalKey choice tuple) E fiber

/-- The hidden-choice/auxiliary sample space for balanced conditional
resampling. -/
abbrev Section10BalancedConditionalSample
    (K F : Type) [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    (m : ℕ) {k N C : ℕ} (scalars : Fin (k + 1) → F) :=
  Section10BalancedOracleChoiceValue F scalars N C × Section10BalancedOracleAux K F m

/-- Event obtained by forcing one compatible hidden choice while leaving the
sample's displayed point and auxiliary randomness in place. -/
def section10BalancedConditionalAtChoiceEvent
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    {z : Fin m → F}
    (cv : Section10BalancedViewFiberChoice choice tuple z)
    (sample :
      Section10BalancedConditionalSample K F (m := m) (k := k) (N := N) (C := C)
        scalars) : Prop :=
  section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
    (fun _view => cv.1)
    (section10BalancedChoicePoint choice tuple sample.1, sample.2)

/-- Fiber mass of the fixed-compatible-choice event. -/
noncomputable def section10BalancedConditionalAtChoiceFiberMass
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1) : ℝ :=
  section10BalancedConditionalFiberEventMass choice tuple
    (section10BalancedConditionalAtChoiceEvent choice tuple B polyOf hdeg candidates cv)
    fiber

/-- The correlated event mass on one conditional fiber is the fiber cardinality
times the compatible-choice event probability. -/
theorem section10Balanced_correlated_fiberEventMass_eq_card_mul
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple) :
    section10BalancedConditionalFiberEventMass choice tuple
        (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
          candidates) fiber =
      (Fintype.card (Section10BalancedViewFiberChoice choice tuple fiber.1.1) : ℝ) *
        Probability.eventProb
          (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
            candidates fiber) := by
  classical
  unfold section10BalancedConditionalFiberEventMass
  rw [PCP.MRLowDegree.fiberEventMass_eq_card_mul_eventProb
    (section10BalancedConditionalKey choice tuple)
    (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg candidates)
    fiber]
  have hcard :
      Fintype.card {sample : Section10BalancedOracleChoiceValue F scalars N C ×
          Section10BalancedOracleAux K F m //
        section10BalancedConditionalKey choice tuple sample = fiber} =
        Fintype.card (Section10BalancedViewFiberChoice choice tuple fiber.1.1) :=
    Fintype.card_congr (section10BalancedConditionalFiberSampleEquiv choice tuple fiber)
  have hprob :
      Probability.eventProb (fun sample :
          {sample : Section10BalancedOracleChoiceValue F scalars N C ×
              Section10BalancedOracleAux K F m //
            section10BalancedConditionalKey choice tuple sample = fiber} =>
          section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates sample.1) =
        Probability.eventProb
          (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
            candidates fiber) := by
    exact Probability.eventProb_equiv
      (section10BalancedConditionalFiberSampleEquiv choice tuple fiber)
      (fun sample :
          {sample : Section10BalancedOracleChoiceValue F scalars N C ×
              Section10BalancedOracleAux K F m //
            section10BalancedConditionalKey choice tuple sample = fiber} =>
          section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates sample.1)
      (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
        candidates fiber)
      (fun sample =>
        section10BalancedCorrelated_event_fiberSampleEquiv choice tuple B polyOf hdeg
          candidates fiber sample)
  rw [hcard, hprob]

/-- For one fixed compatible hidden choice, the conditional fiber mass is the
fiber cardinality times the indicator of that choice's direct fiber event. -/
theorem section10Balanced_conditionalAtChoice_fiberEventMass_eq_card_mul_indicator
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1) :
    section10BalancedConditionalFiberEventMass choice tuple
        (fun sample :
          Section10BalancedOracleChoiceValue F scalars N C ×
            Section10BalancedOracleAux K F m =>
          section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
            (fun _view => cv.1)
            (section10BalancedChoicePoint choice tuple sample.1, sample.2)) fiber =
      (Fintype.card (Section10BalancedViewFiberChoice choice tuple fiber.1.1) : ℝ) *
        propIndicator
          (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
            candidates fiber cv) := by
  classical
  unfold section10BalancedConditionalFiberEventMass
  obtain ⟨cv₀, hcv₀⟩ := fiber.1.2
  have :
      Nonempty {sample : Section10BalancedOracleChoiceValue F scalars N C ×
          Section10BalancedOracleAux K F m //
        section10BalancedConditionalKey choice tuple sample = fiber} := by
    refine ⟨⟨(cv₀, fiber.2), ?_⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      exact hcv₀
    · rfl
  rw [PCP.MRLowDegree.fiberEventMass_eq_card_mul_eventProb
    (section10BalancedConditionalKey choice tuple)
    (fun sample :
      Section10BalancedOracleChoiceValue F scalars N C × Section10BalancedOracleAux K F m =>
      section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
        (fun _view => cv.1)
        (section10BalancedChoicePoint choice tuple sample.1, sample.2))
    fiber]
  have hcard :
      Fintype.card {sample : Section10BalancedOracleChoiceValue F scalars N C ×
          Section10BalancedOracleAux K F m //
        section10BalancedConditionalKey choice tuple sample = fiber} =
        Fintype.card (Section10BalancedViewFiberChoice choice tuple fiber.1.1) :=
    Fintype.card_congr (section10BalancedConditionalFiberSampleEquiv choice tuple fiber)
  have hprob :
      Probability.eventProb (fun sample :
          {sample : Section10BalancedOracleChoiceValue F scalars N C ×
              Section10BalancedOracleAux K F m //
            section10BalancedConditionalKey choice tuple sample = fiber} =>
          section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
            (fun _view => cv.1)
            (section10BalancedChoicePoint choice tuple sample.1.1, sample.1.2)) =
        propIndicator
          (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
            candidates fiber cv) := by
    have hconst :
        (fun sample :
            {sample : Section10BalancedOracleChoiceValue F scalars N C ×
                Section10BalancedOracleAux K F m //
              section10BalancedConditionalKey choice tuple sample = fiber} =>
            section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
              (fun _view => cv.1)
              (section10BalancedChoicePoint choice tuple sample.1.1, sample.1.2)) =
          fun _sample =>
            section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
              candidates fiber cv := by
      funext sample
      exact propext
        (section10BalancedConditionalAtChoice_event_of_key choice tuple B polyOf hdeg
          candidates fiber cv sample.1 sample.2)
    rw [hconst]
    exact Probability.eventProb_const _
  rw [hcard, hprob]

/-- Fiberwise conditional-resampling identity: after fixing the displayed
balanced point and Figure-8 auxiliary randomness, averaging over compatible
hidden choices reproduces the correlated carried-choice mass. -/
theorem section10Balanced_correlated_fiberEventMass_eq_avg_fiberChoice
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple) :
    section10BalancedConditionalFiberEventMass choice tuple
        (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
          candidates) fiber =
      Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
        section10BalancedConditionalFiberEventMass choice tuple
          (fun sample :
            Section10BalancedOracleChoiceValue F scalars N C ×
              Section10BalancedOracleAux K F m =>
            section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
              (fun _view => cv.1)
              (section10BalancedChoicePoint choice tuple sample.1, sample.2)) fiber) := by
  classical
  rw [section10Balanced_correlated_fiberEventMass_eq_card_mul choice tuple B polyOf hdeg
    candidates fiber]
  have hprob :
      Probability.eventProb
          (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
            candidates fiber) =
        Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
          propIndicator
            (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
              candidates fiber cv)) := rfl
  rw [hprob]
  rw [← Codes.Agreement.avg_const_mul
    (Ω := Section10BalancedViewFiberChoice choice tuple fiber.1.1)
    (f := fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
      propIndicator
        (section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
          candidates fiber cv))
    (c := (Fintype.card (Section10BalancedViewFiberChoice choice tuple fiber.1.1) : ℝ))]
  apply congrArg Probability.avg
  funext cv
  exact (section10Balanced_conditionalAtChoice_fiberEventMass_eq_card_mul_indicator
    choice tuple B polyOf hdeg candidates fiber cv).symm

/-- On a conditional fiber, a full view-indexed conditional choice function only
matters through its coordinate at the fiber's displayed view. -/
theorem section10Balanced_conditional_fiberEventMass_eq_apply
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    (choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple) :
    section10BalancedConditionalFiberEventMass choice tuple
        (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
          candidates choiceFn) fiber =
      section10BalancedConditionalFiberEventMass choice tuple
        (fun sample :
          Section10BalancedOracleChoiceValue F scalars N C ×
            Section10BalancedOracleAux K F m =>
          section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg candidates
            (fun _view =>
              (choiceFn (section10BalancedConditionalFiberView choice tuple fiber)).1)
            (section10BalancedChoicePoint choice tuple sample.1, sample.2)) fiber := by
  classical
  unfold section10BalancedConditionalFiberEventMass
  apply le_antisymm
  · refine PCP.MRLowDegree.fiberEventMass_mono_of_imp_on_fiber
      (section10BalancedConditionalKey choice tuple) _ _ fiber ?_
    intro sample hkey h
    let cv := choiceFn (section10BalancedConditionalFiberView choice tuple fiber)
    have hfiberEvent :
        section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
          candidates fiber cv := by
      unfold section10BalancedConditionalEvalReadOutsideEvent at h
      rw [hkey] at h
      change section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
        candidates fiber cv at h
      exact h
    exact (section10BalancedConditionalAtChoice_event_of_key choice tuple B polyOf hdeg
      candidates fiber cv sample hkey).mpr hfiberEvent
  · refine PCP.MRLowDegree.fiberEventMass_mono_of_imp_on_fiber
      (section10BalancedConditionalKey choice tuple) _ _ fiber ?_
    intro sample hkey h
    let cv := choiceFn (section10BalancedConditionalFiberView choice tuple fiber)
    have hfiberEvent :
        section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
          candidates fiber cv :=
      (section10BalancedConditionalAtChoice_event_of_key choice tuple B polyOf hdeg
        candidates fiber cv sample hkey).mp h
    unfold section10BalancedConditionalEvalReadOutsideEvent
    rw [hkey]
    change section10BalancedEvalReadOutsideEventAtFiberChoice choice tuple B polyOf hdeg
      candidates fiber cv
    exact hfiberEvent

/-- Marginalizing a full conditional choice function on one fixed displayed
fiber leaves only the compatible hidden choice over that fiber. -/
theorem section10Balanced_avg_conditionalAtChoiceFiberMass_apply
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    [∀ view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m,
      Nonempty (Section10BalancedViewFiberChoice choice tuple view.1)] :
    Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
        section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg candidates
          fiber (choiceFn (section10BalancedConditionalFiberView choice tuple fiber))) =
      Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
        section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg candidates
          fiber cv) := by
  classical
  exact PCP.MRLowDegree.avg_dependent_choice_apply
    (ι := PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m)
    (C := fun view => Section10BalancedViewFiberChoice choice tuple view.1)
    (i0 := section10BalancedConditionalFiberView choice tuple fiber)
    (Z := fun cv =>
      section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg candidates
        fiber cv)

/-- Fiberwise domination of the correlated carried-choice event by the full
conditional choice-function average. -/
theorem section10Balanced_correlated_fiberEventMass_le_conditionalAvg
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (fiber : Section10BalancedConditionalFiber K F m choice tuple)
    [∀ view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m,
      Nonempty (Section10BalancedViewFiberChoice choice tuple view.1)] :
    section10BalancedConditionalFiberEventMass choice tuple
        (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
          candidates) fiber ≤
      Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
        section10BalancedConditionalFiberEventMass choice tuple
          (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates choiceFn) fiber) := by
  classical
  have hlocal := section10Balanced_correlated_fiberEventMass_eq_avg_fiberChoice
    choice tuple B polyOf hdeg candidates fiber
  have hlocal' :
      section10BalancedConditionalFiberEventMass choice tuple
          (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates) fiber =
        Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
          section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg
            candidates fiber cv) := by
    change
      section10BalancedConditionalFiberEventMass choice tuple
          (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates) fiber =
        Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
          section10BalancedConditionalFiberEventMass choice tuple
            (fun sample :
              Section10BalancedOracleChoiceValue F scalars N C ×
                Section10BalancedOracleAux K F m =>
              section10BalancedChoiceFnEvalReadOutsideEventAtPoint B polyOf hdeg
                candidates (fun _view => cv.1)
                (section10BalancedChoicePoint choice tuple sample.1, sample.2)) fiber)
    exact hlocal
  have hmarg := section10Balanced_avg_conditionalAtChoiceFiberMass_apply
    choice tuple B polyOf hdeg candidates fiber
  have hdet :
      Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
          section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg
            candidates fiber
            (choiceFn (section10BalancedConditionalFiberView choice tuple fiber))) =
        Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
          section10BalancedConditionalFiberEventMass choice tuple
            (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
              candidates choiceFn) fiber) := by
    apply congrArg Probability.avg
    funext choiceFn
    exact (section10Balanced_conditional_fiberEventMass_eq_apply choice tuple B polyOf
      hdeg candidates fiber choiceFn).symm
  calc
    section10BalancedConditionalFiberEventMass choice tuple
        (section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
          candidates) fiber
        = Probability.avg (fun cv : Section10BalancedViewFiberChoice choice tuple fiber.1.1 =>
            section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg
              candidates fiber cv) := hlocal'
    _ = Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
            section10BalancedConditionalAtChoiceFiberMass choice tuple B polyOf hdeg
              candidates fiber
              (choiceFn (section10BalancedConditionalFiberView choice tuple fiber))) :=
          hmarg.symm
    _ ≤ Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
          section10BalancedConditionalFiberEventMass choice tuple
            (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
              candidates choiceFn) fiber) := le_of_eq hdet

/-- Global conditional-resampling inequality: the correlated carried-choice
balanced event is bounded by averaging the deterministic conditional
view-oracle events. -/
theorem section10Balanced_correlatedEval_le_conditionalAvg
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Algebra K F]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (section10BalancedCorrelatedEvalReadOutsideEvent
        choice tuple B polyOf hdeg candidates) ≤
      Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
        Probability.eventProb
          (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
            candidates choiceFn)) := by
  classical
  let key := section10BalancedConditionalKey (K := K) (F := F) choice tuple
  let figure := section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
    candidates
  let det := fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
    section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg candidates
      choiceFn
  have : Nonempty (Section10BalancedOracleChoiceValue F scalars N C) :=
    section10BalancedOracleChoiceValue_nonempty scalars hscalars
  have : Nonempty (Section10BalancedOracleAux K F m) :=
    ⟨{ t₀ := ⟨1, one_ne_zero⟩
       y₁ := fun _ => 0
       y₂ := fun _ => 0
       t₁ := 0
       t₂ := 0 }⟩
  have :
      ∀ view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m,
        Nonempty (Section10BalancedViewFiberChoice choice tuple view.1) :=
    fun view => section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1
  have : Nonempty (Section10BalancedConditionalChoiceFn K F m choice tuple) :=
    ⟨fun view => Classical.choice
      (section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1)⟩
  refine PCP.MRLowDegree.eventProb_le_avg_eventProb_of_fiberwise_mass key figure det ?_
  intro fiber
  have hfiber :=
    section10Balanced_correlated_fiberEventMass_le_conditionalAvg
      choice tuple B polyOf hdeg candidates fiber
  simpa [section10BalancedConditionalFiberEventMass, key, figure, det] using hfiber

/-- Balanced correlated event bounded by the average outside-list acceptance of
conditional view-only oracles, with the Lemma 8.2 balancing loss. -/
theorem section10Balanced_correlatedEval_le_conditionalOracleAvg_add
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (section10BalancedCorrelatedEvalReadOutsideEvent
        choice tuple B polyOf hdeg candidates) ≤
      Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B
          (section10BalancedProbabilisticOracle polyOf hdeg
            (fun view => (choiceFn view).1))
          candidates) + ε := by
  classical
  have :
      ∀ view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m,
        Nonempty (Section10BalancedViewFiberChoice choice tuple view.1) :=
    fun view => section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1
  have : Nonempty (Section10BalancedConditionalChoiceFn K F m choice tuple) :=
    ⟨fun view => Classical.choice
      (section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1)⟩
  have hcorr := section10Balanced_correlatedEval_le_conditionalAvg hscalars choice tuple
    B polyOf hdeg candidates
  have hpoint :
      ∀ choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple,
        Probability.eventProb
            (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
              candidates choiceFn) ≤
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
            (K := K) (F := F) (m := m) B
            (section10BalancedProbabilisticOracle polyOf hdeg
              (fun view => (choiceFn view).1))
            candidates + ε := by
    intro choiceFn
    exact section10Balanced_conditionalEval_eventProb_le_manifold_add hscalars choice
      tuple B polyOf hdeg candidates choiceFn
  calc
    Probability.eventProb (section10BalancedCorrelatedEvalReadOutsideEvent
        choice tuple B polyOf hdeg candidates)
        ≤ Probability.avg (fun choiceFn :
            Section10BalancedConditionalChoiceFn K F m choice tuple =>
            Probability.eventProb
              (section10BalancedConditionalEvalReadOutsideEvent choice tuple B polyOf hdeg
                candidates choiceFn)) := hcorr
    _ ≤ Probability.avg (fun choiceFn :
          Section10BalancedConditionalChoiceFn K F m choice tuple =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
            (K := K) (F := F) (m := m) B
            (section10BalancedProbabilisticOracle polyOf hdeg
              (fun view => (choiceFn view).1))
            candidates + ε) := Probability.avg_le_avg' hpoint
    _ = Probability.avg (fun choiceFn :
          Section10BalancedConditionalChoiceFn K F m choice tuple =>
          PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
            (K := K) (F := F) (m := m) B
            (section10BalancedProbabilisticOracle polyOf hdeg
              (fun view => (choiceFn view).1))
            candidates) + ε := by
          exact Probability.avg_add_const _ ε

/-- Pointwise balanced outside-transfer alignment.  An outside-list edge event
implies the inlined manifold accept-and-outside event for the same edge-carried
choice value `(i,c,t)`. -/
theorem section10Balanced_outsideEvent_imp_evalEvent
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (R : Section10ReadData F m k N (Section10BalancedEdge K F m N C scalars))
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hpointArg : ∀ e, R.pointArg e = section10BalancedEdgeRight choice tuple e)
    (hpointVal : ∀ e, R.pointVal e = B (section10BalancedEdgeRight choice tuple e))
    (hencoding : ∀ e : Section10BalancedEdge K F m N C scalars, R.satE e →
      MvPolynomial.eval
        (section10ParamPrepend (F := F) (section10BalancedEdgeLabel e).1.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10BalancedEdgeToManifoldNonzero choice tuple e)))
        (polyOf (section10BalancedEdgeLeft e)) =
        B (section10BalancedEdgeRight choice tuple e))
    (hcover : ∀ (e : Section10BalancedEdge K F m N C scalars)
        (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P →
        ∃ f ∈ messages, f (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P)
    (e : Section10BalancedEdge K F m N C scalars) :
    R.outsideEvent messages e →
      section10BalancedRandomOracleEvalReadOutsideEvent B polyOf hdeg candidates
        (section10BalancedEdgeToManifoldNonzero choice tuple e,
          section10BalancedEdgeChoice e) := by
  classical
  rintro ⟨hsat, houtside⟩
  have hquery := section10BalancedEdgeToManifoldNonzero_query choice tuple e
  have hleft :
      ((section10BalancedEdgeChoice e).tupleIndex,
        (section10BalancedEdgeChoice e).curveIndex,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.1,
        (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
          (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.2) =
        section10BalancedEdgeLeft e := by
    simpa using section10BalancedEdgeChoice_view_left choice tuple e
  unfold section10BalancedRandomOracleEvalReadOutsideEvent
  refine ⟨?_, ?_⟩
  · show MvPolynomial.eval
        (section10ParamPrepend (F := F) (section10BalancedEdgeChoice e).t.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10BalancedEdgeToManifoldNonzero choice tuple e)))
        (polyOf ((section10BalancedEdgeChoice e).tupleIndex,
          (section10BalancedEdgeChoice e).curveIndex,
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.1,
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroView
            (section10BalancedEdgeToManifoldNonzero choice tuple e)).2.2)) =
        B (PCP.MRLowDegree.ReedMuller.manifoldNonzeroQuery (K := K) (F := F) (m := m)
          (section10BalancedEdgeToManifoldNonzero choice tuple e))
    rw [hleft, hquery]
    exact hencoding e hsat
  · intro P hP
    rw [hquery]
    intro hagree
    obtain ⟨f, hf, hfval⟩ := hcover e P hP hagree
    have hne := houtside f hf
    rw [hpointArg e, hpointVal e] at hne
    exact hne (by rw [hfval, ← hagree])

/-- Probability-level deterministic half of the balanced outside transfer: the balanced edge
outside event is bounded by the correlated carried-choice inlined manifold event.  The
comparison of this correlated sampler with the independent uniform manifold sampler is
`section10Balanced_outsideEvent_le_conditionalOracleAvg_add`. -/
theorem section10Balanced_outsideEvent_le_correlatedEval
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F]
    {m k N C d' : ℕ} {scalars : Fin (k + 1) → F} {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (R : Section10ReadData F m k N (Section10BalancedEdge K F m N C scalars))
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hpointArg : ∀ e, R.pointArg e = section10BalancedEdgeRight choice tuple e)
    (hpointVal : ∀ e, R.pointVal e = B (section10BalancedEdgeRight choice tuple e))
    (hencoding : ∀ e : Section10BalancedEdge K F m N C scalars, R.satE e →
      MvPolynomial.eval
        (section10ParamPrepend (F := F) (section10BalancedEdgeLabel e).1.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10BalancedEdgeToManifoldNonzero choice tuple e)))
        (polyOf (section10BalancedEdgeLeft e)) =
        B (section10BalancedEdgeRight choice tuple e))
    (hcover : ∀ (e : Section10BalancedEdge K F m N C scalars)
        (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P →
        ∃ f ∈ messages, f (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P) :
    Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
        R.outsideEvent messages e) ≤
      Probability.eventProb (section10BalancedCorrelatedEvalReadOutsideEvent
        choice tuple B polyOf hdeg candidates) := by
  classical
  set equiv := section10BalancedEdgeChoiceAuxEquiv (K := K) (F := F) (m := m)
    (N := N) (C := C) scalars with hequiv
  have hstep1 :
      Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
          R.outsideEvent messages e) =
        Probability.eventProb (fun s :
            Section10BalancedOracleChoiceValue F scalars N C ×
              Section10BalancedOracleAux K F m =>
          R.outsideEvent messages (equiv.symm s)) :=
    Probability.eventProb_equiv equiv
      (fun e => R.outsideEvent messages e)
      (fun s => R.outsideEvent messages (equiv.symm s))
      (fun e => by simp only [Equiv.symm_apply_apply])
  have hstep2 :
      Probability.eventProb (fun s :
          Section10BalancedOracleChoiceValue F scalars N C ×
            Section10BalancedOracleAux K F m =>
          R.outsideEvent messages (equiv.symm s)) ≤
        Probability.eventProb (section10BalancedCorrelatedEvalReadOutsideEvent
          choice tuple B polyOf hdeg candidates) := by
    refine Probability.eventProb_mono ?_
    intro s hout
    let e : Section10BalancedEdge K F m N C scalars := equiv.symm s
    have himp :=
      section10Balanced_outsideEvent_imp_evalEvent choice tuple R messages B polyOf
        hdeg candidates hpointArg hpointVal hencoding hcover e hout
    have hs : equiv e = s := by
      exact Equiv.apply_symm_apply equiv s
    rw [← hs]
    change section10BalancedCorrelatedEvalReadOutsideEvent choice tuple B polyOf hdeg
      candidates (section10BalancedEdgeChoice e, section10BalancedEdgeAux e)
    unfold section10BalancedCorrelatedEvalReadOutsideEvent
    rw [section10BalancedSampleOf_edge_eq choice tuple e]
    exact himp
  rw [hstep1]
  exact hstep2

/-- Full balanced outside-transfer theorem.  The graph-level outside-list event
is first transported to the correlated carried balanced choice
(`section10Balanced_outsideEvent_le_correlatedEval`), then the Lemma 8.2 balanced-curve
conditional resampling (`section10Balanced_correlatedEval_le_conditionalOracleAvg_add`)
bounds it by the average outside-list acceptance of the view-only oracles, with additive
loss `ε`. -/
theorem section10Balanced_outsideEvent_le_conditionalOracleAvg_add
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq K]
    [DecidableEq F] [Algebra K F] [Fintype Fˣ]
    {m k N C d' : ℕ} [Nonempty (Fin N)] [Nonempty (Fin C)]
    {scalars : Fin (k + 1) → F} (hscalars : Function.Injective scalars) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (R : Section10ReadData F m k N (Section10BalancedEdge K F m N C scalars))
    (messages : List (Section10Right F m → F))
    (B : PCP.MRLowDegree.ReedMuller.ManifoldAmbient F m → F)
    (polyOf : Section10BalancedLeft K m N C → MvPolynomial (Fin 4) F)
    (hdeg : ∀ a, (polyOf a).totalDegree ≤ d')
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hpointArg : ∀ e, R.pointArg e = section10BalancedEdgeRight choice tuple e)
    (hpointVal : ∀ e, R.pointVal e = B (section10BalancedEdgeRight choice tuple e))
    (hencoding : ∀ e : Section10BalancedEdge K F m N C scalars, R.satE e →
      MvPolynomial.eval
        (section10ParamPrepend (F := F) (section10BalancedEdgeLabel e).1.1
          (PCP.MRLowDegree.ReedMuller.manifoldNonzeroParam
            (section10BalancedEdgeToManifoldNonzero choice tuple e)))
        (polyOf (section10BalancedEdgeLeft e)) =
        B (section10BalancedEdgeRight choice tuple e))
    (hcover : ∀ (e : Section10BalancedEdge K F m N C scalars)
        (P : MvPolynomial (Fin m) F),
      P ∈ candidates →
        B (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P →
        ∃ f ∈ messages, f (section10BalancedEdgeRight choice tuple e) =
          MvPolynomial.eval (section10BalancedEdgeRight choice tuple e) P) :
    Probability.eventProb (fun e : Section10BalancedEdge K F m N C scalars =>
        R.outsideEvent messages e) ≤
      Probability.avg (fun choiceFn : Section10BalancedConditionalChoiceFn K F m choice tuple =>
        PCP.MRLowDegree.ReedMuller.manifoldNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B
          (section10BalancedProbabilisticOracle polyOf hdeg
            (fun view => (choiceFn view).1))
          candidates) + ε := by
  classical
  exact
    (section10Balanced_outsideEvent_le_correlatedEval choice tuple R messages B polyOf
      hdeg candidates hpointArg hpointVal hencoding hcover).trans
      (section10Balanced_correlatedEval_le_conditionalOracleAvg_add hscalars choice tuple B
        polyOf hdeg candidates)

/-- The balanced Construction-2 target reader: the per-tuple `LeftTargetReaderLDRC` of
Lemma 8.2 over the balanced-curve graph `section10BalancedLeftComposableGraph`, with source
`section10SourceDomain`, left alphabet `section10SigmaA` and right alphabet `section10Target`;
its list-decoding clause comes from Theorem 18 over the subfield pair `K ⊆ F`, with the
numerical hypotheses in `ldData`. -/
noncomputable def section10BalancedLeftTargetReader
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C : ℕ} [Nonempty (Fin N)] (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source : ReedMullerDomainProfile)
    (hdeltaMin_pos : 0 < rmLeftReaderDeltaMin source (Fintype.card K) k)
    (hdeltaMin_lt_one : rmLeftReaderDeltaMin source (Fintype.card K) k < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (tuple : Fin N → Fin k → Fin m → F)
    (ldData : Section10BalancedListDecodingData (K := K) (F := F)
      (m := m) (k := k) d d' hkdd' scalars hscalars source soundnessConstant ε) :
    LeftTargetReaderLDRC
      (section10SourceDomain m d d'
        (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'))
      (section10Target (F := F)) k N tuple where
  SigmaA := section10SigmaA (F := F) k d d' hkdd'
  evalGraph := section10BalancedLeftComposableGraph (K := K) (F := F)
    d d' hkdd' scalars hC_pos choice tuple
  quality :=
    { deltaMin := rmLeftReaderDeltaMin source (Fintype.card K) k
      listMax := section10TwoOverDeltaListBoundProfile
      deltaMin_pos := hdeltaMin_pos
      deltaMin_lt_one := hdeltaMin_lt_one }
  soundnessConstant := soundnessConstant
  soundnessConstant_pos := hsoundnessConstant_pos
  encoding := by
    classical
    intro f
    obtain ⟨P, hPdeg, hPeq⟩ := f.2
    refine ⟨fun a =>
        ⟨fun x : Fin 4 → F =>
            MvPolynomial.eval x
              (section10ManifoldRestrictionPoly scalars tuple
                (section10BalancedLeftAsSection10Left choice tuple a) P),
          ⟨section10ManifoldRestrictionPoly scalars tuple
              (section10BalancedLeftAsSection10Left choice tuple a) P,
            le_trans
              (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple
                (section10BalancedLeftAsSection10Left choice tuple a) P)
              (by
                calc P.totalDegree * (k + 1) ≤ d * (k + 1) := by
                      exact Nat.mul_le_mul_right _ hPdeg
                  _ = (k + 1) * d := by ring),
            rfl⟩⟩,
      fun b => fieldValueDecoded (f.1 b), ?_⟩
    intro e
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · simp only [section10BalancedLeftComposableGraph, section10BalancedComposableGraph,
        section10Proj, section10BalancedEdgeLeft, section10BalancedEdgeRight,
        section10BalancedEdgeLabel, FunctionDomain.encodedToDecoded, fieldValueDecoded]
      rw [section10ManifoldRestrictionPoly_eval_labelPoint, hPeq]
      rfl
    · intro j
      simp only [section10BalancedLeftComposableGraph, section10BalancedComposableGraph,
        section10Eval, section10BalancedEdgeLeft, section10BalancedTupleIndex,
        FunctionDomain.encodedToDecoded]
      rw [section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars, hPeq]
      rfl
  listDecoding := by
    classical
    intro CB δ hδ_min hδ_lt
    have hδ_pos : 0 < δ := lt_of_lt_of_le hdeltaMin_pos hδ_min
    have : Nonempty (Fin C) := ⟨⟨0, hC_pos⟩⟩
    have hdd0 : d ≤ d' :=
      le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd'
    have hKleF : Fintype.card K ≤ Fintype.card F :=
      Fintype.card_le_of_injective (algebraMap K F) (algebraMap K F).injective
    have hKleSource : Fintype.card K ≤ source.fieldCard := by
      rw [ldData.hsource_fieldCard]
      exact hKleF
    have hδ_point_min : rmLeftPointReaderDeltaMin source k ≤ δ :=
      (rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin source (Fintype.card K) k
        Fintype.card_pos hKleSource).trans hδ_min
    have hFbig : 281474976710656 ≤ Fintype.card F :=
      le_trans ldData.hK hKleF
    have :
        ∀ view : PCP.MRLowDegree.ReedMuller.ManifoldLDTView K F m,
          Nonempty (Section10BalancedViewFiberChoice choice tuple view.1) :=
      fun view => section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1
    have : Nonempty (Section10BalancedConditionalChoiceFn K F m choice tuple) :=
      ⟨fun view => Classical.choice
        (section10BalancedViewFiberChoice_nonempty hscalars choice tuple view.1)⟩
    exact
      section10_balancedListDecodingClause_of_theorem18
        (K := K) (F := F) (m := m) d d' hdd0
        (Section10BalancedEdge K F m N C scalars)
        (Section10BalancedLeft K m N C →
          (section10SigmaA (F := F) k d d' hkdd').Decoded)
        (Section10BalancedRight F m → (section10Target (F := F)).Decoded)
        (section10BalancedEdgeBadPred d d' hkdd' scalars hC_pos choice tuple)
        (section10BalancedOutsidePred d d' hkdd' scalars hC_pos choice tuple)
        (section10BalancedMismatchPred d d' hkdd' scalars hC_pos choice tuple)
        (rmLeftReaderDeltaMin source (Fintype.card K) k) soundnessConstant
        ldData.mismatchConstant ldData.balanceConstant ε CB
        (section10BalancedWordOf (F := F) CB)
        (Section10BalancedConditionalChoiceFn K F m choice tuple)
        (fun CA choiceFn =>
          section10BalancedProbabilisticOracle
            (section10BalancedPolyOf d d' hkdd' CA)
            (section10BalancedPolyOf_totalDegree_le d d' hkdd' CA)
            (fun view => (choiceFn view).1))
        ldData.hm3 ldData.hd0 ldData.hK ldData.hFreg
        ldData.hPatchedStable hδ_pos hδ_lt (ldData.hδ_dominates δ)
        ldData.hfield
        (fun candidates hdeg CA =>
          section10Balanced_outsideEvent_le_conditionalOracleAvg_add hscalars choice tuple
            (section10BalancedReadDataOf d d' hkdd' scalars hC_pos choice tuple CA CB)
            (section10BalancedCandidateMessageFunctions d d' hkdd' candidates hdeg)
            (section10BalancedWordOf (F := F) CB)
            (section10BalancedPolyOf d d' hkdd' CA)
            (section10BalancedPolyOf_totalDegree_le d d' hkdd' CA)
            candidates
            (fun _e => rfl)
            (fun _e => rfl)
            (fun e hsat =>
              section10Balanced_encoding_of_satisfies d d' hkdd' scalars hC_pos choice
                tuple CA CB e hsat)
            (fun _e P hP _hagree => by
              refine ⟨fun x => MvPolynomial.eval x P, ?_, rfl⟩
              rw [section10BalancedCandidateMessageFunctions,
                section10BalancedCandidateMessages, reedMullerCandidateMessages]
              refine List.mem_map.mpr ⟨reedMullerDecodedEval hdd0 P (hdeg P hP), ?_, rfl⟩
              rw [List.mem_map]
              exact ⟨⟨P, hP⟩, by simp, rfl⟩))
        (fun candidates hdeg CA hcard_le =>
          section10Balanced_mismatchBound_discharged d d' hkdd' scalars hscalars hC_pos
            choice tuple source ldData.hsource_fieldCard ldData.hsource_decodingDegree
            hδ_point_min hδ_pos hFbig ldData.hmismatchConstant CB candidates hdeg CA
            hcard_le)
        (fun candidates hdeg CA e =>
          section10Balanced_coverBad_pred d d' hkdd' scalars hC_pos choice tuple CB
            _ CA e)
        ldData.hbalance_absorb ldData.hsound hδ_min hδ_lt

/-- The balanced Construction-2 max-degree RM-LR algorithm: the per-tuple readers
`section10BalancedLeftTargetReader` packaged as one
`MaxDegreeRMLeftReaderConstructionAlgorithm` (Lemma 8.2). -/
noncomputable def section10BalancedRMLRAlgorithm
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C : ℕ} [Nonempty (Fin N)] (d d' : ℕ) (hkdd' : (k + 1) * d ≤ d')
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (source target : ReedMullerDomainProfile)
    (hdeltaMin_pos : 0 < rmLeftReaderDeltaMin source (Fintype.card K) k)
    (hdeltaMin_lt_one : rmLeftReaderDeltaMin source (Fintype.card K) k < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (hC_pos : 0 < C) {ε : ℝ}
    (choice : Section10BalancedCurveChoice F m k N C scalars ε)
    (ldData : Section10BalancedListDecodingData (K := K) (F := F)
      (m := m) (k := k) d d' hkdd' scalars hscalars source soundnessConstant ε) :
    MaxDegreeRMLeftReaderConstructionAlgorithm := by
  classical
  exact
    { sourceDomain :=
        section10SourceDomain m d d'
          (le_trans (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) hkdd')
      targetDomain := section10Target (F := F)
      source := source
      target := target
      tupleArity := k
      tupleCount := N
      params := section10BalancedRMLRParams K F m N C d scalars hscalars
      quality :=
        { deltaMin := rmLeftReaderDeltaMin source (Fintype.card K) k
          listMax := section10TwoOverDeltaListBoundProfile
          deltaMin_pos := hdeltaMin_pos
          deltaMin_lt_one := hdeltaMin_lt_one }
      soundnessConstant := soundnessConstant
      soundnessConstant_pos := hsoundnessConstant_pos
      instanceOf := fun tuple =>
        section10BalancedLeftTargetReader d d' hkdd' scalars hscalars source
          hdeltaMin_pos hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos
          hC_pos choice tuple ldData
      leftUniform :=
        { A := Section10BalancedLeft K m N C
          B := Section10BalancedRight F m
          Omega := Section10BalancedLabel F
          fintypeA := inferInstance
          fintypeB := inferInstance
          fintypeOmega := inferInstance
          decEqA := inferInstance
          decEqB := inferInstance
          decEqOmega := inferInstance
          aEquiv := fun _ => Equiv.refl _
          bEquiv := fun _ => Equiv.refl _
          labelEquiv := fun _ => Equiv.refl _
          proj := fun _ _ (σ : (section10SigmaA (F := F) k d d' hkdd').Decoded)
              (ξ : Section10BalancedLabel F) =>
            fieldValueDecoded (section10Proj (F := F) σ.1 ξ)
          proj_uniform := by
            intro tuple a σ ξ
            rfl }
      sigmaAFixed := section10SigmaA (F := F) k d d' hkdd'
      output_sigmaA_eq := by
        intro tuple
        dsimp [section10BalancedLeftTargetReader]
      output_sat_trivial := by
        intro tuple a σ
        dsimp [section10BalancedLeftTargetReader, section10BalancedLeftComposableGraph,
          section10BalancedComposableGraph]
      leftEvalPoints := by
        intro tuple a j
        dsimp [section10BalancedLeftTargetReader]
        exact section10TupleNodePoint (F := F) scalars j
      leftEvalValueEquiv := by
        intro tuple
        dsimp [section10BalancedLeftTargetReader, section10SourceDomain]
        exact Equiv.refl F
      eval_leftEvalPoints := by
        intro tuple a σ j
        rfl
      leftProjPoints := by
        intro tuple a ξ
        dsimp [section10BalancedLeftTargetReader, section10BalancedLeftComposableGraph,
          section10BalancedComposableGraph]
        exact section10LabelPoint (F := F) ξ
      leftProjEncode := fun _ (v : F) => fieldValueDecoded v
      proj_leftProjValue := by
        intro tuple a σ ξ
        rfl
      rightDegreeProfile := fun tuple b =>
        section10BalancedRightDegreeProfile K choice
          (tuple : Fin N → Fin k → Fin m → F) b
      rightDegreeProfile_le := by
        intro tuple b
        exact section10BalancedRightDegreeProfile_le_of_graphSize_le
          (K := K) choice (tuple : Fin N → Fin k → Fin m → F) b le_rfl
      output_quality_eq := fun _ => rfl
      output_size_le := fun _ => le_rfl
      output_leftDegree_eq := by
        intro tuple a
        show ComposableConstraintGraph.leftDegreeAt _ a = _
        unfold ComposableConstraintGraph.leftDegreeAt section10BalancedRMLRParams
        exact section10Balanced_leftDegree_card (K := K) (F := F)
          (m := m) (N := N) (C := C) scalars a
      output_rightDegree_profile := by
        intro tuple b
        unfold ComposableConstraintGraph.rightDegreeAt
        rfl
      output_soundnessConstant_le := fun _ => le_rfl }

/-- The uniform edge structure of `section10BalancedRMLRAlgorithm`: the edge type is the
tuple-independent `Section10BalancedEdge`, and every per-tuple edge equivalence is
`Equiv.refl`. -/
noncomputable def section10BalancedRMLRAlgorithm_edgeUniform
    {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F] [DecidableEq F]
    [Algebra K F] [Fintype Fˣ]
    {m k N C : ℕ} [Nonempty (Fin N)] {d d' : ℕ} {hkdd' : (k + 1) * d ≤ d'}
    {scalars : Fin (k + 1) → F} {hscalars : Function.Injective scalars}
    {source target : ReedMullerDomainProfile}
    {hdeltaMin_pos : 0 < rmLeftReaderDeltaMin source (Fintype.card K) k}
    {hdeltaMin_lt_one : rmLeftReaderDeltaMin source (Fintype.card K) k < 1}
    {soundnessConstant : ℝ} {hsoundnessConstant_pos : 0 < soundnessConstant}
    {hC_pos : 0 < C}
    {ε : ℝ} {choice : Section10BalancedCurveChoice F m k N C scalars ε}
    {ldData : Section10BalancedListDecodingData (K := K) (F := F)
      (m := m) (k := k) d d' hkdd' scalars hscalars source soundnessConstant ε} :
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure
      (section10BalancedRMLRAlgorithm d d' hkdd' scalars hscalars source target
        hdeltaMin_pos hdeltaMin_lt_one soundnessConstant hsoundnessConstant_pos hC_pos choice
        ldData) := by
  classical
  exact
    { Edge := Section10BalancedEdge K F m N C scalars
      fintypeEdge := inferInstance
      decEqEdge := inferInstance
      edgeEquiv := by
        intro tuple
        dsimp [section10BalancedRMLRAlgorithm, section10BalancedLeftTargetReader,
          section10BalancedLeftComposableGraph, section10BalancedComposableGraph]
        exact Equiv.refl _ }

/-! ### The §10 Lemma 8.2 output

`section10_lemma82Output` packages the §10 algorithm, forgotten to a left target reader at
the RM-LR threshold, into `Lemma82RMLRConstructionOutput`.  The per-tuple reader is the §10
RM-LPR reader (`section10RMLPRAlgorithm`) with the point-evaluation read dropped
(`toLeftReader`).  The list-decoding soundness is the same §10 Theorem 18 clause, applied at
the larger threshold `rmLeftReaderDeltaMin ≥ rmLeftPointReaderDeltaMin` (a weaker
precondition).  The size and right-degree bounds gain the subfield-sampler factor `|K|^{2m}`
and the `+|F|^m` anchor, both absorbed by the §10 bounds via
`section10_subfieldFactor_absorb`. -/

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- **Lemma 8.2 output** (§10, subfield-sampler RM-LR).  Given the subfield `K` with
`|K| = input.subfieldCard ≤ |F|`, the concrete field realization (`hcard`, `hsourceDomain`),
injective curve scalars, a positive soundness constant, and the per-tuple
`Section10ListDecodingData` family `ldData`, this assembles `Lemma82RMLRConstructionOutput`
from `section10RMLPRAlgorithm` forgotten to a left reader (`toLeftReader`) at the threshold
`rmLeftReaderDeltaMin`. -/
def section10_lemma82Output
    (input : Lemma82RMLRConstructionInput)
    {K : Type} [Field K] [Fintype K]
    (hsubcard : Fintype.card K = input.subfieldCard)
    (hcard : Fintype.card F = input.source.fieldCard)
    (hsourceDomain :
      input.sourceDomain =
        reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
          input.source.decodingDegree input.source.encodingDegree_le_decodingDegree)
    (hsub_le : input.subfieldCard ≤ input.source.fieldCard)
    (scalars : Fin (input.tupleArity + 1) → F)
    (hscalars : Function.Injective scalars)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (tupleCount_pos : 0 < input.tupleCount)
    (ldData : ∀ tuple : Fin input.tupleCount → Fin input.tupleArity →
        (Fin input.source.dimension → F),
      Section10ListDecodingData
        (m := input.source.dimension) (k := input.tupleArity) (N := input.tupleCount)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars hscalars tuple input.source
        soundnessConstant) :
    Lemma82RMLRConstructionOutput input := by
  classical
  have : Nonempty (Fin input.tupleCount) := ⟨⟨0, tupleCount_pos⟩⟩
  have : Nonempty (Section10Right F input.source.dimension) :=
    ⟨fun _ => (0 : F)⟩
  have hkdd' : (input.tupleArity + 1) * input.source.encodingDegree ≤
      input.source.decodingDegree := input.decodingDegree_condition
  have hdimpos : 0 < input.source.dimension := by
    have := input.dimension_gt_four; omega
  have hsub_pos : 0 < input.subfieldCard := by
    have := input.one_lt_subfieldCard; omega
  have hdeltaMin_pos : 0 < rmLeftPointReaderDeltaMin input.source input.tupleArity :=
    rmLeftPointReaderDeltaMin_pos input.source input.tupleArity hdimpos
  -- The §10 internal threshold `rmLeftPointReaderDeltaMin` is `< 1` since it is
  -- dominated by the displayed (larger) RM-LR threshold `rmLeftReaderDeltaMin < 1`.
  have hpoint_lt : rmLeftPointReaderDeltaMin input.source input.tupleArity < 1 :=
    lt_of_le_of_lt
      (rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin input.source input.subfieldCard
        input.tupleArity hsub_pos hsub_le)
      input.deltaMin_lt_one
  -- The §10 RM-LPR algorithm (point reader).
  let pointAlg :=
    section10RMLPRAlgorithm
      (m := input.source.dimension) (k := input.tupleArity) (N := input.tupleCount)
      input.source.encodingDegree input.source.decodingDegree hkdd'
      scalars hscalars input.source (section10TargetProfile82 input)
      hcard.symm rfl hdeltaMin_pos hpoint_lt
      soundnessConstant (le_of_lt hsoundnessConstant_pos) hsoundnessConstant_pos
      ldData
  -- The relaxed (larger) threshold quality with `δ_min = rmLeftReaderDeltaMin`.
  let Q : LDRCQuality :=
    section10Quality82 input.source input.subfieldCard input.tupleArity
      hsub_pos hsub_le hdimpos input.deltaMin_lt_one
  have hdom : pointAlg.quality.deltaMin ≤ Q.deltaMin :=
    rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin input.source input.subfieldCard
      input.tupleArity hsub_pos hsub_le
  -- The forgetful RM-LR algorithm at the displayed threshold.
  let algorithm := pointAlg.toLeftReader hsoundnessConstant_pos Q rfl hdom
  have hKcard : 1 < Fintype.card K := by rw [hsubcard]; exact input.one_lt_subfieldCard
  have hKrpow : (1 : ℝ) ≤
      Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) := by
    have := one_le_subfieldCard_rpow (K := K) hKcard input.source.dimension
    rwa [hsubcard] at this
  refine
    { algorithm := algorithm
      sourceDomain_eq := ?_
      source_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      target_fieldCard_eq := rfl
      target_dimension_eq := rfl
      target_encodingDegree_eq := rfl
      target_decodingDegree_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun _ => rfl
      size_bound := ?_
      block_bound := ?_
      degLeft_bound := ?_
      degRight_bound := ?_ }
  · show section10SourceDomain (F := F) input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree =
      input.sourceDomain
    rw [hsourceDomain]
  · -- size: §10 `C·N·|F|^{c·m}` absorbs into `C·(N+|F|^m)·|F|^{c·m}·|K|^{2m}`.
    obtain ⟨C, c, hC, hc, hbound⟩ :=
      section10RMLPRAlgorithm_size_bound (F := F) (m := input.source.dimension)
        (k := input.tupleArity) (N := input.tupleCount) (scalars := scalars)
    refine ⟨C, c * (input.source.dimension : ℝ), hC, by positivity, ?_⟩
    -- `algorithm.params.size = pointAlg.params.size` (defeq); rewrite `|F|` and absorb.
    have hsize : ((algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ)) := by
      rw [← hcard]; exact hbound
    exact section10_subfieldFactor_absorb hC (by positivity)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      hKrpow hsize
  · -- block: identical §10 bound.
    obtain ⟨C, p, hC, hp, hbound⟩ :=
      section10RMLPRAlgorithm_block_bound (k := input.tupleArity)
        input.source input.source.encodingDegree rfl
    exact ⟨C, p, hC, hp, hbound⟩
  · -- degLeft: identical §10 bound; rewrite `|F|`.
    obtain ⟨C, c, hC, hc, hbound⟩ :=
      section10RMLPRAlgorithm_degLeft_bound (F := F)
        (k := input.tupleArity) (scalars := scalars) hscalars
    refine ⟨C, c, hC, hc, ?_⟩
    rw [hcard] at hbound
    exact hbound
  · -- degRight: §10 `C·N·|F|^{c·m}` absorbs into `C·(N+|F|^m)·|F|^{c·m}·|K|^{2m}`.
    obtain ⟨C, c, hC, hc, hbound⟩ :=
      section10RMLPRAlgorithm_degRight_bound (F := F) (m := input.source.dimension)
        (k := input.tupleArity) (N := input.tupleCount) (scalars := scalars) hscalars
    refine ⟨C, c * (input.source.dimension : ℝ), hC, by positivity, ?_⟩
    have hdeg : ((algorithm.params.degRight : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.fieldCard : ℝ) (c * (input.source.dimension : ℝ)) := by
      rw [← hcard]; exact hbound
    exact section10_subfieldFactor_absorb hC (by positivity)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      hKrpow hdeg

/--
Lemma 8.2 from the balanced-curve Construction 2, as a max-degree output.

The left side is `[N] × [|F|^m] × K^m × K^m`, right vertices are `F^m`, edges are the balanced
Construction-2 carrier, and right degrees are recorded as a tuple-dependent profile bounded
by the graph size.  The result comes with the tuple-uniform edge carrier used by the
max-degree Lemma 8.4 and the §13 right-degree reduction.
-/
def section10_lemma82BalancedMaxDegreeOutput
    (input : Lemma82RMLRConstructionInput)
    {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    [DecidableEq F] [Fintype Fˣ]
    (hsubcard : Fintype.card K = input.subfieldCard)
    (hcard : Fintype.card F = input.source.fieldCard)
    (hsourceDomain :
      input.sourceDomain =
        reedMullerFunctionDomain F input.source.dimension input.source.encodingDegree
          input.source.decodingDegree input.source.encodingDegree_le_decodingDegree)
    (scalars : Fin (input.tupleArity + 1) → F)
    (hscalars : Function.Injective scalars)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (tupleCount_pos : 0 < input.tupleCount)
    {C : ℕ} (hC_pos : 0 < C)
    (hNC : input.tupleCount * C ≤
      input.tupleCount + Fintype.card F ^ (input.source.dimension + 2))
    {ε : ℝ}
    (ldData : Section10BalancedListDecodingData (K := K) (F := F)
        (m := input.source.dimension) (k := input.tupleArity)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars hscalars input.source soundnessConstant ε)
    (choice : Section10BalancedCurveChoice F input.source.dimension input.tupleArity
      input.tupleCount C scalars ε) :
    Σ out : Lemma82MaxDegreeRMLRConstructionOutput input,
      MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure out.algorithm := by
  classical
  have : Nonempty (Fin input.tupleCount) := ⟨⟨0, tupleCount_pos⟩⟩
  have hkdd' : (input.tupleArity + 1) * input.source.encodingDegree ≤
      input.source.decodingDegree := input.decodingDegree_condition
  have hdimpos : 0 < input.source.dimension := by
    have := input.dimension_gt_four
    omega
  have hsub_pos_nat : 0 < input.subfieldCard := by
    have := input.one_lt_subfieldCard
    omega
  have hsub_le : input.subfieldCard ≤ input.source.fieldCard := by
    have hinj : Fintype.card K ≤ Fintype.card F :=
      Fintype.card_le_of_injective (algebraMap K F) (algebraMap K F).injective
    rwa [hsubcard, hcard] at hinj
  have hdeltaMin_pos :
      0 < rmLeftReaderDeltaMin input.source (Fintype.card K) input.tupleArity := by
    rw [hsubcard]
    exact (section10Quality82 input.source input.subfieldCard input.tupleArity
      hsub_pos_nat hsub_le hdimpos input.deltaMin_lt_one).deltaMin_pos
  have hdeltaMin_lt :
      rmLeftReaderDeltaMin input.source (Fintype.card K) input.tupleArity < 1 := by
    rw [hsubcard]
    exact input.deltaMin_lt_one
  let algorithm :=
    section10BalancedRMLRAlgorithm
      (K := K) (F := F) (m := input.source.dimension) (k := input.tupleArity)
      (N := input.tupleCount) (C := C)
      input.source.encodingDegree input.source.decodingDegree hkdd'
      scalars hscalars input.source (section10TargetProfile82 input)
      hdeltaMin_pos hdeltaMin_lt soundnessConstant hsoundnessConstant_pos hC_pos choice
      ldData
  refine ⟨
    { algorithm := algorithm
      sourceDomain_eq := ?_
      source_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      target_fieldCard_eq := rfl
      target_dimension_eq := rfl
      target_encodingDegree_eq := rfl
      target_decodingDegree_eq := rfl
      deltaMin_eq := ?_
      listMax_eq := fun _ => rfl
      size_bound := ?_
      size_bound_cap := ?_
      block_bound := ?_
      degLeft_bound := ?_
      degRight_bound := ?_ },
    ?edgeUniform⟩
  · show section10SourceDomain (F := F) input.source.dimension input.source.encodingDegree
        input.source.decodingDegree input.source.encodingDegree_le_decodingDegree =
      input.sourceDomain
    rw [hsourceDomain]
  · dsimp [algorithm, section10BalancedRMLRAlgorithm]
    rw [hsubcard]
  ·
    obtain ⟨A, c, hA, hc, hbound⟩ :=
      section10BalancedGraphSize_genC_bound (K := K) (F := F)
        (m := input.source.dimension) (N := input.tupleCount)
        (k := input.tupleArity) (C := C) (scalars := scalars) hNC
    refine ⟨A, c, hA, hc, ?_⟩
    dsimp [algorithm, section10BalancedRMLRAlgorithm, section10BalancedRMLRParams]
    rw [← hcard, ← hsubcard]
    exact hbound
  ·
    obtain ⟨A, c, hA, hc, hccap, hAbd, hbound⟩ :=
      section10BalancedGraphSize_genC_bound_capped (K := K) (F := F)
        (m := input.source.dimension) (N := input.tupleCount)
        (k := input.tupleArity) (C := C) (scalars := scalars) hNC
    refine ⟨A, c, hA, hc, hccap, hAbd, ?_⟩
    dsimp [algorithm, section10BalancedRMLRAlgorithm, section10BalancedRMLRParams]
    rw [← hcard, ← hsubcard]
    exact hbound
  ·
    obtain ⟨C, p, hC, hp, hbound⟩ :=
      section10RMLPRAlgorithm_block_bound (k := input.tupleArity)
        input.source input.source.encodingDegree rfl
    refine ⟨C, p, hC, hp, ?_⟩
    dsimp [algorithm, section10BalancedRMLRAlgorithm, section10BalancedRMLRParams]
    exact hbound
  ·
    obtain ⟨C, c, hC, hc, hbound⟩ :=
      section10BalancedLeftDegree_bound (F := F) scalars
    refine ⟨C, c, hC, hc, ?_⟩
    dsimp [algorithm, section10BalancedRMLRAlgorithm, section10BalancedRMLRParams]
    rw [← hcard]
    exact hbound
  ·
    obtain ⟨A, c, hA, hc, hbound⟩ :=
      section10BalancedGraphSize_genC_bound (K := K) (F := F)
        (m := input.source.dimension) (N := input.tupleCount)
        (k := input.tupleArity) (C := C) (scalars := scalars) hNC
    refine ⟨A, c, hA, hc, ?_⟩
    dsimp [algorithm, section10BalancedRMLRAlgorithm, section10BalancedRMLRParams]
    rw [← hcard, ← hsubcard]
    exact hbound
  ·
    exact section10BalancedRMLRAlgorithm_edgeUniform
      (K := K) (F := F) (m := input.source.dimension) (k := input.tupleArity)
      (N := input.tupleCount) (C := C)
      (d := input.source.encodingDegree) (d' := input.source.decodingDegree)
      (hkdd' := hkdd') (scalars := scalars) (hscalars := hscalars)
      (source := input.source) (target := section10TargetProfile82 input)
      (hdeltaMin_pos := hdeltaMin_pos) (hdeltaMin_lt_one := hdeltaMin_lt)
      (soundnessConstant := soundnessConstant)
      (hsoundnessConstant_pos := hsoundnessConstant_pos) (hC_pos := hC_pos)
      (choice := choice) (ldData := ldData)

end

end
end PCP.MRTwoQuery
