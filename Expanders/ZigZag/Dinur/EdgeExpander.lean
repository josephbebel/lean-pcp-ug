import Expanders.ZigZag.Basic
import PCP.Dinur.Cheeger.Converse

/-!
# From RVW spectral expanders to Dinur edge expanders

This module converts a Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the zig-zag graph product,
and new constant-degree expanders") rotation-map expander (`Expanders.ZigZag.Basic`, with small
`lambda2 < 1`) into the **edge expansion** that the gap-amplification preprocessing of Dinur ("The
PCP theorem by gap amplification", J. ACM 2007) needs (`edgeExpansion`, `EdgeExpanderSupply` in
`PCP.Dinur.Spectral.ExpanderFamily`).

## Outline

1. **`toConstraintGraph`.**  A `RotationGraph V D` is turned into a
  `ConstraintGraph V Unit` by emitting, for each dart `(v, i)`, the directed
  endpoint edge `v → (rot (v,i)).1` with a trivial (always-true / empty)
  constraint.  The underlying multigraph is exactly the RVW multigraph.  We prove
  it is `2D`-regular in Dinur's `adjCount` (symmetrised) count: each of the
  `D` darts out of `i` contributes `1` to `∑_j count(i,j)`, and, by involutivity,
  each of the `D` darts *into* `i` contributes `1` to `∑_j count(j,i)`, so
  `∑_j adjCount i j = 2D`.

2. **The two spectral frameworks coincide.**  RVW's `normalizedOp G` is
  the `(1/D)`-normalised *oriented* adjacency operator; because the rotation map
  is an involution the oriented adjacency is already symmetric, so Dinur's
  symmetrised `adjCountMatrix` equals `2D · (oriented adjacency)`.  Hence
  `adjCount i j = 2 · (#darts i→j) = 2D · ⟪e_i, M e_j⟫` and the Dinur Rayleigh
  form `⟪x, A x⟫` equals `2D · ⟪x, M x⟫` (`quadForm_adjCountMatrix_eq`).

3. **The edge-expansion bound.**  Combining step 2 with Dinur's *easy*
  Cheeger inequality `gap_le_two_edgeExpansion`
  (`d − μ₂ ≤ 2·edgeExpansion`, with `d = 2D`) yields, once `μ₂ ≤ 2D·λ`, the bound
  `edgeExpansion ≥ (1 − λ)·D > 0` whenever `λ < 1`.

The conversion `edgeExpansion_ge_of_lambda2_lt_one` takes two spectral hypotheses: the
all-ones top eigenvector `htop` and the eigenvalue correspondence `μ₂ ≤ 2D·λ` (which Dinur
signed eigenvalue is RVW's `λ`).  They are proved in `Expanders.ZigZag.Dinur.SignedEigenvalue`,
`Expanders.ZigZag.Dinur.PerronTop` and `Expanders.ZigZag.Dinur.PerronSign`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-! ## The constraint graph of a rotation graph -/

/-- The labelled edge produced by the dart `p = (v, i)`: the directed endpoint
edge `v → (rot p).1` carrying the trivial (empty) constraint.  Only the endpoints
matter for edge expansion. -/
def dartEdge (G : RotationGraph V D) (p : V × Fin D) : ConstraintEdge V Unit :=
  ⟨p.1, (G.rot p).1, ∅⟩

/-- The constraint graph underlying a rotation graph: one directed
edge per dart `(v, i)`, namely `v → (rot (v,i)).1`, with a trivial constraint.
The underlying multigraph is exactly the RVW `D`-regular multigraph. -/
def toConstraintGraph (G : RotationGraph V D) : ConstraintGraph V Unit :=
  ⟨(Finset.univ : Finset (V × Fin D)).val.map (dartEdge G)⟩

/-- The underlying endpoint-pair multiset of `toConstraintGraph G` is the image of
the dart set under `p ↦ (p.1, (rot p).1)`. -/
theorem underlyingMultiset_toConstraintGraph (G : RotationGraph V D) :
    underlyingMultiset (toConstraintGraph G) =
      (Finset.univ : Finset (V × Fin D)).val.map (fun p => (p.1, (G.rot p).1)) := by
  unfold underlyingMultiset toConstraintGraph dartEdge
  rw [Multiset.map_map]
  rfl

/-- The count of an endpoint pair `(a, b)` in the underlying multiset equals the
number of darts `p` mapped to it: `card {p : (a, b) = (p.1, (rot p).1)}`. -/
theorem count_underlying_eq (G : RotationGraph V D) (a b : V) :
    Multiset.count (a, b) (underlyingMultiset (toConstraintGraph G)) =
      (Finset.univ.filter
        (fun p : V × Fin D => (a, b) = (p.1, (G.rot p).1))).card := by
  rw [underlyingMultiset_toConstraintGraph, Multiset.count_map]
  rfl

/-- For a fixed dart `p`, exactly one head `j` makes `(i, j) = (p.1, (rot p).1)`
true, and only when `p.1 = i`: the indicator collapses to `[p.1 = i]`. -/
theorem sum_out_indicator (G : RotationGraph V D) (i : V) (p : V × Fin D) :
    (∑ j : V, if (i, j) = (p.1, (G.rot p).1) then (1 : ℕ) else 0) =
      if p.1 = i then 1 else 0 := by
  by_cases hp : p.1 = i
  · subst hp
    rw [Finset.sum_eq_single (G.rot p).1]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      simp only [Prod.mk.injEq, not_and]
      intro _ h; exact hj h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hp, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right]
    simp only [Prod.mk.injEq, not_and]
    intro h; exact absurd h.symm hp

/-- For a fixed dart `p`, exactly one tail `j` makes `(j, i) = (p.1, (rot p).1)`
true, and only when `(rot p).1 = i`: the indicator collapses to `[(rot p).1 = i]`. -/
theorem sum_in_indicator (G : RotationGraph V D) (i : V) (p : V × Fin D) :
    (∑ j : V, if (j, i) = (p.1, (G.rot p).1) then (1 : ℕ) else 0) =
      if (G.rot p).1 = i then 1 else 0 := by
  by_cases hp : (G.rot p).1 = i
  · rw [ite_eq_left hp]
    rw [Finset.sum_eq_single p.1]
    · rw [ite_eq_left]; rw [Prod.mk.injEq]; exact ⟨rfl, hp.symm⟩
    · intro j _ hj
      rw [ite_eq_right]
      simp only [Prod.mk.injEq, not_and]
      intro h; exact absurd h hj
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hp, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right]
    simp only [Prod.mk.injEq, not_and]
    intro _ h; exact absurd h.symm hp

/-- **Outgoing-degree count.**  Summing `count (i, j)` over all heads `j` counts
every dart leaving `i`, of which there are exactly `D`. -/
theorem sum_count_out (G : RotationGraph V D) (i : V) :
    (∑ j : V, Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G))) = D := by
  simp_rw [count_underlying_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [sum_out_indicator]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    mul_one]
  -- count of darts with first coordinate `i` is `D`
  have hfilt : (Finset.univ.filter (fun p : V × Fin D => p.1 = i))
      = ({i} ×ˢ (Finset.univ : Finset (Fin D))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [hfilt]
  simp

/-- **Incoming-degree count.**  Summing `count (j, i)` over all tails `j` counts
every dart *arriving* at `i`; by involutivity of `rot` there are exactly `D` of
these too. -/
theorem sum_count_in (G : RotationGraph V D) (i : V) :
    (∑ j : V, Multiset.count (j, i) (underlyingMultiset (toConstraintGraph G))) = D := by
  simp_rw [count_underlying_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [sum_in_indicator]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    mul_one]
  -- reindex the "incoming" filter through the involution to the "outgoing" filter
  have hb : (Finset.univ.filter (fun p : V × Fin D => (G.rot p).1 = i)).card =
      (Finset.univ.filter (fun q : V × Fin D => q.1 = i)).card := by
    apply Finset.card_nbij' (fun p => G.rot p) (fun q => G.rot q)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [G.rot_involutive]; exact hq.2
    · intro p _; exact G.rot_involutive p
    · intro q _; exact G.rot_involutive q
  rw [hb]
  have hfilt : (Finset.univ.filter (fun p : V × Fin D => p.1 = i))
      = ({i} ×ˢ (Finset.univ : Finset (Fin D))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [hfilt]
  simp

/-- **Regularity.**  `toConstraintGraph G` is `2D`-regular in Dinur's
symmetrised `adjCount` count: each vertex has `D` outgoing darts and (by
involutivity) `D` incoming darts, and `adjCount` sums both orientations. -/
theorem isRegular_toConstraintGraph (G : RotationGraph V D) :
    (toConstraintGraph G).IsRegularWithLoops (2 * D) := by
  intro i
  unfold adjCount
  rw [Finset.sum_add_distrib, sum_count_out G i, sum_count_in G i]
  ring

/-! ## The two spectral frameworks coincide

RVW's `normalizedOp G` is the `(1/D)`-normalised *oriented* adjacency operator;
Dinur's `adjCountMatrix` symmetrises both orientations.  Because the rotation map
is an involution, the oriented adjacency is already symmetric, so the symmetrised
`adjCount i j` equals `2 ·(#darts i→j)`, and the whole Dinur operator is `2D · M`.
We make this precise via the underlying-multiset swap-invariance (undirectedness),
the per-vertex oriented-degree count, and the operator identity
`toEuclideanLin (adjCountMatrix (toConstraintGraph G)) = (2D) • normalizedOp G`. -/

/-- **Undirectedness.**  The underlying endpoint multiset is invariant under
swapping endpoints: reindexing the dart sum through the involution `rot` turns the
"reversed" pair `((rot p).1, p.1)` back into `(p.1, (rot p).1)`.  This is the
multiset-level statement that `toConstraintGraph G` is an undirected multigraph. -/
theorem underlyingMultiset_swap (G : RotationGraph V D) :
    (underlyingMultiset (toConstraintGraph G)).map Prod.swap =
      underlyingMultiset (toConstraintGraph G) := by
  rw [underlyingMultiset_toConstraintGraph, Multiset.map_map]
  -- LHS = map ((fun p => (p.1, (rot p).1)) ∘ rotEquiv) univ.val
  rw [show (Prod.swap ∘ fun p : V × Fin D => (p.1, (G.rot p).1))
        = (fun p : V × Fin D => (p.1, (G.rot p).1)) ∘ (rotEquiv G) from by
      funext p
      simp only [Function.comp, rotEquiv, Function.Involutive.coe_toPerm,
        Prod.swap_prod_mk, G.rot_involutive p]]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **Endpoint-count symmetry** (undirectedness, entrywise): the number of darts
`i → j` equals the number of darts `j → i`.  Follows from
`underlyingMultiset_swap` since swapping is a count-preserving bijection. -/
theorem count_underlying_symm (G : RotationGraph V D) (i j : V) :
    Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) =
      Multiset.count (j, i) (underlyingMultiset (toConstraintGraph G)) := by
  conv_lhs => rw [← underlyingMultiset_swap G]
  rw [show (i, j) = Prod.swap (j, i) from rfl,
    Multiset.count_map_eq_count' Prod.swap _ Prod.swap_injective (j, i)]

/-- **Symmetrised = twice the oriented count.**  `adjCount i j = 2·count(i,j)`:
the two orientations contribute equally by `count_underlying_symm`. -/
theorem adjCount_eq_two_mul_count (G : RotationGraph V D) (i j : V) :
    (toConstraintGraph G).adjCount i j =
      2 * Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) := by
  unfold adjCount
  rw [count_underlying_symm G j i]
  ring

/-- The oriented count `count(i,j)` summed against `x j` reindexes to the dart sum:
`∑ j, count(i,j)·x j = ∑ k, x ((rot (i,k)).1)`.  (Each dart `(i,k)` contributes its
head's value once.) -/
theorem sum_count_mul_eq_dartSum (G : RotationGraph V D) (x : V → ℝ) (i : V) :
    (∑ j : V, (Multiset.count (i, j)
        (underlyingMultiset (toConstraintGraph G)) : ℝ) * x j) =
      ∑ k : Fin D, x ((G.rot (i, k)).1) := by
  simp_rw [count_underlying_eq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  -- ∑ p, ∑ j, [(i,j)=(p.1,(rot p).1)]·x j  collapses to a dart sum over p.1=i
  have hstep : ∀ p : V × Fin D,
      (∑ j : V, (if (i, j) = (p.1, (G.rot p).1) then (1 : ℝ) else 0) * x j) =
        if p.1 = i then x ((G.rot p).1) else 0 := by
    intro p
    by_cases hp : p.1 = i
    · rw [ite_eq_left hp, Finset.sum_eq_single (G.rot p).1]
      · rw [ite_eq_left (by rw [hp]), one_mul]
      · intro j _ hj
        rw [ite_eq_right, zero_mul]
        simp only [Prod.mk.injEq, not_and]; intro _ h; exact hj h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hp, Finset.sum_eq_zero]
      intro j _
      rw [ite_eq_right, zero_mul]
      simp only [Prod.mk.injEq, not_and]; intro h; exact absurd h.symm hp
  push_cast
  simp_rw [hstep]
  -- ∑ p, [p.1=i]·x((rot p).1) = ∑ k, x((rot (i,k)).1)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl; intro k _; rw [ite_eq_left rfl]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro k _; rw [ite_eq_right hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Operator identity.**  Dinur's adjacency operator on the converted
graph is `2D` times RVW's normalized walk operator (for `0 < D`):
`toEuclideanLin (adjCountMatrix (toConstraintGraph G)) x = (2D) • normalizedOp G x`.
Pointwise, `(A x) v = ∑ j adjCount v j · x j = 2 ∑ j count(v,j)·x j
= 2 ∑ k x((rot (v,k)).1) = 2D · (M x) v`. -/
theorem toEuclideanLin_adjCountMatrix_eq (hD : 0 < D) (G : RotationGraph V D)
    (x : EuclideanSpace ℝ V) :
    Matrix.toEuclideanLin (toConstraintGraph G).adjCountMatrix x =
      (2 * D : ℝ) • normalizedOp G x := by
  ext v
  -- LHS coordinate: ((A x).ofLp) v = (A.mulVec x.ofLp) v = ∑ j, adjCount v j · x j
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec]
  simp only [adjCountMatrix, Matrix.of_apply, dotProduct, PiLp.smul_apply,
    smul_eq_mul, normalizedOp_apply]
  -- ∑ j, adjCount v j * x j = 2 ∑ k x((rot(v,k)).1) ; RHS = 2D·(1/D)∑ = 2∑
  have hmv : (∑ j : V, ((toConstraintGraph G).adjCount v j : ℝ) * x.ofLp j) =
      2 * ∑ k : Fin D, x ((G.rot (v, k)).1) := by
    simp_rw [adjCount_eq_two_mul_count, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
      ← Finset.mul_sum]
    rw [sum_count_mul_eq_dartSum G (fun w => x.ofLp w) v]
  rw [hmv]
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

open scoped RealInnerProductSpace in
/-- **Quadratic-form / Rayleigh correspondence.**  The Dinur adjacency
quadratic form on the converted graph is `2D` times RVW's:
`⟪x, A x⟫ = 2D · ⟪x, M x⟫`.  Immediate from the operator identity
`toEuclideanLin_adjCountMatrix_eq` and bilinearity of the inner product. -/
theorem quadForm_adjCountMatrix_eq (hD : 0 < D) (G : RotationGraph V D)
    (x : EuclideanSpace ℝ V) :
    (⟪x, Matrix.toEuclideanLin (toConstraintGraph G).adjCountMatrix x⟫) =
      (2 * D : ℝ) * (⟪x, normalizedOp G x⟫) := by
  rw [toEuclideanLin_adjCountMatrix_eq hD G x, inner_smul_right]

/-! ## The edge-expansion bound

Dinur's *easy* Cheeger inequality `gap_le_two_edgeExpansion` gives, for the
`2D`-regular converted graph with all-ones top eigenvector at index `i₀`,

  `2D − μ₂(toConstraintGraph G; i₀) ≤ 2 · edgeExpansion`.

Regularity follows from `isRegular_toConstraintGraph`; the
remaining input is the all-ones top eigenvector `htop` (Perron–Frobenius), obtained
in `Expanders.ZigZag.Dinur.PerronTop` from irreducibility and a sign condition via
`exists_top_index_eigenvectorBasis_eq_normalizedAllOnes`.  Dividing by `2`,
`edgeExpansion ≥ (2D − μ₂)/2`.  Combined with the eigenvalue
correspondence `μ₂ ≤ 2D·λ` (identifying which Dinur signed eigenvalue is RVW's
`λ`), this yields `edgeExpansion ≥ D·(1 − λ) > 0` whenever `λ < 1`. -/

/-- **Half the spectral gap lower-bounds the edge expansion.**  From the
easy Cheeger inequality (`gap_le_two_edgeExpansion`) applied to the `2D`-regular
`toConstraintGraph G` (`isRegular_toConstraintGraph`), with `2 ≤ |V|` and the all-ones top
eigenvector at `i₀`:
`(2D − μ₂(toConstraintGraph G; i₀)) / 2 ≤ edgeExpansion`. -/
theorem half_gap_le_edgeExpansion (G : RotationGraph V D) (i₀ : V)
    (hV2 : 2 ≤ Fintype.card V)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V)) :
    ((2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀) / 2 ≤
      (toConstraintGraph G).edgeExpansion := by
  have hgap := gap_le_two_edgeExpansion (isRegular_toConstraintGraph G) i₀ hV2 htop
  rw [Nat.cast_mul, Nat.cast_ofNat] at hgap
  linarith

/-- **RVW spectral expander ⟶ Dinur edge expander.**  Let `G` be an RVW rotation graph with
`0 < D` on at least two vertices, whose Dinur signed second eigenvalue at the all-ones top
index `i₀` satisfies `μ₂ ≤ 2D·λ` with `λ < 1`.  Then the converted constraint graph has
edge expansion `edgeExpansion ≥ D·(1 − λ) > 0`.

The all-ones top eigenvector `htop` and the eigenvalue correspondence `hμ : μ₂ ≤ 2D·λ` are
the two spectral hypotheses (Perron–Frobenius and the eigenvector identification). -/
theorem edgeExpansion_ge_of_lambda2_lt_one (hD : 0 < D) (G : RotationGraph V D)
    (i₀ : V) (hV2 : 2 ≤ Fintype.card V) (lam : ℝ)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V))
    (hμ : (toConstraintGraph G).secondSignedEigenvalue i₀ ≤ (2 * D : ℝ) * lam)
    (hlam : lam < 1) :
    (D : ℝ) * (1 - lam) ≤ (toConstraintGraph G).edgeExpansion ∧
      0 < (toConstraintGraph G).edgeExpansion := by
  have hhalf := half_gap_le_edgeExpansion G i₀ hV2 htop
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound : (D : ℝ) * (1 - lam) ≤ (toConstraintGraph G).edgeExpansion := by
    have : (D : ℝ) * (1 - lam) ≤
        ((2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      nlinarith [hμ]
    linarith
  refine ⟨hbound, ?_⟩
  have hpos : (0 : ℝ) < (D : ℝ) * (1 - lam) := by
    apply mul_pos hDpos
    linarith
  linarith

/-! ## Toward `EdgeExpanderSupply` (Dinur Lemma 2.1)

An `EdgeExpanderSupply S` demands a `d`-regular, edge-`h`-expanding graph on
`Fin n` for **every** `n` (with a *uniform* `h > 0`).  The conversion above delivers this
for `n ≥ 2`: from a uniform RVW rotation family of degree `D` with
the two spectral hypotheses at each `n` (the all-ones top eigenvector and the
eigenvalue correspondence `μ₂ ≤ 2D·λ`), each converted graph is `2D`-regular with
edge expansion `≥ D·(1 − λ) > 0`.

The positive expansion conclusion is restricted to `n ≥ 2`: on fewer vertices,
`edgeExpansion = 0` by definition.  The structure below records these spectral
hypotheses for the per-`n` regularity and expansion conclusions of Lemma 2.1. -/

/-- A uniform RVW rotation-graph family on `Fin n` of constant degree `deg`, together
with the two per-`n` spectral hypotheses (all-ones top eigenvector and eigenvalue
correspondence) needed for the easy-Cheeger conversion when `n ≥ 2`.

Its fields are the hypotheses of `edgeExpansion_ge_of_lambda2_lt_one`, uniformly across `n`.
The field `topIndex` asks for an element of `Fin n` for every `n`, including `n = 0`, so as
stated the structure has no instances.  The type parameter `S` is not used. -/
structure RVWEdgeExpanderData (S : Type*) where
  /-- The constant degree of the rotation family (Dinur degree is `2·deg`). -/
  deg : ℕ
  /-- The uniform bound `λ` on the second eigenvalue. -/
  lam : ℝ
  /-- Degree positivity. -/
  deg_pos : 0 < deg
  /-- `λ < 1`: a spectral gap. -/
  lam_lt_one : lam < 1
  /-- The rotation graph on `Fin n`. -/
  graph : ∀ n : ℕ, RotationGraph (Fin n) deg
  /-- A chosen index of the converted graph's eigenvector basis, meant to be the all-ones top
eigenvector when `n ≥ 2`. -/
  topIndex : ∀ n : ℕ, Fin n
  /-- The chosen index is an all-ones top eigenvector (Perron–Frobenius input). -/
  top_eigenvector : ∀ n : ℕ, 2 ≤ n →
    ((toConstraintGraph (graph n)).isHermitian_adjCountMatrix.eigenvectorBasis
        (topIndex n) : EuclideanSpace ℝ (Fin n))
      = (Real.sqrt (Fintype.card (Fin n)))⁻¹ •
          indicatorVec (Finset.univ : Finset (Fin n))
  /-- The eigenvalue correspondence `μ₂ ≤ 2·deg·λ` (eigenvector identification input). -/
  secondEigenvalue_le : ∀ n : ℕ, 2 ≤ n →
    (toConstraintGraph (graph n)).secondSignedEigenvalue (topIndex n) ≤
      (2 * deg : ℝ) * lam

namespace RVWEdgeExpanderData

variable {S : Type*}

/-- Every converted graph in the family is `2·deg`-regular. -/
theorem regular (E : RVWEdgeExpanderData S) (n : ℕ) :
    (toConstraintGraph (E.graph n)).IsRegularWithLoops (2 * E.deg) :=
  isRegular_toConstraintGraph (E.graph n)

/-- **The combinatorial conclusion of Lemma 2.1 for `n ≥ 2`.**  For every
`n ≥ 2`, the converted graph has edge expansion at least the uniform positive
constant `deg·(1 − λ)`. -/
theorem expansion_ge (E : RVWEdgeExpanderData S) (n : ℕ) (hn : 2 ≤ n) :
    (E.deg : ℝ) * (1 - E.lam) ≤ (toConstraintGraph (E.graph n)).edgeExpansion := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact (edgeExpansion_ge_of_lambda2_lt_one E.deg_pos (E.graph n) (E.topIndex n)
    hcard E.lam (E.top_eigenvector n hn) (E.secondEigenvalue_le n hn)
    E.lam_lt_one).1

/-- The uniform edge-expansion constant `deg·(1 − λ)` is strictly positive. -/
theorem h_pos (E : RVWEdgeExpanderData S) : 0 < (E.deg : ℝ) * (1 - E.lam) := by
  have hd : (0 : ℝ) < E.deg := by exact_mod_cast E.deg_pos
  have hl : (0 : ℝ) < 1 - E.lam := by linarith [E.lam_lt_one]
  exact mul_pos hd hl

end RVWEdgeExpanderData

end Expanders.ZigZag
