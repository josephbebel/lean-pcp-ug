import Grassmann.NonExpanding.Basic

/-!
# The normalized adjacency operator of the Grassmann graph, and Definition 1.2

This file is part of the formalization of Dinur, Khot, Kindler, Minzer and Safra, *On
Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094), §2. It defines the normalized
adjacency operator

`(A_{G(V,ℓ)} F)[L] = E_{L' : dim(L ∩ L') = ℓ-1} [F[L']]`

on real functions on the vertices of `G(V, ℓ)`.

The Grassmann graph's adjacency, its regularity (`Grassmann.card_adjacent_eq_grDegree`) and the
set-valued expansion `Grassmann.grExpansion` (Definition 1.2) are defined in the `Grassmann.Graph`
toolkit. The spectral argument of §3.1 is phrased in terms of the operator `grOperator`, and this
file ties it back to `grExpansion` through the paper's equation (28):

`Φ(S) = 1 - (1/δ) ⟨F, A_{G(V,ℓ)} F⟩`  for `F = 1_S`, `δ = μ(S)`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Operator

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The neighbours of `L` in `G(V, ℓ)`. -/
def grNeighbors (L : GrVertex ell V) : Finset (GrVertex ell V) :=
  Finset.univ.filter (GrVertex.Adjacent L)

/-- **TR17-094 §2.**  The normalized adjacency operator
`(A F)[L] = E_{L' ~ L} [F[L']]`. -/
def grOperator (F : GrVertex ell V → ℝ) : GrVertex ell V → ℝ :=
  fun L => Probability.avgOn (grNeighbors L) F

omit [DecidableEq V] in
/-- `A` commutes with finite sums: it is an average, hence linear.

The `s.card = 0` branch of `Probability.avgOn` is linear too, since it returns `0` on both sides. -/
theorem grOperator_sum {ι : Type*} (s : Finset ι) (g : ι → GrVertex ell V → ℝ) :
    grOperator (fun L => ∑ i ∈ s, g i L)
      = fun L => ∑ i ∈ s, grOperator (g i) L := by
  classical
  funext L
  unfold grOperator Probability.avgOn
  split_ifs with hzero
  · exact (Finset.sum_const_zero).symm
  · rw [Finset.sum_comm, ← Finset.sum_div]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The operator applied to an indicator counts the neighbours that lie inside `S`. -/
theorem grOperator_grIndicator {m : ℕ} (hk : Module.finrank F2 V = ell + m) (hm : 0 < m)
    (hell : 0 < ell) (S : Finset (GrVertex ell V)) (L : GrVertex ell V) :
    grOperator (grIndicator S) L
      = ((S.filter (GrVertex.Adjacent L)).card : ℝ) / (grDegree ell m : ℝ) := by
  have hdegN : grDegree ell m ≠ 0 := (grDegree_pos hell hm).ne'
  have hnb : (grNeighbors L).card = grDegree ell m :=
    card_adjacent_eq_grDegree hell hk L
  have hinter : grNeighbors L ∩ S = S.filter (GrVertex.Adjacent L) := by
    ext L'
    simp [grNeighbors, Finset.mem_filter, and_comm]
  unfold grOperator Probability.avgOn grIndicator
  rw [hnb]
  split_ifs with hzero
  · exact absurd hzero hdegN
  · congr 1
    rw [Finset.sum_ite_mem, hinter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The adjacency form of an indicator is the normalized inside edge count (§1.5.1). -/
theorem adjacencyForm_grIndicator {m : ℕ} (hk : Module.finrank F2 V = ell + m) (hm : 0 < m)
    (hell : 0 < ell) (S : Finset (GrVertex ell V)) :
    ⟪grIndicator S, grOperator (grIndicator S)⟫
      = (grInsideCount S : ℝ)
        / ((grDegree ell m : ℝ) * (Fintype.card (GrVertex ell V) : ℝ)) := by
  have hpoint : ∀ L : GrVertex ell V,
      grIndicator S L * grOperator (grIndicator S) L
        = if L ∈ S then ((S.filter (GrVertex.Adjacent L)).card : ℝ) / (grDegree ell m : ℝ)
          else 0 := by
    intro L
    rw [grOperator_grIndicator hk hm hell]
    unfold grIndicator
    split <;> ring
  have hsum : ∑ L : GrVertex ell V, grIndicator S L * grOperator (grIndicator S) L
      = (grInsideCount S : ℝ) / (grDegree ell m : ℝ) := by
    rw [Finset.sum_congr rfl (fun L _ => hpoint L), Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_div]
    congr 1
    unfold grInsideCount
    push_cast
    rfl
  unfold grInner Probability.avg
  rw [hsum, div_div]

/-- **TR17-094 equation (28)**.  For a nonempty `S` with indicator `F` and density
`δ = μ(S)`, the expansion is `Φ(S) = 1 - ⟨F, A F⟩ / δ`. -/
theorem grExpansion_eq_one_sub_adjacencyForm {m : ℕ} (hk : Module.finrank F2 V = ell + m)
    (hm : 0 < m) (hell : 0 < ell) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grExpansion m S = 1 - ⟪grIndicator S, grOperator (grIndicator S)⟫ / grDensity S := by
  have hdeg : (0 : ℝ) < (grDegree ell m : ℝ) := by
    exact_mod_cast grDegree_pos hell hm
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast card_grVertex_pos (V := V) (by omega : ell ≤ Module.finrank F2 V)
  have hcard : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hS
  rw [adjacencyForm_grIndicator hk hm hell]
  unfold grExpansion grInsideMass grDensity
  congr 1
  field_simp

/-! ## Definition 1.2, restated

`Φ(S) = |E(S, U \ S)| / (d |S|)`; this is `Grassmann.grExpansion`, whose
`grExpansion_eq_boundaryCount_div` gives exactly the printed quotient on a nonempty `S`.
-/

omit [DecidableEq V] in
/-- **TR17-094 Definition 1.2**, in the paper's edge-count form. -/
theorem definition12 {m : ℕ} (hk : Module.finrank F2 V = ell + m) (hm : 0 < m)
    (hell : 0 < ell) {S : Finset (GrVertex ell V)} (hS : S.Nonempty) :
    grExpansion m S = (grBoundaryCount S : ℝ) / ((grDegree ell m : ℝ) * (S.card : ℝ)) :=
  grExpansion_eq_boundaryCount_div hk hm hell hS

end Operator

end Grassmann.NonExpanding
