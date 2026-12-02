import PCP.MRLowDegree.ManifoldLDT.DegenerateSpan
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dense subsets contain bases

Proposition 3.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
in the form used here: a subset of `K^m` of density greater than `1 / |K|` is not contained in a
proper subspace, so it spans `K^m` and contains a basis.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.ReedMuller Probability PCP.ReedMuller

noncomputable section

variable {K : Type*} [Field K] [Fintype K]
variable {m : ℕ}

/--
If a subset of `K^m` has density greater than `1 / |K|`, then it spans the
whole space.

This is the finite core of Proposition 3.3 of the paper: a proper subspace has
codimension at least one and therefore contains at most a `1 / |K|` fraction
of the ambient points.
-/
theorem span_eq_top_of_eventProb_gt_inv_card
    (A : Set (Fin m → K))
    (hA : 1 / (Fintype.card K : ℝ) < eventProb (fun x : Fin m → K => x ∈ A)) :
    Submodule.span K A = ⊤ := by
  classical
  by_contra hne
  let W : Submodule K (Fin m → K) := Submodule.span K A
  have hW_ne : W ≠ ⊤ := hne
  have hfin_lt : Module.finrank K W < m := by
    have hlt : Module.finrank K W < Module.finrank K (Fin m → K) :=
      Submodule.finrank_lt hW_ne
    simpa [Module.finrank_fintype_fun_eq_card] using hlt
  have hm_pos : 0 < m := by omega
  have hfin_le_pred : Module.finrank K W ≤ m - 1 := by omega
  have hA_le_W :
      eventProb (fun x : Fin m → K => x ∈ A) ≤ eventProb (fun x : Fin m → K => x ∈ W) :=
    eventProb_mono fun x hx => Submodule.subset_span hx
  have hW_prob :=
    eventProb_mem_submodule_le_pow_finrank_div
      (K := K) (V := Fin m → K) W hfin_le_pred
  have hcardV : (Fintype.card (Fin m → K) : ℝ) = (Fintype.card K : ℝ) ^ m := by
    have hcardV_nat : Fintype.card (Fin m → K) = Fintype.card K ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hcardV_nat
  have hW_prob' :
      eventProb (fun x : Fin m → K => x ∈ W) ≤
        (Fintype.card K : ℝ) ^ (m - 1) / (Fintype.card K : ℝ) ^ m := by
    simpa [hcardV] using hW_prob
  have hratio :
      (Fintype.card K : ℝ) ^ (m - 1) / (Fintype.card K : ℝ) ^ m =
        1 / (Fintype.card K : ℝ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm_pos)
    have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
    simp only [Nat.succ_sub_one]
    field_simp [hcard_ne]
    rw [pow_succ]
  have hA_bound :
      eventProb (fun x : Fin m → K => x ∈ A) ≤ 1 / (Fintype.card K : ℝ) :=
    hA_le_W.trans (hW_prob'.trans_eq hratio)
  exact not_lt_of_ge hA_bound hA

/--
A dense subset of `K^m` contains a linearly independent spanning subfamily.
-/
theorem exists_linearIndependent_spanning_subset_of_eventProb_gt_inv_card
    (A : Set (Fin m → K))
    (hA : 1 / (Fintype.card K : ℝ) < eventProb (fun x : Fin m → K => x ∈ A)) :
    ∃ B : Set (Fin m → K),
      B ⊆ A ∧ Submodule.span K B = ⊤ ∧
        LinearIndependent K ((↑) : B → Fin m → K) := by
  classical
  rcases exists_linearIndependent K A with ⟨B, hB_subset, hB_span, hB_indep⟩
  refine ⟨B, hB_subset, ?_, hB_indep⟩
  rw [hB_span]
  exact span_eq_top_of_eventProb_gt_inv_card (K := K) (m := m) A hA

/--
Proposition 3.3 of the paper in basis form: a subset of `K^m` with density above
`1 / |K|` contains the vectors of a basis of the ambient coordinate space.
-/
theorem exists_basis_subset_of_eventProb_gt_inv_card
    (A : Set (Fin m → K))
    (hA : 1 / (Fintype.card K : ℝ) < eventProb (fun x : Fin m → K => x ∈ A)) :
    ∃ B : Set (Fin m → K), B ⊆ A ∧ Nonempty (Module.Basis B K (Fin m → K)) := by
  classical
  rcases exists_linearIndependent_spanning_subset_of_eventProb_gt_inv_card
      (K := K) (m := m) A hA with
    ⟨B, hB_subset, hB_span, hB_indep⟩
  refine ⟨B, hB_subset, ?_⟩
  have hspan_range :
      Submodule.span K (Set.range ((↑) : B → Fin m → K)) = ⊤ := by
    simpa using hB_span
  exact ⟨Module.Basis.mk hB_indep hspan_range.ge⟩

end

end
end PCP.MRLowDegree
