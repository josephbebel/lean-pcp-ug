import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel

/-!
# Finding an independent pair in a family with a nonzero sum
-/

namespace ForMathlib

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If a nonzero partial sum fails to span the family, two members are independent. -/
theorem exists_independent_pair_of_not_all_smul_sum
    (v : ι → V) (s : Finset ι) {a : V} (ha : a ≠ 0)
    (hs : ∑ i ∈ s, v i = a) (hv : ¬∀ i, ∃ c : K, c • a = v i) :
    ∃ i j, i ≠ j ∧ LinearIndependent K ![v i, v j] := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact ha (hs.symm.trans (Finset.sum_eq_zero (fun i _ => hn i)))
  have hj : ∃ j, ∀ c : K, c • v i ≠ v j := by
    by_contra! hn
    choose c hc using hn
    let b : K := ∑ j ∈ s, c j
    have hb : b • v i = a := by
      change (∑ j ∈ s, c j) • v i = a
      rw [Finset.sum_smul]
      simp_rw [hc]
      exact hs
    have hB : b ≠ 0 := fun hz => ha (by simpa [hz] using hb.symm)
    apply hv
    intro j
    refine ⟨c j / b, ?_⟩
    rw [← hb, smul_smul, div_mul_cancel₀ _ hB, hc]
  obtain ⟨j, hj⟩ := hj
  exact ⟨i, j, fun hij => hj 1 (by simp [hij]), (LinearIndependent.pair_iff' hi).mpr hj⟩

theorem injective_smul_add_of_linearIndependent_pair {u v : V}
    (h : LinearIndependent K ![u, v]) :
    Function.Injective (fun p : K × K => p.1 • u + p.2 • v) := by
  intro x y hxy
  have h0 : (x.1 - y.1) • u + (x.2 - y.2) • v = 0 := by
    rw [sub_smul, sub_smul]
    calc
      _ = (x.1 • u + x.2 • v) - (y.1 • u + y.2 • v) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp h _ _ h0
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

end ForMathlib
