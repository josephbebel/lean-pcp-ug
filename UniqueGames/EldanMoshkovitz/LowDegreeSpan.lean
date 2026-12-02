import Gaussian.Hermite.LowDegree.Projection
import Gaussian.Hermite.Expansion.Completeness

/-!
# The degree-`≤ d` subspace of `L²(γⁿ)`

The module `Gaussian.Hermite.LowDegree.Projection` defines `lowDegreeProjL2 d`, the orthogonal
projection of `L²(γⁿ)` onto the span of the Hermite basis elements `H_α` with `|α| ≤ d`. This
file describes that subspace and proves degree-bounded membership for monomials.

* `lowDegreeSpan n d` — the span of `{H_α : |α| ≤ d}` inside `L²(γⁿ)`;
* `lowDegreeProjL2_eq_self_of_mem` — `lowDegreeProjL2 d` acts as the identity on it;
* `monomialL2_mem_lowDegreeSpan` — every monomial `x ↦ ∏ i, x i ^ α i` with `|α| ≤ d` lies in it.

The last statement is the degree-*graded* refinement of
`Gaussian.Hermite.monomialL2_mem_span_hermiteL2` (which only asserts membership in the span of
*all* Hermite basis elements).  Its proof is the same strong induction on `|α|`, carried out
inside the graded submodule. The ungraded statement alone does not give the degree cutoff.

These facts are the algebraic input to the comparison of low-degree projection and restriction
to a subspace in `UniqueGames.EldanMoshkovitz.Restriction`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-! ## The subspace -/

/-- The subspace of `L²(γⁿ)` spanned by the Hermite basis elements of total degree `≤ d`. -/
def lowDegreeSpan (n d : ℕ) : Submodule ℝ ((Fin n → ℝ) →₂[gaussianPi n] ℝ) :=
  Submodule.span ℝ (Gaussian.hermiteL2 (n := n) '' {α : Fin n → ℕ | Gaussian.multiDegree (n := n) α ≤ d})

lemma hermiteL2_mem_lowDegreeSpan {d : ℕ} {α : Fin n → ℕ}
    (hα : Gaussian.multiDegree (n := n) α ≤ d) :
    Gaussian.hermiteL2 (n := n) α ∈ lowDegreeSpan n d :=
  Submodule.subset_span ⟨α, hα, rfl⟩

/-- The low-degree spans are monotone in the degree. -/
lemma lowDegreeSpan_mono {d e : ℕ} (h : d ≤ e) :
    lowDegreeSpan n d ≤ lowDegreeSpan n e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  exact hermiteL2_mem_lowDegreeSpan (hα.trans h)

/-! ## The projection is the identity on `lowDegreeSpan` -/

/-- `lowDegreeProjL2 d` fixes each low-degree Hermite basis element. -/
lemma lowDegreeProjL2_hermiteL2 {d : ℕ} {α : Fin n → ℕ}
    (hα : Gaussian.multiDegree (n := n) α ≤ d) :
    lowDegreeProjL2 (n := n) d (Gaussian.hermiteL2 (n := n) α) = Gaussian.hermiteL2 (n := n) α := by
  classical
  have hmem : α ∈ lowDegreeMultiIndexFinset n d :=
    mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := d) hα
  have hite := (orthonormal_iff_ite (𝕜 := ℝ) (v := Gaussian.hermiteL2 (n := n))).1
    (Gaussian.hermiteL2_orthonormal (n := n))
  show (∑ β ∈ lowDegreeMultiIndexFinset n d,
      (⟪Gaussian.hermiteL2 (n := n) β, Gaussian.hermiteL2 (n := n) α⟫_ℝ) • Gaussian.hermiteL2 (n := n) β)
      = Gaussian.hermiteL2 (n := n) α
  have hnorm : ‖Gaussian.hermiteL2 (n := n) α‖ = 1 := (Gaussian.hermiteL2_orthonormal (n := n)).1 α
  rw [Finset.sum_eq_single α]
  · simp [hnorm]
  · intro β _ hβ
    simp [hite, hβ]
  · intro hcon
    exact absurd hmem hcon

/-- `lowDegreeProjL2 d` is the identity on `lowDegreeSpan n d`. -/
theorem lowDegreeProjL2_eq_self_of_mem {d : ℕ} {F : (Fin n → ℝ) →₂[gaussianPi n] ℝ}
    (hF : F ∈ lowDegreeSpan n d) :
    lowDegreeProjL2 (n := n) d F = F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      exact lowDegreeProjL2_hermiteL2 (n := n) (d := d) hα
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

/-! ## Monomials of degree `≤ d` lie in `lowDegreeSpan n d` -/

/-- **Graded** version of `Gaussian.Hermite.monomialL2_mem_span_hermiteL2`: a monomial of total
degree `≤ d` lies in the span of the Hermite basis elements of degree `≤ d`. -/
theorem monomialL2_mem_lowDegreeSpan (d : ℕ) :
    ∀ α : Fin n → ℕ, Gaussian.multiDegree (n := n) α ≤ d →
      monomialL2 (n := n) α ∈ lowDegreeSpan n d := by
  classical
  set S : Submodule ℝ ((Fin n → ℝ) →₂[gaussianPi n] ℝ) := lowDegreeSpan n d with hS
  -- Strong induction on `multiDegree α`.
  let Q : ℕ → Prop := fun e =>
    ∀ α : Fin n → ℕ, Gaussian.multiDegree (n := n) α = e → Gaussian.multiDegree (n := n) α ≤ d →
      monomialL2 (n := n) α ∈ S
  have hQ : ∀ e, (∀ k < e, Q k) → Q e := by
    intro e ih α hdeg hαd
    rcases hermiteDenom_smul_hermiteL2_eq_sum_monomialL2 (n := n) α with ⟨c, hc, hcTop, hL2⟩
    set s := ((Finset.univ : Finset (Fin n)).pi (fun i : Fin n => Finset.range (α i + 1))) with hs
    set β0 : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) := fun i _ => α i with hβ0def
    have hβ0 : β0 ∈ s := by
      refine Finset.mem_pi.2 (fun i hi => ?_)
      have : α i < α i + 1 := Nat.lt_succ_self (α i)
      simp [hβ0def]
    set f : (∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → ℕ) →
        ((Fin n → ℝ) →₂[gaussianPi n] ℝ) := fun β =>
      c β • monomialL2 (n := n) (fun i => β i (Finset.mem_univ i)) with hf
    have hsplit : f β0 + (s.erase β0).sum f = s.sum f := by
      simpa [hf] using (Finset.add_sum_erase s f hβ0)
    have hsolve :
        f β0 = hermiteDenom (n := n) α • Gaussian.hermiteL2 (n := n) α - (s.erase β0).sum f := by
      have hadd : f β0 + (s.erase β0).sum f
          = hermiteDenom (n := n) α • Gaussian.hermiteL2 (n := n) α := by
        simpa [hL2] using (hsplit.trans hL2.symm)
      rw [eq_sub_iff_add_eq]
      exact hadd
    have hfβ0 : f β0 = monomialL2 (n := n) α := by
      show c β0 • monomialL2 (n := n) (fun i => β0 i (Finset.mem_univ i))
        = monomialL2 (n := n) α
      rw [hcTop, one_smul]
    have hHerm : hermiteDenom (n := n) α • Gaussian.hermiteL2 (n := n) α ∈ S :=
      S.smul_mem (hermiteDenom (n := n) α)
        (by rw [hS]; exact hermiteL2_mem_lowDegreeSpan (n := n) (d := d) hαd)
    have hLower : (s.erase β0).sum f ∈ S := by
      refine S.sum_mem (fun β hβ => ?_)
      by_cases hcz : c β = 0
      · simp [hcz]
      · have hle : ∀ i, (fun j => β j (Finset.mem_univ j)) i ≤ α i := by
          rcases hc β with h0 | hle
          · exact absurd h0 hcz
          · exact hle
        have hβne : β ≠ β0 := (Finset.mem_erase.1 hβ).1
        have hne : (fun i => β i (Finset.mem_univ i)) ≠ α := by
          intro hEq
          refine hβne ?_
          funext i hi
          have hEq' : β i (Finset.mem_univ i) = α i := congrArg (fun g => g i) hEq
          have hhi : hi = Finset.mem_univ i := Subsingleton.elim hi (Finset.mem_univ i)
          simpa [hβ0def, hhi] using hEq'
        have hlt : Gaussian.multiDegree (n := n) (fun i => β i (Finset.mem_univ i))
            < Gaussian.multiDegree (n := n) α :=
          multiDegree_lt_of_le_of_ne (n := n) hle hne
        have hind : monomialL2 (n := n) (fun i => β i (Finset.mem_univ i)) ∈ S :=
          (ih _ (by simpa [hdeg] using hlt)) _ rfl (le_of_lt (lt_of_lt_of_le hlt hαd))
        exact S.smul_mem (c β) hind
    have hEq : monomialL2 (n := n) α
        = hermiteDenom (n := n) α • Gaussian.hermiteL2 (n := n) α - (s.erase β0).sum f := by
      simpa [hfβ0] using congrArg id hsolve
    rw [hEq]
    exact S.sub_mem hHerm hLower
  intro α hα
  have hall : Q (Gaussian.multiDegree (n := n) α) :=
    Nat.strong_induction_on (Gaussian.multiDegree (n := n) α) hQ
  exact hall α rfl hα

end

end UniqueGames.EldanMoshkovitz
