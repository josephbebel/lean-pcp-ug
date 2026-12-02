import Boolean.Noise.ConditionalExpectation

/-!
# Fourth-moment contraction for cube noise

Under `3 * ρ^2 ≤ 1`, iterating the one-coordinate contraction gives
`avg |Tρ f|^4 ≤ avg |f|^4` (`avg_abs_Tρ_pow_four_le_avg_abs_pow_four`). This is weaker than sharp
2→4 hypercontractivity, whose right-hand side is `(avg |f|^2)^2`; the latter needs a different
martingale quantity.
-/

namespace Boolean.Cube

noncomputable section
open Classical
open scoped BigOperators

namespace CondExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Real

local notation "C[" S "]" => C_S (ι := ι) S

/-- The conditional `L²`-square quantity `avg ((C[univ \ S] |Tρ_on ρ S f|²)²)`. It is not used in
this file; it does not tensorize in the direction needed, so the fourth-moment quantity `M` is
used instead. -/
def M_old (ρ : ℝ) (S : Finset ι) (f : Ω ι → ℝ) : ℝ :=
  avg (fun x => (C[Finset.univ \ S] (fun y => |Tρ_on (ι := ι) ρ S f y| ^ 2) x) ^ 2)

/-- The conditional fourth-moment quantity `M(ρ,S,f) = avg (C[univ \ S] |Tρ_on ρ S f|⁴)`,
where `C[univ \ S]` averages out the coordinates outside `S`. Unlike `M_old`, it lets the
conditional Jensen inequality act in the direction needed for `M(insert i S) ≤ M(S)`. -/
def M (ρ : ℝ) (S : Finset ι) (f : Ω ι → ℝ) : ℝ :=
  avg (C[Finset.univ \ S] (fun y => |Tρ_on (ι := ι) ρ S f y| ^ 4))

lemma avg_const (c : ℝ) : avg (ι := ι) (fun _ : Ω ι => c) = c := by
  classical
  simp [Cube.avg, Finset.sum_const, nsmul_eq_mul]

lemma avg_const' {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    Cube.avg (ι := α) (fun _ : Cube.Ω α => c) = c := by
  classical
  simp [Cube.avg, Finset.sum_const, nsmul_eq_mul]

/-!
### Fourth-moment contraction

This follows by iterating the one-coordinate contraction lemma
`fourth_moment_nonincreasing_step` of `Boolean.Noise.ConditionalExpectation`.
-/

lemma avg_abs_Tρ_on_pow_four_le
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (S : Finset ι) (f : Ω ι → ℝ) :
    avg (fun x => |Tρ_on (ι := ι) ρ S f x| ^ 4) ≤ avg (fun x => |f x| ^ 4) := by
  classical
  refine S.induction_on ?h0 ?hstep
  · simp [Tρ_on_empty]
  · intro i S hi IH
    have hins : Tρ_on (ι := ι) ρ (insert i S) f = Tρ_coord ρ i (Tρ_on (ι := ι) ρ S f) := by
      simp [Tρ_on_insert, hi]
    have hcoord :=
      fourth_moment_nonincreasing_step (ι := ι) ρ hρ i (Tρ_on (ι := ι) ρ S f)
    simpa [hins] using (hcoord.trans IH)

/-- Fourth-moment contraction for the full noise operator: if `3ρ² ≤ 1`, then
`avg |Tρ f|⁴ ≤ avg |f|⁴`.

This is weaker than the sharp 2→4 hypercontractive inequality `avg |Tρ f|⁴ ≤ (avg |f|²)²`
(`hypercontractive_2_4`). -/
theorem avg_abs_Tρ_pow_four_le_avg_abs_pow_four
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (f : Ω ι → ℝ) :
  avg (fun x => |Tρ (ι := ι) ρ f x| ^ 4) ≤ avg (fun x => |f x| ^ 4) := by
  classical
  simpa [Tρ_on_univ] using
    (avg_abs_Tρ_on_pow_four_le (ι := ι) ρ hρ (Finset.univ : Finset ι) f)

end CondExp

end
