import PCP.BGHSV05.Hadamard.LinearSelfCorrection
import Codes.Hadamard.Soundness

/-!
# The tensor-consistency test over `GF(2)`

`Codes.Hadamard.linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard`
(in `Codes.Hadamard.Soundness`) bounds the multiplication-test acceptance probability of an
inconsistent linear Hadamard word by `2/|F|`. At `F = GF(2)` that bound is `1` and says nothing,
so it cannot be used by the Hadamard PCP of proximity, whose answer alphabet is a single bit and
whose field is therefore `GF(2)`.

The loss is in the last step of its proof. Writing `q = 1/|F|` and `col(β)` for the column
vector `j ↦ ∑ i βᵢ c_{ij}` of the defect matrix, the exact identity is

  `Pr_{β,γ}[βᵀcγ = 0] = Pr_β[col β = 0] + (1 - Pr_β[col β = 0])·q`,

because for `col β = 0` the form vanishes identically in `γ` and otherwise it is a nonzero linear
functional of `γ`. `Pr_β[col β = 0] ≤ q` because `c ≠ 0` makes one *coordinate* of `col` a nonzero
linear functional of `β`. The bound is therefore

  `q + (1-q)·q = 2q - q²`,

which is `3/4` at `|F| = 2`. The proof of the `2/|F|` bound replaces the factor
`(1 - Pr_β[col β = 0])` by `1`, which is harmless when `|F|` is large and loses everything when
`|F| = 2`.

`PCP.BGHSV05.matrixBilinearForm_zero_eventProb_le_sharp` proves the sharp form for every finite
field, and
`PCP.BGHSV05.linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard`
specialises it to the `GF(2)` tensor-consistency test of the Hadamard PCP of proximity.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## An averaging identity for a two-valued conditional probability -/

/-- The average of an affine function of an indicator is the same affine function of the
corresponding probability. -/
theorem avg_ite_mul_add_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop)
    [DecidablePred A] (a b : ℝ) :
    Probability.avg (fun ω => (if A ω then (1 : ℝ) else 0) * a + b)
      = Probability.eventProb A * a + b := by
  rw [Probability.avg_add_const, PCP.BGHSV04.eventProb_eq_avg_indicator A]
  congr 1
  unfold Probability.avg
  rw [← Finset.sum_mul]
  ring

/-! ## The sharp bilinear-form bound -/

/-- **A nonzero column vector makes the form a nonzero linear functional in `γ`.**

For a fixed `β`, the bilinear form `βᵀcγ` is the Hadamard evaluation of the column vector
`Codes.Hadamard.columnCoeff c β` at `γ`, so it vanishes for exactly a `1/|F|` fraction of `γ` unless
the whole column vector is zero, in which case it vanishes identically. -/
theorem eventProb_matrixBilinearForm_fiber {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [Fintype K] [DecidableEq K] (c : ι × ι → K) (β : ι → K) :
    Probability.eventProb (fun γ : ι → K => Codes.Hadamard.matrixBilinearForm c β γ = 0)
      = (if ∀ j, Codes.Hadamard.columnCoeff c β j = 0 then (1 : ℝ) else 0)
          * (1 - 1 / (Fintype.card K : ℝ)) + 1 / (Fintype.card K : ℝ) := by
  classical
  have hev : (fun γ : ι → K => Codes.Hadamard.matrixBilinearForm c β γ = 0)
      = (fun γ : ι → K => Codes.Hadamard.hadamard (Codes.Hadamard.columnCoeff c β) γ = 0) := by
    funext γ
    rw [Codes.Hadamard.matrixBilinearForm_eq_hadamard_columnCoeff]
  rw [hev]
  by_cases hzero : ∀ j, Codes.Hadamard.columnCoeff c β j = 0
  · have hall : ∀ γ : ι → K,
        Codes.Hadamard.hadamard (Codes.Hadamard.columnCoeff c β) γ = 0 := by
      intro γ
      unfold Codes.Hadamard.hadamard
      exact Finset.sum_eq_zero (fun j _ => by rw [hzero j, mul_zero])
    have hone : Probability.eventProb
        (fun γ : ι → K => Codes.Hadamard.hadamard (Codes.Hadamard.columnCoeff c β) γ = 0) = 1 := by
      have : (fun γ : ι → K => Codes.Hadamard.hadamard (Codes.Hadamard.columnCoeff c β) γ = 0)
          = (fun _ : ι → K => True) := by
        funext γ
        exact propext ⟨fun _ => trivial, fun _ => hall γ⟩
      rw [this]
      have : Nonempty (ι → K) := ⟨fun _ => 0⟩
      rw [Probability.eventProb_const]
      simp [Probability.propIndicator]
    rw [hone, ite_eq_left hzero]
    ring
  · obtain ⟨j0, hj0⟩ := not_forall.mp hzero
    rw [Codes.Hadamard.linearFiber_eventProb (c := Codes.Hadamard.columnCoeff c β) (i := j0) hj0 0,
      ite_eq_right hzero]
    ring

/-- **The sharp multiplication-test bound: `2/|F| - 1/|F|²`.**

Compare `Codes.Hadamard.matrixBilinearForm_zero_eventProb_le_two_div_card_of_entry_ne`, which loses
the `1/|F|²` term. At `|F| = 2` that term is the whole content: the bound here is `3/4`, whereas
`2/|F| = 1` says nothing. -/
theorem matrixBilinearForm_zero_eventProb_le_sharp {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] (c : ι × ι → K) {i0 j0 : ι} (hc : c (i0, j0) ≠ 0) :
    Probability.eventProb (fun p : (ι → K) × (ι → K) =>
        Codes.Hadamard.matrixBilinearForm c p.1 p.2 = 0)
      ≤ 2 / (Fintype.card K : ℝ) - 1 / (Fintype.card K : ℝ) ^ 2 := by
  classical
  have : Nonempty (ι → K) := ⟨fun _ => 0⟩
  set q : ℝ := 1 / (Fintype.card K : ℝ) with hq
  have hcard : (0 : ℝ) < (Fintype.card K : ℝ) := by
    have : 0 < Fintype.card K := Fintype.card_pos
    exact_mod_cast this
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hcard]
    have : 1 ≤ Fintype.card K := Fintype.card_pos
    exact_mod_cast this
  -- the exact conditional decomposition
  have hdecomp : Probability.eventProb (fun p : (ι → K) × (ι → K) =>
      Codes.Hadamard.matrixBilinearForm c p.1 p.2 = 0)
      = Probability.eventProb (fun β : ι → K => ∀ j, Codes.Hadamard.columnCoeff c β j = 0) * (1 - q) + q := by
    rw [Probability.eventProb_prod_eq_avg_right]
    rw [show (fun β : ι → K =>
        Probability.eventProb (fun γ : ι → K => Codes.Hadamard.matrixBilinearForm c β γ = 0))
        = (fun β : ι → K =>
          (if ∀ j, Codes.Hadamard.columnCoeff c β j = 0 then (1 : ℝ) else 0) * (1 - q) + q) from
      funext (fun β => eventProb_matrixBilinearForm_fiber c β)]
    exact avg_ite_mul_add_const _ _ _
  -- the all-zero column event is contained in one coordinate's vanishing, of probability exactly q
  have hcol : Probability.eventProb (fun β : ι → K => ∀ j, Codes.Hadamard.columnCoeff c β j = 0) ≤ q := by
    have hsub : Probability.eventProb (fun β : ι → K => ∀ j, Codes.Hadamard.columnCoeff c β j = 0)
        ≤ Probability.eventProb (fun β : ι → K => Codes.Hadamard.columnCoeff c β j0 = 0) :=
      Probability.eventProb_mono (fun β hβ => hβ j0)
    have heq : Probability.eventProb (fun β : ι → K => Codes.Hadamard.columnCoeff c β j0 = 0) = q := by
      unfold Codes.Hadamard.columnCoeff
      exact Codes.Hadamard.linearFiber_eventProb (c := fun i : ι => c (i, j0)) (i := i0) hc 0
    exact heq ▸ hsub
  have hfinal : Probability.eventProb (fun β : ι → K => ∀ j, Codes.Hadamard.columnCoeff c β j = 0)
      * (1 - q) + q ≤ q * (1 - q) + q := by
    have h1q : (0 : ℝ) ≤ 1 - q := by linarith
    nlinarith [hcol]
  have harith : q * (1 - q) + q = 2 / (Fintype.card K : ℝ) - 1 / (Fintype.card K : ℝ) ^ 2 := by
    rw [hq]
    field_simp
    ring
  rw [hdecomp]
  exact hfinal.trans (le_of_eq harith)

/-! ## The `GF(2)` tensor-consistency test -/

/-- **The tensor-consistency test rejects an inconsistent `GF(2)` table with probability `≥ 1/4`.**

The `GF(2)` replacement for
`Codes.Hadamard.linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard`,
whose `2/|F|` bound is `1` there. This is the constant rejection probability of the tensor test
used in the analysis of the algebraic block of the Hadamard PCP of proximity. -/
theorem linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2)
    (hneq : w ≠ Codes.Hadamard.quadraticHadamardVector (fun i => w (Sum.inl i))) :
    Probability.eventProb
        (fun p : (ι → ZMod 2) × (ι → ZMod 2) =>
          Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1)
              * Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.2)
            - Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery p.1 p.2) = 0)
      ≤ 3 / 4 := by
  classical
  obtain ⟨i, j, hmis⟩ :=
    Codes.Hadamard.exists_pair_mismatch_of_ne_quadraticHadamardVector hneq
  have hc : Codes.Hadamard.quadraticCoordDefect w (i, j) ≠ 0 := by
    intro hzero
    exact hmis (sub_eq_zero.mp hzero).symm
  have hevent :
      (fun p : (ι → ZMod 2) × (ι → ZMod 2) =>
          Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1)
              * Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.2)
            - Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery p.1 p.2) = 0)
        = (fun p : (ι → ZMod 2) × (ι → ZMod 2) =>
          Codes.Hadamard.matrixBilinearForm (Codes.Hadamard.quadraticCoordDefect w) p.1 p.2 = 0) := by
    funext p
    rw [Codes.Hadamard.linearHadamard_mulTest_defect_eq_matrixBilinearForm]
  rw [hevent]
  have h := matrixBilinearForm_zero_eventProb_le_sharp
    (c := Codes.Hadamard.quadraticCoordDefect w) hc
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  rw [hcard] at h
  norm_num at h
  exact h

end

end
end PCP.BGHSV05
