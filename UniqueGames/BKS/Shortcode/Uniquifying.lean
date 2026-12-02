import UniqueGames.BKS.Shortcode.Graph
import Slice.Agreement.MixedUG.CoordinateChoice

/-!
# The uniquifying lemma for the shortcode test

This file proves the uniquifying lemma of Barak–Kothari–Steurer (BKS), which passes from the
degree-2 shortcode test to its unique variant. For `h : F₂ⁿ`, shift a labeling `F` to
`M ↦ F M + M h`. A sample accepted by the degree-2 test is accepted by the unique test for the
shifted labeling for at least half of the choices of `h`, so some shift has unique-test success
at least half the degree-2 success (`uniquifying`).
-/

noncomputable section

namespace UniqueGames.BKS


open scoped Matrix
open Boolean

variable {ell n : ℕ}

/-- The labeling `M ↦ F M + M h`: `F` shifted by the linear labeling `M ↦ M h`. -/
def shift (F : Labeling ell n) (h : Fin n → F2) : Labeling ell n :=
  fun M => F M + M *ᵥ h

@[simp] theorem shift_apply (F : Labeling ell n) (h : Fin n → F2) (M : Mat ell n) :
    shift F h M = F M + M *ᵥ h :=
  rfl

/-- Uniform finite averages are invariant under a permutation of the carrier. -/
lemma avg_comp_equiv {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ) :
    Probability.avg (fun x => f (e x)) = Probability.avg f := by
  unfold Probability.avg
  rw [e.sum_comp]

/-- The two complementary values of an `F₂` scalar contribute one indicator in total. -/
lemma f2_indicator_toggle (x c : F2) :
    (if x = c then (1 : ℝ) else 0) + (if x + 1 = c then 1 else 0) = 1 := by
  have hadd : x + 1 = c ↔ x ≠ c := by
    rcases Grassmann.f2_eq_zero_or_one x with hx | hx <;>
      rcases Grassmann.f2_eq_zero_or_one c with hc | hc <;>
      rw [hx, hc] <;> decide
  simp only [hadd]
  by_cases h : x = c <;> simp [h]

/-- A nonzero binary dot product is uniformly distributed on `F₂`. -/
theorem avg_dotIndicator_eq_half {b : Fin n → F2} (hb : b ≠ 0) (c : F2) :
    Probability.avg (fun h : Fin n → F2 => if b ⬝ᵥ h = c then (1 : ℝ) else 0) = 1 / 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hb
    funext i
    exact h i
  have hbi : b i = 1 := by
    rcases Grassmann.f2_eq_zero_or_one (b i) with hzero | hone
    · exact (hi hzero).elim
    · exact hone
  let e : Fin n → F2 := fun j => if j = i then 1 else 0
  have hdotE : b ⬝ᵥ e = 1 := by
    simp [e, dotProduct, hbi]
  let T : (Fin n → F2) ≃ (Fin n → F2) := Equiv.addRight e
  have hdotT (h : Fin n → F2) : b ⬝ᵥ T h = (b ⬝ᵥ h) + 1 := by
    change b ⬝ᵥ (h + e) = _
    rw [dotProduct_add, hdotE]
  let f : (Fin n → F2) → ℝ :=
    fun h => if b ⬝ᵥ h = c then 1 else 0
  let g : (Fin n → F2) → ℝ :=
    fun h => if (b ⬝ᵥ h) + 1 = c then 1 else 0
  have havgEq : Probability.avg g = Probability.avg f := by
    calc
      Probability.avg g = Probability.avg (fun h => f (T h)) := by
        apply congrArg Probability.avg
        funext h
        simp only [f, g, hdotT]
      _ = Probability.avg f := avg_comp_equiv T f
  have havgSum : Probability.avg (fun h => f h + g h) = 1 := by
    calc
      Probability.avg (fun h => f h + g h) =
          Probability.avg (fun _ : Fin n → F2 => (1 : ℝ)) := by
        apply congrArg Probability.avg
        funext h
        exact f2_indicator_toggle (b ⬝ᵥ h) c
      _ = 1 := Probability.avg_const 1
  have htwo : Probability.avg f + Probability.avg f = 1 := by
    calc
      Probability.avg f + Probability.avg f = Probability.avg f + Probability.avg g := by rw [havgEq]
      _ = Probability.avg (fun h => f h + g h) := (Probability.avg_add f g).symm
      _ = 1 := havgSum
  change Probability.avg f = 1 / 2
  linarith

/-- If `F (M + a bᵀ) = F M` and `⟪b, h⟫ = 0`, the shifted labeling passes the unique test. -/
theorem acceptsUnique_shift_of_left {F : Labeling ell n} {M : Mat ell n}
    {a : Fin ell → F2} {b h : Fin n → F2}
    (hF : F (step M a b) = F M) (hdot : b ⬝ᵥ h = 0) :
    AcceptsUnique (shift F h) M a b := by
  unfold AcceptsUnique shift
  rw [hF, step_mulVec, hdot]
  simp

/-- If `F (M + a bᵀ) = F M + a` and `⟪b, h⟫ = 1`, the shifted labeling passes the unique test. -/
theorem acceptsUnique_shift_of_right {F : Labeling ell n} {M : Mat ell n}
    {a : Fin ell → F2} {b h : Fin n → F2}
    (hF : F (step M a b) = F M + a) (hdot : b ⬝ᵥ h = 1) :
    AcceptsUnique (shift F h) M a b := by
  let instPiGroup : AddCommGroup (Fin ell → F2) :=
    Module.addCommMonoidToAddCommGroup F2
  unfold AcceptsUnique shift
  rw [hF, step_mulVec, hdot]
  simp only [one_smul]
  calc
    F M + a + (M *ᵥ h + a) = F M + M *ᵥ h + (a + a) := by abel
    _ = F M + M *ᵥ h := by
      rw [Grassmann.add_self_eq_zero_of_f2]
      simp

open Boolean
open Classical in
/-- A sample accepted by the degree-2 test is accepted by the unique test for the shifted
labeling for at least half of all shifts `h`. (If `b = 0` it is accepted for every `h`.) -/
theorem half_le_avg_shift_acceptsUnique {F : Labeling ell n} {M : Mat ell n}
    {a : Fin ell → F2} {b : Fin n → F2} (hp : AcceptsPair F M a b) :
    1 / 2 ≤ Probability.avg (fun h : Fin n → F2 =>
      if AcceptsUnique (shift F h) M a b then (1 : ℝ) else 0) := by
  classical
  by_cases hb : b = 0
  · subst b
    have hall : ∀ h : Fin n → F2, AcceptsUnique (shift F h) M a 0 := by
      intro h
      simp [AcceptsUnique]
    calc
      1 / 2 ≤ 1 := by norm_num
      _ = Probability.avg (fun h : Fin n → F2 =>
          if AcceptsUnique (shift F h) M a 0 then (1 : ℝ) else 0) := by
        symm
        calc
          Probability.avg (fun h : Fin n → F2 =>
              if AcceptsUnique (shift F h) M a 0 then (1 : ℝ) else 0) =
              Probability.avg (fun _ : Fin n → F2 => (1 : ℝ)) := by
            apply congrArg Probability.avg
            funext h
            rw [ite_eq_left (hall h)]
          _ = 1 := Probability.avg_const 1
  · rcases hp with hleft | hright
    · calc
        1 / 2 = Probability.avg (fun h : Fin n → F2 =>
            if b ⬝ᵥ h = 0 then (1 : ℝ) else 0) :=
          (avg_dotIndicator_eq_half hb 0).symm
        _ ≤ Probability.avg (fun h : Fin n → F2 =>
            if AcceptsUnique (shift F h) M a b then (1 : ℝ) else 0) := by
          apply Probability.avg_le_avg
          intro h
          by_cases hdot : b ⬝ᵥ h = 0
          · rw [ite_eq_left hdot, ite_eq_left (acceptsUnique_shift_of_left hleft hdot)]
          · rw [ite_eq_right hdot]
            positivity
    · calc
        1 / 2 = Probability.avg (fun h : Fin n → F2 =>
            if b ⬝ᵥ h = 1 then (1 : ℝ) else 0) :=
          (avg_dotIndicator_eq_half hb 1).symm
        _ ≤ Probability.avg (fun h : Fin n → F2 =>
            if AcceptsUnique (shift F h) M a b then (1 : ℝ) else 0) := by
          apply Probability.avg_le_avg
          intro h
          by_cases hdot : b ⬝ᵥ h = 1
          · rw [ite_eq_left hdot, ite_eq_left (acceptsUnique_shift_of_right hright hdot)]
          · rw [ite_eq_right hdot]
            positivity

/-- Averaged form of the uniquifying lemma: the average over `h` of the unique-test success of
`shift F h` is at least `acc F / 2`. -/
theorem half_acc_le_avg_accUnique_shift (F : Labeling ell n) :
    acc F / 2 ≤ Probability.avg (fun h : Fin n → F2 => accUnique (shift F h)) := by
  classical
  have hpoint (p : Sample ell n) :
      (if AcceptsPair F p.1 p.2.1 p.2.2 then (1 / 2 : ℝ) else 0) ≤
        Probability.avg (fun h : Fin n → F2 =>
          if AcceptsUnique (shift F h) p.1 p.2.1 p.2.2 then (1 : ℝ) else 0) := by
    by_cases hp : AcceptsPair F p.1 p.2.1 p.2.2
    · rw [ite_eq_left hp]
      exact half_le_avg_shift_acceptsUnique hp
    · rw [ite_eq_right hp]
      calc
        0 = Probability.avg (fun _ : Fin n → F2 => (0 : ℝ)) :=
          (Probability.avg_const 0).symm
        _ ≤ Probability.avg (fun h : Fin n → F2 =>
            if AcceptsUnique (shift F h) p.1 p.2.1 p.2.2 then (1 : ℝ) else 0) := by
          apply Probability.avg_le_avg
          intro h
          split <;> norm_num
  calc
    acc F / 2 = Probability.avg (fun p : Sample ell n =>
        if AcceptsPair F p.1 p.2.1 p.2.2 then (1 / 2 : ℝ) else 0) := by
      rw [show acc F / 2 = (1 / 2 : ℝ) * acc F by ring]
      unfold acc
      rw [← Probability.avg_mul_left]
      apply congrArg Probability.avg
      funext p
      split <;> norm_num
    _ ≤ Probability.avg (fun p : Sample ell n => Probability.avg (fun h : Fin n → F2 =>
        if AcceptsUnique (shift F h) p.1 p.2.1 p.2.2 then (1 : ℝ) else 0)) :=
      Probability.avg_le_avg hpoint
    _ = Probability.avg (fun h : Fin n → F2 => accUnique (shift F h)) := by
      rw [Probability.avg_avg_comm]
      rfl

/-- **The uniquifying lemma of BKS.** Every degree-2 shortcode labeling has a linear shift whose
unique-test success is at least half its degree-2 test success. -/
theorem uniquifying (F : Labeling ell n) :
    ∃ h : Fin n → F2, acc F / 2 ≤ accUnique (shift F h) := by
  obtain ⟨h, hh⟩ := Probability.exists_ge_avg
    (fun h : Fin n → F2 => accUnique (shift F h))
  exact ⟨h, (half_acc_le_avg_accUnique_shift F).trans hh⟩

end UniqueGames.BKS
