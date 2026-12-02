import UniqueGames.ConstantRegime.InfluenceList.Doob.HighDegreeLastBlock
import UniqueGames.ConstantRegime.InfluenceList.Doob.LastBlockProfileBounds
import UniqueGames.ConstantRegime.InfluenceList.Doob.MixedThirdProductAverage
import Gaussian.Measure.MeanComplex
import UniqueGames.LongCodeMOO.MixedPrefix.LastFiberAveraging

/-!
# Doob increments as last-coordinate Fourier blocks

This file identifies one smoothed long-code Doob reveal increment with the
low/high last-support Fourier block at the revealed coordinate.  The statement
is the pointwise bridge needed before applying fourth-moment/hypercontractive
estimates to the product-space low block.
-/

namespace UniqueGames.ConstantRegime
open Probability

open Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- A Fourier frequency is invisible after revealing only coordinates `< k`. -/
def longCodeSupportBelow
    {q R : ℕ} [NeZero q] (k : ℕ) (α : LongCodePoint q R) : Prop :=
  ∀ j : Fin R, k ≤ j.1 → α j = 0

instance decidableLongCodeSupportBelow
    {q R : ℕ} [NeZero q] (k : ℕ) :
    DecidablePred (longCodeSupportBelow (q := q) (R := R) k) := by
  classical
  intro α
  infer_instance

lemma avgC_finset_sum'
    {α β : Type*} [Fintype α]
    (s : Finset β)
    (f : β → α → ℂ) :
    avgC (fun a : α => Finset.sum s (fun b : β => f b a)) =
      Finset.sum s (fun b : β => avgC (f b)) := by
  classical
  unfold avgC
  simp_rw [div_eq_mul_inv]
  calc
    (∑ a, Finset.sum s (fun b : β => f b a)) * (Fintype.card α : ℂ)⁻¹
        =
      (Finset.sum s (fun b : β => ∑ a, f b a)) * (Fintype.card α : ℂ)⁻¹ := by
        rw [Finset.sum_comm]
    _ =
      Finset.sum s (fun b : β => (∑ a, f b a) * (Fintype.card α : ℂ)⁻¹) := by
        rw [Finset.sum_mul]

lemma avgC_const'
    {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    avgC (fun _ : α => c) = c := by
  unfold avgC
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [Fintype.card_ne_zero]

/-- Updating a hidden coordinate before a prefix reveal is the same as updating after reveal. -/
theorem longCodePrefixRevealPoint_update_hidden_of_le
    {q R : ℕ} [NeZero q] (k : ℕ)
    (x z : LongCodePoint q R) (j : Fin R) (a : LongCodeValue q)
    (hkj : k ≤ j.1) :
    longCodePrefixRevealPoint (q := q) (R := R) k x (Function.update z j a) =
      Function.update (longCodePrefixRevealPoint (q := q) (R := R) k x z) j a := by
  funext l
  by_cases hlj : l = j
  · subst l
    have hnot : ¬j.1 < k := not_lt_of_ge hkj
    simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update, hnot]
  · by_cases hlk : l.1 < k
    · simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update, hlj, hlk]
    · simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update, hlj, hlk]

theorem avg_avg_update_eq_avg_complex'
    {q R : ℕ} [NeZero q] (i : Fin R) (f : LongCodePoint q R → ℂ) :
    avgC (fun x : LongCodePoint q R =>
      avgC (fun a : LongCodeValue q => f (Function.update x i a)))
      =
    avgC f := by
  rw [avg_avg_eq_avg_prod_complex]
  have hsum :
      ∑ p : LongCodePoint q R × LongCodeValue q, f (Function.update p.1 i p.2) =
        ∑ p : LongCodePoint q R × LongCodeValue q, f p.1 := by
    exact Fintype.sum_equiv
      (longCodeCoordUpdateEquiv (q := q) (R := R) i)
      (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
      (fun p => by
        rcases p with ⟨x, a⟩
        simp [longCodeCoordUpdateEquiv])
  calc
    avgC
        (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      =
        avgC (fun p : LongCodePoint q R × LongCodeValue q => f p.1) := by
          unfold avgC
          simp [Fintype.card_prod, hsum]
    _ = avgC f := by
          calc
            avgC (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
              =
            avgC (fun x : LongCodePoint q R =>
              avgC (fun _a : LongCodeValue q => f x)) := by
                symm
                exact avg_avg_eq_avg_prod_complex
                  (f := fun x : LongCodePoint q R => fun _a : LongCodeValue q => f x)
            _ = avgC f := by
                apply avgC_eq_of_const
                intro x
                unfold avgC
                simp [NeZero.ne q]

/-- Frequencies supported below the reveal have the same character on the prefix reveal. -/
theorem longCodeChar_prefixRevealPoint_eq_of_supportBelow
    {q R : ℕ} [NeZero q] (k : ℕ)
    {α x z : LongCodePoint q R}
    (hα : longCodeSupportBelow (q := q) (R := R) k α) :
    longCodeChar (q := q) α
        (longCodePrefixRevealPoint (q := q) (R := R) k x z)
      =
    longCodeChar (q := q) α x := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hjk : j.1 < k
  · simp [longCodePrefixRevealPoint, mooReplacePrefix, hjk]
  · have hkj : k ≤ j.1 := Nat.le_of_not_lt hjk
    simp [longCodePrefixRevealPoint, mooReplacePrefix, hjk, hα j hkj]

/-- Prefix-reveal averaging keeps exactly the characters supported below the reveal. -/
theorem avgC_longCodeChar_prefixRevealPoint_eq_ite_supportBelow
    {q R : ℕ} [NeZero q] (k : ℕ)
    (α x : LongCodePoint q R) :
    avgC (fun z : LongCodePoint q R =>
        longCodeChar (q := q) α
          (longCodePrefixRevealPoint (q := q) (R := R) k x z))
      =
    if longCodeSupportBelow (q := q) (R := R) k α then
      longCodeChar (q := q) α x
    else
      0 := by
  classical
  by_cases hbelow : longCodeSupportBelow (q := q) (R := R) k α
  · rw [ite_eq_left hbelow]
    calc
      avgC (fun z : LongCodePoint q R =>
          longCodeChar (q := q) α
            (longCodePrefixRevealPoint (q := q) (R := R) k x z))
        =
      avgC (fun _z : LongCodePoint q R => longCodeChar (q := q) α x) := by
          apply avgC_eq_of_const
          intro z
          exact longCodeChar_prefixRevealPoint_eq_of_supportBelow
            (q := q) (R := R) k hbelow
      _ = longCodeChar (q := q) α x := by
          exact avgC_const' (longCodeChar (q := q) α x)
  · rw [ite_eq_right hbelow]
    obtain ⟨j, hj⟩ := not_forall.mp hbelow
    obtain ⟨hkj, hαj⟩ := Classical.not_imp.mp hj
    have hrewrite :
        avgC (fun z : LongCodePoint q R =>
            longCodeChar (q := q) α
              (longCodePrefixRevealPoint (q := q) (R := R) k x z))
          =
        avgC (fun z : LongCodePoint q R =>
          avgC (fun a : LongCodeValue q =>
            longCodeChar (q := q) α
              (longCodePrefixRevealPoint (q := q) (R := R) k x
                (Function.update z j a)))) := by
      rw [avg_avg_update_eq_avg_complex' (q := q) (R := R) j
        (f := fun z : LongCodePoint q R =>
          longCodeChar (q := q) α
            (longCodePrefixRevealPoint (q := q) (R := R) k x z))]
    rw [hrewrite]
    calc
      avgC (fun z : LongCodePoint q R =>
          avgC (fun a : LongCodeValue q =>
            longCodeChar (q := q) α
              (longCodePrefixRevealPoint (q := q) (R := R) k x
                (Function.update z j a))))
        =
      avgC (fun _z : LongCodePoint q R => 0) := by
          apply avgC_eq_of_const
          intro z
          calc
            avgC (fun a : LongCodeValue q =>
                longCodeChar (q := q) α
                  (longCodePrefixRevealPoint (q := q) (R := R) k x
                    (Function.update z j a)))
              =
            avgC (fun a : LongCodeValue q =>
                longCodeChar (q := q) α
                  (Function.update
                    (longCodePrefixRevealPoint (q := q) (R := R) k x z) j a)) := by
                apply avgC_eq_of_const
                intro a
                rw [longCodePrefixRevealPoint_update_hidden_of_le
                  (q := q) (R := R) k x z j a hkj]
            _ = 0 := by
                simpa [avgC, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
                  avg_longCodeChar_update_eq_zero_of_coord_ne_zero
                    (q := q) (R := R) j
                    (x := longCodePrefixRevealPoint (q := q) (R := R) k x z)
                    (α := α) hαj
      _ = 0 := avgC_const' 0

/-- Complex Doob reveal for finite Fourier projection arguments. -/
def longCodeDoobRevealC
    {q R : ℕ} [NeZero q] (k : ℕ)
    (F : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x : LongCodePoint q R =>
    avgC (fun z : LongCodePoint q R =>
      F (longCodePrefixRevealPoint (q := q) (R := R) k x z))

/-- Fourier formula for revealing the first `k` coordinates of a noisy long-code function. -/
theorem longCodeDoobRevealC_noise_eq_supportBelow_sum
    {q R : ℕ} [NeZero q] (lam : ℝ) (k : ℕ)
    (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeDoobRevealC (q := q) (R := R) k
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f)) x
      =
    ∑ α : LongCodePoint q R,
      (if longCodeSupportBelow (q := q) (R := R) k α then
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          (((lam : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeChar (q := q) α x)
      else
        0) := by
  classical
  unfold longCodeDoobRevealC
  simp_rw [longCodeNoiseC_fourierExpansion]
  rw [avgC_finset_sum' Finset.univ]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  rw [avgC_mul_left]
  rw [avgC_mul_left]
  rw [avgC_longCodeChar_prefixRevealPoint_eq_ite_supportBelow (q := q) (R := R) k α x]
  by_cases hbelow : longCodeSupportBelow (q := q) (R := R) k α
  · simp [hbelow, longCodeFourierCoeffReal]
  · simp [hbelow]

theorem complex_re_avgC_ofReal
    {α : Type*} [Fintype α] (f : α → ℝ) :
    Complex.re (avgC (fun a : α => (f a : ℂ))) = Probability.avg f := by
  unfold avgC Probability.avg
  have hcast :
      ((∑ a : α, (f a : ℂ)) / (Fintype.card α : ℂ))
        =
      (((∑ a : α, f a) / (Fintype.card α : ℝ) : ℝ) : ℂ) := by
    simp [Complex.ofReal_div]
  rw [hcast]
  simp

theorem longCodeDoobReveal_noise_eq_re_revealC
    {q R : ℕ} [NeZero q] (lam : ℝ) (k : ℕ)
    (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeDoobReveal (q := q) (R := R) k
        (longCodeNoise (q := q) (R := R) lam f) x
      =
    Complex.re
      (longCodeDoobRevealC (q := q) (R := R) k
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f)) x) := by
  rw [longCodeNoiseC_complexify_eq]
  unfold longCodeDoobReveal longCodeDoobRevealC longCodeComplexify
  rw [complex_re_avgC_ofReal]

/-- Frequencies whose largest support coordinate is `i`, with no degree cutoff. -/
def longCodeAnyDegreeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (i : Fin R) (α : LongCodePoint q R) : Prop :=
  α i ≠ 0 ∧ ∀ j : Fin R, i < j → α j = 0

instance decidableLongCodeAnyDegreeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (i : Fin R) :
    DecidablePred (longCodeAnyDegreeLastCoordBlockPred (q := q) i) := by
  classical
  intro α
  infer_instance

theorem longCodeLastCoordBlockPred_or_high_iff_anyDegree
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (α : LongCodePoint q R) :
    longCodeLastCoordBlockPred (q := q) d i α ∨
        longCodeHighDegreeLastCoordBlockPred (q := q) d i α
      ↔
    longCodeAnyDegreeLastCoordBlockPred (q := q) i α := by
  constructor
  · intro h
    cases h with
    | inl hlow => exact ⟨hlow.1, hlow.2.2⟩
    | inr hhigh => exact ⟨hhigh.1, hhigh.2.2⟩
  · intro hany
    by_cases hdeg : longCodeDegree (q := q) α ≤ d
    · exact Or.inl ⟨hany.1, hdeg, hany.2⟩
    · exact Or.inr ⟨hany.1, Nat.lt_of_not_ge hdeg, hany.2⟩

theorem supportBelow_succ_and_not_supportBelow_iff_anyDegreeLastCoord
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (α : LongCodePoint q R) :
    longCodeSupportBelow (q := q) (R := R) (k + 1) α ∧
        ¬ longCodeSupportBelow (q := q) (R := R) k α
      ↔
    longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α := by
  constructor
  · intro h
    rcases h with ⟨hsucc, hnot⟩
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    obtain ⟨hkj, hαj⟩ := Classical.not_imp.mp hj
    have hj_le : j.1 ≤ k := by
      by_contra hjgt
      have hsucc_le : k + 1 ≤ j.1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hjgt)
      exact hαj (hsucc j hsucc_le)
    have hj_eq : j = ⟨k, hk⟩ := by
      ext
      exact le_antisymm hj_le hkj
    constructor
    · simpa [hj_eq] using hαj
    · intro l hlt
      exact hsucc l (Nat.succ_le_of_lt hlt)
  · intro h
    constructor
    · intro j hj
      by_cases hji : j = ⟨k, hk⟩
      · subst hji
        exact False.elim (Nat.not_succ_le_self k hj)
      · have hkltj : k < j.1 := by
          exact Nat.lt_of_succ_le hj
        exact h.2 j (show (⟨k, hk⟩ : Fin R) < j from hkltj)
    · intro hbelow
      exact h.1 (hbelow ⟨k, hk⟩ (le_refl k))

theorem longCodeChar_update_eq_of_supportBelow
    {q R : ℕ} [NeZero q] {k : ℕ} {hk : k < R}
    {α x : LongCodePoint q R} (a : LongCodeValue q)
    (hbelow : longCodeSupportBelow (q := q) (R := R) k α) :
    longCodeChar (q := q) α (Function.update x ⟨k, hk⟩ a) =
      longCodeChar (q := q) α x := by
  apply longCodeChar_eq_of_eq_off_coord (q := q) ⟨k, hk⟩
  · exact hbelow ⟨k, hk⟩ (le_refl k)
  · intro j hj
    simp [Function.update, hj]

theorem longCodeDoobFiberIncrementC_noise_eq_anyDegreeLastCoord_sum
    {q R : ℕ} [NeZero q] (lam : ℝ)
    (k : ℕ) (hk : k < R) (f : LongCodeRealFunc q R)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeDoobRevealC (q := q) (R := R) (k + 1)
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f))
        (Function.update x ⟨k, hk⟩ a) -
      longCodeDoobRevealC (q := q) (R := R) k
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f)) x
      =
    ∑ α : LongCodePoint q R,
      (if longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α then
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          (((lam : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeChar (q := q) α (Function.update x ⟨k, hk⟩ a))
      else
        0) := by
  classical
  rw [longCodeDoobRevealC_noise_eq_supportBelow_sum]
  rw [longCodeDoobRevealC_noise_eq_supportBelow_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  by_cases hsucc : longCodeSupportBelow (q := q) (R := R) (k + 1) α
  · by_cases hkbelow : longCodeSupportBelow (q := q) (R := R) k α
    · have hnotany :
          ¬ longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α := by
        intro hany
        exact hany.1 (hkbelow ⟨k, hk⟩ (le_refl k))
      rw [ite_eq_left hsucc, ite_eq_left hkbelow, ite_eq_right hnotany]
      rw [longCodeChar_update_eq_of_supportBelow (q := q) (R := R) (k := k) (hk := hk)
        (a := a) hkbelow]
      ring
    · have hany :
          longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α :=
        (supportBelow_succ_and_not_supportBelow_iff_anyDegreeLastCoord
          (q := q) (R := R) k hk α).1 ⟨hsucc, hkbelow⟩
      rw [ite_eq_left hsucc, ite_eq_right hkbelow, ite_eq_left hany]
      ring
  · have hnotany :
        ¬ longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α := by
      intro hany
      apply hsucc
      intro j hj
      by_cases hji : j = ⟨k, hk⟩
      · subst hji
        exact False.elim (Nat.not_succ_le_self k hj)
      · exact hany.2 j (Nat.lt_of_succ_le hj)
    have hnotbelow : ¬ longCodeSupportBelow (q := q) (R := R) k α := by
      intro hbelow
      apply hsucc
      intro j hj
      exact hbelow j (Nat.le_trans (Nat.le_succ k) hj)
    rw [ite_eq_right hsucc, ite_eq_right hnotbelow, ite_eq_right hnotany]
    ring

theorem longCodeSmoothedLow_add_high_lastCoordBlockC_eq_anyDegree_sum
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i f x +
        longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i f x
      =
    ∑ α : LongCodePoint q R,
      (if longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) i α then
        longCodeFourierCoeffReal (q := q) (R := R) f α *
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeChar (q := q) α x)
      else
        0) := by
  classical
  simp_rw [longCodeSmoothedLowDegreeLastCoordBlockC, longCodeSmoothedHighDegreeLastCoordBlockC,
    longCodeNoiseC_fourierExpansion]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
  rw [longCodeFourierCoeff_highDegreeLastCoordBlockC]
  by_cases hlow : longCodeLastCoordBlockPred (q := q) d i α
  · have hany : longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) i α :=
      (longCodeLastCoordBlockPred_or_high_iff_anyDegree (q := q) (R := R) d i α).1
        (Or.inl hlow)
    have hnothigh : ¬ longCodeHighDegreeLastCoordBlockPred (q := q) d i α := by
      intro hhigh
      exact Nat.not_lt_of_ge hlow.2.1 hhigh.2.1
    simp [hlow, hnothigh, hany, longCodeFourierCoeffReal]
  · by_cases hhigh : longCodeHighDegreeLastCoordBlockPred (q := q) d i α
    · have hany : longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) i α :=
        (longCodeLastCoordBlockPred_or_high_iff_anyDegree (q := q) (R := R) d i α).1
          (Or.inr hhigh)
      simp [hlow, hhigh, hany, longCodeFourierCoeffReal]
    · have hnotany : ¬ longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) i α := by
        intro hany
        rcases (longCodeLastCoordBlockPred_or_high_iff_anyDegree
          (q := q) (R := R) d i α).2 hany with hlow' | hhigh'
        · exact hlow hlow'
        · exact hhigh hhigh'
      simp [hlow, hhigh, hnotany]

/--
Pointwise Doob fiber increment identity.  With `γ = 1 - lam`, the smoothed
low- and high-degree last-support blocks partition the actual reveal
increment.
-/
theorem longCodeDoobFiberIncrement_noise_eq_low_add_high_lastCoordBlock
    {q R : ℕ} [NeZero q] (lam : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (f : LongCodeRealFunc q R)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeDoobFiberIncrement (q := q) (R := R) k hk
        (longCodeNoise (q := q) (R := R) lam f) x a
      =
    longCodeSmoothedLowDegreeLastCoordBlock
        (q := q) (R := R) (1 - lam) d ⟨k, hk⟩ f
        (Function.update x ⟨k, hk⟩ a) +
      longCodeSmoothedHighDegreeLastCoordBlock
        (q := q) (R := R) (1 - lam) d ⟨k, hk⟩ f
        (Function.update x ⟨k, hk⟩ a) := by
  classical
  unfold longCodeDoobFiberIncrement
  rw [longCodeDoobReveal_noise_eq_re_revealC]
  rw [longCodeDoobReveal_noise_eq_re_revealC]
  have hcomplex :=
    longCodeDoobFiberIncrementC_noise_eq_anyDegreeLastCoord_sum
      (q := q) (R := R) lam k hk f x a
  have hblocks :=
    longCodeSmoothedLow_add_high_lastCoordBlockC_eq_anyDegree_sum
      (q := q) (R := R) (1 - lam) d ⟨k, hk⟩ f
      (Function.update x ⟨k, hk⟩ a)
  unfold longCodeSmoothedLowDegreeLastCoordBlock
    longCodeSmoothedHighDegreeLastCoordBlock
  rw [← Complex.add_re]
  rw [hblocks]
  have hgamma : (1 - ↑(1 - lam) : ℂ) = (lam : ℂ) := by
    norm_num
  have hsum_eq :
      (∑ α : LongCodePoint q R,
        (if longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α then
          longCodeFourierCoeffReal (q := q) (R := R) f α *
            (((1 - ↑(1 - lam) : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x ⟨k, hk⟩ a))
        else
          0))
        =
      ∑ α : LongCodePoint q R,
        (if longCodeAnyDegreeLastCoordBlockPred (q := q) (R := R) ⟨k, hk⟩ α then
          longCodeFourierCoeffReal (q := q) (R := R) f α *
            (((lam : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x ⟨k, hk⟩ a))
        else
          0) := by
    refine Finset.sum_congr rfl ?_
    intro α _hα
    rw [hgamma]
  rw [hsum_eq]
  simpa [Complex.sub_re] using congrArg Complex.re hcomplex

/-- Left low-degree last-support block as a function on the Doob product fiber law. -/
def longCodeDoobFiberProductLeftLowBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (f : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeSmoothedLowDegreeLastCoordBlock
      (q := q) (R := R) γ d ⟨k, hk⟩ f
      (Function.update p.1.1 ⟨k, hk⟩ p.2.1)

/-- Left high-degree last-support block as a function on the Doob product fiber law. -/
def longCodeDoobFiberProductLeftHighBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (f : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeSmoothedHighDegreeLastCoordBlock
      (q := q) (R := R) γ d ⟨k, hk⟩ f
      (Function.update p.1.1 ⟨k, hk⟩ p.2.1)

/-- Right low-degree last-support block as a function on the Doob product fiber law. -/
def longCodeDoobFiberProductRightLowBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (g : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeSmoothedLowDegreeLastCoordBlock
      (q := q) (R := R) γ d ⟨k, hk⟩ g
      (Function.update p.1.2 ⟨k, hk⟩ p.2.2)

/-- Right high-degree last-support block as a function on the Doob product fiber law. -/
def longCodeDoobFiberProductRightHighBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (g : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeSmoothedHighDegreeLastCoordBlock
      (q := q) (R := R) γ d ⟨k, hk⟩ g
      (Function.update p.1.2 ⟨k, hk⟩ p.2.2)

/-- Product-space form of the left low/high split for the actual smoothed Doob increment. -/
theorem longCodeDoobFiberProductLeftIncrement_noise_eq_low_add_high
    {q R : ℕ} [NeZero q] (lam : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (f : LongCodeRealFunc q R)
    (p : (LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) :
    longCodeDoobFiberProductLeftIncrement (q := q) (R := R) k hk
        (longCodeNoise (q := q) (R := R) lam f) p
      =
    longCodeDoobFiberProductLeftLowBlock
        (q := q) (R := R) (1 - lam) d k hk f p +
      longCodeDoobFiberProductLeftHighBlock
        (q := q) (R := R) (1 - lam) d k hk f p := by
  rcases p with ⟨⟨x, y⟩, ⟨a, b⟩⟩
  exact longCodeDoobFiberIncrement_noise_eq_low_add_high_lastCoordBlock
    (q := q) (R := R) lam d k hk f x a

/-- Product-space form of the right low/high split for the actual smoothed Doob increment. -/
theorem longCodeDoobFiberProductRightIncrement_noise_eq_low_add_high
    {q R : ℕ} [NeZero q] (lam : ℝ) (d : ℕ)
    (k : ℕ) (hk : k < R) (g : LongCodeRealFunc q R)
    (p : (LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) :
    longCodeDoobFiberProductRightIncrement (q := q) (R := R) k hk
        (longCodeNoise (q := q) (R := R) lam g) p
      =
    longCodeDoobFiberProductRightLowBlock
        (q := q) (R := R) (1 - lam) d k hk g p +
      longCodeDoobFiberProductRightHighBlock
        (q := q) (R := R) (1 - lam) d k hk g p := by
  rcases p with ⟨⟨x, y⟩, ⟨a, b⟩⟩
  exact longCodeDoobFiberIncrement_noise_eq_low_add_high_lastCoordBlock
    (q := q) (R := R) lam d k hk g y b

section

theorem _root_.Probability.FiniteProbabilityMass.avg_congr'
    {Ω : Type*} [Fintype Ω] (prob : FiniteProbabilityMass Ω)
    {f g : Ω → ℝ} (hfg : ∀ ω : Ω, f ω = g ω) :
    prob.avg f = prob.avg g := by
  unfold Probability.FiniteProbabilityMass.avg
  simp [hfg]

end

/--
The product fiber law sees the left low block with exactly the uniform cube
fourth moment.  This is the precise reduction needed before inserting a
dimension-free q-ary hypercontractive `L² → L⁴` theorem.
-/
theorem longCodeDoobFiberProductLeftLowBlock_fourthAbsMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (f : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
        (longCodeDoobFiberProductLeftLowBlock
          (q := q) (R := R) γ d k hk f)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodeSmoothedLowDegreeLastCoordBlock
        (q := q) (R := R) γ d ⟨k, hk⟩ f x| ^ (4 : ℕ)) := by
  classical
  let outer := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord := longCodeCoordPairMass (q := q) ρ hρ
  let L : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ f
  change (outer.prod coord).avg
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        |L (Function.update p.1.1 ⟨k, hk⟩ p.2.1)| ^ (4 : ℕ))
      =
    Probability.avg (fun x : LongCodePoint q R => |L x| ^ (4 : ℕ))
  calc
    (outer.prod coord).avg
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          |L (Function.update p.1.1 ⟨k, hk⟩ p.2.1)| ^ (4 : ℕ))
      =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          coord.avg (fun ab : LongCodeValue q × LongCodeValue q =>
            |L (Function.update xy.1 ⟨k, hk⟩ ab.1)| ^ (4 : ℕ))) := by
        exact FiniteProbabilityMass.prod_avg outer coord
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            fun ab : LongCodeValue q × LongCodeValue q =>
              |L (Function.update xy.1 ⟨k, hk⟩ ab.1)| ^ (4 : ℕ))
    _ =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            |L (Function.update xy.1 ⟨k, hk⟩ a)| ^ (4 : ℕ))) := by
        apply outer.avg_congr'
        intro xy
        change coord.leftAvg
            (fun a : LongCodeValue q =>
              |L (Function.update xy.1 ⟨k, hk⟩ a)| ^ (4 : ℕ))
            =
          Probability.avg (fun a : LongCodeValue q =>
            |L (Function.update xy.1 ⟨k, hk⟩ a)| ^ (4 : ℕ))
        exact longCodeCoordPairMass_leftAvg_eq_uniform
          (q := q) (ρ := ρ) hρ
          (fun a : LongCodeValue q =>
            |L (Function.update xy.1 ⟨k, hk⟩ a)| ^ (4 : ℕ))
    _ =
    outer.leftAvg
        (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            |L (Function.update x ⟨k, hk⟩ a)| ^ (4 : ℕ))) := by
        rfl
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        |L (Function.update x ⟨k, hk⟩ a)| ^ (4 : ℕ))) := by
        exact longCodeNoisePairMass_leftAvg_eq_mean
          (q := q) (R := R) (ρ := ρ) hρ
          (fun x : LongCodePoint q R =>
            Probability.avg (fun a : LongCodeValue q =>
              |L (Function.update x ⟨k, hk⟩ a)| ^ (4 : ℕ)))
    _ =
    Probability.avg (fun x : LongCodePoint q R => |L x| ^ (4 : ℕ)) := by
        exact avg_avg_update_eq_avg (q := q) (R := R) ⟨k, hk⟩
          (fun x : LongCodePoint q R => |L x| ^ (4 : ℕ))

/--
Fully proved finite fallback fourth-moment bound for the product-space low
block.  The constant is the whole cube size; replacing it by a dimension-free
degree-dependent constant is exactly the remaining q-ary hypercontractive input.
-/
theorem longCodeDoobFiberProductLeftLowBlock_sqrtFourth_le_cardPoint_mul_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (f : LongCodeRealFunc q R) :
    Real.sqrt
        ((longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductLeftLowBlock
            (q := q) (R := R) γ d k hk f))
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f ⟨k, hk⟩ := by
  let L : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ f
  let profile : ℝ :=
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f ⟨k, hk⟩
  have hfourth_eq :
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductLeftLowBlock
            (q := q) (R := R) γ d k hk f)
        =
      Probability.avg (fun x : LongCodePoint q R => |L x| ^ (4 : ℕ)) := by
    simpa [L] using
      longCodeDoobFiberProductLeftLowBlock_fourthAbsMoment_eq_uniform
        (q := q) (R := R) hρ γ d k hk f
  have hL4 :
      Probability.avg (fun x : LongCodePoint q R => |L x| ^ (4 : ℕ))
        ≤
      ((Fintype.card (LongCodePoint q R) : ℝ) *
        Probability.avg (fun x : LongCodePoint q R => L x ^ (2 : ℕ))) ^ (2 : ℕ) :=
    uniformFourthAbsMoment_le_card_mul_secondMoment_sq_sq L
  have hL2 :
      Probability.avg (fun x : LongCodePoint q R => L x ^ (2 : ℕ)) ≤ profile := by
    simpa [L, profile] using
      avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
        (q := q) (R := R) γ d ⟨k, hk⟩ f
  have hprofile_nonneg : 0 ≤ profile := by
    dsimp [profile]
    exact longCodeLowDegreeLastCoordProfile_nonneg
      (q := q) (R := R) (by positivity) d f ⟨k, hk⟩
  have hcard_nonneg : 0 ≤ (Fintype.card (LongCodePoint q R) : ℝ) := by
    positivity
  have hscale :
      (Fintype.card (LongCodePoint q R) : ℝ) *
          Probability.avg (fun x : LongCodePoint q R => L x ^ (2 : ℕ))
        ≤
      (Fintype.card (LongCodePoint q R) : ℝ) * profile :=
    mul_le_mul_of_nonneg_left hL2 hcard_nonneg
  have hleft_nonneg :
      0 ≤
        (Fintype.card (LongCodePoint q R) : ℝ) *
          Probability.avg (fun x : LongCodePoint q R => L x ^ (2 : ℕ)) := by
    exact mul_nonneg hcard_nonneg (Probability.avg_nonneg fun x => sq_nonneg (L x))
  have hfourth_le :
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductLeftLowBlock
            (q := q) (R := R) γ d k hk f)
        ≤
      ((Fintype.card (LongCodePoint q R) : ℝ) * profile) ^ (2 : ℕ) := by
    rw [hfourth_eq]
    exact hL4.trans (pow_le_pow_left₀ hleft_nonneg hscale 2)
  exact (Real.sqrt_le_iff).2
    ⟨mul_nonneg hcard_nonneg hprofile_nonneg, hfourth_le⟩

/--
The product fiber law sees the right low block with exactly the uniform cube
fourth moment.
-/
theorem longCodeDoobFiberProductRightLowBlock_fourthAbsMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (g : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
        (longCodeDoobFiberProductRightLowBlock
          (q := q) (R := R) γ d k hk g)
      =
    Probability.avg (fun y : LongCodePoint q R =>
      |longCodeSmoothedLowDegreeLastCoordBlock
        (q := q) (R := R) γ d ⟨k, hk⟩ g y| ^ (4 : ℕ)) := by
  classical
  let outer := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord := longCodeCoordPairMass (q := q) ρ hρ
  let M : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ g
  change (outer.prod coord).avg
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        |M (Function.update p.1.2 ⟨k, hk⟩ p.2.2)| ^ (4 : ℕ))
      =
    Probability.avg (fun y : LongCodePoint q R => |M y| ^ (4 : ℕ))
  calc
    (outer.prod coord).avg
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          |M (Function.update p.1.2 ⟨k, hk⟩ p.2.2)| ^ (4 : ℕ))
      =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          coord.avg (fun ab : LongCodeValue q × LongCodeValue q =>
            |M (Function.update xy.2 ⟨k, hk⟩ ab.2)| ^ (4 : ℕ))) := by
        exact FiniteProbabilityMass.prod_avg outer coord
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            fun ab : LongCodeValue q × LongCodeValue q =>
              |M (Function.update xy.2 ⟨k, hk⟩ ab.2)| ^ (4 : ℕ))
    _ =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Probability.avg (fun b : LongCodeValue q =>
            |M (Function.update xy.2 ⟨k, hk⟩ b)| ^ (4 : ℕ))) := by
        apply outer.avg_congr'
        intro xy
        change coord.rightAvg
            (fun b : LongCodeValue q =>
              |M (Function.update xy.2 ⟨k, hk⟩ b)| ^ (4 : ℕ))
            =
          Probability.avg (fun b : LongCodeValue q =>
            |M (Function.update xy.2 ⟨k, hk⟩ b)| ^ (4 : ℕ))
        exact longCodeCoordPairMass_rightAvg_eq_uniform
          (q := q) (ρ := ρ) hρ
          (fun b : LongCodeValue q =>
            |M (Function.update xy.2 ⟨k, hk⟩ b)| ^ (4 : ℕ))
    _ =
    outer.rightAvg
        (fun y : LongCodePoint q R =>
          Probability.avg (fun b : LongCodeValue q =>
            |M (Function.update y ⟨k, hk⟩ b)| ^ (4 : ℕ))) := by
        rfl
    _ =
    Probability.avg (fun y : LongCodePoint q R =>
      Probability.avg (fun b : LongCodeValue q =>
        |M (Function.update y ⟨k, hk⟩ b)| ^ (4 : ℕ))) := by
        exact longCodeNoisePairMass_rightAvg_eq_mean
          (q := q) (R := R) (ρ := ρ) hρ
          (fun y : LongCodePoint q R =>
            Probability.avg (fun b : LongCodeValue q =>
              |M (Function.update y ⟨k, hk⟩ b)| ^ (4 : ℕ)))
    _ =
    Probability.avg (fun y : LongCodePoint q R => |M y| ^ (4 : ℕ)) := by
        exact avg_avg_update_eq_avg (q := q) (R := R) ⟨k, hk⟩
          (fun y : LongCodePoint q R => |M y| ^ (4 : ℕ))

/--
Fully proved finite fallback fourth-moment bound for the product-space right
low block.  The dimension-free improvement is supplied by the q-ary
hypercontractive route.
-/
theorem longCodeDoobFiberProductRightLowBlock_sqrtFourth_le_cardPoint_mul_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (g : LongCodeRealFunc q R) :
    Real.sqrt
        ((longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductRightLowBlock
            (q := q) (R := R) γ d k hk g))
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d g ⟨k, hk⟩ := by
  let M : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ g
  let profile : ℝ :=
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d g ⟨k, hk⟩
  have hfourth_eq :
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductRightLowBlock
            (q := q) (R := R) γ d k hk g)
        =
      Probability.avg (fun y : LongCodePoint q R => |M y| ^ (4 : ℕ)) := by
    simpa [M] using
      longCodeDoobFiberProductRightLowBlock_fourthAbsMoment_eq_uniform
        (q := q) (R := R) hρ γ d k hk g
  have hM4 :
      Probability.avg (fun y : LongCodePoint q R => |M y| ^ (4 : ℕ))
        ≤
      ((Fintype.card (LongCodePoint q R) : ℝ) *
        Probability.avg (fun y : LongCodePoint q R => M y ^ (2 : ℕ))) ^ (2 : ℕ) :=
    uniformFourthAbsMoment_le_card_mul_secondMoment_sq_sq M
  have hM2 :
      Probability.avg (fun y : LongCodePoint q R => M y ^ (2 : ℕ)) ≤ profile := by
    simpa [M, profile] using
      avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
        (q := q) (R := R) γ d ⟨k, hk⟩ g
  have hprofile_nonneg : 0 ≤ profile := by
    dsimp [profile]
    exact longCodeLowDegreeLastCoordProfile_nonneg
      (q := q) (R := R) (by positivity) d g ⟨k, hk⟩
  have hcard_nonneg : 0 ≤ (Fintype.card (LongCodePoint q R) : ℝ) := by
    positivity
  have hscale :
      (Fintype.card (LongCodePoint q R) : ℝ) *
          Probability.avg (fun y : LongCodePoint q R => M y ^ (2 : ℕ))
        ≤
      (Fintype.card (LongCodePoint q R) : ℝ) * profile :=
    mul_le_mul_of_nonneg_left hM2 hcard_nonneg
  have hleft_nonneg :
      0 ≤
        (Fintype.card (LongCodePoint q R) : ℝ) *
          Probability.avg (fun y : LongCodePoint q R => M y ^ (2 : ℕ)) := by
    exact mul_nonneg hcard_nonneg (Probability.avg_nonneg fun y => sq_nonneg (M y))
  have hfourth_le :
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductRightLowBlock
            (q := q) (R := R) γ d k hk g)
        ≤
      ((Fintype.card (LongCodePoint q R) : ℝ) * profile) ^ (2 : ℕ) := by
    rw [hfourth_eq]
    exact hM4.trans (pow_le_pow_left₀ hleft_nonneg hscale 2)
  exact (Real.sqrt_le_iff).2
    ⟨mul_nonneg hcard_nonneg hprofile_nonneg, hfourth_le⟩

end

end UniqueGames.ConstantRegime
