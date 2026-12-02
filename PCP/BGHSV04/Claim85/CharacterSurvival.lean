import PCP.LDT.Fourier.IndicatorEnergy
import PCP.LDT.Sampling
import PCP.MRLowDegree.Section5.CharacterFrequency

/-!
# Claim 8.5: survival of characters under a small-bias direction sampler

Appendix B.3 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity,
Shorter PCPs and Applications to Coding*, bounds the deviation of line densities by first bounding,
for each nonzero character `ψ` of `F^m`, the probability that `ψ` is constant on the line through a
random direction. This file proves that step for a finite direction sampler `direction : Y → F^m`
that is `λ`-biased (`finiteFieldSmallBias`): `ψ` survives with probability at most `1/|F| + λ`
(`finiteFieldAddChar_active_eventProb_le_of_smallBias`), and consequently the centred line average
of an event `A` has mean square at most `Pr[A] · (1/|F| + λ)`
(`finiteFieldSmallBiasCenteredLineVariance_le`).
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree
open DHK
open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- The direction sampler `direction : Y → F^m` is `λ`-biased: for every nonzero `ξ`, the average
over `y` of the linear character `y ↦ ψ(⟨ξ, direction y⟩)` has norm at most `λ`. -/
def finiteFieldSmallBias {m : ℕ} (direction : Y → (Fin m → F)) (lambda : ℝ) : Prop :=
  ∀ ξ : Fin m → F, ξ ≠ 0 →
    ‖complexAvg (fun y : Y => finiteFieldLinearAddChar (F := F) ξ (direction y))‖ ≤ lambda

omit [DecidableEq F] in
theorem finiteFieldLinearAddChar_smul_apply_dot {m : ℕ}
    (a : F) (ξ y : Fin m → F) :
    finiteFieldLinearAddChar (F := F) (a • ξ) y =
      (AddChar.FiniteField.primitiveChar_to_Complex F)
        (a * finiteFieldDotAddMonoidHom ξ y) := by
  change (AddChar.FiniteField.primitiveChar_to_Complex F)
      (finiteFieldDotAddMonoidHom (a • ξ) y) =
    (AddChar.FiniteField.primitiveChar_to_Complex F)
      (a * finiteFieldDotAddMonoidHom ξ y)
  congr 1
  unfold finiteFieldDotAddMonoidHom
  simp only [Pi.smul_apply, smul_eq_mul]
  change (∑ i : Fin m, a * ξ i * y i) = a * ∑ i : Fin m, ξ i * y i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem complex_indicator_dot_eq_character_sum {m : ℕ}
    (ξ y : Fin m → F) :
    (if finiteFieldDotAddMonoidHom ξ y = 0 then (1 : ℂ) else 0) =
      (1 / (Fintype.card F : ℂ)) *
        ∑ a : F,
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ y) := by
  classical
  have hsum := AddChar.sum_mulShift
    (R := F) (R' := ℂ)
    (ψ := AddChar.FiniteField.primitiveChar_to_Complex F)
    (finiteFieldDotAddMonoidHom ξ y)
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
  rw [hsum]
  by_cases hdot : finiteFieldDotAddMonoidHom ξ y = 0
  · simp [hdot, Fintype.card_ne_zero]
  · simp [hdot]

omit [Nonempty Y] in
theorem complexAvg_indicator_dot_eq_character_averages {m : ℕ}
    (direction : Y → (Fin m → F)) (ξ : Fin m → F) :
    complexAvg (fun y : Y =>
      if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℂ) else 0) =
      (1 / (Fintype.card F : ℂ)) *
        ∑ a : F, complexAvg (fun y : Y =>
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ (direction y))) := by
  classical
  calc
    complexAvg (fun y : Y =>
        if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℂ) else 0) =
        complexAvg (fun y : Y =>
          (1 / (Fintype.card F : ℂ)) *
            ∑ a : F,
              (AddChar.FiniteField.primitiveChar_to_Complex F)
                (a * finiteFieldDotAddMonoidHom ξ (direction y))) := by
          apply congrArg complexAvg
          funext y
          exact complex_indicator_dot_eq_character_sum ξ (direction y)
    _ = (1 / (Fintype.card F : ℂ)) *
        complexAvg (fun y : Y => ∑ a : F,
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ (direction y))) := by
          rw [complexAvg.const_mul]
    _ = (1 / (Fintype.card F : ℂ)) *
        ∑ a : F, complexAvg (fun y : Y =>
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ (direction y))) := by
          rw [complexAvg.sum]

omit [Fintype F] in
theorem eventProb_dot_eq_complexAvg_re {m : ℕ}
    (direction : Y → (Fin m → F)) (ξ : Fin m → F) :
    eventProb (fun y : Y => finiteFieldDotAddMonoidHom ξ (direction y) = 0) =
      (complexAvg (fun y : Y =>
        if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℂ) else 0)).re := by
  unfold eventProb Probability.avg complexAvg
  have hsum :
      (∑ y : Y, if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℂ) else 0) =
        ((∑ y : Y, if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℝ) else 0) : ℂ) := by
    calc
      (∑ y : Y, if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℂ) else 0) =
          ∑ y : Y, ((if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℝ) else 0) : ℂ) := by
            apply Finset.sum_congr rfl
            intro y _hy
            by_cases h : finiteFieldDotAddMonoidHom ξ (direction y) = 0 <;> simp [h]
      _ = ((∑ y : Y, if finiteFieldDotAddMonoidHom ξ (direction y) = 0 then (1 : ℝ) else 0) : ℂ) := by
            rfl
  rw [hsum]
  rw [Complex.div_re]
  rw [Complex.re_sum, Complex.im_sum]
  have hsum_re' :
      (∑ x : Y, (if finiteFieldDotAddMonoidHom ξ (direction x) = 0 then ((1 : ℝ) : ℂ) else 0).re) =
        ∑ x : Y, if finiteFieldDotAddMonoidHom ξ (direction x) = 0 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases h : finiteFieldDotAddMonoidHom ξ (direction x) = 0 <;> simp [h]
  have hsum_im' :
      (∑ x : Y, (if finiteFieldDotAddMonoidHom ξ (direction x) = 0 then ((1 : ℝ) : ℂ) else 0).im) = 0 := by
    rw [show (0 : ℝ) = ∑ _x : Y, (0 : ℝ) by simp]
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases h : finiteFieldDotAddMonoidHom ξ (direction x) = 0 <;> simp [h]
  rw [hsum_re', hsum_im']
  have hcardY : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Y))
  norm_num [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  field_simp [hcardY]
  have hcard_filter :
      ((Finset.univ : Finset Y).filter
          (fun x : Y => finiteFieldDotAddMonoidHom ξ (direction x) = 0)).card =
        ∑ x : Y, if finiteFieldDotAddMonoidHom ξ (direction x) = 0 then 1 else 0 := by
    rw [Finset.card_filter]
  exact_mod_cast hcard_filter.symm

omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
theorem finiteFieldLinearAddChar_active_iff_dot_zero {m : ℕ}
    (direction : Y → (Fin m → F)) (ξ : Fin m → F) (y : Y) :
    lineDirectionCharacterActive
        (fun z : Y => subfieldLineMap m (direction z))
        (finiteFieldLinearAddChar (F := F) ξ) y ↔
      finiteFieldDotAddMonoidHom ξ (direction y) = 0 := by
  have h := finiteFieldLinearAddChar_subfieldLine_active_iff
    (K := F) (F := F) ξ (direction y)
  unfold lineDirectionCharacterActive at h ⊢
  simpa [finiteFieldDotAddMonoidHom] using h

/-- For a `λ`-biased sampler and a nonzero linear character `ξ`, the character is constant on the
line through a random direction with probability at most `1/|F| + λ`. -/
theorem finiteFieldLinearAddChar_active_eventProb_le_of_smallBias {m : ℕ}
    (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda)
    (ξ : Fin m → F) (hξ : ξ ≠ 0) :
    eventProb (fun y : Y =>
        lineDirectionCharacterActive
          (fun z : Y => subfieldLineMap m (direction z))
          (finiteFieldLinearAddChar (F := F) ξ) y) ≤
      1 / (Fintype.card F : ℝ) + lambda := by
  classical
  have hactive :
      (fun y : Y =>
        lineDirectionCharacterActive
          (fun z : Y => subfieldLineMap m (direction z))
          (finiteFieldLinearAddChar (F := F) ξ) y) =
        (fun y : Y => finiteFieldDotAddMonoidHom ξ (direction y) = 0) := by
    funext y
    exact propext (finiteFieldLinearAddChar_active_iff_dot_zero direction ξ y)
  rw [hactive, eventProb_dot_eq_complexAvg_re direction ξ]
  rw [complexAvg_indicator_dot_eq_character_averages direction ξ]
  rw [Complex.mul_re]
  rw [Complex.div_re]
  rw [Complex.re_sum, Complex.im_sum]
  norm_num [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  have hterm (a : F) :
      complexAvg (fun y : Y =>
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ (direction y))) =
        complexAvg (fun y : Y =>
          finiteFieldLinearAddChar (F := F) (a • ξ) (direction y)) := by
    apply congrArg complexAvg
    funext y
    symm
    exact finiteFieldLinearAddChar_smul_apply_dot a ξ (direction y)
  have hterm_re (a : F) :
      (complexAvg (fun y : Y =>
        (AddChar.FiniteField.primitiveChar_to_Complex F)
          (a * finiteFieldDotAddMonoidHom ξ (direction y)))).re ≤
        if a = 0 then (1 : ℝ) else lambda := by
    by_cases ha : a = 0
    · subst a
      simp [complexAvg, Fintype.card_ne_zero]
    · rw [hterm]
      have hsmul : a • ξ ≠ 0 := by
        intro h
        rcases (smul_eq_zero.mp h) with ha0 | hxi0
        · exact ha ha0
        · exact hξ hxi0
      simpa [ha] using (Complex.re_le_norm _).trans (hsmall (a • ξ) hsmul)
  have hsum_bound :
      (∑ a : F,
        (complexAvg (fun y : Y =>
          (AddChar.FiniteField.primitiveChar_to_Complex F)
            (a * finiteFieldDotAddMonoidHom ξ (direction y)))).re) ≤
        ∑ a : F, if a = 0 then (1 : ℝ) else lambda := by
    apply Finset.sum_le_sum
    intro a _ha
    exact hterm_re a
  have hsum_if :
      (∑ a : F, if a = 0 then (1 : ℝ) else lambda) =
        1 + ((Fintype.card F : ℝ) - 1) * lambda := by
    let g : F → ℝ := fun a => if a = 0 then 1 else lambda
    have hmem : (0 : F) ∈ (Finset.univ : Finset F) := Finset.mem_univ 0
    have herase :
        (∑ a ∈ (Finset.univ : Finset F).erase 0, g a) =
          ∑ a ∈ (Finset.univ : Finset F).erase 0, lambda := by
      apply Finset.sum_congr rfl
      intro a ha
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      simp [g, hne]
    rw [show (∑ a : F, if a = 0 then (1 : ℝ) else lambda) =
      ∑ a ∈ (Finset.univ : Finset F), g a by rfl]
    rw [← Finset.sum_erase_add (Finset.univ : Finset F) g hmem]
    rw [herase]
    have hcard1 : 1 ≤ Fintype.card F := by
      exact Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := F))
    simp [g, Finset.card_erase_of_mem hmem, nsmul_eq_mul, Nat.cast_sub hcard1]
    ring
  calc
    (↑(Fintype.card F))⁻¹ *
        ∑ i,
          (complexAvg (fun y : Y =>
              (AddChar.FiniteField.primitiveChar_to_Complex F)
                (i * finiteFieldDotAddMonoidHom ξ (direction y)))).re ≤
      (↑(Fintype.card F))⁻¹ *
        ∑ a : F, if a = 0 then (1 : ℝ) else lambda := by
          exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ ≤ (↑(Fintype.card F))⁻¹ + lambda := by
      rw [hsum_if]
      have hcardF : (Fintype.card F : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero (α := F))
      have hcardFpos : (0 : ℝ) < Fintype.card F := by
        exact_mod_cast Fintype.card_pos
      field_simp [hcardF]
      nlinarith

/-- For a `λ`-biased sampler, every nonzero additive character `ψ` of `F^m` is constant on the line
through a random direction with probability at most `1/|F| + λ`. -/
theorem finiteFieldAddChar_active_eventProb_le_of_smallBias {m : ℕ}
    (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda)
    (ψ : AddChar (Fin m → F) ℂ) (hψ : ψ ≠ 0) :
    eventProb (fun y : Y =>
        lineDirectionCharacterActive
          (fun z : Y => subfieldLineMap m (direction z)) ψ y) ≤
      1 / (Fintype.card F : ℝ) + lambda := by
  classical
  let ξ := finiteFieldCharacterFrequency (F := F) ψ
  have hξ : ξ ≠ 0 := finiteFieldCharacterFrequency_ne_zero (F := F) hψ
  have hrepr : finiteFieldLinearAddChar (F := F) ξ = ψ := by
    exact finiteFieldLinearAddChar_characterFrequency (F := F) ψ
  rw [← hrepr]
  exact finiteFieldLinearAddChar_active_eventProb_le_of_smallBias
    direction lambda hsmall hlambda ξ hξ

/-- For a `λ`-biased sampler, the squared norm of the centred indicator of `A` averaged over a
random line (random direction, random base point) has mean at most `Pr[A] · (1/|F| + λ)`. -/
theorem finiteFieldSmallBiasCenteredLineVariance_le {m : ℕ}
    (A : (Fin m → F) → Prop) (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda) :
    Probability.avg
        (fun sample : Y × (Fin m → F) =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (subfieldLineMap m (direction sample.1))
              sample.2)) ≤
      eventProb A * (1 / (Fintype.card F : ℝ) + lambda) := by
  apply ustAvg_normSq_affineLineAverage_centeredEventIndicator_le_mul_of_survival
    (A := A)
    (L := fun y : Y => subfieldLineMap m (direction y))
    (κ := 1 / (Fintype.card F : ℝ) + lambda)
    (μ := eventProb A)
  · positivity
  · intro ψ hψ
    exact finiteFieldAddChar_active_eventProb_le_of_smallBias
      direction lambda hsmall hlambda ψ hψ
  · exact characterEnergy_centeredEventIndicator_le_eventProb A

end
end
end PCP.BGHSV04
