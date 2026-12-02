import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import PCP.MRLowDegree.Section5.CharacterLineVariance

/-!
# Character frequencies for subfield-direction line samplers

Every additive character of `F^m` is `x ↦ χ(ξ · x)` for a unique frequency vector `ξ ∈ F^m`,
where `χ` is a fixed primitive additive character of `F` (`finiteFieldLinearAddChar_surjective`,
`finiteFieldLinearAddChar_injective`).  Its restriction to the `F`-line spanned by a
`K`-direction `y` is trivial exactly when `ξ · y = 0`
(`finiteFieldLinearAddChar_subfieldLine_active_iff`).  This inhabits
`SubfieldCharacterFrequencyData` (`subfieldCharacterFrequencyData`), and gives the line-variance
bound `subfieldCenteredLineVariance_le_eventProb_div_card` for the subfield line sampler of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, §5.
-/

namespace PCP.MRLowDegree
section
open DHK


open scoped BigOperators
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Fintype F] [Algebra K F]

/-- Dot product as an additive monoid homomorphism on `F^m`. -/
def finiteFieldDotAddMonoidHom {m : ℕ} (ξ : Fin m → F) : (Fin m → F) →+ F where
  toFun x := ∑ i : Fin m, ξ i * x i
  map_zero' := by
    simp
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]

/-- The finite-field additive character attached to a frequency vector. -/
def finiteFieldLinearAddChar {m : ℕ} (ξ : Fin m → F) :
    AddChar (Fin m → F) ℂ :=
  (AddChar.FiniteField.primitiveChar_to_Complex F).compAddMonoidHom
    (finiteFieldDotAddMonoidHom ξ)

/-- A coordinate vector in `F^m`. -/
def coordinateVector {m : ℕ} (i : Fin m) (a : F) : Fin m → F :=
  Function.update 0 i a

omit [Fintype F] in
/-- Dotting against a coordinate vector extracts the corresponding coefficient. -/
theorem finiteFieldDotAddMonoidHom_coordinateVector
    {m : ℕ} (ξ : Fin m → F) (i : Fin m) (a : F) :
    finiteFieldDotAddMonoidHom ξ (coordinateVector i a) = ξ i * a := by
  classical
  unfold finiteFieldDotAddMonoidHom coordinateVector
  change (∑ j : Fin m, ξ j * Function.update (0 : Fin m → F) i a j) = ξ i * a
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    simp [Function.update_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem finiteFieldLinearAddChar_injective {m : ℕ} :
    Function.Injective (finiteFieldLinearAddChar (F := F) (m := m)) := by
  classical
  intro ξ η hξη
  ext i
  by_contra hne
  have hshift :
      (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift (ξ i - η i) = 1 := by
    ext t
    have hcoord := DFunLike.congr_fun hξη (coordinateVector i t)
    simp [finiteFieldLinearAddChar, finiteFieldDotAddMonoidHom_coordinateVector] at hcoord
    rw [AddChar.mulShift_apply]
    have hsub : (ξ i - η i) * t = ξ i * t - η i * t := by ring
    rw [hsub, AddChar.map_sub_eq_div, hcoord]
    exact div_self ((AddChar.FiniteField.primitiveChar_to_Complex F).val_isUnit (η i * t)).ne_zero
  exact (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F (sub_ne_zero.mpr hne)) hshift

theorem finiteFieldLinearAddChar_surjective {m : ℕ} :
    Function.Surjective (finiteFieldLinearAddChar (F := F) (m := m)) := by
  classical
  exact
    ((Fintype.bijective_iff_injective_and_card
      (finiteFieldLinearAddChar (F := F) (m := m))).2
        ⟨finiteFieldLinearAddChar_injective (F := F) (m := m), AddChar.card_eq.symm⟩).2

/-- The frequency vector representing an additive character on `F^m`. -/
def finiteFieldCharacterFrequency {m : ℕ}
    (ψ : AddChar (Fin m → F) ℂ) : Fin m → F :=
  Classical.choose (finiteFieldLinearAddChar_surjective (F := F) ψ)

theorem finiteFieldLinearAddChar_characterFrequency {m : ℕ}
    (ψ : AddChar (Fin m → F) ℂ) :
    finiteFieldLinearAddChar (F := F) (finiteFieldCharacterFrequency (F := F) ψ) = ψ :=
  Classical.choose_spec (finiteFieldLinearAddChar_surjective (F := F) ψ)

theorem finiteFieldLinearAddChar_zero {m : ℕ} :
    finiteFieldLinearAddChar (F := F) (m := m) 0 = 0 := by
  ext x
  simp [finiteFieldLinearAddChar, finiteFieldDotAddMonoidHom]

theorem finiteFieldCharacterFrequency_ne_zero {m : ℕ}
    {ψ : AddChar (Fin m → F) ℂ} (hψ : ψ ≠ 0) :
    finiteFieldCharacterFrequency (F := F) ψ ≠ 0 := by
  intro hfreq
  apply hψ
  rw [← finiteFieldLinearAddChar_characterFrequency (F := F) ψ, hfreq]
  exact finiteFieldLinearAddChar_zero (F := F) (m := m)

/--
Restricting the frequency character to the subfield-direction line gives the
one-dimensional primitive character with multiplier equal to the subfield dot
product.
-/
theorem finiteFieldLinearAddChar_comp_subfieldLineMap
    {m : ℕ} (ξ : Fin m → F) (y : Fin m → K) :
    (finiteFieldLinearAddChar (F := F) ξ).compAddMonoidHom
        (subfieldLineMap (K := K) (F := F) m y) =
      (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift
        (∑ i : Fin m, ξ i * algebraMap K F (y i)) := by
  ext t
  simp [finiteFieldLinearAddChar, finiteFieldDotAddMonoidHom, subfieldLineMap,
    AddChar.mulShift_apply, Finset.mul_sum, mul_left_comm, mul_comm]

theorem finiteFieldLinearAddChar_subfieldLine_active_iff
    {m : ℕ} (ξ : Fin m → F) (y : Fin m → K) :
    lineDirectionCharacterActive
        (fun y : Fin m → K => subfieldLineMap (K := K) (F := F) m y)
        (finiteFieldLinearAddChar (F := F) ξ) y ↔
      (∑ i : Fin m, ξ i * algebraMap K F (y i)) = 0 := by
  rw [lineDirectionCharacterActive, finiteFieldLinearAddChar_comp_subfieldLineMap]
  constructor
  · intro h
    by_contra hdot
    exact (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F hdot) h
  · intro h
    rw [h]
    ext t
    simp

/-- The character-frequency data for the subfield line sampler, given by
`finiteFieldCharacterFrequency`. -/
def subfieldCharacterFrequencyData (m : ℕ) :
    SubfieldCharacterFrequencyData (K := K) (F := F) m where
  freq ψ := finiteFieldCharacterFrequency (F := F) ψ
  freq_ne_zero ψ hψ := finiteFieldCharacterFrequency_ne_zero (F := F) hψ
  active_iff_dot_zero ψ y hψ := by
    have hiff :=
      finiteFieldLinearAddChar_subfieldLine_active_iff
      (K := K) (F := F) (finiteFieldCharacterFrequency (F := F) ψ) y
    simpa [finiteFieldLinearAddChar_characterFrequency (F := F) ψ] using hiff

/--
Centered line variance of the subfield-direction sampler: for every event `A ⊆ F^m`, the mean
over a uniform direction `y ∈ K^m` and base point `z ∈ F^m` of `|E_{t ∈ F}[1_A(z + t y) - μ]|²`
is at most `Pr[A] / |K|`, where `μ = Pr[A]`.
-/
theorem subfieldCenteredLineVariance_le_eventProb_div_card
    [Fintype K] [DecidableEq F] {m : ℕ} (A : (Fin m → F) → Prop) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          Complex.normSq
            (affineLineAverage (complexCenteredEventIndicator A)
              (subfieldLineMap (K := K) (F := F) m sample.1) sample.2)) ≤
      eventProb A / (Fintype.card K : ℝ) :=
  (subfieldCharacterFrequencyData (K := K) (F := F) m).centeredLineVariance_le_eventProb_div_card A

end

end
end PCP.MRLowDegree
