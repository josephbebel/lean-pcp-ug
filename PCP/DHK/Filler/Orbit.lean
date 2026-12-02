import PCP.DHK.HadLintest.FoldedPatching
import Codes.ListDecoding.LocalDecoding

/-!
# Orbit sections for homogeneous Hadamard fillers

A folded (homogeneous) filler is not an independent random word on `F^m`: all nonzero scalar
multiples of one point are tied together. This file defines orbit sections
(`HomogeneousOrbitSection`), which identify a vector space with the origin plus pairs of a
projective direction and a nonzero scalar. Given values on the directions, the section extends
them to a homogeneous word (`HomogeneousOrbitSection.extension`), and the agreement of that word
with a linear map is at most the agreement on the directions plus the mass `1 / |V|` of the
origin.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

variable {F V Dir : Type*}
variable [Field F] [AddCommMonoid V] [Module F V]

/--
A section of the nonzero scalar orbits in a vector space `V` over `F`, indexed by `Dir`.

`encode` identifies `V` with `Option (Dir × Fˣ)`: the origin is `none` (`encode_zero`), and a
nonzero vector is a direction together with a nonzero scalar. By `encode_smul`, multiplying by a
unit `a` multiplies the scalar by `a` and keeps the direction, which is what makes the extension
of direction values homogeneous.
-/
structure HomogeneousOrbitSection (F V Dir : Type*)
    [Field F] [AddCommMonoid V] [Module F V] where
  encode : V ≃ Option (Dir × Fˣ)
  encode_zero : encode 0 = none
  encode_smul :
    ∀ (a : Fˣ) (x : V),
      encode ((a : F) • x) =
        match encode x with
        | none => none
        | some du => some (du.1, a * du.2)

namespace HomogeneousOrbitSection
open Probability Codes

variable (S : HomogeneousOrbitSection F V Dir)

/-- Canonical representative of a projective direction. -/
def rep (d : Dir) : V :=
  S.encode.symm (some (d, 1))

@[simp]
theorem encode_rep (d : Dir) :
    S.encode (S.rep d) = some (d, 1) := by
  simp [rep]

/-- Decode a direction and scalar as scalar times the section representative. -/
theorem encode_symm_some (d : Dir) (u : Fˣ) :
    S.encode.symm (some (d, u)) = (u : F) • S.rep d := by
  have h :=
    congrArg S.encode.symm (S.encode_smul u (S.rep d))
  simp [rep] at h
  exact h.symm

/-- Extend direction values homogeneously to the whole vector space. -/
def extension (value : Dir → F) (x : V) : F :=
  match S.encode x with
  | none => 0
  | some du => (du.2 : F) * value du.1

@[simp]
theorem extension_zero (value : Dir → F) :
    S.extension value 0 = 0 := by
  simp [extension, S.encode_zero]

/-- The orbit extension is homogeneous with respect to scalar multiplication. -/
theorem extension_smul (value : Dir → F) :
    ∀ a : F, ∀ x : V, S.extension value (a • x) = a * S.extension value x := by
  intro a x
  by_cases ha : a = 0
  · subst a
    simp [extension, S.encode_zero]
  · let au : Fˣ := Units.mk0 a ha
    have hsmul := S.encode_smul au x
    have hax : a • x = (au : F) • x := by
      simp [au]
    unfold extension
    rw [hax]
    rw [hsmul]
    cases hx : S.encode x with
    | none =>
        simp
    | some du =>
        rcases du with ⟨d, u⟩
        simp [au, mul_assoc]

/-- On `HadAmbient F m`, the orbit extension of any direction values is a `HomogeneousWord`. -/
theorem extension_homogeneous_hadAmbient
    {m : ℕ} (S : HomogeneousOrbitSection F (HadAmbient F m) Dir)
    (value : Dir → F) :
    HomogeneousWord (S.extension value) := by
  exact S.extension_smul value

/-- The direction values agree with the linear functional `L` at the representative of `d`. -/
def directionAgrees (value : Dir → F) (L : V →ₗ[F] F) (d : Dir) : Prop :=
  value d = L (S.rep d)

/--
On a nonzero orbit fiber, agreement of the homogeneous extension with a linear
map is equivalent to agreement of the underlying direction value.
-/
theorem extension_eq_linear_iff_of_encode_eq_some
    (value : Dir → F) (L : V →ₗ[F] F) {x : V} {d : Dir} {u : Fˣ}
    (hx : S.encode x = some (d, u)) :
    S.extension value x = L x ↔ S.directionAgrees value L d := by
  have hx_decode : x = S.encode.symm (some (d, u)) := by
    rw [← hx]
    simp
  have hx_rep : x = (u : F) • S.rep d := by
    rw [hx_decode, S.encode_symm_some]
  constructor
  · intro h
    unfold extension at h
    rw [hx] at h
    unfold directionAgrees
    rw [hx_rep, map_smul] at h
    exact mul_left_cancel₀ u.ne_zero h
  · intro h
    unfold extension
    rw [hx, hx_rep, map_smul]
    change (u : F) * value d = (u : F) * L (S.rep d)
    rw [h]

/--
The probability that the homogeneous extension agrees with `L`, computed on
`Option (Dir × Fˣ)` through the encoding.
-/
theorem extension_agreement_eventProb_eq_option
    [Fintype V] [Fintype Dir] [Fintype Fˣ]
    (value : Dir → F) (L : V →ₗ[F] F) :
    eventProb (fun x : V => S.extension value x = L x) =
      eventProb (fun o : Option (Dir × Fˣ) =>
        match o with
        | none => True
        | some du => S.directionAgrees value L du.1) := by
  classical
  refine eventProb_equiv S.encode
    (fun x : V => S.extension value x = L x)
    (fun o : Option (Dir × Fˣ) =>
      match o with
      | none => True
      | some du => S.directionAgrees value L du.1) ?_
  intro x
  cases hx : S.encode x with
  | none =>
      constructor
      · intro _h
        trivial
      · intro _h
        have hx0 : x = 0 := by
          have hdecode : x = S.encode.symm none := by
            rw [← hx]
            simp
          have hzero : S.encode.symm none = 0 := by
            have h := congrArg S.encode.symm S.encode_zero
            simpa using h.symm
          exact hdecode.trans hzero
        rw [hx0]
        simp [extension, S.encode_zero]
  | some du =>
      rcases du with ⟨d, u⟩
      exact S.extension_eq_linear_iff_of_encode_eq_some value L hx

/--
For any event `E` on directions, the uniform probability on `Option (Dir × Fˣ)` of
`none` or of a pair whose direction satisfies `E` is at most the mass of the origin plus the
probability of `E`.
-/
theorem option_direction_eventProb_le_origin_add_direction
    [Fintype Dir] [Nonempty Dir] [Fintype Fˣ]
    (E : Dir → Prop) :
    eventProb (fun o : Option (Dir × Fˣ) =>
        match o with
        | none => True
        | some du => E du.1) ≤
      1 / (Fintype.card (Option (Dir × Fˣ)) : ℝ) + eventProb E := by
  classical
  unfold eventProb Probability.avg
  change
    (∑ o : Option (Dir × Fˣ),
        Agreement.propIndicator
          (match o with
          | none => True
          | some du => E du.1)) /
        (Fintype.card (Option (Dir × Fˣ)) : ℝ) ≤
      1 / (Fintype.card (Option (Dir × Fˣ)) : ℝ) +
        (∑ d : Dir, Agreement.propIndicator (E d)) / (Fintype.card Dir : ℝ)
  have hcard_option_pos :
      (0 : ℝ) < Fintype.card (Option (Dir × Fˣ)) := by
    exact_mod_cast Fintype.card_pos
  have hcard_dir_pos : (0 : ℝ) < Fintype.card Dir := by
    exact_mod_cast Fintype.card_pos
  have hcard_option_ne :
      (Fintype.card (Option (Dir × Fˣ)) : ℝ) ≠ 0 :=
    ne_of_gt hcard_option_pos
  have hcard_dir_ne : (Fintype.card Dir : ℝ) ≠ 0 :=
    ne_of_gt hcard_dir_pos
  have hsum_prod :
      (∑ x : Dir × Fˣ, Agreement.propIndicator (E x.1)) =
        (Fintype.card Fˣ : ℝ) *
          ∑ d : Dir, Agreement.propIndicator (E d) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hsum_option :
      (∑ o : Option (Dir × Fˣ),
          Agreement.propIndicator
            (match o with
              | none => True
              | some du => E du.1)) =
        1 + (Fintype.card Fˣ : ℝ) *
          ∑ d : Dir, Agreement.propIndicator (E d) := by
    rw [Fintype.sum_option]
    rw [hsum_prod]
    simp [Agreement.propIndicator]
  rw [hsum_option]
  have hunit_dir_card_le_option :
      (Fintype.card Fˣ : ℝ) * (Fintype.card Dir : ℝ) ≤
        (Fintype.card (Option (Dir × Fˣ)) : ℝ) := by
    rw [Fintype.card_option, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    nlinarith
  have hsum_nonneg :
      0 ≤ ∑ d : Dir, Agreement.propIndicator (E d) := by
    exact Finset.sum_nonneg fun d _hd => by
      unfold Agreement.propIndicator
      by_cases hd : E d <;> simp [hd]
  have hdir_part :
      ((Fintype.card Fˣ : ℝ) *
          ∑ d : Dir, Agreement.propIndicator (E d)) /
          (Fintype.card (Option (Dir × Fˣ)) : ℝ) ≤
        (∑ d : Dir, Agreement.propIndicator (E d)) /
          (Fintype.card Dir : ℝ) := by
    field_simp [hcard_option_ne, hcard_dir_ne]
    nlinarith [hunit_dir_card_le_option, hsum_nonneg]
  calc
    (1 + (Fintype.card Fˣ : ℝ) *
          ∑ d : Dir, Agreement.propIndicator (E d)) /
        (Fintype.card (Option (Dir × Fˣ)) : ℝ)
        =
      1 / (Fintype.card (Option (Dir × Fˣ)) : ℝ) +
        ((Fintype.card Fˣ : ℝ) *
          ∑ d : Dir, Agreement.propIndicator (E d)) /
            (Fintype.card (Option (Dir × Fˣ)) : ℝ) := by
          ring
    _ ≤
      1 / (Fintype.card (Option (Dir × Fˣ)) : ℝ) +
        (∑ d : Dir, Agreement.propIndicator (E d)) /
          (Fintype.card Dir : ℝ) := by
          linarith

/--
The agreement of the homogeneous extension of `value` with any linear map `L` is at most
`1 / |V|` plus the fraction of directions on which `value` agrees with `L`.
-/
theorem extension_linearAgreementProb_le_origin_add_directionAgreement
    [Fintype V] [Fintype Dir] [Nonempty Dir] [Fintype Fˣ]
    (value : Dir → F) (L : V →ₗ[F] F) :
    linearAgreementProb (S.extension value) L ≤
      1 / (Fintype.card V : ℝ) + eventProb (S.directionAgrees value L) := by
  rw [linearAgreementProb]
  have h := S.extension_agreement_eventProb_eq_option value L
  rw [h]
  have hcard :
      Fintype.card (Option (Dir × Fˣ)) = Fintype.card V :=
    (Fintype.card_congr S.encode.symm)
  simpa [hcard] using
    option_direction_eventProb_le_origin_add_direction
      (F := F) (Dir := Dir) (S.directionAgrees value L)

end HomogeneousOrbitSection

end HadLintest

end

end PCP.DHK
