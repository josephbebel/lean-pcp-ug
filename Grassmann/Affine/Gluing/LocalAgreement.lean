import Grassmann.Affine.Flat.Carrier
import PCP.DHK.SubspaceAgreement.AffineFunctional

/-!
# Agreement of affine functions on a flat

The type `AffineFunctional F` of affine functions on an affine flat `F`, and the fact that two
distinct such functions over a finite field `K` agree on at most a `1 / |K|` fraction of the
points of `F` (`AffineFunctional.agreement_eventProb_le_inv_card_of_ne`). Hence two affine
functions agreeing on more than a `1 / |K|` fraction are equal.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Probability

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- An affine function on the affine flat `F`, given by a constant `const` and a linear
functional `linear` on the direction of `F`: its value at `F.rep + w` is `const + linear w`
(`AffineFunctional.eval`). -/
structure AffineFunctional (F : CarrierAffFlat K V d) where
  const : K
  linear : F.dir.carrier →ₗ[K] K

namespace AffineFunctional

variable {F : CarrierAffFlat K V d}

/-- Evaluation of an affine function at a point of the flat. -/
def eval (A : AffineFunctional F) (x : F.PointSet) : K :=
  A.const + A.linear (F.dirEquivPointSet.symm x)

@[ext]
theorem ext {A B : AffineFunctional F}
    (hconst : A.const = B.const) (hlinear : A.linear = B.linear) :
    A = B := by
  cases A
  cases B
  simp_all

theorem const_or_linear_ne_of_ne {A B : AffineFunctional F} (hne : A ≠ B) :
    A.const ≠ B.const ∨ A.linear ≠ B.linear := by
  by_cases hconst : A.const = B.const
  · by_cases hlinear : A.linear = B.linear
    · exact False.elim (hne (ext hconst hlinear))
    · exact Or.inr hlinear
  · exact Or.inl hconst

/--
Two distinct affine functions on a flat agree on at most a `1 / |K|` fraction of its points.
-/
theorem agreement_eventProb_le_inv_card_of_ne
    [Fintype K] [DecidableEq K] [Fintype V]
    {A B : AffineFunctional F} (hne : A ≠ B) :
    eventProb (fun x : F.PointSet => A.eval x = B.eval x) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have hpull :
      eventProb
          (fun w : F.dir.carrier =>
            A.eval (F.dirEquivPointSet w) = B.eval (F.dirEquivPointSet w)) =
        eventProb (fun x : F.PointSet => A.eval x = B.eval x) := by
    exact Probability.eventProb_equiv F.dirEquivPointSet
      (fun w : F.dir.carrier =>
        A.eval (F.dirEquivPointSet w) = B.eval (F.dirEquivPointSet w))
      (fun x : F.PointSet => A.eval x = B.eval x)
      (by intro w; rfl)
  rw [← hpull]
  by_cases hlinear_eq : A.linear = B.linear
  · have hconst : A.const ≠ B.const := by
      intro hconst_eq
      exact hne (ext hconst_eq hlinear_eq)
    have hevent :
        (fun w : F.dir.carrier =>
          A.eval (F.dirEquivPointSet w) = B.eval (F.dirEquivPointSet w)) =
          fun _w : F.dir.carrier => False := by
      funext w
      apply propext
      constructor
      · intro h
        apply hconst
        have hconst_eq : A.const = B.const := by
          simpa [eval, hlinear_eq] using h
        exact hconst_eq
      · intro hfalse
        exact False.elim hfalse
    rw [hevent, eventProb_false]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · have hlin_sub : A.linear - B.linear ≠ 0 := sub_ne_zero.mpr hlinear_eq
    have hpoint : ∃ w : F.dir.carrier, (A.linear - B.linear) w ≠ 0 := by
      by_contra hnone
      apply hlin_sub
      ext w
      by_contra hw
      exact hnone ⟨w, hw⟩
    rcases hpoint with ⟨w₀, hw₀⟩
    have hprob := PCP.HadLintest.linearMapFiber_eventProb
      (K := K) (V := F.dir.carrier)
      (f := A.linear - B.linear) (x₀ := w₀) hw₀ (B.const - A.const)
    have hevent :
        (fun w : F.dir.carrier =>
          A.eval (F.dirEquivPointSet w) = B.eval (F.dirEquivPointSet w)) =
          fun w : F.dir.carrier => (A.linear - B.linear) w = B.const - A.const := by
      funext w
      apply propext
      constructor
      · intro h
        have hsub : A.linear w - B.linear w = B.const - A.const := by
          have h' := congrArg (fun z : K => z - A.const - B.linear w) h
          simpa [eval, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h'
        simpa [map_sub] using hsub
      · intro h
        have hsub : A.linear w - B.linear w = B.const - A.const := by
          simpa [map_sub] using h
        have hsum : A.const + A.linear w = B.const + B.linear w := by
          linear_combination hsub
        simpa [eval] using hsum
    rw [hevent, hprob]

/-- Two affine functions on a flat that agree on more than a `1 / |K|` fraction of its points are
equal. -/
theorem eq_of_agreement_gt_inv_card
    [Fintype K] [DecidableEq K] [Fintype V]
    {A B : AffineFunctional F}
    (hgt :
      1 / (Fintype.card K : ℝ) <
        eventProb (fun x : F.PointSet => A.eval x = B.eval x)) :
    A = B := by
  by_contra hne
  have hle := agreement_eventProb_le_inv_card_of_ne (K := K) (V := V) (F := F) hne
  exact not_lt_of_ge hle hgt

end AffineFunctional

end CarrierAffFlat

end

end Grassmann.Affine
