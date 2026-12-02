import Grassmann.Affine.Plurality.Basic
import Grassmann.Affine.Flat.Quadrilateral
import PCP.Composition.PaperSoundness

/-!
# Affine restriction exactification

The code-distance step of the affine gluing argument. Given a global affine function
`x ↦ L x + c`, an affine function on a flat that is not its restriction disagrees with it on at
least a `1 - 1 / |K|` fraction of the flat (`local_error_eventProb_ge_one_sub_inv_card`). By
Markov's inequality, if the average point-disagreement over flats is at most `ε`, then at most an
`ε / (1 - 1 / |K|)` fraction of the flats carry a function other than the restriction
(`local_bad_eventProb_le_of_average_affine_error`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h : ℕ}

namespace AffineFunctional

/-- The restriction of the ambient affine function `x ↦ L x + c` to the flat `S`. -/
@[reducible] def ambientRestriction (S : CarrierAffFlat K V h) (L : V →ₗ[K] K) (c : K) :
    AffineFunctional S where
  const := L (rep S) + c
  linear := L.comp S.dir.carrier.subtype

@[simp]
theorem ambientRestriction_eval
    (S : CarrierAffFlat K V h) (L : V →ₗ[K] K) (c : K) (x : S.PointSet) :
    (ambientRestriction S L c).eval x = L x.1 + c := by
  unfold ambientRestriction eval
  simp [LinearMap.comp_apply]
  have hcoord : rep S + ↑(S.dirEquivPointSet.symm x) = x.1 := by
    change rep S + (x.1 - rep S) = x.1
    abel
  have hLcoord := congrArg L hcoord
  simp [map_add] at hLcoord
  linear_combination hLcoord

/--
An affine function on a flat that is not the restriction of `x ↦ L x + c` disagrees with
`L x + c` on at least a `1 - 1 / |K|` fraction of the flat's points.
-/
theorem local_error_eventProb_ge_one_sub_inv_card
    [Fintype K] [DecidableEq K] [Fintype V]
    {S : CarrierAffFlat K V h} {A : AffineFunctional S}
    (L : V →ₗ[K] K) (c : K)
    (hne : A ≠ ambientRestriction S L c) :
    1 - 1 / (Fintype.card K : ℝ) ≤
      Probability.eventProb (fun x : S.PointSet => A.eval x ≠ L x.1 + c) := by
  classical
  let B : AffineFunctional S := ambientRestriction S L c
  have heq_le :
      Probability.eventProb (fun x : S.PointSet => A.eval x = L x.1 + c) ≤
        1 / (Fintype.card K : ℝ) := by
    have hraw := agreement_eventProb_le_inv_card_of_ne (K := K) (V := V) (F := S)
      (A := A) (B := B) (by simpa [B] using hne)
    have hevent :
        (fun x : S.PointSet => A.eval x = B.eval x) =
          (fun x : S.PointSet => A.eval x = L x.1 + c) := by
      funext x
      rw [ambientRestriction_eval]
    simpa [B, hevent] using hraw
  have hnot := Probability.eventProb_not_eq_one_sub
    (fun x : S.PointSet => A.eval x = L x.1 + c)
  rw [show (fun x : S.PointSet => A.eval x ≠ L x.1 + c) =
      fun x : S.PointSet => ¬ A.eval x = L x.1 + c by
    funext x
    rfl]
  rw [hnot]
  linarith

/-- `1 - 1 / |K|` is positive for every finite field `K`. -/
theorem affineCodeThreshold_pos [Fintype K] :
    0 < 1 - 1 / (Fintype.card K : ℝ) := by
  have hcard_gt : (1 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := K))
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    positivity
  have hinv_lt : 1 / (Fintype.card K : ℝ) < 1 := by
    exact (div_lt_iff₀ hcard_pos).2 (by simpa using hcard_gt)
  linarith

/--
If the average over `h`-flats `S` of the fraction of points where `P S` differs from `L x + c` is
at most `ε`, then the fraction of flats on which `P S` is not the restriction of `L x + c` is at
most `ε / (1 - 1 / |K|)`.
-/
theorem local_bad_eventProb_le_of_average_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Fintype (CarrierAffFlat K V h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) {ε : ℝ}
    (havg :
      Probability.avg
          (fun S : CarrierAffFlat K V h =>
            Probability.eventProb (fun x : S.PointSet => (P S).eval x ≠ L x.1 + c)) ≤ ε) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      ε / (1 - 1 / (Fintype.card K : ℝ)) := by
  classical
  let threshold : ℝ := 1 - 1 / (Fintype.card K : ℝ)
  have hthreshold_pos : 0 < threshold := affineCodeThreshold_pos (K := K)
  let Bad : CarrierAffFlat K V h → Prop := fun S => P S ≠ ambientRestriction S L c
  let errProb : CarrierAffFlat K V h → ℝ :=
    fun S => Probability.eventProb (fun x : S.PointSet => (P S).eval x ≠ L x.1 + c)
  have hweighted : Probability.eventProb Bad * threshold ≤ Probability.avg errProb := by
    have hleft :
        Probability.eventProb Bad * threshold =
          Probability.avg
            (fun S : CarrierAffFlat K V h =>
              Codes.Agreement.propIndicator (Bad S) * threshold) := by
      change
        Probability.avg (fun S : CarrierAffFlat K V h => Codes.Agreement.propIndicator (Bad S)) *
            threshold =
          Probability.avg
            (fun S : CarrierAffFlat K V h =>
              Codes.Agreement.propIndicator (Bad S) * threshold)
      unfold Probability.avg
      rw [← Finset.sum_mul]
      ring
    rw [hleft]
    exact Probability.avg_le_avg' fun S => by
      by_cases hBad : Bad S
      · have hlow : threshold ≤ errProb S := by
          exact local_error_eventProb_ge_one_sub_inv_card (K := K) (V := V)
            (S := S) (A := P S) L c hBad
        simpa [Bad, errProb, threshold, Codes.Agreement.propIndicator, hBad] using hlow
      · have herr_nonneg : 0 ≤ errProb S :=
          Probability.eventProb_nonneg _
        simpa [Bad, errProb, threshold, Codes.Agreement.propIndicator, hBad] using herr_nonneg
  have hmain : Probability.eventProb Bad * threshold ≤ ε := hweighted.trans havg
  exact (le_div_iff₀ hthreshold_pos).2 (by
    simpa [Bad, threshold, mul_comm] using hmain)

end AffineFunctional

end CarrierAffFlat

end

end Grassmann.Affine
