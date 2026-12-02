import Grassmann.Affine.Gluing.LocalAgreement
import PCP.Composition.PaperSoundness

/-!
# Exactification for affine functions on flats

Two distinct affine functions on a flat over a finite field `K` agree on at most a `1 / |K|`
fraction of its points. Hence if a local affine function disagrees with a candidate affine
function on less than a `1 - 1 / |K|` fraction of a flat, the two are equal.
-/

namespace Grassmann.Affine

noncomputable section

namespace CarrierAffFlat
namespace AffineFunctional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/--
Two affine functions on a flat that disagree on less than a `1 - 1 / |K|` fraction of its points
are equal.
-/
theorem eq_of_disagreement_lt_one_sub_inv_card
    [Fintype K] [DecidableEq K] [Fintype V]
    {F : CarrierAffFlat K V d} {A B : AffineFunctional F}
    (hlt :
      Probability.eventProb (fun x : F.PointSet => A.eval x ≠ B.eval x) <
        1 - 1 / (Fintype.card K : ℝ)) :
    A = B := by
  classical
  have hcompl := Probability.eventProb_not_eq_one_sub
    (fun x : F.PointSet => A.eval x = B.eval x)
  have hagree :
      1 / (Fintype.card K : ℝ) <
        Probability.eventProb (fun x : F.PointSet => A.eval x = B.eval x) := by
    rw [show (fun x : F.PointSet => A.eval x ≠ B.eval x) =
        fun x : F.PointSet => ¬ A.eval x = B.eval x by
      funext x
      rfl] at hlt
    rw [hcompl] at hlt
    linarith
  exact eq_of_agreement_gt_inv_card hagree

end AffineFunctional
end CarrierAffFlat

end

end Grassmann.Affine
