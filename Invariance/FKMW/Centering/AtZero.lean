import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Centering.Basic
open Finset

/-!
# Centering the test function at zero

The slice average of `centeredAtZero ψ ∘ g` (that is, of `ψ - ψ 0` composed with `g`) is the slice
average of `ψ ∘ g` minus `ψ 0`. This lets the invariance principle of Filmus–Kindler–Mossel–Wimmer
be proved for test functions with `ψ 0 = 0` and transferred to general `ψ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

variable {n r : ℕ}

lemma sliceAvgBool_centeredAtZero_eq_sub_const
    (hrn : r ≤ n) (ψ : ℝ → ℝ) (g : (Fin n → Bool) → ℝ) :
    sliceAvgBool n r (fun x => centeredAtZero ψ (g x)) =
      sliceAvgBool n r (fun x => ψ (g x)) - ψ 0 := by
  classical
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  have hcard_ne : Fintype.card (Slice n r) ≠ 0 := by
    exact Nat.ne_of_gt Fintype.card_pos
  -- Nonempty slice, so `sliceAvgBool` is an `avg`.
  unfold sliceAvgBool
  simp only [hrn, dite_true, hcard_ne, dite_false]
  simpa [centeredAtZero, sub_eq_add_neg] using
    (avg_sub_const (f := fun S : Slice n r => ψ (g (fun i => i ∈ S.1))) (c := ψ 0))

end

end

end

