import Grassmann.Pseudorandom.ThreeWise.MeanZero
import Grassmann.Pseudorandom.ThreeWise.PairwiseZoomLevel

/-!
# Threewise zoom-level vanishing

The analytic core of Lemma 4.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in normal-form coordinates: if one zoom-level factor
has a fresh block of positive length, then Lemma 3.14 makes its conditional average over that
block vanish, so the triple correlation is zero. The file states this with the zoom-level factor
in each of the three product positions.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/--
Normal-form vanishing for Lemma 4.5: for basis-invariant `F` and `t > 0`, the average over the
base block `b` and the fresh block `w` of `f₁ b · f₂ b · zoomLevel (s + t) n F (b ++ w)` is
zero, because Lemma 3.14 gives zero conditional average over `w`.
-/
theorem avg_avg_mul_mul_zoomLevel_append_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₂ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * f₂ b * zoomLevel (s + t) n F (Fin.append b w))) =
      0 := by
  exact triple_correlation_eq_zero_of_fresh_conditional_avg_zero
    (Base := HVertex (Fin s) V) (Fresh := HVertex (Fin t) V)
    (f₁ := f₁) (f₂ := f₂)
    (h := fun w b => zoomLevel (s + t) n F (Fin.append b w))
    (fun b => avg_zoomLevel_append_eq_zero_of_pos hF b ht)

/--
Symmetric normal-form vanishing for TR18-006 Lemma 4.5, with the fresh
zoom-level factor in the first product position.
-/
theorem avg_avg_zoomLevel_append_mul_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₂ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          zoomLevel (s + t) n F (Fin.append b w) * f₂ b * f₃ b)) =
      0 := by
  calc
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          zoomLevel (s + t) n F (Fin.append b w) * f₂ b * f₃ b))
        = Probability.avg (fun b : HVertex (Fin s) V =>
            Probability.avg (fun w : HVertex (Fin t) V =>
              f₂ b * f₃ b * zoomLevel (s + t) n F (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₂ f₃

/--
Symmetric normal-form vanishing for TR18-006 Lemma 4.5, with the fresh
zoom-level factor in the middle product position.
-/
theorem avg_avg_mul_zoomLevel_append_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * zoomLevel (s + t) n F (Fin.append b w) * f₃ b)) =
      0 := by
  calc
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * zoomLevel (s + t) n F (Fin.append b w) * f₃ b))
        = Probability.avg (fun b : HVertex (Fin s) V =>
            Probability.avg (fun w : HVertex (Fin t) V =>
              f₁ b * f₃ b * zoomLevel (s + t) n F (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₁ f₃

end Grassmann.Pseudorandom
