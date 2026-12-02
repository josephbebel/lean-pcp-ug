import Grassmann.Pseudorandom.ThreeWise.ZoomLevel

/-!
# Vanishing of four-correlations with a fresh zoom-level block

The analytic step of Lemma 5.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in normal-form coordinates: if one factor is a zoom level
of rank `s + t` with `t > 0` fresh coordinates and the other three factors depend only on the
first `s` coordinates, then by Lemma 3.14 the fresh factor has zero conditional average, so the
four-fold correlation is zero. The file has one version for each position of the fresh factor.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/--
Lemma 5.1 in normal form: if `0 < t` and `F` is basis-invariant, then
`E_b E_w [f₁ b * f₂ b * f₃ b * zoomLevel (s + t) n F (b, w)] = 0`, because by Lemma 3.14 the
zoom level has zero average over the fresh block `w`.
-/
theorem avg_avg_mul_mul_mul_zoomLevel_append_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₂ f₃ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * f₂ b * f₃ b * zoomLevel (s + t) n F (Fin.append b w))) =
      0 := by
  exact four_correlation_eq_zero_of_fresh_conditional_avg_zero
    (Base := HVertex (Fin s) V) (Fresh := HVertex (Fin t) V)
    (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
    (h := fun w b => zoomLevel (s + t) n F (Fin.append b w))
    (fun b => avg_zoomLevel_append_eq_zero_of_pos hF b ht)

/--
Lemma 5.1 in normal form, with the fresh zoom-level factor in the first position.
-/
theorem avg_avg_zoomLevel_append_mul_mul_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₂ f₃ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          zoomLevel (s + t) n F (Fin.append b w) * f₂ b * f₃ b * f₄ b)) =
      0 := by
  calc
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          zoomLevel (s + t) n F (Fin.append b w) * f₂ b * f₃ b * f₄ b))
        = Probability.avg (fun b : HVertex (Fin s) V =>
            Probability.avg (fun w : HVertex (Fin t) V =>
              f₂ b * f₃ b * f₄ b *
                zoomLevel (s + t) n F (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₂ f₃ f₄

/--
Lemma 5.1 in normal form, with the fresh zoom-level factor in the second position.
-/
theorem avg_avg_mul_zoomLevel_append_mul_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₃ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * zoomLevel (s + t) n F (Fin.append b w) * f₃ b * f₄ b)) =
      0 := by
  calc
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * zoomLevel (s + t) n F (Fin.append b w) * f₃ b * f₄ b))
        = Probability.avg (fun b : HVertex (Fin s) V =>
            Probability.avg (fun w : HVertex (Fin t) V =>
              f₁ b * f₃ b * f₄ b *
                zoomLevel (s + t) n F (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₁ f₃ f₄

/--
Lemma 5.1 in normal form, with the fresh zoom-level factor in the third position.
-/
theorem avg_avg_mul_mul_zoomLevel_append_mul_eq_zero_of_fresh_block
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (ht : 0 < t) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (f₁ f₂ f₄ : HVertex (Fin s) V → ℝ) :
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * f₂ b * zoomLevel (s + t) n F (Fin.append b w) * f₄ b)) =
      0 := by
  calc
    Probability.avg (fun b : HVertex (Fin s) V =>
        Probability.avg (fun w : HVertex (Fin t) V =>
          f₁ b * f₂ b * zoomLevel (s + t) n F (Fin.append b w) * f₄ b))
        = Probability.avg (fun b : HVertex (Fin s) V =>
            Probability.avg (fun w : HVertex (Fin t) V =>
              f₁ b * f₂ b * f₄ b *
                zoomLevel (s + t) n F (Fin.append b w))) := by
          apply Probability.avg_eq_of_const
          intro b
          apply Probability.avg_eq_of_const
          intro w
          ring
    _ = 0 := avg_avg_mul_mul_mul_zoomLevel_append_eq_zero_of_fresh_block ht hF f₁ f₂ f₄

end Grassmann.Pseudorandom
