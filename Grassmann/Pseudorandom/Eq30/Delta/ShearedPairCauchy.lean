import Grassmann.Pseudorandom.AppendixA.Inequalities

/-!
# Cauchy–Schwarz for a sheared additive pair

An inequality for the `Δ_{[2:m]}` Cauchy–Schwarz step of equation (30) in Khot–Minzer–Safra,
"Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The four
factors are evaluated at `p`, `q`, `p + q` and `q + shift p`, where `shift` is an arbitrary
function. Pairing the first factor with the fourth and the second with the third, both changes
of variables are translations within the fibers of a fixed `p`, so no ordering of the
coordinates is needed.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- For any `shift : A → A`, `E_q E_p |f₁ p| |f₂ q| |f₃ (p + q)| |f₄ (q + shift p)|` is at most
the product of the four `L²` norms `√E[fᵢ²]`. -/
theorem avg_sheared_add_four_abs_mul_le_sqrt_avgs
    {A : Type*} [AddCommGroup A] [Fintype A] [Nonempty A]
    (f₁ f₂ f₃ f₄ : A → ℝ) (shift : A → A) :
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ (q + shift p)|)) ≤
      Real.sqrt (Probability.avg (fun p : A => f₁ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
        Real.sqrt (Probability.avg (fun p : A => f₃ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) := by
  let left : A × A → ℝ := fun x => f₁ x.2 * f₄ (x.1 + shift x.2)
  let right : A × A → ℝ := fun x => f₂ x.1 * f₃ (x.2 + x.1)
  have hcs := avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq left right
  have hleft :
      Probability.avg (fun x : A × A => left x ^ 2) =
        Probability.avg (fun p : A => f₁ p ^ 2) *
          Probability.avg (fun q : A => f₄ q ^ 2) := by
    calc
      Probability.avg (fun x : A × A => left x ^ 2) =
          Probability.avg (fun q : A => Probability.avg (fun p : A => left (q, p) ^ 2)) :=
        avg_pair_eq_avg_avg (fun q p => left (q, p) ^ 2)
      _ = Probability.avg (fun p : A => Probability.avg (fun q : A => left (q, p) ^ 2)) :=
        Probability.avg_avg_comm _
      _ = Probability.avg (fun p : A => Probability.avg (fun q : A =>
            f₁ p ^ 2 * f₄ (q + shift p) ^ 2)) := by
        apply congrArg Probability.avg
        funext p
        apply congrArg Probability.avg
        funext q
        dsimp [left]
        ring
      _ = Probability.avg (fun p : A =>
          f₁ p ^ 2 * Probability.avg (fun q : A => f₄ q ^ 2)) := by
        apply congrArg Probability.avg
        funext p
        rw [Probability.avg_mul_left]
        exact congrArg (fun x : ℝ => f₁ p ^ 2 * x)
          (avg_add_right_eq_avg (shift p) (fun q : A => f₄ q ^ 2))
      _ = Probability.avg (fun p : A => f₁ p ^ 2) *
          Probability.avg (fun q : A => f₄ q ^ 2) :=
        avg_mul_right (fun p : A => f₁ p ^ 2)
          (Probability.avg (fun q : A => f₄ q ^ 2))
  have hright :
      Probability.avg (fun x : A × A => right x ^ 2) =
        Probability.avg (fun q : A => f₂ q ^ 2) *
          Probability.avg (fun p : A => f₃ p ^ 2) := by
    calc
      Probability.avg (fun x : A × A => right x ^ 2) =
          Probability.avg (fun q : A => Probability.avg (fun p : A => right (q, p) ^ 2)) :=
        avg_pair_eq_avg_avg (fun q p => right (q, p) ^ 2)
      _ = Probability.avg (fun q : A => Probability.avg (fun p : A =>
            f₂ q ^ 2 * f₃ (p + q) ^ 2)) := by
        apply congrArg Probability.avg
        funext q
        apply congrArg Probability.avg
        funext p
        dsimp [right]
        ring
      _ = Probability.avg (fun q : A =>
          f₂ q ^ 2 * Probability.avg (fun p : A => f₃ p ^ 2)) := by
        apply congrArg Probability.avg
        funext q
        rw [Probability.avg_mul_left]
        exact congrArg (fun x : ℝ => f₂ q ^ 2 * x)
          (avg_add_right_eq_avg q (fun p : A => f₃ p ^ 2))
      _ = Probability.avg (fun q : A => f₂ q ^ 2) *
          Probability.avg (fun p : A => f₃ p ^ 2) :=
        avg_mul_right (fun q : A => f₂ q ^ 2)
          (Probability.avg (fun p : A => f₃ p ^ 2))
  rw [hleft, hright] at hcs
  let whole := fun q : A => fun p : A =>
    |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ (q + shift p)|
  calc
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ (q + shift p)|)) =
        Probability.avg (fun x : A × A => whole x.1 x.2) :=
      (avg_pair_eq_avg_avg whole).symm
    _ = Probability.avg (fun x : A × A => |left x * right x|) := by
      apply congrArg Probability.avg
      funext x
      rcases x with ⟨q, p⟩
      dsimp [whole, left, right]
      simp only [abs_mul]
      ring
    _ ≤ Real.sqrt
          (Probability.avg (fun p : A => f₁ p ^ 2) *
            Probability.avg (fun q : A => f₄ q ^ 2)) *
        Real.sqrt
          (Probability.avg (fun q : A => f₂ q ^ 2) *
            Probability.avg (fun p : A => f₃ p ^ 2)) :=
      hcs
    _ = _ := by
      rw [Real.sqrt_mul (Probability.avg_nonneg fun _ => sq_nonneg _),
        Real.sqrt_mul (Probability.avg_nonneg fun _ => sq_nonneg _)]
      ring

end Grassmann.Pseudorandom
