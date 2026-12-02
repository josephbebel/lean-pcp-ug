import Grassmann.Pseudorandom.Eq30.Delta.ShearedPairCauchy

/-!
# Cauchy–Schwarz for an additive pair with a fiber-invariant fourth factor

An inequality used in the `Δ_{[2:m]}` Cauchy–Schwarz step of equation (30) in Khot–Minzer–Safra,
"Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006), once the
squared `M₄` factor has been averaged over `Ψ_{7b}`. The fourth square mass need not be a
translate of a single function: it suffices that its average over `q` is the same for every
`p`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- For nonnegative `second` and `fourth` such that `E_q fourth p q` does not depend on `p`,
`E_q E_p |first p| √(second q) |third (p + q)| √(fourth p q)` is at most
`√E[first²] · √E[second] · √E[third²] · √(E_q fourth 0 q)`. The proof is Cauchy–Schwarz on
`A × A`, pairing the first factor with the fourth and the second with the third. -/
theorem avg_add_four_sqrt_fiber_le_sqrt_avgs
    {A : Type*} [AddCommGroup A] [Fintype A] [Nonempty A]
    (first third second : A → ℝ) (fourth : A → A → ℝ)
    (hsecond : ∀ q, 0 ≤ second q)
    (hfourth : ∀ p q, 0 ≤ fourth p q)
    (hfourthAvg :
      ∀ p, Probability.avg (fun q => fourth p q) = Probability.avg (fun q => fourth 0 q)) :
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |first p| * Real.sqrt (second q) *
          |third (p + q)| * Real.sqrt (fourth p q))) ≤
      Real.sqrt (Probability.avg (fun p : A => first p ^ 2)) *
        Real.sqrt (Probability.avg second) *
        Real.sqrt (Probability.avg (fun q : A => third q ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => fourth 0 q)) := by
  let left : A × A → ℝ :=
    fun x => first x.2 * Real.sqrt (fourth x.2 x.1)
  let right : A × A → ℝ :=
    fun x => Real.sqrt (second x.1) * third (x.2 + x.1)
  have hcs := avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq left right
  have hleft :
      Probability.avg (fun x : A × A => left x ^ 2) =
        Probability.avg (fun p : A => first p ^ 2) *
          Probability.avg (fun q : A => fourth 0 q) := by
    calc
      Probability.avg (fun x : A × A => left x ^ 2) =
          Probability.avg (fun q : A => Probability.avg (fun p : A => left (q, p) ^ 2)) :=
        avg_pair_eq_avg_avg (fun q p => left (q, p) ^ 2)
      _ = Probability.avg (fun p : A => Probability.avg (fun q : A => left (q, p) ^ 2)) :=
        Probability.avg_avg_comm _
      _ = Probability.avg (fun p : A =>
          first p ^ 2 * Probability.avg (fun q : A => fourth p q)) := by
        apply congrArg Probability.avg
        funext p
        calc
          Probability.avg (fun q : A => left (q, p) ^ 2) =
              Probability.avg (fun q : A => first p ^ 2 * fourth p q) := by
            apply congrArg Probability.avg
            funext q
            dsimp [left]
            rw [mul_pow, Real.sq_sqrt (hfourth p q)]
          _ = first p ^ 2 * Probability.avg (fun q : A => fourth p q) :=
            Probability.avg_mul_left (first p ^ 2) (fun q : A => fourth p q)
      _ = Probability.avg (fun p : A =>
          first p ^ 2 * Probability.avg (fun q : A => fourth 0 q)) := by
        apply congrArg Probability.avg
        funext p
        rw [hfourthAvg p]
      _ = Probability.avg (fun p : A => first p ^ 2) *
          Probability.avg (fun q : A => fourth 0 q) :=
        avg_mul_right (fun p : A => first p ^ 2)
          (Probability.avg (fun q : A => fourth 0 q))
  have hright :
      Probability.avg (fun x : A × A => right x ^ 2) =
        Probability.avg second * Probability.avg (fun p : A => third p ^ 2) := by
    calc
      Probability.avg (fun x : A × A => right x ^ 2) =
          Probability.avg (fun q : A => Probability.avg (fun p : A => right (q, p) ^ 2)) :=
        avg_pair_eq_avg_avg (fun q p => right (q, p) ^ 2)
      _ = Probability.avg (fun q : A =>
          second q * Probability.avg (fun p : A => third p ^ 2)) := by
        apply congrArg Probability.avg
        funext q
        calc
          Probability.avg (fun p : A => right (q, p) ^ 2) =
              Probability.avg (fun p : A => second q * third (p + q) ^ 2) := by
            apply congrArg Probability.avg
            funext p
            dsimp [right]
            rw [mul_pow, Real.sq_sqrt (hsecond q)]
          _ = second q * Probability.avg (fun p : A => third (p + q) ^ 2) :=
            Probability.avg_mul_left (second q) (fun p : A => third (p + q) ^ 2)
          _ = second q * Probability.avg (fun p : A => third p ^ 2) := by
            rw [avg_add_right_eq_avg q (fun p : A => third p ^ 2)]
      _ = Probability.avg second * Probability.avg (fun p : A => third p ^ 2) :=
        avg_mul_right second (Probability.avg (fun p : A => third p ^ 2))
  rw [hleft, hright] at hcs
  calc
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |first p| * Real.sqrt (second q) *
          |third (p + q)| * Real.sqrt (fourth p q))) =
        Probability.avg (fun x : A × A => |left x * right x|) := by
      rw [← avg_pair_eq_avg_avg (fun q p =>
        |first p| * Real.sqrt (second q) *
          |third (p + q)| * Real.sqrt (fourth p q))]
      apply congrArg Probability.avg
      funext x
      rcases x with ⟨q, p⟩
      dsimp [left, right]
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    _ ≤ Real.sqrt
          (Probability.avg (fun p : A => first p ^ 2) *
            Probability.avg (fun q : A => fourth 0 q)) *
        Real.sqrt
          (Probability.avg second * Probability.avg (fun p : A => third p ^ 2)) :=
      hcs
    _ = _ := by
      rw [Real.sqrt_mul (Probability.avg_nonneg fun _ => sq_nonneg _),
        Real.sqrt_mul (Probability.avg_nonneg hsecond)]
      ring

end Grassmann.Pseudorandom
