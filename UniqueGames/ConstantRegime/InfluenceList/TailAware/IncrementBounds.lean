import UniqueGames.ConstantRegime.InfluenceList.TailAware.Increment

/-!
# Tail-aware Doob increments with inequality budgets

The exact scalar theorem in `TailAwareDoobIncrement` is the clean finite model
when the low and high pieces have second moments exactly equal to the chosen
budgets.  The Fourier long-code instantiation naturally produces upper bounds:
real parts are bounded by complex Parseval masses, and tail blocks are consumed
through profile budgets.  This file records the same mixed-third estimate with
`≤` second-moment budgets.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

section
open Probability.FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Weighted fourth-moment control with upper second-moment budgets.

This is the version needed by Fourier block decompositions: it is enough that
the scalar profile budgets dominate the actual second moments.
-/
theorem _root_.Probability.FiniteProbabilityMass.mixedThirdMoment_le_of_sqrtFourthMomentBounds_le
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ)
    {α β K : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf2 : P.secondMoment f ≤ α)
    (hg2 : P.secondMoment g ≤ β)
    (hf4 : Real.sqrt (P.fourthAbsMoment f) ≤ K * α)
    (hg4 : Real.sqrt (P.fourthAbsMoment g) ≤ K * β) :
    P.mixedThirdMoment f g ≤ K * mixedMomentError α β := by
  have hterm_fg_raw :
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
        ≤ Real.sqrt (P.fourthAbsMoment f) *
          Real.sqrt (P.secondMoment g) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond f g
  have hg_sqrt : Real.sqrt (P.secondMoment g) ≤ Real.sqrt β :=
    Real.sqrt_le_sqrt hg2
  have hterm_fg :
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
        ≤ K * α * Real.sqrt β := by
    calc
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
          ≤ Real.sqrt (P.fourthAbsMoment f) *
              Real.sqrt (P.secondMoment g) := hterm_fg_raw
      _ ≤ (K * α) * Real.sqrt β :=
            mul_le_mul hf4 hg_sqrt (Real.sqrt_nonneg _) (mul_nonneg hK hα)
      _ = K * α * Real.sqrt β := by ring
  have hterm_gf_raw :
      P.avg (fun ω : Ω => |g ω| ^ (2 : ℕ) * |f ω|)
        ≤ Real.sqrt (P.fourthAbsMoment g) *
          Real.sqrt (P.secondMoment f) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond g f
  have hf_sqrt : Real.sqrt (P.secondMoment f) ≤ Real.sqrt α :=
    Real.sqrt_le_sqrt hf2
  have hterm_gf :
      P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ))
        ≤ Real.sqrt α * (K * β) := by
    have hcomm :
        P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ))
          =
        P.avg (fun ω : Ω => |g ω| ^ (2 : ℕ) * |f ω|) := by
      unfold FiniteProbabilityMass.avg
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    rw [hcomm]
    calc
      P.avg (fun ω : Ω => |g ω| ^ (2 : ℕ) * |f ω|)
          ≤ Real.sqrt (P.fourthAbsMoment g) *
              Real.sqrt (P.secondMoment f) := hterm_gf_raw
      _ ≤ (K * β) * Real.sqrt α :=
            mul_le_mul hg4 hf_sqrt (Real.sqrt_nonneg _) (mul_nonneg hK hβ)
      _ = Real.sqrt α * (K * β) := by ring
  have hsplit :
      P.mixedThirdMoment f g =
        P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|) +
        P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ)) := by
    unfold mixedThirdMoment Probability.FiniteProbabilityMass.avg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    ring
  calc
    P.mixedThirdMoment f g
        =
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|) +
        P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ)) := hsplit
    _ ≤ K * mixedMomentError α β := by
          unfold mixedMomentError
          nlinarith

end

/--
One finite coordinate of a tail-aware Doob split with budget upper bounds.

The fields are deliberately scalar: downstream long-code instantiations should
name the low-degree and high-degree budgets before constructing this object,
rather than exposing large Fourier expressions in theorem statements.
-/
structure TailAwareFiniteIncrementBounds
    (Ω : Type*) [Fintype Ω] (P : FiniteProbabilityMass Ω) (K : ℝ) where
  A : Ω → ℝ
  B : Ω → ℝ
  L : Ω → ℝ
  M : Ω → ℝ
  H : Ω → ℝ
  N : Ω → ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  n : ℝ
  K_nonneg : 0 ≤ K
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  h_nonneg : 0 ≤ h
  n_nonneg : 0 ≤ n
  A_eq : ∀ ω : Ω, A ω = L ω + H ω
  B_eq : ∀ ω : Ω, B ω = M ω + N ω
  A_abs_le_one : ∀ ω : Ω, |A ω| ≤ 1
  B_abs_le_one : ∀ ω : Ω, |B ω| ≤ 1
  L_second_le : P.secondMoment L ≤ a
  M_second_le : P.secondMoment M ≤ b
  H_second_le : P.secondMoment H ≤ h
  N_second_le : P.secondMoment N ≤ n
  L_fourth : Real.sqrt (P.fourthAbsMoment L) ≤ K * a
  M_fourth : Real.sqrt (P.fourthAbsMoment M) ≤ K * b

namespace TailAwareFiniteIncrementBounds

variable {Ω : Type*} [Fintype Ω]
variable {P : FiniteProbabilityMass Ω} {K : ℝ}

/--
The one-coordinate mixed third moment of the full increments is bounded by the
tail-aware scalar scale, with only upper bounds on low and high second moments.
-/
theorem mixedThirdMoment_le (S : TailAwareFiniteIncrementBounds Ω P K) :
    P.mixedThirdMoment S.A S.B
      ≤ tailAwareDoobMixedScale K S.a S.b S.h S.n := by
  have hpoint :
      ∀ ω : Ω,
        |S.A ω| ^ (2 : ℕ) * |S.B ω| +
            |S.A ω| * |S.B ω| ^ (2 : ℕ)
          ≤
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)) := by
    intro ω
    exact tailAwareDoobPointwiseMixed_le
      (S.A_eq ω) (S.B_eq ω) (S.A_abs_le_one ω) (S.B_abs_le_one ω)
  have havg_point :
      P.mixedThirdMoment S.A S.B
        ≤
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ))) :=
    P.avg_le_of_pointwise hpoint
  have hlow :
      P.mixedThirdMoment S.L S.M ≤ K * mixedMomentError S.a S.b :=
    P.mixedThirdMoment_le_of_sqrtFourthMomentBounds_le
      S.L S.M S.K_nonneg S.a_nonneg S.b_nonneg
      S.L_second_le S.M_second_le S.L_fourth S.M_fourth
  have hLN_raw :
      P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|)
        ≤ Real.sqrt (P.fourthAbsMoment S.L) *
          Real.sqrt (P.secondMoment S.N) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond S.L S.N
  have hN_sqrt : Real.sqrt (P.secondMoment S.N) ≤ Real.sqrt S.n :=
    Real.sqrt_le_sqrt S.N_second_le
  have hLN :
      P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|)
        ≤ K * S.a * Real.sqrt S.n := by
    calc
      P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|)
          ≤ Real.sqrt (P.fourthAbsMoment S.L) *
              Real.sqrt (P.secondMoment S.N) := hLN_raw
      _ ≤ (K * S.a) * Real.sqrt S.n :=
            mul_le_mul S.L_fourth hN_sqrt
              (Real.sqrt_nonneg _) (mul_nonneg S.K_nonneg S.a_nonneg)
      _ = K * S.a * Real.sqrt S.n := by ring
  have hHM_raw :
      P.avg (fun ω : Ω => |S.M ω| ^ (2 : ℕ) * |S.H ω|)
        ≤ Real.sqrt (P.fourthAbsMoment S.M) *
          Real.sqrt (P.secondMoment S.H) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond S.M S.H
  have hH_sqrt : Real.sqrt (P.secondMoment S.H) ≤ Real.sqrt S.h :=
    Real.sqrt_le_sqrt S.H_second_le
  have hHM :
      P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))
        ≤ K * S.b * Real.sqrt S.h := by
    have hcomm :
        P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))
          =
        P.avg (fun ω : Ω => |S.M ω| ^ (2 : ℕ) * |S.H ω|) := by
      unfold FiniteProbabilityMass.avg
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    rw [hcomm]
    calc
      P.avg (fun ω : Ω => |S.M ω| ^ (2 : ℕ) * |S.H ω|)
          ≤ Real.sqrt (P.fourthAbsMoment S.M) *
              Real.sqrt (P.secondMoment S.H) := hHM_raw
      _ ≤ (K * S.b) * Real.sqrt S.h :=
            mul_le_mul S.M_fourth hH_sqrt
              (Real.sqrt_nonneg _) (mul_nonneg S.K_nonneg S.b_nonneg)
      _ = K * S.b * Real.sqrt S.h := by ring
  have hH2 :
      P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) ≤ S.h := by
    rw [P.avg_abs_sq_eq_secondMoment S.H]
    exact S.H_second_le
  have hN2 :
      P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ)) ≤ S.n := by
    rw [P.avg_abs_sq_eq_secondMoment S.N]
    exact S.N_second_le
  have hsplit :
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)))
        =
      2 * P.mixedThirdMoment S.L S.M +
        2 * (P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
          P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))) +
        2 * (P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) +
          P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ))) := by
    let low : Ω → ℝ :=
      fun ω => |S.L ω| ^ (2 : ℕ) * |S.M ω| +
        |S.L ω| * |S.M ω| ^ (2 : ℕ)
    let cross : Ω → ℝ :=
      fun ω => |S.L ω| ^ (2 : ℕ) * |S.N ω| +
        |S.H ω| * |S.M ω| ^ (2 : ℕ)
    let tails : Ω → ℝ :=
      fun ω => |S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)
    have hfun :
        (fun ω : Ω =>
          2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
              |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
            2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
              |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
            2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)))
          =
        fun ω : Ω => 2 * low ω + (2 * cross ω + 2 * tails ω) := by
      funext ω
      simp [low, cross, tails]
      ring
    have hcross_avg :
        P.avg cross =
          P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
            P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ)) := by
      simp [cross, P.avg_add]
    have hlow_avg : P.avg low = P.mixedThirdMoment S.L S.M := by
      rfl
    have htail_avg :
        P.avg tails =
          P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) +
            P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ)) := by
      simp [tails, P.avg_add]
    rw [hfun, P.avg_add, P.avg_add]
    rw [P.avg_const_mul_left, P.avg_const_mul_left, P.avg_const_mul_left]
    rw [hlow_avg, hcross_avg, htail_avg]
    ring
  calc
    P.mixedThirdMoment S.A S.B
        ≤
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ))) :=
          havg_point
    _ =
      2 * P.mixedThirdMoment S.L S.M +
        2 * (P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
          P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))) +
        2 * (P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) +
          P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ))) := hsplit
    _ ≤ tailAwareDoobMixedScale K S.a S.b S.h S.n := by
          unfold tailAwareDoobMixedScale
          nlinarith

end TailAwareFiniteIncrementBounds

end

end UniqueGames.ConstantRegime
