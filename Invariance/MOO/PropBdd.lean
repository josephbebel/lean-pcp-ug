import Invariance.MOO.Bernoulli
import Probability.FiniteMass.Product

/-!
# Hypercontractivity of random variables with bounded moments

The bounded-moment proposition of Mossel–O'Donnell–Oleszkiewicz (MOO), "Noise stability of
functions with low influences: invariance and optimality" (Section 3.2), for arbitrary real
`q ≥ 2` on a finite probability space: a mean-zero `X` is `(2,q,eta_q)`-hypercontractive with
`eta_q = ‖X‖_2 / (2 √(q-1) ‖X‖_q)`.

The proof in Appendix A of MOO proceeds by independent-copy symmetrization `Y = X - X'`, the
affine Rademacher Bonami theorem (from `Invariance.MOO.Bernoulli`), Jensen/Fubini, and
Minkowski; this file carries out these finite-product reductions.
-/

namespace Invariance.MOO
section

open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Swapping the two coordinates of an independent self-product preserves averages. -/
theorem FiniteProbabilityMass.prod_self_avg_swap_pair
    (P : FiniteProbabilityMass Ω) (F : Ω × Ω → ℝ) :
    (P.prod P).avg (fun p : Ω × Ω => F (p.2, p.1))
      = (P.prod P).avg F := by
  unfold FiniteProbabilityMass.prod FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _hx
  refine Finset.sum_congr rfl ?_
  intro y _hy
  ring

/-- Pulling a random variable back along the first product projection preserves its `L^q` norm. -/
theorem lpNormReal_prod_fst
    (P : FiniteProbabilityMass Ω) {Ξ : Type*} [Fintype Ξ]
    (Q : FiniteProbabilityMass Ξ) (q : ℝ) (F : Ω → ℝ) :
    lpNormReal (P.prod Q) q (fun p : Ω × Ξ => F p.1)
      = lpNormReal P q F := by
  unfold lpNormReal lpMomentReal
  change ((P.prod Q).avg (fun p : Ω × Ξ => |F p.1| ^ q)) ^ q⁻¹
    = (P.avg fun ω : Ω => |F ω| ^ q) ^ q⁻¹
  have havg :
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1| ^ q)
        = P.avg (fun ω : Ω => |F ω| ^ q) := by
    calc
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1| ^ q)
          = P.avg (fun x : Ω => Q.avg (fun _ : Ξ => |F x| ^ q)) :=
            FiniteProbabilityMass.prod_avg P Q (fun x : Ω => fun _ : Ξ => |F x| ^ q)
      _ = P.avg (fun ω : Ω => |F ω| ^ q) := by
            refine congrArg (FiniteProbabilityMass.avg P) ?_
            funext x
            exact Q.avg_const _
  rw [havg]

/-- Pulling a random variable back along the second product projection preserves its `L^q` norm. -/
theorem lpNormReal_prod_snd
    {Ξ : Type*} [Fintype Ξ] (P : FiniteProbabilityMass Ω)
    (Q : FiniteProbabilityMass Ξ) (q : ℝ) (G : Ξ → ℝ) :
    lpNormReal (P.prod Q) q (fun p : Ω × Ξ => G p.2)
      = lpNormReal Q q G := by
  unfold lpNormReal lpMomentReal
  change ((P.prod Q).avg (fun p : Ω × Ξ => |G p.2| ^ q)) ^ q⁻¹
    = (Q.avg fun ξ : Ξ => |G ξ| ^ q) ^ q⁻¹
  have havg :
      (P.prod Q).avg (fun p : Ω × Ξ => |G p.2| ^ q)
        = Q.avg (fun ξ : Ξ => |G ξ| ^ q) := by
    calc
      (P.prod Q).avg (fun p : Ω × Ξ => |G p.2| ^ q)
          = Q.avg (fun y : Ξ => P.avg (fun _ : Ω => |G y| ^ q)) :=
            FiniteProbabilityMass.prod_avg_swap P Q (fun _ : Ω => fun y : Ξ => |G y| ^ q)
      _ = Q.avg (fun ξ : Ξ => |G ξ| ^ q) := by
            refine congrArg (FiniteProbabilityMass.avg Q) ?_
            funext y
            exact P.avg_const _
  rw [havg]

/-- The independent-copy difference has `L^q` norm at most twice the original norm. -/
theorem lpNormReal_prod_difference_le_two
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 1 ≤ q) (X : Ω → ℝ) :
    lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.1 - X p.2)
      ≤ 2 * lpNormReal P q X := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have htri :=
    lpNormReal_add_le (P.prod P) hq
      (fun p : Ω × Ω => X p.1) (fun p : Ω × Ω => -X p.2)
  calc
    lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.1 - X p.2)
        =
      lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.1 + -X p.2) := by
        rfl
    _ ≤
      lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.1)
        + lpNormReal (P.prod P) q (fun p : Ω × Ω => -X p.2) := htri
    _ =
      lpNormReal P q X + lpNormReal P q X := by
        have hfst :
            lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.1)
              = lpNormReal P q X :=
          lpNormReal_prod_fst P P q X
        have hsnd :
            lpNormReal (P.prod P) q (fun p : Ω × Ω => -X p.2)
              = lpNormReal P q X := by
          calc
            lpNormReal (P.prod P) q (fun p : Ω × Ω => -X p.2)
                =
              lpNormReal (P.prod P) q (fun p : Ω × Ω => X p.2) :=
                lpNormReal_neg (P.prod P) hq_pos (fun p : Ω × Ω => X p.2)
            _ = lpNormReal P q X :=
                lpNormReal_prod_snd P P q X
        rw [hfst, hsnd]
    _ = 2 * lpNormReal P q X := by ring

/--
Fiberwise product lifting for finite `L^q` norms.

If every fiber over `x` has `L^q(Q)` norm at most `B x`, then the
product-space norm is bounded by the `L^q(P)` norm of `B`.
-/
theorem lpNormReal_prod_le_of_fiber_lpNorm_le
    {Ξ : Type*} [Fintype Ξ]
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    {q : ℝ} (hq : 0 < q) (F : Ω → Ξ → ℝ) (B : Ω → ℝ)
    (hB_nonneg : ∀ x : Ω, 0 ≤ B x)
    (hfiber : ∀ x : Ω, lpNormReal Q q (F x) ≤ B x) :
    lpNormReal (P.prod Q) q (fun p : Ω × Ξ => F p.1 p.2)
      ≤ lpNormReal P q B := by
  have hq_inv_nonneg : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
  have hfiber_moment :
      ∀ x : Ω, lpMomentReal Q q (F x) ≤ (B x) ^ q := by
    intro x
    have hleft_nonneg :
        0 ≤ lpNormReal Q q (F x) :=
      lpNormReal_nonneg Q q (F x)
    have hpow :=
      Real.rpow_le_rpow hleft_nonneg (hfiber x) hq.le
    have hleft :
        (lpNormReal Q q (F x)) ^ q = lpMomentReal Q q (F x) := by
      unfold lpNormReal
      have hM : 0 ≤ lpMomentReal Q q (F x) :=
        lpMomentReal_nonneg Q q (F x)
      exact Real.rpow_inv_rpow hM (ne_of_gt hq)
    simpa [hleft] using hpow
  have hmoment :
      lpMomentReal (P.prod Q) q (fun p : Ω × Ξ => F p.1 p.2)
        ≤ lpMomentReal P q B := by
    unfold lpMomentReal
    calc
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1 p.2| ^ q)
          =
        P.avg (fun x : Ω => Q.avg (fun y : Ξ => |F x y| ^ q)) :=
          FiniteProbabilityMass.prod_avg P Q
            (fun x : Ω => fun y : Ξ => |F x y| ^ q)
      _ = P.avg (fun x : Ω => lpMomentReal Q q (F x)) := by
          rfl
      _ ≤ P.avg (fun x : Ω => (B x) ^ q) :=
          P.avg_le_of_pointwise hfiber_moment
      _ = P.avg (fun x : Ω => |B x| ^ q) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext x
          rw [abs_of_nonneg (hB_nonneg x)]
  simpa [lpNormReal] using Real.rpow_le_rpow
    (lpMomentReal_nonneg (P.prod Q) q (fun p : Ω × Ξ => F p.1 p.2))
    hmoment hq_inv_nonneg

/--
Fiberwise application of the arbitrary-`q` Rademacher Bonami theorem over a
finite base probability space.
-/
theorem lpNormReal_prod_rademacher_le_l2_fiber
    (P : FiniteProbabilityMass Ω) {q eta : ℝ}
    (hq : 2 ≤ q) (heta0 : 0 ≤ eta)
    (heta : eta ≤ (q - 1) ^ (-(1 / 2 : ℝ)))
    (a : ℝ) (C : Ω → ℝ) :
    lpNormReal (P.prod uniformBoolMass) q
        (fun p : Ω × Bool => a + eta * C p.1 * rademacher p.2)
      ≤
    lpNormReal P q
        (fun x : Ω => l2Norm uniformBoolMass
          (fun ε : Bool => a + C x * rademacher ε)) := by
  have hq_pos : 0 < q := by linarith
  exact
    lpNormReal_prod_le_of_fiber_lpNorm_le P uniformBoolMass hq_pos
      (fun x : Ω => fun ε : Bool => a + eta * C x * rademacher ε)
      (fun x : Ω =>
        l2Norm uniformBoolMass (fun ε : Bool => a + C x * rademacher ε))
      (fun x => l2Norm_nonneg uniformBoolMass
        (fun ε : Bool => a + C x * rademacher ε))
      (fun x => rademacher_affine_bonami hq heta0 heta a (C x))

/-- Independent-copy differences are symmetric, formalized by adjoining a Rademacher sign. -/
theorem lpNormReal_independent_difference_eq_rademacher
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (q eta a : ℝ) :
    lpNormReal (P.prod P) q
        (fun p : Ω × Ω => a + eta * (X p.1 - X p.2))
      =
    lpNormReal ((P.prod P).prod uniformBoolMass) q
        (fun p : (Ω × Ω) × Bool =>
          a + eta * (X p.1.1 - X p.1.2) * rademacher p.2) := by
  let R : FiniteProbabilityMass (Ω × Ω) := P.prod P
  let Y : Ω × Ω → ℝ := fun p => X p.1 - X p.2
  have hneg :
      R.avg (fun p : Ω × Ω => |a - eta * Y p| ^ q)
        = R.avg (fun p : Ω × Ω => |a + eta * Y p| ^ q) := by
    have hswap :=
      FiniteProbabilityMass.prod_self_avg_swap_pair P
        (fun p : Ω × Ω => |a + eta * (X p.1 - X p.2)| ^ q)
    dsimp [R, Y] at hswap ⊢
    calc
      (P.prod P).avg (fun p : Ω × Ω => |a - eta * (X p.1 - X p.2)| ^ q)
          =
        (P.prod P).avg (fun p : Ω × Ω => |a + eta * (X p.2 - X p.1)| ^ q) := by
          refine congrArg (FiniteProbabilityMass.avg (P.prod P)) ?_
          funext p
          congr 2
          ring
      _ = (P.prod P).avg (fun p : Ω × Ω => |a + eta * (X p.1 - X p.2)| ^ q) :=
          hswap
  have hmoment :
      lpMomentReal R q (fun p : Ω × Ω => a + eta * Y p)
        =
      lpMomentReal (R.prod uniformBoolMass) q
        (fun p : (Ω × Ω) × Bool => a + eta * Y p.1 * rademacher p.2) := by
    unfold lpMomentReal
    calc
      R.avg (fun p : Ω × Ω => |a + eta * Y p| ^ q)
          =
        R.avg
          (fun p : Ω × Ω =>
            (|a - eta * Y p| ^ q
              + |a + eta * Y p| ^ q) / 2) := by
          unfold FiniteProbabilityMass.avg at hneg ⊢
          calc
            (∑ x : Ω × Ω, R.weight x * |a + eta * Y x| ^ q)
                =
              ((∑ x : Ω × Ω, R.weight x * |a - eta * Y x| ^ q)
                + (∑ x : Ω × Ω, R.weight x * |a + eta * Y x| ^ q)) / 2 := by
                rw [hneg]
                ring
            _ =
              ∑ x : Ω × Ω,
                R.weight x * ((|a - eta * Y x| ^ q + |a + eta * Y x| ^ q) / 2) := by
                calc
                  ((∑ x : Ω × Ω, R.weight x * |a - eta * Y x| ^ q)
                    + (∑ x : Ω × Ω, R.weight x * |a + eta * Y x| ^ q)) / 2
                      =
                    (∑ x : Ω × Ω,
                      (R.weight x * |a - eta * Y x| ^ q
                        + R.weight x * |a + eta * Y x| ^ q)) / 2 := by
                      rw [Finset.sum_add_distrib]
                  _ =
                    (∑ x : Ω × Ω,
                      (R.weight x * |a - eta * Y x| ^ q
                        + R.weight x * |a + eta * Y x| ^ q)) * (1 / 2) := by
                      ring
                  _ =
                    ∑ x : Ω × Ω,
                      (R.weight x * |a - eta * Y x| ^ q
                        + R.weight x * |a + eta * Y x| ^ q) * (1 / 2) := by
                      rw [Finset.sum_mul]
                  _ =
                    ∑ x : Ω × Ω,
                      R.weight x * ((|a - eta * Y x| ^ q
                        + |a + eta * Y x| ^ q) / 2) := by
                      refine Finset.sum_congr rfl ?_
                      intro x _hx
                      ring
      _ =
        R.avg
          (fun x : Ω × Ω =>
            uniformBoolMass.avg
              (fun y : Bool => |a + eta * Y x * rademacher y| ^ q)) := by
          refine congrArg (FiniteProbabilityMass.avg R) ?_
          funext x
          rw [uniformBoolMass_avg]
          simp [rademacher, Y]
          ring_nf
      _ =
        (R.prod uniformBoolMass).avg
          (fun p : (Ω × Ω) × Bool => |a + eta * Y p.1 * rademacher p.2| ^ q) := by
          exact
            (FiniteProbabilityMass.prod_avg R uniformBoolMass
              (fun x : Ω × Ω => fun y : Bool => |a + eta * Y x * rademacher y| ^ q)).symm
  unfold lpNormReal
  rw [hmoment]

/-- The centered `L^2` norm of `a + X` is `sqrt(a^2 + ||X||_2^2)`. -/
theorem l2Norm_const_add_centered
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) (a : ℝ)
    (hmean : P.avg X = 0) :
    l2Norm P (fun ω : Ω => a + X ω)
      = Real.sqrt (a ^ (2 : ℕ) + (l2Norm P X) ^ (2 : ℕ)) := by
  have hsecond :
        P.secondMoment (fun ω : Ω => a + X ω)
        = a ^ (2 : ℕ) + P.secondMoment X := by
    unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    unfold FiniteProbabilityMass.avg at hmean
    calc
      (∑ ω : Ω, P.weight ω * (a + X ω) ^ (2 : ℕ))
          =
        a ^ (2 : ℕ) * (∑ ω : Ω, P.weight ω)
          + 2 * a * (∑ ω : Ω, P.weight ω * X ω)
          + (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) := by
          calc
            (∑ ω : Ω, P.weight ω * (a + X ω) ^ (2 : ℕ))
                =
              ∑ ω : Ω,
                (P.weight ω * a ^ (2 : ℕ)
                  + 2 * a * (P.weight ω * X ω)
                  + P.weight ω * X ω ^ (2 : ℕ)) := by
                refine Finset.sum_congr rfl ?_
                intro ω _hω
                ring
            _ =
              (∑ ω : Ω, P.weight ω * a ^ (2 : ℕ))
                + (∑ ω : Ω, 2 * a * (P.weight ω * X ω))
                + (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ =
              a ^ (2 : ℕ) * (∑ ω : Ω, P.weight ω)
                + 2 * a * (∑ ω : Ω, P.weight ω * X ω)
                + (∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ)) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
                ring
      _ = a ^ (2 : ℕ) + ∑ ω : Ω, P.weight ω * X ω ^ (2 : ℕ) := by
          rw [P.total, hmean]
          ring
  unfold l2Norm
  rw [hsecond]
  rw [Real.sq_sqrt (P.secondMoment_nonneg X)]

/--
Jensen symmetrization: a centered finite random variable is an `L^q`
contraction of its independent-copy difference.
-/
theorem lpNormReal_centered_le_independent_difference
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {q eta : ℝ}
    (hq : 1 ≤ q) (hmean : P.avg X = 0) (a : ℝ) :
    lpNormReal P q (fun x : Ω => a + eta * X x)
      ≤ lpNormReal (P.prod P) q
          (fun p : Ω × Ω => a + eta * (X p.1 - X p.2)) := by
  have hq_inv_nonneg : 0 ≤ q⁻¹ :=
    inv_nonneg.mpr (le_trans zero_le_one hq)
  have hmoment :
      lpMomentReal P q (fun x : Ω => a + eta * X x)
        ≤ lpMomentReal (P.prod P) q
            (fun p : Ω × Ω => a + eta * (X p.1 - X p.2)) := by
    unfold lpMomentReal
    calc
      P.avg (fun x : Ω => |a + eta * X x| ^ q)
          ≤
        P.avg
          (fun x : Ω =>
            P.avg (fun y : Ω => |a + eta * (X x - X y)| ^ q)) := by
          refine P.avg_le_of_pointwise ?_
          intro x
          have havg_diff : P.avg (fun y : Ω => X x - X y) = X x := by
            unfold FiniteProbabilityMass.avg
            calc
              (∑ y : Ω, P.weight y * (X x - X y))
                  = ∑ y : Ω, (P.weight y * X x - P.weight y * X y) := by
                    refine Finset.sum_congr rfl ?_
                    intro y _hy
                    ring
              _ = (∑ y : Ω, P.weight y * X x) -
                    ∑ y : Ω, P.weight y * X y := by
                    rw [Finset.sum_sub_distrib]
              _ = X x - P.avg X := by
                    unfold FiniteProbabilityMass.avg
                    rw [← Finset.sum_mul, P.total]
                    ring
              _ = X x := by rw [hmean]; ring
          have hJ :=
            FiniteProbabilityMass.convexOn_avg_le P
              (fun z : ℝ => |a + eta * z| ^ q) Set.univ
              (convexOn_abs_affine_rpow hq a eta)
              (fun y : Ω => X x - X y) (fun _ => Set.mem_univ _)
          simpa [havg_diff] using hJ
      _ =
        (P.prod P).avg
          (fun p : Ω × Ω => |a + eta * (X p.1 - X p.2)| ^ q) := by
          exact
            (FiniteProbabilityMass.prod_avg P P
              (fun x : Ω => fun y : Ω => |a + eta * (X x - X y)| ^ q)).symm
  exact Real.rpow_le_rpow
    (lpMomentReal_nonneg P q (fun x : Ω => a + eta * X x))
    hmoment hq_inv_nonneg

/--
MOO's bounded-moment proposition, finite scalar form: if `X` has mean zero, `2 ≤ q`, `0 ≤ eta`
and `eta · 2 √(q-1) ‖X‖_q ≤ ‖X‖_2`, then `‖a + eta X‖_q ≤ ‖a + X‖_2` for every real `a`.

The proof is the one of MOO's Appendix A: center by an independent copy, add a
Rademacher sign, apply the one-bit Bonami inequality, and finish with the
Euclidean Minkowski estimate.
-/
theorem scalarHypercontractive2qReal_of_centered_finite
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {q eta : ℝ}
    (hq : 2 ≤ q)
    (hmean : P.avg X = 0)
    (heta0 : 0 ≤ eta)
    (heta :
      eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X) ≤ l2Norm P X) :
    ScalarHypercontractive2qReal P q eta X := by
  intro a
  let R : FiniteProbabilityMass (Ω × Ω) := P.prod P
  let Y : Ω × Ω → ℝ := fun p => X p.1 - X p.2
  let rho : ℝ := (q - 1) ^ (-(1 / 2 : ℝ))
  let C : Ω × Ω → ℝ := fun p => Real.sqrt (q - 1) * eta * Y p
  have hq_one : 1 ≤ q :=
    le_trans (by norm_num : (1 : ℝ) ≤ 2) hq
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_one
  have hx : 0 < q - 1 := by linarith
  have hrho0 : 0 ≤ rho := by
    dsimp [rho]
    exact Real.rpow_nonneg (sub_nonneg.mpr hq_one) _
  have hrho_bound : rho ≤ (q - 1) ^ (-(1 / 2 : ℝ)) := by
    rfl
  have hrho_mul_sqrt : rho * Real.sqrt (q - 1) = 1 := by
    calc
      rho * Real.sqrt (q - 1)
          = (q - 1) ^ (-(1 / 2 : ℝ)) * (q - 1) ^ ((1 : ℝ) / 2) := by
            dsimp [rho]
            rw [Real.sqrt_eq_rpow]
      _ = (q - 1) ^ (-(1 / 2 : ℝ) + (1 : ℝ) / 2) := by
            rw [← Real.rpow_add hx]
      _ = 1 := by
            norm_num
  have hsymm :
      lpNormReal P q (fun x : Ω => a + eta * X x)
        ≤ lpNormReal R q (fun p : Ω × Ω => a + eta * Y p) := by
    dsimp [R, Y]
    exact lpNormReal_centered_le_independent_difference P X hq_one hmean a
  have hrad_eq :
      lpNormReal R q (fun p : Ω × Ω => a + eta * Y p)
        =
      lpNormReal (R.prod uniformBoolMass) q
        (fun p : (Ω × Ω) × Bool => a + rho * C p.1 * rademacher p.2) := by
    have hbase := lpNormReal_independent_difference_eq_rademacher P X q eta a
    calc
      lpNormReal R q (fun p : Ω × Ω => a + eta * Y p)
          =
        lpNormReal (R.prod uniformBoolMass) q
          (fun p : (Ω × Ω) × Bool => a + eta * Y p.1 * rademacher p.2) := by
            simpa [R, Y] using hbase
      _ =
        lpNormReal (R.prod uniformBoolMass) q
          (fun p : (Ω × Ω) × Bool => a + rho * C p.1 * rademacher p.2) := by
          refine congrArg (lpNormReal (R.prod uniformBoolMass) q) ?_
          funext p
          dsimp [C]
          have hcoeff : rho * (Real.sqrt (q - 1) * eta) = eta := by
            rw [← mul_assoc, hrho_mul_sqrt, one_mul]
          calc
            a + eta * Y p.1 * rademacher p.2
                = a + (rho * (Real.sqrt (q - 1) * eta)) * Y p.1 * rademacher p.2 := by
                  rw [hcoeff]
            _ = a + rho * (Real.sqrt (q - 1) * eta * Y p.1) * rademacher p.2 := by
                  ring
  have hrad :
      lpNormReal (R.prod uniformBoolMass) q
          (fun p : (Ω × Ω) × Bool => a + rho * C p.1 * rademacher p.2)
        ≤
      lpNormReal R q
          (fun p : Ω × Ω =>
            l2Norm uniformBoolMass (fun ε : Bool => a + C p * rademacher ε)) :=
    lpNormReal_prod_rademacher_le_l2_fiber R hq hrho0 hrho_bound a C
  have hl2fiber :
      lpNormReal R q
          (fun p : Ω × Ω =>
            l2Norm uniformBoolMass (fun ε : Bool => a + C p * rademacher ε))
        =
      lpNormReal R q
          (fun p : Ω × Ω => Real.sqrt (a ^ (2 : ℕ) + C p ^ (2 : ℕ))) := by
    refine congrArg (lpNormReal R q) ?_
    funext p
    exact l2Norm_uniformBoolMass_affine_rademacher a (C p)
  have hmink :
      lpNormReal R q
          (fun p : Ω × Ω => Real.sqrt (a ^ (2 : ℕ) + C p ^ (2 : ℕ)))
        ≤ Real.sqrt (a ^ (2 : ℕ) + (lpNormReal R q C) ^ (2 : ℕ)) :=
    lpNormReal_sqrt_sq_add_sq_le R hq a C
  have hYnorm :
      lpNormReal R q Y ≤ 2 * lpNormReal P q X := by
    dsimp [R, Y]
    exact lpNormReal_prod_difference_le_two P hq_one X
  have hCnorm :
      lpNormReal R q C ≤ l2Norm P X := by
    have hcoeff_nonneg : 0 ≤ Real.sqrt (q - 1) * eta :=
      mul_nonneg (Real.sqrt_nonneg _) heta0
    calc
      lpNormReal R q C
          = (Real.sqrt (q - 1) * eta) * lpNormReal R q Y := by
            dsimp [C]
            rw [lpNormReal_smul R hq_pos (Real.sqrt (q - 1) * eta) Y]
            rw [abs_of_nonneg hcoeff_nonneg]
      _ ≤ (Real.sqrt (q - 1) * eta) * (2 * lpNormReal P q X) := by
            exact mul_le_mul_of_nonneg_left hYnorm hcoeff_nonneg
      _ = eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X) := by
            ring
      _ ≤ l2Norm P X := heta
  have hsqrt_param :
      Real.sqrt (a ^ (2 : ℕ) + (lpNormReal R q C) ^ (2 : ℕ))
        ≤ Real.sqrt (a ^ (2 : ℕ) + (l2Norm P X) ^ (2 : ℕ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hC0 : 0 ≤ lpNormReal R q C := lpNormReal_nonneg R q C
    have hL20 : 0 ≤ l2Norm P X := l2Norm_nonneg P X
    nlinarith
  calc
    lpNormReal P q (fun x : Ω => a + eta * X x)
        ≤ lpNormReal R q (fun p : Ω × Ω => a + eta * Y p) := hsymm
    _ = lpNormReal (R.prod uniformBoolMass) q
          (fun p : (Ω × Ω) × Bool => a + rho * C p.1 * rademacher p.2) := hrad_eq
    _ ≤ lpNormReal R q
          (fun p : Ω × Ω =>
            l2Norm uniformBoolMass (fun ε : Bool => a + C p * rademacher ε)) := hrad
    _ = lpNormReal R q
          (fun p : Ω × Ω => Real.sqrt (a ^ (2 : ℕ) + C p ^ (2 : ℕ))) := hl2fiber
    _ ≤ Real.sqrt (a ^ (2 : ℕ) + (lpNormReal R q C) ^ (2 : ℕ)) := hmink
    _ ≤ Real.sqrt (a ^ (2 : ℕ) + (l2Norm P X) ^ (2 : ℕ)) := hsqrt_param
    _ = l2Norm P (fun x : Ω => a + X x) :=
          (l2Norm_const_add_centered P X a hmean).symm

/--
MOO's bounded-moment proposition, finite affine form.

For a centered finite random variable `X`, the paper gives

`eta_q = ‖X‖_2 / (2 * sqrt(q - 1) * ‖X‖_q)`.

The statement below uses the equivalent denominator-cleared condition
`eta * (2 * sqrt(q - 1) * ‖X‖_q) ≤ ‖X‖_2`, avoiding a division-by-zero
side condition when `X` is degenerate. The conclusion is affine because the
Appendix A proof and the ensemble application use all linear combinations.
-/
theorem scalarAffineHypercontractive2qReal_of_centered_finite
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {q eta : ℝ}
    (hq : 2 ≤ q)
    (hmean : P.avg X = 0)
    (heta0 : 0 ≤ eta)
    (heta :
      eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X) ≤ l2Norm P X) :
    ScalarAffineHypercontractive2qReal P q eta X := by
  intro a b
  let Xb : Ω → ℝ := fun ω => b * X ω
  have hmean_b : P.avg Xb = 0 := by
    dsimp [Xb]
    unfold FiniteProbabilityMass.avg at hmean ⊢
    calc
      (∑ ω : Ω, P.weight ω * (b * X ω))
          = b * ∑ ω : Ω, P.weight ω * X ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
      _ = 0 := by
            rw [hmean]
            ring
  have hparam_b :
      eta * (2 * Real.sqrt (q - 1) * lpNormReal P q Xb) ≤ l2Norm P Xb := by
    have hq_pos : 0 < q := by linarith
    have hnorm_q : lpNormReal P q Xb = |b| * lpNormReal P q X := by
      dsimp [Xb]
      exact lpNormReal_smul P hq_pos b X
    have hnorm_2 : l2Norm P Xb = |b| * l2Norm P X := by
      dsimp [Xb]
      exact l2Norm_smul P b X
    rw [hnorm_q, hnorm_2]
    calc
      eta * (2 * Real.sqrt (q - 1) * (|b| * lpNormReal P q X))
          = |b| * (eta * (2 * Real.sqrt (q - 1) * lpNormReal P q X)) := by
            ring
      _ ≤ |b| * l2Norm P X := by
            exact mul_le_mul_of_nonneg_left heta (abs_nonneg b)
  have hscalar :=
    scalarHypercontractive2qReal_of_centered_finite P Xb hq hmean_b heta0 hparam_b
  simpa [ScalarHypercontractive2qReal, Xb, mul_assoc] using hscalar a

end

end
end Invariance.MOO
