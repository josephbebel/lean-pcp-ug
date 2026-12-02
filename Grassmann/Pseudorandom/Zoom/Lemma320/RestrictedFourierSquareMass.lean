import Grassmann.Pseudorandom.Zoom.Lemma320.BetaNormalizedCauchyStep

/-!
# The restricted Fourier square mass of Lemma 3.20

Lemma 3.20 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006) bounds the restricted Fourier square mass
`lemma320RestrictedFourierMass` of a zoom level with a fixed prefix `a` substituted in
(`lemma320PrefixFunction`, and `lemma320SuccPrefixFunction` for a prefix of length `s + 1`). This
file defines these objects and proves the `s ≥ 1` induction step: the Cauchy–Schwarz bound after
Lemma 3.8 is applied to the first fixed character, and the resulting one-step recursion for the
paper constant `2^(2sr²+4r²)`, including the version whose hypotheses have the shorter
denominator of the one-coordinate restriction.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
The restricted Fourier square mass of TR18-006 Lemma 3.20: for `H` on `t + (p + q)` coordinates
(the fixed prefix already substituted in) and fixed characters `A : Fin p → V`, the average over
`x` in the first `t` coordinates of `∑_T (prefixFourierCoefficientFunction B H (A, T) x)²`, the sum
running over all `T : Fin q → V`.
-/
def lemma320RestrictedFourierMass {t p q : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (H : HVertex (Fin (t + (p + q))) V → ℝ) (A : Fin p → V) :
    ℝ :=
  Probability.avg (fun x : HVertex (Fin t) V =>
    ∑ T : Fin q → V, (prefixFourierCoefficientFunction B H (Fin.append A T) x) ^ 2)

/--
The fixed-prefix function of TR18-006 Lemma 3.20: `z ↦ zoomLevel r n F (a, z)` with
`r = s + t + p + q`, for a prefix `a` of the paper's length `s`.
-/
def lemma320PrefixFunction {s t p q n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((s + (t + (p + q))) + n)) V → ℝ)
    (a : HVertex (Fin s) V) : HVertex (Fin (t + (p + q))) V → ℝ :=
  fun z => zoomLevel (s + (t + (p + q))) n F (Fin.append a z)

/--
The fixed-prefix function of TR18-006 Lemma 3.20 for a prefix of length `s + 1` written as
`Fin.cons a0 a`, the form used by the `s ≥ 1` induction step:
`z ↦ zoomLevel (r + 1) n F (a0, a, z)` with `r = s + t + p + q`.
-/
def lemma320SuccPrefixFunction {s t p q n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ)
    (a0 : V) (a : HVertex (Fin s) V) : HVertex (Fin (t + (p + q))) V → ℝ :=
  fun z => zoomLevel ((s + (t + (p + q))) + 1) n F (Fin.cons a0 (Fin.append a z))

/--
For a prefix `A` of length `s + 1`, `lemma320SuccPrefixFunction` applied to `A 0` and
`Fin.tail A` (after recasting the rank coordinate of `F`) is `z ↦ zoomLevel (s + 1 + t + p + q) n F
(Fin.append A z)`.
-/
theorem lemma320SuccPrefixFunction_recast_tail_eq_append
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((((s + 1) + (t + (p + q))) + n))) V → ℝ)
    (A : HVertex (Fin (s + 1)) V) :
    lemma320SuccPrefixFunction
        (s := s) (t := t) (p := p) (q := q) (n := n)
        (recastTupleFunction
          (by omega : ((s + (t + (p + q))) + 1) + n =
            ((s + 1) + (t + (p + q))) + n) F)
        (A 0) (Fin.tail A) =
      fun z : HVertex (Fin (t + (p + q))) V =>
        zoomLevel ((s + 1) + (t + (p + q))) n F (Fin.append A z) := by
  funext z
  dsimp [lemma320SuccPrefixFunction]
  exact zoomLevel_recast_cons_append_tail_eq_append
    (s := s) (m := t + (p + q)) (n := n) F A z

/--
A correction term of the Lemma 3.20 induction, coming from a full-row-rank map that avoids the first
basis vector, has the same restricted Fourier mass as a lower-rank term whose fixed prefix is
translated by the semi-diagonal representative. This is the mass-level form of the paper's
Lemma 3.15 reduction.
-/
theorem lemma320RestrictedFourierMass_avoiding_cons_append_eq
    {s t p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (Amap : FullRowRankMap (Fin (s + (t + (p + q)))) (Fin ((s + (t + (p + q))) + 1)))
    (hAmap : firstBasisVector (s + (t + (p + q))) ∉ Amap.rowSpace)
    (a0 : V) (a : HVertex (Fin s) V)
    (H : HVertex (Fin (s + (t + (p + q)))) V → ℝ) (hH : BasisInvariant H)
    (A : Fin p → V) :
    let avoid : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      H (tupleLinearMapAction
        (Amap : (Fin (s + (t + (p + q))) → F2) →ₗ[F2]
          (Fin ((s + (t + (p + q))) + 1) → F2))
        (Fin.cons a0 (Fin.append a z)))
    let semidiagonal : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      H (Fin.append
        (fun i : Fin s =>
          (semiDiagonalRow Amap.rowSpace
              (by simpa using FullRowRankMap.finrank_rowSpace Amap) hAmap
              (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
        z)
    lemma320RestrictedFourierMass B avoid A =
      lemma320RestrictedFourierMass B semidiagonal A := by
  classical
  intro avoid semidiagonal
  simpa [lemma320RestrictedFourierMass, prefixFourierCoefficientFunction, avoid, semidiagonal] using
    (avg_sum_prefixFourierCoefficientFunction_avoiding_cons_append_sq_eq
      (σ := Fin q → V) (s := s) (t := t) (m := p + q)
      B Amap hAmap a0 a H hH (fun T : Fin q → V => Fin.append A T))

/--
The Cauchy step in the `s ≥ 1` part of TR18-006 Lemma 3.20 after applying Lemma 3.8 to the first
fixed character. The right side consists of the restricted mass of the lower zoom level and the
square masses of the correction terms from maps avoiding the first basis vector, multiplied by the
factor `1 + β_{r,r+1} / β_{r,r}²`.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_cauchy
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (fun z : HVertex (Fin (t + (p + q))) V =>
              zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z)))
            (Fin.append A T) x) ^ 2) ≤
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
          (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
        (Probability.avg (fun x : HVertex (Fin t) V =>
            ∑ T : Fin q → V,
              (prefixFourierCoefficientFunction B lower (Fin.append A T) x) ^ 2) +
          avoidSet.sum (fun M =>
            Probability.avg (fun x : HVertex (Fin t) V =>
              ∑ T : Fin q → V,
                (prefixFourierCoefficientFunction B (avoid M) (Fin.append A T) x) ^ 2))) := by
  classical
  intro r₀ avoidSet lower avoid
  have hcard :
      (avoidSet.card : ℝ) ≤ ((beta ((r₀ + 1) - 1) (r₀ + 1) : ℕ) : ℝ) := by
    dsimp [avoidSet]
    simpa using card_fullRowRankMapsAvoidingFirstBasisVector_le_beta r₀ r₀
  have hpoint : ∀ z : HVertex (Fin (t + (p + q))) V,
      (fun z : HVertex (Fin (t + (p + q))) V =>
        zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))) z =
        lower z -
          (((beta ((r₀ + 1) - 1) ((r₀ + 1) - 1) : ℕ) : ℝ)⁻¹) *
            avoidSet.sum (fun M => avoid M z) := by
    intro z
    have hrec :=
      zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding
        hF a0 (Fin.append a z)
    have hraw :
        zoomLevelLowerRawAvoidingFirstBasis F (Fin.last (s + (t + (p + q))))
            (Fin.cons a0 (Fin.append a z)) =
          avoidSet.sum (fun M => avoid M z) := by
      dsimp [avoid, avoidSet]
      unfold zoomLevelLowerRawAvoidingFirstBasis fullRowRankMapsAvoidingFirstBasisVector
      simp only [Fin.val_last]
      apply Finset.sum_congr rfl
      intro M _
      exact zoomLevel_recastTupleFunction_eq_of_tail_eq rfl _ _ F _
    dsimp [lower]
    rw [hrec]
    rw [hraw]
    simp [Fin.val_last, r₀]
  have hcauchy :=
    avg_sum_prefixFourierCoefficientFunction_sub_beta_inv_finset_sum_sq_le
      (r := r₀ + 1) B avoidSet hcard
      (fun z : HVertex (Fin (t + (p + q))) V =>
        zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z)))
      lower avoid (fun T : Fin q → V => Fin.append A T) hpoint
  simpa using hcauchy

/--
If the restricted mass of the lower zoom level and every correction mass (from maps avoiding the
first basis vector) are bounded by the same nonnegative quantity, then the restricted mass in the
`s ≥ 1` step of TR18-006 Lemma 3.20 is bounded by the Cauchy/beta factor times that common bound.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_of_mass_bounds
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    (bound : ℝ) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    0 ≤ bound →
    lemma320RestrictedFourierMass B lower A ≤ bound →
    (∀ M ∈ avoidSet, lemma320RestrictedFourierMass B (avoid M) A ≤ bound) →
    lemma320RestrictedFourierMass B current A ≤
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
          (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
        ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * bound) := by
  classical
  intro r₀ avoidSet current lower avoid hbound hlower havoid
  have hcauchy :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_cauchy
      B hF a0 a A
  have hcauchy' :
      lemma320RestrictedFourierMass B current A ≤
        (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          (lemma320RestrictedFourierMass B lower A +
            avoidSet.sum (fun M => lemma320RestrictedFourierMass B (avoid M) A)) := by
    simpa [lemma320RestrictedFourierMass, current, lower, avoid, avoidSet] using hcauchy
  have hsum_bound :
      avoidSet.sum (fun M => lemma320RestrictedFourierMass B (avoid M) A) ≤
        (avoidSet.card : ℝ) * bound := by
    calc
      avoidSet.sum (fun M => lemma320RestrictedFourierMass B (avoid M) A)
          ≤ avoidSet.sum (fun _M => bound) := by
            apply Finset.sum_le_sum
            intro M hM
            exact havoid M hM
      _ = (avoidSet.card : ℝ) * bound := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hinner_card :
      lemma320RestrictedFourierMass B lower A +
          avoidSet.sum (fun M => lemma320RestrictedFourierMass B (avoid M) A) ≤
        (1 + (avoidSet.card : ℝ)) * bound := by
    calc
      lemma320RestrictedFourierMass B lower A +
          avoidSet.sum (fun M => lemma320RestrictedFourierMass B (avoid M) A)
          ≤ bound + (avoidSet.card : ℝ) * bound := by
            exact add_le_add hlower hsum_bound
      _ = (1 + (avoidSet.card : ℝ)) * bound := by
            ring
  have hcard :
      (avoidSet.card : ℝ) ≤ ((beta r₀ (r₀ + 1) : ℕ) : ℝ) := by
    dsimp [avoidSet]
    exact card_fullRowRankMapsAvoidingFirstBasisVector_le_beta r₀ r₀
  have hinner_beta :
      (1 + (avoidSet.card : ℝ)) * bound ≤
        (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * bound := by
    have hcoeff :
        1 + (avoidSet.card : ℝ) ≤
          1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hbound
  have hfactor_nonneg :
      0 ≤ 1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
        (((beta r₀ r₀ : ℕ) : ℝ) ^ 2) := by
    positivity
  exact hcauchy'.trans
    (mul_le_mul_of_nonneg_left (hinner_card.trans hinner_beta) hfactor_nonneg)

/--
The `s ≥ 1` constant step in TR18-006 Lemma 3.20: if the lower zoom term and every correction term
satisfy the lower-rank paper bound with a common denominator, then the current restricted Fourier
mass satisfies the next paper constant with the same denominator.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_paper_step
    {s t p q n denom : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ denom eps →
    (∀ M ∈ avoidSet,
      lemma320RestrictedFourierMass B (avoid M) A ≤ lemma320PaperBound s r₀ denom eps) →
    lemma320RestrictedFourierMass B current A ≤
      lemma320PaperBound (s + 1) (r₀ + 1) denom eps := by
  classical
  intro r₀ avoidSet current lower avoid hlower havoid
  let prevBound : ℝ := lemma320PaperBound s r₀ denom eps
  have hprev_nonneg : 0 ≤ prevBound := by
    dsimp [prevBound, lemma320PaperBound]
    positivity
  have hstep :
      lemma320RestrictedFourierMass B current A ≤
        (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) := by
    simpa [prevBound, current, lower, avoid, avoidSet] using
      (avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_of_mass_bounds
        B hF a0 a A prevBound hprev_nonneg hlower havoid)
  let prevConst : ℝ := (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀)
  let currentConst : ℝ :=
    (2 : ℝ) ^ (2 * (s + 1) * (r₀ + 1) * (r₀ + 1) + 4 * (r₀ + 1) * (r₀ + 1))
  let betaFactor : ℝ :=
    (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
        (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ))
  let den : ℝ := (2 : ℝ) ^ denom
  have hconst : prevConst * betaFactor ≤ currentConst := by
    dsimp [prevConst, betaFactor, currentConst]
    simpa using
      lemma320_induction_beta_constant_le (s + 1) (r₀ + 1)
        (Nat.succ_pos s) (Nat.succ_pos r₀)
  have hscaled :
      (prevConst * betaFactor * eps) / den ≤ (currentConst * eps) / den := by
    have hmul : prevConst * betaFactor * eps ≤ currentConst * eps :=
      mul_le_mul_of_nonneg_right hconst heps
    exact div_le_div_of_nonneg_right hmul (by dsimp [den]; positivity)
  have hrewrite_left :
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
          (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
        ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) =
        (prevConst * betaFactor * eps) / den := by
    dsimp [prevBound, lemma320PaperBound, prevConst, betaFactor, den]
    ring
  have hrewrite_right :
      lemma320PaperBound (s + 1) (r₀ + 1) denom eps =
        (currentConst * eps) / den := by
    dsimp [lemma320PaperBound, currentConst, den]
  calc
    lemma320RestrictedFourierMass B current A
        ≤ (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) := hstep
    _ = (prevConst * betaFactor * eps) / den := hrewrite_left
    _ ≤ (currentConst * eps) / den := hscaled
    _ = lemma320PaperBound (s + 1) (r₀ + 1) denom eps := hrewrite_right.symm

/--
The `s ≥ 1` step of Lemma 3.20 when the hypotheses hold only with the shorter denominator
`(t + 2p + q)(r + n)` of the one-coordinate restriction, where `r = s + t + p + q`.

The conclusion has the ambient denominator `(t + 2p + q)(r + 1 + n)` but pays the loss
`2^(t + 2p + q)`; `lemma320_zoomLevel_succ_cons_append_sq_le_paper_of_shorterAmbient` absorbs this
loss into the next paper constant.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_shorter_ambient
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    let shortDenom : ℕ := (t + 2 * p + q) * (r₀ + n)
    let paperDenom : ℕ := (t + 2 * p + q) * ((r₀ + 1) + n)
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ shortDenom eps →
    (∀ M ∈ avoidSet,
      lemma320RestrictedFourierMass B (avoid M) A ≤ lemma320PaperBound s r₀ shortDenom eps) →
    lemma320RestrictedFourierMass B current A ≤
      (2 : ℝ) ^ (t + 2 * p + q) *
        lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps := by
  classical
  intro r₀ avoidSet current lower avoid shortDenom paperDenom hlower havoid
  have hstep :
      lemma320RestrictedFourierMass B current A ≤
        lemma320PaperBound (s + 1) (r₀ + 1) shortDenom eps := by
    simpa [shortDenom, current, lower, avoid, avoidSet] using
      (avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_paper_step
        (denom := (t + 2 * p + q) * (r₀ + n))
        B hF a0 a A heps hlower havoid)
  have hloss :
      lemma320PaperBound (s + 1) (r₀ + 1) shortDenom eps =
        (2 : ℝ) ^ (t + 2 * p + q) *
          lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps := by
    dsimp [shortDenom, paperDenom]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      lemma320PaperBound_denominator_succ_loss
        (s + 1) (r₀ + 1) (t + 2 * p + q) (r₀ + n) eps
  exact hstep.trans_eq hloss

/--
The `s ≥ 1` step of TR18-006 Lemma 3.20 with the shorter denominator absorbed: if the lower zoom
term and every correction term have restricted mass at most
`lemma320PaperBound s r ((t + 2p + q)(r + n)) eps`, then the current restricted mass is at most
the next paper bound `lemma320PaperBound (s + 1) (r + 1) ((t + 2p + q)(r + 1 + n)) eps`; the extra
factor `2^(t + 2p + q)` fits in the slack of the larger constant.
-/
theorem lemma320_zoomLevel_succ_cons_append_sq_le_paper_of_shorterAmbient
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    let shortDenom : ℕ := (t + 2 * p + q) * (r₀ + n)
    let paperDenom : ℕ := (t + 2 * p + q) * ((r₀ + 1) + n)
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ shortDenom eps →
    (∀ M ∈ avoidSet,
      lemma320RestrictedFourierMass B (avoid M) A ≤ lemma320PaperBound s r₀ shortDenom eps) →
    lemma320RestrictedFourierMass B current A ≤
      lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps := by
  classical
  intro r₀ avoidSet current lower avoid shortDenom paperDenom hlower havoid
  let prevBound : ℝ := lemma320PaperBound s r₀ shortDenom eps
  have hprev_nonneg : 0 ≤ prevBound := by
    dsimp [prevBound, lemma320PaperBound]
    positivity
  have hstep :
      lemma320RestrictedFourierMass B current A ≤
        (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) := by
    simpa [prevBound, current, lower, avoid, avoidSet] using
      (avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_of_mass_bounds
        B hF a0 a A prevBound hprev_nonneg hlower havoid)
  let prevConst : ℝ := (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀)
  let currentConst : ℝ :=
    (2 : ℝ) ^ (2 * (s + 1) * (r₀ + 1) * (r₀ + 1) + 4 * (r₀ + 1) * (r₀ + 1))
  let betaFactor : ℝ :=
    (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
        (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ))
  let c : ℕ := t + 2 * p + q
  have hdenom : paperDenom = shortDenom + c := by
    dsimp [paperDenom, shortDenom, c]
    ring
  have hconst : prevConst * betaFactor * (2 : ℝ) ^ c ≤ currentConst := by
    simpa [prevConst, betaFactor, currentConst, c, r₀] using
      lemma320_induction_beta_constant_with_denominator_loss_le s t p q
  have hscaled :
      (prevConst * betaFactor * eps) / (2 : ℝ) ^ shortDenom ≤
        (currentConst * eps) / (2 : ℝ) ^ paperDenom := by
    have hnum : prevConst * betaFactor * (2 : ℝ) ^ c * eps ≤ currentConst * eps :=
      mul_le_mul_of_nonneg_right hconst heps
    calc
      (prevConst * betaFactor * eps) / (2 : ℝ) ^ shortDenom
          = (prevConst * betaFactor * (2 : ℝ) ^ c * eps) /
              (2 : ℝ) ^ paperDenom := by
            rw [hdenom]
            rw [pow_add]
            field_simp [pow_ne_zero shortDenom (by norm_num : (2 : ℝ) ≠ 0),
              pow_ne_zero c (by norm_num : (2 : ℝ) ≠ 0)]
            ring
      _ ≤ (currentConst * eps) / (2 : ℝ) ^ paperDenom := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
  have hrewrite_left :
      (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
          (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
        ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) =
        (prevConst * betaFactor * eps) / (2 : ℝ) ^ shortDenom := by
    dsimp [prevBound, lemma320PaperBound, prevConst, betaFactor]
    ring
  have hrewrite_right :
      lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps =
        (currentConst * eps) / (2 : ℝ) ^ paperDenom := by
    dsimp [lemma320PaperBound, currentConst]
  calc
    lemma320RestrictedFourierMass B current A
        ≤ (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ)) * prevBound) := hstep
    _ = (prevConst * betaFactor * eps) / (2 : ℝ) ^ shortDenom := hrewrite_left
    _ ≤ (currentConst * eps) / (2 : ℝ) ^ paperDenom := hscaled
    _ = lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps := hrewrite_right.symm

end Grassmann.Pseudorandom
