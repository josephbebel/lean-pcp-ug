import Invariance.MOO.Bernoulli
import Invariance.Mossel.Wolff.Eta
import Invariance.Mossel.Wolff.Convexity
import Invariance.Mossel.Wolff.Tangent
import Invariance.Mossel.Wolff.NoisySquare
import Invariance.Mossel.Wolff.Homogeneity
import Invariance.Mossel.Wolff.Positivity
import Invariance.Mossel.Wolff.Parameter

/-!
# Sharp two-point hypercontractivity of Wolff

This file proves the sharp hypercontractive estimate for one biased bit stated before Lemma 2.1
of P. Wolff, *Hypercontractivity of simple random variables*. On the two-point space with masses
`alpha` (at `true`) and `1 - alpha`, let `X` be the centered coordinate
`wolffCenteredTwoPoint alpha`. Then `‖a + η b X‖_q ≤ ‖a + b X‖_2` with `η = wolffEta q alpha`.

* `wolffTwoPoint_affine_half`: the symmetric case `alpha = 1/2`, `2 ≤ q` (Wolff's equation
  (2.1)), which is the one-bit Bonami inequality; here `wolffEta q (1/2) = (q-1)^(-1/2)` is the
  endpoint value that `wolffEta` sets explicitly.
* `wolffTwoPoint_affine`: the asymmetric case `0 < alpha < 1/2`, `2 < q`.

The asymmetric case first proves the Latała–Oleszkiewicz `L^p → L²` contraction for
`1 ≤ p ≤ 2` (`wolffLo_lp_to_l2`) and then passes to `L² → L^q` by duality with the conjugate
exponent `p = q / (q - 1)` (`wolffLo_l2_to_lq`).
-/

namespace Invariance.Mossel


open Invariance.MOO Probability

noncomputable section

/-- The two-point probability mass on `Bool` with weight `α` on `true` and `1 - α` on `false`.
Through `wolffCenteredTwoPoint` it is Wolff's law `(1-α) δ_(-α) + α δ_(1-α)`. -/
def wolffTwoPointMass (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    FiniteProbabilityMass Bool where
  weight omega := if omega then α else 1 - α
  nonneg omega := by
    cases omega
    · exact sub_nonneg.mpr hα1
    · exact hα0
  total := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by
      ext omega
      cases omega <;> simp
    rw [huniv]
    simp

/-- The centered coordinate of `wolffTwoPointMass α`: `1 - α` at `true` and `-α` at `false`. -/
def wolffCenteredTwoPoint (α : ℝ) (omega : Bool) : ℝ :=
  if omega then 1 - α else -α

/--
Wolff equation (2.1): the sharp asymmetric two-point theorem at
`alpha = 1 / 2` is exactly the one-bit Bonami inequality.
-/
theorem wolffTwoPoint_affine_half (q : ℝ) (hq : 2 ≤ q) :
    ScalarAffineHypercontractive2qReal
      (wolffTwoPointMass (1 / 2) (by norm_num) (by norm_num)) q
      (wolffEta q (1 / 2)) (wolffCenteredTwoPoint (1 / 2)) := by
  have hmass :
      wolffTwoPointMass (1 / 2) (by norm_num) (by norm_num) =
        uniformBoolMass := by
    unfold wolffTwoPointMass uniformBoolMass
    congr
    funext omega
    cases omega <;> norm_num
  rw [hmass]
  intro a b
  have h :=
    rademacher_affine_bonami hq
      (Real.rpow_nonneg (by linarith : 0 ≤ q - 1) _)
      (le_refl ((q - 1) ^ (-(1 / 2 : ℝ)))) a (b / 2)
  have hleft :
      (fun omega : Bool =>
        a + wolffEta q (1 / 2) * b * wolffCenteredTwoPoint (1 / 2) omega) =
      (fun omega : Bool =>
        a + (q - 1) ^ (-(1 / 2 : ℝ)) * (b / 2) * rademacher omega) := by
    rw [wolffEta_half]
    funext omega
    cases omega <;> simp [wolffCenteredTwoPoint, rademacher] <;> ring
  have hright :
      (fun omega : Bool => a + b * wolffCenteredTwoPoint (1 / 2) omega) =
      (fun omega : Bool => a + (b / 2) * rademacher omega) := by
    funext omega
    cases omega <;> simp [wolffCenteredTwoPoint, rademacher] <;> ring
  rw [hleft, hright]
  exact h

lemma wolffTwoPointMass_avg
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (f : Bool → ℝ) :
    (wolffTwoPointMass lambda hlambda0 hlambda1).avg f =
      lambda * f true + (1 - lambda) * f false := by
  unfold wolffTwoPointMass FiniteProbabilityMass.avg
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by
    ext omega
    cases omega <;> simp
  rw [huniv]
  simp
  ring

/-- The noise operator on the two-point space with masses `lambda, 1 - lambda`:
`f ↦ μ + √r* (f - μ)`, where `μ` is the mean of `f` and `r* = wolffLoRStar lambda p`. -/
def wolffLoNoise (lambda p : ℝ) (f : Bool → ℝ) (omega : Bool) : ℝ :=
  let mu := wolffLoTwoPointMean lambda (f true) (f false)
  mu + Real.sqrt (wolffLoRStar lambda p) * (f omega - mu)

lemma wolffLoNoise_secondMoment
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (f : Bool → ℝ) :
    (wolffTwoPointMass lambda hlambda.le (by linarith)).secondMoment
        (wolffLoNoise lambda p f) =
      wolffLoTwoPointNoisySquare lambda p (f true) (f false) := by
  have hr := wolffLoRStar_mem_Icc hlambda hhalf hp1 hp2
  have hsqrt : Real.sqrt (wolffLoRStar lambda p) ^ (2 : ℕ) =
      wolffLoRStar lambda p := Real.sq_sqrt hr.1
  unfold FiniteProbabilityMass.secondMoment
  rw [wolffTwoPointMass_avg]
  unfold wolffLoNoise wolffLoTwoPointNoisySquare wolffLoTwoPointDeltaSq
  dsimp
  unfold wolffLoTwoPointMean
  ring_nf
  rw [hsqrt]

lemma wolffTwoPointMass_lpMomentReal
    {lambda p : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (f : Bool → ℝ) :
    lpMomentReal (wolffTwoPointMass lambda hlambda0 hlambda1) p f =
      wolffLoTwoPointPMoment lambda p |f true| |f false| := by
  unfold lpMomentReal
  rw [wolffTwoPointMass_avg]
  unfold wolffLoTwoPointPMoment
  rfl

lemma wolffTwoPointMass_lpNormReal_sq
    {lambda p : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (hp : 0 < p) (f : Bool → ℝ) :
    lpNormReal (wolffTwoPointMass lambda hlambda0 hlambda1) p f ^ (2 : ℕ) =
      wolffLoTwoPointPMoment lambda p |f true| |f false| ^ (2 / p) := by
  unfold lpNormReal
  rw [wolffTwoPointMass_lpMomentReal]
  have hM : 0 ≤ wolffLoTwoPointPMoment lambda p |f true| |f false| := by
    unfold wolffLoTwoPointPMoment
    exact add_nonneg
      (mul_nonneg hlambda0 (Real.rpow_nonneg (abs_nonneg _) p))
      (mul_nonneg (sub_nonneg.mpr hlambda1) (Real.rpow_nonneg (abs_nonneg _) p))
  rw [← Real.rpow_natCast]
  calc
    (wolffLoTwoPointPMoment lambda p |f true| |f false| ^ p⁻¹) ^ (2 : ℝ) =
        wolffLoTwoPointPMoment lambda p |f true| |f false| ^ (p⁻¹ * 2) :=
      (Real.rpow_mul hM p⁻¹ 2).symm
    _ = _ := by
      congr 1
      field_simp [hp.ne']

/-- The Latała–Oleszkiewicz contraction: for `0 < lambda < 1/2` and `1 ≤ p ≤ 2`, the noise
operator `wolffLoNoise lambda p` maps `L^p` to `L²` with norm at most `1`. -/
lemma wolffLo_lp_to_l2
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (f : Bool → ℝ) :
    l2Norm (wolffTwoPointMass lambda hlambda.le (by linarith))
        (wolffLoNoise lambda p f) ≤
      lpNormReal (wolffTwoPointMass lambda hlambda.le (by linarith)) p f := by
  let P := wolffTwoPointMass lambda hlambda.le (by linarith)
  have hsquare := wolffLo_contraction (u := f true) (v := f false)
    hlambda hhalf hp1 hp2
  have hl2sq : l2Norm P (wolffLoNoise lambda p f) ^ (2 : ℕ) =
      wolffLoTwoPointNoisySquare lambda p (f true) (f false) := by
    unfold l2Norm
    rw [Real.sq_sqrt]
    · dsimp [P]
      exact wolffLoNoise_secondMoment hlambda hhalf hp1 hp2 f
    · exact P.secondMoment_nonneg _
  have hlpsq : lpNormReal P p f ^ (2 : ℕ) =
      wolffLoTwoPointPMoment lambda p |f true| |f false| ^ (2 / p) := by
    dsimp [P]
    exact wolffTwoPointMass_lpNormReal_sq hlambda.le (by linarith)
      (zero_lt_one.trans_le hp1) f
  apply (sq_le_sq₀ (l2Norm_nonneg P _) (lpNormReal_nonneg P p f)).mp
  rw [hl2sq, hlpsq]
  exact hsquare

/-- The signed dual power used in finite weighted `L^p`--`L^q` duality. -/
def wolffLoDualPower (q x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (q - 1) else -((-x) ^ (q - 1))

lemma mul_wolffLoDualPower
    {q x : ℝ} (hq : 1 < q) : x * wolffLoDualPower q x = |x| ^ q := by
  by_cases hx0 : x = 0
  · subst x
    simp [wolffLoDualPower, Real.zero_rpow (by linarith : q ≠ 0)]
  by_cases hx : 0 ≤ x
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    simp only [wolffLoDualPower, hx, ite_true, abs_of_nonneg hx]
    calc
      x * x ^ (q - 1) = x ^ (1 : ℝ) * x ^ (q - 1) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (q - 1)) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ q := by ring_nf
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hneg : 0 < -x := neg_pos.mpr hxneg
    simp only [wolffLoDualPower, hx, ite_false, abs_of_neg hxneg]
    calc
      x * -((-x) ^ (q - 1)) = (-x) * (-x) ^ (q - 1) := by ring
      _ = (-x) ^ (1 : ℝ) * (-x) ^ (q - 1) := by rw [Real.rpow_one]
      _ = (-x) ^ ((1 : ℝ) + (q - 1)) := (Real.rpow_add hneg _ _).symm
      _ = (-x) ^ q := by ring_nf

lemma abs_wolffLoDualPower_rpow
    {p q x : ℝ} (hq : 1 < q) (hpq : (q - 1) * p = q) :
    |wolffLoDualPower q x| ^ p = |x| ^ q := by
  by_cases hx0 : x = 0
  · subst x
    have hp0 : 0 < p := by nlinarith
    rw [show wolffLoDualPower q 0 = 0 by
      simp [wolffLoDualPower, Real.zero_rpow (by linarith : q - 1 ≠ 0)]]
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : q ≠ 0)]
  have habs : 0 < |x| := abs_pos.mpr hx0
  have hdualAbs : |wolffLoDualPower q x| = |x| ^ (q - 1) := by
    by_cases hx : 0 ≤ x
    · simp [wolffLoDualPower, hx, abs_of_nonneg hx,
        abs_of_nonneg (Real.rpow_nonneg hx _)]
    · have hxneg : x < 0 := lt_of_not_ge hx
      simp [wolffLoDualPower, hx, abs_of_neg hxneg,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ -x) _)]
  rw [hdualAbs]
  calc
    (|x| ^ (q - 1)) ^ p = |x| ^ ((q - 1) * p) :=
      (Real.rpow_mul habs.le (q - 1) p).symm
    _ = |x| ^ q := by rw [hpq]

lemma wolffLoDualPower_product_avg
    {lambda q : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (hq : 1 < q) (G : Bool → ℝ) :
    (wolffTwoPointMass lambda hlambda0 hlambda1).avg
        (fun omega => G omega * wolffLoDualPower q (G omega)) =
      lpMomentReal (wolffTwoPointMass lambda hlambda0 hlambda1) q G := by
  unfold lpMomentReal
  apply congrArg ((wolffTwoPointMass lambda hlambda0 hlambda1).avg)
  funext omega
  exact mul_wolffLoDualPower hq

lemma wolffLoDualPower_lpMoment
    {lambda p q : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (hq : 1 < q) (hpq : (q - 1) * p = q) (G : Bool → ℝ) :
    lpMomentReal (wolffTwoPointMass lambda hlambda0 hlambda1) p
        (fun omega => wolffLoDualPower q (G omega)) =
      lpMomentReal (wolffTwoPointMass lambda hlambda0 hlambda1) q G := by
  unfold lpMomentReal
  apply congrArg ((wolffTwoPointMass lambda hlambda0 hlambda1).avg)
  funext omega
  exact abs_wolffLoDualPower_rpow hq hpq

lemma wolffLoNoise_avg_mul_comm
    {lambda p : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (f g : Bool → ℝ) :
    (wolffTwoPointMass lambda hlambda0 hlambda1).avg
        (fun omega => wolffLoNoise lambda p f omega * g omega) =
      (wolffTwoPointMass lambda hlambda0 hlambda1).avg
        (fun omega => f omega * wolffLoNoise lambda p g omega) := by
  rw [wolffTwoPointMass_avg, wolffTwoPointMass_avg]
  unfold wolffLoNoise wolffLoTwoPointMean
  dsimp
  ring

/-- Finite weighted duality turns Wolff's self-adjoint `L^p → L²` estimate
into the sharp `L² → L^q` estimate. -/
lemma wolffLo_l2_to_lq
    {lambda q : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) (g : Bool → ℝ) :
    lpNormReal (wolffTwoPointMass lambda hlambda.le (by linarith)) q
        (wolffLoNoise lambda (wolffConjugate q) g) ≤
      l2Norm (wolffTwoPointMass lambda hlambda.le (by linarith)) g := by
  let p := wolffConjugate q
  let P := wolffTwoPointMass lambda hlambda.le (by linarith)
  let G := wolffLoNoise lambda p g
  let H := fun omega : Bool => wolffLoDualPower q (G omega)
  let M := lpMomentReal P q G
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hp0 : 0 < p := by
    dsimp [p, wolffConjugate]
    exact div_pos hq0 hqm1
  have hp1 : 1 ≤ p := by
    dsimp [p, wolffConjugate]
    rw [le_div_iff₀ hqm1]
    linarith
  have hp2 : p ≤ 2 := by
    dsimp [p, wolffConjugate]
    rw [div_le_iff₀ hqm1]
    linarith
  have hpq : (q - 1) * p = q := by
    dsimp [p, wolffConjugate]
    field_simp [hqm1.ne']
  have hinvSum : q⁻¹ + p⁻¹ = 1 := by
    dsimp [p, wolffConjugate]
    field_simp [hq0.ne', hqm1.ne']
    ring
  have hM0 : 0 ≤ M := lpMomentReal_nonneg P q G
  by_cases hMz : M = 0
  · have hleft : lpNormReal P q G = 0 := by
      unfold lpNormReal
      rw [show lpMomentReal P q G = 0 by exact hMz]
      exact Real.zero_rpow (inv_ne_zero hq0.ne')
    dsimp [P, G] at hleft ⊢
    rw [hleft]
    exact l2Norm_nonneg _ _
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
    have hcontract := wolffLo_lp_to_l2 hlambda hhalf hp1 hp2 H
    have hself : P.avg (fun omega => G omega * H omega) =
        P.avg (fun omega => g omega * wolffLoNoise lambda p H omega) := by
      dsimp [P, G, H]
      exact wolffLoNoise_avg_mul_comm (p := p) hlambda.le (by linarith) g
        (fun omega => wolffLoDualPower q (wolffLoNoise lambda p g omega))
    have hdualProduct : P.avg (fun omega => G omega * H omega) = M := by
      dsimp [P, G, H, M]
      exact wolffLoDualPower_product_avg hlambda.le (by linarith) hq1 _
    have hcs := P.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      g (wolffLoNoise lambda p H)
    have hMbound : M ≤ l2Norm P g * l2Norm P (wolffLoNoise lambda p H) := by
      rw [← hdualProduct, hself]
      exact (le_abs_self _).trans (by
        simpa [l2Norm] using hcs)
    have hcontract' : l2Norm P (wolffLoNoise lambda p H) ≤ lpNormReal P p H := by
      dsimp [P] at hcontract ⊢
      exact hcontract
    have hdualMoment : lpMomentReal P p H = M := by
      dsimp [P, G, H, M]
      exact wolffLoDualPower_lpMoment hlambda.le (by linarith) hq1 hpq _
    have hdualNorm : lpNormReal P p H = Real.rpow M p⁻¹ := by
      unfold lpNormReal
      rw [hdualMoment]
    have hcontractM :
        l2Norm P (wolffLoNoise lambda p H) ≤ Real.rpow M p⁻¹ := by
      rw [← hdualNorm]
      exact hcontract'
    have hbound : M ≤ l2Norm P g * Real.rpow M p⁻¹ :=
      hMbound.trans (mul_le_mul_of_nonneg_left hcontractM (l2Norm_nonneg P g))
    have hfactor :
        M = Real.rpow M q⁻¹ * Real.rpow M p⁻¹ := by
      calc
        M = M ^ (q⁻¹ + p⁻¹) := by rw [hinvSum, Real.rpow_one]
        _ = Real.rpow M q⁻¹ * Real.rpow M p⁻¹ :=
          Real.rpow_add hMpos _ _
    have hbound' :
        Real.rpow M q⁻¹ * Real.rpow M p⁻¹ ≤
          l2Norm P g * Real.rpow M p⁻¹ := by
      calc
        Real.rpow M q⁻¹ * Real.rpow M p⁻¹ = M := hfactor.symm
        _ ≤ _ := hbound
    have hpinvPos : 0 < Real.rpow M p⁻¹ := Real.rpow_pos_of_pos hMpos _
    have hroot : Real.rpow M q⁻¹ ≤ l2Norm P g :=
      le_of_mul_le_mul_right hbound' hpinvPos
    dsimp [P, G, M] at hroot ⊢
    exact hroot

lemma wolffLoTwoPointMean_affine_centered
    {lambda a b : ℝ} :
    wolffLoTwoPointMean lambda
        (a + b * wolffCenteredTwoPoint lambda true)
        (a + b * wolffCenteredTwoPoint lambda false) = a := by
  unfold wolffLoTwoPointMean wolffCenteredTwoPoint
  simp
  ring

lemma wolffLoNoise_affine_centered
    {lambda q a b : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hq : 2 < q) (omega : Bool) :
    wolffLoNoise lambda (wolffConjugate q)
        (fun xi => a + b * wolffCenteredTwoPoint lambda xi) omega =
      a + wolffEta q lambda * b * wolffCenteredTwoPoint lambda omega := by
  unfold wolffLoNoise
  rw [wolffLoTwoPointMean_affine_centered]
  rw [sqrt_wolffLoRStar_eq_wolffEta hlambda hhalf hq]
  ring

/-- The sharp asymmetric Wolff two-point contraction for `0 < alpha < 1/2`. -/
theorem wolffTwoPoint_affine
    {alpha q : ℝ} (halpha : 0 < alpha) (hhalf : alpha < 1 / 2)
    (hq : 2 < q) :
    ScalarAffineHypercontractive2qReal
      (wolffTwoPointMass alpha halpha.le (by linarith)) q
      (wolffEta q alpha) (wolffCenteredTwoPoint alpha) := by
  intro a b
  have h := wolffLo_l2_to_lq halpha hhalf hq
    (fun omega => a + b * wolffCenteredTwoPoint alpha omega)
  have hnoise :
      wolffLoNoise alpha (wolffConjugate q)
          (fun omega => a + b * wolffCenteredTwoPoint alpha omega) =
        fun omega =>
          a + wolffEta q alpha * b * wolffCenteredTwoPoint alpha omega := by
    funext omega
    exact wolffLoNoise_affine_centered halpha hhalf hq omega
  rw [hnoise] at h
  exact h

end

end Invariance.Mossel
