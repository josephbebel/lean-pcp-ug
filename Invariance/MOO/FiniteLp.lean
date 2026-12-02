import Invariance.MOO.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities

/-!
# Finite weighted `L^p` inequalities

Norm inequalities on a finite probability space (`FiniteProbabilityMass`) used in the
hypercontractivity arguments of Mossel–O'Donnell–Oleszkiewicz (MOO): Jensen's inequality for
convex and concave functions, monotonicity of `L^p` norms in the exponent, homogeneity and the
Minkowski inequality for `lpNormReal`, and the estimate
`‖√(a² + C²)‖_q ≤ √(a² + ‖C‖_q²)` from Appendix A of MOO.
-/

namespace Invariance.MOO
section


open scoped BigOperators
open Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Jensen's inequality for finite weighted probability masses and convex functions. -/
theorem FiniteProbabilityMass.convexOn_avg_le
    (P : FiniteProbabilityMass Ω)
    (φ : ℝ → ℝ) (s : Set ℝ) (hφ : ConvexOn ℝ s φ)
    (f : Ω → ℝ) (hf : ∀ ω : Ω, f ω ∈ s) :
    φ (P.avg f) ≤ P.avg (fun ω : Ω => φ (f ω)) := by
  classical
  have hw_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ P.weight ω :=
    fun ω _hω => P.nonneg ω
  have hw_sum : ∑ ω ∈ (Finset.univ : Finset Ω), P.weight ω = 1 := by
    simpa using P.total
  have hmem : ∀ ω ∈ (Finset.univ : Finset Ω), f ω ∈ s :=
    fun ω _hω => hf ω
  have hJ := ConvexOn.map_sum_le hφ hw_nonneg hw_sum hmem
  change φ (∑ ω : Ω, P.weight ω * f ω) ≤
    ∑ ω : Ω, P.weight ω * φ (f ω)
  simpa [smul_eq_mul] using hJ

/-- Jensen's inequality for finite weighted probability masses and concave functions. -/
theorem FiniteProbabilityMass.avg_concaveOn_le
    (P : FiniteProbabilityMass Ω)
    (φ : ℝ → ℝ) (s : Set ℝ) (hφ : ConcaveOn ℝ s φ)
    (f : Ω → ℝ) (hf : ∀ ω : Ω, f ω ∈ s) :
    P.avg (fun ω : Ω => φ (f ω)) ≤ φ (P.avg f) := by
  classical
  have hw_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ P.weight ω :=
    fun ω _hω => P.nonneg ω
  have hw_sum : ∑ ω ∈ (Finset.univ : Finset Ω), P.weight ω = 1 := by
    simpa using P.total
  have hmem : ∀ ω ∈ (Finset.univ : Finset Ω), f ω ∈ s :=
    fun ω _hω => hf ω
  have hJ := ConcaveOn.le_map_sum hφ hw_nonneg hw_sum hmem
  change (∑ ω : Ω, P.weight ω * φ (f ω)) ≤
    φ (∑ ω : Ω, P.weight ω * f ω)
  simpa [smul_eq_mul] using hJ

/--
Concave Jensen for finite weighted averages:
`E[f^θ] ≤ (E[f])^θ` for `0 ≤ θ ≤ 1` and nonnegative `f`.
-/
theorem FiniteProbabilityMass.avg_rpow_le_rpow_avg
    (P : FiniteProbabilityMass Ω) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : Ω → ℝ) (hf : ∀ ω : Ω, 0 ≤ f ω) :
    P.avg (fun ω : Ω => (f ω) ^ θ) ≤ (P.avg f) ^ θ := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ θ) :=
    Real.concaveOn_rpow hθ0 hθ1
  exact FiniteProbabilityMass.avg_concaveOn_le P (fun t : ℝ => t ^ θ) (Set.Ici 0) hconc
    f (fun ω => hf ω)

/-- Convexity of `x ↦ |a + c x|^q` for `q ≥ 1`. -/
theorem convexOn_abs_affine_rpow
    {q : ℝ} (hq : 1 ≤ q) (a c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |a + c * x| ^ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _hx y _hy r s hr hs hrs
  have hlin :
      a + c * (r • x + s • y)
        = r * (a + c * x) + s * (a + c * y) := by
    have ha : a = r * a + s * a := by
      calc
        a = (r + s) * a := by rw [hrs]; ring
        _ = r * a + s * a := by ring
    dsimp
    nlinarith
  have habs :
      |a + c * (r • x + s • y)|
        ≤ r * |a + c * x| + s * |a + c * y| := by
    calc
      |a + c * (r • x + s • y)|
          = |r * (a + c * x) + s * (a + c * y)| := by rw [hlin]
      _ ≤ |r * (a + c * x)| + |s * (a + c * y)| := by
        simpa [Real.norm_eq_abs] using
          (norm_add_le (r * (a + c * x)) (s * (a + c * y)))
      _ = r * |a + c * x| + s * |a + c * y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
  have hsum_nonneg :
      0 ≤ r * |a + c * x| + s * |a + c * y| :=
    add_nonneg (mul_nonneg hr (abs_nonneg _)) (mul_nonneg hs (abs_nonneg _))
  have hmono :
      |a + c * (r • x + s • y)| ^ q
        ≤ (r * |a + c * x| + s * |a + c * y|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) habs (le_trans zero_le_one hq)
  have hconv :=
    (convexOn_rpow hq).2
      (show |a + c * x| ∈ Set.Ici (0 : ℝ) by
        show 0 ≤ |a + c * x|
        exact abs_nonneg _)
      (show |a + c * y| ∈ Set.Ici (0 : ℝ) by
        show 0 ≤ |a + c * y|
        exact abs_nonneg _)
      hr hs hrs
  exact hmono.trans (by simpa [smul_eq_mul] using hconv)

/--
Monotonicity of finite probability `L^p` norms:
if `0 < p ≤ r`, then `‖X‖_p ≤ ‖X‖_r`.
-/
theorem lpNormReal_mono_exponent
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) {p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) :
    lpNormReal P p X ≤ lpNormReal P r X := by
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  let θ : ℝ := p / r
  have hθ0 : 0 ≤ θ := div_nonneg hp.le hr.le
  have hθ1 : θ ≤ 1 := (div_le_one hr).mpr hpr
  have hpoint :
      (fun ω : Ω => (|X ω| ^ r) ^ θ) = fun ω : Ω => |X ω| ^ p := by
    funext ω
    have hx : 0 ≤ |X ω| := abs_nonneg _
    calc
      (|X ω| ^ r) ^ θ = |X ω| ^ (r * θ) :=
        (Real.rpow_mul hx r θ).symm
      _ = |X ω| ^ p := by
        have : r * θ = p := by
          dsimp [θ]
          field_simp [ne_of_gt hr]
        rw [this]
  have hJ :
      lpMomentReal P p X ≤ (lpMomentReal P r X) ^ θ := by
    have h :=
      FiniteProbabilityMass.avg_rpow_le_rpow_avg P hθ0 hθ1
        (fun ω : Ω => |X ω| ^ r)
        (fun ω : Ω => Real.rpow_nonneg (abs_nonneg _) r)
    simpa [lpMomentReal, hpoint] using h
  have hp_inv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hleft_nonneg : 0 ≤ lpMomentReal P p X :=
    lpMomentReal_nonneg P p X
  have hpow :=
    Real.rpow_le_rpow hleft_nonneg hJ hp_inv_nonneg
  have hright :
      ((lpMomentReal P r X) ^ θ) ^ p⁻¹ = (lpMomentReal P r X) ^ r⁻¹ := by
    have hMr : 0 ≤ lpMomentReal P r X := lpMomentReal_nonneg P r X
    calc
      ((lpMomentReal P r X) ^ θ) ^ p⁻¹
          = (lpMomentReal P r X) ^ (θ * p⁻¹) :=
            (Real.rpow_mul hMr θ p⁻¹).symm
      _ = (lpMomentReal P r X) ^ r⁻¹ := by
        have : θ * p⁻¹ = r⁻¹ := by
          dsimp [θ]
          field_simp [ne_of_gt hp, ne_of_gt hr]
        rw [this]
  simpa [lpNormReal, hright] using hpow

/-- Constants have their usual finite-probability `L^q` norm for every `q > 0`. -/
theorem lpNormReal_const
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 0 < q) (a : ℝ) :
    lpNormReal P q (fun _ : Ω => a) = |a| := by
  have havg : P.avg (fun _ : Ω => |a| ^ q) = |a| ^ q := by
    unfold FiniteProbabilityMass.avg
    rw [← Finset.sum_mul]
    rw [P.total]
    ring
  unfold lpNormReal lpMomentReal
  rw [havg]
  have ha : 0 ≤ |a| := abs_nonneg a
  calc
    (|a| ^ q) ^ q⁻¹ = |a| ^ (q * q⁻¹) :=
      (Real.rpow_mul ha q q⁻¹).symm
    _ = |a| ^ (1 : ℝ) := by
      have : q * q⁻¹ = (1 : ℝ) := mul_inv_cancel₀ (ne_of_gt hq)
      rw [this]
    _ = |a| := by simp

/-- Homogeneity of finite-probability real `L^q` norms. -/
theorem lpNormReal_smul
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 0 < q)
    (c : ℝ) (F : Ω → ℝ) :
    lpNormReal P q (fun ω : Ω => c * F ω)
      = |c| * lpNormReal P q F := by
  have hmoment :
      lpMomentReal P q (fun ω : Ω => c * F ω)
        = |c| ^ q * lpMomentReal P q F := by
    unfold lpMomentReal FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change P.weight ω * |c * F ω| ^ q = |c| ^ q * (P.weight ω * |F ω| ^ q)
    rw [abs_mul]
    have hc : 0 ≤ |c| := abs_nonneg c
    have hF : 0 ≤ |F ω| := abs_nonneg (F ω)
    rw [Real.mul_rpow hc hF]
    ring
  unfold lpNormReal
  rw [hmoment]
  have hcq : 0 ≤ |c| ^ q := Real.rpow_nonneg (abs_nonneg c) q
  have hM : 0 ≤ lpMomentReal P q F := lpMomentReal_nonneg P q F
  have hcroot : (|c| ^ q) ^ q⁻¹ = |c| := by
    calc
      (|c| ^ q) ^ q⁻¹ = |c| ^ (q * q⁻¹) :=
        (Real.rpow_mul (abs_nonneg c) q q⁻¹).symm
      _ = |c| ^ (1 : ℝ) := by
        have : q * q⁻¹ = (1 : ℝ) := mul_inv_cancel₀ (ne_of_gt hq)
        rw [this]
      _ = |c| := by simp
  calc
    (|c| ^ q * lpMomentReal P q F) ^ q⁻¹
        = (|c| ^ q) ^ q⁻¹ * (lpMomentReal P q F) ^ q⁻¹ :=
          Real.mul_rpow hcq hM
    _ = |c| * (lpMomentReal P q F) ^ q⁻¹ := by rw [hcroot]

@[simp] theorem lpNormReal_neg
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 0 < q) (F : Ω → ℝ) :
    lpNormReal P q (fun ω : Ω => -F ω) = lpNormReal P q F := by
  simpa using lpNormReal_smul P hq (-1) F

/-- Homogeneity of finite-probability `L^2` norms. -/
theorem l2Norm_smul
    (P : FiniteProbabilityMass Ω) (c : ℝ) (F : Ω → ℝ) :
    l2Norm P (fun ω : Ω => c * F ω) = |c| * l2Norm P F := by
  have hmoment :
      P.secondMoment (fun ω : Ω => c * F ω)
        = c ^ (2 : ℕ) * P.secondMoment F := by
    unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change P.weight ω * (c * F ω) ^ (2 : ℕ)
      = c ^ (2 : ℕ) * (P.weight ω * F ω ^ (2 : ℕ))
    ring
  unfold l2Norm
  rw [hmoment]
  rw [Real.sqrt_mul (sq_nonneg c) (P.secondMoment F)]
  rw [Real.sqrt_sq_eq_abs]

/-- Weighted finite-probability Minkowski inequality for real `L^q` norms. -/
theorem lpNormReal_add_le
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 1 ≤ q)
    (F G : Ω → ℝ) :
    lpNormReal P q (fun ω : Ω => F ω + G ω)
      ≤ lpNormReal P q F + lpNormReal P q G := by
  classical
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let W : Ω → ℝ := fun ω : Ω => (P.weight ω) ^ q⁻¹
  have hscale :
      ∀ H : Ω → ℝ,
        (∑ ω : Ω, (|W ω| * |H ω|) ^ q) = lpMomentReal P q H := by
    intro H
    unfold lpMomentReal FiniteProbabilityMass.avg W
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    have hw : 0 ≤ P.weight ω := P.nonneg ω
    have hW : 0 ≤ (P.weight ω) ^ q⁻¹ :=
      Real.rpow_nonneg hw q⁻¹
    calc
      (|(P.weight ω) ^ q⁻¹| * |H ω|) ^ q
          = ((P.weight ω) ^ q⁻¹ * |H ω|) ^ q := by
            rw [abs_of_nonneg hW]
      _ = ((P.weight ω) ^ q⁻¹) ^ q * |H ω| ^ q := by
            rw [Real.mul_rpow hW (abs_nonneg _)]
      _ = P.weight ω * |H ω| ^ q := by
            rw [Real.rpow_inv_rpow hw (ne_of_gt hq_pos)]
  have hscale_mul :
      ∀ H : Ω → ℝ,
        (∑ ω : Ω, |W ω * H ω| ^ q) = lpMomentReal P q H := by
    intro H
    calc
      (∑ ω : Ω, |W ω * H ω| ^ q)
          = ∑ ω : Ω, (|W ω| * |H ω|) ^ q := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            rw [abs_mul]
      _ = lpMomentReal P q H := hscale H
  have hleft :
      (∑ ω : Ω, |W ω * F ω + W ω * G ω| ^ q)
        = lpMomentReal P q (fun ω : Ω => F ω + G ω) := by
    calc
      (∑ ω : Ω, |W ω * F ω + W ω * G ω| ^ q)
          = ∑ ω : Ω, |W ω * (F ω + G ω)| ^ q := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring_nf
      _ = ∑ ω : Ω, (|W ω| * |F ω + G ω|) ^ q := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            rw [abs_mul]
      _ = lpMomentReal P q (fun ω : Ω => F ω + G ω) :=
            hscale (fun ω : Ω => F ω + G ω)
  have hmink :=
    Real.Lp_add_le (Finset.univ : Finset Ω)
      (fun ω : Ω => W ω * F ω) (fun ω : Ω => W ω * G ω) hq
  rw [hleft, hscale_mul F, hscale_mul G] at hmink
  simpa [lpNormReal, one_div] using hmink

/-- Squaring a function converts the `L^(q/2)` norm into the square of its `L^q` norm. -/
theorem lpNormReal_sq_eq_sq_lpNormReal
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 0 < q) (F : Ω → ℝ) :
    lpNormReal P (q / 2) (fun ω : Ω => F ω ^ (2 : ℕ))
      = (lpNormReal P q F) ^ (2 : ℕ) := by
  have hp_pos : 0 < q / 2 := half_pos hq
  have hmoment :
      lpMomentReal P (q / 2) (fun ω : Ω => F ω ^ (2 : ℕ))
        = lpMomentReal P q F := by
    unfold lpMomentReal
    refine congrArg (FiniteProbabilityMass.avg P) ?_
    funext ω
    have hF : 0 ≤ |F ω| := abs_nonneg (F ω)
    calc
      |F ω ^ (2 : ℕ)| ^ (q / 2)
          = (|F ω| ^ (2 : ℕ)) ^ (q / 2) := by
            rw [abs_pow]
      _ = |F ω| ^ ((2 : ℝ) * (q / 2)) := by
            rw [← Real.rpow_natCast]
            exact (Real.rpow_mul hF (2 : ℝ) (q / 2)).symm
      _ = |F ω| ^ q := by
            congr 1
            ring
  unfold lpNormReal
  rw [hmoment]
  have hM : 0 ≤ lpMomentReal P q F := lpMomentReal_nonneg P q F
  calc
      (lpMomentReal P q F) ^ (q / 2)⁻¹
        = (lpMomentReal P q F) ^ (2 * q⁻¹) := by
          congr 1
          field_simp [ne_of_gt hq]
    _ = (lpMomentReal P q F) ^ (q⁻¹ * (2 : ℝ)) := by
          congr 1
          ring
    _ = ((lpMomentReal P q F) ^ q⁻¹) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_mul hM q⁻¹ (2 : ℝ)

/--
The `q/2` Minkowski estimate from Appendix A of MOO: for `q ≥ 2`,
`‖√(a² + C²)‖_q ≤ √(a² + ‖C‖_q²)`.
-/
theorem lpNormReal_sqrt_sq_add_sq_le
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 2 ≤ q)
    (a : ℝ) (C : Ω → ℝ) :
    lpNormReal P q (fun ω : Ω => Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ)))
      ≤ Real.sqrt (a ^ (2 : ℕ) + (lpNormReal P q C) ^ (2 : ℕ)) := by
  let p : ℝ := q / 2
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hD_nonneg : ∀ ω : Ω, 0 ≤ a ^ (2 : ℕ) + C ω ^ (2 : ℕ) :=
    fun ω => add_nonneg (sq_nonneg a) (sq_nonneg (C ω))
  have hmoment_sqrt :
      lpMomentReal P q
          (fun ω : Ω => Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ)))
        = lpMomentReal P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ)) := by
    unfold lpMomentReal
    refine congrArg (FiniteProbabilityMass.avg P) ?_
    funext ω
    have hD : 0 ≤ a ^ (2 : ℕ) + C ω ^ (2 : ℕ) := hD_nonneg ω
    calc
      |Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ))| ^ q
          = (Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ))) ^ q := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = ((a ^ (2 : ℕ) + C ω ^ (2 : ℕ)) ^ ((1 : ℝ) / 2)) ^ q := by
            rw [Real.sqrt_eq_rpow]
      _ = (a ^ (2 : ℕ) + C ω ^ (2 : ℕ)) ^ p := by
            rw [← Real.rpow_mul hD ((1 : ℝ) / 2) q]
            congr 1
            dsimp [p]
            ring
      _ = |a ^ (2 : ℕ) + C ω ^ (2 : ℕ)| ^ p := by
            rw [abs_of_nonneg hD]
  have hsqrt_sq :
      (lpNormReal P q
          (fun ω : Ω => Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ)))) ^ (2 : ℕ)
        =
      lpNormReal P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ)) := by
    unfold lpNormReal
    rw [hmoment_sqrt]
    have hM :
        0 ≤ lpMomentReal P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ)) :=
      lpMomentReal_nonneg P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))
    calc
      ((lpMomentReal P p
          (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))) ^ q⁻¹) ^ (2 : ℕ)
          = (lpMomentReal P p
              (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))) ^ (q⁻¹ * 2) := by
            rw [← Real.rpow_natCast]
            exact (Real.rpow_mul hM q⁻¹ (2 : ℝ)).symm
      _ = (lpMomentReal P p
              (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))) ^ p⁻¹ := by
            congr 1
            dsimp [p]
            field_simp [ne_of_gt hq_pos]
  have hmink :
      lpNormReal P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))
        ≤ a ^ (2 : ℕ) + (lpNormReal P q C) ^ (2 : ℕ) := by
    have htri :=
      lpNormReal_add_le P hp
        (fun _ : Ω => a ^ (2 : ℕ)) (fun ω : Ω => C ω ^ (2 : ℕ))
    calc
      lpNormReal P p (fun ω : Ω => a ^ (2 : ℕ) + C ω ^ (2 : ℕ))
          ≤
        lpNormReal P p (fun _ : Ω => a ^ (2 : ℕ))
          + lpNormReal P p (fun ω : Ω => C ω ^ (2 : ℕ)) := htri
      _ = a ^ (2 : ℕ) + (lpNormReal P q C) ^ (2 : ℕ) := by
            rw [lpNormReal_const P hp_pos, abs_of_nonneg (sq_nonneg a)]
            rw [lpNormReal_sq_eq_sq_lpNormReal P hq_pos C]
  have hsq_le :
      (lpNormReal P q
          (fun ω : Ω => Real.sqrt (a ^ (2 : ℕ) + C ω ^ (2 : ℕ)))) ^ (2 : ℕ)
        ≤ a ^ (2 : ℕ) + (lpNormReal P q C) ^ (2 : ℕ) := by
    rw [hsqrt_sq]
    exact hmink
  exact Real.le_sqrt_of_sq_le hsq_le

end

end
end Invariance.MOO
