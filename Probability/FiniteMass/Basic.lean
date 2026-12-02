import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Weighted finite probability spaces

Finite probability masses `FiniteProbabilityMass` with real weights, their weighted
expectation, and second, third and fourth moments. One-coordinate replacement lemmas for the
uniform `Probability.avg` need a weighted version when a coordinate pair is sampled from a joint
distribution and the two endpoint increments live on its two marginals. This file proves the
weighted expectation algebra for that setting (weighted Cauchy-Schwarz, moment comparisons,
mixed third-moment bounds), and defines the maximal-correlation bound on a weighted pair
distribution.
-/

namespace Probability

noncomputable section

/-- The mixed third-moment scale `α √β + √α β` for second moments `α` and `β`; under
fourth-moment control the mixed third moment is at most `K` times this scale
(`mixedThirdMoment_le_of_sqrtFourthMomentBounds`). -/
def mixedMomentError (α β : ℝ) : ℝ :=
  α * Real.sqrt β + Real.sqrt α * β

theorem mixedMomentError_comm (α β : ℝ) :
    mixedMomentError α β = mixedMomentError β α := by
  unfold mixedMomentError
  ring

/--
A finite probability mass on a type: nonnegative real weights summing to `1`.

The mass is real-valued rather than `NNReal` so that the analytic inequalities built on it stay
in the same scalar type as the replacement lemmas for `Probability.avg`.
-/
structure FiniteProbabilityMass (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω : Ω, 0 ≤ weight ω
  total : (∑ ω : Ω, weight ω) = 1

namespace FiniteProbabilityMass

variable {Ω X Y : Type*}

/-- Weighted expectation. -/
def avg [Fintype Ω] (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.weight ω * f ω

/-- Weighted second moment. -/
def secondMoment [Fintype Ω] (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  P.avg (fun ω : Ω => f ω ^ (2 : ℕ))

/-- Weighted third absolute moment. -/
def thirdAbsMoment [Fintype Ω] (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  P.avg (fun ω : Ω => |f ω| ^ (3 : ℕ))

/-- Weighted fourth absolute moment. -/
def fourthAbsMoment [Fintype Ω] (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  P.avg (fun ω : Ω => |f ω| ^ (4 : ℕ))

/-- The weighted mixed third moment `E[|f|² |g| + |f| |g|²]`, which appears in one-coordinate
Taylor remainders. -/
def mixedThirdMoment [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) : ℝ :=
  P.avg fun ω : Ω =>
    |f ω| ^ (2 : ℕ) * |g ω| + |f ω| * |g ω| ^ (2 : ℕ)

theorem avg_const [Fintype Ω] (P : FiniteProbabilityMass Ω) (c : ℝ) :
    P.avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [← Finset.sum_mul]
  rw [P.total]
  ring

theorem avg_nonneg [Fintype Ω] (P : FiniteProbabilityMass Ω) {f : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω) :
    0 ≤ P.avg f := by
  unfold avg
  exact Finset.sum_nonneg fun ω _hω => mul_nonneg (P.nonneg ω) (hf ω)

theorem avg_le_of_pointwise [Fintype Ω] (P : FiniteProbabilityMass Ω)
    {f g : Ω → ℝ} (hfg : ∀ ω : Ω, f ω ≤ g ω) :
    P.avg f ≤ P.avg g := by
  unfold avg
  exact Finset.sum_le_sum fun ω _hω =>
    mul_le_mul_of_nonneg_left (hfg ω) (P.nonneg ω)

theorem avg_add [Fintype Ω] (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    P.avg (fun ω : Ω => f ω + g ω) = P.avg f + P.avg g := by
  unfold avg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

theorem avg_sub_const [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f : Ω → ℝ) (c : ℝ) :
    P.avg (fun ω : Ω => f ω - c) = P.avg f - c := by
  unfold avg
  calc
    (∑ ω : Ω, P.weight ω * (f ω - c))
        = ∑ ω : Ω, (P.weight ω * f ω - P.weight ω * c) := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
    _ = (∑ ω : Ω, P.weight ω * f ω) -
          ∑ ω : Ω, P.weight ω * c := by
            rw [Finset.sum_sub_distrib]
    _ = (∑ ω : Ω, P.weight ω * f ω) - c := by
            rw [← Finset.sum_mul, P.total]
            ring

theorem secondMoment_nonneg [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f : Ω → ℝ) :
    0 ≤ P.secondMoment f := by
  exact P.avg_nonneg fun ω : Ω => sq_nonneg (f ω)

private theorem sqrt_weight_mul_sqrt_weight [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (ω : Ω) :
    Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω) = P.weight ω := by
  rw [← sq]
  exact Real.sq_sqrt (P.nonneg ω)

/--
Weighted finite Cauchy-Schwarz.  This is the main analytic fact needed to pass
from a finite weighted joint sample to covariance/moment bounds in the
replacement argument.
-/
theorem avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    P.avg (fun ω : Ω => f ω * g ω)
      ≤ Real.sqrt (P.secondMoment f) * Real.sqrt (P.secondMoment g) := by
  classical
  let F : Ω → ℝ := fun ω => Real.sqrt (P.weight ω) * f ω
  let G : Ω → ℝ := fun ω => Real.sqrt (P.weight ω) * g ω
  have hcs :
      (∑ ω : Ω, F ω * G ω)
        ≤ Real.sqrt (∑ ω : Ω, F ω ^ (2 : ℕ)) *
          Real.sqrt (∑ ω : Ω, G ω ^ (2 : ℕ)) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset Ω)) F G
  have hfg :
      (∑ ω : Ω, F ω * G ω)
        = P.avg (fun ω : Ω => f ω * g ω) := by
    unfold avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      F ω * G ω
          = (Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω)) *
              (f ω * g ω) := by
              simp [F, G]
              ring
      _ = P.weight ω * (f ω * g ω) := by
              rw [sqrt_weight_mul_sqrt_weight P ω]
  have hf2 :
      (∑ ω : Ω, F ω ^ (2 : ℕ)) = P.secondMoment f := by
    unfold secondMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      F ω ^ (2 : ℕ)
          = (Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω)) *
              (f ω ^ (2 : ℕ)) := by
              simp [F]
              ring
      _ = P.weight ω * f ω ^ (2 : ℕ) := by
              rw [sqrt_weight_mul_sqrt_weight P ω]
  have hg2 :
      (∑ ω : Ω, G ω ^ (2 : ℕ)) = P.secondMoment g := by
    unfold secondMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    calc
      G ω ^ (2 : ℕ)
          = (Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω)) *
              (g ω ^ (2 : ℕ)) := by
              simp [G]
              ring
      _ = P.weight ω * g ω ^ (2 : ℕ) := by
              rw [sqrt_weight_mul_sqrt_weight P ω]
  rw [← hfg]
  simpa [hf2, hg2] using hcs

theorem abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    |P.avg (fun ω : Ω => f ω * g ω)|
      ≤ Real.sqrt (P.secondMoment f) * Real.sqrt (P.secondMoment g) := by
  have hupper :=
    P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment f g
  have hnegUpper :
      -P.avg (fun ω : Ω => f ω * g ω)
        ≤ Real.sqrt (P.secondMoment f) * Real.sqrt (P.secondMoment g) := by
    have hcs :=
      P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        (fun ω : Ω => -f ω) g
    have hleft :
        P.avg (fun ω : Ω => (-f ω) * g ω)
          = -P.avg (fun ω : Ω => f ω * g ω) := by
      unfold avg
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    have hsecond :
        P.secondMoment (fun ω : Ω => -f ω) = P.secondMoment f := by
      unfold secondMoment avg
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    rw [hleft] at hcs
    simpa [hsecond] using hcs
  rw [abs_le]
  constructor
  · linarith
  · exact hupper

/--
If `f` has second moment `α` and `√(E f⁴) ≤ K α`, then `E |f|³ ≤ K α √α`, by weighted
Cauchy-Schwarz. This is the cubic moment bound used by one-coordinate Taylor estimates.
-/
theorem thirdAbsMoment_le_of_sqrtFourthMomentBound [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ)
    {α K : ℝ}
    (hf2 : P.secondMoment f = α)
    (hf4 : Real.sqrt (P.fourthAbsMoment f) ≤ K * α) :
    P.thirdAbsMoment f ≤ K * α * Real.sqrt α := by
  have hf2_abs :
      P.secondMoment (fun ω : Ω => |f ω|) = α := by
    rw [← hf2]
    unfold secondMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    simp [sq_abs]
  have hf4_plain :
      P.secondMoment (fun ω : Ω => f ω ^ (2 : ℕ))
        = P.fourthAbsMoment f := by
    unfold secondMoment fourthAbsMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change
      P.weight ω * ((f ω ^ (2 : ℕ)) ^ (2 : ℕ))
        = P.weight ω * |f ω| ^ (4 : ℕ)
    rw [← sq_abs (f ω)]
    ring
  have hcs :=
    P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun ω : Ω => f ω ^ (2 : ℕ)) (fun ω : Ω => |f ω|)
  have hcs' :
      P.thirdAbsMoment f
        ≤ Real.sqrt (P.fourthAbsMoment f) * Real.sqrt α := by
    unfold thirdAbsMoment
    have hpow :
        (fun ω : Ω => |f ω| ^ (3 : ℕ)) =
          fun ω : Ω => f ω ^ (2 : ℕ) * |f ω| := by
      funext ω
      rw [← sq_abs (f ω)]
      ring
    rw [hpow]
    simpa [hf4_plain, hf2_abs] using hcs
  calc
    P.thirdAbsMoment f
        ≤ Real.sqrt (P.fourthAbsMoment f) * Real.sqrt α := hcs'
    _ ≤ (K * α) * Real.sqrt α :=
          mul_le_mul_of_nonneg_right hf4 (Real.sqrt_nonneg α)
    _ = K * α * Real.sqrt α := by ring

theorem sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ)
    {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (h4 : P.fourthAbsMoment f ≤ (K * α) ^ (2 : ℕ)) :
    Real.sqrt (P.fourthAbsMoment f) ≤ K * α := by
  rw [Real.sqrt_le_iff]
  exact ⟨mul_nonneg hK hα, h4⟩

/--
If `f` and `g` have second moments `α` and `β` and fourth moments controlled by
`√(E f⁴) ≤ K α`, `√(E g⁴) ≤ K β`, then their mixed third moment is at most
`K * mixedMomentError α β`.
-/
theorem mixedThirdMoment_le_of_sqrtFourthMomentBounds [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ)
    {α β K : ℝ}
    (hf2 : P.secondMoment f = α)
    (hg2 : P.secondMoment g = β)
    (hf4 : Real.sqrt (P.fourthAbsMoment f) ≤ K * α)
    (hg4 : Real.sqrt (P.fourthAbsMoment g) ≤ K * β) :
    P.mixedThirdMoment f g ≤ K * mixedMomentError α β := by
  have hf2_abs :
      P.secondMoment (fun ω : Ω => |f ω|) = α := by
    rw [← hf2]
    unfold secondMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    simp [sq_abs]
  have hg2_abs :
      P.secondMoment (fun ω : Ω => |g ω|) = β := by
    rw [← hg2]
    unfold secondMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    simp [sq_abs]
  have hf4_plain :
      P.secondMoment (fun ω : Ω => f ω ^ (2 : ℕ))
        = P.fourthAbsMoment f := by
    unfold secondMoment fourthAbsMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change
      P.weight ω * ((f ω ^ (2 : ℕ)) ^ (2 : ℕ))
        = P.weight ω * |f ω| ^ (4 : ℕ)
    rw [← sq_abs (f ω)]
    ring
  have hg4_plain :
      P.secondMoment (fun ω : Ω => g ω ^ (2 : ℕ))
        = P.fourthAbsMoment g := by
    unfold secondMoment fourthAbsMoment avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change
      P.weight ω * ((g ω ^ (2 : ℕ)) ^ (2 : ℕ))
        = P.weight ω * |g ω| ^ (4 : ℕ)
    rw [← sq_abs (g ω)]
    ring
  have hterm_fg :
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
        ≤ K * α * Real.sqrt β := by
    have hcs :=
      P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        (fun ω : Ω => f ω ^ (2 : ℕ)) (fun ω : Ω => |g ω|)
    have hcs' :
        P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
          ≤ Real.sqrt (P.fourthAbsMoment f) * Real.sqrt β := by
      simpa [sq_abs, hf4_plain, hg2_abs] using hcs
    calc
      P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
          ≤ Real.sqrt (P.fourthAbsMoment f) * Real.sqrt β := hcs'
      _ ≤ (K * α) * Real.sqrt β :=
            mul_le_mul_of_nonneg_right hf4 (Real.sqrt_nonneg β)
      _ = K * α * Real.sqrt β := by ring
  have hterm_gf :
      P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ))
        ≤ Real.sqrt α * (K * β) := by
    have hcs :=
      P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
        (fun ω : Ω => |f ω|) (fun ω : Ω => g ω ^ (2 : ℕ))
    have hcs' :
        P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ))
          ≤ Real.sqrt α * Real.sqrt (P.fourthAbsMoment g) := by
      simpa [sq_abs, hf2_abs, hg4_plain] using hcs
    exact le_trans hcs'
      (mul_le_mul_of_nonneg_left hg4 (Real.sqrt_nonneg α))
  have hsplit :
      P.mixedThirdMoment f g =
        P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|) +
        P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ)) := by
    unfold mixedThirdMoment avg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    ring
  exact calc
    P.mixedThirdMoment f g
        = P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|) +
          P.avg (fun ω : Ω => |f ω| * |g ω| ^ (2 : ℕ)) := hsplit
    _ ≤ K * mixedMomentError α β := by
          unfold mixedMomentError
          nlinarith

section Pair

variable [Fintype X] [Fintype Y]

/-- Left marginal expectation of a function under a weighted joint law. -/
def leftAvg (P : FiniteProbabilityMass (X × Y)) (A : X → ℝ) : ℝ :=
  P.avg fun xy : X × Y => A xy.1

/-- Right marginal expectation of a function under a weighted joint law. -/
def rightAvg (P : FiniteProbabilityMass (X × Y)) (B : Y → ℝ) : ℝ :=
  P.avg fun xy : X × Y => B xy.2

/-- Weighted covariance numerator for functions on the two coordinates. -/
def pairProductAvg (P : FiniteProbabilityMass (X × Y))
    (A : X → ℝ) (B : Y → ℝ) : ℝ :=
  P.avg fun xy : X × Y => A xy.1 * B xy.2

/-- Left marginal second moment under a weighted joint law. -/
def leftSecondMoment (P : FiniteProbabilityMass (X × Y)) (A : X → ℝ) : ℝ :=
  P.secondMoment fun xy : X × Y => A xy.1

/-- Right marginal second moment under a weighted joint law. -/
def rightSecondMoment (P : FiniteProbabilityMass (X × Y)) (B : Y → ℝ) : ℝ :=
  P.secondMoment fun xy : X × Y => B xy.2

/-- Left marginal fourth absolute moment under a weighted joint law. -/
def leftFourthAbsMoment (P : FiniteProbabilityMass (X × Y)) (A : X → ℝ) : ℝ :=
  P.fourthAbsMoment fun xy : X × Y => A xy.1

/-- Right marginal fourth absolute moment under a weighted joint law. -/
def rightFourthAbsMoment (P : FiniteProbabilityMass (X × Y)) (B : Y → ℝ) : ℝ :=
  P.fourthAbsMoment fun xy : X × Y => B xy.2

/-- Mixed third moment for two functions on the coordinates of a weighted pair. -/
def pairMixedThirdMoment (P : FiniteProbabilityMass (X × Y))
    (A : X → ℝ) (B : Y → ℝ) : ℝ :=
  P.mixedThirdMoment (fun xy : X × Y => A xy.1) fun xy : X × Y => B xy.2

/--
The bound `mixedThirdMoment_le_of_sqrtFourthMomentBounds` for functions `A` and `B` of the two
coordinates of a weighted pair distribution, stated with the marginal moments.
-/
theorem pairMixedThirdMoment_le_of_sqrtFourthMomentBounds
    (P : FiniteProbabilityMass (X × Y)) (A : X → ℝ) (B : Y → ℝ)
    {α β K : ℝ}
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hA4 : Real.sqrt (P.leftFourthAbsMoment A) ≤ K * α)
    (hB4 : Real.sqrt (P.rightFourthAbsMoment B) ≤ K * β) :
    P.pairMixedThirdMoment A B ≤ K * mixedMomentError α β := by
  exact
    P.mixedThirdMoment_le_of_sqrtFourthMomentBounds
      (fun xy : X × Y => A xy.1) (fun xy : X × Y => B xy.2)
      (by simpa [leftSecondMoment] using hA2)
      (by simpa [rightSecondMoment] using hB2)
      (by simpa [leftFourthAbsMoment] using hA4)
      (by simpa [rightFourthAbsMoment] using hB4)

/--
The weighted pair distribution `P` on `X × Y` has maximal correlation at most `ρ`: for every
`A : X → ℝ` and `B : Y → ℝ` that are centered under their marginals,
`|E[A(x) B(y)]| ≤ ρ ‖A‖₂ ‖B‖₂`, with the norms taken under the marginals.
-/
def PairMaximalCorrelationAtMost
    (P : FiniteProbabilityMass (X × Y)) (ρ : ℝ) : Prop :=
  ∀ A : X → ℝ, ∀ B : Y → ℝ,
    P.leftAvg A = 0 →
    P.rightAvg B = 0 →
      |P.pairProductAvg A B|
        ≤ ρ * (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B))

/--
Every weighted finite pair distribution has the trivial maximal-correlation
bound `ρ = 1`, by Cauchy-Schwarz.
-/
theorem pairMaximalCorrelationAtMost_one
    (P : FiniteProbabilityMass (X × Y)) :
    PairMaximalCorrelationAtMost P 1 := by
  intro A B _hAmean _hBmean
  have h :=
    P.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun xy : X × Y => A xy.1) (fun xy : X × Y => B xy.2)
  simpa [PairMaximalCorrelationAtMost, pairProductAvg, leftSecondMoment,
    rightSecondMoment] using h

theorem pairMaximalCorrelationAtMost_of_one_le
    (P : FiniteProbabilityMass (X × Y)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    PairMaximalCorrelationAtMost P ρ := by
  intro A B hAmean hBmean
  have hone :=
    pairMaximalCorrelationAtMost_one (P := P) A B hAmean hBmean
  have hprod_nonneg :
      0 ≤ Real.sqrt (P.leftSecondMoment A) *
        Real.sqrt (P.rightSecondMoment B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hscale :
      1 * (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B))
        ≤ ρ * (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B)) :=
    mul_le_mul_of_nonneg_right hρ hprod_nonneg
  calc
    |P.pairProductAvg A B|
        ≤ 1 * (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B)) := hone
    _ ≤ ρ * (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B)) := hscale

end Pair

end FiniteProbabilityMass

end

end Probability
