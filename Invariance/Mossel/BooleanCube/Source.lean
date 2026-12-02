import Boolean.Noise.PairExpectation
import Invariance.Mossel.MIST.Final

/-!
# Boolean pairs as a finite product source

The two-bit law with correlation `ρ` has uniform marginals, maximal
correlation at most `|ρ|`, and atoms of mass at least `(1 - |ρ|) / 4`.
Its tensor prefixes give the Boolean flip-kernel law.
-/

namespace Invariance.Mossel.BooleanNoise

open Boolean.Cube Probability Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

/-- Joint mass of two uniform bits with correlation `ρ`. -/
def bitPairMass (ρ : ℝ) (hρ : |ρ| ≤ 1) : FiniteProbabilityMass (Bool × Bool) where
  weight p := if p.1 = p.2 then (1 + ρ) / 4 else (1 - ρ) / 4
  nonneg p := by
    have h := abs_le.mp hρ
    split <;> linarith
  total := by
    rw [Fintype.sum_prod_type]
    simp
    ring

lemma bitPairMass_left_weight (ρ : ℝ) (hρ : |ρ| ≤ 1) (a : Bool) :
    (marginalLeft (bitPairMass ρ hρ)).weight a = 1 / 2 := by
  cases a <;> simp [marginalLeft, bitPairMass] <;> ring

lemma bitPairMass_right_weight (ρ : ℝ) (hρ : |ρ| ≤ 1) (b : Bool) :
    (marginalRight (bitPairMass ρ hρ)).weight b = 1 / 2 := by
  cases b <;> simp [marginalRight, bitPairMass] <;> ring

lemma bitPairMass_atomLower (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    nonzeroAtomMassAtLeast (bitPairMass ρ hρ) ((1 - |ρ|) / 4) := by
  intro p _
  change (1 - |ρ|) / 4 ≤ if p.1 = p.2 then (1 + ρ) / 4 else (1 - ρ) / 4
  split <;> linarith [le_abs_self ρ, neg_abs_le ρ]

theorem bitPairMass_maxCorrelation (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    maxCorrelationAtMost (bitPairMass ρ hρ) |ρ| := by
  intro f g hf hg hf2 hg2
  have hf' : f true = -f false := by
    simp [FiniteProbabilityMass.avg, bitPairMass_left_weight] at hf
    linarith
  have hg' : g true = -g false := by
    simp [FiniteProbabilityMass.avg, bitPairMass_right_weight] at hg
    linarith
  have ha : |f false| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    simp [FiniteProbabilityMass.secondMoment, FiniteProbabilityMass.avg,
      bitPairMass_left_weight, hf'] at hf2
    linarith
  have hb : |g false| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    simp [FiniteProbabilityMass.secondMoment, FiniteProbabilityMass.avg,
      bitPairMass_right_weight, hg'] at hg2
    linarith
  have hp : pairAvg (bitPairMass ρ hρ) f g = ρ * f false * g false := by
    unfold pairAvg FiniteProbabilityMass.avg
    rw [Fintype.sum_prod_type]
    simp [bitPairMass, hf', hg']
    ring
  rw [hp, abs_mul, abs_mul]
  calc
    |ρ| * |f false| * |g false| ≤ |ρ| * 1 * 1 := by gcongr
    _ = |ρ| := by ring

local notation "cubeEquiv" => nonemptyTensorPowerFinEquiv Bool

lemma bitPairPrefix_weight (ρ : ℝ) (hρ : |ρ| ≤ 1) (n : ℕ)
    (x y : NonemptyTensorPowerType Bool n) :
    (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ) n).weight (x, y) =
      ∏ i, (bitPairMass ρ hρ).weight (cubeEquiv n x i, cubeEquiv n y i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change (bitPairMass ρ hρ).weight (x.1, y.1) *
        (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ) n).weight (x.2, y.2) = _
    rw [ih x.2 y.2]
    rfl

lemma bitPairPrefix_weight_flipKern (ρ : ℝ) (hρ : |ρ| ≤ 1) (n : ℕ)
    (x y : NonemptyTensorPowerType Bool n) :
    (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ) n).weight (x, y) =
      (1 : ℝ) / Fintype.card (Ω (Fin (n + 1))) *
        flipKern ρ (xorPt (cubeEquiv n x) (cubeEquiv n y)) := by
  rw [bitPairPrefix_weight]
  have h (a b : Bool) : (bitPairMass ρ hρ).weight (a, b) =
      (1 / 2 : ℝ) * (if xor a b then (1 - ρ) / 2 else (1 + ρ) / 2) := by
    cases a <;> cases b <;> simp [bitPairMass] <;> ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp

/-- The product source and the flip kernel give the same expectation for
every two-point observable. -/
theorem bitPairPrefix_avg_eq_noisePairExpectation (ρ : ℝ) (hρ : |ρ| ≤ 1) (n : ℕ)
    (H : Ω (Fin (n + 1)) → Ω (Fin (n + 1)) → ℝ) :
    (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ) n).avg
        (fun p => H (cubeEquiv n p.1) (cubeEquiv n p.2)) =
      noisePairExpectation ρ H := by
  unfold FiniteProbabilityMass.avg
  rw [noisePairExpectation_eq_sum, Boolean.Cube.avg]
  let P := (1 : ℝ) / Fintype.card (Ω (Fin (n + 1)))
  let e := cubeEquiv n
  calc
    _ = ∑ p : NonemptyTensorPowerType Bool n × NonemptyTensorPowerType Bool n,
        P * flipKern ρ (xorPt (e p.1) (e p.2)) * H (e p.1) (e p.2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨x, y⟩
      rw [bitPairPrefix_weight_flipKern]
    _ = ∑ p : Ω (Fin (n + 1)) × Ω (Fin (n + 1)),
          P * flipKern ρ (xorPt p.1 p.2) * H p.1 p.2 :=
      (e.prodCongr e).sum_comp
        (fun p => P * flipKern ρ (xorPt p.1 p.2) * H p.1 p.2)
    _ = P * ∑ x : Ω (Fin (n + 1)), ∑ z : Ω (Fin (n + 1)), flipKern ρ z * H x (xorPt x z) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have hx : Function.Involutive (xorPt x) := by
        intro z
        funext i
        cases hx : x i <;> cases hz : z i <;> simp [xorPt, hx, hz]
      let ex : Ω (Fin (n + 1)) ≃ Ω (Fin (n + 1)) := hx.toPerm _
      rw [← ex.sum_comp (fun z => P * (flipKern ρ z * H x (xorPt x z)))]
      exact Finset.sum_congr rfl fun z _ => by
        change P * flipKern ρ (xorPt x z) * H x z =
          P * (flipKern ρ (xorPt x z) * H x (xorPt x (xorPt x z)))
        rw [hx z]
        ring

end

end Invariance.Mossel.BooleanNoise
