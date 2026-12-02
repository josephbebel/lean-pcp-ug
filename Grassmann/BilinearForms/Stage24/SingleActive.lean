import Grassmann.BilinearForms.PhaseKernel.ActiveRuling

/-!
# The single-active component lemma

A family of functions `a i : F₂^q → ℝ` is strongly active on an additive subgroup `K` at
index `i` when some direction in `K` gives `a i` a derivative energy above `4κ`. This file
shows that if, for every direction in `K`, every pair of distinct components has minimum
derivative energy at most `κ`, then at most one component is strongly active
(`atMostOne_componentStronglyActiveOn`), and derives the resulting dichotomy
(`componentStrongActivity_dichotomy`). It is applied to the three ruling marginals of a sign
function on `F₂^{2×q}` in `exists_stage24SingleActiveDichotomy`. The proof treats equal witness
directions separately and otherwise uses the inequality `E_s ≤ 2 E_{s+t} + 2 E_t`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The derivative energy satisfies `E_s(a) ≤ 2 E_{s+t}(a) + 2 E_t(a)`, from the cocycle identity
for additive derivatives and `(x - y)² ≤ 2x² + 2y²`. -/
theorem additiveDerivativeEnergy_le_two_add_two {q : ℕ}
    (a : (Fin q → F2) → ℝ) (s t : Fin q → F2) :
    additiveDerivativeEnergy a s ≤
      2 * additiveDerivativeEnergy a (s + t) +
        2 * additiveDerivativeEnergy a t := by
  have htranslate :
      Probability.avg (fun z ↦ additiveDerivative s a (z + t) ^ 2) =
        additiveDerivativeEnergy a s := by
    unfold additiveDerivativeEnergy
    exact Probability.avg_equiv (Equiv.vaddConst t)
      (fun z ↦ additiveDerivative s a z ^ 2)
  calc
    additiveDerivativeEnergy a s =
        Probability.avg (fun z ↦ additiveDerivative s a (z + t) ^ 2) := htranslate.symm
    _ ≤ Probability.avg (fun z ↦
        2 * additiveDerivative (s + t) a z ^ 2 +
          2 * additiveDerivative t a z ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      have hcocycle := additiveDerivative_add s t a z
      have hrearrange : additiveDerivative s a (z + t) =
          additiveDerivative (s + t) a z - additiveDerivative t a z := by
        linarith
      rw [hrearrange]
      nlinarith [sq_nonneg
        (additiveDerivative (s + t) a z + additiveDerivative t a z)]
    _ = 2 * additiveDerivativeEnergy a (s + t) +
        2 * additiveDerivativeEnergy a t := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
      rfl

/-- A derivative with energy above `4 * kappa` remains above `kappa` after adding a
direction whose derivative energy is at most `kappa`. -/
theorem additiveDerivativeEnergy_add_gt_of_four_mul_lt {q : ℕ}
    (a : (Fin q → F2) → ℝ) (s t : Fin q → F2) (kappa : ℝ)
    (hstrong : 4 * kappa < additiveDerivativeEnergy a s)
    (hcross : additiveDerivativeEnergy a t ≤ kappa) :
    kappa < additiveDerivativeEnergy a (s + t) := by
  have henergy := additiveDerivativeEnergy_le_two_add_two a s t
  by_contra hnot
  have hsum : additiveDerivativeEnergy a (s + t) ≤ kappa := le_of_not_gt hnot
  nlinarith

/-- A component is strongly active on `K` when one direction in `K` has derivative energy
strictly above `4 * kappa`. -/
def ComponentStronglyActiveOn {q : ℕ} {iota : Type*}
    (K : AddSubgroup (Fin q → F2))
    (a : iota → (Fin q → F2) → ℝ) (kappa : ℝ) (i : iota) : Prop :=
  ∃ t : K, 4 * kappa < additiveDerivativeEnergy (a i) t.1

/-- Single-active lemma: if `κ ≥ 0` and, for every direction `t ∈ K`, any two distinct
components have minimum `t`-derivative energy at most `κ`, then at most one component is
strongly active on `K`. -/
theorem atMostOne_componentStronglyActiveOn {q : ℕ} {iota : Type*}
    (K : AddSubgroup (Fin q → F2))
    (a : iota → (Fin q → F2) → ℝ) (kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hpairwise : ∀ (t : K) (i j : iota), i ≠ j →
      min (additiveDerivativeEnergy (a i) t.1)
        (additiveDerivativeEnergy (a j) t.1) ≤ kappa) :
    ∀ i j : iota,
      ComponentStronglyActiveOn K a kappa i →
      ComponentStronglyActiveOn K a kappa j → i = j := by
  intro i j hi hj
  obtain ⟨s, hs⟩ := hi
  obtain ⟨t, ht⟩ := hj
  by_contra hij
  have hiAbove : kappa < additiveDerivativeEnergy (a i) s.1 := by
    nlinarith
  have hjAbove : kappa < additiveDerivativeEnergy (a j) t.1 := by
    nlinarith
  by_cases hst : s = t
  · subst t
    have hmin : kappa < min (additiveDerivativeEnergy (a i) s.1)
        (additiveDerivativeEnergy (a j) s.1) := lt_min hiAbove hjAbove
    exact (not_lt_of_ge (hpairwise s i j hij)) hmin
  · have hjCross : additiveDerivativeEnergy (a j) s.1 ≤ kappa := by
      by_contra hnot
      have hjAtS : kappa < additiveDerivativeEnergy (a j) s.1 := lt_of_not_ge hnot
      exact (not_lt_of_ge (hpairwise s i j hij)) (lt_min hiAbove hjAtS)
    have hiCross : additiveDerivativeEnergy (a i) t.1 ≤ kappa := by
      by_contra hnot
      have hiAtT : kappa < additiveDerivativeEnergy (a i) t.1 := lt_of_not_ge hnot
      exact (not_lt_of_ge (hpairwise t i j hij)) (lt_min hiAtT hjAbove)
    have hiSum : kappa < additiveDerivativeEnergy (a i) (s + t).1 := by
      exact additiveDerivativeEnergy_add_gt_of_four_mul_lt
        (a i) s.1 t.1 kappa hs hiCross
    have hjSum : kappa < additiveDerivativeEnergy (a j) (s + t).1 := by
      have hpropagate := additiveDerivativeEnergy_add_gt_of_four_mul_lt
        (a j) t.1 s.1 kappa ht hjCross
      simpa only [AddSubgroup.coe_add, add_comm] using hpropagate
    exact (not_lt_of_ge (hpairwise (s + t) i j hij)) (lt_min hiSum hjSum)

/-- Dichotomy from the single-active lemma: under the same hypotheses, either every component has
derivative energy at most `4κ` in every direction of `K`, or some component `i` is strongly
active and every other component has derivative energy at most `4κ` in every direction of
`K`. -/
theorem componentStrongActivity_dichotomy {q : ℕ} {iota : Type*}
    (K : AddSubgroup (Fin q → F2))
    (a : iota → (Fin q → F2) → ℝ) (kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hpairwise : ∀ (t : K) (i j : iota), i ≠ j →
      min (additiveDerivativeEnergy (a i) t.1)
        (additiveDerivativeEnergy (a j) t.1) ≤ kappa) :
    (∀ i : iota, ∀ t : K, additiveDerivativeEnergy (a i) t.1 ≤ 4 * kappa) ∨
      ∃ i : iota, ComponentStronglyActiveOn K a kappa i ∧
        ∀ j : iota, j ≠ i → ∀ t : K,
          additiveDerivativeEnergy (a j) t.1 ≤ 4 * kappa := by
  classical
  by_cases hnone : ∀ i : iota, ∀ t : K,
      additiveDerivativeEnergy (a i) t.1 ≤ 4 * kappa
  · exact Or.inl hnone
  · right
    push Not at hnone
    obtain ⟨i, t, hit⟩ := hnone
    have hi : ComponentStronglyActiveOn K a kappa i := ⟨t, hit⟩
    refine ⟨i, hi, ?_⟩
    intro j hji s
    by_contra hnot
    have hj : ComponentStronglyActiveOn K a kappa j :=
      ⟨s, lt_of_not_ge hnot⟩
    have hji' := atMostOne_componentStronglyActiveOn
      K a kappa hkappa hpairwise j i hj hi
    exact hji hji'

end
end Grassmann.BilinearForms
