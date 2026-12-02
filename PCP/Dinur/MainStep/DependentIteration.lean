import PCP.Dinur.GapReduction

/-!
# Dependent Dinur gap-amplification iteration

`PCP.Dinur.GapReduction` iterates an `AmplificationContract` (a transform of constraint
graphs with linear size blowup and saturating doubling soundness) that maps a fixed vertex
and alphabet type to itself.  The long-code composition used in Dinur, *The PCP theorem by
gap amplification*, changes the vertex type at every step, so this file iterates a dependent
sequence of steps `(V i, S i) → (V (i+1), S (i+1))`.

After `k` steps, completeness is preserved (`dependentAmplify_completeness`), `UNSAT` is at
least `min alpha (2^k · UNSAT G)` (`dependentAmplify_soundness`), and the size grows by at
most the product of the step factors (`dependentAmplify_size_le`).
-/

namespace PCP.Dinur
section

open ConstraintGraph

noncomputable section

universe u v

variable {V : ℕ → Type u} {S : ℕ → Type v}
variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
variable {C : ℕ → ℝ} {alpha : ℝ}

/-- The product of per-step linear size factors for a dependent amplification
sequence. -/
def dependentSizeFactor (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => C k * dependentSizeFactor C k

theorem dependentSizeFactor_nonneg (hC : ∀ i, 0 ≤ C i) :
    ∀ k, 0 ≤ dependentSizeFactor C k
  | 0 => by simp [dependentSizeFactor]
  | k + 1 => by
      exact mul_nonneg (hC k) (dependentSizeFactor_nonneg hC k)

/-- Dependent iteration of a sequence of Dinur amplification steps.  Step `i`
maps graphs over `(V i, S i)` to graphs over `(V (i+1), S (i+1))`. -/
def dependentAmplify
    (A : ∀ i,
      AmplificationContract (V i) (S i) (V (i + 1)) (S (i + 1)) (C i) alpha) :
    (k : ℕ) → ConstraintGraph (V 0) (S 0) → ConstraintGraph (V k) (S k)
  | 0, G => G
  | k + 1, G => (A k).transform (dependentAmplify A k G)

/-- Completeness is preserved under dependent iterated amplification. -/
theorem dependentAmplify_completeness
    (A : ∀ i,
      AmplificationContract (V i) (S i) (V (i + 1)) (S (i + 1)) (C i) alpha)
    (k : ℕ) (G : ConstraintGraph (V 0) (S 0)) (hG : G.UNSAT = 0) :
    (dependentAmplify A k G).UNSAT = 0 := by
  induction k with
  | zero =>
      exact hG
  | succ k ih =>
      exact (A k).completeness _ ih

/-- Soundness of dependent iterated amplification: after `k` steps, the `UNSAT`
value is at least `min alpha (2^k * UNSAT G)`. -/
theorem dependentAmplify_soundness
    (A : ∀ i,
      AmplificationContract (V i) (S i) (V (i + 1)) (S (i + 1)) (C i) alpha)
    (halpha : 0 ≤ alpha) (k : ℕ) (G : ConstraintGraph (V 0) (S 0)) :
    min alpha ((2 : ℝ) ^ k * G.UNSAT) ≤ (dependentAmplify A k G).UNSAT := by
  induction k with
  | zero =>
      simp [dependentAmplify]
  | succ k ih =>
      have hstep : min (2 * (dependentAmplify A k G).UNSAT) alpha ≤
          ((A k).transform (dependentAmplify A k G)).UNSAT := (A k).soundness _
      have hrw : (2 : ℝ) ^ (k + 1) * G.UNSAT = 2 * (2 ^ k * G.UNSAT) := by
        rw [pow_succ]
        ring
      rw [hrw]
      exact amplify_doubling_step halpha ih hstep

/-- Saturated form of dependent-iteration soundness: if `alpha ≤ 2^k · UNSAT G`, then
`UNSAT` after `k` steps is at least `alpha`. -/
theorem dependentAmplify_soundness_saturated
    (A : ∀ i,
      AmplificationContract (V i) (S i) (V (i + 1)) (S (i + 1)) (C i) alpha)
    (halpha : 0 ≤ alpha) (k : ℕ) (G : ConstraintGraph (V 0) (S 0))
    (hk : alpha ≤ (2 : ℝ) ^ k * G.UNSAT) :
    alpha ≤ (dependentAmplify A k G).UNSAT := by
  have h := dependentAmplify_soundness A halpha k G
  rwa [min_eq_left hk] at h

/-- Size growth under dependent iterated amplification: for nonnegative step factors, the
size after `k` steps is at most `dependentSizeFactor C k · size G`. -/
theorem dependentAmplify_size_le
    (A : ∀ i,
      AmplificationContract (V i) (S i) (V (i + 1)) (S (i + 1)) (C i) alpha)
    (hC : ∀ i, 0 ≤ C i) (k : ℕ) (G : ConstraintGraph (V 0) (S 0)) :
    ((dependentAmplify A k G).size : ℝ) ≤
      dependentSizeFactor C k * (G.size : ℝ) := by
  induction k with
  | zero =>
      simp [dependentAmplify, dependentSizeFactor]
  | succ k ih =>
      have hblow : (((A k).transform (dependentAmplify A k G)).size : ℝ) ≤
          C k * ((dependentAmplify A k G).size : ℝ) := (A k).size_blowup _
      calc (((A k).transform (dependentAmplify A k G)).size : ℝ)
          ≤ C k * ((dependentAmplify A k G).size : ℝ) := hblow
        _ ≤ C k * (dependentSizeFactor C k * (G.size : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (hC k)
        _ = dependentSizeFactor C (k + 1) * (G.size : ℝ) := by
            simp [dependentSizeFactor]
            ring

end

end
end PCP.Dinur
