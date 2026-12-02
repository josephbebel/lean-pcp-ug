import Slice.Johnson.DegreeProj
import Slice.Johnson.MarkovOpEquivariant
import Slice.PermAction

/-!
# Degree projections commute with permutations

`degreeProj d` is a polynomial in the Johnson Markov operator. Since the Markov operator commutes
with the action `permAct` of coordinate permutations, so does every polynomial in it, and in
particular every spectral projection (`degreeProj_permAct`).
-/

namespace Slice

open scoped BigOperators

variable {m k : ℕ} [DecidableEq (Fin m)]

lemma markovOpLinear_permAct (σ : Equiv.Perm (Fin m)) (f : Slice m k → ℝ) :
    markovOpLinear (n := m) (m := k) (permAct (m := m) (k := k) σ f) =
      permAct (m := m) (k := k) σ (markovOpLinear (n := m) (m := k) f) := by
  -- `markovOp` is an abbreviation for `markovOpLinear`; reuse the pointwise equivariance lemma.
  simpa [markovOp, markovOpLinear_apply] using
    (markovOp_equivariant_johnson (m := m) (k := k) σ f)

lemma markovOpLinear_pow_permAct (σ : Equiv.Perm (Fin m)) :
    ∀ n : ℕ, ∀ f : Slice m k → ℝ,
      (markovOpLinear (n := m) (m := k) ^ n) (permAct (m := m) (k := k) σ f)
        =
      permAct (m := m) (k := k) σ ((markovOpLinear (n := m) (m := k) ^ n) f)
  | 0, f => by
      simp
  | Nat.succ n, f => by
      -- Push one `markovOpLinear` through, then apply the induction hypothesis.
      have h1 :
          (markovOpLinear (n := m) (m := k) ^ (Nat.succ n)) (permAct (m := m) (k := k) σ f)
            =
          (markovOpLinear (n := m) (m := k) ^ n)
            (markovOpLinear (n := m) (m := k) (permAct (m := m) (k := k) σ f)) := by
        simp [pow_succ]
      -- Use equivariance for the `markovOpLinear` application.
      have h2 :
          markovOpLinear (n := m) (m := k) (permAct (m := m) (k := k) σ f)
            =
          permAct (m := m) (k := k) σ (markovOpLinear (n := m) (m := k) f) := by
        simpa using (markovOpLinear_permAct (m := m) (k := k) σ f)
      simpa [h1, h2, pow_succ] using
        (markovOpLinear_pow_permAct (σ := σ) n
          (markovOpLinear (n := m) (m := k) f))

lemma aeval_markovOpLinear_permAct (σ : Equiv.Perm (Fin m)) (q : Polynomial ℝ) :
    ∀ f : Slice m k → ℝ,
      (Polynomial.aeval (markovOpLinear (n := m) (m := k)) q)
          (permAct (m := m) (k := k) σ f)
        =
      permAct (m := m) (k := k) σ
        ((Polynomial.aeval (markovOpLinear (n := m) (m := k)) q) f) := by
  classical
  refine Polynomial.induction_on' q
    (add := ?_) (monomial := ?_)
  · intro p q hp hq f
    -- `aeval` is additive in the polynomial argument, and `permAct` is pointwise.
    ext S
    simp [Polynomial.aeval_add, hp f, hq f, permAct]
  · intro n a f
    -- Reduce to a scalar times a power of `markovOpLinear`.
    have hpow :=
      markovOpLinear_pow_permAct (m := m) (k := k) (σ := σ) n f
    ext S
    simp [Polynomial.aeval_monomial, hpow, permAct]

/-- `degreeProj` commutes with the coordinate-permutation action `permAct`. -/
lemma degreeProj_permAct (σ : Equiv.Perm (Fin m)) (d : ℕ) (f : Slice m k → ℝ) :
    degreeProj (m := m) (k := k) d (permAct (m := m) (k := k) σ f)
      =
    permAct (m := m) (k := k) σ (degreeProj (m := m) (k := k) d f) := by
  simpa [degreeProj] using
    (aeval_markovOpLinear_permAct (m := m) (k := k) σ (lagrangeProj m k d) f)

end Slice
