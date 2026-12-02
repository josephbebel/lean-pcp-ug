import Slice.Johnson.DegreeProj
import Slice.Johnson.Lagrange
import Slice.Complement
import Slice.MarkovOp
open Finset

/-!
# Degree projections under slice complementation

Complementation `S ↦ Sᶜ` identifies `Slice n k` with `Slice n (n - k)`; `Slice.complFun` transports
functions along it. This file shows that the Johnson eigenvalues, the Lagrange polynomials and
the Markov operator are compatible with this identification, so the degree projections are too
(`degreeProj_complFun`). This transports low-degree hypotheses (`degreeProj s f = 0`) across
complementation.
-/

namespace Slice

open scoped BigOperators

noncomputable section

namespace Johnson

variable {n k : ℕ}

/-! ### Symmetry of Johnson eigenvalues / Lagrange polynomials -/

lemma maxDeg_compl (hk : k ≤ n) : maxDeg n (n - k) = maxDeg n k := by
  unfold maxDeg
  -- `min (n-k) (n-(n-k)) = min (n-k) k = min k (n-k)`.
  simp [Nat.sub_sub_self hk, Nat.min_comm]

lemma lambdaDeg_compl (hk : k ≤ n) (d : ℕ) : lambdaDeg n (n - k) d = lambdaDeg n k d := by
  unfold lambdaDeg
  -- Denominator: `(n-k) * (n-(n-k)) = (n-k) * k = k * (n-k)`.
  have hn_sub_nk : (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) := by
    have h :
        (n : ℝ) - ((n - k : ℕ) : ℝ) = ((n - (n - k) : ℕ) : ℝ) :=
      (Nat.cast_sub (Nat.sub_le n k)).symm
    have h' : ((n - (n - k) : ℕ) : ℝ) = (k : ℝ) := by
      simp [Nat.sub_sub_self hk]
    exact h.trans h'
  simp only [Nat.cast_sub hk, sub_sub_cancel, mul_comm]

lemma lagrangeProj_compl (hk : k ≤ n) (d : ℕ) : lagrangeProj n (n - k) d = lagrangeProj n k d := by
  classical
  unfold lagrangeProj
  have hl : lambdaDeg n (n - k) = lambdaDeg n k := by
    funext t
    exact lambdaDeg_compl (n := n) (k := k) hk t
  simp [maxDeg_compl (n := n) (k := k) hk, hl]

/-! ### Complement intertwining for the Johnson Markov operator -/

private lemma swap_mem_transitions_of_mem_transitions_compl (S : Slice n k)
    (a b : Fin n) (hab : (a, b) ∈ transitions (Slice.compl (n := n) (m := k) S)) :
    (b, a) ∈ transitions S := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  have hab' := (mem_transitions (S := Slice.compl (n := n) (m := k) S) (a := a) (b := b)).1 hab
  have ha : a ∉ (S : Finset (Fin n)) := by
    simpa [Slice.compl] using hab'.1
  have hb : b ∈ (S : Finset (Fin n)) := by
    have : ¬ b ∈ (Slice.compl (n := n) (m := k) S : Finset (Fin n)) := hab'.2
    simpa [Slice.compl] using this
  exact (mem_transitions (S := S) (a := b) (b := a)).2 ⟨hb, ha⟩

private lemma swap_mem_transitions_compl_of_mem_transitions (S : Slice n k)
    (a b : Fin n) (hab : (a, b) ∈ transitions S) :
    (b, a) ∈ transitions (Slice.compl (n := n) (m := k) S) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  have hab' := (mem_transitions (S := S) (a := a) (b := b)).1 hab
  have hb : b ∈ (Slice.compl (n := n) (m := k) S : Finset (Fin n)) := by
    simpa [Slice.compl] using hab'.2
  have ha : a ∉ (Slice.compl (n := n) (m := k) S : Finset (Fin n)) := by
    simpa [Slice.compl] using hab'.1
  exact (mem_transitions (S := Slice.compl (n := n) (m := k) S) (a := b) (b := a)).2 ⟨hb, ha⟩

private lemma complInv_step_compl (hk : k ≤ n) (S : Slice n k)
    (a b : Fin n) (hab : (a, b) ∈ transitions (Slice.compl (n := n) (m := k) S)) :
    Slice.complInv (n := n) (m := k) hk
        (step (Slice.compl (n := n) (m := k) S) a b hab) =
      step S b a
        (swap_mem_transitions_of_mem_transitions_compl (n := n) (k := k) S a b hab) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  unfold step
  have ha : a ∈ (Slice.compl (n := n) (m := k) S : Finset (Fin n)) := (mem_transitions.1 hab).1
  have hb : b ∉ (Slice.compl (n := n) (m := k) S : Finset (Fin n)) := (mem_transitions.1 hab).2
  have hswap :=
    Slice.complInv_swap (n := n) (m := k) hk (T := Slice.compl (n := n) (m := k) S)
      (a := a) (b := b) ha hb
  -- Simplify `complInv hk (compl S) = S`.
  simpa [Slice.complInv_compl (n := n) (m := k) hk S] using hswap

/-- The Markov operator of the Johnson walk commutes with complementation: `P (complFun f) =
complFun (P f)`. -/
lemma markovOpLinear_complFun (hk : k ≤ n) (f : Slice n k → ℝ) :
    markovOpLinear (n := n) (m := n - k) (Slice.complFun (n := n) (m := k) hk f) =
      Slice.complFun (n := n) (m := k) hk (markovOpLinear (n := n) (m := k) f) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  ext T
  -- Let `S` be the inverse-complement slice.
  let S : Slice n k := Slice.complInv (n := n) (m := k) hk T
  have hTS : Slice.compl (n := n) (m := k) S = T := by
    simpa [S] using (Slice.compl_complInv (n := n) (m := k) hk T)
  -- Rewrite `T` as `compl S`.
  have hsum :
      (∑ ab ∈ (transitions (Slice.compl (n := n) (m := k) S)).attach,
          (Slice.complFun (n := n) (m := k) hk f)
            (step (Slice.compl (n := n) (m := k) S) ab.1.1 ab.1.2 ab.2))
        =
      ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := by
    -- Bijection on transitions: `(a,b)` on `Sᶜ` ↔ `(b,a)` on `S`.
    refine Finset.sum_bij'
      (s := (transitions (Slice.compl (n := n) (m := k) S)).attach)
      (t := (transitions S).attach)
      (i := fun ab _ =>
        ⟨(ab.1.2, ab.1.1),
          swap_mem_transitions_of_mem_transitions_compl (n := n) (k := k) S ab.1.1 ab.1.2 ab.2⟩)
      (j := fun ab _ =>
        ⟨(ab.1.2, ab.1.1),
          swap_mem_transitions_compl_of_mem_transitions (n := n) (k := k) S ab.1.1 ab.1.2 ab.2⟩)
      (by
        intro ab hab
        simp)
      (by
        intro ab hab
        simp)
      (by
        intro ab hab
        ext <;> simp)
      (by
        intro ab hab
        ext <;> simp)
      (by
        intro ab hab
        have hstep :=
          complInv_step_compl (n := n) (k := k) hk (S := S) ab.1.1 ab.1.2 ab.2
        simp [Slice.complFun, hstep])
  have hn_sub_nk : (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) := by
    have h :
        (n : ℝ) - ((n - k : ℕ) : ℝ) = ((n - (n - k) : ℕ) : ℝ) :=
      (Nat.cast_sub (Nat.sub_le n k)).symm
    have h' : ((n - (n - k) : ℕ) : ℝ) = (k : ℝ) := by
      simp [Nat.sub_sub_self hk]
    exact h.trans h'
  have hTS' : T = Slice.compl (n := n) (m := k) S := hTS.symm
  rw [hTS']
  simp [Slice.complFun, Slice.complInv_compl]
  change markovOp (n := n) (m := n - k) (Slice.complFun (n := n) (m := k) hk f) S.compl =
      markovOp (n := n) (m := k) f S
  simp [markovOp_def]
  rw [hn_sub_nk, hsum]
  rw [Nat.cast_sub hk]
  simp [mul_comm, mul_assoc]

/-! ### Complement intertwining for polynomials of the Markov operator -/

lemma markovOpLinear_pow_complFun (hk : k ≤ n) :
    ∀ t : ℕ, ∀ f : Slice n k → ℝ,
      (markovOpLinear (n := n) (m := n - k) ^ t) (Slice.complFun (n := n) (m := k) hk f)
        =
      Slice.complFun (n := n) (m := k) hk ((markovOpLinear (n := n) (m := k) ^ t) f)
  | 0, f => by
      simp only [Slice, pow_zero, Module.End.one_apply]
  | Nat.succ t, f => by
      have h1 :
          (markovOpLinear (n := n) (m := n - k) ^ (Nat.succ t))
              (Slice.complFun (n := n) (m := k) hk f)
            =
          (markovOpLinear (n := n) (m := n - k) ^ t)
            (markovOpLinear (n := n) (m := n - k)
              (Slice.complFun (n := n) (m := k) hk f)) := by
        simp [pow_succ]
      have h2 :
          markovOpLinear (n := n) (m := n - k) (Slice.complFun (n := n) (m := k) hk f)
            =
          Slice.complFun (n := n) (m := k) hk (markovOpLinear (n := n) (m := k) f) := by
        simpa using (markovOpLinear_complFun (n := n) (k := k) hk f)
      -- Apply IH to `markovOpLinear f`, then rewrite `(P ^ t) (P f) = (P ^ (t+1)) f`.
      have ih := markovOpLinear_pow_complFun (hk := hk) t (markovOpLinear (n := n) (m := k) f)
      simpa [pow_succ, mul_assoc, h1, h2] using ih

lemma aeval_markovOpLinear_complFun (hk : k ≤ n) (q : Polynomial ℝ) :
    ∀ f : Slice n k → ℝ,
      (Polynomial.aeval (markovOpLinear (n := n) (m := n - k)) q)
          (Slice.complFun (n := n) (m := k) hk f)
        =
      Slice.complFun (n := n) (m := k) hk
        ((Polynomial.aeval (markovOpLinear (n := n) (m := k)) q) f) := by
  classical
  refine Polynomial.induction_on' q (add := ?_) (monomial := ?_)
  · intro p q hp hq f
    ext T
    simp [Polynomial.aeval_add, hp f, hq f, Slice.complFun]
  · intro t a f
    have hpow :=
      markovOpLinear_pow_complFun (hk := hk) t f
    ext T
    simp [Polynomial.aeval_monomial, hpow, Slice.complFun]

/-! ### Complement intertwining for degree projections -/

/-- Degree projections commute with complementation: for `k ≤ n`, the degree-`d` component of the
complemented function on `Slice n (n - k)` is the complement of the degree-`d` component of `f`. -/
lemma degreeProj_complFun (hk : k ≤ n) (d : ℕ) (f : Slice n k → ℝ) :
    degreeProj (m := n) (k := n - k) d (Slice.complFun (n := n) (m := k) hk f)
      =
    Slice.complFun (n := n) (m := k) hk (degreeProj (m := n) (k := k) d f) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  have hLag : lagrangeProj n (n - k) d = lagrangeProj n k d :=
    lagrangeProj_compl (n := n) (k := k) hk d
  -- Unfold `degreeProj` and use the polynomial intertwining lemma.
  simpa [degreeProj, hLag] using
    (aeval_markovOpLinear_complFun (n := n) (k := k) hk (lagrangeProj n k d) f)

end Johnson

end

end Slice
