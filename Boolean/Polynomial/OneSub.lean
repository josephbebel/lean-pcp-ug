import Boolean.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
open Finset

namespace Boolean

open scoped BigOperators

noncomputable section

namespace MultilinearPoly

variable {n : ℕ}

/-!
# The substitution `x ↦ 1 - x` for multilinear polynomials

`oneSub p` is the multilinear polynomial with `(oneSub p).eval x = p.eval (1 - x)`; it preserves
the degree bound.
-/

/-- Expand the product `∏_{i∈S} (1 - x i)` as a sum over subsets of `S`. -/
lemma sum_powerset_neg_one_pow_card_mul_prod_eq_prod_one_sub
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) =
      ∏ i ∈ S, (1 - x i) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha hs
    -- Split the powerset sum into subsets not containing `a` and those containing `a`.
    have hsplit :=
      (Finset.sum_powerset_insert (s := s) (a := a) ha
        (f := fun T : Finset (Fin n) => (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
    -- Rewrite the "contains `a`" branch.
    have hins :
        (∑ T ∈ s.powerset, (-1 : ℝ) ^ (Finset.card (insert a T)) * ∏ i ∈ insert a T, x i) =
          (-x a) * (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
      -- For `T ⊆ s`, we have `a ∉ T`, hence `card (insert a T) = card T + 1`
      -- and `∏_{i∈insert a T} = x a * ∏_{i∈T}`.
      have hterm :
          ∀ T : Finset (Fin n),
            T ∈ s.powerset →
              ((-1 : ℝ) ^ (Finset.card (insert a T)) * ∏ i ∈ insert a T, x i) =
                (-x a) * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
        intro T hT
        have hTsub : T ⊆ s := by
          simpa [Finset.mem_powerset] using hT
        have haT : a ∉ T := by
          intro ha'
          exact ha (hTsub ha')
        have hcard : (Finset.card (insert a T)) = T.card + 1 := by
          simpa using (Finset.card_insert_of_notMem (s := T) (a := a) haT)
        have hprod :
            (∏ i ∈ insert a T, x i) = x a * ∏ i ∈ T, x i := by
          simp [Finset.prod_insert, haT]
        -- Combine and simplify the `(-1)` power.
        -- `(-1)^(k+1) = (-1)^k * (-1)`.
        calc
          (-1 : ℝ) ^ (Finset.card (insert a T)) * ∏ i ∈ insert a T, x i
              = ((-1 : ℝ) ^ (T.card + 1)) * (x a * ∏ i ∈ T, x i) := by
                    simp [hcard, hprod]
          _ = (-x a) * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
                simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
      -- Sum the pointwise identity.
      calc
        (∑ T ∈ s.powerset, (-1 : ℝ) ^ (Finset.card (insert a T)) * ∏ i ∈ insert a T, x i)
            = ∑ T ∈ s.powerset, (-x a) * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
                refine Finset.sum_congr rfl ?_
                intro T hT
                exact hterm T hT
        _ = (-x a) * (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
              simp [Finset.mul_sum]
    -- Put everything together and use the IH.
    calc
      (∑ T ∈ (insert a s).powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)
          = (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) +
              (∑ T ∈ s.powerset, (-1 : ℝ) ^ (Finset.card (insert a T)) * ∏ i ∈ insert a T, x i) := by
                simp [hsplit]
      _ = (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) +
            (-x a) * (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
              simp [hins]
      _ = (1 - x a) * (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
            ring
      _ = (1 - x a) * (∏ i ∈ s, (1 - x i)) := by
            simp [hs]
      _ = ∏ i ∈ insert a s, (1 - x i) := by
            simp [Finset.prod_insert, ha]

/-- The `x ↦ 1 - x` substitution on multilinear polynomials: the coefficient of `T` is
`(-1)^|T| · Σ_{S ⊇ T} c_S`. -/
noncomputable def oneSub (p : MultilinearPoly n) : MultilinearPoly n :=
  ⟨fun T =>
    (-1 : ℝ) ^ T.card *
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S⟩

@[simp] lemma oneSub_coeff (p : MultilinearPoly n) (T : Finset (Fin n)) :
    (oneSub p).coeff T =
      (-1 : ℝ) ^ T.card *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S := rfl

/-- `oneSub p` evaluates to `p` at `1 - x`. -/
lemma eval_oneSub (p : MultilinearPoly n) (x : Fin n → ℝ) :
    (oneSub p).eval x = p.eval (fun i => 1 - x i) := by
  classical
  -- Start from the RHS and expand `∏ (1 - x i)` by inclusion–exclusion.
  unfold MultilinearPoly.eval
  -- Rewrite each monomial product.
  have hprod :
      (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (1 - x i))
        =
      ∑ S : Finset (Fin n), p.coeff S *
        (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
    refine Fintype.sum_congr _ _ ?_
    intro S
    -- Replace `∏ (1 - x i)` by the powerset sum.
    rw [← sum_powerset_neg_one_pow_card_mul_prod_eq_prod_one_sub (S := S) (x := x)]
  -- Expand the outer product of sums into a double sum.
  have hexpand :
      (∑ S : Finset (Fin n), p.coeff S *
          (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
        =
        ∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
    refine Fintype.sum_congr _ _ ?_
    intro S
    simp [Finset.mul_sum]
  -- Reindex the double sum by swapping `(S,T)` to `(T,S)`.
  have hreindex :
      (∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
        =
        ∑ T : Finset (Fin n), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i) := by
    classical
    let U : Finset (Finset (Fin n)) := Finset.univ
    -- Convert both sides to sigma-sums and use `sum_bij` with the swap involution.
    have h1 :
        (∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
            p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
          =
          ∑ y ∈ U.sigma (fun S => S.powerset),
            p.coeff y.1 * ((-1 : ℝ) ^ y.2.card * ∏ i ∈ y.2, x i) := by
      change (∑ S ∈ U, ∑ T ∈ S.powerset,
        p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) = _
      simp [U, Finset.sum_sigma']
    have h2 :
        (∑ T : Finset (Fin n), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
            p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
          =
          ∑ y ∈ U.sigma (fun T => U.filter fun S => T ⊆ S),
            p.coeff y.2 * ((-1 : ℝ) ^ y.1.card * ∏ i ∈ y.1, x i) := by
      change (∑ T ∈ U, ∑ S ∈ U.filter (fun S => T ⊆ S),
        p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) = _
      simp [U, Finset.sum_sigma']
    have hswap :
        (∑ y ∈ U.sigma (fun S => S.powerset),
            p.coeff y.1 * ((-1 : ℝ) ^ y.2.card * ∏ i ∈ y.2, x i))
          =
          ∑ y ∈ U.sigma (fun T => U.filter fun S => T ⊆ S),
            p.coeff y.2 * ((-1 : ℝ) ^ y.1.card * ∏ i ∈ y.1, x i) := by
      refine Finset.sum_bij
        (fun y _ => ⟨y.2, y.1⟩)
        (by
          intro y hy
          rcases Finset.mem_sigma.1 hy with ⟨hyS, hyT⟩
          have hTsub : y.2 ⊆ y.1 := by
            simpa [Finset.mem_powerset] using hyT
          refine Finset.mem_sigma.2 ?_
          refine ⟨by simp [U], ?_⟩
          simp [U, Finset.mem_filter, hTsub])
        (by
          intro y₁ hy₁ y₂ hy₂ hEq
          cases y₁ using Sigma.casesOn with
          | _ S₁ T₁ =>
            cases y₂ using Sigma.casesOn with
            | _ S₂ T₂ =>
              cases hEq
              rfl)
        (by
          intro y hy
          rcases Finset.mem_sigma.1 hy with ⟨hyT, hyS⟩
          have hTsubS : y.1 ⊆ y.2 := by
            have : y.2 ∈ U.filter fun S => y.1 ⊆ S := hyS
            simpa [U, Finset.mem_filter] using (Finset.mem_filter.1 this).2
          refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
          refine Finset.mem_sigma.2 ?_
          refine ⟨by simp [U], ?_⟩
          simp only [Finset.mem_powerset, hTsubS])
        (by
          intro y hy
          simp [mul_assoc, mul_comm])
    calc
      (∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
          =
          ∑ y ∈ U.sigma (fun S => S.powerset),
            p.coeff y.1 * ((-1 : ℝ) ^ y.2.card * ∏ i ∈ y.2, x i) := h1
      _ =
          ∑ y ∈ U.sigma (fun T => U.filter fun S => T ⊆ S),
            p.coeff y.2 * ((-1 : ℝ) ^ y.1.card * ∏ i ∈ y.1, x i) := hswap
      _ =
          (∑ T : Finset (Fin n), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
            p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) := by
            symm
            exact h2
  -- Regroup to match `oneSub`.
  have hfactor :
      (∑ T : Finset (Fin n), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i))
        =
        ∑ T : Finset (Fin n),
          ((-1 : ℝ) ^ T.card *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S) *
            ∏ i ∈ T, x i := by
    refine Fintype.sum_congr _ _ ?_
    intro T
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm]
  have :
      (∑ T : Finset (Fin n),
          ((-1 : ℝ) ^ T.card *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S) *
            ∏ i ∈ T, x i)
        =
        ∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (1 - x i) := by
    calc
      (∑ T : Finset (Fin n),
          ((-1 : ℝ) ^ T.card *
              ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S) *
            ∏ i ∈ T, x i)
          =
        (∑ T : Finset (Fin n), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) := by
            symm
            exact hfactor
      _ =
        (∑ S : Finset (Fin n), ∑ T ∈ S.powerset,
          p.coeff S * ((-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) := by
            symm
            exact hreindex
      _ =
        (∑ S : Finset (Fin n), p.coeff S *
          (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ i ∈ T, x i)) := by
            refine Fintype.sum_congr _ _ ?_
            intro S
            simp [Finset.mul_sum]
      _ =
        (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (1 - x i)) := by
            simp [hprod]
  simpa [oneSub, mul_assoc, mul_left_comm, mul_comm] using this

/-- The substitution `x ↦ 1 - x` preserves the bound `degree ≤ d`. -/
lemma hasDegreeAtMost_oneSub {d : ℕ} (p : MultilinearPoly n) (hp : p.hasDegreeAtMost d) :
    (oneSub p).hasDegreeAtMost d := by
  classical
  intro T hT
  -- Every `S` contributing to the coefficient satisfies `T ⊆ S`, hence `d < S.card`.
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S), p.coeff S) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro S hS
    have hTS : T ⊆ S := (Finset.mem_filter.1 hS).2
    have hcard : d < S.card := lt_of_lt_of_le hT (Finset.card_le_card hTS)
    simp [hp S hcard]
  simp [oneSub, hsum]

end MultilinearPoly

end

end Boolean
