import Boolean.Polynomial.LindebergSwap
open Finset

/-!
# The one-coordinate split as multilinear polynomials

A multilinear polynomial `q` splits along a coordinate `k` as `q = A + x_k · B`, where `A`
(`Lindeberg.polySplitA`) collects the monomials not containing `k` and `B`
(`Lindeberg.polySplitB`) the monomials containing `k`, with `x_k` removed. This file realizes `A`
and `B` as `MultilinearPoly`s (`polySplitAPoly`, `polySplitBPoly`), proves that they evaluate to
the split parts, and that `A` has degree at most `d` and `B` degree at most `d - 1` when `q` has
degree at most `d`. These are used in the fourth-moment estimates of the Lindeberg replacement
step.

We keep sums in `Fintype.sum` form, since `Boolean.MultilinearPoly.eval` is defined using
`∑ S : Finset (Fin n), ...`.
-/

namespace Invariance.FKMW

open scoped BigOperators

noncomputable section

namespace PolySplitAsPoly
open Boolean

variable {n : ℕ}

/-- The part of `q` not involving coordinate `k`, as a `MultilinearPoly`: coefficients of sets
containing `k` are set to zero. It evaluates to `Lindeberg.polySplitA q k`. -/
noncomputable def polySplitAPoly (q : MultilinearPoly n) (k : Fin n) : MultilinearPoly n :=
  ⟨fun S => if k ∈ S then 0 else q.coeff S⟩

/-- The coefficient of `x_k` in `q`, as a `MultilinearPoly`: the coefficient of `S` is that of
`insert k S` when `k ∉ S`, and zero otherwise. It evaluates to `Lindeberg.polySplitB q k`. -/
noncomputable def polySplitBPoly (q : MultilinearPoly n) (k : Fin n) : MultilinearPoly n :=
  ⟨fun S => if k ∈ S then 0 else q.coeff (insert k S)⟩

@[simp] lemma polySplitAPoly_coeff (q : MultilinearPoly n) (k : Fin n) (S : Finset (Fin n)) :
    (polySplitAPoly (n := n) q k).coeff S = if k ∈ S then 0 else q.coeff S := rfl

@[simp] lemma polySplitBPoly_coeff (q : MultilinearPoly n) (k : Fin n) (S : Finset (Fin n)) :
    (polySplitBPoly (n := n) q k).coeff S = if k ∈ S then 0 else q.coeff (insert k S) := rfl

lemma polySplitAPoly_eval (q : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    (polySplitAPoly (n := n) q k).eval x = Lindeberg.polySplitA q k x := by
  classical
  unfold MultilinearPoly.eval Lindeberg.polySplitA polySplitAPoly
  rfl

/-- Subsets of `Fin n` not containing `k`. -/
abbrev leftType (k : Fin n) : Type := {S : Finset (Fin n) // k ∉ S}
/-- Subsets of `Fin n` containing `k`. -/
abbrev rightType (k : Fin n) : Type := {S : Finset (Fin n) // k ∈ S}

/-- The bijection `S ↦ insert k S` from subsets avoiding `k` to subsets containing `k`. -/
private noncomputable def insertEquiv (k : Fin n) : leftType (n := n) k ≃ rightType (n := n) k where
  toFun S := ⟨insert k S.1, by simp⟩
  invFun T := ⟨T.1.erase k, by simp⟩
  left_inv S := by
    apply Subtype.ext
    ext i
    simp [S.2]
  right_inv T := by
    apply Subtype.ext
    ext i
    have : k ∈ T.1 := T.2
    simp [Finset.insert_erase this]

lemma polySplitBPoly_eval (q : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    (polySplitBPoly (n := n) q k).eval x = Lindeberg.polySplitB q k x := by
  classical
  -- Expand both sides as `Fintype.sum` and split by membership of `k`.
  unfold MultilinearPoly.eval polySplitBPoly Lindeberg.polySplitB
  -- On the LHS, the `k ∈ S` terms are zero.
  have hL :
      (∑ S : Finset (Fin n), (if k ∈ S then 0 else q.coeff (insert k S)) * ∏ i ∈ S, x i)
        =
      (∑ S : leftType (n := n) k,
          q.coeff (insert k S.1) * ∏ i ∈ S.1, x i) := by
    -- Use `sum_subtype_add_sum_subtype`, show the `k ∈ S` part vanishes, and simplify the rest.
    let f : Finset (Fin n) → ℝ :=
      fun S => (if k ∈ S then 0 else q.coeff (insert k S)) * ∏ i ∈ S, x i
    have hdecomp :
        (∑ S : Finset (Fin n), f S)
          =
        (∑ T : rightType (n := n) k, f T.1) + (∑ S : leftType (n := n) k, f S.1) :=
      (Fintype.sum_subtype_add_sum_subtype (p := fun S : Finset (Fin n) => k ∈ S) (f := f)).symm
    have hright0 : (∑ T : rightType (n := n) k, f T.1) = 0 := by
      -- On `rightType`, `k ∈ T.1`, so the `if` picks `0`.
      classical
      have hfun : (fun T : rightType (n := n) k => f T.1) = fun _ => 0 := by
        funext T
        have hkT : k ∈ T.1 := T.2
        simp [f, hkT]
      simp [hfun]
    calc
      (∑ S : Finset (Fin n), (if k ∈ S then 0 else q.coeff (insert k S)) * ∏ i ∈ S, x i)
          = (∑ S : Finset (Fin n), f S) := by rfl
      _ = (∑ T : rightType (n := n) k, f T.1) + (∑ S : leftType (n := n) k, f S.1) := hdecomp
      _ = (∑ S : leftType (n := n) k, f S.1) := by simp [hright0]
      _ = (∑ S : leftType (n := n) k, q.coeff (insert k S.1) * ∏ i ∈ S.1, x i) := by
            -- On `leftType`, `k ∉ S.1`, so the `if` picks the coefficient.
            refine Fintype.sum_congr (fun S : leftType (n := n) k => f S.1)
              (fun S : leftType (n := n) k => q.coeff (insert k S.1) * ∏ i ∈ S.1, x i) ?_
            intro S
            have hkS : k ∉ S.1 := S.2
            simp [f, hkS]
  -- On the RHS, the `k ∉ S` terms are zero.
  have hR :
      (∑ S : Finset (Fin n), (if k ∈ S then q.coeff S else 0) * ∏ i ∈ S.erase k, x i)
        =
      (∑ T : rightType (n := n) k,
          q.coeff T.1 * ∏ i ∈ T.1.erase k, x i) := by
    let f : Finset (Fin n) → ℝ :=
      fun S => (if k ∈ S then q.coeff S else 0) * ∏ i ∈ S.erase k, x i
    have hdecomp :
        (∑ S : Finset (Fin n), f S)
          =
        (∑ T : rightType (n := n) k, f T.1) + (∑ S : leftType (n := n) k, f S.1) :=
      (Fintype.sum_subtype_add_sum_subtype (p := fun S : Finset (Fin n) => k ∈ S) (f := f)).symm
    have hleft0 : (∑ S : leftType (n := n) k, f S.1) = 0 := by
      -- On `leftType`, `k ∉ S.1`, so the `if` picks `0`.
      classical
      have hfun : (fun S : leftType (n := n) k => f S.1) = fun _ => 0 := by
        funext S
        have hkS : k ∉ S.1 := S.2
        simp [f, hkS]
      simp [hfun]
    calc
      (∑ S : Finset (Fin n), (if k ∈ S then q.coeff S else 0) * ∏ i ∈ S.erase k, x i)
          = (∑ S : Finset (Fin n), f S) := by rfl
      _ = (∑ T : rightType (n := n) k, f T.1) + (∑ S : leftType (n := n) k, f S.1) := hdecomp
      _ = (∑ T : rightType (n := n) k, f T.1) := by simp [hleft0]
      _ = (∑ T : rightType (n := n) k, q.coeff T.1 * ∏ i ∈ T.1.erase k, x i) := by
            -- On `rightType`, `k ∈ T.1`, so the `if` picks `q.coeff T.1`.
            refine Fintype.sum_congr (fun T : rightType (n := n) k => f T.1)
              (fun T : rightType (n := n) k => q.coeff T.1 * ∏ i ∈ T.1.erase k, x i) ?_
            intro T
            have hkT : k ∈ T.1 := T.2
            simp [f, hkT]
  -- Reindex the `k ∉ S` sum using the `insert/erase` equivalence.
  have hEquiv :
      (∑ S : leftType (n := n) k,
          q.coeff (insert k S.1) * ∏ i ∈ S.1, x i)
        =
      (∑ T : rightType (n := n) k,
          q.coeff T.1 * ∏ i ∈ T.1.erase k, x i) := by
    -- Transport the sum by the equivalence, and simplify the summand.
    refine
      (Fintype.sum_equiv (insertEquiv (n := n) k)
        (f := fun S : leftType (n := n) k =>
          q.coeff (insert k S.1) * ∏ i ∈ S.1, x i)
        (g := fun T : rightType (n := n) k =>
          q.coeff T.1 * ∏ i ∈ T.1.erase k, x i) ?_)
    intro S
    have hk : k ∉ S.1 := S.2
    -- `toFun S = insert k S`, and `(insert k S).erase k = S` since `k ∉ S`.
    simp [insertEquiv, hk]
  calc
    (∑ S : Finset (Fin n), (if k ∈ S then 0 else q.coeff (insert k S)) * ∏ i ∈ S, x i)
        = ∑ S : leftType (n := n) k, q.coeff (insert k S.1) * ∏ i ∈ S.1, x i := hL
    _ = ∑ T : rightType (n := n) k, q.coeff T.1 * ∏ i ∈ T.1.erase k, x i := hEquiv
    _ = (∑ S : Finset (Fin n), (if k ∈ S then q.coeff S else 0) * ∏ i ∈ S.erase k, x i) := by
          symm
          exact hR

lemma hasDegreeAtMost_polySplitAPoly {d : ℕ} (q : MultilinearPoly n) (k : Fin n)
    (hq : MultilinearPoly.hasDegreeAtMost q d) :
    MultilinearPoly.hasDegreeAtMost (polySplitAPoly (n := n) q k) d := by
  intro S hS
  by_cases hkS : k ∈ S
  · simp [hkS]
  · simp [hkS, hq S hS]

lemma hasDegreeAtMost_polySplitBPoly_pred {d : ℕ} (q : MultilinearPoly n) (k : Fin n)
    (hq : MultilinearPoly.hasDegreeAtMost q d) :
    MultilinearPoly.hasDegreeAtMost (polySplitBPoly (n := n) q k) (Nat.pred d) := by
  intro S hS
  by_cases hkS : k ∈ S
  · simp [hkS]
  ·
    have hcard : d < (insert k S).card := by
      cases d with
      | zero =>
          have hknot : k ∉ S := hkS
          -- `card (insert k S) = card S + 1`.
          have hcard' : (insert k S).card = S.card + 1 := by
            simp [Finset.card_insert_of_notMem (s := S) (a := k) hknot]
          simp [hcard']
      | succ d =>
          have : d < S.card := by simpa using hS
          have hknot : k ∉ S := hkS
          have hcard' : (insert k S).card = S.card + 1 := by
            simp [Finset.card_insert_of_notMem (s := S) (a := k) hknot]
          have : d.succ < S.card.succ := Nat.succ_lt_succ this
          simpa [hcard', Nat.succ_eq_add_one] using this
    simp [hkS, hq (insert k S) hcard]

end PolySplitAsPoly

end

end Invariance.FKMW
