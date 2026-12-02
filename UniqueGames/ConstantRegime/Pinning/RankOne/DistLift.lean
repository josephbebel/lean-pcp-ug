import UniqueGames.Walk.PushforwardComp
import UniqueGames.Walk.Mixed

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: `distRankOne` on a cons list is a head-lift

For `dims = n1 :: tailDims`, the rank-one distribution on `Tensor dims` can be sampled as:

1. `a : Vec n1` uniformly,
2. `w : Tensor tailDims` as `distRankOne tailDims`,
3. output `tensorHead a w`.

Formally, this is exactly `liftHead (distRankOne tailDims)`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable (n1 : ℕ) (tailDims : List ℕ)

local notation "V1T" => Vec n1
local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

theorem distRankOne_cons_eq_liftHead :
    distRankOne (dims := (n1 :: tailDims))
      =
    liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims)) := by
  classical
  funext b
  -- Unfold `distRankOne` and rewrite `unifVecList` on a cons list as a product distribution.
  -- `VecList (n1 :: tailDims) = Vec n1 × VecList tailDims`.
  -- First, rewrite `distRankOne` as a pushforward of a product distribution.
  have hdist :
      distRankOne (dims := (n1 :: tailDims)) b
        =
      pushforward
        (μ :=
          prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
        (rankOne (n1 :: tailDims)) b := by
    -- Expand `distRankOne` and `unifVecList` on `(n1 :: tailDims)`.
    simp [distRankOne, unifVecList, pushforward, prodDist]
  -- Use the recursive definition of `rankOne` to rewrite as `tensorHead`.
  have hrank :
      (rankOne (n1 :: tailDims) : V1T × VecList tailDims → GT)
        =
      fun av : V1T × VecList tailDims =>
        tensorHead (n := n1) (dims := tailDims) av.1 (rankOne tailDims av.2) := by
    funext av
    -- `rankOne (n::ns) (a,rest) = tensorHead a (rankOne ns rest)`.
    simp [rankOne]
  -- Factor the pushforward through the intermediate map `(a, vrest) ↦ (a, rankOne vrest)`.
  let h : V1T × VecList tailDims → V1T × WT := fun av => (av.1, rankOne tailDims av.2)
  let g : V1T × WT → GT := fun aw => tensorHead (n := n1) (dims := tailDims) aw.1 aw.2
  have hcomp :
      (fun av : V1T × VecList tailDims =>
          tensorHead (n := n1) (dims := tailDims) av.1 (rankOne tailDims av.2))
        =
      fun av => g (h av) := by
    rfl
  -- Pushforward composition.
  have hpush :
      pushforward
          (μ := prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
          (fun av : V1T × VecList tailDims =>
            tensorHead (n := n1) (dims := tailDims) av.1 (rankOne tailDims av.2))
        =
      pushforward
          (μ :=
            pushforward
              (μ := prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
              h)
          g := by
    simpa [hcomp] using
      (pushforward_pushforward
        (μ := prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
        (f := h) (g := g)).symm
  -- Compute the intermediate pushforward `pushforward (prodDist unif unifVecList) h`.
  have hinter :
      pushforward
          (μ := prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
          h
        =
      prodDist (μ := unif (A := V1T)) (ν := distRankOne (dims := tailDims)) := by
    classical
    funext aw
    -- Expand the pushforward and split the sum over the product type.
    unfold pushforward prodDist h
    simp only [Fintype.sum_prod_type]
    -- Evaluate the inner `vrest`-sum for each `a`.
    have hinner : ∀ a : V1T,
        (∑ vrest : VecList tailDims,
            if (a, rankOne tailDims vrest) = aw then unif (A := V1T) a * unifVecList (dims := tailDims) vrest else 0)
          =
        if a = aw.1 then (unif (A := V1T) aw.1) * distRankOne (dims := tailDims) aw.2 else 0 := by
      intro a
      by_cases ha : a = aw.1
      · subst ha
        -- now `(aw.1, rankOne vrest) = aw` iff `rankOne vrest = aw.2`
        have hrewrite :
            (∑ vrest : VecList tailDims,
                if (aw.1, rankOne tailDims vrest) = aw then
                    unif (A := V1T) aw.1 * unifVecList (dims := tailDims) vrest else 0)
              =
            (∑ vrest : VecList tailDims,
                if rankOne tailDims vrest = aw.2 then
                    unif (A := V1T) aw.1 * unifVecList (dims := tailDims) vrest else 0) := by
          refine Finset.sum_congr rfl ?_
          intro vrest _hvrest
          by_cases hEq : rankOne tailDims vrest = aw.2
          · -- pair equality holds
            have : (aw.1, rankOne tailDims vrest) = aw := by
              -- `aw = (aw.1, aw.2)`
              cases aw
              simp [hEq]
            simp [hEq]
          · have : (aw.1, rankOne tailDims vrest) ≠ aw := by
              intro hpair
              exact hEq (congrArg Prod.snd hpair)
            simp [this, hEq]
        -- Pull out the constant `unif aw.1` and identify `distRankOne`.
        have hfactor :
            (∑ vrest : VecList tailDims,
                if rankOne tailDims vrest = aw.2 then
                    unif (A := V1T) aw.1 * unifVecList (dims := tailDims) vrest else 0)
              =
            (unif (A := V1T) aw.1) *
              (∑ vrest : VecList tailDims,
                if rankOne tailDims vrest = aw.2 then unifVecList (dims := tailDims) vrest else 0) := by
          -- rewrite pointwise and use `mul_sum`
          calc
            (∑ vrest : VecList tailDims,
                if rankOne tailDims vrest = aw.2 then
                    unif (A := V1T) aw.1 * unifVecList (dims := tailDims) vrest else 0)
                =
              (∑ vrest : VecList tailDims,
                (unif (A := V1T) aw.1) *
                  (if rankOne tailDims vrest = aw.2 then unifVecList (dims := tailDims) vrest else 0)) := by
                refine Finset.sum_congr rfl ?_
                intro vrest _hvrest
                by_cases hEq : rankOne tailDims vrest = aw.2 <;> simp [hEq]
            _ =
              (unif (A := V1T) aw.1) *
                (∑ vrest : VecList tailDims,
                  if rankOne tailDims vrest = aw.2 then unifVecList (dims := tailDims) vrest else 0) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (VecList tailDims)))
                    (f := fun vrest : VecList tailDims =>
                      if rankOne tailDims vrest = aw.2 then unifVecList (dims := tailDims) vrest else 0)
                    (a := unif (A := V1T) aw.1)).symm
        -- Assemble and use the definition of `distRankOne`.
        rw [hrewrite, hfactor]
        simp [distRankOne, pushforward]
      · -- if `a ≠ aw.1`, then the pair equality never holds
        have : ∀ vrest : VecList tailDims, (a, rankOne tailDims vrest) ≠ aw := by
          intro vrest hEq
          exact ha (congrArg Prod.fst hEq)
        simp [this, ha]
    -- Use `hinner` to collapse the outer `a`-sum.
    have hsum :
        (∑ a : V1T, ∑ vrest : VecList tailDims,
              if (a, rankOne tailDims vrest) = aw then unif (A := V1T) a * unifVecList (dims := tailDims) vrest else 0)
          =
        ∑ a : V1T, if a = aw.1 then (unif (A := V1T) aw.1) * distRankOne (dims := tailDims) aw.2 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      simp [hinner a]
    -- Evaluate the `a`-sum of the indicator.
    rw [hsum]
    simp
  -- Put everything together and match `liftHead`.
  -- Start from `distRankOne` and rewrite via the staged pushforward.
  calc
    distRankOne (dims := (n1 :: tailDims)) b
        =
      pushforward
        (μ :=
          prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
        (rankOne (n1 :: tailDims)) b := hdist
    _ =
      pushforward
        (μ :=
          prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
        (fun av : V1T × VecList tailDims =>
          tensorHead (n := n1) (dims := tailDims) av.1 (rankOne tailDims av.2)) b := by
        simp [hrank]
    _ =
      pushforward
        (μ :=
          pushforward
            (μ :=
              prodDist (μ := unif (A := V1T)) (ν := unifVecList (dims := tailDims)))
            h)
        g b := by
        -- use `hpush`
        simpa using congrArg (fun μ' => μ' b) hpush
    _ =
      pushforward
        (μ := prodDist (μ := unif (A := V1T)) (ν := distRankOne (dims := tailDims)))
        g b := by
        -- use `hinter`
        simp [hinter]
    _ =
      liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims)) b := by
        simp [liftHead, g]

end

end

end UniqueGames.ConstantRegime
