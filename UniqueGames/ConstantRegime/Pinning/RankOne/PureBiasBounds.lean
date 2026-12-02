import UniqueGames.ConstantRegime.Pinning.RankOne.DistLift
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen
import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: basic bounds for `pureBias`

For the rank-one distribution `distRankOne` on a *nonempty* list of dimensions, the Cayley
eigenvalue at a frequency `s`

`pureBias dims s = E_{t ~ distRankOne}[(-1)^{⟪s,t⟫}]`

is always in `[0,1]`.

The upper bound `≤ 1` is a general fact about Cayley eigenvalues of probability distributions.
The lower bound `0 ≤` uses the "head-lift" representation of `distRankOne` on a cons-list of
dimensions together with the explicit eigenvalue formula for head-lifts.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

lemma pureBias_le_one (dims : List ℕ) (s : Tensor dims) :
    pureBias dims s ≤ (1 : ℝ) := by
  classical
  have hdist : IsProbDist (G := Tensor dims) (distRankOne (dims := dims)) :=
    isProbDist_distRankOne (dims := dims)
  -- Provide tensor instances explicitly to avoid inference brittleness.
  simpa [pureBias] using
    (@cayleyEigenvalue_le_one (Tensor dims)
      (UniqueGames.instAddCommGroupTensor (dims := dims))
      (UniqueGames.instFintypeTensor (dims := dims))
      (UniqueGames.instModuleTensor (dims := dims))
      (B := tensorPairingDims dims)
      (μ := distRankOne (dims := dims))
      hdist s)

/-!
Note: for `dims = []`, `distRankOne` is the point mass at the (unique) rank-one tensor,
and `pureBias [] s` can be `-1` (e.g. for `s = 1`). So the nonnegativity lemma below is stated
only for `dims ≠ []`.
-/

lemma pureBias_nonneg_cons (n1 : ℕ) (tailDims : List ℕ) (s : Tensor (n1 :: tailDims)) :
    0 ≤ pureBias (n1 :: tailDims) s := by
  classical
  -- Rewrite `distRankOne` as a head-lift.
  have hdist : distRankOne (dims := (n1 :: tailDims)) =
      liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims)) :=
    distRankOne_cons_eq_liftHead (n1 := n1) (tailDims := tailDims)
  -- Use the explicit head-lift eigenvalue formula.
  have hEq :
      pureBias (n1 :: tailDims) s
        =
      wavg (μ := distRankOne (dims := tailDims)) (fun w : Tensor tailDims =>
        if contract (n1 := n1) (tailDims := tailDims) w s = 0 then (1 : ℝ) else 0) := by
    -- Step 1: head-lift eigenvalue formula (pairing `tensorPairing`).
    have hLift :
        @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
            (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
            (tensorPairing n1 tailDims)
            (liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) s
          =
        wavg (μ := distRankOne (dims := tailDims)) (fun w : Tensor tailDims =>
          if contract (n1 := n1) (tailDims := tailDims) w s = 0 then (1 : ℝ) else 0) := by
      exact
        cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero_explicit
          (n1 := n1) (tailDims := tailDims)
          (ν := distRankOne (dims := tailDims)) (r := s)
    -- Step 2: `tensorPairingDims` and `tensorPairing` induce the same `chi`, hence the same eigenvalue.
    have hB :
        @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
            (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
            (tensorPairingDims (n1 :: tailDims))
            (liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) s
          =
        @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
            (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
            (tensorPairing n1 tailDims)
            (liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) s := by
      classical
      unfold cayleyEigenvalue wavg
      refine Finset.sum_congr rfl ?_
      intro x _hx
      -- The two pairings are the same dot-product on `Idx (n1 :: tailDims)`.
      simp [chi, tensorPairingDims_apply, tensorPairing_apply]
    -- Step 3: rewrite `pureBias` using `hdist`, then `hB`, then `hLift`.
    calc
      pureBias (n1 :: tailDims) s
          =
        @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
            (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
            (tensorPairingDims (n1 :: tailDims))
            (liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) s := by
            simp [pureBias, hdist]
      _ =
        @cayleyEigenvalue (G := Tensor (n1 :: tailDims))
            (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
            (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
            (tensorPairing n1 tailDims)
            (liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))) s := hB
      _ = _ := hLift
  -- Nonnegativity: `wavg` of a nonnegative function with nonnegative weights.
  rw [hEq]
  unfold wavg
  refine Finset.sum_nonneg ?_
  intro w _hw
  have hw0 : 0 ≤ ((distRankOne (dims := tailDims) w : NNReal) : ℝ) :=
    NNReal.coe_nonneg _
  have hind : 0 ≤ (if contract (n1 := n1) (tailDims := tailDims) w s = 0 then (1 : ℝ) else 0) := by
    by_cases h : contract (n1 := n1) (tailDims := tailDims) w s = 0 <;> simp [h]
  exact mul_nonneg hw0 hind

lemma pureBias_nonneg_of_ne_nil (dims : List ℕ) (hdims : dims ≠ []) (s : Tensor dims) :
    0 ≤ pureBias dims s := by
  classical
  cases dims with
  | nil =>
      cases hdims rfl
  | cons n ns =>
      simpa using pureBias_nonneg_cons (n1 := n) (tailDims := ns) (s := s)

end

end

end UniqueGames.ConstantRegime
