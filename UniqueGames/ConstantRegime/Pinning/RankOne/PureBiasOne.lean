import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface
import UniqueGames.Walk.DotPairingNondegenerate
import Boolean.FiniteGroup.Cayley
import UniqueGames.Walk.Mixed
import UniqueGames.Walk.SumChiDotPairing

import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: one-factor pure bias

For a one-factor tensor space `Tensor [n]`, the rank-one distribution `distRankOne` is uniform, so
the pure-bias `pureBias [n] s` is exactly the uniform character average.

For the dot-product pairing this bias is `1` iff `s = 0`, and otherwise `0`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "dims1" => ([n] : List ℕ)
local notation "T1" => Tensor dims1
local notation "A1" => VecList dims1

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupT1_PureBiasOne : AddCommGroup T1 :=
  UniqueGames.instAddCommGroupTensor (dims := dims1)
local instance instModuleT1_PureBiasOne : Module F2 T1 :=
  UniqueGames.instModuleTensor (dims := dims1)
local instance instFintypeT1_PureBiasOne : Fintype T1 :=
  UniqueGames.instFintypeTensor (dims := dims1)
local instance instDecidableEqT1_PureBiasOne : DecidableEq T1 := by
  classical
  exact UniqueGames.instDecidableEqTensor (dims := dims1)

local instance instFintypeA1_PureBiasOne : Fintype A1 := by
  infer_instance
local instance instDecidableEqA1_PureBiasOne : DecidableEq A1 := by
  classical
  infer_instance

lemma unifVecList_one_eq_unif :
    unifVecList (dims := dims1) = unif (A := A1) := by
  classical
  funext v
  rcases v with ⟨u, tt⟩
  cases tt
  -- Both sides are constant (the `PUnit` factor contributes multiplicatively as `1`).
  have hcardNat : Fintype.card A1 = Fintype.card (Vec n) := by
    -- `VecList [n]` is definitionally `Vec n × PUnit`.
    change Fintype.card (Vec n × PUnit) = Fintype.card (Vec n)
    exact Fintype.card_congr (Equiv.prodPUnit (Vec n))
  have hcard : (Fintype.card A1 : NNReal) = (Fintype.card (Vec n) : NNReal) := by
    exact congrArg (fun m : ℕ => (m : NNReal)) hcardNat
  -- Avoid rewriting the card of `Vec n` as `2 ^ n` here; only unfold the distributions.
  simp only [unifVecList, unif, mul_one]
  rw [hcard]

-- An explicit bijection `A1 ≃ T1` given by `rankOne`.
noncomputable def rankOneEquiv : A1 ≃ T1 where
  toFun v := rankOne dims1 v
  invFun t := (fun i : Fin n => t (i, PUnit.unit), PUnit.unit)
  left_inv v := by
    rcases v with ⟨u, tt⟩
    cases tt
    -- Both components.
    have : (fun i : Fin n => rankOne dims1 (u, PUnit.unit) (i, PUnit.unit)) = u := by
      funext i
      simp [rankOne, tensorHead]
    -- Now assemble the pair.
    apply Prod.ext
    · exact this
    · rfl
  right_inv t := by
    funext idx
    rcases idx with ⟨i, snd⟩
    cases snd
    simp [rankOne, tensorHead]

lemma pushforward_unif_eq_unif_of_equiv
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) :
    pushforward (μ := unif (A := A)) e = unif (A := B) := by
  classical
  funext b
  unfold pushforward
  -- Only `a = e.symm b` contributes.
  have hfiber :
      (fun a : A => if e a = b then (unif (A := A) a) else 0)
        =
      fun a : A => if a = e.symm b then (unif (A := A) (e.symm b)) else 0 := by
    funext a
    by_cases ha : a = e.symm b
    · subst ha
      simp
    · have : e a ≠ b := by
        intro hab
        have : a = e.symm b := by
          -- apply `e.symm` to both sides
          simpa using congrArg e.symm hab
        exact ha this
      simp [ha, this]
  -- Evaluate the sum.
  rw [hfiber]
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr e
  -- Turn the `Fintype` sum into a `Finset.univ` sum so `sum_ite_eq'` can fire.
  change (Finset.univ.sum fun a : A => if a = e.symm b then (unif (A := A) (e.symm b)) else 0) =
    unif (A := B) b
  have hsum :
      (Finset.univ.sum fun a : A => if a = e.symm b then (unif (A := A) (e.symm b)) else 0)
        =
      unif (A := A) (e.symm b) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Rewrite the uniform weights using `card_congr`.
  -- `unif` is constant, so `unif A _ = (card A)⁻¹` and `unif B _ = (card B)⁻¹`.
  simp only [unif, hcard, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma distRankOne_one_eq_unif :
    distRankOne (dims := dims1) = unif (A := T1) := by
  classical
  -- `distRankOne` is the pushforward of `unifVecList` along `rankOne`.
  unfold distRankOne
  -- Replace `unifVecList` by `unif`.
  rw [unifVecList_one_eq_unif (n := n)]
  change pushforward (unif (A := A1)) (rankOneEquiv (n := n)) = unif (A := T1)
  exact pushforward_unif_eq_unif_of_equiv (e := rankOneEquiv (n := n))

lemma tensorPairingDims_comm (x y : T1) :
    tensorPairingDims dims1 x y = tensorPairingDims dims1 y x := by
  classical
  simp [tensorPairingDims_apply, mul_comm]

theorem cayleyEigenvalue_unif_eq_indicator_zero (s : T1) :
    @cayleyEigenvalue (G := T1)
      (UniqueGames.instAddCommGroupTensor (dims := dims1))
      (UniqueGames.instFintypeTensor (dims := dims1))
      (UniqueGames.instModuleTensor (dims := dims1))
      (tensorPairingDims dims1) (unif (A := T1)) s
      =
    if s = 0 then (1 : ℝ) else 0 := by
  classical
  -- Unfold the weighted average for uniform distribution.
  unfold cayleyEigenvalue wavg unif
  have hsum :
      (∑ x : T1,
        @chi (G := T1)
          (UniqueGames.instAddCommGroupTensor (dims := dims1))
          (UniqueGames.instModuleTensor (dims := dims1))
          (tensorPairingDims dims1) s x)
        =
      if s = 0 then (Fintype.card T1 : ℝ) else 0 := by
    classical
    -- Commute the dot product so the summation variable is in the first slot.
    have hchi : (fun x : T1 =>
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) s x) =
        fun x : T1 =>
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) x s := by
      funext x
      simp [chi, tensorPairingDims_comm (n := n) (x := s) (y := x)]
    -- Replace `tensorPairingDims` by `dotPairing` at the level of `chi`.
    have hchi_dot : ∀ x : T1,
        @chi (G := T1)
          (UniqueGames.instAddCommGroupTensor (dims := dims1))
          (UniqueGames.instModuleTensor (dims := dims1))
          (tensorPairingDims dims1) x s
          =
        chi (dotPairing (ι := Idx dims1)) x s := by
      intro x
      simp [chi, tensorPairingDims_apply, dotPairing_apply, dot]
    calc
      (∑ x : T1,
        @chi (G := T1)
          (UniqueGames.instAddCommGroupTensor (dims := dims1))
          (UniqueGames.instModuleTensor (dims := dims1))
          (tensorPairingDims dims1) s x)
          =
        ∑ x : T1,
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) x s := by
          simp [hchi]
      _ =
        ∑ x : T1, chi (dotPairing (ι := Idx dims1)) x s := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          simp [hchi_dot x]
      _ = if s = 0 then (Fintype.card T1 : ℝ) else 0 := by
          exact (sum_chi_dotPairing (ι := Idx dims1) (z := s))
  -- Divide by `card` to get `1` or `0`.
  have hcard0 : (Fintype.card T1 : ℝ) ≠ 0 := by
    have : (Fintype.card T1) ≠ 0 := Fintype.card_ne_zero
    exact_mod_cast this
  -- Rewrite the goal to use `@chi` (so we don't need to synthesize instances for `chi` again).
  let c : ℝ := ((Fintype.card T1 : NNReal)⁻¹ : ℝ)
  change (∑ x : T1,
      c *
        @chi (G := T1)
          (UniqueGames.instAddCommGroupTensor (dims := dims1))
          (UniqueGames.instModuleTensor (dims := dims1))
          (tensorPairingDims dims1) s x)
    =
    if s = 0 then (1 : ℝ) else 0
  have hpull :
      (∑ x : T1,
        c *
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) s x)
        =
      c *
        ∑ x : T1,
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) s x := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset T1))
        (f := fun x : T1 =>
          @chi (G := T1)
            (UniqueGames.instAddCommGroupTensor (dims := dims1))
            (UniqueGames.instModuleTensor (dims := dims1))
            (tensorPairingDims dims1) s x)
        (a := c)).symm
  -- Replace the unweighted sum using `hsum` and finish by cases on `s = 0`.
  rw [hpull, hsum]
  by_cases hs : s = 0
  · subst hs
    -- `c = (card T1)⁻¹`, so `c * card = 1`.
    have hc : c = (Fintype.card T1 : ℝ)⁻¹ := by
      simp [c]
    simp [hc]
  · simp [hs]

/-!
## Pairing instances

The uniform-eigenvalue calculation uses `tensorPairingDims dims1` throughout.
Keeping this pairing explicit avoids unification between separately constructed
`Pairing` and `Module` instances on the abbreviated tensor type.
-/

theorem pureBias_one_eq (s : T1) :
    pureBias dims1 s = if s = 0 then (1 : ℝ) else 0 := by
  classical
  -- Rewrite `pureBias` using `distRankOne = unif`.
  have hdist : distRankOne (dims := dims1) = unif (A := T1) := distRankOne_one_eq_unif (n := n)
  unfold pureBias
  -- Reduce to the uniform Cayley eigenvalue.
  simpa [hdist] using cayleyEigenvalue_unif_eq_indicator_zero (n := n) (s := s)

/-!
## Uniformity in one tensor factor

`distRankOne_one_eq_unif` transports the distribution along an equivalence,
so `pureBias_one_eq` follows from the uniform Cayley eigenvalue formula.
-/

end

end

end UniqueGames.ConstantRegime
