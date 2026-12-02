import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface

/-!
# ConstantRegime: head contraction (`V1`-linear) and dot-commutation lemmas

This file introduces the "head contraction" operation

`contractHead a r : Tensor tailDims`

obtained by contracting the `V1` index of `r : Tensor (n1 :: tailDims)` against `a : Vec n1`.

It is used to bridge:

* the contraction map `contract w r : Vec n1` (contraction by a tail tensor `w`), and
* the tail dot pairing against `w`,

via the dot-commutation identity

`dot a (contract w r) = tensorPairingDims tailDims (contractHead a r) w`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "V1T" => Vec n1
local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupWT_HeadContraction : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_HeadContraction : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instFintypeWT_HeadContraction : Fintype WT :=
  UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT_HeadContraction : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_HeadContraction : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_HeadContraction : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_HeadContraction : Fintype GT :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_HeadContraction : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

/-- Contract the head (`V1`) index of `r` against `a`, producing a tail tensor. -/
noncomputable def contractHead (a : V1T) (r : GT) : WT :=
  fun widx : Idx tailDims => ∑ i : Fin n1, a i * r (i, widx)

/-- `contractHead` as an `F₂`-linear map in the head argument. -/
noncomputable def contractHeadLinear (r : GT) : V1T →ₗ[F2] WT where
  toFun a := contractHead (n1 := n1) (tailDims := tailDims) a r
  map_add' a₁ a₂ := by
    classical
    ext widx
    simp [contractHead, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    classical
    ext widx
    -- Factor out `c` from the head sum.
    unfold contractHead
    -- `c • a` is pointwise multiplication by `c` in `F2`.
    -- Rewrite the LHS as `∑ i, c * (a i * r(i,widx))` and use `mul_sum`.
    calc
      (∑ i : Fin n1, (c • a) i * r (i, widx))
          =
        ∑ i : Fin n1, c * (a i * r (i, widx)) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ =
        c * (∑ i : Fin n1, a i * r (i, widx)) := by
          simpa [mul_assoc] using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n1)))
              (f := fun i : Fin n1 => a i * r (i, widx)) (a := c)).symm
      _ = (c • fun widx : Idx tailDims => ∑ i : Fin n1, a i * r (i, widx)) widx := by
          simp [Pi.smul_apply, smul_eq_mul]

@[simp] lemma contractHeadLinear_apply (r : GT) (a : V1T) :
    contractHeadLinear (n1 := n1) (tailDims := tailDims) r a
      =
    contractHead (n1 := n1) (tailDims := tailDims) a r := rfl

lemma tensorPairingDims_eq_dot (s t : WT) :
    tensorPairingDims tailDims s t = dot (ι := Idx tailDims) s t := by
  classical
  simp [tensorPairingDims_apply, dot]

/-- Dot-commutation identity: contracting `r` against `a` then pairing with `w`
equals pairing `a` with the contraction-by-`w` of `r`. -/
lemma dot_contract_eq_tensorPairing_contractHead (a : V1T) (w : WT) (r : GT) :
    dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)
      =
    tensorPairingDims tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) w := by
  classical
  -- Expand everything to finite sums over `Fin n1` and `Idx tailDims`, then rearrange.
  unfold dot contract contractHead
  -- LHS: `∑ i, a i * ∑ widx, r(i,widx)*w(widx)`.
  -- Turn it into a double sum.
  have hL :
      (∑ i : Fin n1, a i * ∑ widx : Idx tailDims, r (i, widx) * w widx)
        =
      ∑ i : Fin n1, ∑ widx : Idx tailDims, a i * (r (i, widx) * w widx) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    -- `a i * ∑ widx, ... = ∑ widx, a i * ...`.
    simpa [mul_assoc] using
      (Finset.mul_sum (s := (Finset.univ : Finset (Idx tailDims)))
        (f := fun widx : Idx tailDims => r (i, widx) * w widx) (a := a i))
  -- Swap the summations.
  have hswap :
      (∑ i : Fin n1, ∑ widx : Idx tailDims, a i * (r (i, widx) * w widx))
        =
      ∑ widx : Idx tailDims, ∑ i : Fin n1, a i * (r (i, widx) * w widx) := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset (Fin n1)))
        (t := (Finset.univ : Finset (Idx tailDims)))
        (f := fun i widx => a i * (r (i, widx) * w widx)))
  -- For each `widx`, factor out the constant `w widx`.
  have hfactor :
      ∀ widx : Idx tailDims,
        (∑ i : Fin n1, a i * (r (i, widx) * w widx))
          =
        (∑ i : Fin n1, a i * r (i, widx)) * w widx := by
    intro widx
    -- First rewrite each summand to isolate `w widx`.
    have hsummand :
        (fun i : Fin n1 => a i * (r (i, widx) * w widx))
          =
        fun i : Fin n1 => (a i * r (i, widx)) * w widx := by
      funext i
      simp [mul_left_comm, mul_comm]
    -- Then use `sum_mul` (constant on the right).
    calc
      (∑ i : Fin n1, a i * (r (i, widx) * w widx))
          =
        ∑ i : Fin n1, (a i * r (i, widx)) * w widx := by
          simp [hsummand]
      _ =
        (∑ i : Fin n1, a i * r (i, widx)) * w widx := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset (Fin n1)))
              (f := fun i : Fin n1 => a i * r (i, widx)) (a := w widx)).symm
  -- RHS: the tail dot pairing is `∑ widx, (∑ i, a i * r(i,widx)) * w(widx)`.
  have hR :
      tensorPairingDims tailDims (fun widx : Idx tailDims => ∑ i : Fin n1, a i * r (i, widx)) w
        =
      ∑ widx : Idx tailDims, (∑ i : Fin n1, a i * r (i, widx)) * w widx := by
    -- Unfold `tensorPairingDims` to a dot.
    simp [tensorPairingDims_apply]
  -- Combine.
  calc
    (∑ i : Fin n1, a i * ∑ widx : Idx tailDims, r (i, widx) * w widx)
        =
      ∑ widx : Idx tailDims, ∑ i : Fin n1, a i * (r (i, widx) * w widx) := by
        simpa [hL] using hswap
    _ =
      ∑ widx : Idx tailDims, (∑ i : Fin n1, a i * r (i, widx)) * w widx := by
        refine Finset.sum_congr rfl ?_
        intro widx _hwidx
        simpa using (hfactor widx)
    _ =
      tensorPairingDims tailDims (contractHead (n1 := n1) (tailDims := tailDims) a r) w := by
        -- Fold back `contractHead` and `tensorPairingDims`.
        -- First rewrite the sum into a `tensorPairingDims`, then unfold `contractHead`.
        rw [← hR]
        simp [contractHead]

end

end

end UniqueGames.ConstantRegime
