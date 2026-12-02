import UniqueGames.ConstantRegime.Pinning.Near1.FromForcing
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen
import UniqueGames.ConstantRegime.Pinning.Collision.PrefixPinning
import UniqueGames.Walk.MixedProb
import UniqueGames.Walk.WavgMarkov
import UniqueGames.ConstantRegime.Walk.PrefixContract
import UniqueGames.Walk.PushforwardComp
import UniqueGames.Walk.Lazy
import UniqueGames.Walk.Powering

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# ConstantRegime: dictator eigenvalues for the current mixed walk

This file computes the mixed-walk eigenvalues on dictator frequencies

`r = α ⊗ y = tensorHead α y`.

For the current implementation, this gives exact formulas for the `P`, `C_j`, `B`, `muMix`, and
lazy `mu` components, together with the corresponding defect identities.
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
local notation "d" => (tailDims.length + 1)
local notation "dR" => ((d : ℕ) : ℝ)
local notation "BT" => tensorPairingDims tailDims

local instance instAddCommGroupWT_DictEig : AddCommGroup WT :=
  UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance instModuleWT_DictEig : Module F2 WT :=
  UniqueGames.instModuleTensor (dims := tailDims)
local instance instFintypeWT_DictEig : Fintype WT :=
  UniqueGames.instFintypeTensor (dims := tailDims)
local instance instDecidableEqWT_DictEig : DecidableEq WT :=
  UniqueGames.instDecidableEqTensor (dims := tailDims)

local instance instAddCommGroupGT_DictEig : AddCommGroup GT :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instModuleGT_DictEig : Module F2 GT :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
local instance instFintypeGT_DictEig : Fintype GT :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqGT_DictEig : DecidableEq GT :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))

local instance instAddCommGroupV1T_DictEig : AddCommGroup V1T := by infer_instance
local instance instModuleV1T_DictEig : Module F2 V1T := by infer_instance
local instance instFintypeV1T_DictEig : Fintype V1T := by infer_instance
local instance instDecidableEqV1T_DictEig : DecidableEq V1T := by infer_instance

noncomputable abbrev tailEigenvalue (ν : WT → NNReal) (s : WT) : ℝ :=
  @cayleyEigenvalue WT
    (UniqueGames.instAddCommGroupTensor (dims := tailDims))
    (UniqueGames.instFintypeTensor (dims := tailDims))
    (UniqueGames.instModuleTensor (dims := tailDims))
    BT ν s

noncomputable abbrev tailChi (s w : WT) : ℝ :=
  @chi WT
    (UniqueGames.instAddCommGroupTensor (dims := tailDims))
    (UniqueGames.instModuleTensor (dims := tailDims))
    BT s w

lemma dictator_tensorPairingDims_comm (x y : WT) :
    tensorPairingDims tailDims x y = tensorPairingDims tailDims y x := by
  classical
  simp [tensorPairingDims_apply, mul_comm]

lemma contract_tensorHead (α : V1T) (y w : WT) :
    contract (n1 := n1) (tailDims := tailDims) w (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (tensorPairingDims tailDims y w) • α := by
  classical
  ext i
  change
    (∑ widx : Idx tailDims, tensorHead (n := n1) (dims := tailDims) α y (i, widx) * w widx) =
    ((tensorPairingDims tailDims y w) • α) i
  calc
    (∑ widx : Idx tailDims,
        tensorHead (n := n1) (dims := tailDims) α y (i, widx) * w widx)
        =
      ∑ widx : Idx tailDims, α i * (y widx * w widx) := by
        refine Finset.sum_congr rfl ?_
        intro widx _hwidx
        simp [tensorHead, mul_left_comm, mul_comm]
    _ = α i * (∑ widx : Idx tailDims, y widx * w widx) := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset (Idx tailDims)))
            (f := fun widx : Idx tailDims => y widx * w widx) (a := α i)).symm
    _ = ((tensorPairingDims tailDims y w) • α) i := by
        simp [tensorPairingDims_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma smul_eq_zero_iff_of_ne_zero {α : V1T} (hα : α ≠ 0) (c : F2) :
    c • α = 0 ↔ c = 0 := by
  constructor
  · intro hc
    rcases zmod2_eq_zero_or_one c with hc0 | hc1
    · exact hc0
    · exfalso
      apply hα
      calc
        α = (1 : F2) • α := by simp
        _ = c • α := by simp [hc1]
        _ = 0 := hc
  · intro hc
    simp [hc]

lemma dictatorIndicator_eq_half_one_add_chi (s : WT) (w : WT) :
    (if tensorPairingDims tailDims s w = 0 then (1 : ℝ) else 0)
      =
    ((1 : ℝ) + tailChi (tailDims := tailDims) s w) / 2 := by
  by_cases hs : tensorPairingDims tailDims s w = 0
  · have hchi : tailChi (tailDims := tailDims) s w = 1 := by
      unfold tailChi chi
      simp [hs]
    rw [hchi]
    simp [hs]
  · have hchi : tailChi (tailDims := tailDims) s w = -1 := by
      unfold tailChi chi
      split_ifs with hzero
      · exact (hs hzero).elim
      · rfl
    rw [hchi]
    let z : F2 := tensorPairingDims tailDims s w
    have hz : z ≠ 0 := by
      simpa [z] using hs
    have hleft : (if tensorPairingDims tailDims s w = 0 then (1 : ℝ) else 0) = 0 := by
      change (if z = 0 then (1 : ℝ) else 0) = 0
      simp [hz]
    rw [hleft]
    norm_num

lemma cayleyEigenvalue_tensorPairing_indicator_eq
    (ν : WT → NNReal) (hν : IsProbDist (G := WT) ν) (s : WT) :
    wavg (μ := ν) (fun w : WT => if tensorPairingDims tailDims s w = 0 then (1 : ℝ) else 0)
      =
    ((1 : ℝ) + tailEigenvalue (tailDims := tailDims) ν s) / 2 := by
  classical
  have hpoint :
      (fun w : WT => if tensorPairingDims tailDims s w = 0 then (1 : ℝ) else 0)
        =
      fun w : WT => ((1 : ℝ) + tailChi (tailDims := tailDims) s w) / 2 := by
    funext w
    exact dictatorIndicator_eq_half_one_add_chi (tailDims := tailDims) s w
  rw [hpoint]
  let sumOne : ℝ := (Finset.univ : Finset WT).sum fun u : WT => (ν u : ℝ) * (1 : ℝ)
  let sumChi : ℝ := (Finset.univ : Finset WT).sum fun u : WT => (ν u : ℝ) * tailChi (tailDims := tailDims) s u
  have hdiv :
      wavg (μ := ν) (fun w : WT => ((1 : ℝ) + tailChi (tailDims := tailDims) s w) / 2)
        =
      (sumOne + sumChi) / 2 := by
    unfold wavg
    have hsplit :
        ((Finset.univ : Finset WT).sum fun u : WT =>
            ((ν u : ℝ) * (1 : ℝ)) + ((ν u : ℝ) * tailChi (tailDims := tailDims) s u))
          =
        sumOne + sumChi := by
      simpa [sumOne, sumChi] using
        (Finset.sum_add_distrib
          (s := (Finset.univ : Finset WT))
          (f := fun u : WT => (ν u : ℝ) * (1 : ℝ))
          (g := fun u : WT => (ν u : ℝ) * tailChi (tailDims := tailDims) s u))
    calc
      (∑ w : WT, (ν w : ℝ) * (((1 : ℝ) + tailChi (tailDims := tailDims) s w) / 2))
          =
        ∑ w : WT,
          (1 / 2 : ℝ) *
            (((ν w : ℝ) * (1 : ℝ)) + ((ν w : ℝ) * tailChi (tailDims := tailDims) s w)) := by
          refine Finset.sum_congr rfl ?_
          intro w _hw
          ring
      _ =
        (1 / 2 : ℝ) *
          ((Finset.univ : Finset WT).sum fun u : WT =>
            ((ν u : ℝ) * (1 : ℝ)) + ((ν u : ℝ) * tailChi (tailDims := tailDims) s u)) := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset WT))
              (f := fun u : WT =>
                  ((ν u : ℝ) * (1 : ℝ)) + ((ν u : ℝ) * tailChi (tailDims := tailDims) s u))
              (a := (1 / 2 : ℝ))).symm
      _ =
        (1 / 2 : ℝ) * (sumOne + sumChi) := by
          rw [hsplit]
      _ =
        (sumOne + sumChi) / 2 := by
          ring
  have hmass : (Finset.univ : Finset WT).sum (fun u : WT => (ν u : ℝ)) = 1 := by
    simpa [IsProbDist] using hν
  have hprob : sumOne = 1 := by
    simp [sumOne, hmass]
  have heig :
      sumChi
        =
      tailEigenvalue (tailDims := tailDims) ν s := by
    simp [sumChi, tailEigenvalue, tailChi, cayleyEigenvalue, wavg]
  calc
    wavg (μ := ν) (fun w : WT => ((1 : ℝ) + tailChi (tailDims := tailDims) s w) / 2)
        =
      (sumOne + sumChi) / 2 := hdiv
    _ = ((1 : ℝ) + tailEigenvalue (tailDims := tailDims) ν s) / 2 := by
        rw [hprob, heig]

theorem eigenMix_eq_cayleyEigenvalueGT (μ : GT → NNReal) (r : GT) :
    eigenMix (n1 := n1) (tailDims := tailDims) (μ := μ) r
      =
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims) (μ := μ) r := by
  classical
  simp [eigenMix, BpairMix, cayleyEigenvalue, cayleyEigenvalueGT, chiGT, chi]

theorem cayleyEigenvalueGT_liftHead_dictator_eq
    (ν : WT → NNReal) (hν : IsProbDist (G := WT) ν)
    (α : V1T) (y : WT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := liftHead (n1 := n1) (tailDims := tailDims) ν)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    if α = 0 then 1 else ((1 : ℝ) + tailEigenvalue (tailDims := tailDims) ν y) / 2 := by
  classical
  rw [cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero]
  by_cases hα : α = 0
  · subst hα
    simp [contract_tensorHead, wavg_const_one, hν]
  · have hpoint :
      (fun w : WT =>
          if contract (n1 := n1) (tailDims := tailDims) w
              (tensorHead (n := n1) (dims := tailDims) α y) = 0
          then (1 : ℝ)
          else 0)
        =
      fun w : WT => if tensorPairingDims tailDims y w = 0 then (1 : ℝ) else 0 := by
      funext w
      rw [contract_tensorHead]
      have hsmul :=
        smul_eq_zero_iff_of_ne_zero (n1 := n1) (α := α) hα
          (tensorPairingDims tailDims y w)
      let c : F2 := tensorPairingDims tailDims y w
      have hsmul' : c • α = 0 ↔ c = 0 := by
        simpa [c] using hsmul
      change (if c • α = 0 then (1 : ℝ) else 0) = (if c = 0 then (1 : ℝ) else 0)
      simp [hsmul']
    rw [hpoint]
    simpa [hα, tensorPairingDims_apply] using
      (cayleyEigenvalue_tensorPairing_indicator_eq (tailDims := tailDims) (ν := ν) hν y)

theorem muPEigenvalueMix_dictator_eq (α : V1T) (y : WT) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    if α = 0 then 1 else ((1 : ℝ) + pureBias tailDims y) / 2 := by
  classical
  have hdist : IsProbDist (G := WT) (distRankOne (dims := tailDims)) :=
    isProbDist_distRankOne (dims := tailDims)
  calc
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
        =
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muP (n1 := n1) (tailDims := tailDims))
        (tensorHead (n := n1) (dims := tailDims) α y) := by
          simpa using
            (eigenMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
              (μ := muP (n1 := n1) (tailDims := tailDims))
              (r := tensorHead (n := n1) (dims := tailDims) α y))
    _ =
      if α = 0 then 1 else ((1 : ℝ) + tailEigenvalue (tailDims := tailDims)
        (distRankOne (dims := tailDims)) y) / 2 := by
          simpa [muP] using
            (cayleyEigenvalueGT_liftHead_dictator_eq (n1 := n1) (tailDims := tailDims)
              (ν := distRankOne (dims := tailDims)) hdist α y)
    _ = if α = 0 then 1 else ((1 : ℝ) + pureBias tailDims y) / 2 := by
          simp [tailEigenvalue, pureBias]

theorem muPEigenvalueMix_dictator_eq_of_ne_zero (hα : α ≠ 0) (y : WT) :
    muPEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    ((1 : ℝ) + pureBias tailDims y) / 2 := by
  simp [muPEigenvalueMix_dictator_eq (n1 := n1) (tailDims := tailDims) (α := α) (y := y), hα]

theorem muPEigenvalueMix_dictator_defect_of_ne_zero (hα : α ≠ 0) (y : WT) :
    1 -
      muPEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (1 - pureBias tailDims y) / 2 := by
  rw [muPEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hα (y := y)]
  ring

section Concat

variable {prefDims sufDims : List ℕ}

local notation "Pref" => Tensor prefDims
local notation "Suf" => Tensor sufDims
local notation "Tail" => Tensor (prefDims ++ sufDims)

local instance instAddCommGroupPref_DictEig : AddCommGroup Pref :=
  UniqueGames.instAddCommGroupTensor (dims := prefDims)
local instance instModulePref_DictEig : Module F2 Pref :=
  UniqueGames.instModuleTensor (dims := prefDims)
local instance instFintypePref_DictEig : Fintype Pref :=
  UniqueGames.instFintypeTensor (dims := prefDims)
local instance instDecidableEqPref_DictEig : DecidableEq Pref :=
  UniqueGames.instDecidableEqTensor (dims := prefDims)

local instance instAddCommGroupSuf_DictEig : AddCommGroup Suf :=
  UniqueGames.instAddCommGroupTensor (dims := sufDims)
local instance instModuleSuf_DictEig : Module F2 Suf :=
  UniqueGames.instModuleTensor (dims := sufDims)
local instance instFintypeSuf_DictEig : Fintype Suf :=
  UniqueGames.instFintypeTensor (dims := sufDims)
local instance instDecidableEqSuf_DictEig : DecidableEq Suf :=
  UniqueGames.instDecidableEqTensor (dims := sufDims)

local instance instAddCommGroupTail_DictEig : AddCommGroup Tail :=
  UniqueGames.instAddCommGroupTensor (dims := (prefDims ++ sufDims))
local instance instModuleTail_DictEig : Module F2 Tail :=
  UniqueGames.instModuleTensor (dims := (prefDims ++ sufDims))
local instance instFintypeTail_DictEig : Fintype Tail :=
  UniqueGames.instFintypeTensor (dims := (prefDims ++ sufDims))
local instance instDecidableEqTail_DictEig : DecidableEq Tail :=
  UniqueGames.instDecidableEqTensor (dims := (prefDims ++ sufDims))

lemma dictator_wavg_prodDist_eq_wavg_wavg
    (μ : Pref → NNReal) (ν : Suf → NNReal) (g : Pref × Suf → ℝ) :
    wavg (μ := prodDist (μ := μ) (ν := ν)) g
      =
    wavg (μ := μ) (fun p : Pref => wavg (μ := ν) (fun t : Suf => g (p, t))) := by
  classical
  unfold wavg prodDist
  calc
    (∑ x : Pref × Suf, ((μ x.1 * ν x.2 : NNReal) : ℝ) * g x)
        =
      ∑ p : Pref, ∑ t : Suf, (μ p : ℝ) * ((ν t : ℝ) * g (p, t)) := by
        simp [Fintype.sum_prod_type, mul_assoc, mul_comm]
    _ =
      ∑ p : Pref, (μ p : ℝ) * ∑ t : Suf, (ν t : ℝ) * g (p, t) := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset Suf))
            (f := fun t : Suf => (ν t : ℝ) * g (p, t))
            (a := (μ p : ℝ))).symm

lemma tensorPairingDims_castTensor_right {dims dims' : List ℕ} (h : dims = dims')
    (x : Tensor dims') (y : Tensor dims) :
    tensorPairingDims dims' x (castTensor h y) = tensorPairingDims dims (castTensor h.symm x) y := by
  cases h
  rfl

theorem tailEigenvalue_concat_pushforward_eq
    (hcat : prefDims ++ sufDims = tailDims)
    (μpref : Pref → NNReal) (μsuf : Suf → NNReal) (y : WT) :
    tailEigenvalue (tailDims := tailDims)
        (pushforward
          (μ := prodDist (μ := μpref) (ν := μsuf))
          (fun ps : Pref × Suf => castTensor hcat (tensorConcat prefDims sufDims ps.1 ps.2)))
        y
      =
    wavg (μ := μpref) (fun p : Pref =>
      @cayleyEigenvalue Suf
        (UniqueGames.instAddCommGroupTensor (dims := sufDims))
        (UniqueGames.instFintypeTensor (dims := sufDims))
        (UniqueGames.instModuleTensor (dims := sufDims))
        (tensorPairingDims sufDims)
        μsuf
        (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))) := by
  classical
  unfold tailEigenvalue cayleyEigenvalue
  rw [wavg_pushforward]
  rw [dictator_wavg_prodDist_eq_wavg_wavg (prefDims := prefDims) (sufDims := sufDims)]
  refine congrArg (fun f => wavg (μ := μpref) f) ?_
  funext p
  simp only [wavg]
  refine Finset.sum_congr rfl ?_
  intro t _ht
  have hpair :
      tensorPairingDims tailDims y (castTensor hcat (tensorConcat prefDims sufDims p t))
        =
      tensorPairingDims sufDims
        (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))
        t := by
    calc
      tensorPairingDims tailDims y (castTensor hcat (tensorConcat prefDims sufDims p t))
          =
        tensorPairingDims (prefDims ++ sufDims) (castTensor hcat.symm y) (tensorConcat prefDims sufDims p t) := by
            simpa using
              (tensorPairingDims_castTensor_right (h := hcat) (x := y)
                (y := tensorConcat prefDims sufDims p t))
      _ =
        tensorPairingDims sufDims
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))
          t := by
            simpa using
              (tensorPairingDims_tensorConcat_eq_tensorPairingDims_prefixContract
                (dims₁ := prefDims) (dims₂ := sufDims)
                (p := p) (s := castTensor hcat.symm y) (t := t))
  simp [chi, hpair]

end Concat

noncomputable def dictatorScoreCj (j : ℕ) (y : WT) : ℝ := by
  classical
  let k : ℕ := j - 1
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  let hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  exact
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
      (pureBias sufDims
        (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))) ^ 2)

theorem tailEigenvalue_tailDistC_eq_dictatorScoreCj (j : ℕ) (y : WT) :
    tailEigenvalue (tailDims := tailDims) (tailDistC (tailDims := tailDims) j) y
      =
    dictatorScoreCj (tailDims := tailDims) j y := by
  classical
  let k : ℕ := j - 1
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  let suffixSum : Tensor sufDims → NNReal :=
    conv (G := Tensor sufDims) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))
  let hcat : prefDims ++ sufDims = tailDims := by
    simp only [List.take_append_drop, prefDims, sufDims]
  calc
    tailEigenvalue (tailDims := tailDims) (tailDistC (tailDims := tailDims) j) y
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
        @cayleyEigenvalue (Tensor sufDims)
          (UniqueGames.instAddCommGroupTensor (dims := sufDims))
          (UniqueGames.instFintypeTensor (dims := sufDims))
          (UniqueGames.instModuleTensor (dims := sufDims))
          (tensorPairingDims sufDims)
          suffixSum
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))) := by
          exact
            tailEigenvalue_concat_pushforward_eq (tailDims := tailDims)
              (prefDims := prefDims) (sufDims := sufDims)
              (hcat := hcat)
              (μpref := distRankOne (dims := prefDims))
              (μsuf := suffixSum)
              (y := y)
    _ =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
        (pureBias sufDims
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))) ^ 2) := by
          refine congrArg (fun f => wavg (μ := distRankOne (dims := prefDims)) f) ?_
          funext p
          simpa [suffixSum, tailEigenvalue, pureBias, pow_two] using
            (@cayleyEigenvalue_conv (Tensor sufDims)
              (UniqueGames.instAddCommGroupTensor (dims := sufDims))
              (UniqueGames.instFintypeTensor (dims := sufDims))
              (UniqueGames.instModuleTensor (dims := sufDims))
              (tensorPairingDims sufDims)
              (distRankOne (dims := sufDims))
              (distRankOne (dims := sufDims))
              (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y)))
    _ = dictatorScoreCj (tailDims := tailDims) j y := by
        simp [dictatorScoreCj, k, prefDims, sufDims]

theorem muCjEigenvalueMix_dictator_eq (j : ℕ) (α : V1T) (y : WT) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    if α = 0 then 1 else ((1 : ℝ) + dictatorScoreCj (tailDims := tailDims) j y) / 2 := by
  classical
  have htail : IsProbDist (G := WT) (tailDistC (tailDims := tailDims) j) :=
    isProbDist_tailDistC (tailDims := tailDims) (j := j)
  calc
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j
        (tensorHead (n := n1) (dims := tailDims) α y)
        =
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muCj (n1 := n1) (tailDims := tailDims) j)
        (tensorHead (n := n1) (dims := tailDims) α y) := by
          simpa using
            (eigenMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
              (μ := muCj (n1 := n1) (tailDims := tailDims) j)
              (r := tensorHead (n := n1) (dims := tailDims) α y))
    _ =
      if α = 0 then 1 else ((1 : ℝ) + tailEigenvalue (tailDims := tailDims)
        (tailDistC (tailDims := tailDims) j) y) / 2 := by
          simpa [muCj] using
            (cayleyEigenvalueGT_liftHead_dictator_eq (n1 := n1) (tailDims := tailDims)
              (ν := tailDistC (tailDims := tailDims) j) htail α y)
    _ = if α = 0 then 1 else ((1 : ℝ) + dictatorScoreCj (tailDims := tailDims) j y) / 2 := by
          simp [tailEigenvalue_tailDistC_eq_dictatorScoreCj]

theorem muCjEigenvalueMix_dictator_eq_of_ne_zero (j : ℕ) (hα : α ≠ 0) (y : WT) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    ((1 : ℝ) + dictatorScoreCj (tailDims := tailDims) j y) / 2 := by
  simp [muCjEigenvalueMix_dictator_eq (n1 := n1) (tailDims := tailDims) (j := j) (α := α) (y := y), hα]

theorem muCjEigenvalueMix_dictator_defect_of_ne_zero (j : ℕ) (hα : α ≠ 0) (y : WT) :
    1 -
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (1 - dictatorScoreCj (tailDims := tailDims) j y) / 2 := by
  rw [muCjEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) (j := j) hα (y := y)]
  ring

noncomputable def dictatorScoreB (y : WT) : ℝ := by
  classical
  let k : ℕ := tailDims.length - 2
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  let hcat : prefDims ++ sufDims = tailDims := by
    simp only [List.take_append_drop, prefDims, sufDims]
  exact
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
      pureBias sufDims
        (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y)))

theorem tailEigenvalue_tailDistB_eq_dictatorScoreB (y : WT) :
    tailEigenvalue (tailDims := tailDims) (tailDistB (tailDims := tailDims)) y
      =
    dictatorScoreB (tailDims := tailDims) y := by
  classical
  let k : ℕ := tailDims.length - 2
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  let hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  calc
    tailEigenvalue (tailDims := tailDims) (tailDistB (tailDims := tailDims)) y
        =
      wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
        @cayleyEigenvalue (Tensor sufDims)
          (UniqueGames.instAddCommGroupTensor (dims := sufDims))
          (UniqueGames.instFintypeTensor (dims := sufDims))
          (UniqueGames.instModuleTensor (dims := sufDims))
          (tensorPairingDims sufDims)
          (distRankOne (dims := sufDims))
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm y))) := by
          exact
            tailEigenvalue_concat_pushforward_eq (tailDims := tailDims)
              (prefDims := prefDims) (sufDims := sufDims)
              (hcat := hcat)
              (μpref := distRankOne (dims := prefDims))
              (μsuf := distRankOne (dims := sufDims))
              (y := y)
    _ = dictatorScoreB (tailDims := tailDims) y := by
        simp [dictatorScoreB, k, prefDims, sufDims]

theorem muBEigenvalueMix_dictator_eq (α : V1T) (y : WT) :
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    if α = 0 then 1 else ((1 : ℝ) + dictatorScoreB (tailDims := tailDims) y) / 2 := by
  classical
  have htail : IsProbDist (G := WT) (tailDistB (tailDims := tailDims)) :=
    isProbDist_tailDistB (tailDims := tailDims)
  calc
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
        =
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muB (n1 := n1) (tailDims := tailDims))
        (tensorHead (n := n1) (dims := tailDims) α y) := by
          simpa using
            (eigenMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
              (μ := muB (n1 := n1) (tailDims := tailDims))
              (r := tensorHead (n := n1) (dims := tailDims) α y))
    _ =
      if α = 0 then 1 else ((1 : ℝ) + tailEigenvalue (tailDims := tailDims)
        (tailDistB (tailDims := tailDims)) y) / 2 := by
          simpa [muB] using
            (cayleyEigenvalueGT_liftHead_dictator_eq (n1 := n1) (tailDims := tailDims)
              (ν := tailDistB (tailDims := tailDims)) htail α y)
    _ = if α = 0 then 1 else ((1 : ℝ) + dictatorScoreB (tailDims := tailDims) y) / 2 := by
          simp [tailEigenvalue_tailDistB_eq_dictatorScoreB]

theorem muBEigenvalueMix_dictator_eq_of_ne_zero (hα : α ≠ 0) (y : WT) :
    muBEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    ((1 : ℝ) + dictatorScoreB (tailDims := tailDims) y) / 2 := by
  simp [muBEigenvalueMix_dictator_eq (n1 := n1) (tailDims := tailDims) (α := α) (y := y), hα]

theorem muBEigenvalueMix_dictator_defect_of_ne_zero (hα : α ≠ 0) (y : WT) :
    1 -
      muBEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (1 - dictatorScoreB (tailDims := tailDims) y) / 2 := by
  rw [muBEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hα (y := y)]
  ring

noncomputable def dictatorScoreSum (y : WT) : ℝ :=
  pureBias tailDims y
    +
  (Finset.range (d - 2)).sum (fun k => dictatorScoreCj (tailDims := tailDims) (k + 2) y)
    +
  dictatorScoreB (tailDims := tailDims) y

theorem muMixEigenvalueMix_dictator_eq_of_ne_zero (hd2 : 2 ≤ d) (hα : α ≠ 0) (y : WT) :
    muMixEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (1 : ℝ) / 2 + dictatorScoreSum (tailDims := tailDims) y / (2 * dR) := by
  classical
  have hEq :=
    muMixEigenvalueMix_eq_invD_mul_componentSum (n1 := n1) (tailDims := tailDims)
      (r := tensorHead (n := n1) (dims := tailDims) α y)
  have hInv : (((1 : NNReal) / d : NNReal) : ℝ) = (1 : ℝ) / d := by
    simp
  rw [hEq, hInv]
  have hP := muPEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hα (y := y)
  have hB := muBEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hα (y := y)
  have hC :
      (Finset.range (d - 2)).sum (fun k =>
          muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2)
            (tensorHead (n := n1) (dims := tailDims) α y))
        =
      (Finset.range (d - 2)).sum (fun k =>
          ((1 : ℝ) + dictatorScoreCj (tailDims := tailDims) (k + 2) y) / 2) := by
    refine Finset.sum_congr rfl ?_
    intro k _hk
    exact muCjEigenvalueMix_dictator_eq_of_ne_zero
      (n1 := n1) (tailDims := tailDims) (j := k + 2) hα (y := y)
  rw [hC]
  rw [hP, hB]
  simp_rw [div_eq_mul_inv]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp [dictatorScoreSum]
  have hlen1 : 1 ≤ tailDims.length := by
    omega
  have hsub : ((tailDims.length - 1 : ℕ) : ℝ) = dR - 2 := by
    have hcast : ((tailDims.length - 1 : ℕ) : ℝ) + 1 = (tailDims.length : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hlen1)
    have hsub1 : ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := by
      linarith
    calc
      ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := hsub1
      _ = dR - 2 := by
        have hdR : dR = (tailDims.length : ℝ) + 1 := by
          norm_num
        rw [hdR]
        ring
  rw [hsub]
  have hdRne : dR ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero tailDims.length
  field_simp [hdRne]
  have hdR : dR = (tailDims.length : ℝ) + 1 := by
    norm_num
  rw [hdR]
  have hsumHalf :
      2 * (∑ x ∈ Finset.range (tailDims.length - 1), dictatorScoreCj (tailDims := tailDims) (x + 2) y / 2)
        =
      ∑ x ∈ Finset.range (tailDims.length - 1), dictatorScoreCj (tailDims := tailDims) (x + 2) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    ring
  rw [hsumHalf]
  ring

theorem muMixEigenvalueMix_dictator_defect_of_ne_zero (hd2 : 2 ≤ d) (hα : α ≠ 0) (y : WT) :
    1 -
      muMixEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    ((1 - pureBias tailDims y)
      + (Finset.range (d - 2)).sum (fun k =>
          1 - dictatorScoreCj (tailDims := tailDims) (k + 2) y)
      + (1 - dictatorScoreB (tailDims := tailDims) y)) / (2 * dR) := by
  have hsum :
      (1 - pureBias tailDims y)
        + (Finset.range (d - 2)).sum (fun k =>
            1 - dictatorScoreCj (tailDims := tailDims) (k + 2) y)
        + (1 - dictatorScoreB (tailDims := tailDims) y)
        =
      dR - dictatorScoreSum (tailDims := tailDims) y := by
    rw [dictatorScoreSum, Finset.sum_sub_distrib]
    simp
    have hlen1 : 1 ≤ tailDims.length := by
      omega
    have hsub : ((tailDims.length - 1 : ℕ) : ℝ) = dR - 2 := by
      have hcast : ((tailDims.length - 1 : ℕ) : ℝ) + 1 = (tailDims.length : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hlen1)
      have hsub1 : ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := by
        linarith
      calc
        ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := hsub1
        _ = dR - 2 := by
          have hdR : dR = (tailDims.length : ℝ) + 1 := by
            norm_num
          rw [hdR]
          ring
    rw [hsub]
    have hdR : dR = (tailDims.length : ℝ) + 1 := by
      norm_num
    rw [hdR]
    ring_nf
  rw [muMixEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hd2 hα (y := y)]
  rw [hsum]
  have hdRne : dR ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero tailDims.length
  field_simp [hdRne]
  ring

noncomputable abbrev dictatorMuEigenvalueMix (r : GT) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := mu (n1 := n1) (tailDims := tailDims)) r

theorem dictatorMuEigenvalueMix_eq_half_one_add_muMixEigenvalueMix (r : GT) :
    dictatorMuEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      =
    ((1 : ℝ) / 2) *
      (1 + muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r) := by
  classical
  unfold dictatorMuEigenvalueMix muMixEigenvalueMix eigenMix mu BpairMix
  change
    @cayleyEigenvalue GT
        (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
        (tensorPairing n1 tailDims)
        (lazy (muMix (n1 := n1) (tailDims := tailDims))) r
      =
    (1 : ℝ) / 2 *
      (1 + @cayleyEigenvalue GT
        (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
        (tensorPairing n1 tailDims)
        (muMix (n1 := n1) (tailDims := tailDims)) r)
  exact
    @cayleyEigenvalue_lazy GT
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (tensorPairing n1 tailDims)
      (μ := muMix (n1 := n1) (tailDims := tailDims))
      r

theorem muEigenvalueMix_dictator_eq_of_ne_zero (hd2 : 2 ≤ d) (hα : α ≠ 0) (y : WT) :
    dictatorMuEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    (3 : ℝ) / 4 + dictatorScoreSum (tailDims := tailDims) y / (4 * dR) := by
  rw [dictatorMuEigenvalueMix_eq_half_one_add_muMixEigenvalueMix
    (n1 := n1) (tailDims := tailDims)
    (r := tensorHead (n := n1) (dims := tailDims) α y)]
  rw [muMixEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hd2 hα (y := y)]
  ring

theorem muEigenvalueMix_dictator_defect_of_ne_zero (hd2 : 2 ≤ d) (hα : α ≠ 0) (y : WT) :
    1 -
      dictatorMuEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α y)
      =
    ((1 - pureBias tailDims y)
      + (Finset.range (d - 2)).sum (fun k =>
          1 - dictatorScoreCj (tailDims := tailDims) (k + 2) y)
      + (1 - dictatorScoreB (tailDims := tailDims) y)) / (4 * dR) := by
  have hsum :
      (1 - pureBias tailDims y)
        + (Finset.range (d - 2)).sum (fun k =>
            1 - dictatorScoreCj (tailDims := tailDims) (k + 2) y)
        + (1 - dictatorScoreB (tailDims := tailDims) y)
        =
      dR - dictatorScoreSum (tailDims := tailDims) y := by
    rw [dictatorScoreSum, Finset.sum_sub_distrib]
    simp
    have hlen1 : 1 ≤ tailDims.length := by
      omega
    have hsub : ((tailDims.length - 1 : ℕ) : ℝ) = dR - 2 := by
      have hcast : ((tailDims.length - 1 : ℕ) : ℝ) + 1 = (tailDims.length : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hlen1)
      have hsub1 : ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := by
        linarith
      calc
        ((tailDims.length - 1 : ℕ) : ℝ) = (tailDims.length : ℝ) - 1 := hsub1
        _ = dR - 2 := by
          have hdR : dR = (tailDims.length : ℝ) + 1 := by
            norm_num
          rw [hdR]
          ring
    rw [hsub]
    have hdR : dR = (tailDims.length : ℝ) + 1 := by
      norm_num
    rw [hdR]
    ring_nf
  rw [muEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hd2 hα (y := y)]
  rw [hsum]
  have hdRne : dR ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero tailDims.length
  field_simp [hdRne]
  ring

-- The inactive RankOneAppend proof attempt is preserved in
-- docs/comment-cleanup/proposed-archives/DictatorEigenvalues-811-1041.txt.

end

end

end UniqueGames.ConstantRegime
