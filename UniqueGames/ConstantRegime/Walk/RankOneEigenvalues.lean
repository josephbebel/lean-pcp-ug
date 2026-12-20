import UniqueGames.ConstantRegime.Walk.DictatorEigenvalues
import UniqueGames.ConstantRegime.Pinning.RankOne.DistLift

import Mathlib.Tactic

/-!
# UniqueGames.ConstantRegime.Walk.RankOneEigenvalues

Rank-one transport and dictator-eigenvalue lemmas for the pinning route.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section Helpers

variable {dims dims' : List ℕ}

def castVecList (h : dims = dims') : VecList dims → VecList dims' := by
  cases h
  exact id

@[simp] lemma castVecList_rfl (v : VecList dims) :
    castVecList rfl v = v := rfl

@[simp] lemma rankOne_castVecList (h : dims = dims') (v : VecList dims) :
    rankOne dims' (castVecList h v) = castTensor h (rankOne dims v) := by
  cases h
  rfl

def everyFactorNonzero : {dims : List ℕ} → VecList dims → Prop
  | [], _ => True
  | _ :: _dims, v => v.1 ≠ 0 ∧ everyFactorNonzero v.2

instance decidableEveryFactorNonzero {dims : List ℕ} (v : VecList dims) :
    Decidable (everyFactorNonzero v) := by
  induction dims with
  | nil =>
      exact isTrue trivial
  | cons n _dims ih =>
      cases v with
      | mk a rest =>
          dsimp [everyFactorNonzero]
          infer_instance

@[simp] lemma everyFactorNonzero_castVecList (h : dims = dims') (v : VecList dims) :
    everyFactorNonzero (castVecList h v) ↔ everyFactorNonzero v := by
  cases h
  rfl

def splitVecList :
    (dims₁ dims₂ : List ℕ) → VecList (dims₁ ++ dims₂) → VecList dims₁ × VecList dims₂
  | [], _, v => (PUnit.unit, v)
  | _ :: dims₁, dims₂, v =>
      ((v.1, (splitVecList dims₁ dims₂ v.2).1), (splitVecList dims₁ dims₂ v.2).2)

def appendVecList :
    (dims₁ dims₂ : List ℕ) → VecList dims₁ → VecList dims₂ → VecList (dims₁ ++ dims₂)
  | [], _, _, v₂ => v₂
  | _ :: dims₁, dims₂, v₁, v₂ => (v₁.1, appendVecList dims₁ dims₂ v₁.2 v₂)

@[simp] lemma splitVecList_appendVecList
    {dims₁ dims₂ : List ℕ} (v₁ : VecList dims₁) (v₂ : VecList dims₂) :
    splitVecList dims₁ dims₂ (appendVecList dims₁ dims₂ v₁ v₂) = (v₁, v₂) := by
  induction dims₁ with
  | nil =>
      cases v₁
      rfl
  | cons n dims₁ ih =>
      cases v₁ with
      | mk a rest =>
          simp [splitVecList, appendVecList, ih]

@[simp] lemma appendVecList_splitVecList
    {dims₁ dims₂ : List ℕ} (v : VecList (dims₁ ++ dims₂)) :
    appendVecList dims₁ dims₂ (splitVecList dims₁ dims₂ v).1 (splitVecList dims₁ dims₂ v).2 = v := by
  induction dims₁ with
  | nil =>
      rfl
  | cons n dims₁ ih =>
      cases v with
      | mk a rest =>
          simp [splitVecList, appendVecList, ih]

lemma everyFactorNonzero_appendVecList
    {dims₁ dims₂ : List ℕ} (v₁ : VecList dims₁) (v₂ : VecList dims₂) :
    everyFactorNonzero (appendVecList dims₁ dims₂ v₁ v₂) ↔
      everyFactorNonzero v₁ ∧ everyFactorNonzero v₂ := by
  induction dims₁ with
  | nil =>
      cases v₁
      simp [appendVecList, everyFactorNonzero]
  | cons n dims₁ ih =>
      cases v₁ with
      | mk a rest =>
          simp [appendVecList, everyFactorNonzero, ih, and_assoc]

lemma everyFactorNonzero_splitVecList
    {dims₁ dims₂ : List ℕ} {v : VecList (dims₁ ++ dims₂)} (hv : everyFactorNonzero v) :
    everyFactorNonzero (splitVecList dims₁ dims₂ v).1 ∧
      everyFactorNonzero (splitVecList dims₁ dims₂ v).2 := by
  have hv' :
      everyFactorNonzero
        (appendVecList dims₁ dims₂ (splitVecList dims₁ dims₂ v).1 (splitVecList dims₁ dims₂ v).2) := by
    simpa [appendVecList_splitVecList] using hv
  exact
    (everyFactorNonzero_appendVecList
      (v₁ := (splitVecList dims₁ dims₂ v).1)
      (v₂ := (splitVecList dims₁ dims₂ v).2)).1 hv'

lemma rankOne_append_eq_tensorConcat
    {dims₁ dims₂ : List ℕ} (v : VecList (dims₁ ++ dims₂)) :
    rankOne (dims₁ ++ dims₂) v
      =
    tensorConcat dims₁ dims₂
      (rankOne dims₁ (splitVecList dims₁ dims₂ v).1)
      (rankOne dims₂ (splitVecList dims₁ dims₂ v).2) := by
  induction dims₁ with
  | nil =>
      funext idx
      simp [splitVecList, rankOne, tensorConcat, splitIdx]
  | cons n dims₁ ih =>
      cases v with
      | mk a rest =>
          funext idx
          rcases idx with ⟨i, idx'⟩
          change a i * rankOne (dims₁ ++ dims₂) rest idx' =
            (a i * rankOne dims₁ (splitVecList dims₁ dims₂ rest).1 (splitIdx dims₁ dims₂ idx').1) *
              rankOne dims₂ (splitVecList dims₁ dims₂ rest).2 (splitIdx dims₁ dims₂ idx').2
          have hrest := congrArg (fun t : Tensor (dims₁ ++ dims₂) => t idx') (ih rest)
          simp [tensorConcat] at hrest
          rw [hrest]
          ring

lemma prefixContract_tensorConcat_eq_smul
    {dims₁ dims₂ : List ℕ} (p q : Tensor dims₁) (t : Tensor dims₂) :
    prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p (tensorConcat dims₁ dims₂ q t)
      =
    (tensorPairingDims dims₁ q p) • t := by
  ext idx₂
  calc
    prefixContract (dims₁ := dims₁) (dims₂ := dims₂) p (tensorConcat dims₁ dims₂ q t) idx₂
        =
      ∑ idx₁ : Idx dims₁, (p idx₁ * q idx₁) * t idx₂ := by
          simp [prefixContract, tensorConcat_appendIdx, mul_assoc]
    _ = (∑ idx₁ : Idx dims₁, p idx₁ * q idx₁) * t idx₂ := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset (Idx dims₁)))
              (f := fun idx₁ : Idx dims₁ => p idx₁ * q idx₁) (a := t idx₂)).symm
    _ = ((tensorPairingDims dims₁ q p) • t) idx₂ := by
          simp [tensorPairingDims_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem rankOne_eq_zero_of_not_everyFactorNonzero
    (dims : List ℕ) (v : VecList dims) (h : ¬ everyFactorNonzero v) :
    rankOne dims v = 0 := by
  induction dims with
  | nil =>
      cases (h trivial)
  | cons n dims ih =>
      cases v with
      | mk a rest =>
          by_cases ha : a = 0
          · ext idx
            rcases idx with ⟨i, idx'⟩
            change a i * rankOne dims rest idx' = 0
            simp [ha]
          · have hrest : ¬ everyFactorNonzero rest := by
              intro hrest
              exact h ⟨ha, hrest⟩
            have htail : rankOne dims rest = 0 := ih rest hrest
            ext idx
            rcases idx with ⟨i, idx'⟩
            change a i * rankOne dims rest idx' = 0
            simp [htail]

end Helpers

section RankOneBias

theorem pureBias_rankOne_nil :
    pureBias ([] : List ℕ) (rankOne [] PUnit.unit) = (-1 : ℝ) := by
  unfold pureBias cayleyEigenvalue distRankOne
  rw [wavg_pushforward]
  change wavg (μ := unifVecList (dims := ([] : List ℕ)))
    (fun t : VecList ([] : List ℕ) =>
      @chi (Tensor ([] : List ℕ))
        (UniqueGames.instAddCommGroupTensor (dims := ([] : List ℕ)))
        (UniqueGames.instModuleTensor (dims := ([] : List ℕ)))
        (tensorPairingDims ([] : List ℕ))
        (rankOne [] PUnit.unit)
        (rankOne [] t)) = -1
  have hmass :
      (∑ x : VecList ([] : List ℕ), ((unifVecList (dims := ([] : List ℕ)) x : NNReal) : ℝ)) = 1 := by
    simpa [IsProbDist] using (isProbDist_unifVecList (dims := ([] : List ℕ)))
  have hcard : ¬ (((Fintype.card (Idx ([] : List ℕ))) : F2) = 0) := by
    decide
  have hunif :
      ((unifVecList (dims := ([] : List ℕ)) PUnit.unit : NNReal) : ℝ) = 1 := by
    simpa using hmass
  simp [wavg, rankOne, chi, tensorPairingDims_apply, hunif, hcard]

theorem pureBias_zero_eq_one (dims : List ℕ) :
    pureBias dims (0 : Tensor dims) = 1 := by
  have hν : IsProbDist (G := Tensor dims) (distRankOne (dims := dims)) :=
    isProbDist_distRankOne (dims := dims)
  have h :=
    cayleyEigenvalue_tensorPairing_indicator_eq (tailDims := dims)
      (ν := distRankOne (dims := dims)) hν (0 : Tensor dims)
  have hleft :
      wavg (μ := distRankOne (dims := dims))
        (fun w : Tensor dims => if tensorPairingDims dims (0 : Tensor dims) w = 0 then (1 : ℝ) else 0) = 1 := by
    simpa [tensorPairingDims_apply] using
      (wavg_const_one (A := Tensor dims) (μ := distRankOne (dims := dims)) hν)
  have h1 :
      (1 : ℝ) = ((1 : ℝ) + tailEigenvalue (tailDims := dims) (distRankOne (dims := dims)) (0 : Tensor dims)) / 2 := by
    exact hleft.symm.trans h
  have htail :
      tailEigenvalue (tailDims := dims) (distRankOne (dims := dims)) (0 : Tensor dims) = 1 := by
    nlinarith [h1]
  simpa [pureBias, tailEigenvalue] using htail

theorem pureBias_smul_f2_eq (dims : List ℕ) (c : F2) (s : Tensor dims) :
    pureBias dims (c • s) = if c = 0 then 1 else pureBias dims s := by
  rcases zmod2_eq_zero_or_one c with hc | hc
  · simp [hc, pureBias_zero_eq_one]
  · simp [hc]

theorem pureBias_tensorHead_eq
    {n : ℕ} {tailDims : List ℕ} (a : Vec n) (y : Tensor tailDims) :
    pureBias (n :: tailDims) (tensorHead (n := n) (dims := tailDims) a y)
      =
    if a = 0 then 1 else ((1 : ℝ) + pureBias tailDims y) / 2 := by
  have hν : IsProbDist (G := Tensor tailDims) (distRankOne (dims := tailDims)) :=
    isProbDist_distRankOne (dims := tailDims)
  simpa [pureBias, tailEigenvalue, cayleyEigenvalueGT, cayleyEigenvalue, chi,
    distRankOne_cons_eq_liftHead] using
    (cayleyEigenvalueGT_liftHead_dictator_eq (n1 := n) (tailDims := tailDims)
      (ν := distRankOne (dims := tailDims)) hν a y)

theorem pureBias_rankOne_eq_of_nonzero
    (dims : List ℕ) (v : VecList dims) (hv : everyFactorNonzero v) :
    pureBias dims (rankOne dims v) = 1 - 2 / (2 : ℝ) ^ dims.length := by
  induction dims with
  | nil =>
      cases v
      norm_num
      exact pureBias_rankOne_nil
  | cons n dims ih =>
      cases v with
      | mk a rest =>
          rw [show rankOne (n :: dims) (a, rest) = tensorHead (n := n) (dims := dims) a (rankOne dims rest) by rfl]
          rw [pureBias_tensorHead_eq (a := a) (y := rankOne dims rest)]
          have ha : a ≠ 0 := hv.1
          have hrest : everyFactorNonzero rest := hv.2
          simp [ha]
          rw [ih rest hrest]
          have hpow : (2 : ℝ) ^ (dims.length + 1) = (2 : ℝ) ^ dims.length * 2 := by
            rw [pow_succ]
          field_simp [hpow]
          ring

theorem pureBias_rankOne_eq
    (dims : List ℕ) (v : VecList dims) :
    pureBias dims (rankOne dims v)
      =
    if everyFactorNonzero v then 1 - 2 / (2 : ℝ) ^ dims.length else 1 := by
  by_cases hv : everyFactorNonzero v
  · simp [hv, pureBias_rankOne_eq_of_nonzero]
  · rw [rankOne_eq_zero_of_not_everyFactorNonzero dims v hv]
    simp [hv, pureBias_zero_eq_one]

theorem pureBias_rankOne_eq_of_nonzero_factors
    (dims : List ℕ) (v : VecList dims) (hv : everyFactorNonzero v) :
    pureBias dims (rankOne dims v) = 1 - 2 / (2 : ℝ) ^ dims.length :=
  pureBias_rankOne_eq_of_nonzero dims v hv

end RankOneBias

section RankOneDictatorScores

variable {tailDims : List ℕ}

lemma wavg_affine
    {A : Type*} [Fintype A] [DecidableEq A] {μ : A → NNReal}
    (hμ : IsProbDist (G := A) μ) (a b : ℝ) (f : A → ℝ) :
    wavg (μ := μ) (fun x => a + b * f x) = a + b * wavg (μ := μ) f := by
  unfold wavg
  have hmass : (∑ x : A, (μ x : ℝ)) = 1 := by
    simpa [IsProbDist] using hμ
  have hconst :
      (∑ x : A, (μ x : ℝ) * a) = a := by
    calc
      (∑ x : A, (μ x : ℝ) * a) = (∑ x : A, (μ x : ℝ)) * a := by
        simpa using
          (Finset.sum_mul (s := (Finset.univ : Finset A))
            (f := fun x : A => (μ x : ℝ)) (a := a)).symm
      _ = a := by rw [hmass, one_mul]
  have hscale :
      (∑ x : A, (μ x : ℝ) * (b * f x)) = b * (∑ x : A, (μ x : ℝ) * f x) := by
    calc
      (∑ x : A, (μ x : ℝ) * (b * f x))
          =
        ∑ x : A, b * ((μ x : ℝ) * f x) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
      _ = b * (∑ x : A, (μ x : ℝ) * f x) := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset A))
              (f := fun x : A => (μ x : ℝ) * f x) (a := b)).symm
  calc
    (∑ x : A, (μ x : ℝ) * (a + b * f x))
        =
      (∑ x : A, (μ x : ℝ) * a) + ∑ x : A, (μ x : ℝ) * (b * f x) := by
          simp [mul_add, Finset.sum_add_distrib]
    _ = a + b * (∑ x : A, (μ x : ℝ) * f x) := by
          rw [hconst, hscale]

def pureRankOneBiasOfLength (m : ℕ) : ℝ :=
  1 - 2 / (2 : ℝ) ^ m

def nonzeroRankOneDictatorScoreCj (prefLen sufLen : ℕ) : ℝ :=
  pureRankOneBiasOfLength sufLen ^ 2
    + (1 - pureRankOneBiasOfLength sufLen ^ 2) * ((1 + pureRankOneBiasOfLength prefLen) / 2)

def nonzeroRankOneDictatorScoreB (prefLen sufLen : ℕ) : ℝ :=
  pureRankOneBiasOfLength sufLen
    + (1 - pureRankOneBiasOfLength sufLen) * ((1 + pureRankOneBiasOfLength prefLen) / 2)

theorem dictatorScoreCj_rankOne_eq_of_nonzero
    (j : ℕ) (v : VecList tailDims) (hv : everyFactorNonzero v) :
    dictatorScoreCj (tailDims := tailDims) j (rankOne tailDims v)
      =
    let prefDims : List ℕ := tailDims.take (j - 1)
    let sufDims : List ℕ := tailDims.drop (j - 1)
    nonzeroRankOneDictatorScoreCj prefDims.length sufDims.length := by
  classical
  let prefDims : List ℕ := tailDims.take (j - 1)
  let sufDims : List ℕ := tailDims.drop (j - 1)
  let hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  let v' : VecList (prefDims ++ sufDims) := castVecList hcat.symm v
  let vp : VecList prefDims := (splitVecList prefDims sufDims v').1
  let vs : VecList sufDims := (splitVecList prefDims sufDims v').2
  have hv' : everyFactorNonzero v' := by
    simpa [v'] using hv
  have hsplit :=
    everyFactorNonzero_splitVecList (dims₁ := prefDims) (dims₂ := sufDims) (v := v') hv'
  have hpref :
      pureBias prefDims (rankOne prefDims vp) = 1 - 2 / (2 : ℝ) ^ prefDims.length := by
    simpa [vp] using (pureBias_rankOne_eq_of_nonzero prefDims vp hsplit.1)
  have hsuf :
      pureBias sufDims (rankOne sufDims vs) = 1 - 2 / (2 : ℝ) ^ sufDims.length := by
    simpa [vs] using (pureBias_rankOne_eq_of_nonzero sufDims vs hsplit.2)
  have hlenPref : prefDims.length = min (j - 1) tailDims.length := by
    simp [prefDims]
  have hlenSuf : sufDims.length = tailDims.length - (j - 1) := by
    simp [sufDims]
  rw [dictatorScoreCj]
  have hprefix (p : Tensor prefDims) :
      prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (castTensor hcat.symm (rankOne tailDims v))
        =
      (tensorPairingDims prefDims (rankOne prefDims vp) p) • rankOne sufDims vs := by
    calc
      prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (castTensor hcat.symm (rankOne tailDims v))
          =
        prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (rankOne (prefDims ++ sufDims) v') := by
          simp [v', rankOne_castVecList]
      _ =
        prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (tensorConcat prefDims sufDims (rankOne prefDims vp) (rankOne sufDims vs)) := by
            rw [rankOne_append_eq_tensorConcat (dims₁ := prefDims) (dims₂ := sufDims) (v := v')]
      _ =
        (tensorPairingDims prefDims (rankOne prefDims vp) p) • rankOne sufDims vs := by
            simpa using
              (prefixContract_tensorConcat_eq_smul
                (dims₁ := prefDims) (dims₂ := sufDims)
                (p := p) (q := rankOne prefDims vp) (t := rankOne sufDims vs))
  have hpoint (p : Tensor prefDims) :
      pureBias sufDims
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm (rankOne tailDims v))) ^ 2
        =
      pureBias sufDims (rankOne sufDims vs) ^ 2
        + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
            (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0) := by
    rw [hprefix, pureBias_smul_f2_eq]
    by_cases hc : tensorPairingDims prefDims (rankOne prefDims vp) p = 0
    · simp [hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      ring
  have hind :
      wavg (μ := distRankOne (dims := prefDims))
        (fun p : Tensor prefDims =>
          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
        =
      ((1 : ℝ) + pureBias prefDims (rankOne prefDims vp)) / 2 := by
    change wavg (μ := distRankOne (dims := prefDims))
        (fun p : Tensor prefDims =>
          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
      =
        ((1 : ℝ) +
          @cayleyEigenvalue (Tensor prefDims)
            (UniqueGames.instAddCommGroupTensor (dims := prefDims))
            (UniqueGames.instFintypeTensor (dims := prefDims))
            (UniqueGames.instModuleTensor (dims := prefDims))
            (tensorPairingDims prefDims)
            (distRankOne (dims := prefDims)) (rankOne prefDims vp)) / 2
    exact
      cayleyEigenvalue_tensorPairing_indicator_eq (tailDims := prefDims)
        (ν := distRankOne (dims := prefDims))
        (isProbDist_distRankOne (dims := prefDims))
        (rankOne prefDims vp)
  have hpoint' :
      (fun p : Tensor prefDims =>
        pureBias sufDims
            (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm (rankOne tailDims v))) ^ 2)
        =
      (fun p : Tensor prefDims =>
        pureBias sufDims (rankOne sufDims vs) ^ 2
          + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
              (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)) := by
    funext p
    exact hpoint p
  dsimp only
  rw [hpoint']
  calc
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
      pureBias sufDims (rankOne sufDims vs) ^ 2
        + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
            (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0))
        =
      pureBias sufDims (rankOne sufDims vs) ^ 2
        + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
            ((1 + pureBias prefDims (rankOne prefDims vp)) / 2) := by
          calc
            wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
              pureBias sufDims (rankOne sufDims vs) ^ 2
                + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
                    (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0))
                =
              pureBias sufDims (rankOne sufDims vs) ^ 2
                + (1 - pureBias sufDims (rankOne sufDims vs) ^ 2) *
                    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
                      if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0) := by
                    exact
                      wavg_affine (hμ := isProbDist_distRankOne (dims := prefDims))
                        (a := pureBias sufDims (rankOne sufDims vs) ^ 2)
                        (b := 1 - pureBias sufDims (rankOne sufDims vs) ^ 2)
                        (f := fun p : Tensor prefDims =>
                          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
            _ = _ := by rw [hind]
    _ = let prefDims : List ℕ := tailDims.take (j - 1)
         let sufDims : List ℕ := tailDims.drop (j - 1)
         nonzeroRankOneDictatorScoreCj prefDims.length sufDims.length := by
          simp [nonzeroRankOneDictatorScoreCj, pureRankOneBiasOfLength, hpref, hsuf, hlenPref, hlenSuf]

theorem dictatorScoreB_rankOne_eq_of_nonzero
    (v : VecList tailDims) (hv : everyFactorNonzero v) :
    dictatorScoreB (tailDims := tailDims) (rankOne tailDims v)
      =
    let prefDims : List ℕ := tailDims.take (tailDims.length - 2)
    let sufDims : List ℕ := tailDims.drop (tailDims.length - 2)
    nonzeroRankOneDictatorScoreB prefDims.length sufDims.length := by
  classical
  let prefDims : List ℕ := tailDims.take (tailDims.length - 2)
  let sufDims : List ℕ := tailDims.drop (tailDims.length - 2)
  let hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  let v' : VecList (prefDims ++ sufDims) := castVecList hcat.symm v
  let vp : VecList prefDims := (splitVecList prefDims sufDims v').1
  let vs : VecList sufDims := (splitVecList prefDims sufDims v').2
  have hv' : everyFactorNonzero v' := by
    simpa [v'] using hv
  have hsplit :=
    everyFactorNonzero_splitVecList (dims₁ := prefDims) (dims₂ := sufDims) (v := v') hv'
  have hpref :
      pureBias prefDims (rankOne prefDims vp) = 1 - 2 / (2 : ℝ) ^ prefDims.length := by
    simpa [vp] using (pureBias_rankOne_eq_of_nonzero prefDims vp hsplit.1)
  have hsuf :
      pureBias sufDims (rankOne sufDims vs) = 1 - 2 / (2 : ℝ) ^ sufDims.length := by
    simpa [vs] using (pureBias_rankOne_eq_of_nonzero sufDims vs hsplit.2)
  have hlenPref : prefDims.length = tailDims.length - 2 := by
    simp [prefDims]
  have hlenSuf : sufDims.length = tailDims.length - (tailDims.length - 2) := by
    simp [sufDims]
  rw [dictatorScoreB]
  have hprefix (p : Tensor prefDims) :
      prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (castTensor hcat.symm (rankOne tailDims v))
        =
      (tensorPairingDims prefDims (rankOne prefDims vp) p) • rankOne sufDims vs := by
    calc
      prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (castTensor hcat.symm (rankOne tailDims v))
          =
        prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (rankOne (prefDims ++ sufDims) v') := by
          simp [v', rankOne_castVecList]
      _ =
        prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p
          (tensorConcat prefDims sufDims (rankOne prefDims vp) (rankOne sufDims vs)) := by
            rw [rankOne_append_eq_tensorConcat (dims₁ := prefDims) (dims₂ := sufDims) (v := v')]
      _ =
        (tensorPairingDims prefDims (rankOne prefDims vp) p) • rankOne sufDims vs := by
            simpa using
              (prefixContract_tensorConcat_eq_smul
                (dims₁ := prefDims) (dims₂ := sufDims)
                (p := p) (q := rankOne prefDims vp) (t := rankOne sufDims vs))
  have hpoint (p : Tensor prefDims) :
      pureBias sufDims
          (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm (rankOne tailDims v)))
        =
      pureBias sufDims (rankOne sufDims vs)
        + (1 - pureBias sufDims (rankOne sufDims vs)) *
            (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0) := by
    rw [hprefix, pureBias_smul_f2_eq]
    by_cases hc : tensorPairingDims prefDims (rankOne prefDims vp) p = 0
    · simp [hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      ring
  have hind :
      wavg (μ := distRankOne (dims := prefDims))
        (fun p : Tensor prefDims =>
          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
        =
      ((1 : ℝ) + pureBias prefDims (rankOne prefDims vp)) / 2 := by
    change wavg (μ := distRankOne (dims := prefDims))
        (fun p : Tensor prefDims =>
          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
      =
        ((1 : ℝ) +
          @cayleyEigenvalue (Tensor prefDims)
            (UniqueGames.instAddCommGroupTensor (dims := prefDims))
            (UniqueGames.instFintypeTensor (dims := prefDims))
            (UniqueGames.instModuleTensor (dims := prefDims))
            (tensorPairingDims prefDims)
            (distRankOne (dims := prefDims)) (rankOne prefDims vp)) / 2
    exact
      cayleyEigenvalue_tensorPairing_indicator_eq (tailDims := prefDims)
        (ν := distRankOne (dims := prefDims))
        (isProbDist_distRankOne (dims := prefDims))
        (rankOne prefDims vp)
  have hpoint' :
      (fun p : Tensor prefDims =>
        pureBias sufDims
            (prefixContract (dims₁ := prefDims) (dims₂ := sufDims) p (castTensor hcat.symm (rankOne tailDims v))))
        =
      (fun p : Tensor prefDims =>
        pureBias sufDims (rankOne sufDims vs)
          + (1 - pureBias sufDims (rankOne sufDims vs)) *
              (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)) := by
    funext p
    exact hpoint p
  dsimp only
  rw [hpoint']
  calc
    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
      pureBias sufDims (rankOne sufDims vs)
        + (1 - pureBias sufDims (rankOne sufDims vs)) *
            (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0))
        =
      pureBias sufDims (rankOne sufDims vs)
        + (1 - pureBias sufDims (rankOne sufDims vs)) *
            ((1 + pureBias prefDims (rankOne prefDims vp)) / 2) := by
          calc
            wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
              pureBias sufDims (rankOne sufDims vs)
                + (1 - pureBias sufDims (rankOne sufDims vs)) *
                    (if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0))
                =
              pureBias sufDims (rankOne sufDims vs)
                + (1 - pureBias sufDims (rankOne sufDims vs)) *
                    wavg (μ := distRankOne (dims := prefDims)) (fun p : Tensor prefDims =>
                      if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0) := by
                    exact
                      wavg_affine (hμ := isProbDist_distRankOne (dims := prefDims))
                        (a := pureBias sufDims (rankOne sufDims vs))
                        (b := 1 - pureBias sufDims (rankOne sufDims vs))
                        (f := fun p : Tensor prefDims =>
                          if tensorPairingDims prefDims (rankOne prefDims vp) p = 0 then (1 : ℝ) else 0)
            _ = _ := by rw [hind]
    _ = let prefDims : List ℕ := tailDims.take (tailDims.length - 2)
         let sufDims : List ℕ := tailDims.drop (tailDims.length - 2)
         nonzeroRankOneDictatorScoreB prefDims.length sufDims.length := by
          simp [nonzeroRankOneDictatorScoreB, pureRankOneBiasOfLength, hpref, hsuf, hlenPref, hlenSuf]

end RankOneDictatorScores

section RankOneMix

variable {n1 : ℕ} {tailDims : List ℕ}

def nonzeroRankOneDictatorScoreSum (tailDims : List ℕ) : ℝ :=
  pureRankOneBiasOfLength tailDims.length
    +
  (Finset.range ((tailDims.length + 1) - 2)).sum (fun k =>
    nonzeroRankOneDictatorScoreCj
      ((tailDims.take (k + 1)).length)
      ((tailDims.drop (k + 1)).length))
    +
  nonzeroRankOneDictatorScoreB
    ((tailDims.take (tailDims.length - 2)).length)
    ((tailDims.drop (tailDims.length - 2)).length)

theorem dictatorScoreSum_rankOne_eq_of_nonzero
    (v : VecList tailDims) (hv : everyFactorNonzero v) :
    dictatorScoreSum (tailDims := tailDims) (rankOne tailDims v)
      =
    nonzeroRankOneDictatorScoreSum tailDims := by
  unfold dictatorScoreSum nonzeroRankOneDictatorScoreSum
  rw [pureBias_rankOne_eq_of_nonzero tailDims v hv]
  have hC :
      (Finset.range ((tailDims.length + 1) - 2)).sum (fun k =>
          dictatorScoreCj (tailDims := tailDims) (k + 2) (rankOne tailDims v))
        =
      (Finset.range ((tailDims.length + 1) - 2)).sum (fun k =>
          nonzeroRankOneDictatorScoreCj
            ((tailDims.take (k + 1)).length)
            ((tailDims.drop (k + 1)).length)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    simpa using
      (dictatorScoreCj_rankOne_eq_of_nonzero (tailDims := tailDims) (j := k + 2) (v := v) hv)
  rw [hC]
  rw [dictatorScoreB_rankOne_eq_of_nonzero (tailDims := tailDims) (v := v) hv]
  simp [pureRankOneBiasOfLength]

theorem muMixEigenvalueMix_dictator_rankOne_eq_of_nonzero
    (hd2 : 2 ≤ tailDims.length + 1) {α : Vec n1} (hα : α ≠ 0)
    (v : VecList tailDims) (hv : everyFactorNonzero v) :
    muMixEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α (rankOne tailDims v))
      =
    (1 : ℝ) / 2 + nonzeroRankOneDictatorScoreSum tailDims / (2 * ((tailDims.length + 1 : ℕ) : ℝ)) := by
  rw [muMixEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hd2 hα
    (y := rankOne tailDims v)]
  rw [dictatorScoreSum_rankOne_eq_of_nonzero (tailDims := tailDims) (v := v) hv]

theorem muEigenvalueMix_dictator_rankOne_eq_of_nonzero
    (hd2 : 2 ≤ tailDims.length + 1) {α : Vec n1} (hα : α ≠ 0)
    (v : VecList tailDims) (hv : everyFactorNonzero v) :
    dictatorMuEigenvalueMix (n1 := n1) (tailDims := tailDims)
        (tensorHead (n := n1) (dims := tailDims) α (rankOne tailDims v))
      =
    (3 : ℝ) / 4 + nonzeroRankOneDictatorScoreSum tailDims / (4 * ((tailDims.length + 1 : ℕ) : ℝ)) := by
  rw [muEigenvalueMix_dictator_eq_of_ne_zero (n1 := n1) (tailDims := tailDims) hd2 hα
    (y := rankOne tailDims v)]
  rw [dictatorScoreSum_rankOne_eq_of_nonzero (tailDims := tailDims) (v := v) hv]

end RankOneMix

end

end UniqueGames.ConstantRegime
