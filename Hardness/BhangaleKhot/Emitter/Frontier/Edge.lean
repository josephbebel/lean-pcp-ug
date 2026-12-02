import Hardness.BhangaleKhot.Emitter.Frontier.Class
import UniqueGames.DKKMS.Weighted.UnaryVectorWriter

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

open Classical

def frontierValidE (Pa : Params) (w : List Bool) (q : ℕ) : Bool :=
  frontierValidB Pa w (qB Pa q) &&
    (decide (qC Pa q < NA Pa) && (decide (bC Pa (qB Pa q) < NB Pa) &&
      (decide (goodA Pa (qC Pa q)) && decide (goodE Pa (bC Pa (qB Pa q)) (qC Pa q)))))

theorem frontierValidE_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierValidE Pa (w x) (q x)) enc encBool := by
  have hb := unary_div' hq (const (NA Pa))
  have hc := unary_mod' hq (const (NA Pa))
  have hd := unary_mod' hb (const (NB Pa))
  let test (c d : ℕ) := decide (goodA Pa c) && decide (goodE Pa d c)
  refine bool_and' (frontierValidB_computableInPolyTime Pa hw hb)
    (boundedCodeTest_computableInPolyTime (NA Pa) hc
      (test := fun c x => decide (bC Pa (qB Pa (q x)) < NB Pa) &&
        test c (bC Pa (qB Pa (q x)))) ?_)
  intro c _
  exact boundedCodeTest_computableInPolyTime (NB Pa) hd
    (test := fun d _ => test c d) fun d _ => const (test c d)

theorem frontierValidE_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ) :
    frontierValidE Pa I.encode q = validE Pa I q := by
  simp only [frontierValidE, validE, frontierValidB_encode]
  by_cases hA : goodA Pa (qC Pa q)
  · have hc := hA.1
    cases hB : validB Pa I (qB Pa q)
    · rfl
    · have hd : bC Pa (qB Pa q) < NB Pa := by
        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB
        exact hB.2.1
      simp [hc, hd, hA]
  · simp [hA]

def frontierMultE (Pa : Params) (w : List Bool) (q : ℕ) : ℕ :=
  if frontierValidE Pa w q then multLoc Pa (bR Pa (qB Pa q)) else 0

theorem frontierMultE_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierMultE Pa (w x) (q x)) enc encUnary := by
  have hr := unary_mod' (unary_div' (unary_div' hq (const (NA Pa))) (const (NB Pa)))
    (const (NR Pa))
  have hword := (bitsReplicate true).comp hr
  have hmult := boundedWordTable_computableInPolyTime encUnary (NR Pa) 0
    (fun bits => multLoc Pa bits.length) hword (fun x => by
      simp only [Function.comp_apply, List.length_replicate]
      exact Nat.le_of_lt (Nat.mod_lt _ (by unfold NR; positivity)))
  apply (ite (frontierValidE_computableInPolyTime Pa hw hq) hmult (const 0)).of_enc_eq
  intro x
  simp [frontierMultE, qB, bR]

theorem frontierMultE_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ) :
    frontierMultE Pa I.encode q = multE Pa I q := by
  rw [frontierMultE, multE, frontierValidE_encode]

def frontierLeftIdx (Pa : Params) (w : List Bool) (q : ℕ) : ℕ :=
  (if frontierValidE Pa w q then frontierClsA Pa w (qA Pa q) else 0) % max (frontierNumA Pa w) 1

def frontierRightIdx (Pa : Params) (w : List Bool) (q : ℕ) : ℕ :=
  (if frontierValidE Pa w q then frontierClsB Pa w (qB Pa q) else 0) % max (frontierNumB Pa w) 1

theorem frontierLeftIdx_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierLeftIdx Pa (w x) (q x)) enc encUnary := by
  have hb := unary_div' hq (const (NA Pa))
  have ht := unary_div' hb (const (NR Pa * NB Pa))
  have ha := unary_add' (unary_mul' ht (const (NA Pa))) (unary_mod' hq (const (NA Pa)))
  exact unary_mod' (ite (frontierValidE_computableInPolyTime Pa hw hq)
    (frontierClsA_computableInPolyTime Pa hw ha) (const 0))
    (unary_max.comp (((frontierNumA_computableInPolyTime Pa).comp hw).prod (const 1)))

theorem frontierRightIdx_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierRightIdx Pa (w x) (q x)) enc encUnary :=
  unary_mod' (ite (frontierValidE_computableInPolyTime Pa hw hq)
    (frontierClsB_computableInPolyTime Pa hw (unary_div' hq (const (NA Pa)))) (const 0))
    (unary_max.comp (((frontierNumB_computableInPolyTime Pa).comp hw).prod (const 1)))

theorem frontierLeftIdx_encode (Pa : Params) (I : BundledThreeLin)
    (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) (q : Fin (nE Pa I)) :
    frontierLeftIdx Pa I.encode q = (foldedCore Pa I h).leftIdx q := by
  simp only [frontierLeftIdx, frontierValidE_encode, frontierClsA_encode, frontierNumA_encode]
  rfl

theorem frontierRightIdx_encode (Pa : Params) (I : BundledThreeLin)
    (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) (q : Fin (nE Pa I)) :
    frontierRightIdx Pa I.encode q = (foldedCore Pa I h).rightIdx q := by
  simp only [frontierRightIdx, frontierValidE_encode, frontierClsB_encode, frontierNumB_encode]
  rfl

/-- The tuple indices of the left anchor, the edge, and the right anchor. -/
def frontierAccTuples (Pa : Params) (w : List Bool) (q : ℕ) : List ℕ :=
  [aT Pa (frontierRepA Pa w (qA Pa q)), bT Pa (qB Pa q),
    bT Pa (frontierRepB Pa w (qB Pa q))]

theorem frontierAccTuples_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierAccTuples Pa (w x) (q x))
      enc (encList encUnary) := by
  have hb := unary_div' hq (const (NA Pa))
  have ht := unary_div' hb (const (NR Pa * NB Pa))
  have ha := unary_add' (unary_mul' ht (const (NA Pa))) (unary_mod' hq (const (NA Pa)))
  have hleft := unary_div' (frontierRepA_computableInPolyTime Pa hw ha) (const (NA Pa))
  have hright := unary_div' (frontierRepB_computableInPolyTime Pa hw hb) (const (NR Pa * NB Pa))
  exact mapConst [fun x => aT Pa (frontierRepA Pa (w x) (qA Pa (q x))),
    fun x => bT Pa (qB Pa (q x)), fun x => bT Pa (frontierRepB Pa (w x) (qB Pa (q x)))]
    (f := fun x f => f x) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h | h | h
      · subst f; exact hleft
      · subst f; exact ht
      · subst f; exact hright)

theorem frontierAccTuples_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ) :
    frontierAccTuples Pa I.encode q =
      [aT Pa (ancA Pa I q), bT Pa (qB Pa q), bT Pa (ancB Pa I q)] := by
  simp only [frontierAccTuples, ancA, ancB, frontierRepA_encode, frontierRepB_encode]

theorem frontierAccPattern_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x =>
      frontierPattern Pa.k 3 (w x) (frontierAccTuples Pa (w x) (q x))) enc encBits := by
  have hb := unary_div' hq (const (NA Pa))
  have ht := unary_div' hb (const (NR Pa * NB Pa))
  have ha := unary_add' (unary_mul' ht (const (NA Pa))) (unary_mod' hq (const (NA Pa)))
  have hleft := unary_div' (frontierRepA_computableInPolyTime Pa hw ha) (const (NA Pa))
  have hright := unary_div' (frontierRepB_computableInPolyTime Pa hw hb) (const (NR Pa * NB Pa))
  apply listToBits.comp
  exact frontierPattern_computableInPolyTime Pa.k 3 hw
    [fun x => aT Pa (frontierRepA Pa (w x) (qA Pa (q x))),
      fun x => bT Pa (qB Pa (q x)), fun x => bT Pa (frontierRepB Pa (w x) (qB Pa (q x)))]
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h | h | h
      · subst f; exact hleft
      · subst f; exact ht
      · subst f; exact hright)

theorem frontierAccPattern_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ) :
    (fun i j => bitAt (frontierPattern Pa.k 3 I.encode (frontierAccTuples Pa I.encode q))
      (finProdFinEquiv (i, j))) = accPat Pa I q := by
  rw [frontierAccTuples_encode]
  funext i j
  exact frontierPattern_read_encode I Pa.k 3 _ i j

/-- Input to the fixed affine table. The pattern is followed by the two right-hand-side vectors. -/
def frontierAccContext (Pa : Params) (w : List Bool) (q : ℕ) : List Bool :=
  let ts := frontierAccTuples Pa w q
  wirePair (frontierPattern Pa.k 3 w ts)
    (wirePair (frontierRhsVec Pa.k w (ts.getD 0 0)) (frontierRhsVec Pa.k w (ts.getD 1 0)))

theorem frontierAccContext_length (Pa : Params) (w : List Bool) (q : ℕ) :
    (frontierAccContext Pa w q).length = 2 * (3 * Pa.k * 3) ^ 2 + 2 + (2 * Pa.k + 2 + Pa.k) := by
  simp [frontierAccContext, frontierPattern, frontierRhsVec, pow_two]

theorem frontierAccContext_computableInPolyTime {X : Type} {enc : X ↪ List Bool} (Pa : Params)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierAccContext Pa (w x) (q x)) enc encBits := by
  have hb := unary_div' hq (const (NA Pa))
  have ht := unary_div' hb (const (NR Pa * NB Pa))
  have ha := unary_add' (unary_mul' ht (const (NA Pa))) (unary_mod' hq (const (NA Pa)))
  have hleft := unary_div' (frontierRepA_computableInPolyTime Pa hw ha) (const (NA Pa))
  have hr₀ := listToBits.comp (frontierRhsVec_computableInPolyTime Pa.k hw hleft)
  have hr₁ := listToBits.comp (frontierRhsVec_computableInPolyTime Pa.k hw ht)
  exact wirePair_computableInPolyTime.comp ((frontierAccPattern_computableInPolyTime Pa hw hq).prod
    (wirePair_computableInPolyTime.comp (hr₀.prod hr₁)))

/-- Interpret a right-hand-side word as a vector over `F₂`. -/
def frontierRhsOf (k : ℕ) (bits : List Bool) : Fin k → Boolean.F2 :=
  fun j => if bitAt bits j then 1 else 0

theorem frontierRhsOf_frontierRhsVec (I : BundledThreeLin) (k t : ℕ) :
    frontierRhsOf k (frontierRhsVec k I.encode t) = rhsVec I k t := by
  funext j
  rw [frontierRhsOf, frontierRhsVec_encode, bitAt_ofFn]
  have h : ∀ a : Boolean.F2, (if decide (a = 1) then (1 : Boolean.F2) else 0) = a := by decide
  exact h _

/-- Evaluate the affine constraint using fixed anchor codes and label vectors. -/
def frontierAffineTest (Pa : Params) (a b : ℕ) (σ : Fin (Pa.e + 1) → Boolean.F2)
    (j : Fin Pa.e → Boolean.F2) (context : List Bool) : Bool :=
  let pattern := fun i j => bitAt (wirePairPrefix context) (finProdFinEquiv (i, j))
  let rhs := wirePairSuffix context
  decide (accM Pa pattern a b σ +
    accρ Pa pattern a b (frontierRhsOf Pa.k (wirePairPrefix rhs))
      (frontierRhsOf Pa.k (wirePairSuffix rhs)) = j)

theorem frontierAffineTest_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ)
    (σ : Fin (Pa.e + 1) → Boolean.F2) (j : Fin Pa.e → Boolean.F2) :
    frontierAffineTest Pa (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)) σ j
      (frontierAccContext Pa I.encode q) = decide (accFn Pa I q σ = j) := by
  simp only [frontierAffineTest, frontierAccContext, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair, frontierRhsOf_frontierRhsVec, frontierAccPattern_encode]
  rw [frontierAccTuples_encode]
  rfl

theorem frontierAffineTest_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) (a b : ℕ) (σ : Fin (Pa.e + 1) → Boolean.F2) (j : Fin Pa.e → Boolean.F2)
    {w : X → List Bool} {q : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => frontierAffineTest Pa a b σ j
      (frontierAccContext Pa (w x) (q x))) enc encBool :=
  boundedWordTable_computableInPolyTime encBool _ false (frontierAffineTest Pa a b σ j)
    (frontierAccContext_computableInPolyTime Pa hw hq) (fun x => (frontierAccContext_length Pa (w x) (q x)).le)

def frontierAccLabel {e : ℕ} (i : ℕ) : Fin e → Boolean.F2 :=
  if hi : i < 2 ^ e then lv ⟨i, hi⟩ else 0

/-- Read a single acceptance bit indexed by edge and the two label numbers. -/
def frontierEmitAcc (Pa : Params) (w : List Bool) (q σ j : ℕ) : Bool :=
  let a := aC Pa (frontierRepA Pa w (qA Pa q))
  let b := bC Pa (frontierRepB Pa w (qB Pa q))
  decide (a < NA Pa + 1) && (decide (b < NB Pa + 1) &&
    (decide (σ < 2 ^ (Pa.e + 1)) && (decide (j < 2 ^ Pa.e) &&
      frontierAffineTest Pa a b (frontierAccLabel σ) (frontierAccLabel j)
        (frontierAccContext Pa w q))))

theorem frontierEmitAcc_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (Pa : Params) {w : X → List Bool} {q σ j : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hq : ComputableInPolyTime q enc encUnary)
    (hσ : ComputableInPolyTime σ enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => frontierEmitAcc Pa (w x) (q x) (σ x) (j x)) enc encBool := by
  have hb := unary_div' hq (const (NA Pa))
  have ht := unary_div' hb (const (NR Pa * NB Pa))
  have ha := unary_add' (unary_mul' ht (const (NA Pa))) (unary_mod' hq (const (NA Pa)))
  let a x := aC Pa (frontierRepA Pa (w x) (qA Pa (q x)))
  let b x := bC Pa (frontierRepB Pa (w x) (qB Pa (q x)))
  have hca : ComputableInPolyTime a enc encUnary :=
    unary_mod' (frontierRepA_computableInPolyTime Pa hw ha) (const (NA Pa))
  have hcb : ComputableInPolyTime b enc encUnary :=
    unary_mod' (frontierRepB_computableInPolyTime Pa hw hb) (const (NB Pa))
  let test a b σ j x := frontierAffineTest Pa a b (frontierAccLabel σ) (frontierAccLabel j)
    (frontierAccContext Pa (w x) (q x))
  refine boundedCodeTest_computableInPolyTime _ hca
    (test := fun a x => decide (b x < NB Pa + 1) && (decide (σ x < 2 ^ (Pa.e + 1)) &&
      (decide (j x < 2 ^ Pa.e) && test a (b x) (σ x) (j x) x))) ?_
  intro a _
  refine boundedCodeTest_computableInPolyTime _ hcb
    (test := fun b x => decide (σ x < 2 ^ (Pa.e + 1)) &&
      (decide (j x < 2 ^ Pa.e) && test a b (σ x) (j x) x)) ?_
  intro b _
  refine boundedCodeTest_computableInPolyTime _ hσ
    (test := fun σ x => decide (j x < 2 ^ Pa.e) && test a b σ (j x) x) ?_
  intro σ _
  refine boundedCodeTest_computableInPolyTime _ hj (test := test a b σ) ?_
  intro j _
  exact frontierAffineTest_computableInPolyTime Pa a b (frontierAccLabel σ) (frontierAccLabel j) hw hq

theorem frontierEmitAcc_encode (Pa : Params) (I : BundledThreeLin) (q : ℕ)
    (σ : Fin (2 ^ (Pa.e + 1))) (j : Fin (2 ^ Pa.e)) :
    frontierEmitAcc Pa I.encode q σ.val j.val = decide (accFn Pa I q (lv σ) = lv j) := by
  have ha : aC Pa (ancA Pa I q) < NA Pa + 1 := by
    by_cases h : 0 < NA Pa
    · exact (Nat.mod_lt _ h).step
    · have hz : NA Pa = 0 := by omega
      simp [aC, ancA, repA, nAS, hz, ffind]
  have hb : bC Pa (ancB Pa I q) < NB Pa + 1 := by
    by_cases h : 0 < NB Pa
    · exact (Nat.mod_lt _ h).step
    · have hz : NB Pa = 0 := by omega
      simp [bC, ancB, repB, nBS, hz, ffind]
  simp only [frontierEmitAcc, frontierRepA_encode, frontierRepB_encode]
  change (decide (aC Pa (ancA Pa I q) < NA Pa + 1) && _) = _
  simp only [ha, show bC Pa (repB Pa I (qB Pa q)) < NB Pa + 1 from hb,
    σ.isLt, j.isLt, decide_true, Bool.true_and, frontierAccLabel, dite_eq_left]
  exact frontierAffineTest_encode Pa I q (lv σ) (lv j)

end

end Hardness.BhangaleKhot.Poly.FE
