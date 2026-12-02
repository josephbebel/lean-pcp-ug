import Slice.LowDegreeTest.Matching.Polynomial
import Slice.YoungBasis.Basic
import Mathlib.Data.Fin.Rev

/-!
# Reversed coordinates, suffix ballot supports and matchings

Reversing the coordinates of `Fin N` turns the suffix ballot condition on supports into the
ballot condition of `Slice.YoungBasis`. For a support `T` with the suffix ballot property there
is a perfect matching in which every element of `T` is the left endpoint of its own edge
(`exists_perfectMatching_of_suffixBallot`). The file also compares the paper's colex and graded
lex orders on supports and computes the leading coefficients of the matching substitution.
-/

namespace Slice.LowDegreeTest

open Gaussian
open Slice.YoungBasis
-- `GroupPolynomial.coeff` compares `Finset ι` for a general `ι`, and several statements below
-- branch on `def`-wrapped predicates; both need decidability that instance resolution cannot
-- supply.  `open scoped Classical` supplies `Classical.propDecidable` at *low* priority (real
-- instances still win) and, being an `open`, it does not escape this file.
open scoped Classical

/-- The image of `S` under the coordinate reversal `i ↦ N - 1 - i` of `Fin N`. -/
noncomputable def reverseFinset {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N) :=
  S.map Fin.revPerm.toEmbedding

@[simp] lemma mem_reverseFinset {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    i ∈ reverseFinset S ↔ i.rev ∈ S := by
  simp [reverseFinset]

lemma card_reverseFinset {N : ℕ} (S : Finset (Fin N)) :
    (reverseFinset S).card = S.card := by
  simp [reverseFinset]

lemma reverseFinset_compl {N : ℕ} (S : Finset (Fin N)) :
    reverseFinset Sᶜ = (reverseFinset S)ᶜ := by
  ext i
  simp [reverseFinset]

/-- The suffix ballot condition on `T`: every suffix of `Fin N` of length `k` contains at most
`k / 2` elements of `T`. It is stated as `ballotCondition` of the reversed set. -/
def suffixBallotCondition {N : ℕ} (T : Finset (Fin N)) : Prop :=
  ballotCondition (reverseFinset T)

/-- A partial matching that pairs the `i`-th smallest element of `T` with a distinct partner
`right i` outside `T`, larger than it. -/
structure OrderedPartialMatching (N : ℕ) (T : Finset (Fin N)) where
  right : Fin T.card → Fin N
  right_mem_compl : ∀ i, right i ∈ Tᶜ
  right_injective : Function.Injective right
  ordered : ∀ i, T.orderEmbOfFin rfl i < right i

lemma reverseFinset_orderEmbOfFin {N k : ℕ} (S : Finset (Fin N))
    (hS : S.card = k) (hR : (reverseFinset S).card = k) (i : Fin k) :
    (reverseFinset S).orderEmbOfFin hR i =
      (S.orderEmbOfFin hS (Fin.rev i)).rev := by
  let e : Fin k ↪o Fin N :=
    { toFun := fun j => (S.orderEmbOfFin hS (Fin.rev j)).rev
      inj' := by
        intro a b hab
        apply Fin.rev_injective
        apply (S.orderEmbOfFin hS).injective
        exact Fin.rev_injective hab
      map_rel_iff' := by
        intro a b
        change
          Fin.rev (S.orderEmbOfFin hS (Fin.rev a)) ≤
              (Fin.rev (S.orderEmbOfFin hS (Fin.rev b))) ↔ a ≤ b
        rw [Fin.rev_le_rev, (S.orderEmbOfFin hS).le_iff_le, Fin.rev_le_rev] }
  have he : ∀ j : Fin k, e j ∈ reverseFinset S := by
    intro j
    rw [mem_reverseFinset]
    change Fin.rev ((S.orderEmbOfFin hS (Fin.rev j)).rev) ∈ S
    rw [Fin.rev_rev]
    exact Finset.orderEmbOfFin_mem (s := S) (h := hS) (Fin.rev j)
  have huniq := Finset.orderEmbOfFin_unique' (s := reverseFinset S)
    (k := k) hR he
  have huniq_i := congrArg (fun f : Fin k ↪o Fin N => f i) huniq.symm
  change (reverseFinset S).orderEmbOfFin hR i =
    (S.orderEmbOfFin hS (Fin.rev i)).rev at huniq_i
  exact huniq_i

/-- The ordered partial matching for `T` read off from a set `A` lying componentwise below the
reversal of `T`: the partners of `T` are the elements of the reversal of `A`. -/
noncomputable def orderedPartialMatching_of_componentwise_reverse {N : ℕ}
    (T A : Finset (Fin N))
    (hcomp : ComponentwiseLT A (reverseFinset T)) :
    OrderedPartialMatching N T := by
  classical
  unfold ComponentwiseLT at hcomp
  let hAB : A.card = (reverseFinset T).card := Classical.choose hcomp
  have hrest : Disjoint A (reverseFinset T) ∧
      ∀ i : Fin A.card, sortedEltLT A (reverseFinset T) hAB i = true :=
    Classical.choose_spec hcomp
  have hdisj : Disjoint A (reverseFinset T) := hrest.1
  have hsorted : ∀ i : Fin A.card,
      sortedEltLT A (reverseFinset T) hAB i = true := hrest.2
  have hBT : (reverseFinset T).card = T.card := card_reverseFinset T
  have hAT : A.card = T.card := hAB.trans hBT
  have hRA : (reverseFinset A).card = T.card :=
    (card_reverseFinset A).trans hAT
  let right : Fin T.card → Fin N :=
    (reverseFinset A).orderEmbOfFin hRA
  refine
    { right := right
      right_mem_compl := ?_
      right_injective := (reverseFinset A).orderEmbOfFin hRA |>.injective
      ordered := ?_ }
  · intro i
    apply Finset.mem_compl.mpr
    intro hi
    have hiA : (right i).rev ∈ A := by
      apply (mem_reverseFinset A (right i)).mp
      exact Finset.orderEmbOfFin_mem (s := reverseFinset A)
        (h := hRA) i
    have hiT : (right i).rev ∈ reverseFinset T := by
      apply (mem_reverseFinset T (right i).rev).mpr
      simpa using hi
    exact (Finset.disjoint_left.mp hdisj) hiA hiT
  · intro i
    let hj : Fin A.card := Fin.cast hAT.symm (Fin.rev i)
    have hltAB :
        A.orderEmbOfFin rfl hj <
          (reverseFinset T).orderEmbOfFin hAB.symm hj := by
      simpa [sortedEltLT, Finset.orderEmbOfFin_apply, Fin.getElem_fin] using
        hsorted hj
    have hrevT := reverseFinset_orderEmbOfFin T rfl hBT (Fin.rev i)
    have hBlt :
        A.orderEmbOfFin hAT (Fin.rev i) <
          (T.orderEmbOfFin rfl i).rev := by
      have hltAB' :
          A.orderEmbOfFin hAT (Fin.rev i) <
            (reverseFinset T).orderEmbOfFin hBT (Fin.rev i) := by
        have hAeq :
            A.orderEmbOfFin rfl hj = A.orderEmbOfFin hAT (Fin.rev i) := by
          exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
            (s := A) (i := hj) (j := Fin.rev i) (h := rfl) (h' := hAT)).2
            (by simp [hj])
        have hBeq :
            (reverseFinset T).orderEmbOfFin hAB.symm hj =
              (reverseFinset T).orderEmbOfFin hBT (Fin.rev i) := by
          exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
            (s := reverseFinset T) (i := hj) (j := Fin.rev i)
            (h := hAB.symm) (h' := hBT)).2 (by simp [hj])
        rw [← hAeq, ← hBeq]
        exact hltAB
      rw [hrevT] at hltAB'
      simpa using hltAB'
    change T.orderEmbOfFin rfl i < (reverseFinset A).orderEmbOfFin hRA i
    rw [reverseFinset_orderEmbOfFin A hAT hRA i]
    exact Fin.lt_rev_iff.mp hBlt

/-- A set `T` with the suffix ballot property has an ordered partial matching into its
complement. -/
lemma exists_orderedPartialMatching_of_suffixBallot {N : ℕ}
    (T : Finset (Fin N)) (hT : suffixBallotCondition T) :
    Nonempty (OrderedPartialMatching N T) := by
  classical
  obtain ⟨A, hA⟩ :=
    exists_mem_belowSets_of_ballotCondition (n := N) (reverseFinset T) hT
  have hcomp : ComponentwiseLT A (reverseFinset T) :=
    (mem_belowSets_iff (n := N) A (reverseFinset T)).mp hA
  exact ⟨orderedPartialMatching_of_componentwise_reverse T A hcomp⟩

/-- The even position `2 i` of `Fin (2 * k)`. -/
def evenIndex {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * (i : ℕ), by omega⟩

/-- The odd position `2 i + 1` of `Fin (2 * k)`. -/
def oddIndex {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * (i : ℕ) + 1, by omega⟩

lemma evenIndex_lt_oddIndex {k : ℕ} (i : Fin k) :
    evenIndex i < oddIndex i := by
  simp [evenIndex, oddIndex]

lemma evenIndex_injective {k : ℕ} :
    Function.Injective (@evenIndex k) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp [evenIndex] at hval
  omega

lemma oddIndex_injective {k : ℕ} :
    Function.Injective (@oddIndex k) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp [oddIndex] at hval
  omega

lemma evenIndex_ne_oddIndex {k : ℕ} (i j : Fin k) :
    evenIndex i ≠ oddIndex j := by
  intro hij
  have hval := congrArg Fin.val hij
  simp [evenIndex, oddIndex] at hval
  omega

lemma oddIndex_ne_evenIndex {k : ℕ} (i j : Fin k) :
    oddIndex i ≠ evenIndex j := by
  intro hij
  exact evenIndex_ne_oddIndex j i hij.symm

lemma injective_sum_elim_of_cross_ne {α β γ : Type*}
    {f : α → γ} {g : β → γ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hcross : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g) := by
  intro a b hab
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          exact congrArg Sum.inl (hf (by simpa using hab))
      | inr b =>
          exact (hcross a b (by simpa using hab)).elim
  | inr a =>
      cases b with
      | inl b =>
          have hba : g a = f b := by simpa using hab
          exact (hcross b a hba.symm).elim
      | inr b =>
          exact congrArg Sum.inr (hg (by simpa using hab))

/-- A set `T ⊆ Fin (2 * N)` with the suffix ballot property is contained in the left endpoints of
some perfect matching `M`: there is an injective `firstIndex` such that the `i`-th smallest element
of `T` is the left endpoint of edge `firstIndex i`. -/
lemma exists_perfectMatching_of_suffixBallot {N : ℕ}
    (T : Finset (Fin (2 * N))) (hT : suffixBallotCondition T) :
    ∃ M : PerfectMatching N, ∃ firstIndex : Fin T.card → Fin N,
      Function.Injective firstIndex ∧
        ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i := by
  classical
  have htwo : 2 * T.card ≤ 2 * N := by
    have hballot : ballotCondition (n := 2 * N) (reverseFinset T) := hT
    have h := two_mul_card_le_of_ballotCondition (n := 2 * N)
      (B := reverseFinset T) hballot
    simpa [card_reverseFinset] using h
  have hcard_le : T.card ≤ N := by omega
  let p : OrderedPartialMatching (2 * N) T :=
    Classical.choice (exists_orderedPartialMatching_of_suffixBallot T hT)
  let rightRange : Finset (Fin (2 * N)) := Finset.univ.image p.right
  have hp_injective : Function.Injective p.right := p.right_injective
  have hrightRange_card : rightRange.card = T.card := by
    dsimp [rightRange]
    rw [Finset.card_image_of_injective _ hp_injective]
    simp
  have hdisj : Disjoint T rightRange := by
    rw [Finset.disjoint_left]
    intro v hvT hvR
    rcases Finset.mem_image.mp hvR with ⟨i, -, rfl⟩
    exact Finset.mem_compl.mp (p.right_mem_compl i) hvT
  let R : Finset (Fin (2 * N)) := (T ∪ rightRange)ᶜ
  have hunion_card : (T ∪ rightRange).card = 2 * T.card := by
    rw [Finset.card_union_of_disjoint hdisj, hrightRange_card]
    omega
  let k : ℕ := N - T.card
  have hsum : T.card + k = N := by
    dsimp [k]
    omega
  have hRcard : R.card = 2 * k := by
    change ((T ∪ rightRange)ᶜ).card = 2 * k
    rw [Finset.card_compl, hunion_card]
    simp only [Fintype.card_fin]
    dsimp [k]
    omega
  let residualLeft : Fin k → Fin (2 * N) := fun i =>
    R.orderEmbOfFin hRcard (evenIndex i)
  let residualRight : Fin k → Fin (2 * N) := fun i =>
    R.orderEmbOfFin hRcard (oddIndex i)
  have residualLeft_mem : ∀ i, residualLeft i ∈ R := by
    intro i
    exact Finset.orderEmbOfFin_mem (s := R) (h := hRcard) (evenIndex i)
  have residualRight_mem : ∀ i, residualRight i ∈ R := by
    intro i
    exact Finset.orderEmbOfFin_mem (s := R) (h := hRcard) (oddIndex i)
  have residual_lt : ∀ i, residualLeft i < residualRight i := by
    intro i
    exact (R.orderEmbOfFin hRcard).strictMono (evenIndex_lt_oddIndex i)
  have residual_injective : Function.Injective (Sum.elim residualLeft residualRight) := by
    apply injective_sum_elim_of_cross_ne
    · exact (R.orderEmbOfFin hRcard).injective.comp evenIndex_injective
    · exact (R.orderEmbOfFin hRcard).injective.comp oddIndex_injective
    · intro i j hij
      exact evenIndex_ne_oddIndex i j ((R.orderEmbOfFin hRcard).injective hij)
  have hR_not_union : ∀ v, v ∈ R → v ∉ T ∪ rightRange := by
    intro v hv
    exact Finset.mem_compl.mp (by simpa [R] using hv)
  have hR_not_T : ∀ v, v ∈ R → v ∉ T := by
    intro v hv hvT
    exact hR_not_union v hv (Finset.mem_union_left _ hvT)
  have hR_not_rightRange : ∀ v, v ∈ R → v ∉ rightRange := by
    intro v hv hvR
    exact hR_not_union v hv (Finset.mem_union_right _ hvR)
  let baseLeft : Fin T.card → Fin (2 * N) := T.orderEmbOfFin rfl
  let baseRight : Fin T.card → Fin (2 * N) := p.right
  have baseLeft_mem : ∀ i, baseLeft i ∈ T := by
    intro i
    exact Finset.orderEmbOfFin_mem (s := T) (h := rfl) i
  have baseRight_mem : ∀ i, baseRight i ∈ rightRange := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have baseLeft_injective : Function.Injective baseLeft := by
    exact (T.orderEmbOfFin rfl).injective
  have baseRight_injective : Function.Injective baseRight := p.right_injective
  let leftBlock : Fin T.card ⊕ Fin k → Fin (2 * N) :=
    Sum.elim baseLeft residualLeft
  let rightBlock : Fin T.card ⊕ Fin k → Fin (2 * N) :=
    Sum.elim baseRight residualRight
  have leftBlock_injective : Function.Injective leftBlock := by
    apply injective_sum_elim_of_cross_ne baseLeft_injective
      ((R.orderEmbOfFin hRcard).injective.comp evenIndex_injective)
    intro i j hij
    have hij' : baseLeft i = residualLeft j := by simpa [residualLeft] using hij
    have hmem : residualLeft j ∈ T := by
      rw [← hij']
      exact baseLeft_mem i
    exact hR_not_T (residualLeft j) (residualLeft_mem j)
      hmem |>.elim
  have rightBlock_injective : Function.Injective rightBlock := by
    apply injective_sum_elim_of_cross_ne baseRight_injective
      ((R.orderEmbOfFin hRcard).injective.comp oddIndex_injective)
    intro i j hij
    have hij' : baseRight i = residualRight j := by simpa [residualRight] using hij
    have hmem : residualRight j ∈ rightRange := by
      rw [← hij']
      exact baseRight_mem i
    exact hR_not_rightRange (residualRight j) (residualRight_mem j)
      hmem |>.elim
  have block_cross_ne : ∀ a b, leftBlock a ≠ rightBlock b := by
    intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl j =>
            have hEq : baseLeft i = baseRight j := by
              simpa [leftBlock, rightBlock] using hab
            have hright : baseLeft i ∈ rightRange := by
              rw [hEq]
              exact baseRight_mem j
            exact (Finset.disjoint_left.mp hdisj (baseLeft_mem i) hright).elim
        | inr j =>
            have hEq : baseLeft i = residualRight j := by
              simpa [leftBlock, rightBlock] using hab
            have hmem : residualRight j ∈ T := by
              rw [← hEq]
              exact baseLeft_mem i
            exact (hR_not_T (residualRight j) (residualRight_mem j)
              hmem).elim
    | inr i =>
        cases b with
        | inl j =>
            have hEq : residualLeft i = baseRight j := by
              simpa [leftBlock, rightBlock] using hab
            have hmem : residualLeft i ∈ rightRange := by
              rw [hEq]
              exact baseRight_mem j
            exact (hR_not_rightRange (residualLeft i) (residualLeft_mem i)
              hmem).elim
        | inr j =>
            exact (evenIndex_ne_oddIndex i j
              ((R.orderEmbOfFin hRcard).injective hab)).elim
  have block_injective : Function.Injective (Sum.elim leftBlock rightBlock) :=
    injective_sum_elim_of_cross_ne leftBlock_injective rightBlock_injective block_cross_ne
  let split : Fin N → Fin T.card ⊕ Fin k := fun i =>
    (finSumFinEquiv (m := T.card) (n := k)).symm (Fin.cast hsum.symm i)
  have split_injective : Function.Injective split := by
    intro i j hij
    apply Fin.ext
    have hcast : Fin.cast hsum.symm i = Fin.cast hsum.symm j := by
      simpa [split] using congrArg (finSumFinEquiv (m := T.card) (n := k)) hij
    simpa using congrArg Fin.val hcast
  let left : Fin N → Fin (2 * N) := fun i =>
    match split i with
    | Sum.inl j => baseLeft j
    | Sum.inr j => residualLeft j
  let right : Fin N → Fin (2 * N) := fun i =>
    match split i with
    | Sum.inl j => baseRight j
    | Sum.inr j => residualRight j
  have pair_lt : ∀ i, left i < right i := by
    intro i
    cases hsplit : split i with
    | inl j =>
        simpa [left, right, baseLeft, baseRight, hsplit] using p.ordered j
    | inr j =>
        simpa [left, right, hsplit] using residual_lt j
  have pair_injective : Function.Injective (Sum.elim left right) := by
    have hfactor : (Sum.elim left right) =
        (Sum.elim leftBlock rightBlock) ∘ (Sum.map split split) := by
      funext z
      cases z with
      | inl i =>
          cases hsplit : split i <;>
            simp [left, right, leftBlock, rightBlock, hsplit]
      | inr i =>
          cases hsplit : split i <;>
            simp [left, right, leftBlock, rightBlock, hsplit]
    rw [hfactor]
    exact block_injective.comp
      (Function.Injective.sumMap split_injective split_injective)
  have pair_bijective : Function.Bijective (Sum.elim left right) := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨pair_injective, ?_⟩
    simp
    omega
  let m : PerfectMatching N :=
    { left := left
      right := right
      left_lt_right := pair_lt
      vertices_injective := pair_injective
      vertices_surjective := pair_bijective.2 }
  let firstIndex : Fin T.card → Fin N := fun i =>
    Fin.cast hsum (finSumFinEquiv (Sum.inl i))
  have firstIndex_injective : Function.Injective firstIndex := by
    intro i j hij
    apply Fin.ext
    simpa [firstIndex] using congrArg Fin.val hij
  refine ⟨m, firstIndex, firstIndex_injective, ?_⟩
  intro i
  have hsplit : split (firstIndex i) = Sum.inl i := by
    simp [split, firstIndex]
  simp [m, left, baseLeft, hsplit]

/-- The endpoint of edge `firstIndex i` chosen by `choices i`: the left endpoint for `true`, the
right endpoint for `false`. -/
def matchingFirstSelectedVertex {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (choices : Fin t → Bool) (i : Fin t) : Fin (2 * N) :=
  if choices i = true then M.left (firstIndex i) else M.right (firstIndex i)

/-- The set of endpoints selected by `choices`, one on each edge `firstIndex i`. -/
def matchingFirstSelectedSupport {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (choices : Fin t → Bool) : Finset (Fin (2 * N)) :=
  Finset.univ.image (matchingFirstSelectedVertex M firstIndex choices)

lemma matchingFirstSelectedVertex_injective {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (hfirst : Function.Injective firstIndex)
    (choices : Fin t → Bool) :
    Function.Injective (matchingFirstSelectedVertex M firstIndex choices) := by
  intro i j hij
  by_cases hi : choices i = true
  · by_cases hj : choices j = true
    · have hsum : (Sum.inl (firstIndex i) : Fin N ⊕ Fin N) = Sum.inl (firstIndex j) := by
        apply M.vertices_injective
        simpa [matchingFirstSelectedVertex, hi, hj] using hij
      exact hfirst (Sum.inl.inj hsum)
    · have hsum : (Sum.inl (firstIndex i) : Fin N ⊕ Fin N) = Sum.inr (firstIndex j) := by
        apply M.vertices_injective
        simpa [matchingFirstSelectedVertex, hi, hj] using hij
      cases hsum
  · by_cases hj : choices j = true
    · have hsum : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) = Sum.inl (firstIndex j) := by
        apply M.vertices_injective
        simpa [matchingFirstSelectedVertex, hi, hj] using hij
      cases hsum
    · have hsum : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) = Sum.inr (firstIndex j) := by
        apply M.vertices_injective
        simpa [matchingFirstSelectedVertex, hi, hj] using hij
      exact hfirst (Sum.inr.inj hsum)

lemma card_matchingFirstSelectedSupport {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (hfirst : Function.Injective firstIndex)
    (choices : Fin t → Bool) :
    (matchingFirstSelectedSupport M firstIndex choices).card = t := by
  dsimp [matchingFirstSelectedSupport]
  rw [Finset.card_image_of_injective _
    (matchingFirstSelectedVertex_injective M firstIndex hfirst choices)]
  simp

lemma matchingFirstSelectedVertex_ge_left {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (choices : Fin t → Bool) (i : Fin t) :
    M.left (firstIndex i) ≤ matchingFirstSelectedVertex M firstIndex choices i := by
  by_cases hi : choices i = true
  · simp [matchingFirstSelectedVertex, hi]
  · have hlt := M.left_lt_right (firstIndex i)
    simpa [matchingFirstSelectedVertex, hi] using hlt.le

lemma matchingFirstSelectedVertex_gt_left_of_false {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (choices : Fin t → Bool) (i : Fin t)
    (hi : choices i ≠ true) :
    M.left (firstIndex i) < matchingFirstSelectedVertex M firstIndex choices i := by
  simpa [matchingFirstSelectedVertex, hi] using M.left_lt_right (firstIndex i)

lemma finsetLexLt_matchingFirstSelectedSupport {N : ℕ}
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N) (hfirst : Function.Injective firstIndex)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (choices : Fin T.card → Bool)
    (hchoice : ∃ i, choices i ≠ true) :
    Slice.Fourier.finsetLexLt T
      (matchingFirstSelectedSupport M firstIndex choices) := by
  classical
  let S := matchingFirstSelectedSupport M firstIndex choices
  have hScard : S.card = T.card := by
    exact card_matchingFirstSelectedSupport M firstIndex hfirst choices
  have hleft_mem : ∀ i, M.left (firstIndex i) ∈ T := by
    intro i
    rw [hleft i]
    exact Finset.orderEmbOfFin_mem (s := T) (h := rfl) i
  obtain ⟨i₀, hi₀⟩ := hchoice
  have hright_not_mem : M.right (firstIndex i₀) ∉ T := by
    intro hright
    have hright_image : M.right (firstIndex i₀) ∈
        Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hright
    rcases Finset.mem_image.mp hright_image with ⟨j, -, hj⟩
    have hsum : (Sum.inr (firstIndex i₀) : Fin N ⊕ Fin N) = Sum.inl (firstIndex j) := by
      apply M.vertices_injective
      have hleftRight : M.left (firstIndex j) = M.right (firstIndex i₀) := by
        rw [hleft j]
        exact hj
      simpa using hleftRight.symm
    cases hsum
  have hright_mem_S : M.right (firstIndex i₀) ∈ S := by
    apply Finset.mem_image.mpr
    refine ⟨i₀, Finset.mem_univ _, ?_⟩
    simp [matchingFirstSelectedVertex, hi₀]
  have hne : T ≠ S := by
    intro hEq
    apply hright_not_mem
    rw [hEq]
    exact hright_mem_S
  rcases Slice.Fourier.finsetLexLt_or_gt_of_ne hne with hTS | hST
  · exact hTS
  · have hST_card : S.card = T.card := hScard
    obtain ⟨a, haS, haT, hsmall⟩ :=
      Slice.Fourier.finsetLexLt_witness hST_card rfl hST
    have haS' := haS
    change a ∈ Finset.univ.image (matchingFirstSelectedVertex M firstIndex choices) at haS'
    rcases Finset.mem_image.mp haS' with ⟨i, -, hai⟩
    have hi : choices i ≠ true := by
      intro hi_true
      have hleft_eq : a = M.left (firstIndex i) := by
        simpa [matchingFirstSelectedVertex, hi_true] using hai.symm
      apply haT
      rw [hleft_eq, hleft i]
      exact Finset.orderEmbOfFin_mem (s := T) (h := rfl) i
    have hremoved : M.left (firstIndex i) ∈ T \ S := by
      refine Finset.mem_sdiff.mpr ⟨hleft_mem i, ?_⟩
      intro hleftS
      have hleftS' := hleftS
      change M.left (firstIndex i) ∈
        Finset.univ.image (matchingFirstSelectedVertex M firstIndex choices) at hleftS'
      rcases Finset.mem_image.mp hleftS' with ⟨j, -, hj⟩
      by_cases hj_true : choices j = true
      · have hsum : (Sum.inl (firstIndex j) : Fin N ⊕ Fin N) =
            Sum.inl (firstIndex i) := by
          apply M.vertices_injective
          simpa [matchingFirstSelectedVertex, hj_true] using hj
        have hij : j = i := hfirst (Sum.inl.inj hsum)
        exact hi (hij ▸ hj_true)
      · have hsum : (Sum.inr (firstIndex j) : Fin N ⊕ Fin N) =
            Sum.inl (firstIndex i) := by
          apply M.vertices_injective
          simpa [matchingFirstSelectedVertex, hj_true] using hj
        cases hsum
    have hai_lt : a < M.left (firstIndex i) := hsmall _ hremoved
    have hleft_lt : M.left (firstIndex i) < a :=
      by
        rw [← hai]
        exact matchingFirstSelectedVertex_gt_left_of_false M firstIndex choices i hi
    exact (Nat.lt_asymm hai_lt hleft_lt).elim

/-- The colex order on finite sets used in TR26-152: `I < J` iff the largest element of the
symmetric difference of `I` and `J` lies in `J`. -/
def paperColexLt {α : Type*} [LinearOrder α] [DecidableEq α]
    (I J : Finset α) : Prop :=
  ∃ m, m ∈ (I \ J) ∪ (J \ I) ∧
    (∀ x ∈ (I \ J) ∪ (J \ I), x ≤ m) ∧ m ∈ J \ I

/-- The graded order on finite sets used in TR26-152 (its graded lexicographic order): `I < J`
iff `|I| < |J|`, or `|I| = |J|` and `paperColexLt I J`. -/
def paperGradedLexLt {α : Type*} [LinearOrder α] [DecidableEq α]
    (I J : Finset α) : Prop :=
  I.card < J.card ∨ (I.card = J.card ∧ paperColexLt I J)

lemma paperColexLt_matchingFirstSelectedSupport {N : ℕ}
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (choices : Fin T.card → Bool)
    (hchoice : ∃ i, choices i ≠ true) :
    paperColexLt T (matchingFirstSelectedSupport M firstIndex choices) := by
  classical
  let S := matchingFirstSelectedSupport M firstIndex choices
  let D := (T \ S) ∪ (S \ T)
  obtain ⟨i₀, hi₀⟩ := hchoice
  have hright_not_mem_of_false : ∀ i, choices i ≠ true →
      M.right (firstIndex i) ∉ T := by
    intro i hi hright
    have hright_image : M.right (firstIndex i) ∈
        Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hright
    rcases Finset.mem_image.mp hright_image with ⟨j, -, hj⟩
    have hsum : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) =
        Sum.inl (firstIndex j) := by
      apply M.vertices_injective
      have hleftRight : M.left (firstIndex j) = M.right (firstIndex i) := by
        rw [hleft j]
        exact hj
      simpa using hleftRight.symm
    exact (by cases hsum)
  have hright_mem_S : M.right (firstIndex i₀) ∈ S := by
    apply Finset.mem_image.mpr
    refine ⟨i₀, Finset.mem_univ _, ?_⟩
    simp [matchingFirstSelectedVertex, hi₀]
  have hright_diff : M.right (firstIndex i₀) ∈ S \ T := by
    exact Finset.mem_sdiff.mpr ⟨hright_mem_S, hright_not_mem_of_false i₀ hi₀⟩
  have hD_nonempty : D.Nonempty := by
    exact ⟨M.right (firstIndex i₀), Finset.mem_union_right (T \ S) hright_diff⟩
  let m := D.max' hD_nonempty
  have hmD : m ∈ D := by
    exact D.max'_mem hD_nonempty
  have hm_max : ∀ x ∈ D, x ≤ m := by
    intro x hx
    exact D.le_max' x hx
  unfold paperColexLt
  refine ⟨m, ?_, ?_, ?_⟩
  · simpa [D] using hmD
  · intro x hx
    exact hm_max x (by simpa [D] using hx)
  · by_contra hm_not_mem
    have hmT : m ∈ T \ S := by
      have hm_union : m ∈ (T \ S) ∪ (S \ T) := by simpa [D] using hmD
      rcases Finset.mem_union.mp hm_union with hmT | hmS
      · exact hmT
      · exact (hm_not_mem hmS).elim
    have hmT_mem : m ∈ T := (Finset.mem_sdiff.mp hmT).1
    have hm_not_S : m ∉ S := (Finset.mem_sdiff.mp hmT).2
    have hm_image : m ∈ Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hmT_mem
    rcases Finset.mem_image.mp hm_image with ⟨i, -, hi⟩
    have hleft_eq : M.left (firstIndex i) = m := (hleft i).trans hi
    have hleft_not_S : M.left (firstIndex i) ∉ S := by
      rw [hleft_eq]
      exact hm_not_S
    have hi_false : choices i ≠ true := by
      intro hi_true
      apply hleft_not_S
      have hselected : matchingFirstSelectedVertex M firstIndex choices i ∈ S := by
        apply Finset.mem_image.mpr
        exact ⟨i, Finset.mem_univ _, rfl⟩
      simpa [matchingFirstSelectedVertex, hi_true] using hselected
    have hright_mem_S' : M.right (firstIndex i) ∈ S := by
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp [matchingFirstSelectedVertex, hi_false]
    have hright_diff' : M.right (firstIndex i) ∈ S \ T := by
      exact Finset.mem_sdiff.mpr ⟨hright_mem_S', hright_not_mem_of_false i hi_false⟩
    have hright_D : M.right (firstIndex i) ∈ D := by
      exact Finset.mem_union_right (T \ S) hright_diff'
    have hright_le : M.right (firstIndex i) ≤ m := hm_max _ hright_D
    have hleft_lt : m < M.right (firstIndex i) := by
      rw [← hleft_eq]
      exact M.left_lt_right (firstIndex i)
    exact (not_lt_of_ge hright_le hleft_lt)

lemma paperGradedLexLt_matchingFirstSelectedSupport {N : ℕ}
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N) (hfirst : Function.Injective firstIndex)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (choices : Fin T.card → Bool)
    (hchoice : ∃ i, choices i ≠ true) :
    paperGradedLexLt T (matchingFirstSelectedSupport M firstIndex choices) := by
  right
  refine ⟨(card_matchingFirstSelectedSupport M firstIndex hfirst choices).symm, ?_⟩
  exact paperColexLt_matchingFirstSelectedSupport M T firstIndex hleft choices hchoice

namespace GroupPolynomial

/-- The coefficient of the monomial with support `S` in `p`: the sum of the coefficients of all
terms of `p` with support exactly `S`. -/
noncomputable def coeff {ι G : Type*} [AddCommGroup G]
    (p : GroupPolynomial ι G) (S : Finset ι) : G :=
  (p.terms.map (fun t => if t.2 = S then t.1 else 0)).sum

end GroupPolynomial

/-- The set of edges `firstIndex i` of the matching. -/
noncomputable def matchingPrefixPairs {N t : ℕ}
    (firstIndex : Fin t → Fin N) : Finset (Fin N) :=
  Finset.univ.image firstIndex

/-- The support `S` meets each edge `firstIndex i` in exactly one endpoint, and contains no left
endpoint of any other edge. These are the supports whose matching substitution can contribute to
the monomial on `matchingPrefixPairs firstIndex`. -/
def matchingPrefixSourceCondition {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (S : Finset (Fin (2 * N))) : Prop :=
  (∀ i : Fin t,
      Xor (M.left (firstIndex i) ∈ S) (M.right (firstIndex i) ∈ S)) ∧
    ∀ k, k ∉ matchingPrefixPairs firstIndex →
      M.left k ∉ S

lemma paperColexLt_of_matchingPrefixSourceCondition {N : ℕ}
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S)
    (hne : T ≠ S) :
    paperColexLt T S := by
  classical
  let D := (T \ S) ∪ (S \ T)
  have hright_not_mem : ∀ i, M.right (firstIndex i) ∉ T := by
    intro i hright
    have hright_image : M.right (firstIndex i) ∈
        Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hright
    rcases Finset.mem_image.mp hright_image with ⟨j, -, hj⟩
    have hsum : (Sum.inr (firstIndex i) : Fin N ⊕ Fin N) =
        Sum.inl (firstIndex j) := by
      apply M.vertices_injective
      have hleftRight : M.left (firstIndex j) = M.right (firstIndex i) := by
        rw [hleft j]
        exact hj
      simpa using hleftRight.symm
    exact (by cases hsum)
  have hD_nonempty : D.Nonempty := by
    by_contra hD
    have hD_empty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    apply hne
    ext v
    constructor
    · intro hvT
      by_contra hvS
      have hvD : v ∈ D := by
        exact Finset.mem_union_left (S \ T) (Finset.mem_sdiff.mpr ⟨hvT, hvS⟩)
      rw [hD_empty] at hvD
      simp at hvD
    · intro hvS
      by_contra hvT
      have hvD : v ∈ D := by
        exact Finset.mem_union_right (T \ S) (Finset.mem_sdiff.mpr ⟨hvS, hvT⟩)
      rw [hD_empty] at hvD
      simp at hvD
  let m := D.max' hD_nonempty
  have hmD : m ∈ D := D.max'_mem hD_nonempty
  have hm_max : ∀ x ∈ D, x ≤ m := by
    intro x hx
    exact D.le_max' x hx
  unfold paperColexLt
  refine ⟨m, ?_, ?_, ?_⟩
  · simpa [D] using hmD
  · intro x hx
    exact hm_max x (by simpa [D] using hx)
  · by_contra hm_not_mem
    have hmT : m ∈ T \ S := by
      have hm_union : m ∈ (T \ S) ∪ (S \ T) := by simpa [D] using hmD
      rcases Finset.mem_union.mp hm_union with hmT | hmS
      · exact hmT
      · exact (hm_not_mem hmS).elim
    have hmT_mem : m ∈ T := (Finset.mem_sdiff.mp hmT).1
    have hm_not_S : m ∉ S := (Finset.mem_sdiff.mp hmT).2
    have hm_image : m ∈ Finset.image (T.orderEmbOfFin rfl) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hmT_mem
    rcases Finset.mem_image.mp hm_image with ⟨i, -, hi⟩
    have hleft_eq : M.left (firstIndex i) = m := (hleft i).trans hi
    have hleft_not_S : M.left (firstIndex i) ∉ S := by
      rw [hleft_eq]
      exact hm_not_S
    have hright_mem_S : M.right (firstIndex i) ∈ S := by
      rcases hcond.1 i with ⟨hleft_mem, -⟩ | ⟨hright_mem, -⟩
      · exact (hleft_not_S hleft_mem).elim
      · exact hright_mem
    have hright_diff : M.right (firstIndex i) ∈ S \ T := by
      exact Finset.mem_sdiff.mpr ⟨hright_mem_S, hright_not_mem i⟩
    have hright_D : M.right (firstIndex i) ∈ D := by
      exact Finset.mem_union_right (T \ S) hright_diff
    have hright_le : M.right (firstIndex i) ≤ m := hm_max _ hright_D
    have hleft_lt : m < M.right (firstIndex i) := by
      rw [← hleft_eq]
      exact M.left_lt_right (firstIndex i)
    exact (not_lt_of_ge hright_le hleft_lt)

lemma paperGradedLexLt_of_matchingPrefixSourceCondition {N : ℕ}
    (M : PerfectMatching N) (T : Finset (Fin (2 * N)))
    (firstIndex : Fin T.card → Fin N) (hfirst : Function.Injective firstIndex)
    (hleft : ∀ i, M.left (firstIndex i) = T.orderEmbOfFin rfl i)
    (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S)
    (hne : T ≠ S) :
    paperGradedLexLt T S := by
  let choices : Fin T.card → Bool := fun i =>
    if M.left (firstIndex i) ∈ S then true else false
  have hselected_subset : matchingFirstSelectedSupport M firstIndex choices ⊆ S := by
    intro v hv
    change v ∈ Finset.univ.image (matchingFirstSelectedVertex M firstIndex choices) at hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    by_cases hleft_mem : M.left (firstIndex i) ∈ S
    · simp [matchingFirstSelectedVertex, choices, hleft_mem]
    · rcases hcond.1 i with ⟨hleft_mem', -⟩ | ⟨hright_mem, -⟩
      · exact (hleft_mem hleft_mem').elim
      · simp [matchingFirstSelectedVertex, choices, hleft_mem, hright_mem]
  have hcard_selected :
      (matchingFirstSelectedSupport M firstIndex choices).card = T.card :=
    card_matchingFirstSelectedSupport M firstIndex hfirst choices
  have hcard_le : T.card ≤ S.card := by
    rw [← hcard_selected]
    exact Finset.card_le_card hselected_subset
  by_cases hcard_lt : T.card < S.card
  · exact Or.inl hcard_lt
  · have hcard_eq : T.card = S.card := Nat.le_antisymm hcard_le (Nat.le_of_not_gt hcard_lt)
    exact Or.inr ⟨hcard_eq,
      paperColexLt_of_matchingPrefixSourceCondition M T firstIndex hleft S hcond hne⟩

lemma matchingPrefixSourceCondition_compatible {N t : ℕ} (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S) :
    matchingSupportCompatible M S := by
  intro k hboth
  by_cases hk : k ∈ matchingPrefixPairs firstIndex
  · rcases Finset.mem_image.mp hk with ⟨i, -, hi⟩
    have hxor := hcond.1 i
    have hboth' : M.left (firstIndex i) ∈ S ∧ M.right (firstIndex i) ∈ S := by
      rw [hi]
      exact hboth
    rcases hxor with ⟨hleft, hnotright⟩ | ⟨hright, hnotleft⟩
    · exact hnotright hboth'.2
    · exact hnotleft hboth'.1
  · exact (hcond.2 k hk) hboth.1

lemma matchingPrefixSourceCondition_left_union_prefix_right {N t : ℕ}
    (M : PerfectMatching N) (firstIndex : Fin t → Fin N)
    (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S) :
    matchingLeftPairs M S ∪
        (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex) =
      matchingPrefixPairs firstIndex := by
  ext k
  constructor
  · intro hk
    rcases Finset.mem_union.mp hk with hk | hk
    · by_contra hnot
      exact (hcond.2 k hnot) ((mem_matchingLeftPairs_iff M S k).mp hk)
    · by_contra hnot
      exact hnot (Finset.mem_inter.mp hk).2
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨i, -, hi⟩
    have hxor := hcond.1 i
    rcases hxor with ⟨hleft, hnotright⟩ | ⟨hright, hnotleft⟩
    · apply Finset.mem_union.mpr
      left
      have hmem : firstIndex i ∈ matchingLeftPairs M S :=
        (mem_matchingLeftPairs_iff M S (firstIndex i)).mpr hleft
      simpa [hi] using hmem
    · apply Finset.mem_union.mpr
      right
      have hmem : firstIndex i ∈ matchingRightPairs M S :=
        (mem_matchingRightPairs_iff M S (firstIndex i)).mpr hright
      apply Finset.mem_inter.mpr
      refine ⟨?_, ?_⟩
      · simpa [hi] using hmem
      · simpa [hi] using hk

lemma GroupPolynomial.coeff_matchingSubstituteTerm_prefix_of_condition {N t : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (c : G) (S : Finset (Fin (2 * N)))
    (hcond : matchingPrefixSourceCondition M firstIndex S) :
    GroupPolynomial.coeff
        (⟨matchingSubstituteTerm M (c, S)⟩ : GroupPolynomial (Fin N) G)
        (matchingPrefixPairs firstIndex) =
      matchingSignedCoefficient c
        (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex) := by
  classical
  let L := matchingLeftPairs M S
  let R := matchingRightPairs M S
  let target := matchingPrefixPairs firstIndex
  let Rprefix := R ∩ target
  have hcompat : matchingSupportCompatible M S :=
    matchingPrefixSourceCondition_compatible M firstIndex S hcond
  have hLR : L ∪ Rprefix = target := by
    simpa [L, R, target, Rprefix] using
      (matchingPrefixSourceCondition_left_union_prefix_right M firstIndex S hcond)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro k hkL hkR
    exact hcompat k ⟨(mem_matchingLeftPairs_iff M S k).mp hkL,
      (mem_matchingRightPairs_iff M S k).mp hkR⟩
  have hunique : ∀ U ∈ R.powerset, U ≠ Rprefix → L ∪ U ≠ target := by
    intro U hU hUne hEq
    apply hUne
    apply Finset.Subset.antisymm
    · intro k hkU
      have hkTarget : k ∈ target := by
        rw [← hEq]
        exact Finset.mem_union_right L hkU
      exact Finset.mem_inter.mpr ⟨(Finset.mem_powerset.mp hU) hkU, hkTarget⟩
    · intro k hkRprefix
      have hkTarget : k ∈ target := (Finset.mem_inter.mp hkRprefix).2
      rcases Finset.mem_union.mp (hEq ▸ hkTarget) with hkL | hkU
      · exact (Finset.disjoint_left.mp hdisj hkL
          (Finset.mem_inter.mp hkRprefix).1).elim
      · exact hkU
  unfold GroupPolynomial.coeff
  simp only [matchingSubstituteTerm, hcompat, ↓reduceIte, List.map_map]
  simp only [Function.comp_def]
  change
    (R.powerset.toList.map (fun U =>
      if L ∪ U = target then matchingSignedCoefficient c U else 0)).sum =
      matchingSignedCoefficient c Rprefix
  rw [← List.sum_toFinset
    (f := fun U => if L ∪ U = target then matchingSignedCoefficient c U else 0)
    (Finset.nodup_toList R.powerset)]
  rw [Finset.sum_eq_single Rprefix]
  · simp [hLR]
  · intro U hU hUne
    have hUp : U ∈ R.powerset := by simpa using hU
    simp [hunique U hUp hUne]
  · intro hnot
    have hmem : Rprefix ∈ R.powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_left
    have hmemList : Rprefix ∈ R.powerset.toList.toFinset := by
      simpa using hmem
    exact (hnot hmemList).elim

lemma GroupPolynomial.coeff_matchingSubstituteTerm_prefix_eq_zero_of_not_condition
    {N t : ℕ} {G : Type*} [AddCommGroup G] (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (c : G) (S : Finset (Fin (2 * N)))
    (hcond : ¬matchingPrefixSourceCondition M firstIndex S) :
    GroupPolynomial.coeff
        (⟨matchingSubstituteTerm M (c, S)⟩ : GroupPolynomial (Fin N) G)
        (matchingPrefixPairs firstIndex) = 0 := by
  classical
  by_cases hcompat : matchingSupportCompatible M S
  · have hzero_of_filter :
        (∀ U ∈ (matchingRightPairs M S).powerset,
          matchingLeftPairs M S ∪ U ≠ matchingPrefixPairs firstIndex) →
          GroupPolynomial.coeff
            (⟨matchingSubstituteTerm M (c, S)⟩ : GroupPolynomial (Fin N) G)
            (matchingPrefixPairs firstIndex) = 0 := by
      intro hzero
      unfold GroupPolynomial.coeff
      simp only [matchingSubstituteTerm, hcompat, ↓reduceIte, List.map_map]
      simp only [Function.comp_def]
      change
        ((matchingRightPairs M S).powerset.toList.map (fun U =>
          if matchingLeftPairs M S ∪ U = matchingPrefixPairs firstIndex then
            matchingSignedCoefficient c U else 0)).sum = 0
      rw [← List.sum_toFinset
        (f := fun U =>
          if matchingLeftPairs M S ∪ U = matchingPrefixPairs firstIndex then
            matchingSignedCoefficient c U else 0)
        (Finset.nodup_toList (matchingRightPairs M S).powerset)]
      apply Finset.sum_eq_zero
      intro U hU
      have hUp : U ∈ (matchingRightPairs M S).powerset := by simpa using hU
      simp [hzero U hUp]
    by_cases hprefix : ∀ i : Fin t,
        Xor (M.left (firstIndex i) ∈ S) (M.right (firstIndex i) ∈ S)
    · by_cases houtside : ∀ k, k ∉ matchingPrefixPairs firstIndex → M.left k ∉ S
      · exact (hcond ⟨hprefix, houtside⟩).elim
      · push Not at houtside
        obtain ⟨k, hk, hleft_mem⟩ := houtside
        apply hzero_of_filter
        intro U hU hEq
        have hkL : k ∈ matchingLeftPairs M S :=
          (mem_matchingLeftPairs_iff M S k).mpr hleft_mem
        have hkTarget : k ∈ matchingPrefixPairs firstIndex := by
          rw [← hEq]
          exact Finset.mem_union_left U hkL
        exact hk hkTarget
    · push Not at hprefix
      obtain ⟨i, hixor⟩ := hprefix
      have hleft_not : M.left (firstIndex i) ∉ S := by
        intro hleft_mem
        by_cases hright_mem : M.right (firstIndex i) ∈ S
        · exact hcompat (firstIndex i) ⟨hleft_mem, hright_mem⟩ |>.elim
        · exact hixor (Or.inl ⟨hleft_mem, hright_mem⟩)
      have hright_not : M.right (firstIndex i) ∉ S := by
        intro hright_mem
        by_cases hleft_mem : M.left (firstIndex i) ∈ S
        · exact hcompat (firstIndex i) ⟨hleft_mem, hright_mem⟩ |>.elim
        · exact hixor (Or.inr ⟨hright_mem, hleft_mem⟩)
      apply hzero_of_filter
      intro U hU hEq
      have hiTarget : firstIndex i ∈ matchingPrefixPairs firstIndex := by
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hiSupport : firstIndex i ∈ matchingLeftPairs M S ∪ U := by
        rw [hEq]
        exact hiTarget
      rcases Finset.mem_union.mp hiSupport with hiLeft | hiRight
      · exact hleft_not ((mem_matchingLeftPairs_iff M S _).mp hiLeft)
      · have hright_pairs : U ⊆ matchingRightPairs M S :=
          Finset.mem_powerset.mp hU
        exact hright_not ((mem_matchingRightPairs_iff M S _).mp (hright_pairs hiRight))
  · unfold GroupPolynomial.coeff
    simp [matchingSubstituteTerm, hcompat]

lemma GroupPolynomial.coeff_matchingSubstituteTerm_prefix {N t : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N) (c : G) (S : Finset (Fin (2 * N))) :
    GroupPolynomial.coeff
        (⟨matchingSubstituteTerm M (c, S)⟩ : GroupPolynomial (Fin N) G)
        (matchingPrefixPairs firstIndex) =
      if matchingPrefixSourceCondition M firstIndex S then
        matchingSignedCoefficient c
          (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex)
      else 0 := by
  by_cases hcond : matchingPrefixSourceCondition M firstIndex S
  · simp only [hcond, ↓reduceIte]
    exact GroupPolynomial.coeff_matchingSubstituteTerm_prefix_of_condition
      M firstIndex c S hcond
  · simp only [hcond, ↓reduceIte]
    exact GroupPolynomial.coeff_matchingSubstituteTerm_prefix_eq_zero_of_not_condition
      M firstIndex c S hcond

/-- The coefficient, in the matching substitution of `p`, of the monomial on the edges
`firstIndex i`: it is the sum over supports `S` satisfying `matchingPrefixSourceCondition` of the
coefficient of `S` in `p`, with sign `(-1)^m`, where `m` is the number of those edges whose right
endpoint lies in `S`. -/
lemma GroupPolynomial.coeff_matchingSubstitutePolynomial_prefix {N t : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching N)
    (firstIndex : Fin t → Fin N)
    (p : GroupPolynomial (Fin (2 * N)) G) :
    GroupPolynomial.coeff
        (matchingSubstitutePolynomial M p)
        (matchingPrefixPairs firstIndex) =
      ∑ S : Finset (Fin (2 * N)),
        if matchingPrefixSourceCondition M firstIndex S then
          matchingSignedCoefficient (GroupPolynomial.coeff p S)
            (matchingRightPairs M S ∩ matchingPrefixPairs firstIndex)
        else 0 := by
  classical
  let target := matchingPrefixPairs firstIndex
  have hcoeff_map_eq : ∀ (l : List (G × Finset (Fin N)))
      (S : Finset (Fin N)),
      GroupPolynomial.coeff
          (⟨l⟩ : GroupPolynomial (Fin N) G) S =
        (l.map (fun t => if t.2 = S then t.1 else 0)).sum := by
    intro l S
    unfold GroupPolynomial.coeff
    induction l with
    | nil => simp
    | cons u l ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases h : u.2 = S
        · simp [h, ih]
        · simp [h, ih]
  have hsource_coeff_map_eq : ∀ (l : List (G × Finset (Fin (2 * N))))
      (S : Finset (Fin (2 * N))),
      GroupPolynomial.coeff
          (⟨l⟩ : GroupPolynomial (Fin (2 * N)) G) S =
        (l.map (fun t => if t.2 = S then t.1 else 0)).sum := by
    intro l S
    unfold GroupPolynomial.coeff
    induction l with
    | nil => simp
    | cons u l ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases h : u.2 = S
        · simp [h, ih]
        · simp [h, ih]
  have haggregate : ∀ terms : List (G × Finset (Fin (2 * N))),
      GroupPolynomial.coeff
          (⟨terms.flatMap (matchingSubstituteTerm M)⟩ : GroupPolynomial (Fin N) G)
          target =
        ∑ S : Finset (Fin (2 * N)),
          if matchingPrefixSourceCondition M firstIndex S then
            matchingSignedCoefficient
              (GroupPolynomial.coeff
                (⟨terms⟩ : GroupPolynomial (Fin (2 * N)) G) S)
              (matchingRightPairs M S ∩ target)
          else 0 := by
    intro terms
    induction terms with
    | nil =>
        simp [GroupPolynomial.coeff, matchingSignedCoefficient, target]
    | cons u terms ih =>
        let c := u.1
        let S₀ := u.2
        have hhead :
            (∑ S : Finset (Fin (2 * N)),
              if matchingPrefixSourceCondition M firstIndex S then
                matchingSignedCoefficient
                  (if S₀ = S then c else 0)
                  (matchingRightPairs M S ∩ target)
              else 0) =
              if matchingPrefixSourceCondition M firstIndex S₀ then
                matchingSignedCoefficient c
                  (matchingRightPairs M S₀ ∩ target)
              else 0 := by
          rw [Finset.sum_eq_single S₀]
          · simp [c, S₀]
          · intro S hS hne
            simp [Ne.symm hne, matchingSignedCoefficient]
          · intro hnot
            exact (hnot (Finset.mem_univ S₀)).elim
        have hsplit : ∀ S : Finset (Fin (2 * N)),
            (if matchingPrefixSourceCondition M firstIndex S then
                matchingSignedCoefficient
                  ((if S₀ = S then c else 0) +
                    GroupPolynomial.coeff
                      (⟨terms⟩ : GroupPolynomial (Fin (2 * N)) G) S)
                  (matchingRightPairs M S ∩ target)
              else 0) =
              (if matchingPrefixSourceCondition M firstIndex S then
                matchingSignedCoefficient
                  (if S₀ = S then c else 0)
                  (matchingRightPairs M S ∩ target)
              else 0) +
              (if matchingPrefixSourceCondition M firstIndex S then
                matchingSignedCoefficient
                  (GroupPolynomial.coeff
                    (⟨terms⟩ : GroupPolynomial (Fin (2 * N)) G) S)
                  (matchingRightPairs M S ∩ target)
              else 0) := by
          intro S
          by_cases hS : matchingPrefixSourceCondition M firstIndex S <;>
            simp [hS, matchingSignedCoefficient, smul_add]
        have hcoeff :
            GroupPolynomial.coeff
                (⟨List.flatMap (matchingSubstituteTerm M) (u :: terms)⟩ :
                  GroupPolynomial (Fin N) G) target =
              ((List.flatMap (matchingSubstituteTerm M) (u :: terms)).map
                (fun t => if t.2 = target then t.1 else 0)).sum := by
          exact hcoeff_map_eq (List.flatMap (matchingSubstituteTerm M) (u :: terms)) target
        rw [hcoeff]
        rw [List.flatMap_cons, List.map_append, List.sum_append]
        have hterm :=
          GroupPolynomial.coeff_matchingSubstituteTerm_prefix
            M firstIndex u.1 u.2
        have hmap_decider : ∀ l : List (G × Finset (Fin N)),
            (l.map (fun t => if t.2 = target then t.1 else 0)).sum =
              (l.map (fun t =>
                if t.2 = matchingPrefixPairs firstIndex then t.1 else 0)).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              by_cases h : a.2 = matchingPrefixPairs firstIndex
              · simp [target, h]
              · simp [target, h]
        have hterm' :
            ((matchingSubstituteTerm M (c, S₀)).map
              (fun t => if t.2 = target then t.1 else 0)).sum =
              if matchingPrefixSourceCondition M firstIndex S₀ then
                matchingSignedCoefficient c
                  (matchingRightPairs M S₀ ∩ target)
              else 0 := by
          calc
            ((matchingSubstituteTerm M (c, S₀)).map
                (fun t => if t.2 = target then t.1 else 0)).sum =
                ((matchingSubstituteTerm M (c, S₀)).map
                  (fun t => if t.2 = matchingPrefixPairs firstIndex then t.1 else 0)).sum :=
              hmap_decider _
            _ = GroupPolynomial.coeff
                (⟨matchingSubstituteTerm M (c, S₀)⟩ :
                  GroupPolynomial (Fin N) G) (matchingPrefixPairs firstIndex) :=
              (hcoeff_map_eq (matchingSubstituteTerm M (c, S₀))
                (matchingPrefixPairs firstIndex)).symm
            _ = _ := by simpa [c, S₀] using hterm
        rw [hterm']
        rw [← hhead]
        have htail_coeff :
            GroupPolynomial.coeff
                (⟨terms.flatMap (matchingSubstituteTerm M)⟩ :
                  GroupPolynomial (Fin N) G) target =
              ((terms.flatMap (matchingSubstituteTerm M)).map
                (fun t => if t.2 = target then t.1 else 0)).sum :=
          hcoeff_map_eq (terms.flatMap (matchingSubstituteTerm M)) target
        have ih' :
            ((terms.flatMap (matchingSubstituteTerm M)).map
                (fun t => if t.2 = target then t.1 else 0)).sum =
              ∑ S : Finset (Fin (2 * N)),
                if matchingPrefixSourceCondition M firstIndex S then
                  matchingSignedCoefficient
                    (GroupPolynomial.coeff
                      (⟨terms⟩ : GroupPolynomial (Fin (2 * N)) G) S)
                    (matchingRightPairs M S ∩ target)
                else 0 := by
          rw [← htail_coeff]
          exact ih
        rw [ih']
        have hsource_coeff : ∀ S : Finset (Fin (2 * N)),
            GroupPolynomial.coeff
                (⟨u :: terms⟩ : GroupPolynomial (Fin (2 * N)) G) S =
              (if S₀ = S then c else 0) +
                GroupPolynomial.coeff
                  (⟨terms⟩ : GroupPolynomial (Fin (2 * N)) G) S := by
          intro S
          rw [hsource_coeff_map_eq (u :: terms) S, hsource_coeff_map_eq terms S]
          simp [c, S₀]
        simp_rw [hsource_coeff]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        exact (hsplit S).symm
  cases p with
  | mk terms =>
      simpa [GroupPolynomial.coeff, matchingSubstitutePolynomial, target] using
        haggregate terms

end Slice.LowDegreeTest
