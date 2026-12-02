import Slice.LowDegreeTest.Matching.Swap
import Slice.LowDegreeTest.Matching.Coordinates

/-!
# Connecting matchings with a common completion

If two perfect matchings have completions equal to the same slice point `S`, they are joined
by a chain of adjacent matchings each of which also has `S` among its completions
(`matchingCompletionPath_of_same`). The chain is built by switching the selected vertices of
two edges at a time.
-/

namespace Slice.LowDegreeTest

open Gaussian

lemma matchingEdge_eq_selected_other {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    matchingEdge M k =
      {matchingSelectedVertex M b k, matchingOtherVertex M b k} := by
  by_cases hb : b k = true
  · simp [matchingEdge, matchingSelectedVertex, matchingOtherVertex, hb]
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    simp [matchingEdge, matchingSelectedVertex, matchingOtherVertex, hb', Finset.pair_comm]

lemma matchingOtherVertex_eq_of_mem_matchingEdge_of_not_mem_completion
    {n : ℕ} (M : PerfectMatching n) (b : BooleanCube n) (k : Fin n)
    {v : Fin (2 * n)} (hv : v ∈ matchingEdge M k)
    (hvnot : v ∉ (matchingCompletion M b).1) :
    matchingOtherVertex M b k = v := by
  by_cases hb : b k = true
  · have hleft : v ≠ M.left k := by
      intro heq
      apply hvnot
      rw [heq]
      simpa [matchingSelectedVertex, hb] using
        matchingSelectedVertex_mem_matchingCompletion M b k
    have hcases : v = M.left k ∨ v = M.right k := by
      simpa [matchingEdge] using hv
    rcases hcases with hcases | hcases
    · exact False.elim (hleft hcases)
    · simpa [matchingOtherVertex, hb] using hcases.symm
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    have hright : v ≠ M.right k := by
      intro heq
      apply hvnot
      rw [heq]
      simpa [matchingSelectedVertex, hb'] using
        matchingSelectedVertex_mem_matchingCompletion M b k
    have hcases : v = M.left k ∨ v = M.right k := by
      simpa [matchingEdge] using hv
    rcases hcases with hcases | hcases
    · simpa [matchingOtherVertex, hb'] using hcases.symm
    · exact False.elim (hright hcases)

lemma matchingSelectedVertex_exists_of_mem_completion {n : ℕ}
    (M : PerfectMatching n) (b : BooleanCube n) {v : Fin (2 * n)}
    (hv : v ∈ (matchingCompletion M b).1) :
    ∃ k : Fin n, matchingSelectedVertex M b k = v := by
  have himage : v ∈ Finset.univ.image (matchingSelectedVertex M b) := by
    simpa [matchingCompletion] using hv
  rcases Finset.mem_image.mp himage with ⟨k, -, hk⟩
  exact ⟨k, hk⟩

lemma matchingSwap_target_indices {n : ℕ}
    {M N : PerfectMatching n} {b c : BooleanCube n}
    (hcomp : matchingCompletion M b = matchingCompletion N c)
    {l : Fin n} (hl : matchingEdge N l ∉ matchingEdges M) :
    ∃ k i : Fin n,
      k ≠ i ∧
        matchingSelectedVertex M b k = matchingSelectedVertex N c l ∧
        matchingOtherVertex M b i = matchingOtherVertex N c l := by
  have hvN : matchingSelectedVertex N c l ∈ (matchingCompletion N c).1 :=
    matchingSelectedVertex_mem_matchingCompletion N c l
  have hvM : matchingSelectedVertex N c l ∈ (matchingCompletion M b).1 := by
    rw [hcomp]
    exact hvN
  obtain ⟨k, hk⟩ := matchingSelectedVertex_exists_of_mem_completion M b hvM
  have hwN : matchingOtherVertex N c l ∉ (matchingCompletion N c).1 :=
    matchingOtherVertex_not_mem_completion N c l
  have hwM : matchingOtherVertex N c l ∉ (matchingCompletion M b).1 := by
    intro hw
    apply hwN
    rw [← hcomp]
    exact hw
  obtain ⟨e, ⟨heM, hwe⟩, -⟩ :=
    matchingEdges_exists_unique_vertex M (matchingOtherVertex N c l)
  obtain ⟨i, hi⟩ := matchingEdge_exists_of_mem_matchingEdges M heM
  have hwe' : matchingOtherVertex N c l ∈ matchingEdge M i := by
    rw [hi]
    exact hwe
  have hother : matchingOtherVertex M b i = matchingOtherVertex N c l :=
    matchingOtherVertex_eq_of_mem_matchingEdge_of_not_mem_completion M b i
      hwe' hwM
  have hki : k ≠ i := by
    intro hki
    subst k
    have heq : matchingEdge M i = matchingEdge N l := by
      calc
        matchingEdge M i =
            {matchingSelectedVertex M b i, matchingOtherVertex M b i} :=
          matchingEdge_eq_selected_other M b i
        _ = {matchingSelectedVertex N c l, matchingOtherVertex N c l} := by
          rw [hk, hother]
        _ = matchingEdge N l := (matchingEdge_eq_selected_other N c l).symm
    apply hl
    rw [← heq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  exact ⟨k, i, hki, hk, hother⟩

lemma matchingSwap_target_edge_step {n : ℕ}
    {M N : PerfectMatching n} {b c : BooleanCube n}
    (hcomp : matchingCompletion M b = matchingCompletion N c)
    {l : Fin n} (hl : matchingEdge N l ∉ matchingEdges M) :
    ∃ k i : Fin n,
      k ≠ i ∧
        matchingAdjacent M
          (matchingTransport M (matchingSwapEquiv M b k i)) ∧
        matchingCompletion
              (matchingTransport M (matchingSwapEquiv M b k i))
              (matchingTransportCube M (matchingSwapEquiv M b k i) b) =
          matchingCompletion N c ∧
        matchingEdge
              (matchingTransport M (matchingSwapEquiv M b k i)) k =
          matchingEdge N l ∧
        matchingEdges N \ matchingEdges (matchingTransport M (matchingSwapEquiv M b k i)) ⊂
          matchingEdges N \ matchingEdges M := by
  classical
  obtain ⟨k, i, hki, hk, hi⟩ := matchingSwap_target_indices hcomp hl
  let M' := matchingTransport M (matchingSwapEquiv M b k i)
  let b' := matchingTransportCube M (matchingSwapEquiv M b k i) b
  have hadj : matchingAdjacent M M' := by
    simpa [M'] using matchingSwap_adjacent M b hki
  have hcompletion : matchingCompletion M' b' = matchingCompletion N c := by
    calc
      matchingCompletion M' b' = matchingCompletion M b := by
        simpa [M', b'] using matchingSwap_completion_eq M b k i
      _ = matchingCompletion N c := hcomp
  have hedge : matchingEdge M' k = matchingEdge N l := by
    calc
      matchingEdge M' k =
          {matchingSelectedVertex M b k, matchingOtherVertex M b i} := by
        simpa [M'] using matchingSwap_selected_at_left M b hki
      _ = {matchingSelectedVertex N c l, matchingOtherVertex N c l} := by
        rw [hk, hi]
      _ = matchingEdge N l := (matchingEdge_eq_selected_other N c l).symm
  have hMedge_k : matchingEdge M k ∈ matchingEdges M := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hMedge_i : matchingEdge M i ∈ matchingEdges M := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hNedge_l : matchingEdge N l ∈ matchingEdges N := by
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  have hold_k_not_N : matchingEdge M k ∉ matchingEdges N := by
    intro hNk
    have heq : matchingEdge M k = matchingEdge N l :=
      matchingEdges_eq_of_mem_of_common_vertex N hNk hNedge_l
        (matchingSelectedVertex_mem_matchingEdge M b k)
        (by rw [hk]; exact matchingSelectedVertex_mem_matchingEdge N c l)
    apply hl
    rw [← heq]
    exact hMedge_k
  have hold_i_not_N : matchingEdge M i ∉ matchingEdges N := by
    intro hNi
    have heq : matchingEdge M i = matchingEdge N l :=
      matchingEdges_eq_of_mem_of_common_vertex N hNi hNedge_l
        (matchingOtherVertex_mem_matchingEdge M b i)
        (by rw [hi]; exact matchingOtherVertex_mem_matchingEdge N c l)
    apply hl
    rw [← heq]
    exact hMedge_i
  have hsubset : matchingEdges N \ matchingEdges M' ⊆
      matchingEdges N \ matchingEdges M := by
    intro e he
    have heN : e ∈ matchingEdges N := (Finset.mem_sdiff.mp he).1
    have heM' : e ∉ matchingEdges M' := (Finset.mem_sdiff.mp he).2
    have heM : e ∉ matchingEdges M := by
      intro heM
      obtain ⟨j, hj⟩ := matchingEdge_exists_of_mem_matchingEdges M heM
      by_cases hjk : j = k
      · apply hold_k_not_N
        subst j
        rw [hj]
        exact heN
      by_cases hji : j = i
      · apply hold_i_not_N
        subst j
        rw [hj]
        exact heN
      have hsame : matchingEdge M' j = matchingEdge M j := by
        simpa [M'] using matchingSwap_edge_same_of_ne M b hjk hji
      apply heM'
      rw [← hj, ← hsame]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨heN, heM⟩
  have htarget_old : matchingEdge N l ∈ matchingEdges N \ matchingEdges M :=
    Finset.mem_sdiff.mpr ⟨hNedge_l, hl⟩
  have htarget_not_new : matchingEdge N l ∉ matchingEdges N \ matchingEdges M' := by
    intro htarget
    apply (Finset.mem_sdiff.mp htarget).2
    rw [← hedge]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hstrict : matchingEdges N \ matchingEdges M' ⊂
      matchingEdges N \ matchingEdges M :=
    (Finset.ssubset_iff_of_subset hsubset).mpr
      ⟨matchingEdge N l, htarget_old, htarget_not_new⟩
  exact ⟨k, i, hki, hadj, hcompletion, hedge, hstrict⟩

/-- `MatchingCompletionPath S M N`: the matchings `M` and `N` are joined by a chain of adjacent
perfect matchings, each having a completion equal to `S`, ending at a matching with the same
edge set as `N`. -/
inductive MatchingCompletionPath {n : ℕ} (S : Slice (2 * n) n) :
    PerfectMatching n → PerfectMatching n → Prop where
  | edgeSet {M N : PerfectMatching n}
      (hM : ∃ b, matchingCompletion M b = S)
      (hN : ∃ b, matchingCompletion N b = S)
      (hEdges : matchingEdges M = matchingEdges N) :
      MatchingCompletionPath S M N
  | cons {M M' N : PerfectMatching n}
      (hM : ∃ b, matchingCompletion M b = S)
      (hAdjacent : matchingAdjacent M M')
      (hM' : ∃ b, matchingCompletion M' b = S)
      (hPath : MatchingCompletionPath S M' N) :
      MatchingCompletionPath S M N

/-- `matchingCompletionPath_of_same`, by strong induction on the number `d` of edges of `N`
missing from `M`. -/
theorem matchingCompletionPath_of_same_aux {n : ℕ}
    (S : Slice (2 * n) n) (d : ℕ) :
    ∀ {M N : PerfectMatching n} {b c : BooleanCube n},
      (matchingEdges N \ matchingEdges M).card = d →
      matchingCompletion M b = S → matchingCompletion N c = S →
      MatchingCompletionPath S M N := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro M N b c hdiff hM hN
      by_cases hempty : matchingEdges N \ matchingEdges M = ∅
      · have hNsub : matchingEdges N ⊆ matchingEdges M :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        have hEdges : matchingEdges N = matchingEdges M := by
          apply Finset.eq_of_subset_of_card_le hNsub
          rw [matchingEdges_card M, matchingEdges_card N]
        exact MatchingCompletionPath.edgeSet ⟨b, hM⟩ ⟨c, hN⟩ hEdges.symm
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have heN : e ∈ matchingEdges N := (Finset.mem_sdiff.mp he).1
        have heM : e ∉ matchingEdges M := (Finset.mem_sdiff.mp he).2
        obtain ⟨l, hl⟩ := matchingEdge_exists_of_mem_matchingEdges N heN
        have hl' : matchingEdge N l ∉ matchingEdges M := by
          rw [hl]
          exact heM
        have hcomp : matchingCompletion M b = matchingCompletion N c :=
          hM.trans hN.symm
        obtain ⟨k, i, hki, hAdjacent, hcompletion, hedge, hstrict⟩ :=
          matchingSwap_target_edge_step hcomp hl'
        let M' := matchingTransport M (matchingSwapEquiv M b k i)
        let b' := matchingTransportCube M (matchingSwapEquiv M b k i) b
        have hcompletion' : matchingCompletion M' b' = S := by
          have hcompletion'' : matchingCompletion M' b' =
              matchingCompletion N c := by
            simpa [M', b'] using hcompletion
          exact hcompletion''.trans hN
        have hlt : (matchingEdges N \ matchingEdges M').card < d := by
          have hcard_lt : (matchingEdges N \ matchingEdges M').card <
              (matchingEdges N \ matchingEdges M).card :=
            Finset.card_lt_card (by simpa [M'] using hstrict)
          exact hcard_lt.trans_le (by simpa using hdiff.le)
        have hPath : MatchingCompletionPath S M' N := by
          apply ih (matchingEdges N \ matchingEdges M').card hlt
          · rfl
          · exact hcompletion'
          · exact hN
        exact MatchingCompletionPath.cons ⟨b, hM⟩
          (by simpa [M'] using hAdjacent) ⟨b', hcompletion'⟩ hPath

/-- Two perfect matchings with completions equal to the same slice point `S` are joined by a
`MatchingCompletionPath S`. -/
theorem matchingCompletionPath_of_same {n : ℕ}
    (S : Slice (2 * n) n) {M N : PerfectMatching n}
    {b c : BooleanCube n}
    (hM : matchingCompletion M b = S)
    (hN : matchingCompletion N c = S) :
    MatchingCompletionPath S M N := by
  exact matchingCompletionPath_of_same_aux S
    (matchingEdges N \ matchingEdges M).card rfl hM hN

/-- `matchingCompletionPath_of_same` with `S` the common completion. -/
theorem matchingCompletionPath_of_eq {n : ℕ}
    {M N : PerfectMatching n} {b c : BooleanCube n}
    (hcomp : matchingCompletion M b = matchingCompletion N c) :
    MatchingCompletionPath (matchingCompletion M b) M N := by
  exact matchingCompletionPath_of_same (matchingCompletion M b) rfl hcomp.symm

end Slice.LowDegreeTest
