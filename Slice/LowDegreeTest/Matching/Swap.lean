import Slice.LowDegreeTest.Matching.TransportCube
import Slice.LowDegreeTest.Matching.Coordinates

/-!
# Swapping unselected vertices of a matching

Exchanging the unselected endpoints of two edges `k ≠ l` of `M` gives a new matching with the
same completion at the transported cube point (`matchingSwap_completion_eq`), and the new matching
is adjacent to `M`: the two edge sets differ in exactly two edges (`matchingSwap_adjacent`). This
is the elementary move used to build the chains of matchings in
`Slice.LowDegreeTest.Matching.Chain`.
-/

namespace Slice.LowDegreeTest

/-- The endpoint of the `k`-th edge of `M` that is not selected by `b`: the right endpoint if
`b k` is true and the left endpoint otherwise. It is the endpoint outside
`matchingCompletion M b`. -/
def matchingOtherVertex {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) : Fin (2 * n) :=
  if b k = true then M.right k else M.left k

lemma matchingOtherVertex_not_mem_completion {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    matchingOtherVertex M b k ∉ (matchingCompletion M b).1 := by
  by_cases hb : b k = true
  · simp [matchingOtherVertex, hb, matchingCompletion_mem_right_iff]
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    simp [matchingOtherVertex, hb', matchingCompletion_mem_left_iff]

/-- The transposition of `[2n]` exchanging the unselected endpoints of the edges `k` and `l`. -/
noncomputable def matchingSwapEquiv {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k l : Fin n) : Fin (2 * n) ≃ Fin (2 * n) :=
  Equiv.swap (matchingOtherVertex M b k) (matchingOtherVertex M b l)

lemma matchingSwapEquiv_apply_of_mem_completion {n : ℕ}
    (M : PerfectMatching n) (b : BooleanCube n) (k l : Fin n)
    {v : Fin (2 * n)} (hv : v ∈ (matchingCompletion M b).1) :
    matchingSwapEquiv M b k l v = v := by
  have hvk : v ≠ matchingOtherVertex M b k := by
    intro heq
    exact matchingOtherVertex_not_mem_completion M b k (heq ▸ hv)
  have hvl : v ≠ matchingOtherVertex M b l := by
    intro heq
    exact matchingOtherVertex_not_mem_completion M b l (heq ▸ hv)
  simp [matchingSwapEquiv, Equiv.swap_apply_def, hvk, hvl]

/-- Transporting `M` and `b` along `matchingSwapEquiv M b k l` leaves the completion unchanged,
since the swap fixes every selected vertex. -/
lemma matchingSwap_completion_eq {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k l : Fin n) :
    matchingCompletion (matchingTransport M (matchingSwapEquiv M b k l))
        (matchingTransportCube M (matchingSwapEquiv M b k l) b) =
      matchingCompletion M b := by
  apply Subtype.ext
  rw [matchingTransport_completion_image]
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
    rw [matchingSwapEquiv_apply_of_mem_completion M b k l hu] at huv
    simpa [huv] using hu
  · intro hv
    apply Finset.mem_image.mpr
    refine ⟨v, hv, ?_⟩
    exact matchingSwapEquiv_apply_of_mem_completion M b k l hv

lemma matchingOtherVertex_mem_matchingEdge {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    matchingOtherVertex M b k ∈ matchingEdge M k := by
  by_cases hb : b k = true
  · simp [matchingOtherVertex, matchingEdge, hb]
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    simp [matchingOtherVertex, matchingEdge, hb']

lemma matchingSelectedVertex_mem_matchingEdge {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    matchingSelectedVertex M b k ∈ matchingEdge M k := by
  cases hbit : b k with
  | false =>
      simp [matchingSelectedVertex, matchingEdge, hbit]
  | true =>
      simp [matchingSelectedVertex, matchingEdge, hbit]

lemma matchingEdge_matchingTransport {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) (k : Fin n) :
    matchingEdge (matchingTransport M σ) k =
      {σ (M.left k), σ (M.right k)} := by
  by_cases hle : σ (M.left k) ≤ σ (M.right k)
  · simp [matchingEdge, matchingTransport, min_eq_left hle,
      max_eq_right hle]
  · have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
    simp [matchingEdge, matchingTransport, min_eq_right hge,
      max_eq_left hge, Finset.pair_comm]

lemma matchingSwap_other_ne {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingOtherVertex M b k ≠ matchingOtherVertex M b l := by
  intro heq
  apply (Finset.disjoint_left.mp (matchingEdge_disjoint_of_ne M hkl))
    (matchingOtherVertex_mem_matchingEdge M b k)
  simpa [heq] using matchingOtherVertex_mem_matchingEdge M b l

lemma matchingSwap_edge_same_of_ne {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l i : Fin n} (hik : i ≠ k) (hil : i ≠ l) :
    matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) i =
      matchingEdge M i := by
  rw [matchingEdge_matchingTransport]
  have hleft_k : M.left i ≠ matchingOtherVertex M b k := by
    intro heq
    have hmem : M.left i ∈ matchingEdge M k := by
      rw [heq]
      exact matchingOtherVertex_mem_matchingEdge M b k
    exact (Finset.disjoint_left.mp
      (matchingEdge_disjoint_of_ne M (k := i) (l := k) hik))
      (by simp [matchingEdge]) hmem
  have hright_k : M.right i ≠ matchingOtherVertex M b k := by
    intro heq
    have hmem : M.right i ∈ matchingEdge M k := by
      rw [heq]
      exact matchingOtherVertex_mem_matchingEdge M b k
    exact (Finset.disjoint_left.mp
      (matchingEdge_disjoint_of_ne M (k := i) (l := k) hik))
      (by simp [matchingEdge]) hmem
  have hleft_l : M.left i ≠ matchingOtherVertex M b l := by
    intro heq
    have hmem : M.left i ∈ matchingEdge M l := by
      rw [heq]
      exact matchingOtherVertex_mem_matchingEdge M b l
    exact (Finset.disjoint_left.mp
      (matchingEdge_disjoint_of_ne M (k := i) (l := l) hil))
      (by simp [matchingEdge]) hmem
  have hright_l : M.right i ≠ matchingOtherVertex M b l := by
    intro heq
    have hmem : M.right i ∈ matchingEdge M l := by
      rw [heq]
      exact matchingOtherVertex_mem_matchingEdge M b l
    exact (Finset.disjoint_left.mp
      (matchingEdge_disjoint_of_ne M (k := i) (l := l) hil))
      (by simp [matchingEdge]) hmem
  simp [matchingSwapEquiv, Equiv.swap_apply_def, hleft_k, hright_k,
    hleft_l, hright_l]
  rfl

lemma matchingSelectedVertex_ne_otherVertex {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    matchingSelectedVertex M b k ≠ matchingOtherVertex M b k := by
  by_cases hb : b k = true
  · simp [matchingSelectedVertex, matchingOtherVertex, hb,
      ne_of_lt (M.left_lt_right k)]
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    simp [matchingSelectedVertex, matchingOtherVertex, hb',
      (ne_of_lt (M.left_lt_right k)).symm]

lemma matchingSwap_selected_at_left {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k =
      {matchingSelectedVertex M b k, matchingOtherVertex M b l} := by
  rw [matchingEdge_matchingTransport]
  have hsel_k : matchingSelectedVertex M b k ≠
      matchingOtherVertex M b k := matchingSelectedVertex_ne_otherVertex M b k
  have hsel_l : matchingSelectedVertex M b k ≠
      matchingOtherVertex M b l := by
    intro heq
    exact (Finset.disjoint_left.mp (matchingEdge_disjoint_of_ne M hkl))
      (matchingSelectedVertex_mem_matchingEdge M b k) (by
        rw [heq]
        exact matchingOtherVertex_mem_matchingEdge M b l)
  by_cases hb : b k = true
  · by_cases hl : b l = true
    · have hsel_l' : M.left k ≠ M.right l := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb, hl] using hsel_l
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb, hl, ne_of_lt (M.left_lt_right k), hsel_l',
        Finset.pair_comm]
    · have hl' : b l = false := Bool.eq_false_of_ne_true hl
      have hsel_l' : M.left k ≠ M.left l := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb, hl'] using hsel_l
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb, hl', ne_of_lt (M.left_lt_right k), hsel_l',
        Finset.pair_comm]
  · have hb' : b k = false := Bool.eq_false_of_ne_true hb
    by_cases hl : b l = true
    · have hsel_l' : M.right k ≠ M.right l := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb', hl] using hsel_l
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb', hl,
        (ne_of_lt (M.left_lt_right k)).symm, hsel_l', Finset.pair_comm]
    · have hl' : b l = false := Bool.eq_false_of_ne_true hl
      have hsel_l' : M.right k ≠ M.left l := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb', hl'] using hsel_l
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb', hl',
        (ne_of_lt (M.left_lt_right k)).symm, hsel_l', Finset.pair_comm]

lemma matchingSwap_selected_at_right {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) l =
      {matchingSelectedVertex M b l, matchingOtherVertex M b k} := by
  rw [matchingEdge_matchingTransport]
  have hsel_l : matchingSelectedVertex M b l ≠
      matchingOtherVertex M b l := matchingSelectedVertex_ne_otherVertex M b l
  have hsel_k : matchingSelectedVertex M b l ≠
      matchingOtherVertex M b k := by
    intro heq
    exact (Finset.disjoint_left.mp (matchingEdge_disjoint_of_ne M hkl.symm))
      (matchingSelectedVertex_mem_matchingEdge M b l) (by
        rw [heq]
        exact matchingOtherVertex_mem_matchingEdge M b k)
  by_cases hb : b l = true
  · by_cases hk : b k = true
    · have hsel_k' : M.left l ≠ M.right k := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb, hk] using hsel_k
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb, hk, ne_of_lt (M.left_lt_right l), hsel_k',
        Finset.pair_comm]
    · have hk' : b k = false := Bool.eq_false_of_ne_true hk
      have hsel_k' : M.left l ≠ M.left k := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb, hk'] using hsel_k
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb, hk', ne_of_lt (M.left_lt_right l), hsel_k']
  · have hb' : b l = false := Bool.eq_false_of_ne_true hb
    by_cases hk : b k = true
    · have hsel_k' : M.right l ≠ M.right k := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb', hk] using hsel_k
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb', hk,
        (ne_of_lt (M.left_lt_right l)).symm, hsel_k', Finset.pair_comm]
    · have hk' : b k = false := Bool.eq_false_of_ne_true hk
      have hsel_k' : M.right l ≠ M.left k := by
        simpa [matchingSelectedVertex, matchingOtherVertex, hb', hk'] using hsel_k
      simp [matchingSwapEquiv, Equiv.swap_apply_def, matchingSelectedVertex,
        matchingOtherVertex, hb', hk',
        (ne_of_lt (M.left_lt_right l)).symm, hsel_k', Finset.pair_comm]

lemma matchingSwap_old_edge_not_mem {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingEdge M k ∉
      matchingEdges (matchingTransport M (matchingSwapEquiv M b k l)) := by
  intro he
  have hnew := matchingSwap_selected_at_left M b hkl
  have hmem : matchingSelectedVertex M b k ∈
      matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k := by
    rw [hnew]
    simp
  have hold : matchingSelectedVertex M b k ∈ matchingEdge M k :=
    matchingSelectedVertex_mem_matchingEdge M b k
  have hnewmem : matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k ∈
      matchingEdges (matchingTransport M (matchingSwapEquiv M b k l)) := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have heq : matchingEdge M k =
      matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k := by
    exact matchingEdges_eq_of_mem_of_common_vertex
      (matchingTransport M (matchingSwapEquiv M b k l)) he hnewmem hold hmem
  have hother_mem := matchingOtherVertex_mem_matchingEdge M b k
  rw [heq] at hother_mem
  rw [hnew] at hother_mem
  have hcases : matchingOtherVertex M b k = matchingSelectedVertex M b k ∨
      matchingOtherVertex M b k = matchingOtherVertex M b l := by
    simpa using hother_mem
  rcases hcases with hcases | hcases
  · exact matchingSelectedVertex_ne_otherVertex M b k hcases.symm
  · exact matchingSwap_other_ne M b hkl hcases

lemma matchingSwap_new_edge_not_mem {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k ∉
      matchingEdges M := by
  intro he
  have hnew := matchingSwap_selected_at_left M b hkl
  have hmem : matchingSelectedVertex M b k ∈ matchingEdge M k :=
    matchingSelectedVertex_mem_matchingEdge M b k
  have hold : matchingSelectedVertex M b k ∈
      matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k := by
    rw [hnew]
    simp
  have holdmem : matchingEdge M k ∈ matchingEdges M := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hnewmem : matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k ∈
      matchingEdges (matchingTransport M (matchingSwapEquiv M b k l)) := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have heq : matchingEdge M k =
      matchingEdge (matchingTransport M (matchingSwapEquiv M b k l)) k := by
    exact matchingEdges_eq_of_mem_of_common_vertex M holdmem he hmem hold
  exact matchingSwap_old_edge_not_mem M b hkl (by simpa [heq] using hnewmem)

/-- For `k ≠ l`, the matching obtained by swapping the unselected endpoints of edges `k` and `l` is
adjacent to `M`: each edge set has exactly two edges not in the other. -/
lemma matchingSwap_adjacent {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) {k l : Fin n} (hkl : k ≠ l) :
    matchingAdjacent M (matchingTransport M (matchingSwapEquiv M b k l)) := by
  classical
  let N := matchingTransport M (matchingSwapEquiv M b k l)
  change matchingAdjacent M N
  have hdiff_subset : matchingEdges M \ matchingEdges N ⊆
      {matchingEdge M k, matchingEdge M l} := by
    intro e he
    have heM : e ∈ matchingEdges M := (Finset.mem_sdiff.mp he).1
    have heN : e ∉ matchingEdges N := (Finset.mem_sdiff.mp he).2
    obtain ⟨i, hi⟩ := matchingEdge_exists_of_mem_matchingEdges M heM
    by_cases hik : i = k
    · have hcases : e = matchingEdge M k ∨ e = matchingEdge M l := by
        left
        simpa [hik] using hi.symm
      simpa using hcases
    by_cases hil : i = l
    · have hcases : e = matchingEdge M k ∨ e = matchingEdge M l := by
        right
        simpa [hil] using hi.symm
      simpa using hcases
    have hsame : matchingEdge N i = matchingEdge M i := by
      simpa [N] using matchingSwap_edge_same_of_ne M b hik hil
    apply False.elim
    apply heN
    rw [← hi, ← hsame]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hdiff_superset : {matchingEdge M k, matchingEdge M l} ⊆
      matchingEdges M \ matchingEdges N := by
    intro e he
    have hecases : e = matchingEdge M k ∨ e = matchingEdge M l := by
      simpa using he
    rcases hecases with heq | heq
    · subst e
      exact Finset.mem_sdiff.mpr ⟨
        Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
        by simpa [N] using matchingSwap_old_edge_not_mem M b hkl⟩
    · subst e
      exact Finset.mem_sdiff.mpr ⟨
        Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
        by simpa [N, matchingSwapEquiv, Equiv.swap_comm] using
          matchingSwap_old_edge_not_mem M b hkl.symm⟩
  have hdiff_eq : matchingEdges M \ matchingEdges N =
      {matchingEdge M k, matchingEdge M l} :=
    Finset.Subset.antisymm hdiff_subset hdiff_superset
  have hedge_ne : matchingEdge M k ≠ matchingEdge M l := by
    intro heq
    exact hkl (matchingEdge_injective M heq)
  have hpair_card : ({matchingEdge M k, matchingEdge M l} :
      Finset (Finset (Fin (2 * n)))).card = 2 := by
    simp [hedge_ne]
  have hdiff_card : (matchingEdges M \ matchingEdges N).card = 2 := by
    rw [hdiff_eq]
    exact hpair_card
  have hcard₁ := Finset.card_inter_add_card_sdiff (matchingEdges M) (matchingEdges N)
  have hcard₂ := Finset.card_inter_add_card_sdiff (matchingEdges N) (matchingEdges M)
  rw [matchingEdges_card M] at hcard₁
  rw [matchingEdges_card N] at hcard₂
  have hreverse_card : (matchingEdges N \ matchingEdges M).card = 2 := by
    rw [← Finset.inter_comm] at hcard₂
    omega
  exact ⟨hdiff_card, hreverse_card⟩

end Slice.LowDegreeTest
