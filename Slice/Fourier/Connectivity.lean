import Slice.Fourier.DegreeSubspaceDim

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Johnson graph connectivity

The Johnson graph `J(m,k)` has the `k`-subsets of `{0,...,m-1}` as vertices, with edges between
subsets that differ by a single element swap. Any two `k`-subsets are joined by a path of swaps,
proved by induction on the symmetric difference; in the form used here, a function on the slice
that is unchanged by every swap is constant (`johnson_graph_connected`).
-/

/-- `S` and `T` have an element `a ∈ S \ T` and an element `b ∈ T \ S`, i.e. `S ≠ T`.
This holds for every pair of distinct `k`-sets, not only for pairs differing by one swap. -/
def SliceAdjacent (S T : Slice m k) : Prop :=
  ∃ a b : Fin m, a ∈ (S : Finset _) ∧ a ∉ (T : Finset _) ∧
                 b ∉ (S : Finset _) ∧ b ∈ (T : Finset _)

/-- The number `|S \ T|` of elements of `S` outside `T`; for two `k`-sets this is half the size
of their symmetric difference, and it measures their distance in the Johnson graph. -/
def sliceSymmDiff (S T : Slice m k) : ℕ :=
  ((S : Finset (Fin m)) \ (T : Finset (Fin m))).card

/-- `|S \ T| = |T \ S|` for two `k`-sets. -/
lemma sliceSymmDiff_symm (S T : Slice m k) : sliceSymmDiff S T = sliceSymmDiff T S := by
  unfold sliceSymmDiff
  have hS : (↑S : Finset (Fin m)).card = k := Slice.card_coe S
  have hT : (↑T : Finset (Fin m)).card = k := Slice.card_coe T
  -- |S \ T| = |S| - |S ∩ T| and |T \ S| = |T| - |S ∩ T|
  have h1 : ((↑S : Finset (Fin m)) \ (↑T : Finset (Fin m))).card = k - ((↑S : Finset (Fin m)) ∩ (↑T : Finset (Fin m))).card := by
    rw [Finset.card_sdiff]
    rw [hS, Finset.inter_comm]
  have h2 : ((↑T : Finset (Fin m)) \ (↑S : Finset (Fin m))).card = k - ((↑S : Finset (Fin m)) ∩ (↑T : Finset (Fin m))).card := by
    rw [Finset.card_sdiff]
    rw [hT]
  rw [h1, h2]

/-- If `S ≠ T`, then `|S \ T| > 0`. -/
lemma sliceSymmDiff_pos_of_ne (S T : Slice m k) (h : S ≠ T) : 0 < sliceSymmDiff S T := by
  unfold sliceSymmDiff
  by_contra h_zero
  push Not at h_zero
  have h_eq : ((↑S : Finset (Fin m)) \ (↑T : Finset (Fin m))).card = 0 := by omega
  rw [Finset.card_eq_zero] at h_eq
  have hST : (↑S : Finset (Fin m)) ⊆ (↑T : Finset (Fin m)) := Finset.sdiff_eq_empty_iff_subset.mp h_eq
  have hS : (↑S : Finset (Fin m)).card = k := Slice.card_coe S
  have hT : (↑T : Finset (Fin m)).card = k := Slice.card_coe T
  have h_finset_eq := Finset.eq_of_subset_of_card_le hST (by omega : (↑T : Finset (Fin m)).card ≤ (↑S : Finset (Fin m)).card)
  have : S = T := Subtype.ext h_finset_eq
  exact h this

/-- If `|S \ T| > 0`, there are `a ∈ S \ T` and `b ∈ T \ S`, so swapping `a` for `b` in `S`
moves towards `T`. -/
lemma exists_swap_elements (S T : Slice m k) (h : 0 < sliceSymmDiff S T) :
    ∃ a b : Fin m, a ∈ (S : Finset _) ∧ a ∉ (T : Finset _) ∧
                   b ∉ (S : Finset _) ∧ b ∈ (T : Finset _) := by
  unfold sliceSymmDiff at h
  have h_nonempty : ((↑S : Finset (Fin m)) \ (↑T : Finset (Fin m))).Nonempty :=
    Finset.card_pos.mp h
  obtain ⟨a, ha⟩ := h_nonempty
  simp only [Finset.mem_sdiff] at ha
  have h_symm : 0 < sliceSymmDiff T S := by
    rw [sliceSymmDiff_symm]; exact h
  unfold sliceSymmDiff at h_symm
  have h_nonempty' : ((↑T : Finset (Fin m)) \ (↑S : Finset (Fin m))).Nonempty :=
    Finset.card_pos.mp h_symm
  obtain ⟨b, hb⟩ := h_nonempty'
  simp only [Finset.mem_sdiff] at hb
  exact ⟨a, b, ha.1, ha.2, hb.2, hb.1⟩

/-- Swapping some `a ∈ S \ T` for some `b ∈ T \ S` reduces `|S \ T|` by one. -/
lemma sliceSymmDiff_step (S T : Slice m k) (a b : Fin m)
    (ha_in_S : a ∈ (S : Finset _)) (ha_not_T : a ∉ (T : Finset _))
    (hb_not_S : b ∉ (S : Finset _)) (hb_in_T : b ∈ (T : Finset _)) :
    sliceSymmDiff (Slice.swap S a ha_in_S b hb_not_S) T < sliceSymmDiff S T := by
  unfold sliceSymmDiff
  -- After the swap `S' = (S \ {a}) ∪ {b}` with `b ∈ T` and `a ∈ S \ T`, we have
  -- `S' \ T = (S \ T) \ {a}`.
  have hb_not_erase : b ∉ (↑S : Finset (Fin m)).erase a := by
    simp only [Finset.mem_erase]
    exact fun ⟨_, h⟩ => hb_not_S h
  have hS' : ((Slice.swap S a ha_in_S b hb_not_S) : Finset (Fin m)) =
      ((↑S : Finset (Fin m)).erase a).cons b hb_not_erase := by
    simp only [Slice.swap]
    exact (Finset.cons_eq_insert _ _ hb_not_erase).symm
  have h_sdiff : ((Slice.swap S a ha_in_S b hb_not_S) : Finset (Fin m)) \ (↑T : Finset (Fin m)) =
      ((↑S : Finset (Fin m)) \ (↑T : Finset (Fin m))).erase a := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, hS', Finset.mem_cons]
    constructor
    · intro ⟨hx_in, hx_not_T⟩
      rcases hx_in with rfl | hx_erase
      · exact absurd hb_in_T hx_not_T
      · exact ⟨hx_erase.1, hx_erase.2, hx_not_T⟩
    · intro ⟨hx_ne_a, hx_in_S, hx_not_T⟩
      constructor
      · right; exact ⟨hx_ne_a, hx_in_S⟩
      · exact hx_not_T
  rw [h_sdiff]
  have ha_in_sdiff : a ∈ (↑S : Finset (Fin m)) \ (↑T : Finset (Fin m)) := by
    simp only [Finset.mem_sdiff]; exact ⟨ha_in_S, ha_not_T⟩
  exact Finset.card_erase_lt_of_mem ha_in_sdiff

/-- Johnson graph connectivity: a function on `Slice m k` that is unchanged by every single
element swap is constant. -/
theorem johnson_graph_connected (m k : ℕ)
    (f : Slice m k → ℝ)
    (h_adj : ∀ S : Slice m k, ∀ a b : Fin m,
      ∀ (ha : a ∈ (S : Finset _)) (hb : b ∉ (S : Finset _)),
      f S = f (Slice.swap S a ha b hb)) :
    ∀ S T : Slice m k, f S = f T := by
  intro S T
  -- Strong induction on `|S \ T|`; swap one element of `S \ T` for one of `T \ S`.
  induction h_ind : sliceSymmDiff S T using Nat.strong_induction_on generalizing S T with
  | _ d ih =>
    by_cases hST : S = T
    · rw [hST]
    · have h_pos : 0 < d := by rw [← h_ind]; exact sliceSymmDiff_pos_of_ne S T hST
      obtain ⟨a, b, ha_S, ha_not_T, hb_not_S, hb_T⟩ := exists_swap_elements S T (by rw [h_ind]; exact h_pos)
      let S' := Slice.swap S a ha_S b hb_not_S
      have hf_step : f S = f S' := h_adj S a b ha_S hb_not_S
      have h_lt : sliceSymmDiff S' T < d := by
        rw [← h_ind]
        exact sliceSymmDiff_step S T a b ha_S ha_not_T hb_not_S hb_T
      have hf_ih : f S' = f T := ih (sliceSymmDiff S' T) h_lt S' T rfl
      rw [hf_step, hf_ih]



end Slice.Fourier
