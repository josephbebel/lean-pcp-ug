import Hardness.BhangaleKhot.Sampling

/-!
# Bhangale–Khot: weighted list decoding for Unique Games

The rounding step shared by the soundness proofs of the §4 (Austrin–Khot–Safra, AKS) and §6
(Austrin–Mossel) reductions, in the weighted setting of `Hardness.BhangaleKhot.UGInstance`.

Every left vertex `a` carries a candidate list `LA a ⊆ [L]` of size `≤ KA` and every right
vertex `b` a list `LB b` of size `≤ KB`.  An edge `e` is *list-good* if some `i ∈ LB (right e)`
has `perm e i ∈ LA (left e)`; `listGoodMass` is the edge weight of the list-good edges.

* `exists_labeling_of_lists`: picking every label uniformly from its list satisfies each
  list-good edge with probability `≥ 1/(KA·KB)`, so some labeling has
  `val ≥ listGoodMass / (KA · KB)`.

The right vertex type `B` need not be finite: only the finitely many right endpoints of edges are
randomized.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Decoding

open UniqueGames.DKKMS BhangaleKhot

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- The weight of the edges `e` with some `i ∈ LB (right e)` such that `perm e i ∈ LA (left e)`. -/
def listGoodMass (LA : A → Finset (Fin L)) (LB : B → Finset (Fin L)) : ℝ :=
  ∑ e ∈ G.game.edges,
    if ∃ i ∈ LB (G.game.right e), G.perm e i ∈ LA (G.game.left e) then G.game.weight e else 0

theorem listGoodMass_nonneg (LA : A → Finset (Fin L)) (LB : B → Finset (Fin L)) :
    0 ≤ listGoodMass G LA LB := by
  classical
  unfold listGoodMass
  refine Finset.sum_nonneg fun e he => ?_
  split_ifs
  · exact G.game.weight_nonneg e he
  · exact le_rfl

/-- The list `s`, replaced by `{i0}` when it is empty. -/
def padList (i0 : Fin L) (s : Finset (Fin L)) : Finset (Fin L) :=
  open Classical in if s.Nonempty then s else {i0}

theorem padList_nonempty (i0 : Fin L) (s : Finset (Fin L)) : (padList i0 s).Nonempty := by
  classical
  unfold padList
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

theorem subset_padList (i0 : Fin L) (s : Finset (Fin L)) : s ⊆ padList i0 s := by
  classical
  unfold padList
  split_ifs with h
  · exact le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; exact Finset.empty_subset _

theorem card_padList_le (i0 : Fin L) (s : Finset (Fin L)) {K : ℕ} (hK : 1 ≤ K)
    (hs : s.card ≤ K) : (padList i0 s).card ≤ K := by
  classical
  unfold padList
  split_ifs with h
  · exact hs
  · simpa using hK

/-- Counting form of the probability that a uniformly random element of `piFinset s` takes the
value `x ∈ s i` at `i`: `|piFinset s| = |s i| · |{f ∈ piFinset s | f i = x}|`. -/
theorem card_piFinset_le_mul_card_filter {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : ι → Finset κ) (i : ι) {x : κ} (hx : x ∈ s i) :
    ((Fintype.piFinset s).card : ℝ)
      = ((s i).card : ℝ) * (((Fintype.piFinset s).filter fun f => f i = x).card : ℝ) := by
  rw [Fintype.card_filter_piFinset_eq_of_mem s i hx, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun j => (s j).card) (Finset.mem_univ i)]
  push_cast
  ring

open Classical in
/-- **Weighted list decoding.**  If the list-good edges have positive weight, some labeling
satisfies at least a `1/(KA·KB)` fraction of their weight. -/
theorem exists_labeling_of_lists [Fintype A] (LA : A → Finset (Fin L)) (LB : B → Finset (Fin L))
    {KA KB : ℕ} (hA : ∀ a, (LA a).card ≤ KA) (hB : ∀ b, (LB b).card ≤ KB)
    (hpos : 0 < listGoodMass G LA LB) :
    ∃ c : G.Labeling, listGoodMass G LA LB / ((KA : ℝ) * KB) ≤ G.val c := by
  -- a good edge exists; it provides a label and nonempty lists
  obtain ⟨e₀, he₀, hgood₀⟩ : ∃ e ∈ G.game.edges,
      ∃ i ∈ LB (G.game.right e), G.perm e i ∈ LA (G.game.left e) := by
    by_contra hno
    push_neg at hno
    have : listGoodMass G LA LB = 0 := by
      unfold listGoodMass
      refine Finset.sum_eq_zero fun e he => ?_
      rw [if_neg]
      rintro ⟨i, hi, hi'⟩
      exact hno e he i hi hi'
    linarith
  obtain ⟨i0, hi0B, hi0A⟩ := hgood₀
  have hKA : 1 ≤ KA := le_trans (Finset.card_pos.2 ⟨_, hi0A⟩) (hA _)
  have hKB : 1 ≤ KB := le_trans (Finset.card_pos.2 ⟨_, hi0B⟩) (hB _)
  -- the finitely many relevant right vertices
  set Bs : Finset B := G.game.edges.image G.game.right with hBs
  let T := {b : B // b ∈ Bs}
  let LA' : A → Finset (Fin L) := fun a => padList i0 (LA a)
  let LB' : T → Finset (Fin L) := fun b => padList i0 (LB b.1)
  let PA := Fintype.piFinset LA'
  let PB := Fintype.piFinset LB'
  let mk : (A → Fin L) × (T → Fin L) → G.Labeling := fun c =>
    ⟨c.1, fun b => if h : b ∈ Bs then c.2 ⟨b, h⟩ else i0⟩
  have hPA : PA.Nonempty := Fintype.piFinset_nonempty.2 fun a => padList_nonempty _ _
  have hPB : PB.Nonempty := Fintype.piFinset_nonempty.2 fun b => padList_nonempty _ _
  have hPAc : (0 : ℝ) < PA.card := by exact_mod_cast hPA.card_pos
  have hPBc : (0 : ℝ) < PB.card := by exact_mod_cast hPB.card_pos
  have hKpos : (0 : ℝ) < (KA : ℝ) * KB := by
    have : (1 : ℝ) ≤ KA := by exact_mod_cast hKA
    have : (1 : ℝ) ≤ KB := by exact_mod_cast hKB
    positivity
  -- per-edge count
  have hedge : ∀ e ∈ G.game.edges,
      (if ∃ i ∈ LB (G.game.right e), G.perm e i ∈ LA (G.game.left e) then G.game.weight e
        else 0) * ((PA.card : ℝ) * PB.card / ((KA : ℝ) * KB))
      ≤ ∑ c ∈ PA ×ˢ PB, G.game.weight e *
          (if G.game.Satisfies (mk c) e then (1 : ℝ) else 0) := by
    intro e he
    have hw := G.game.weight_nonneg e he
    split_ifs with hg
    · obtain ⟨i, hiB, hiA⟩ := hg
      have hbmem : G.game.right e ∈ Bs := Finset.mem_image_of_mem _ he
      set b : T := ⟨G.game.right e, hbmem⟩
      set a := G.game.left e
      have hiB' : i ∈ LB' b := subset_padList _ _ hiB
      have hiA' : G.perm e i ∈ LA' a := subset_padList _ _ hiA
      set FA := PA.filter fun f => f a = G.perm e i
      set FB := PB.filter fun f => f b = i
      have hcA := card_piFinset_le_mul_card_filter LA' a hiA'
      have hcB := card_piFinset_le_mul_card_filter LB' b hiB'
      have hLA : ((LA' a).card : ℝ) ≤ KA := by
        exact_mod_cast card_padList_le i0 (LA a) hKA (hA a)
      have hLB : ((LB' b).card : ℝ) ≤ KB := by
        exact_mod_cast card_padList_le i0 (LB b.1) hKB (hB b.1)
      have hsub : FA ×ˢ FB ⊆ (PA ×ˢ PB).filter fun c => G.game.Satisfies (mk c) e := by
        intro c hc
        rcases Finset.mem_product.1 hc with ⟨h1, h2⟩
        rw [Finset.mem_filter] at h1 h2 ⊢
        refine ⟨Finset.mem_product.2 ⟨h1.1, h2.1⟩, ?_⟩
        rw [UGInstance.satisfies_iff]
        show G.perm e (if h : G.game.right e ∈ Bs then c.2 ⟨G.game.right e, h⟩ else i0)
          = c.1 (G.game.left e)
        rw [dif_pos hbmem, h1.2]
        exact congrArg (G.perm e) h2.2
      have hcount : ((FA.card : ℝ) * FB.card)
          ≤ (((PA ×ˢ PB).filter fun c => G.game.Satisfies (mk c) e).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Finset.card_product] at this
        exact_mod_cast this
      have hsum : ∑ c ∈ PA ×ˢ PB, G.game.weight e *
          (if G.game.Satisfies (mk c) e then (1 : ℝ) else 0)
          = G.game.weight e *
            (((PA ×ˢ PB).filter fun c => G.game.Satisfies (mk c) e).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
      rw [hsum]
      refine mul_le_mul_of_nonneg_left ?_ hw
      refine le_trans ?_ hcount
      have hFA0 : (0 : ℝ) ≤ FA.card := Nat.cast_nonneg _
      have hFB0 : (0 : ℝ) ≤ FB.card := Nat.cast_nonneg _
      have hA1 : (PA.card : ℝ) ≤ KA * FA.card := by
        rw [hcA]; exact mul_le_mul_of_nonneg_right hLA hFA0
      have hB1 : (PB.card : ℝ) ≤ KB * FB.card := by
        rw [hcB]; exact mul_le_mul_of_nonneg_right hLB hFB0
      rw [div_le_iff₀ hKpos]
      calc (PA.card : ℝ) * PB.card ≤ (KA * FA.card) * (KB * FB.card) :=
            mul_le_mul hA1 hB1 hPBc.le (by positivity)
        _ = FA.card * FB.card * (KA * KB) := by ring
    · rw [zero_mul]
      exact Finset.sum_nonneg fun c _ => mul_nonneg hw (by split_ifs <;> norm_num)
  -- sum over edges
  have htotal : ∑ _c ∈ PA ×ˢ PB, listGoodMass G LA LB / ((KA : ℝ) * KB)
      ≤ ∑ c ∈ PA ×ˢ PB, G.val (mk c) := by
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    have h1 : ((PA.card * PB.card : ℕ) : ℝ) * (listGoodMass G LA LB / ((KA : ℝ) * KB))
        = ∑ e ∈ G.game.edges,
            (if ∃ i ∈ LB (G.game.right e), G.perm e i ∈ LA (G.game.left e) then
              G.game.weight e else 0) * ((PA.card : ℝ) * PB.card / ((KA : ℝ) * KB)) := by
      unfold listGoodMass
      rw [Finset.sum_div, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    have h2 : ∑ c ∈ PA ×ˢ PB, G.val (mk c)
        = ∑ e ∈ G.game.edges, ∑ c ∈ PA ×ˢ PB, G.game.weight e *
            (if G.game.Satisfies (mk c) e then (1 : ℝ) else 0) := by
      unfold UGInstance.val WeightedGame.value wexp
      rw [Finset.sum_comm]
    rw [h1, h2]
    exact Finset.sum_le_sum hedge
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (hPA.product hPB) htotal
  exact ⟨mk c, hc⟩

end Hardness.BhangaleKhot.Decoding
