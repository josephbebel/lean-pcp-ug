import PCP.RobustLTC.Proximity

/-!
# The robustness upper bound `α ≤ 1` for Tanner testers

This file formalizes Proposition 2.4 of Ben-Sasson–Sudan, "Robust locally testable codes and
products of codes" (arXiv:cs/0408066v1), for Tanner testers with a fixed query count `t`. Each
right vertex contributes one test with `t` queries, so the paper's coordinate weight is the
uniform average over right vertices and query slots of the incidence indicator. The proof tests
the unit word at a coordinate `i` of weight at most `1 / |Left|`: its relative distance to the
code is exactly `1 / |Left|`, and its expected local distance is at most the weight of `i`, so
`α ≤ 1`.
-/

namespace PCP.RobustLTC
section
namespace CBound

open scoped BigOperators
open OrderedBipartiteGraph

noncomputable section

variable {F Left Right : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Left] [DecidableEq Left] [Nonempty Left]
  [Fintype Right] [Nonempty Right]
  {t : ℕ} [Nonempty (Fin t)]

/-! ### The paper's coordinate weights for a fixed query count -/

/-- The unit word supported at one left coordinate. -/
def unitWord (i : Left) : Word Left F :=
  fun j => if j = i then 1 else 0

/-- The coordinate weight of `i` for a fixed query count: the fraction of pairs (right vertex,
query slot) whose query is `i`. -/
def queryWeight (G : OrderedBipartiteGraph Left Right t) (i : Left) : ℝ :=
  Probability.avg (fun p : Right × Fin t =>
    if G.neighborhood p.1 p.2 = i then (1 : ℝ) else 0)

omit [Nonempty Left] in
/-- Every query slot contributes to exactly one left-coordinate weight. -/
theorem queryWeight_sum (G : OrderedBipartiteGraph Left Right t) :
    ∑ i : Left, queryWeight G i = 1 := by
  unfold queryWeight
  rw [← Probability.avg_sum_comm]
  simp [Finset.sum_ite_eq]
  simpa using (Probability.avg_const (α := Right × Fin t) (1 : ℝ))

/-- Some left coordinate has weight at most the uniform average weight. -/
theorem exists_queryWeight_le_inv_card
    (G : OrderedBipartiteGraph Left Right t) :
    ∃ i : Left, queryWeight G i ≤ 1 / (Fintype.card Left : ℝ) := by
  classical
  by_contra hnone
  have hpoint : ∀ i : Left, 1 / (Fintype.card Left : ℝ) < queryWeight G i := by
    intro i
    apply lt_of_not_ge
    intro hle
    exact hnone ⟨i, hle⟩
  have hstrict :
      ∑ i : Left, (1 / (Fintype.card Left : ℝ)) <
        ∑ i : Left, queryWeight G i := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i hi
    exact hpoint i
  have hconst : ∑ i : Left, (1 / (Fintype.card Left : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul]
    have hcard : (Fintype.card Left : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Left ≠ 0)
    field_simp
  rw [hconst, queryWeight_sum] at hstrict
  exact (lt_irrefl 1 hstrict)

/-! ### The local cost of the unit word -/

omit [Fintype F] [Fintype Left] [Nonempty Left] [Fintype Right]
    [Nonempty Right] [Nonempty (Fin t)] in
theorem unitView_hammingDistance
    (G : OrderedBipartiteGraph Left Right t) (i : Left) (j : Right) :
    hammingDistance (OrderedBipartiteGraph.view G (unitWord i) j)
        (0 : Word (Fin t) F) =
      Finset.card ((Finset.univ : Finset (Fin t)).filter
        (fun q => G.neighborhood j q = i)) := by
  unfold hammingDistance OrderedBipartiteGraph.view unitWord
  simp

omit [Fintype F] [Fintype Left] [Nonempty Left] [Fintype Right]
    [Nonempty Right] [Nonempty (Fin t)] in
theorem unitView_relativeDistance
    (G : OrderedBipartiteGraph Left Right t) (i : Left) (j : Right) :
    relativeDistance (OrderedBipartiteGraph.view G (unitWord i) j)
        (0 : Word (Fin t) F) =
      ((Finset.card ((Finset.univ : Finset (Fin t)).filter
        (fun q => G.neighborhood j q = i)) : ℝ) /
        (Fintype.card (Fin t) : ℝ)) := by
  unfold relativeDistance
  rw [unitView_hammingDistance]

omit [Fintype F] [Fintype Left] [Nonempty Left] in
theorem unitRelativeDistance_avg_eq_queryWeight
    (G : OrderedBipartiteGraph Left Right t) (i : Left) :
    Probability.avg (fun j : Right =>
      relativeDistance (OrderedBipartiteGraph.view G (unitWord i) j)
        (0 : Word (Fin t) F)) = queryWeight G i := by
  unfold queryWeight
  rw [Probability.avg_product_right_eq_avg_sum_div
    (f := fun j : Right => fun q : Fin t =>
      if G.neighborhood j q = i then (1 : ℝ) else 0)]
  simp_rw [unitView_relativeDistance]
  simp only [Fintype.card_fin]
  have hcount (j : Right) :
      ((Finset.card ((Finset.univ : Finset (Fin t)).filter
        (fun q => G.neighborhood j q = i)) : ℝ)) =
        ∑ q : Fin t, if G.neighborhood j q = i then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    norm_num
  calc
    Probability.avg (fun j : Right =>
        (Finset.card ((Finset.univ : Finset (Fin t)).filter
          (fun q => G.neighborhood j q = i)) : ℝ) / (t : ℝ)) =
        Probability.avg (fun j : Right =>
          (1 / (t : ℝ)) *
            (Finset.card ((Finset.univ : Finset (Fin t)).filter
              (fun q => G.neighborhood j q = i)) : ℝ)) := by
      congr 1
      funext j
      ring
    _ = (1 / (t : ℝ)) *
        Probability.avg (fun j : Right =>
          (Finset.card ((Finset.univ : Finset (Fin t)).filter
            (fun q => G.neighborhood j q = i)) : ℝ)) := by
      rw [Probability.avg_mul_left]
    _ = (1 / (t : ℝ)) *
        Probability.avg (fun j : Right =>
          ∑ q : Fin t, if G.neighborhood j q = i then (1 : ℝ) else 0) := by
      congr 2
      funext j
      rw [hcount]
    _ = Probability.avg (fun j : Right =>
          ∑ q : Fin t, if G.neighborhood j q = i then (1 : ℝ) else 0) / (t : ℝ) := by
      ring

omit [Fintype Left] [Nonempty Left] in
/-- The expected local distance of the unit word is bounded by its incidence
weight, using the zero local codeword as the comparison word. -/
theorem expectedRobustness_unit_le_queryWeight
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (hzero : (0 : Word (Fin t) F) ∈ C) (i : Left) :
    expectedRobustness G C (unitWord i) ≤ queryWeight G i := by
  unfold expectedRobustness
  calc
    Probability.avg (fun j : Right =>
        distanceToCode C (OrderedBipartiteGraph.view G (unitWord i) j)) ≤
        Probability.avg (fun j : Right =>
          relativeDistance (OrderedBipartiteGraph.view G (unitWord i) j)
            (0 : Word (Fin t) F)) := by
      apply Probability.avg_le_avg
      intro j
      exact distanceToCode_le hzero
    _ = queryWeight G i := unitRelativeDistance_avg_eq_queryWeight G i

/-! ### Global distance of the unit word -/

omit [Fintype F] [Nonempty Left] in
theorem unit_hammingDistance_zero (i : Left) :
    hammingDistance (unitWord i) (0 : Word Left F) = 1 := by
  unfold hammingDistance
  have hfilter :
      (Finset.univ : Finset Left).filter (fun x => x = i) = {i} := by
    ext x
    simp
  simp [unitWord, hfilter]

omit [Fintype F] [Nonempty Left] in
theorem unit_relativeDistance_zero (i : Left) :
    relativeDistance (unitWord i) (0 : Word Left F) =
      1 / (Fintype.card Left : ℝ) := by
  unfold relativeDistance
  rw [unit_hammingDistance_zero]
  norm_num

omit [Fintype F] [DecidableEq F] [Fintype Left] [DecidableEq Left]
    [Nonempty Left] [Nonempty Right] [Nonempty (Fin t)] in
theorem zero_mem_tannerProduct
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (hzero : (0 : Word (Fin t) F) ∈ C) :
    (0 : Word Left F) ∈ tannerProduct G C := by
  intro j
  change (fun q : Fin t => (0 : Word Left F) (G.neighborhood j q)) ∈ C
  have hfun :
      (fun q : Fin t => (0 : Word Left F) (G.neighborhood j q)) =
        (0 : Word (Fin t) F) := by
    funext q
    rfl
  rw [hfun]
  exact hzero

omit [Fintype F] [Nonempty Left] [Nonempty Right] [Nonempty (Fin t)] in
theorem unit_not_mem_of_global_minDistance
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (hzero : (0 : Word (Fin t) F) ∈ C)
    (hglobalMin :
      ∀ {x y : Word Left F},
        x ∈ tannerProduct G C → y ∈ tannerProduct G C → x ≠ y →
          2 ≤ hammingDistance x y)
    (i : Left) :
    unitWord i ∉ tannerProduct G C := by
  have hzeroGlobal :
      (0 : Word Left F) ∈ tannerProduct G C :=
    zero_mem_tannerProduct G C hzero
  have hunit_ne_zero : unitWord i ≠ (0 : Word Left F) := by
    intro heq
    have hi := congrFun heq i
    simp [unitWord] at hi
  intro hunit
  have hdist := hglobalMin hunit hzeroGlobal hunit_ne_zero
  rw [unit_hammingDistance_zero] at hdist
  omega

/-- A word outside a nonempty finite code is at relative distance at least `1 / |Index|` from
it. -/
theorem distanceToCode_ge_inv_card_of_not_mem
    {Index Alphabet : Type*} [Fintype Index] [Nonempty Index]
    [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (Word Index Alphabet)} {r : Word Index Alphabet}
    (hC : C.Nonempty) (hr : r ∉ C) :
    1 / (Fintype.card Index : ℝ) ≤ distanceToCode C r := by
  classical
  unfold distanceToCode
  dsimp
  have hCand :
      ((Finset.univ : Finset (Word Index Alphabet)).filter
        (fun c => c ∈ C)).Nonempty := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simp [hc]⟩
  split
  · next h =>
      apply Finset.le_inf' h
      intro c hc
      have hne : r ≠ c := by
        intro heq
        apply hr
        simpa [heq] using hc
      have hdiff : ∃ k : Index, r k ≠ c k := by
        by_contra hdiff
        apply hne
        funext k
        by_contra hkc
        apply hdiff
        exact ⟨k, hkc⟩
      have hpos : 0 < hammingDistance r c := by
        unfold hammingDistance
        apply Finset.card_pos.mpr
        apply (Finset.filter_nonempty_iff).2
        rcases hdiff with ⟨k, hk⟩
        exact ⟨k, Finset.mem_univ _, hk⟩
      have hone : 1 ≤ hammingDistance r c :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos)
      have hcardpos : (0 : ℝ) < (Fintype.card Index : ℝ) := by
        exact_mod_cast Fintype.card_pos
      unfold relativeDistance
      apply (div_le_div_iff_of_pos_right hcardpos).2
      exact_mod_cast hone
  · next h =>
      exact (h hCand).elim

omit [Nonempty Right] [Nonempty (Fin t)] in
theorem unit_distanceToCode_eq_inv_card
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (hzero : (0 : Word (Fin t) F) ∈ C)
    (hglobalMin :
      ∀ {x y : Word Left F},
        x ∈ tannerProduct G C → y ∈ tannerProduct G C → x ≠ y →
          2 ≤ hammingDistance x y)
    (i : Left) :
    distanceToCode (tannerProduct G C) (unitWord i) =
      1 / (Fintype.card Left : ℝ) := by
  have hzeroGlobal :
      (0 : Word Left F) ∈ tannerProduct G C :=
    zero_mem_tannerProduct G C hzero
  have hunitNot :
      unitWord i ∉ tannerProduct G C :=
    unit_not_mem_of_global_minDistance G C hzero hglobalMin i
  apply le_antisymm
  · calc
      distanceToCode (tannerProduct G C) (unitWord i) ≤
          relativeDistance (unitWord i) (0 : Word Left F) :=
        distanceToCode_le hzeroGlobal
      _ = 1 / (Fintype.card Left : ℝ) := unit_relativeDistance_zero i
  · exact distanceToCode_ge_inv_card_of_not_mem
      (C := tannerProduct G C) (r := unitWord i)
      ⟨0, hzeroGlobal⟩ hunitNot

/-! ### Proposition 2.4 -/

/-- Proposition 2.4 of Ben-Sasson–Sudan (`α ≤ 1`) for Tanner testers with a fixed query count:
if the tester for `tannerProduct G C` is `α`-robust, `0 ∈ C`, and distinct codewords of the
Tanner product code differ in at least two coordinates, then `α ≤ 1`. -/
theorem isRobust_alpha_le_one_of_minDistance_two
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) F))
    (α : ℝ)
    (hrob : IsRobust G C α)
    (hzero : (0 : Word (Fin t) F) ∈ C)
    (hglobalMin :
      ∀ {x y : Word Left F},
        x ∈ tannerProduct G C → y ∈ tannerProduct G C → x ≠ y →
          2 ≤ hammingDistance x y) :
    α ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_queryWeight_le_inv_card G
  have hdist :
      distanceToCode (tannerProduct G C) (unitWord i) =
        1 / (Fintype.card Left : ℝ) :=
    unit_distanceToCode_eq_inv_card G C hzero hglobalMin i
  have hlocal :
      expectedRobustness G C (unitWord i) ≤ queryWeight G i :=
    expectedRobustness_unit_le_queryWeight G C hzero i
  have hchain :
      α * (1 / (Fintype.card Left : ℝ)) ≤
        1 / (Fintype.card Left : ℝ) := by
    calc
      α * (1 / (Fintype.card Left : ℝ)) =
          α * distanceToCode (tannerProduct G C) (unitWord i) := by
            rw [hdist]
      _ ≤ expectedRobustness G C (unitWord i) := hrob.2 _
      _ ≤ queryWeight G i := hlocal
      _ ≤ 1 / (Fintype.card Left : ℝ) := hi
  have hcardpos : (0 : ℝ) < (Fintype.card Left : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinvpos : 0 < 1 / (Fintype.card Left : ℝ) :=
    one_div_pos.mpr hcardpos
  nlinarith

end
end CBound
end
end PCP.RobustLTC
