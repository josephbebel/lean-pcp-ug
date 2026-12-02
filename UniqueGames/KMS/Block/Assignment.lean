import Grassmann.Counting.Hyperplanes
import UniqueGames.KMS.Outer.Points

/-!
# KMS: the global vertex set as a disjoint union of blocks

In the reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, the vertex set of the constructed game is the disjoint union, over legitimate `k`-tuples
`U` of equations, of the block vertex sets `BlockVertex inst ell k U`, each of size
`grCard (2k) ell`. This file defines that disjoint union (`GlobalBlockVertex`), bounds its size by
`|E|^k · grCard (2k) ell`, and proves the density split of the soundness argument
(`exists_good_globalBlockFibers`): a `(j, δ)`-assignment on a `δ` fraction of the global vertices
restricts to a `(j, δ/2)`-assignment on at least a `δ/2` fraction of the blocks. Only the support of
the assignment and its agreement clause within a block are used; constraints between different
blocks play no role in this step.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators


open DKKMS
open DKKMS.ThreeLin

open Classical Boolean Grassmann

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- The legitimate `k`-tuples of equations (`legitTuples inst k`), which index the blocks, as a
finite type. -/
abbrev LegitTuple (inst : ThreeLin ι E) (k : ℕ) :=
  {U : Finset E // U ∈ legitTuples inst k}

/-- The vertex set of the KMS game: the disjoint union of the block vertex sets over the
legitimate `k`-tuples. -/
abbrev GlobalBlockVertex (inst : ThreeLin ι E) (ell k : ℕ) :=
  Σ U : LegitTuple inst k, BlockVertex inst ell k U.1

noncomputable instance globalBlockVertexFintype
    (inst : ThreeLin ι E) (ell k : ℕ) :
    Fintype (GlobalBlockVertex inst ell k) := by
  classical
  infer_instance

omit [DecidableEq E] in
/-- Every legitimate KMS block has the common Grassmann cardinality
`grCard (2*k) ell`. -/
theorem blockVertex_card_eq_grCard
    {inst : ThreeLin ι E} {ell k : ℕ} (U : LegitTuple inst k) :
    Fintype.card (BlockVertex inst ell k U.1) = Grassmann.grCard (2 * k) ell := by
  have hUcard : U.1.card = k := card_of_mem_legitTuples U.2
  have hU : inst.Legit U.1 := legit_of_mem_legitTuples U.2
  have hUB : inst.LegitB U.1 := legitB_of_mem_legitTuples U.2
  obtain ⟨W, hWle, hWH, hWbot⟩ := exists_block_complement (inst := inst) U.1
  have hvar : Module.finrank F2 (inst.varSpace U.1) = 3 * k := by
    rw [finrank_varSpace hU, card_of_mem_legitTuples U.2]
  have hH : Module.finrank F2 (inst.sideCondition U.1).H = k := by
    change Module.finrank F2 (inst.eqSpace U.1) = k
    rw [finrank_eqSpace hU, card_of_mem_legitTuples U.2]
  have hWrank : Module.finrank F2 W = 2 * k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      W (inst.sideCondition U.1).H
    rw [hWH, hWbot, finrank_bot, hvar, hH] at hsup
    omega
  calc
    Fintype.card (BlockVertex inst ell k U.1) =
        Nat.card (BlockVertex inst ell k U.1) :=
      (Nat.card_eq_fintype_card).symm
    _ = Nat.card (GrVertex ell W) :=
      Nat.card_congr (blockVertexEquiv hUcard hU hUB hWH hWbot)
    _ = Grassmann.grCard (2 * k) ell :=
      Grassmann.card_grVertex_eq_grCard hWrank

omit [DecidableEq E] in
/-- `|GlobalBlockVertex inst ell k| = |legitTuples inst k| · grCard (2k) ell`. -/
theorem globalBlockVertex_card_eq
    {inst : ThreeLin ι E} {ell k : ℕ} :
    Fintype.card (GlobalBlockVertex inst ell k) =
      (legitTuples inst k).card * Grassmann.grCard (2 * k) ell := by
  classical
  let B := Grassmann.grCard (2 * k) ell
  have hblock : ∀ U : LegitTuple inst k,
      Fintype.card (BlockVertex inst ell k U.1) = B := by
    intro U
    exact blockVertex_card_eq_grCard U
  rw [Fintype.card_sigma]
  have hsum :
      (∑ U : LegitTuple inst k, Fintype.card (BlockVertex inst ell k U.1)) =
        ∑ _U : LegitTuple inst k, B := by
    apply Finset.sum_congr rfl
    intro U hU
    exact hblock U
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  simp [B]

omit [DecidableEq E] in
/-- `|GlobalBlockVertex inst ell k| ≤ C(|E|, k) · grCard (2k) ell`, since every legitimate tuple is
a `k`-subset of the equations. -/
theorem globalBlockVertex_card_le_choose
    {inst : ThreeLin ι E} {ell k : ℕ} :
    Fintype.card (GlobalBlockVertex inst ell k) ≤
      Nat.choose (Fintype.card E) k * Grassmann.grCard (2 * k) ell := by
  classical
  have hfilter : legitTuples inst k ⊆ Finset.univ.powersetCard k := by
    intro U hU
    have hU' : U ∈ (Finset.univ.powersetCard k).filter
        (fun U => inst.Legit U ∧ inst.LegitB U) := by
      simpa [legitTuples] using hU
    exact (Finset.mem_filter.mp hU').1
  have hlegitCard :
      (legitTuples inst k).card ≤ Nat.choose (Fintype.card E) k := by
    have hcard := Finset.card_le_card hfilter
    simpa [Finset.card_powersetCard] using hcard
  calc
    Fintype.card (GlobalBlockVertex inst ell k) =
        (legitTuples inst k).card * Grassmann.grCard (2 * k) ell :=
      globalBlockVertex_card_eq
    _ ≤ Nat.choose (Fintype.card E) k * Grassmann.grCard (2 * k) ell :=
      Nat.mul_le_mul_right _ hlegitCard

omit [DecidableEq E] in
/-- `|GlobalBlockVertex inst ell k| ≤ |E|^k · grCard (2k) ell`. -/
theorem globalBlockVertex_card_le_pow
    {inst : ThreeLin ι E} {ell k : ℕ} :
    Fintype.card (GlobalBlockVertex inst ell k) ≤
      (Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell := by
  exact (globalBlockVertex_card_le_choose (inst := inst) (ell := ell) (k := k)).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_pow (Fintype.card E) k))

/-- The assigned vertices in the block of `U`, as a subset of the local block vertex set.

For an illegitimate `U` the fiber is empty; this makes the function total, as is the list map of
`IsSideBlockListAssignment`, to which it is passed. -/
def globalBlockFiber
    {inst : ThreeLin ι E} {ell k : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (U : Finset E) : Finset (BlockVertex inst ell k U) :=
  if hU : U ∈ legitTuples inst k then
    Finset.univ.filter (fun v =>
      (⟨⟨U, hU⟩, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned)
  else
    ∅

omit [Fintype ι] [Module.Finite F2 (Space ι)] in
theorem mem_globalBlockFiber_iff
    {inst : ThreeLin ι E} {ell k : ℕ}
    {Assigned : Finset (GlobalBlockVertex inst ell k)}
    {U : Finset E} (hU : U ∈ legitTuples inst k)
    {v : BlockVertex inst ell k U} :
    v ∈ globalBlockFiber Assigned U ↔
      (⟨⟨U, hU⟩, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned := by
  classical
  simp [globalBlockFiber, hU]

omit [Fintype ι] [Module.Finite F2 (Space ι)] in
theorem globalBlockFiber_card_sum
    {inst : ThreeLin ι E} {ell k : ℕ}
    (Assigned : Finset (GlobalBlockVertex inst ell k)) :
    Assigned.card =
      ∑ U : LegitTuple inst k, (globalBlockFiber Assigned U.1).card := by
  classical
  have hsplit := Finset.card_eq_sum_card_fiberwise
    (s := Assigned) (t := (Finset.univ : Finset (LegitTuple inst k)))
    (f := fun x : GlobalBlockVertex inst ell k => x.1)
    (fun _ _ => Finset.mem_univ _)
  have hfiber : ∀ U : LegitTuple inst k,
      (Assigned.filter (fun x => x.1 = U)).card =
        (globalBlockFiber Assigned U.1).card := by
    intro U
    symm
    refine Finset.card_bij
      (fun v _ => (⟨U, v⟩ : GlobalBlockVertex inst ell k)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter]
      exact ⟨(mem_globalBlockFiber_iff U.2).1 hv, rfl⟩
    · intro v hv w hw h
      cases h
      rfl
    · intro x hx
      rcases x with ⟨U', v⟩
      have hU' : U' = U := (Finset.mem_filter.1 hx).2
      cases hU'
      refine ⟨v, (mem_globalBlockFiber_iff U.2).2 (Finset.mem_filter.1 hx).1, rfl⟩
  calc
    Assigned.card =
        ∑ U : LegitTuple inst k, (Assigned.filter (fun x => x.1 = U)).card := by
      simpa using hsplit
    _ = ∑ U : LegitTuple inst k, (globalBlockFiber Assigned U.1).card := by
      apply Finset.sum_congr rfl
      intro U hU
      exact hfiber U

theorem globalBlockFiber_card_le
    {inst : ThreeLin ι E} {ell k : ℕ}
    {Assigned : Finset (GlobalBlockVertex inst ell k)}
    (U : LegitTuple inst k) :
    (globalBlockFiber Assigned U.1).card ≤ Grassmann.grCard (2 * k) ell := by
  calc
    (globalBlockFiber Assigned U.1).card ≤
        Fintype.card (BlockVertex inst ell k U.1) := Finset.card_le_univ _
    _ = Grassmann.grCard (2 * k) ell := blockVertex_card_eq_grCard U

/-- The density split of the KMS soundness argument. Let `Assigned` contain at least a `δ`
fraction of the global vertices, with lists `F U v` of size exactly `j` on `Assigned` that agree
on adjacent assigned vertices of the same block. Then a set `Good` of legitimate tuples, at least a
`δ/2` fraction of all of them, has the property that on every `U ∈ Good` the restriction of the
assignment is a `(j, δ/2)`-assignment (`IsSideBlockListAssignment`). Constraints between
different blocks are not needed. -/
theorem exists_good_globalBlockFibers
    {inst : ThreeLin ι E} {ell k j : ℕ} {δ : ℝ}
    (hell : ell ≤ 2 * k) (hδ0 : 0 ≤ δ)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hAssignedDensity :
      δ * (Fintype.card (GlobalBlockVertex inst ell k) : ℝ) ≤
        (Assigned.card : ℝ))
    (hAssignedCard :
      ∀ (U : LegitTuple inst k) (v : BlockVertex inst ell k U.1),
        (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
          (F U.1 v).card = j)
    (hAssignedAgreement :
      ∀ (U : LegitTuple inst k) (v w : BlockVertex inst ell k U.1),
        (⟨U, v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        (⟨U, w⟩ : GlobalBlockVertex inst ell k) ∈ Assigned →
        blockAdjacent v w →
          ∃ f ∈ F U.1 v, ∃ g ∈ F U.1 w, blockAgrees f g) :
    ∃ Good : Finset (Finset E),
      Good ⊆ legitTuples inst k ∧
      δ / 2 * ((legitTuples inst k).card : ℝ) ≤ (Good.card : ℝ) ∧
      ∀ U ∈ Good,
        IsSideBlockListAssignment U j (δ / 2)
          (globalBlockFiber Assigned U) (F U) := by
  classical
  let B : ℕ := Grassmann.grCard (2 * k) ell
  let GoodSub : Finset (LegitTuple inst k) :=
    Finset.univ.filter (fun U =>
      δ / 2 * (B : ℝ) ≤ (globalBlockFiber Assigned U.1).card)
  let Good : Finset (Finset E) := GoodSub.image Subtype.val
  have hBpos : 0 < B := by
    dsimp [B]
    exact Grassmann.grCard_pos hell
  have hBposR : (0 : ℝ) < B := by
    exact_mod_cast hBpos
  have hGlobalSupport :
      δ * ((legitTuples inst k).card : ℝ) * (B : ℝ) ≤
        ∑ U : LegitTuple inst k,
          ((globalBlockFiber Assigned U.1).card : ℝ) := by
    calc
      δ * ((legitTuples inst k).card : ℝ) * (B : ℝ) =
          δ * (Fintype.card (GlobalBlockVertex inst ell k) : ℝ) := by
        simp [globalBlockVertex_card_eq (inst := inst), B, Nat.cast_mul,
          mul_assoc]
      _ ≤ (Assigned.card : ℝ) := hAssignedDensity
      _ = ∑ U : LegitTuple inst k,
          ((globalBlockFiber Assigned U.1).card : ℝ) := by
        rw [globalBlockFiber_card_sum Assigned]
        simp
  have hFiberUpper : ∀ U : LegitTuple inst k,
      ((globalBlockFiber Assigned U.1).card : ℝ) ≤ (B : ℝ) := by
    intro U
    have hnat : (globalBlockFiber Assigned U.1).card ≤ B := by
      simpa [B] using globalBlockFiber_card_le (Assigned := Assigned) U
    exact_mod_cast hnat
  have hPointwise : ∀ U : LegitTuple inst k,
      ((globalBlockFiber Assigned U.1).card : ℝ) ≤
        δ / 2 * (B : ℝ) +
          if U ∈ GoodSub then (B : ℝ) else 0 := by
    intro U
    by_cases hU : U ∈ GoodSub
    · rw [ite_eq_left hU]
      have hδhalf : 0 ≤ δ / 2 := by positivity
      have hBnonneg : (0 : ℝ) ≤ B := le_of_lt hBposR
      linarith [hFiberUpper U, mul_nonneg hδhalf hBnonneg]
    · rw [ite_eq_right hU]
      have hnot : ¬ δ / 2 * (B : ℝ) ≤
          (globalBlockFiber Assigned U.1).card := by
        intro h
        apply hU
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      simpa using (lt_of_not_ge hnot).le
  have hSumUpper :
      (∑ U : LegitTuple inst k,
          ((globalBlockFiber Assigned U.1).card : ℝ)) ≤
        ∑ U : LegitTuple inst k,
          (δ / 2 * (B : ℝ) +
            if U ∈ GoodSub then (B : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro U hU
    exact hPointwise U
  have hSumIndicator :
      (∑ U : LegitTuple inst k,
          if U ∈ GoodSub then (B : ℝ) else 0) =
        (GoodSub.card : ℝ) * (B : ℝ) := by
    rw [Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.2]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro U hU
      exact Finset.mem_attach (legitTuples inst k) U
  have hSumUpper' :
      (∑ U : LegitTuple inst k,
          ((globalBlockFiber Assigned U.1).card : ℝ)) ≤
        ((legitTuples inst k).card : ℝ) * (δ / 2 * (B : ℝ)) +
          (GoodSub.card : ℝ) * (B : ℝ) := by
    calc
      (∑ U : LegitTuple inst k,
          ((globalBlockFiber Assigned U.1).card : ℝ)) ≤
          ∑ U : LegitTuple inst k,
            (δ / 2 * (B : ℝ) +
              if U ∈ GoodSub then (B : ℝ) else 0) := hSumUpper
      _ = ((legitTuples inst k).card : ℝ) * (δ / 2 * (B : ℝ)) +
          (GoodSub.card : ℝ) * (B : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hSumIndicator]
        simp
  have hGoodSubDensity :
      δ / 2 * ((legitTuples inst k).card : ℝ) ≤ (GoodSub.card : ℝ) := by
    have hcombine :
        δ * ((legitTuples inst k).card : ℝ) * (B : ℝ) ≤
          ((legitTuples inst k).card : ℝ) * (δ / 2 * (B : ℝ)) +
            (GoodSub.card : ℝ) * (B : ℝ) :=
      hGlobalSupport.trans hSumUpper'
    have hmul :
        (δ / 2 * ((legitTuples inst k).card : ℝ)) * (B : ℝ) ≤
          (GoodSub.card : ℝ) * (B : ℝ) := by
      nlinarith [hcombine]
    exact le_of_mul_le_mul_right hmul hBposR
  have hGoodCard : Good.card = GoodSub.card := by
    dsimp [Good]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨Good, ?_, ?_, ?_⟩
  · intro U hU
    rcases Finset.mem_image.1 hU with ⟨U', hU', rfl⟩
    exact U'.2
  · rw [hGoodCard]
    exact hGoodSubDensity
  · intro U hU
    rcases Finset.mem_image.1 hU with ⟨U', hU', hUeq⟩
    cases hUeq
    have hUfilter := Finset.mem_filter.1 hU'
    have hdensity :
        δ / 2 * (Fintype.card (BlockVertex inst ell k U'.1) : ℝ) ≤
          (globalBlockFiber Assigned U'.1).card := by
      rw [blockVertex_card_eq_grCard U']
      exact hUfilter.2
    change IsSideBlockListAssignment U'.1 j (δ / 2)
      (globalBlockFiber Assigned U'.1) (F U'.1)
    refine ⟨?_, ?_, ?_⟩
    · exact hdensity
    · intro v hv
      have hvmem : (⟨U', v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned :=
        (mem_globalBlockFiber_iff (Assigned := Assigned) (U := U'.1) (v := v)
          U'.2).1 hv
      exact hAssignedCard U' v hvmem
    · intro v hv w hw hAdj
      have hvmem : (⟨U', v⟩ : GlobalBlockVertex inst ell k) ∈ Assigned :=
        (mem_globalBlockFiber_iff (Assigned := Assigned) (U := U'.1) (v := v)
          U'.2).1 hv
      have hwmem : (⟨U', w⟩ : GlobalBlockVertex inst ell k) ∈ Assigned :=
        (mem_globalBlockFiber_iff (Assigned := Assigned) (U := U'.1) (v := w)
          U'.2).1 hw
      exact hAssignedAgreement U' v w
        hvmem hwmem hAdj

end OuterPoints
end UniqueGames.KMS
