import UniqueGames.KMS.Block.Assignment

/-!
# KMS: the edges and constraints of the 2-to-2 game between blocks

This file defines the edges of the game `G_{2:2}` of Section 4 of Khot–Minzer–Safra (KMS),
*On Independent Sets, 2-to-2 Games and Grassmann Graphs*, between vertices `v = L ⊕ H_U` and
`w = L' ⊕ H_{U'}` of possibly different blocks, using the block spans stored in `BlockVertex`.
The 1-to-1 and 2-to-2 edges are given by rank conditions (`blockOneToOne`, `blockTwoToTwo`), and
`globalBlockEdge` is their disjunction on distinct global vertices. The main results are:

* the two transitivity cases of Lemma A.1 (`blockOneToOne_trans_oneToOne`,
  `blockOneToOne_trans_twoToTwo`);
* Lemma 4.4: a side-respecting color on `L ⊕ H_U` has a unique extension to
  `L ⊕ H_U ⊕ H_{U'}` that respects both side conditions (`aVertex_jointColorExtension_exists`
  and `aVertex_jointSideColorEquiv`);
* the 2-to-2 constraint `blockTwoToTwoAgrees` and the fact that every color has exactly two
  accepted partners across a 2-to-2 edge (`blockTwoToTwoColorFiber_card`);
* Remark 4.1: restrictions of one global side-respecting function satisfy the constraint
  (`blockTwoToTwoAgrees_of_globalRes`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints


open DKKMS
open DKKMS.ThreeLin
open Grassmann Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
variable {k : ℕ}

/-! ## Cross-block edge geometry -/

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Folding-equivalent explicit vertices satisfy the 1-to-1 rank condition `blockOneToOne`. -/
theorem blockOneToOne_of_foldRel
    {inst : ThreeLin ι E} {ell k : ℕ}
    {a b : AVertex inst k ell} (hrel : FoldRel a b) :
    blockOneToOne (aVertexBlockVertex a) (aVertexBlockVertex b) := by
  have hrel' : a.span ⊔ b.H = b.span ⊔ a.H := by
    simpa [FoldRel, sup_assoc, sup_comm, sup_left_comm] using hrel
  have hspan : b.span ≤ a.span ⊔ b.H := by
    rw [hrel']
    exact le_sup_left
  have hAZ : a.span ⊔ b.H = a.span ⊔ b.span := by
    apply le_antisymm
    · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
    · exact sup_le le_sup_left hspan
  constructor
  · exact congrArg (fun S : Submodule F2 (Space ι) => Module.finrank F2 S) hrel'
  · exact congrArg (fun S : Submodule F2 (Space ι) => Module.finrank F2 S) hAZ

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Conversely to `blockOneToOne_of_foldRel`, explicit vertices satisfying the 1-to-1 rank
condition are folding-equivalent. -/
theorem foldRel_of_blockOneToOne
    {inst : ThreeLin ι E} {ell k : ℕ}
    {a b : AVertex inst k ell}
    (h : blockOneToOne (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    FoldRel a b := by
  have hspan : a.span ⊔ b.H = b.span ⊔ a.H :=
    (blockOneToOne_spans_eq h).1.trans (blockOneToOne_spans_eq h).2.symm
  unfold FoldRel
  calc
    a.L ⊔ a.H ⊔ b.H = a.span ⊔ b.H := rfl
    _ = b.span ⊔ a.H := hspan
    _ = b.L ⊔ a.H ⊔ b.H := by
      change (b.L ⊔ b.H) ⊔ a.H = (b.L ⊔ a.H) ⊔ b.H
      ac_rfl

omit [Fintype E] [Fintype (Space ι)] in
/-- First case of KMS Lemma A.1: for a pairwise-thin instance, a 1-to-1 edge followed by a
1-to-1 edge gives a 1-to-1 edge. -/
theorem blockOneToOne_trans_oneToOne
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {U U' U'' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    {z : BlockVertex inst ell k U''}
    (hvw : blockOneToOne v w) (hwz : blockOneToOne w z) :
    blockOneToOne v z := by
  let a : AVertex inst k ell := Classical.choose v.property
  let b : AVertex inst k ell := Classical.choose w.property
  let c : AVertex inst k ell := Classical.choose z.property
  have ha : a.U = U ∧ a.span = v.1 := Classical.choose_spec v.property
  have hb : b.U = U' ∧ b.span = w.1 := Classical.choose_spec w.property
  have hc : c.U = U'' ∧ c.span = z.1 := Classical.choose_spec z.property
  have hab : FoldRel a b := by
    unfold FoldRel
    have hright : b.L ⊔ a.H ⊔ b.H = b.span ⊔ a.H := by
      change b.L ⊔ a.H ⊔ b.H = (b.L ⊔ b.H) ⊔ a.H
      ac_rfl
    rw [hright]
    change a.span ⊔ inst.eqSpace b.U = b.span ⊔ inst.eqSpace a.U
    rw [ha.2, hb.2, hb.1, ha.1]
    exact (blockOneToOne_spans_eq hvw).1.trans
      (blockOneToOne_spans_eq hvw).2.symm
  have hbc : FoldRel b c := by
    unfold FoldRel
    have hright : c.L ⊔ b.H ⊔ c.H = c.span ⊔ b.H := by
      change c.L ⊔ b.H ⊔ c.H = (c.L ⊔ c.H) ⊔ b.H
      ac_rfl
    rw [hright]
    change b.span ⊔ inst.eqSpace c.U = c.span ⊔ inst.eqSpace b.U
    rw [hb.2, hc.2, hc.1, hb.1]
    exact (blockOneToOne_spans_eq hwz).1.trans
      (blockOneToOne_spans_eq hwz).2.symm
  have hac := blockOneToOne_of_foldRel
    (foldRel_trans_of_regular hthin hab hbc)
  unfold blockOneToOne at hac ⊢
  change
    Module.finrank F2 (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) =
        Module.finrank F2 (z.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) =
        Module.finrank F2 (v.1 ⊔ z.1 : Submodule F2 (Space ι))
  rw [← ha.2, ← hc.2, ← hc.1, ← ha.1]
  exact hac

/-- The rank condition for a 2-to-2 edge between two block vertices.

For `A = v + H_{U'}`, `A' = w + H_U`, and `Z = v + w`, this is
`dim A = dim A' = dim Z - 1`. -/
def blockTwoToTwo
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    (v : BlockVertex inst ell k U) (w : BlockVertex inst ell k U') : Prop :=
  Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) =
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) + 1 =
      Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι))

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The 1-to-1 rank condition is symmetric in the two endpoints. -/
theorem blockOneToOne_symm
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (h : blockOneToOne v w) : blockOneToOne w v := by
  change
    Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) =
        Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) =
        Module.finrank F2 (w.1 ⊔ v.1 : Submodule F2 (Space ι))
  have hswap :
      Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) =
        Module.finrank F2 (w.1 ⊔ v.1 : Submodule F2 (Space ι)) := by
    rw [sup_comm]
  exact ⟨h.1.symm, h.1.symm.trans (h.2.trans hswap)⟩

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The 2-to-2 rank condition is symmetric in the two endpoints. -/
theorem blockTwoToTwo_symm
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (h : blockTwoToTwo v w) : blockTwoToTwo w v := by
  change
    Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) =
        Module.finrank F2 (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (w.1 ⊔ v.1 : Submodule F2 (Space ι))
  have hswap :
      Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) =
        Module.finrank F2 (w.1 ⊔ v.1 : Submodule F2 (Space ι)) := by
    rw [sup_comm]
  have hshift :
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) := by
    rw [← h.1]
    exact h.2
  exact ⟨h.1.symm, hshift.trans hswap⟩

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- For a pairwise-thin instance, a vector of `H_{U₂}` lying in the variable space of `U₁ ∪ U₃`
lies in `H_{U₁} + H_{U₃}`. Each equation of `U₂` outside `U₁ ∪ U₃` has a variable used by no
other equation of `U₁ ∪ U₂ ∪ U₃`, which forces its coefficient to vanish. This is used in the
proof of Lemma A.1 to add or remove an equation space. -/
theorem eqSpace_inf_varSpace_sup_le_eqSpace_sup
    {inst : ThreeLin ι E} {U₁ U₂ U₃ : Finset E}
    (hthin : inst.PairwiseThin) (hU₂ : inst.Legit U₂)
    (hUB₁ : inst.LegitB U₁) (hUB₃ : inst.LegitB U₃)
    {x : Space ι} (hxEq : x ∈ inst.eqSpace U₂)
    (hxVar : x ∈ inst.varSpace U₁ ⊔ inst.varSpace U₃) :
    x ∈ inst.eqSpace U₁ ⊔ inst.eqSpace U₃ := by
  classical
  have hprivate : ∀ {e : E}, e ∈ U₂ → e ∉ U₁ ∪ U₃ →
      ∃ i ∈ inst.vars e, ∀ f ∈ U₂ ∪ U₁ ∪ U₃, f ≠ e → i ∉ inst.vars f := by
    intro e he heout
    have hsub : blocked inst (U₂ ∪ U₁ ∪ U₃) e ⊆
        blocked inst (U₂ ∪ U₁) e ∪ blocked inst (U₂ ∪ U₃) e := by
      intro i hi
      rcases mem_blocked.1 hi with ⟨hie, f, hf, hfe, hif⟩
      rcases Finset.mem_union.1 hf with hf₂₁ | hf₃
      · rcases Finset.mem_union.1 hf₂₁ with hf₂ | hf₁
        · exfalso
          exact (Finset.disjoint_left.1 (hU₂ e he f hf₂ (Ne.symm hfe))) hie hif
        · exact Finset.mem_union_left _
            (mem_blocked.2 ⟨hie, f, Finset.mem_union_right _ hf₁, hfe, hif⟩)
      · exact Finset.mem_union_right _
          (mem_blocked.2 ⟨hie, f, Finset.mem_union_right _ hf₃, hfe, hif⟩)
    have hcard₁ := card_blocked_le_one (inst := inst)
      (U := U₂) (U' := U₁) (e := e) hthin hU₂ hUB₁ he
    have hcard₃ := card_blocked_le_one (inst := inst)
      (U := U₂) (U' := U₃) (e := e) hthin hU₂ hUB₃ he
    have hcard : (blocked inst (U₂ ∪ U₁ ∪ U₃) e).card ≤ 2 := by
      calc
        (blocked inst (U₂ ∪ U₁ ∪ U₃) e).card ≤
            (blocked inst (U₂ ∪ U₁) e ∪ blocked inst (U₂ ∪ U₃) e).card :=
          Finset.card_le_card hsub
        _ ≤ (blocked inst (U₂ ∪ U₁) e).card +
            (blocked inst (U₂ ∪ U₃) e).card :=
          Finset.card_union_le _ _
        _ ≤ 2 := by omega
    apply exists_private_of_card_blocked_lt
    rw [inst.card_vars e]
    omega
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hxEq
  have hzero : ∀ e ∈ U₂, e ∉ U₁ ∪ U₃ → c e = 0 := by
    intro e he heout
    obtain ⟨i, hi, hpriv⟩ := hprivate he heout
    obtain ⟨x₁, hx₁, x₃, hx₃, hxsum⟩ := Submodule.mem_sup.1 hxVar
    have hi₁ : i ∉ U₁.biUnion inst.vars := by
      intro hiU₁
      obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.1 hiU₁
      have hfe : f ≠ e := by
        intro hfe
        exact heout (Finset.mem_union_left _ (hfe ▸ hf))
      exact hpriv f (Finset.mem_union_left _ (Finset.mem_union_right _ hf)) hfe hif
    have hi₃ : i ∉ U₃.biUnion inst.vars := by
      intro hiU₃
      obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.1 hiU₃
      have hfe : f ≠ e := by
        intro hfe
        exact heout (Finset.mem_union_right _ (hfe ▸ hf))
      exact hpriv f (Finset.mem_union_right _ hf) hfe hif
    have hxi : x i = 0 := by
      rw [← hxsum]
      simp [inst.mem_varSpace.1 hx₁ i hi₁, inst.mem_varSpace.1 hx₃ i hi₃]
    have hcoeff : x i = c e := by
      rw [hc, ← Finset.sum_coe_sort U₂
        (fun f => c f • inst.eqVec f)]
      exact sum_eqVec_apply hU₂ (fun f : U₂ => c f)
        (e := ⟨e, he⟩) hi
    rw [← hcoeff]
    exact hxi
  have hsplit :
      (∑ e ∈ U₂, c e • inst.eqVec e) =
        ∑ e ∈ U₂.filter (fun e => e ∈ U₁ ∪ U₃), c e • inst.eqVec e := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro e he hefilter
    have heout : e ∉ U₁ ∪ U₃ := by
      intro heUnion
      exact hefilter (Finset.mem_filter.2 ⟨he, heUnion⟩)
    rw [hzero e he heout, zero_smul]
  rw [hc, hsplit]
  exact Submodule.sum_mem _ fun e he => by
    rcases Finset.mem_filter.1 he with ⟨_, heUnion⟩
    rcases Finset.mem_union.1 heUnion with he₁ | he₃
    · exact Submodule.smul_mem _ _
        ((le_sup_left : inst.eqSpace U₁ ≤ inst.eqSpace U₁ ⊔ inst.eqSpace U₃)
          (inst.eqVec_mem_eqSpace he₁))
    · exact Submodule.smul_mem _ _
        ((le_sup_right : inst.eqSpace U₃ ≤ inst.eqSpace U₁ ⊔ inst.eqSpace U₃)
          (inst.eqVec_mem_eqSpace he₃))

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- If `S, T ≤ V` and `V ⊓ Q ≤ R` for some `R ≤ S ⊓ T`, then
`dim (S + Q) + dim T = dim (T + Q) + dim S`: adding `Q` raises both dimensions by the same
amount. -/
theorem finrank_sup_add_eq_of_inf_le
    {S T V Q R : Submodule F2 (Space ι)}
    (hSV : S ≤ V) (hTV : T ≤ V) (hQV : V ⊓ Q ≤ R)
    (hRS : R ≤ S) (hRT : R ≤ T) :
    Module.finrank F2 (S ⊔ Q : Submodule F2 (Space ι)) +
        Module.finrank F2 (T : Submodule F2 (Space ι)) =
      Module.finrank F2 (T ⊔ Q : Submodule F2 (Space ι)) +
        Module.finrank F2 (S : Submodule F2 (Space ι)) := by
  have hSQ : S ⊓ Q = V ⊓ Q := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans hSV) inf_le_right
    · exact le_inf (hQV.trans hRS) inf_le_right
  have hTQ : T ⊓ Q = V ⊓ Q := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans hTV) inf_le_right
    · exact le_inf (hQV.trans hRT) inf_le_right
  have hS := Submodule.finrank_sup_add_finrank_inf_eq S Q
  have hT := Submodule.finrank_sup_add_finrank_inf_eq T Q
  rw [hSQ] at hS
  rw [hTQ] at hT
  omega

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Second case of KMS Lemma A.1: for a pairwise-thin instance, a 1-to-1 edge followed by a
2-to-2 edge gives a 2-to-2 edge. -/
theorem blockOneToOne_trans_twoToTwo
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {U U' U'' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    {z : BlockVertex inst ell k U''}
    (hOne : blockOneToOne v w) (hTwo : blockTwoToTwo w z) :
    blockTwoToTwo v z := by
  let a : AVertex inst k ell := Classical.choose v.property
  let b : AVertex inst k ell := Classical.choose w.property
  let c : AVertex inst k ell := Classical.choose z.property
  have haU : a.U = U := (Classical.choose_spec v.property).1
  have hbU : b.U = U' := (Classical.choose_spec w.property).1
  have hcU : c.U = U'' := (Classical.choose_spec z.property).1
  have hU : inst.Legit U := by
    rw [← haU]
    exact a.legit
  have hU' : inst.Legit U' := by
    rw [← hbU]
    exact b.legit
  have hU'' : inst.Legit U'' := by
    rw [← hcU]
    exact c.legit
  have hUB : inst.LegitB U := by
    rw [← haU]
    exact a.legitB
  have hUB' : inst.LegitB U' := by
    rw [← hbU]
    exact b.legitB
  have hUB'' : inst.LegitB U'' := by
    rw [← hcU]
    exact c.legitB
  have h12 :
      (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) =
        w.1 ⊔ inst.eqSpace U :=
    (blockOneToOne_spans_eq hOne).1.trans
      (blockOneToOne_spans_eq hOne).2.symm
  change
    Module.finrank F2 (w.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) =
        Module.finrank F2 (z.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (w.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (w.1 ⊔ z.1 : Submodule F2 (Space ι)) at hTwo
  have hH1V : inst.eqSpace U ≤ v.1 := by
    exact blockVertex_side_le v
  have hH2W : inst.eqSpace U' ≤ w.1 := by
    exact blockVertex_side_le w
  have hH3Z : inst.eqSpace U'' ≤ z.1 := by
    exact blockVertex_side_le z
  have hcancelH1 :
      (inst.varSpace U' ⊔ inst.varSpace U'') ⊓ inst.eqSpace U ≤
        inst.eqSpace U' ⊔ inst.eqSpace U'' := by
    intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxVar, hxEq⟩
    exact eqSpace_inf_varSpace_sup_le_eqSpace_sup
      (U₁ := U') (U₂ := U) (U₃ := U'') hthin hU hUB' hUB'' hxEq hxVar
  have hSle :
      (w.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        inst.varSpace U' ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace w).trans le_sup_left
    · exact (inst.eqSpace_le_varSpace U'').trans le_sup_right
  have hTle :
      (z.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) ≤
        inst.varSpace U' ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace z).trans le_sup_right
    · exact (inst.eqSpace_le_varSpace U').trans le_sup_left
  have hDle :
      (w.1 ⊔ z.1 : Submodule F2 (Space ι)) ≤
        inst.varSpace U' ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace w).trans le_sup_left
    · exact (blockVertex_le_varSpace z).trans le_sup_right
  have hRS :
      (inst.eqSpace U' ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        w.1 ⊔ inst.eqSpace U'' := by
    apply sup_le
    · exact hH2W.trans le_sup_left
    · exact le_sup_right
  have hRT :
      (inst.eqSpace U' ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        z.1 ⊔ inst.eqSpace U' := by
    apply sup_le
    · exact le_sup_right
    · exact hH3Z.trans le_sup_left
  have hRD :
      (inst.eqSpace U' ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        w.1 ⊔ z.1 := by
    apply sup_le
    · exact hH2W.trans le_sup_left
    · exact hH3Z.trans le_sup_right
  have hAddST := finrank_sup_add_eq_of_inf_le
    (S := (w.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)))
    (T := (z.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)))
    (V := inst.varSpace U' ⊔ inst.varSpace U'')
    (Q := inst.eqSpace U) (R := inst.eqSpace U' ⊔ inst.eqSpace U'')
    hSle hTle hcancelH1 hRS hRT
  have hAddSD := finrank_sup_add_eq_of_inf_le
    (S := (w.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)))
    (T := (w.1 ⊔ z.1 : Submodule F2 (Space ι)))
    (V := inst.varSpace U' ⊔ inst.varSpace U'')
    (Q := inst.eqSpace U) (R := inst.eqSpace U' ⊔ inst.eqSpace U'')
    hSle hDle hcancelH1 hRS hRD
  have hAddEq :
      Module.finrank F2
          ((w.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U :
            Submodule F2 (Space ι)) =
        Module.finrank F2
          ((z.1 ⊔ inst.eqSpace U') ⊔ inst.eqSpace U :
            Submodule F2 (Space ι)) := by
    omega
  have hAddCodim :
      Module.finrank F2
          ((w.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U :
            Submodule F2 (Space ι)) + 1 =
        Module.finrank F2
          ((w.1 ⊔ z.1) ⊔ inst.eqSpace U :
            Submodule F2 (Space ι)) := by
    omega
  have hSNorm :
      ((w.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U :
        Submodule F2 (Space ι)) =
        ((v.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U' :
          Submodule F2 (Space ι)) := by
    calc
      (w.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U =
          (w.1 ⊔ inst.eqSpace U) ⊔ inst.eqSpace U'' := by ac_rfl
      _ = (v.1 ⊔ inst.eqSpace U') ⊔ inst.eqSpace U'' := by rw [← h12]
      _ = (v.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U' := by ac_rfl
  have hTNorm :
      ((z.1 ⊔ inst.eqSpace U') ⊔ inst.eqSpace U :
        Submodule F2 (Space ι)) =
        ((z.1 ⊔ inst.eqSpace U) ⊔ inst.eqSpace U' :
          Submodule F2 (Space ι)) := by
    ac_rfl
  have hDNorm :
      ((w.1 ⊔ z.1) ⊔ inst.eqSpace U :
        Submodule F2 (Space ι)) =
        ((v.1 ⊔ z.1) ⊔ inst.eqSpace U' :
          Submodule F2 (Space ι)) := by
    calc
      (w.1 ⊔ z.1) ⊔ inst.eqSpace U =
          (w.1 ⊔ inst.eqSpace U) ⊔ z.1 := by ac_rfl
      _ = (v.1 ⊔ inst.eqSpace U') ⊔ z.1 := by rw [← h12]
      _ = (v.1 ⊔ z.1) ⊔ inst.eqSpace U' := by ac_rfl
  have hAddEq0 :
      Module.finrank F2
          ((v.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U' :
            Submodule F2 (Space ι)) =
        Module.finrank F2
          ((z.1 ⊔ inst.eqSpace U) ⊔ inst.eqSpace U' :
            Submodule F2 (Space ι)) := by
    rw [← hSNorm, ← hTNorm]
    exact hAddEq
  have hAddCodim0 :
      Module.finrank F2
          ((v.1 ⊔ inst.eqSpace U'') ⊔ inst.eqSpace U' :
            Submodule F2 (Space ι)) + 1 =
        Module.finrank F2
          ((v.1 ⊔ z.1) ⊔ inst.eqSpace U' :
            Submodule F2 (Space ι)) := by
    rw [← hSNorm, ← hDNorm]
    exact hAddCodim
  have hcancelH2 :
      (inst.varSpace U ⊔ inst.varSpace U'') ⊓ inst.eqSpace U' ≤
        inst.eqSpace U ⊔ inst.eqSpace U'' := by
    intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxVar, hxEq⟩
    exact eqSpace_inf_varSpace_sup_le_eqSpace_sup
      (U₁ := U) (U₂ := U') (U₃ := U'') hthin hU' hUB hUB'' hxEq hxVar
  have hS0le :
      (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        inst.varSpace U ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace v).trans le_sup_left
    · exact (inst.eqSpace_le_varSpace U'').trans le_sup_right
  have hT0le :
      (z.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) ≤
        inst.varSpace U ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace z).trans le_sup_right
    · exact (inst.eqSpace_le_varSpace U).trans le_sup_left
  have hD0le :
      (v.1 ⊔ z.1 : Submodule F2 (Space ι)) ≤
        inst.varSpace U ⊔ inst.varSpace U'' := by
    apply sup_le
    · exact (blockVertex_le_varSpace v).trans le_sup_left
    · exact (blockVertex_le_varSpace z).trans le_sup_right
  have hR0S :
      (inst.eqSpace U ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        v.1 ⊔ inst.eqSpace U'' := by
    apply sup_le
    · exact hH1V.trans le_sup_left
    · exact le_sup_right
  have hR0T :
      (inst.eqSpace U ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        z.1 ⊔ inst.eqSpace U := by
    apply sup_le
    · exact le_sup_right
    · exact hH3Z.trans le_sup_left
  have hR0D :
      (inst.eqSpace U ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) ≤
        v.1 ⊔ z.1 := by
    apply sup_le
    · exact hH1V.trans le_sup_left
    · exact hH3Z.trans le_sup_right
  have h0AddST := finrank_sup_add_eq_of_inf_le
    (S := (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)))
    (T := (z.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)))
    (V := inst.varSpace U ⊔ inst.varSpace U'')
    (Q := inst.eqSpace U') (R := inst.eqSpace U ⊔ inst.eqSpace U'')
    hS0le hT0le hcancelH2 hR0S hR0T
  have h0AddSD := finrank_sup_add_eq_of_inf_le
    (S := (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)))
    (T := (v.1 ⊔ z.1 : Submodule F2 (Space ι)))
    (V := inst.varSpace U ⊔ inst.varSpace U'')
    (Q := inst.eqSpace U') (R := inst.eqSpace U ⊔ inst.eqSpace U'')
    hS0le hD0le hcancelH2 hR0S hR0D
  have hFinalEq :
      Module.finrank F2 (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) =
        Module.finrank F2 (z.1 ⊔ inst.eqSpace U : Submodule F2 (Space ι)) := by
    omega
  have hFinalCodim :
      Module.finrank F2 (v.1 ⊔ inst.eqSpace U'' : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (v.1 ⊔ z.1 : Submodule F2 (Space ι)) := by
    omega
  exact ⟨hFinalEq, hFinalCodim⟩

/-- The edge relation of `G_{2:2}` on the global vertex set: two distinct vertices are adjacent
when they satisfy the 1-to-1 or the 2-to-2 rank condition. -/
def globalBlockEdge
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x y : GlobalBlockVertex inst ell k) : Prop :=
  x ≠ y ∧
    (blockOneToOne x.2 y.2 ∨ blockTwoToTwo x.2 y.2)

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `globalBlockEdge` is symmetric. -/
theorem globalBlockEdge_symm
    {inst : ThreeLin ι E} {ell k : ℕ}
    {x y : GlobalBlockVertex inst ell k}
    (h : globalBlockEdge x y) : globalBlockEdge y x := by
  rcases h with ⟨hne, hkind⟩
  refine ⟨Ne.symm hne, ?_⟩
  rcases hkind with hOne | hTwo
  · exact Or.inl (blockOneToOne_symm hOne)
  · exact Or.inr (blockTwoToTwo_symm hTwo)

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `globalBlockEdge` is irreflexive. -/
theorem not_globalBlockEdge_self
    {inst : ThreeLin ι E} {ell k : ℕ}
    (x : GlobalBlockVertex inst ell k) : ¬ globalBlockEdge x x := by
  intro h
  exact h.1 rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] in
/-- Under the 2-to-2 rank condition, the spaces `A = a.span + H_{b.U}` and
`A' = b.span + H_{a.U}` satisfy `dim (A ∩ A') + 1 = dim A'`. -/
theorem aVertex_twoToTwo_inter_finrank
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b)) :
    Module.finrank F2
        ((a.span ⊔ inst.eqSpace b.U) ⊓
          (b.span ⊔ inst.eqSpace a.U) : Submodule F2 (Space ι)) + 1 =
      Module.finrank F2 (b.span ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) := by
  change
    (Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
        Module.finrank F2 (b.span ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) ∧
      Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) + 1 =
        Module.finrank F2 (a.span ⊔ b.span : Submodule F2 (Space ι))) at hTwo
  have hsup :
      (a.span ⊔ inst.eqSpace b.U) ⊔ (b.span ⊔ inst.eqSpace a.U) =
        a.span ⊔ b.span := by
    apply le_antisymm
    · apply sup_le
      · exact sup_le le_sup_left
          ((le_sup_right : inst.eqSpace b.U ≤ b.span).trans le_sup_right)
      · exact sup_le le_sup_right
          ((le_sup_right : inst.eqSpace a.U ≤ a.span).trans le_sup_left)
    · apply sup_le
      · exact (le_sup_left : a.span ≤ a.span ⊔ inst.eqSpace b.U).trans le_sup_left
      · exact (le_sup_left : b.span ≤ b.span ⊔ inst.eqSpace a.U).trans le_sup_right
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq
    (a.span ⊔ inst.eqSpace b.U) (b.span ⊔ inst.eqSpace a.U)
  rw [hsup] at hrank
  omega

omit [Fintype ι] [DecidableEq E] [Fintype E] in
/-- Under the 2-to-2 rank condition, every linear function on `A` has exactly two linear functions
on `A'` with the same restriction to `A ∩ A'`. -/
theorem aVertex_twoToTwo_jointFiber_card
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b))
    (φ : LocalFun (a.span ⊔ inst.eqSpace b.U)) :
    Nat.card {ψ : LocalFun (b.span ⊔ inst.eqSpace a.U) //
      resLE (inf_le_right :
        ((a.span ⊔ inst.eqSpace b.U) ⊓ (b.span ⊔ inst.eqSpace a.U) :
          Submodule F2 (Space ι)) ≤ b.span ⊔ inst.eqSpace a.U) ψ =
        resLE (inf_le_left :
          ((a.span ⊔ inst.eqSpace b.U) ⊓ (b.span ⊔ inst.eqSpace a.U) :
            Submodule F2 (Space ι)) ≤ a.span ⊔ inst.eqSpace b.U) φ} = 2 := by
  apply card_fiber_resLE
  exact (aVertex_twoToTwo_inter_finrank a b hTwo).symm

/-! ## The joint side-space intersection -/

omit [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- For a pairwise-thin instance, a vector of `H_{U'}` lying in the variable space `X_U` lies in
`H_{U ∩ U'}`.

Each equation of `U'` outside `U ∩ U'` has a private variable, which detects its coefficient in
the expansion in `H_{U'}`. This is the first step of the proof of KMS Lemma 4.4. -/
theorem eqSpace_inf_varSpace_le_eqSpace_inter
    {inst : ThreeLin ι E} {U U' : Finset E}
    (hthin : inst.PairwiseThin) (hU' : inst.Legit U') (hUB : inst.LegitB U)
    {x : Space ι} (hxEq : x ∈ inst.eqSpace U')
    (hxVar : x ∈ inst.varSpace U) :
    x ∈ inst.eqSpace (U ∩ U') := by
  classical
  rw [inst.eqSpace_eq_span_range] at hxEq
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hxEq
  let G : E → F2 := fun e => if h : e ∈ U' then g ⟨e, h⟩ else 0
  have hGmem : ∀ e : U', G (e : E) = g e := by
    intro e
    simp [G]
  have hzero : ∀ e : U', e.1 ∉ U → g e = 0 := by
    intro e heU
    obtain ⟨i, hi, hprivate⟩ :=
      exists_private_of_legit (inst := inst) (U := U') (U' := U)
        hthin hU' hUB e.2
    have hiNotVar : i ∉ U.biUnion inst.vars := by
      intro hiU
      obtain ⟨eU, heUmem, hiE⟩ := Finset.mem_biUnion.1 hiU
      have hne : eU ≠ (e : E) := by
        intro heq
        exact heU (heq ▸ heUmem)
      exact hprivate eU (Finset.mem_union_right _ heUmem) hne hiE
    have hiZero : x i = 0 := by
      by_contra hiNe
      exact hiNe ((inst.mem_varSpace.1 hxVar) i hiNotVar)
    have hiCoeff : x i = g e := by
      rw [← hg]
      exact sum_eqVec_apply hU' g (e := e) hi
    calc
      g e = x i := hiCoeff.symm
      _ = 0 := hiZero
  have hsum : x = ∑ e ∈ U', G e • inst.eqVec e := by
    rw [← hg, ← Finset.sum_coe_sort U' fun e => G e • inst.eqVec e]
    exact Finset.sum_congr rfl fun e _ => by rw [hGmem e]
  have hrestrict :
      ∑ e ∈ U', G e • inst.eqVec e =
        ∑ e ∈ U ∩ U', G e • inst.eqVec e := by
    refine (Finset.sum_subset (Finset.inter_subset_right) ?_).symm
    intro e heU' heNotInter
    have heNotU : e ∉ U := by
      intro heU
      exact heNotInter (Finset.mem_inter.2 ⟨heU, heU'⟩)
    have hGzero : G e = 0 := by
      dsimp [G]
      rw [dite_eq_left heU']
      exact hzero ⟨e, heU'⟩ heNotU
    rw [hGzero, zero_smul]
  rw [hsum, hrestrict]
  exact Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ _ (inst.eqVec_mem_eqSpace he)

omit [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- For a pairwise-thin instance and legitimate `U'`, the complement `L` of a block vertex meets
`H_U + H_{U'}` only in `0`. This is what allows a color to be extended across the other tuple's
side condition (KMS Lemma 4.4). -/
theorem aVertex_L_inf_eqSpace_sup_eqSpace_bot
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') :
    a.L ⊓ (inst.eqSpace a.U ⊔ inst.eqSpace U') = ⊥ := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxL, hxJoint⟩
    rcases Submodule.mem_sup.1 hxJoint with ⟨h, hH, h', hH', hsum⟩
    have hxVar : x ∈ inst.varSpace a.U := a.L_le hxL
    have hVar : h ∈ inst.varSpace a.U := inst.eqSpace_le_varSpace a.U hH
    have h'Var : h' ∈ inst.varSpace a.U := by
      have h'Eq : h' = x + h := by
        calc
          h' = (h + h) + h' := by
            rw [add_self_eq_zero, zero_add]
          _ = h + (h + h') := by rw [add_assoc]
          _ = h + x := by rw [hsum]
          _ = x + h := by rw [add_comm]
      rw [h'Eq]
      exact (inst.varSpace a.U).add_mem hxVar hVar
    have h'Inter := eqSpace_inf_varSpace_le_eqSpace_inter
      (inst := inst) (U := a.U) (U' := U') hthin hU' a.legitB hH' h'Var
    have hInterU : h' ∈ inst.eqSpace a.U := by
      apply Submodule.span_mono
        (Set.image_mono (fun e he => (Finset.mem_inter.1 he).1))
      exact h'Inter
    have hxEqU : x ∈ inst.eqSpace a.U := by
      rw [← hsum]
      exact (inst.eqSpace a.U).add_mem hH hInterU
    have hxInf : x ∈ a.L ⊓ inst.eqSpace a.U := ⟨hxL, hxEqU⟩
    rw [a.L_inf] at hxInf
    exact (Submodule.mem_bot F2).1 hxInf
  · exact bot_le

/-! ## Unique extension to the joint space (KMS Lemma 4.4) -/

/-- The joint space `L + H_U + H_{U'}` of KMS Lemma 4.4. -/
def aVertexJointSpace
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    (U' : Finset E) : Submodule F2 (Space ι) :=
  a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `aVertexJointSpace a U'` equals `a.span + H_{U'}`. -/
theorem aVertexJointSpace_eq_span_sup
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    (U' : Finset E) :
    aVertexJointSpace a U' =
      (a.span ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) := by
  change a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U') =
    (a.L ⊔ inst.eqSpace a.U) ⊔ inst.eqSpace U'
  ac_rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] in
/-- `aVertex_twoToTwo_jointFiber_card` stated for the spaces `aVertexJointSpace a b.U` and
`aVertexJointSpace b a.U`. -/
theorem aVertex_twoToTwo_jointSpaceFiber_card
    {inst : ThreeLin ι E} {ell : ℕ}
    (a b : AVertex inst k ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b))
    (φ : LocalFun (aVertexJointSpace a b.U)) :
    Nat.card {ψ : LocalFun (aVertexJointSpace b a.U) //
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ =
        resLE (inf_le_left :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ} = 2 := by
  apply card_fiber_resLE
  rw [aVertexJointSpace_eq_span_sup a b.U,
    aVertexJointSpace_eq_span_sup b a.U]
  exact (aVertex_twoToTwo_inter_finrank a b hTwo).symm

/-- Colors of the block vertex `a`: linear functions on `a.span = L + H_U` that respect the side
condition of `U`. -/
def aVertexSideColor
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell) : Type _ :=
  {g : LocalFun a.span //
    (inst.sideCondition a.U).Respects
      (le_sup_right : (inst.sideCondition a.U).H ≤ a.span) g}

/-- Linear functions on the joint space `L + H_U + H_{U'}` that respect the side conditions of
both `U'` and `U`. -/
def aVertexJointSideColor
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    (U' : Finset E) : Type _ :=
  {φ : LocalFun (aVertexJointSpace a U') //
    (inst.sideCondition U').Respects
        (by
          simpa only [ThreeLin.sideCondition_H] using
            (le_trans le_sup_right le_sup_right :
              inst.eqSpace U' ≤ aVertexJointSpace a U')) φ ∧
    (inst.sideCondition a.U).Respects
        (by
          change inst.eqSpace a.U ≤ aVertexJointSpace a U'
          exact le_trans le_sup_left le_sup_right) φ}

/-- Restrict a joint side color back to the original block span. -/
def aVertexJointSideColor_restrict
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E} (F : aVertexJointSideColor a U') :
    aVertexSideColor a := by
  have hspan : a.span ≤ aVertexJointSpace a U' := by
    change a.L ⊔ inst.eqSpace a.U ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  have hUleSpan : inst.eqSpace a.U ≤ a.span := le_sup_right
  refine ⟨resLE hspan F.1, ?_⟩
  change resLE hUleSpan (resLE hspan F.1) = inst.eqFun a.U
  calc
    resLE hUleSpan (resLE hspan F.1) =
        resLE (le_trans hUleSpan hspan) F.1 := by rw [resLE_trans]
    _ = inst.eqFun a.U := F.2.2

/-- The relation "`φ` is an extension of `f`": `φ` is a linear function on `L + H_U + H_{U'}`
that respects the side condition of `U'` and restricts to `f` on `L + H_U`. -/
def aVertexJointExtension
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E} (f : aVertexSideColor a)
    (φ : LocalFun (aVertexJointSpace a U')) : Prop :=
  (inst.sideCondition U').Respects
      (by
        simpa only [ThreeLin.sideCondition_H] using
          (le_trans le_sup_right le_sup_right :
            inst.eqSpace U' ≤ aVertexJointSpace a U')) φ ∧
    resLE (show (a.L ⊔ inst.eqSpace a.U) ≤
      aVertexJointSpace a U' from
        sup_le le_sup_left (le_trans le_sup_left le_sup_right)) φ = f.1

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem aVertexJointSideColor_restrict_extension
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E} (F : aVertexJointSideColor a U') :
    aVertexJointExtension (U' := U') a
      (aVertexJointSideColor_restrict a F) F.1 := by
  refine ⟨F.2.1, ?_⟩
  rfl

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- A joint extension also respects the original `U` side condition, because
its restriction to `a.span` is the original side-respecting color. -/
theorem aVertex_jointExtension_respects_left
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E} (f : aVertexSideColor a)
    {φ : LocalFun (aVertexJointSpace a U')}
    (hφ : aVertexJointExtension (U' := U') a f φ) :
    (inst.sideCondition a.U).Respects
      (show (inst.sideCondition a.U).H ≤ aVertexJointSpace a U' from by
        change inst.eqSpace a.U ≤ aVertexJointSpace a U'
        exact le_trans le_sup_left le_sup_right) φ := by
  rcases hφ with ⟨_, hφSpan⟩
  have hspan : a.span ≤ aVertexJointSpace a U' := by
    change a.L ⊔ inst.eqSpace a.U ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  have hUleSpan : inst.eqSpace a.U ≤ a.span := le_sup_right
  change resLE (show inst.eqSpace a.U ≤ aVertexJointSpace a U' from
    le_trans hUleSpan hspan) φ = inst.eqFun a.U
  calc
    resLE (le_trans hUleSpan hspan) φ =
        resLE hUleSpan (resLE hspan φ) := by rw [resLE_trans]
    _ = resLE hUleSpan f.1 := by rw [hφSpan]
    _ = inst.eqFun a.U := f.2

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- For a pairwise-thin instance and legitimate `U`, `U'`, some linear function on `H_U + H_{U'}`
restricts to the prescribed side colors on both `H_U` and `H_{U'}`. The proof takes a witness of
the separated union of `U` and `U'`. -/
theorem eqSpace_jointFunction_exists
    {inst : ThreeLin ι E} {U U' : Finset E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U)
    (hU' : inst.Legit U') (hUB : inst.LegitB U)
    (hUB' : inst.LegitB U') :
    ∃ h : LocalFun (inst.eqSpace U ⊔ inst.eqSpace U'),
      resLE (le_sup_left : inst.eqSpace U ≤
        inst.eqSpace U ⊔ inst.eqSpace U') h = inst.eqFun U ∧
      resLE (le_sup_right : inst.eqSpace U' ≤
        inst.eqSpace U ⊔ inst.eqSpace U') h = inst.eqFun U' := by
  have hsep := separated_union (inst := inst) hthin hU hU'
    hUB hUB'
  obtain ⟨z, hz⟩ := exists_witness_of_separated inst hsep
  refine ⟨globalRes (dotFun z) (inst.eqSpace U ⊔ inst.eqSpace U'), ?_, ?_⟩
  · rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU (fun e he =>
      hz e (Finset.mem_union_left _ he))
  · rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU' (fun e he =>
      hz e (Finset.mem_union_right _ he))

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- When `L ⊓ (H_U + H_{U'}) = 0`, the extension of `f` built from its restriction to `L` and a
common function on `H_U + H_{U'}` restricts to `f` on the block span. -/
theorem aVertex_jointExtension_restricts
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E}
    (hjoint : a.L ⊓ (inst.eqSpace a.U ⊔ inst.eqSpace U') = ⊥)
    (hBoth : LocalFun (inst.eqSpace a.U ⊔ inst.eqSpace U'))
    (hBothU :
      resLE (le_sup_left : inst.eqSpace a.U ≤
        inst.eqSpace a.U ⊔ inst.eqSpace U') hBoth = inst.eqFun a.U)
    (f : aVertexSideColor a) :
    resLE
        (show a.span ≤ aVertexJointSpace a U' from by
          change a.L ⊔ inst.eqSpace a.U ≤
            a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
          exact sup_le le_sup_left (le_trans le_sup_left le_sup_right))
        (extend hjoint
          (resLE (le_sup_left : a.L ≤ a.span) f.1) hBoth) = f.1 := by
  let fL : LocalFun a.L :=
    resLE (le_sup_left : a.L ≤ a.span) f.1
  let φ₀ : LocalFun (a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')) :=
    extend hjoint fL hBoth
  have hspan : a.span ≤ a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U') := by
    change a.L ⊔ inst.eqSpace a.U ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  have hUleSpan : inst.eqSpace a.U ≤ a.span := by
    exact le_sup_right
  have hUleJoint : inst.eqSpace a.U ≤
      inst.eqSpace a.U ⊔ inst.eqSpace U' := le_sup_left
  have hJointleAll : inst.eqSpace a.U ⊔ inst.eqSpace U' ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U') := le_sup_right
  have hφSpanL :
      resLE (le_sup_left : a.L ≤ a.span) (resLE hspan φ₀) = fL := by
    calc
      resLE (le_sup_left : a.L ≤ a.span) (resLE hspan φ₀) =
          resLE (le_sup_left : a.L ≤
            a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')) φ₀ := by
        rw [resLE_trans]
      _ = fL := by
        dsimp [φ₀]
        exact extend_restrict_left hjoint fL hBoth
  have hφSpanU :
      resLE hUleSpan (resLE hspan φ₀) = inst.eqFun a.U := by
    calc
      resLE hUleSpan (resLE hspan φ₀) =
          resLE hUleJoint (resLE hJointleAll φ₀) := by
        rw [resLE_trans, resLE_trans]
      _ = resLE hUleJoint hBoth := by
        dsimp [φ₀]
        have hinner : resLE hJointleAll (extend hjoint fL hBoth) = hBoth :=
          extend_restrict_right hjoint fL hBoth
        rw [hinner]
      _ = inst.eqFun a.U := hBothU
  have hφSpanExt : resLE hspan φ₀ =
      extend a.L_inf fL (inst.eqFun a.U) := by
    exact eq_extend a.L_inf fL (inst.eqFun a.U) (resLE hspan φ₀)
      hφSpanL hφSpanU
  have hfExt : f.1 = extend a.L_inf fL (inst.eqFun a.U) := by
    exact eq_extend a.L_inf fL (inst.eqFun a.U) f.1 (by rfl) f.2
  exact hφSpanExt.trans hfExt.symm

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem aVertex_jointExtension_respects
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    {U' : Finset E}
    (hjoint : a.L ⊓ (inst.eqSpace a.U ⊔ inst.eqSpace U') = ⊥)
    (hBoth : LocalFun (inst.eqSpace a.U ⊔ inst.eqSpace U'))
    (hBothU' :
      resLE (le_sup_right : inst.eqSpace U' ≤
        inst.eqSpace a.U ⊔ inst.eqSpace U') hBoth = inst.eqFun U')
    (fL : LocalFun a.L) :
    (inst.sideCondition U').Respects
      (show (inst.sideCondition U').H ≤ aVertexJointSpace a U' from by
        simpa only [ThreeLin.sideCondition_H] using
          (le_trans le_sup_right le_sup_right :
            inst.eqSpace U' ≤ aVertexJointSpace a U'))
      (extend hjoint fL hBoth) := by
  have hU'leJoint : inst.eqSpace U' ≤
      inst.eqSpace a.U ⊔ inst.eqSpace U' := le_sup_right
  have hJointleAll : inst.eqSpace a.U ⊔ inst.eqSpace U' ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U') := le_sup_right
  change resLE (show inst.eqSpace U' ≤
    a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U') from
      le_trans hU'leJoint hJointleAll) (extend hjoint fL hBoth) =
        inst.eqFun U'
  calc
    resLE (le_trans hU'leJoint hJointleAll) (extend hjoint fL hBoth) =
        resLE hU'leJoint (resLE hJointleAll (extend hjoint fL hBoth)) := by
      rw [resLE_trans]
    _ = resLE hU'leJoint hBoth := by
      have hinner : resLE hJointleAll (extend hjoint fL hBoth) = hBoth :=
        extend_restrict_right hjoint fL hBoth
      rw [hinner]
    _ = inst.eqFun U' := hBothU'

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Existence part of KMS Lemma 4.4: a side-respecting color on `L ⊔ H_U` has an extension to
`L ⊔ (H_U ⊔ H_{U'})` that respects the side condition of `U'` and restricts to the color on the
whole block span. Uniqueness is `aVertex_jointColorExtension_existsUnique`. -/
theorem aVertex_jointColorExtension_exists
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') (hUB' : inst.LegitB U')
    (f : aVertexSideColor a) :
    ∃ φ : LocalFun (aVertexJointSpace a U'),
      aVertexJointExtension (U' := U') a f φ := by
  have hjoint := aVertex_L_inf_eqSpace_sup_eqSpace_bot
    (inst := inst) hthin a hU'
  obtain ⟨hBoth, hBothU, hBothU'⟩ := eqSpace_jointFunction_exists
    (inst := inst) (U := a.U) (U' := U') hthin a.legit hU'
      a.legitB hUB'
  let fL : LocalFun a.L :=
    resLE (le_sup_left : a.L ≤ a.span) f.1
  let φ₀ : LocalFun (a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')) :=
    extend hjoint fL hBoth
  have hφSpan := aVertex_jointExtension_restricts
    (inst := inst) a hjoint hBoth hBothU f
  have hφU' := aVertex_jointExtension_respects
    (inst := inst) a hjoint hBoth hBothU' fL
  exact ⟨φ₀, ⟨hφU', hφSpan⟩⟩

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem aVertex_jointColorExtension_unique
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') (hUB' : inst.LegitB U')
    (f : aVertexSideColor a)
    {φ ψ : LocalFun (aVertexJointSpace a U')}
    (hφ : aVertexJointExtension (U' := U') a f φ)
    (hψ : aVertexJointExtension (U' := U') a f ψ) :
    φ = ψ := by
  have hjoint := aVertex_L_inf_eqSpace_sup_eqSpace_bot
    (inst := inst) hthin a hU'
  have hsep := separated_union (inst := inst) hthin a.legit hU'
    a.legitB hUB'
  obtain ⟨z, hz⟩ := exists_witness_of_separated inst hsep
  let hBoth : LocalFun (inst.eqSpace a.U ⊔ inst.eqSpace U') :=
    globalRes (dotFun z) (inst.eqSpace a.U ⊔ inst.eqSpace U')
  have hBothU :
      resLE (le_sup_left : inst.eqSpace a.U ≤
        inst.eqSpace a.U ⊔ inst.eqSpace U') hBoth = inst.eqFun a.U := by
    dsimp [hBoth]
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst a.legit (fun e he =>
      hz e (Finset.mem_union_left _ he))
  have hBothU' :
      resLE (le_sup_right : inst.eqSpace U' ≤
        inst.eqSpace a.U ⊔ inst.eqSpace U') hBoth = inst.eqFun U' := by
    dsimp [hBoth]
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hU' (fun e he =>
      hz e (Finset.mem_union_right _ he))
  have hspan : a.span ≤ aVertexJointSpace a U' := by
    change a.L ⊔ inst.eqSpace a.U ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  have hUleSpan : inst.eqSpace a.U ≤ a.span := by
    exact le_sup_right
  have hUleJoint : inst.eqSpace a.U ≤
      inst.eqSpace a.U ⊔ inst.eqSpace U' := le_sup_left
  have hU'leJoint : inst.eqSpace U' ≤
      inst.eqSpace a.U ⊔ inst.eqSpace U' := le_sup_right
  have hJointleAll : inst.eqSpace a.U ⊔ inst.eqSpace U' ≤
      aVertexJointSpace a U' := le_sup_right
  rcases hφ with ⟨hφU', hφSpan⟩
  rcases hψ with ⟨hψU', hψSpan⟩
  have hφL :
      resLE (le_sup_left : a.L ≤ aVertexJointSpace a U') φ =
        resLE (le_sup_left : a.L ≤ a.span) f.1 := by
    calc
      resLE (le_sup_left : a.L ≤ aVertexJointSpace a U') φ =
          resLE (le_sup_left : a.L ≤ a.span) (resLE hspan φ) := by
        rw [resLE_trans]
        rfl
      _ = resLE (le_sup_left : a.L ≤ a.span) f.1 := by rw [hφSpan]
  have hψL :
      resLE (le_sup_left : a.L ≤ aVertexJointSpace a U') ψ =
        resLE (le_sup_left : a.L ≤ a.span) f.1 := by
    calc
      resLE (le_sup_left : a.L ≤ aVertexJointSpace a U') ψ =
          resLE (le_sup_left : a.L ≤ a.span) (resLE hspan ψ) := by
        rw [resLE_trans]
        rfl
      _ = resLE (le_sup_left : a.L ≤ a.span) f.1 := by rw [hψSpan]
  have hφU :
      resLE hUleJoint (resLE hJointleAll φ) = inst.eqFun a.U := by
    have hφSpanU :
        resLE hUleSpan (resLE hspan φ) = inst.eqFun a.U := by
      calc
        resLE hUleSpan (resLE hspan φ) = resLE hUleSpan f.1 := by
          rw [hφSpan]
        _ = inst.eqFun a.U := f.2
    calc
      resLE hUleJoint (resLE hJointleAll φ) =
          resLE hUleSpan (resLE hspan φ) := by
        rw [resLE_trans, resLE_trans]
      _ = inst.eqFun a.U := hφSpanU
  have hφU'Joint :
      resLE hU'leJoint (resLE hJointleAll φ) = inst.eqFun U' := by
    change resLE (le_trans hU'leJoint hJointleAll) φ = inst.eqFun U'
    exact hφU'
  have hψU :
      resLE hUleJoint (resLE hJointleAll ψ) = inst.eqFun a.U := by
    have hψSpanU :
        resLE hUleSpan (resLE hspan ψ) = inst.eqFun a.U := by
      calc
        resLE hUleSpan (resLE hspan ψ) = resLE hUleSpan f.1 := by
          rw [hψSpan]
        _ = inst.eqFun a.U := f.2
    calc
      resLE hUleJoint (resLE hJointleAll ψ) =
          resLE hUleSpan (resLE hspan ψ) := by
        rw [resLE_trans, resLE_trans]
      _ = inst.eqFun a.U := hψSpanU
  have hψU'Joint :
      resLE hU'leJoint (resLE hJointleAll ψ) = inst.eqFun U' := by
    change resLE (le_trans hU'leJoint hJointleAll) ψ = inst.eqFun U'
    exact hψU'
  have hφJoint : resLE hJointleAll φ = hBoth := by
    apply eq_of_resLE_eq_of_sup_le le_sup_left le_sup_right le_rfl
    · exact hφU.trans hBothU.symm
    · exact hφU'Joint.trans hBothU'.symm
  have hψJoint : resLE hJointleAll ψ = hBoth := by
    apply eq_of_resLE_eq_of_sup_le le_sup_left le_sup_right le_rfl
    · exact hψU.trans hBothU.symm
    · exact hψU'Joint.trans hBothU'.symm
  apply eq_of_restrict_eq hjoint φ ψ
  · exact hφL.trans hψL.symm
  · exact hφJoint.trans hψJoint.symm

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem aVertex_jointColorExtension_existsUnique
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') (hUB' : inst.LegitB U')
    (f : aVertexSideColor a) :
    ∃! φ : LocalFun (aVertexJointSpace a U'),
      aVertexJointExtension (U' := U') a f φ := by
  obtain ⟨φ, hφ⟩ := aVertex_jointColorExtension_exists
    (inst := inst) hthin a hU' hUB' f
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  exact aVertex_jointColorExtension_unique
    (inst := inst) hthin a hU' hUB' f hψ hφ

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- KMS Lemma 4.4 as an equivalence: sending a color of `a` to its unique extension identifies the
colors of `a` with the linear functions on `L + H_U + H_{U'}` respecting both side conditions. -/
noncomputable def aVertex_jointSideColorEquiv
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') (hUB' : inst.LegitB U') :
    aVertexSideColor a ≃ aVertexJointSideColor a U' := by
  classical
  let extendColor : aVertexSideColor a → aVertexJointSideColor a U' :=
    fun f => by
      have h := aVertex_jointColorExtension_existsUnique
        (inst := inst) hthin a hU' hUB' f
      let φ := Classical.choose h.exists
      have hφ : aVertexJointExtension (U' := U') a f φ :=
        Classical.choose_spec h.exists
      exact ⟨φ, ⟨hφ.1,
        aVertex_jointExtension_respects_left (inst := inst) a f hφ⟩⟩
  have hext : ∀ f, aVertexJointExtension (U' := U') a f (extendColor f).1 := by
    intro f
    dsimp [extendColor]
    have h := aVertex_jointColorExtension_existsUnique
      (inst := inst) hthin a hU' hUB' f
    exact Classical.choose_spec h.exists
  have hrestrict : ∀ f,
      aVertexJointSideColor_restrict a (extendColor f) = f := by
    intro f
    apply Subtype.ext
    exact (hext f).2
  have hinj : Function.Injective extendColor := by
    intro f g hfg
    calc
      f = aVertexJointSideColor_restrict a (extendColor f) := (hrestrict f).symm
      _ = aVertexJointSideColor_restrict a (extendColor g) := by rw [hfg]
      _ = g := hrestrict g
  have hsurj : Function.Surjective extendColor := by
    intro F
    let f := aVertexJointSideColor_restrict a F
    have hF := aVertexJointSideColor_restrict_extension a F
    have hEq : extendColor f = F := by
      apply Subtype.ext
      exact aVertex_jointColorExtension_unique
        (inst := inst) hthin a hU' hUB' f (hext f) hF
    exact ⟨f, hEq⟩
  exact Equiv.ofBijective extendColor ⟨hinj, hsurj⟩

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `aVertex_jointSideColorEquiv f` is an extension of `f`. -/
theorem aVertex_jointSideColorEquiv_extension
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a : AVertex inst k ell) {U' : Finset E}
    (hU' : inst.Legit U') (hUB' : inst.LegitB U')
    (f : aVertexSideColor a) :
    aVertexJointExtension (U' := U') a f
      (aVertex_jointSideColorEquiv hthin a hU' hUB' f).1 := by
  dsimp [aVertex_jointSideColorEquiv]
  have h := aVertex_jointColorExtension_existsUnique
    (inst := inst) hthin a hU' hUB' f
  exact Classical.choose_spec h.exists

/-- The 2-to-2 constraint of `G_{2:2}` on colors of explicit vertices `a`, `b`: the unique joint
extensions of the two colors agree on the intersection of the two joint spaces. -/
noncomputable def aVertexTwoToTwoAgrees
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin) (a b : AVertex inst k ell)
    (f : aVertexSideColor a) (g : aVertexSideColor b) : Prop :=
  resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U)
      ((aVertex_jointSideColorEquiv hthin a b.legit b.legitB f).1) =
    resLE (inf_le_right :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
      ((aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1)

/-- Forgetting the side conditions is a bijection between joint side colors and joint linear
functions with a fixed restriction `u` to the intersection of the two joint spaces, when `u`
already satisfies both side conditions. -/
noncomputable def aVertex_jointSideColor_fiberEquiv
    {inst : ThreeLin ι E} {ell : ℕ}
    {a b : AVertex inst k ell}
    {u : LocalFun
      ((aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) :
        Submodule F2 (Space ι))}
    (hAI : inst.eqSpace a.U ≤
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)))
    (hBI : inst.eqSpace b.U ≤
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)))
    (huA : (inst.sideCondition a.U).Respects hAI u)
    (huB : (inst.sideCondition b.U).Respects hBI u) :
    {ψ : aVertexJointSideColor b a.U //
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ.1 = u} ≃
    {ψ : LocalFun (aVertexJointSpace b a.U) //
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ = u} := by
  have hA_B : inst.eqSpace a.U ≤ aVertexJointSpace b a.U := by
    change inst.eqSpace a.U ≤ b.L ⊔ (inst.eqSpace b.U ⊔ inst.eqSpace a.U)
    exact le_trans le_sup_right le_sup_right
  have hB_B : inst.eqSpace b.U ≤ aVertexJointSpace b a.U := by
    change inst.eqSpace b.U ≤ b.L ⊔ (inst.eqSpace b.U ⊔ inst.eqSpace a.U)
    exact le_trans le_sup_left le_sup_right
  have hA_respects : ∀ ψ : {ψ : LocalFun (aVertexJointSpace b a.U) //
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ = u},
      (inst.sideCondition a.U).Respects hA_B ψ.1 := by
    intro ψ
    change resLE hA_B ψ.1 = inst.eqFun a.U
    calc
      resLE hA_B ψ.1 = resLE hAI (resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ.1) := by
        rw [resLE_trans]
      _ = resLE hAI u := by rw [ψ.2]
      _ = inst.eqFun a.U := huA
  have hB_respects : ∀ ψ : {ψ : LocalFun (aVertexJointSpace b a.U) //
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
          Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ = u},
      (inst.sideCondition b.U).Respects hB_B ψ.1 := by
    intro ψ
    change resLE hB_B ψ.1 = inst.eqFun b.U
    calc
      resLE hB_B ψ.1 = resLE hBI (resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ.1) := by
        rw [resLE_trans]
      _ = resLE hBI u := by rw [ψ.2]
      _ = inst.eqFun b.U := huB
  exact
    { toFun := fun ψ => ⟨ψ.1.1, ψ.2⟩
      invFun := fun ψ =>
        ⟨⟨ψ.1, hA_respects ψ, hB_respects ψ⟩, ψ.2⟩
      left_inv := by intro ψ; rfl
      right_inv := by intro ψ; rfl }

omit [Fintype E] in
/-- Across a 2-to-2 edge between explicit vertices, every color `f` of `a` has exactly two colors
`g` of `b` with `aVertexTwoToTwoAgrees f g`. The proof identifies these colors, via
`aVertex_jointSideColorEquiv`, with the extensions of a fixed function on the intersection of the
joint spaces, and uses `aVertex_twoToTwo_jointSpaceFiber_card`. -/
theorem aVertex_twoToTwoColorFiber_card
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin) (a b : AVertex inst k ell)
    (hTwo : blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b))
    (f : aVertexSideColor a) :
    Nat.card {g : aVertexSideColor b //
      aVertexTwoToTwoAgrees hthin a b f g} = 2 := by
  classical
  let eA : aVertexSideColor a ≃ aVertexJointSideColor a b.U :=
    aVertex_jointSideColorEquiv hthin a b.legit b.legitB
  let eB : aVertexSideColor b ≃ aVertexJointSideColor b a.U :=
    aVertex_jointSideColorEquiv hthin b a.legit a.legitB
  let φ : aVertexJointSideColor a b.U := eA f
  have hAA : inst.eqSpace a.U ≤ aVertexJointSpace a b.U := by
    change inst.eqSpace a.U ≤ a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace b.U)
    exact le_trans le_sup_left le_sup_right
  have hAB : inst.eqSpace a.U ≤ aVertexJointSpace b a.U := by
    change inst.eqSpace a.U ≤ b.L ⊔ (inst.eqSpace b.U ⊔ inst.eqSpace a.U)
    exact le_trans le_sup_right le_sup_right
  have hBA : inst.eqSpace b.U ≤ aVertexJointSpace a b.U := by
    change inst.eqSpace b.U ≤ a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace b.U)
    exact le_trans le_sup_right le_sup_right
  have hBB : inst.eqSpace b.U ≤ aVertexJointSpace b a.U := by
    change inst.eqSpace b.U ≤ b.L ⊔ (inst.eqSpace b.U ⊔ inst.eqSpace a.U)
    exact le_trans le_sup_left le_sup_right
  have hAI : inst.eqSpace a.U ≤
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) := le_inf hAA hAB
  have hBI : inst.eqSpace b.U ≤
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) := le_inf hBA hBB
  let u : LocalFun
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) :=
    resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ.1
  have huA : (inst.sideCondition a.U).Respects hAI u := by
    change resLE hAI u = inst.eqFun a.U
    dsimp [u]
    rw [resLE_trans]
    exact φ.2.2
  have huB : (inst.sideCondition b.U).Respects hBI u := by
    change resLE hBI u = inst.eqFun b.U
    dsimp [u]
    rw [resLE_trans]
    exact φ.2.1
  have hpred : ∀ g : aVertexSideColor b,
      aVertexTwoToTwoAgrees hthin a b f g ↔
        resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
          (eB g).1 = u := by
    intro g
    change
      resLE (inf_le_left :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U)
          φ.1 =
        resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
          (eB g).1 ↔
      resLE (inf_le_right :
          (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
            Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U)
          (eB g).1 = u
    change _ = _ ↔ _ = resLE (inf_le_left :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U) φ.1
    exact eq_comm
  let eFiber :
      {g : aVertexSideColor b //
          aVertexTwoToTwoAgrees hthin a b f g} ≃
        {ψ : aVertexJointSideColor b a.U //
          resLE (inf_le_right :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ.1 = u} :=
    Equiv.subtypeEquiv eB (fun g => hpred g)
  calc
    Nat.card {g : aVertexSideColor b //
        aVertexTwoToTwoAgrees hthin a b f g} =
        Nat.card {ψ : aVertexJointSideColor b a.U //
          resLE (inf_le_right :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ.1 = u} :=
      Nat.card_congr eFiber
    _ = Nat.card {ψ : LocalFun (aVertexJointSpace b a.U) //
          resLE (inf_le_right :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
              Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U) ψ = u} :=
      Nat.card_congr (aVertex_jointSideColor_fiberEquiv hAI hBI huA huB)
    _ = 2 := by
      simpa only [u] using
        (aVertex_twoToTwo_jointSpaceFiber_card a b hTwo φ.1)

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `aVertexJointSpace a U'` is the span of the block vertex of `a` plus `H_{U'}`. -/
theorem aVertex_jointSpace_eq_blockJointSpace
    {inst : ThreeLin ι E} {ell : ℕ} (a : AVertex inst k ell)
    (U' : Finset E) :
    aVertexJointSpace a U' =
      (aVertexBlockVertex a).1 ⊔ inst.eqSpace U' := by
  rw [aVertexJointSpace_eq_span_sup]
  rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `aVertexJointSpace a U' = v + H_{U'}` for any block vertex `v` with the same span as `a`. -/
theorem aVertex_jointSpace_eq_witnessBlockJointSpace
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (a : AVertex inst k ell) (v : BlockVertex inst ell k U)
    (hV : a.span = v.1) (U' : Finset E) :
    aVertexJointSpace a U' = v.1 ⊔ inst.eqSpace U' := by
  rw [aVertexJointSpace_eq_span_sup, hV]

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- Restriction commutes with transporting a local function across an equal
ambient subspace. -/
theorem resLE_equivCast
    {D A B : Submodule F2 (Space ι)} (h : A = B)
    (hDA : D ≤ A) (hDB : D ≤ B) (φ : LocalFun B) :
    resLE hDA
        (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) h).symm φ) =
      resLE hDB φ := by
  subst B
  rfl

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
  [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Restriction also commutes with transporting both its domain and ambient
subspace. -/
theorem resLE_equivCast_both
    {I J A B : Submodule F2 (Space ι)} (hI : I = J) (hA : A = B)
    (hIA : I ≤ A) (hJB : J ≤ B) (φ : LocalFun B) :
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hI)
        (resLE hIA
          (Equiv.cast
            (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hA).symm φ)) =
      resLE hJB φ := by
  subst J
  subst B
  rfl

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- For a block vertex `v` with the same span as `a`, the extension condition on
`v + H_{U'}` is equivalent to `aVertexJointExtension` after transporting along the equality of
the ambient spaces. -/
theorem aVertex_blockJointExtension_iff
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (a : AVertex inst k ell) (v : BlockVertex inst ell k U)
    (hV : a.span = v.1) {U' : Finset E} (f : aVertexSideColor a)
    (φ : LocalFun (v.1 ⊔ inst.eqSpace U')) :
    ((inst.sideCondition U').Respects
        (show (inst.sideCondition U').H ≤ v.1 ⊔ inst.eqSpace U' from by
          change inst.eqSpace U' ≤ v.1 ⊔ inst.eqSpace U'
          exact le_sup_right) φ ∧
      resLE (le_sup_left : v.1 ≤ v.1 ⊔ inst.eqSpace U') φ =
        Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hV) f.1) ↔
      aVertexJointExtension (U' := U') a f
        (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
          (aVertex_jointSpace_eq_witnessBlockJointSpace a v hV U')).symm φ) := by
  let hSpace := aVertex_jointSpace_eq_witnessBlockJointSpace a v hV U'
  let hBlockSide : (inst.sideCondition U').H ≤ v.1 ⊔ inst.eqSpace U' := by
    change inst.eqSpace U' ≤ v.1 ⊔ inst.eqSpace U'
    exact le_sup_right
  let hJointSide : (inst.sideCondition U').H ≤ aVertexJointSpace a U' := by
    change inst.eqSpace U' ≤ aVertexJointSpace a U'
    exact le_trans le_sup_right le_sup_right
  let hBlockSpan : v.1 ≤ v.1 ⊔ inst.eqSpace U' := le_sup_left
  let hBlockSpanA : a.span ≤ v.1 ⊔ inst.eqSpace U' :=
    hV.le.trans hBlockSpan
  let eV : LocalFun a.span ≃ LocalFun v.1 :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hV)
  let hJointSpan : a.span ≤ aVertexJointSpace a U' := by
    change a.L ⊔ inst.eqSpace a.U ≤
      a.L ⊔ (inst.eqSpace a.U ⊔ inst.eqSpace U')
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  unfold aVertexJointExtension
  constructor
  · intro h
    rcases h with ⟨hside, hspan⟩
    refine ⟨?_, ?_⟩
    · change resLE hJointSide
          (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpace).symm φ) = inst.eqFun U'
      change resLE hBlockSide φ = inst.eqFun U' at hside
      exact (resLE_equivCast hSpace hJointSide hBlockSide φ).trans hside
    · change resLE hJointSpan
          (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpace).symm φ) =
        f.1
      have hspanA : resLE hBlockSpanA φ = f.1 := by
        apply eV.injective
        calc
          eV (resLE hBlockSpanA φ) = resLE hBlockSpan φ :=
            resLE_equivCast_both hV rfl hBlockSpanA hBlockSpan φ
          _ = eV f.1 := hspan
      exact (resLE_equivCast hSpace hJointSpan hBlockSpanA φ).trans hspanA
  · intro h
    rcases h with ⟨hside, hspan⟩
    refine ⟨?_, ?_⟩
    · change resLE hBlockSide φ = inst.eqFun U'
      change resLE hJointSide
          (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpace).symm φ) = inst.eqFun U' at hside
      exact (resLE_equivCast hSpace hJointSide hBlockSide φ).symm.trans hside
    · change resLE hBlockSpan φ =
        Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hV) f.1
      change resLE hJointSpan
          (Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpace).symm φ) = f.1 at hspan
      have hspanA : resLE hBlockSpanA φ = f.1 :=
        (resLE_equivCast hSpace hJointSpan hBlockSpanA φ).symm.trans hspan
      exact (resLE_equivCast_both hV rfl hBlockSpanA hBlockSpan φ).symm.trans
        (congrArg eV hspanA)


omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The 1-to-1 and 2-to-2 rank conditions cannot hold together. -/
theorem blockOneToOne_not_blockTwoToTwo
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (hOne : blockOneToOne v w) (hTwo : blockTwoToTwo v w) : False := by
  rcases hOne with ⟨_, hOne⟩
  rcases hTwo with ⟨_, hTwo⟩
  omega

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
theorem blockColor_witness_val_cast
    {inst : ThreeLin ι E} {ell : ℕ} {U : Finset E}
    (v : BlockVertex inst ell k U) (a : AVertex inst k ell)
    (hU : a.U = U) (hY : a.span = v.1)
    (f : BlockColor inst ell k U v) :
    Equiv.cast
        (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hY)
        (Equiv.cast (blockColor_type_eq_of_witness v a hU hY) f).1 = f.1 := by
  rcases v with ⟨Y, hYv⟩
  cases hY
  cases hU
  rfl

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
  [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Ambient restriction commutes with transporting its subspace by equality. -/
theorem globalRes_equivCast
    {A B : Submodule F2 (Space ι)} (h : A = B)
    (G : Space ι →ₗ[F2] F2) :
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) h)
        (globalRes G A) = globalRes G B := by
  subst B
  rfl

omit [Fintype E] [Fintype (Space ι)] in
/-- If both side conditions hold for the global function `x ↦ ⟨x₀, x⟩`, the 1-to-1 color
equivalence maps its restriction to `v` to its restriction to `w`. -/
theorem blockOneToOneColorEquiv_globalRes
    {inst : ThreeLin ι E} {ell : ℕ}
    (hthin : inst.PairwiseThin)
    {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (h : blockOneToOne v w) (x : Space ι)
    (hG : blockGlobalRespects (inst := inst) U (dotFun x))
    (hG' : blockGlobalRespects (inst := inst) U' (dotFun x))
    {f : BlockColor inst ell k U v} {g : BlockColor inst ell k U' w}
    (hf : f.1 = globalRes (dotFun x) v.1)
    (hg : g.1 = globalRes (dotFun x) w.1) :
    blockOneToOneColorEquiv hthin h f = g := by
  classical
  let a : AVertex inst k ell := Classical.choose v.property
  let b : AVertex inst k ell := Classical.choose w.property
  have ha : a.U = U ∧ a.span = v.1 := Classical.choose_spec v.property
  have hb : b.U = U' ∧ b.span = w.1 := Classical.choose_spec w.property
  have hUa : a.U = U := ha.1
  have hYa : a.span = v.1 := ha.2
  have hUb : b.U = U' := hb.1
  have hYb : b.span = w.1 := hb.2
  have hAB :
      (v.1 ⊔ inst.eqSpace U' : Submodule F2 (Space ι)) =
        w.1 ⊔ inst.eqSpace U :=
    (blockOneToOne_spans_eq h).1.trans (blockOneToOne_spans_eq h).2.symm
  have hrel : FoldRel a b := by
    unfold FoldRel
    have hright : b.L ⊔ a.H ⊔ b.H = b.span ⊔ a.H := by
      change b.L ⊔ a.H ⊔ b.H = (b.L ⊔ b.H) ⊔ a.H
      ac_rfl
    rw [hright]
    change a.span ⊔ b.H = b.span ⊔ a.H
    rw [hYa, hYb]
    change v.1 ⊔ inst.eqSpace b.U = w.1 ⊔ inst.eqSpace a.U
    rw [hUb, hUa]
    exact hAB
  have hGa : blockGlobalRespects (inst := inst) a.U (dotFun x) := by
    rw [hUa]
    exact hG
  have hGb : blockGlobalRespects (inst := inst) b.U (dotFun x) := by
    rw [hUb]
    exact hG'
  have hsatA : ∀ e ∈ a.U, inst.Satisfies x e :=
    satisfies_of_blockGlobalRespects a.legit hGa
  have hsatB : ∀ e ∈ b.U, inst.Satisfies x e :=
    satisfies_of_blockGlobalRespects b.legit hGb
  let hColorA := blockColor_type_eq_of_witness v a hUa hYa
  let hColorB := blockColor_type_eq_of_witness w b hUb hYb
  let fA : aVertexSideColor a := Equiv.cast hColorA f
  let gB : aVertexSideColor b := Equiv.cast hColorB g
  let eVA : LocalFun a.span ≃ LocalFun v.1 :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hYa)
  let eVB : LocalFun b.span ≃ LocalFun w.1 :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hYb)
  have hcastA : eVA fA.1 = f.1 := by
    dsimp [eVA, fA, hColorA]
    exact blockColor_witness_val_cast v a hUa hYa f
  have hcastB : eVB gB.1 = g.1 := by
    dsimp [eVB, gB, hColorB]
    exact blockColor_witness_val_cast w b hUb hYb g
  have hglobalA : eVA (globalRes (dotFun x) a.span) =
      globalRes (dotFun x) v.1 := by
    exact globalRes_equivCast hYa (dotFun x)
  have hglobalB : eVB (globalRes (dotFun x) b.span) =
      globalRes (dotFun x) w.1 := by
    exact globalRes_equivCast hYb (dotFun x)
  have hfA : fA.1 = globalRes (dotFun x) a.span := by
    apply eVA.injective
    calc
      eVA fA.1 = f.1 := hcastA
      _ = globalRes (dotFun x) v.1 := hf
      _ = eVA (globalRes (dotFun x) a.span) := hglobalA.symm
  have hgB : gB.1 = globalRes (dotFun x) b.span := by
    apply eVB.injective
    calc
      eVB gB.1 = g.1 := hcastB
      _ = globalRes (dotFun x) w.1 := hg
      _ = eVB (globalRes (dotFun x) b.span) := hglobalB.symm
  have hfL : (aVertex_sideFunEquiv a).symm fA =
      globalRes (dotFun x) a.L := by
    change resLE (le_sup_left : a.L ≤ a.span) fA.1 = _
    rw [hfA, resLE_globalRes]
  have hgL : (aVertex_sideFunEquiv b).symm gB =
      globalRes (dotFun x) b.L := by
    change resLE (le_sup_left : b.L ≤ b.span) gB.1 = _
    rw [hgB, resLE_globalRes]
  let c : FoldedVertex (inst := inst) hthin k ell := FoldedVertex.mk a
  have hbc : (FoldedVertex.mk b : FoldedVertex (inst := inst) hthin k ell) = c := by
    dsimp [c]
    exact FoldedVertex.mk_eq_mk_iff.2 (FoldRel.symm hrel)
  let ea : LocalFun c.repSpace ≃ LocalFun a.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := a) (by rfl))
      (FoldedEdge.unfold_bijective (h := (by rfl)))
  let eb : LocalFun c.repSpace ≃ LocalFun b.L :=
    Equiv.ofBijective
      (fun σ => FoldedVertex.unfold σ (a := b) hbc)
      (FoldedEdge.unfold_bijective hbc)
  let σ : LocalFun c.repSpace :=
    ea.symm ((aVertex_sideFunEquiv a).symm fA)
  let σglobal : LocalFun c.repSpace :=
    globalRes (dotFun x) c.repSpace
  have hea : ea σglobal = globalRes (dotFun x) a.L := by
    dsimp [ea, σglobal, c]
    exact DKKMS.ThreeLin.unfold_globalRes (by rfl) hsatA
  have heb : eb σglobal = globalRes (dotFun x) b.L := by
    dsimp [eb, σglobal]
    exact DKKMS.ThreeLin.unfold_globalRes hbc hsatB
  have hσ : σ = σglobal := by
    apply ea.injective
    dsimp [σ]
    calc
      ea (ea.symm ((aVertex_sideFunEquiv a).symm fA)) =
          (aVertex_sideFunEquiv a).symm fA := ea.apply_symm_apply _
      _ = globalRes (dotFun x) a.L := hfL
      _ = ea σglobal := hea.symm
  have hebσ : eb σ = globalRes (dotFun x) b.L := by
    rw [hσ]
    exact heb
  have hsideB :
      aVertex_sideFunEquiv b (globalRes (dotFun x) b.L) = gB := by
    apply Subtype.ext
    change extend b.L_inf (globalRes (dotFun x) b.L) (inst.eqFun b.U) = gB.1
    rw [hgB]
    simpa [unfoldFull, AVertex.span] using
      (unfoldFull_globalRes b.legit b.L_inf hsatB)
  have hsideColor' :
      aVertex_sideColorEquiv hthin a b hrel fA =
        aVertex_sideFunEquiv b (globalRes (dotFun x) b.L) := by
    apply Subtype.ext
    change aVertex_sideFunEquiv b
      (eb (ea.symm ((aVertex_sideFunEquiv a).symm fA))) =
        (aVertex_sideFunEquiv b (globalRes (dotFun x) b.L)).1
    rw [show ea.symm ((aVertex_sideFunEquiv a).symm fA) = σ by rfl,
      hebσ]
  have hsideColor :
      aVertex_sideColorEquiv hthin a b hrel fA = gB :=
    hsideColor'.trans hsideB
  calc
    blockOneToOneColorEquiv hthin h f =
        Equiv.cast hColorB.symm
          (aVertex_sideColorEquiv hthin a b hrel fA) := by rfl
    _ = Equiv.cast hColorB.symm gB := by rw [hsideColor]
    _ = g := (Equiv.cast hColorB).left_inv g

omit [Fintype E] [Fintype (Space ι)] in
theorem blockOneToOneColorEquiv_self
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {U : Finset E} {v : BlockVertex inst ell k U}
    (hOne : blockOneToOne v v) (f : BlockColor inst ell k U v) :
    blockOneToOneColorEquiv hthin hOne f = f := by
  obtain ⟨G, hG⟩ := f.1.exists_extend
  obtain ⟨x, hxG⟩ := exists_blockAnswer_vector G
  have hx : globalRes (dotFun x) v.1 = f.1 := by
    rw [globalRes, hxG, hG]
  have hGside : blockGlobalRespects (inst := inst) U (dotFun x) := by
    unfold blockGlobalRespects
    calc
      resLE (le_top : (inst.sideCondition U).H ≤
          (⊤ : Submodule F2 (Space ι)))
          (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι))) =
          resLE (blockVertex_side_le v)
            (globalRes (dotFun x) v.1) := by
        rw [resLE_globalRes, resLE_globalRes]
      _ = (inst.sideCondition U).h := by
        rw [hx, f.2]
  exact blockOneToOneColorEquiv_globalRes hthin hOne x hGside hGside hx.symm hx.symm

omit [Fintype E] [Fintype (Space ι)] in
/-- For explicit vertices `a`, `b` with the same complement `L` (hence a 1-to-1 edge), a color
`f` of `a` and its image under the 1-to-1 color equivalence have the same restriction to `L`. The
proof uses the joint side-respecting extension of KMS Lemma 4.4 and
`blockOneToOneColorEquiv_globalRes`. -/
theorem blockOneToOneColorEquiv_resLE_eq_of_common_L
    {inst : ThreeLin ι E} (hthin : inst.PairwiseThin) {ell : ℕ}
    {a b : AVertex inst k ell} (hL : a.L = b.L)
    (f : BlockColor inst ell k a.U (aVertexBlockVertex a)) :
    resLE (le_sup_left : a.L ≤ (aVertexBlockVertex a).1) f.1 =
      resLE ((show a.L ≤ b.L by rw [hL]).trans
        (le_sup_left : b.L ≤ (aVertexBlockVertex b).1))
        ((blockOneToOneColorEquiv hthin
          (blockOneToOne_of_common_L hL) f).1) := by
  let hOne := blockOneToOne_of_common_L hL
  let eA := blockColor_type_eq_of_witness
    (aVertexBlockVertex a) a rfl rfl
  let fA : aVertexSideColor a := Equiv.cast eA f
  obtain ⟨φ, hφ⟩ := aVertex_jointColorExtension_exists
    (inst := inst) hthin a (U' := b.U) b.legit b.legitB fA
  have hJsource : a.span ≤ aVertexJointSpace a b.U := by
    rw [aVertexJointSpace_eq_span_sup]
    exact le_sup_left
  have hJtarget : b.span ≤ aVertexJointSpace a b.U := by
    rw [aVertexJointSpace_eq_span_sup]
    have hEq : b.span ⊔ inst.eqSpace a.U =
        a.span ⊔ inst.eqSpace b.U := by
      exact (blockOneToOne_spans_eq hOne).2.trans
        (blockOneToOne_spans_eq hOne).1.symm
    rw [← hEq]
    exact le_sup_left
  have hH_aJ : inst.eqSpace a.U ≤ aVertexJointSpace a b.U := by
    rw [aVertexJointSpace_eq_span_sup]
    exact (show inst.eqSpace a.U ≤ a.span from le_sup_right).trans le_sup_left
  have hH_bJ : inst.eqSpace b.U ≤ aVertexJointSpace a b.U := by
    rw [aVertexJointSpace_eq_span_sup]
    exact le_sup_right
  obtain ⟨G, hG⟩ := φ.exists_extend
  obtain ⟨x, hxG⟩ := exists_blockAnswer_vector G
  have hφG : globalRes (dotFun x) (aVertexJointSpace a b.U) = φ := by
    rw [globalRes, hxG]
    exact hG
  have hφA : resLE hJsource φ = fA.1 := hφ.2
  have hφSideA : resLE hH_aJ φ = inst.eqFun a.U := by
    exact aVertex_jointExtension_respects_left a fA hφ
  have hφSideB : resLE hH_bJ φ = inst.eqFun b.U := by
    have h := hφ.1
    change resLE hH_bJ φ = inst.eqFun b.U at h
    exact h
  have hGsideA : blockGlobalRespects (inst := inst) a.U (dotFun x) := by
    unfold blockGlobalRespects
    calc
      resLE (le_top : inst.eqSpace a.U ≤ (⊤ : Submodule F2 (Space ι)))
          (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι))) =
          resLE hH_aJ
            (resLE (le_top : aVertexJointSpace a b.U ≤
              (⊤ : Submodule F2 (Space ι)))
              (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι)))) := by
        rw [resLE_trans]
      _ = resLE hH_aJ
          (globalRes (dotFun x) (aVertexJointSpace a b.U)) := by
        rw [resLE_globalRes]
      _ = resLE hH_aJ φ := by rw [hφG]
      _ = inst.eqFun a.U := hφSideA
  have hGsideB : blockGlobalRespects (inst := inst) b.U (dotFun x) := by
    unfold blockGlobalRespects
    calc
      resLE (le_top : inst.eqSpace b.U ≤ (⊤ : Submodule F2 (Space ι)))
          (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι))) =
          resLE hH_bJ
            (resLE (le_top : aVertexJointSpace a b.U ≤
              (⊤ : Submodule F2 (Space ι)))
              (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι)))) := by
        rw [resLE_trans]
      _ = resLE hH_bJ
          (globalRes (dotFun x) (aVertexJointSpace a b.U)) := by
        rw [resLE_globalRes]
      _ = resLE hH_bJ φ := by rw [hφG]
      _ = inst.eqFun b.U := hφSideB
  have hcastA : fA.1 = f.1 := by
    exact congrArg Subtype.val (cast_eq eA f)
  have hfAtoJ : fA.1 = resLE hJsource φ := hφA.symm
  have hfGspan : f.1 = globalRes (dotFun x) a.span := by
    rw [← hcastA]
    calc
      fA.1 = resLE hJsource φ := hfAtoJ
      _ = resLE hJsource
          (globalRes (dotFun x) (aVertexJointSpace a b.U)) := by rw [hφG]
      _ = globalRes (dotFun x) a.span := by
        rw [resLE_globalRes]
  have hfG : f.1 = globalRes (dotFun x) (aVertexBlockVertex a).1 := by
    simpa [aVertexBlockVertex] using hfGspan
  have hsideB :
      (inst.sideCondition b.U).Respects
        (le_sup_right : (inst.sideCondition b.U).H ≤ b.span)
        (globalRes (dotFun x) b.span) := by
    change resLE (le_sup_right : inst.eqSpace b.U ≤ b.span)
        (globalRes (dotFun x) b.span) = inst.eqFun b.U
    calc
      resLE (le_sup_right : inst.eqSpace b.U ≤ b.span)
          (globalRes (dotFun x) b.span) =
          resLE (le_top : inst.eqSpace b.U ≤ (⊤ : Submodule F2 (Space ι)))
            (globalRes (dotFun x) (⊤ : Submodule F2 (Space ι))) := by
        rw [resLE_globalRes, resLE_globalRes]
      _ = inst.eqFun b.U := hGsideB
  let g : BlockColor inst ell k b.U (aVertexBlockVertex b) :=
    ⟨globalRes (dotFun x) b.span, hsideB⟩
  have hmap : blockOneToOneColorEquiv hthin hOne f = g :=
    blockOneToOneColorEquiv_globalRes hthin hOne x hGsideA hGsideB
      hfG rfl
  let hDb : a.L ≤ b.L := by rw [hL]
  let hAtoJ : a.L ≤ aVertexJointSpace a b.U :=
    (le_sup_left : a.L ≤ a.span).trans hJsource
  let hBtoJ : b.L ≤ aVertexJointSpace a b.U :=
    (le_sup_left : b.L ≤ b.span).trans hJtarget
  have hrestrict : resLE hAtoJ φ = resLE hDb (resLE hBtoJ φ) := by
    calc
      resLE hAtoJ φ = resLE (hDb.trans hBtoJ) φ := by
        apply congrArg (fun h : a.L ≤ aVertexJointSpace a b.U => resLE h φ)
        exact Subsingleton.elim _ _
      _ = resLE hDb (resLE hBtoJ φ) := by rw [resLE_trans]
  have hsourceRestrict :
      resLE (le_sup_left : a.L ≤ (aVertexBlockVertex a).1) f.1 =
        resLE hAtoJ φ := by
    calc
      resLE (le_sup_left : a.L ≤ (aVertexBlockVertex a).1) f.1 =
          resLE (le_sup_left : a.L ≤ a.span) fA.1 := by rw [hcastA]
      _ = resLE (le_sup_left : a.L ≤ a.span)
          (resLE hJsource φ) := by rw [hφA]
      _ = resLE hAtoJ φ := by rw [resLE_trans]
  have htargetGlobal :
      resLE (le_sup_left : b.L ≤ b.span)
          (globalRes (dotFun x) b.span) =
        resLE hBtoJ (globalRes (dotFun x) (aVertexJointSpace a b.U)) := by
    rw [resLE_globalRes, resLE_globalRes]
  have htargetRestrict :
      resLE (hDb.trans (le_sup_left : b.L ≤ b.span)) g.1 =
        resLE hDb (resLE hBtoJ φ) := by
    calc
      resLE (hDb.trans (le_sup_left : b.L ≤ b.span)) g.1 =
          resLE hDb
            (resLE (le_sup_left : b.L ≤ b.span) g.1) := by
        exact (resLE_trans hDb (le_sup_left : b.L ≤ b.span) g.1).symm
      _ = resLE hDb
          (resLE (le_sup_left : b.L ≤ b.span)
            (globalRes (dotFun x) b.span)) := by rfl
      _ = resLE hDb
          (resLE hBtoJ
            (globalRes (dotFun x) (aVertexJointSpace a b.U))) := by
        rw [htargetGlobal]
      _ = resLE hDb (resLE hBtoJ φ) := by rw [hφG]
  calc
    resLE (le_sup_left : a.L ≤ (aVertexBlockVertex a).1) f.1 =
        resLE hAtoJ φ := hsourceRestrict
    _ = resLE hDb (resLE hBtoJ φ) := hrestrict
    _ = resLE (hDb.trans (le_sup_left : b.L ≤ b.span)) g.1 :=
      htargetRestrict.symm
    _ = resLE (hDb.trans (le_sup_left : b.L ≤ (aVertexBlockVertex b).1))
        ((blockOneToOneColorEquiv hthin hOne f).1) := by rw [hmap]

/-- The 2-to-2 constraint of `G_{2:2}` on colors of block vertices.

Writing `A = v + H_{U'}` and `A' = w + H_U`, a pair `(f, g)` is accepted when the colors extend to
functions on `A` and `A'` respecting the side conditions of `U'` and `U` that agree on `A ∩ A'`.
The rank condition `blockTwoToTwo v w` is a property of the edge, not part of this relation;
without it the relation still makes sense and is used for KMS Remark 4.1
(`blockTwoToTwoAgrees_of_globalRes`). -/
def blockTwoToTwoAgrees
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (f : BlockColor inst ell k U v) (g : BlockColor inst ell k U' w) : Prop :=
  ∃ φ : LocalFun (v.1 ⊔ inst.eqSpace U'),
    (inst.sideCondition U').Respects
        (le_sup_right : (inst.sideCondition U').H ≤
          v.1 ⊔ inst.eqSpace U') φ ∧
      resLE (le_sup_left : v.1 ≤ v.1 ⊔ inst.eqSpace U') φ = f.1 ∧
      ∃ ψ : LocalFun (w.1 ⊔ inst.eqSpace U),
        (inst.sideCondition U).Respects
            (le_sup_right : (inst.sideCondition U).H ≤
              w.1 ⊔ inst.eqSpace U) ψ ∧
          resLE (le_sup_left : w.1 ≤ w.1 ⊔ inst.eqSpace U) ψ = g.1 ∧
          resLE (inf_le_left :
            (v.1 ⊔ inst.eqSpace U') ⊓ (w.1 ⊔ inst.eqSpace U) ≤
              v.1 ⊔ inst.eqSpace U') φ =
            resLE (inf_le_right :
              (v.1 ⊔ inst.eqSpace U') ⊓ (w.1 ⊔ inst.eqSpace U) ≤
                w.1 ⊔ inst.eqSpace U) ψ

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- `blockTwoToTwoAgrees` is symmetric. -/
theorem blockTwoToTwoAgrees_symm
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    {f : BlockColor inst ell k U v} {g : BlockColor inst ell k U' w}
    (h : blockTwoToTwoAgrees f g) :
    blockTwoToTwoAgrees g f := by
  rcases h with ⟨φ, hφside, hφres, ψ, hψside, hψres, hcommon⟩
  refine ⟨ψ, hψside, hψres, φ, hφside, hφres, ?_⟩
  ext x
  let x' : ↥((v.1 ⊔ inst.eqSpace U') ⊓
      (w.1 ⊔ inst.eqSpace U)) :=
    ⟨x.1, ⟨x.2.2, x.2.1⟩⟩
  have hvalue := congrArg
    (fun z : LocalFun ((v.1 ⊔ inst.eqSpace U') ⊓
      (w.1 ⊔ inst.eqSpace U)) => z x') hcommon
  simpa [resLE_apply, x'] using hvalue.symm

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- For block vertices `v`, `w` with the same spans as explicit vertices `a`, `b`,
`blockTwoToTwoAgrees` agrees with `aVertexTwoToTwoAgrees` on the corresponding colors. -/
theorem aVertex_blockTwoToTwoAgrees_iff
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell)
    (v : BlockVertex inst ell k a.U) (w : BlockVertex inst ell k b.U)
    (hV : a.span = v.1) (hW : b.span = w.1)
    (f : BlockColor inst ell k a.U v)
    (g : BlockColor inst ell k b.U w) :
    blockTwoToTwoAgrees f g ↔
      aVertexTwoToTwoAgrees hthin a b
        (Equiv.cast
          (blockColor_type_eq_of_witness v a rfl hV) f)
        (Equiv.cast
          (blockColor_type_eq_of_witness w b rfl hW) g) := by
  let hColorA := blockColor_type_eq_of_witness
    v a rfl hV
  let hColorB := blockColor_type_eq_of_witness
    w b rfl hW
  let fA : aVertexSideColor a := Equiv.cast hColorA f
  let gB : aVertexSideColor b := Equiv.cast hColorB g
  change blockTwoToTwoAgrees f g ↔
    aVertexTwoToTwoAgrees hthin a b fA gB
  let hSpaceA := aVertex_jointSpace_eq_witnessBlockJointSpace a v hV b.U
  let hSpaceB := aVertex_jointSpace_eq_witnessBlockJointSpace b w hW a.U
  let eSpaceA :
      LocalFun (aVertexJointSpace a b.U) ≃
        LocalFun (v.1 ⊔ inst.eqSpace b.U) :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hSpaceA)
  let eSpaceB :
      LocalFun (aVertexJointSpace b a.U) ≃
        LocalFun (w.1 ⊔ inst.eqSpace a.U) :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hSpaceB)
  have hInter :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) =
        (v.1 ⊔ inst.eqSpace b.U) ⊓
          (w.1 ⊔ inst.eqSpace a.U) := by
    rw [hSpaceA, hSpaceB]
  let eInter :
      LocalFun (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≃
        LocalFun ((v.1 ⊔ inst.eqSpace b.U) ⊓
          (w.1 ⊔ inst.eqSpace a.U)) :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hInter)
  let eA : aVertexSideColor a ≃ aVertexJointSideColor a b.U :=
    aVertex_jointSideColorEquiv hthin a b.legit b.legitB
  let eB : aVertexSideColor b ≃ aVertexJointSideColor b a.U :=
    aVertex_jointSideColorEquiv hthin b a.legit a.legitB
  let φA : LocalFun (aVertexJointSpace a b.U) := (eA fA).1
  let φB : LocalFun (aVertexJointSpace b a.U) := (eB gB).1
  have hφAext : aVertexJointExtension (U' := b.U) a fA φA := by
    dsimp [φA, eA]
    exact aVertex_jointSideColorEquiv_extension
      hthin a b.legit b.legitB fA
  have hφBext : aVertexJointExtension (U' := a.U) b gB φB := by
    dsimp [φB, eB]
    exact aVertex_jointSideColorEquiv_extension
      hthin b a.legit a.legitB gB
  let hIA :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace a b.U := inf_le_left
  let hIB :
      (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :
        Submodule F2 (Space ι)) ≤ aVertexJointSpace b a.U := inf_le_right
  let hBlockIA :
      ((v.1 ⊔ inst.eqSpace b.U) ⊓
        (w.1 ⊔ inst.eqSpace a.U) :
          Submodule F2 (Space ι)) ≤
        v.1 ⊔ inst.eqSpace b.U := inf_le_left
  let hBlockIB :
      ((v.1 ⊔ inst.eqSpace b.U) ⊓
        (w.1 ⊔ inst.eqSpace a.U) :
          Submodule F2 (Space ι)) ≤
        w.1 ⊔ inst.eqSpace a.U := inf_le_right
  let hBlockSpanA : v.1 ≤ v.1 ⊔ inst.eqSpace b.U := le_sup_left
  let hBlockSpanB : w.1 ≤ w.1 ⊔ inst.eqSpace a.U := le_sup_left
  let eVA : LocalFun a.span ≃ LocalFun v.1 :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hV)
  let eVB : LocalFun b.span ≃ LocalFun w.1 :=
    Equiv.cast (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S) hW)
  have hcastA : eVA fA.1 = f.1 := by
    dsimp [eVA, fA, hColorA]
    exact blockColor_witness_val_cast v a rfl hV f
  have hcastB : eVB gB.1 = g.1 := by
    dsimp [eVB, gB, hColorB]
    exact blockColor_witness_val_cast w b rfl hW g
  constructor
  · rintro ⟨φ, hφside, hφres, ψ, hψside, hψres, hcommon⟩
    have hφres' : resLE hBlockSpanA φ = eVA fA.1 := by
      exact hφres.trans hcastA.symm
    have hψres' : resLE hBlockSpanB ψ = eVB gB.1 := by
      exact hψres.trans hcastB.symm
    have hφjoint : aVertexJointExtension (U' := b.U) a fA
        (eSpaceA.symm φ) := by
      change aVertexJointExtension (U' := b.U) a fA
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpaceA).symm φ)
      exact (aVertex_blockJointExtension_iff a v hV fA φ).1
        ⟨hφside, hφres'⟩
    have hψjoint : aVertexJointExtension (U' := a.U) b gB
        (eSpaceB.symm ψ) := by
      change aVertexJointExtension (U' := a.U) b gB
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Space ι) => LocalFun S)
            hSpaceB).symm ψ)
      exact (aVertex_blockJointExtension_iff b w hW gB ψ).1
        ⟨hψside, hψres'⟩
    have hφeq : φA = eSpaceA.symm φ :=
      aVertex_jointColorExtension_unique hthin a b.legit b.legitB
        fA hφAext hφjoint
    have hψeq : φB = eSpaceB.symm ψ :=
      aVertex_jointColorExtension_unique hthin b a.legit a.legitB
        gB hφBext hψjoint
    have hcommonJ : resLE hIA φA = resLE hIB φB := by
      apply eInter.injective
      calc
        eInter (resLE hIA φA) = resLE hBlockIA φ := by
          rw [hφeq]
          exact resLE_equivCast_both hInter hSpaceA hIA hBlockIA φ
        _ = resLE hBlockIB ψ := hcommon
        _ = eInter (resLE hIB φB) := by
          rw [hψeq]
          exact (resLE_equivCast_both hInter hSpaceB hIB hBlockIB ψ).symm
    change resLE hIA φA = resLE hIB φB
    exact hcommonJ
  · intro hAgree
    change resLE hIA φA = resLE hIB φB at hAgree
    let φ : LocalFun (v.1 ⊔ inst.eqSpace b.U) := eSpaceA φA
    let ψ : LocalFun (w.1 ⊔ inst.eqSpace a.U) := eSpaceB φB
    have hφround : eSpaceA.symm φ = φA := by
      dsimp [φ]
      exact eSpaceA.left_inv φA
    have hψround : eSpaceB.symm ψ = φB := by
      dsimp [ψ]
      exact eSpaceB.left_inv φB
    have hφjoint : aVertexJointExtension (U' := b.U) a fA
        (eSpaceA.symm φ) := by
      rw [hφround]
      exact hφAext
    have hψjoint : aVertexJointExtension (U' := a.U) b gB
        (eSpaceB.symm ψ) := by
      rw [hψround]
      exact hφBext
    have hφblock := (aVertex_blockJointExtension_iff a v hV fA φ).2 (by
      change aVertexJointExtension (U' := b.U) a fA (eSpaceA.symm φ)
      exact hφjoint)
    have hψblock := (aVertex_blockJointExtension_iff b w hW gB ψ).2 (by
      change aVertexJointExtension (U' := a.U) b gB (eSpaceB.symm ψ)
      exact hψjoint)
    have hφres : resLE hBlockSpanA φ = f.1 := by
      have h := hφblock.2
      change resLE hBlockSpanA φ = eVA fA.1 at h
      exact h.trans hcastA
    have hψres : resLE hBlockSpanB ψ = g.1 := by
      have h := hψblock.2
      change resLE hBlockSpanB ψ = eVB gB.1 at h
      exact h.trans hcastB
    have hcommon : resLE hBlockIA φ = resLE hBlockIB ψ := by
      calc
        resLE hBlockIA φ = eInter (resLE hIA (eSpaceA.symm φ)) :=
          (resLE_equivCast_both hInter hSpaceA hIA hBlockIA φ).symm
        _ = eInter (resLE hIA φA) := by rw [hφround]
        _ = eInter (resLE hIB φB) := congrArg eInter hAgree
        _ = eInter (resLE hIB (eSpaceB.symm ψ)) := by rw [hψround]
        _ = resLE hBlockIB ψ :=
          resLE_equivCast_both hInter hSpaceB hIB hBlockIB ψ
    exact ⟨φ, hφblock.1, hφres, ψ, hψblock.1, hψres, hcommon⟩

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Across a 2-to-2 edge `blockTwoToTwo v w`, every color `f` of `v` has exactly two colors `g` of
`w` with `blockTwoToTwoAgrees f g`. -/
theorem blockTwoToTwoColorFiber_card
    {inst : ThreeLin ι E} {ell : ℕ} (hthin : inst.PairwiseThin)
    (a b : AVertex inst k ell)
    (v : BlockVertex inst ell k a.U) (w : BlockVertex inst ell k b.U)
    (hV : a.span = v.1) (hW : b.span = w.1)
    (hTwo : blockTwoToTwo v w)
    (f : BlockColor inst ell k a.U v) :
    Nat.card {g : BlockColor inst ell k b.U w // blockTwoToTwoAgrees f g} = 2 := by
  let hColorA := blockColor_type_eq_of_witness v a rfl hV
  let hColorB := blockColor_type_eq_of_witness w b rfl hW
  let fA : aVertexSideColor a := Equiv.cast hColorA f
  let eB : BlockColor inst ell k b.U w ≃ aVertexSideColor b :=
    Equiv.cast hColorB
  let eFiber :
      {g : BlockColor inst ell k b.U w // blockTwoToTwoAgrees f g} ≃
        {g : aVertexSideColor b //
          aVertexTwoToTwoAgrees hthin a b fA g} :=
    Equiv.subtypeEquiv eB (fun g => by
      change blockTwoToTwoAgrees f g ↔
        aVertexTwoToTwoAgrees hthin a b fA (eB g)
      exact aVertex_blockTwoToTwoAgrees_iff hthin a b v w hV hW f g)
  have hTwo' :
      blockTwoToTwo (aVertexBlockVertex a) (aVertexBlockVertex b) := by
    change
      Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
          Module.finrank F2 (b.span ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) ∧
        Module.finrank F2 (a.span ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) + 1 =
          Module.finrank F2 (a.span ⊔ b.span : Submodule F2 (Space ι))
    change
      Module.finrank F2 (v.1 ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) =
          Module.finrank F2 (w.1 ⊔ inst.eqSpace a.U : Submodule F2 (Space ι)) ∧
          Module.finrank F2 (v.1 ⊔ inst.eqSpace b.U : Submodule F2 (Space ι)) + 1 =
          Module.finrank F2 (v.1 ⊔ w.1 : Submodule F2 (Space ι)) at hTwo
    rw [← hV, ← hW] at hTwo
    exact hTwo
  calc
    Nat.card {g : BlockColor inst ell k b.U w // blockTwoToTwoAgrees f g} =
        Nat.card {g : aVertexSideColor b //
          aVertexTwoToTwoAgrees hthin a b fA g} :=
      Nat.card_congr eFiber
    _ = 2 := aVertex_twoToTwoColorFiber_card hthin a b hTwo' fA

/-! ## Restrictions of a global function (KMS Remark 4.1) -/

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- KMS Remark 4.1: if a global linear function `G` respects the side conditions of `U` and `U'`,
its restrictions to `v` and `w` satisfy `blockTwoToTwoAgrees`. No rank condition is assumed, so
this covers both kinds of cross-block edges. -/
theorem blockTwoToTwoAgrees_of_globalRes
    {inst : ThreeLin ι E} {ell : ℕ} {U U' : Finset E}
    {v : BlockVertex inst ell k U} {w : BlockVertex inst ell k U'}
    (G : Space ι →ₗ[F2] F2)
    (hU : blockGlobalRespects (inst := inst) U G)
    (hU' : blockGlobalRespects (inst := inst) U' G)
    {f : BlockColor inst ell k U v} {g : BlockColor inst ell k U' w}
    (hf : f.1 = globalRes G v.1) (hg : g.1 = globalRes G w.1) :
    blockTwoToTwoAgrees f g := by
  have hsideU' : (inst.sideCondition U').H ≤ v.1 ⊔ inst.eqSpace U' := by
    change inst.eqSpace U' ≤ v.1 ⊔ inst.eqSpace U'
    exact le_sup_right
  have hsideU : (inst.sideCondition U).H ≤ w.1 ⊔ inst.eqSpace U := by
    change inst.eqSpace U ≤ w.1 ⊔ inst.eqSpace U
    exact le_sup_right
  refine ⟨globalRes G (v.1 ⊔ inst.eqSpace U'), ?_, ?_,
    globalRes G (w.1 ⊔ inst.eqSpace U), ?_, ?_, ?_⟩
  · change resLE hsideU'
        (globalRes G (v.1 ⊔ inst.eqSpace U')) = (inst.sideCondition U').h
    have hU'_top :
        resLE (le_top : (inst.sideCondition U').H ≤
          (⊤ : Submodule F2 (Space ι)))
          (globalRes G (⊤ : Submodule F2 (Space ι))) =
          (inst.sideCondition U').h := hU'
    rw [resLE_globalRes]
    simpa only [resLE_globalRes] using hU'_top
  · rw [resLE_globalRes, hf]
  · change resLE hsideU
        (globalRes G (w.1 ⊔ inst.eqSpace U)) = (inst.sideCondition U).h
    have hU_top :
        resLE (le_top : (inst.sideCondition U).H ≤
          (⊤ : Submodule F2 (Space ι)))
          (globalRes G (⊤ : Submodule F2 (Space ι))) =
          (inst.sideCondition U).h := hU
    rw [resLE_globalRes]
    simpa only [resLE_globalRes] using hU_top
  · rw [resLE_globalRes, hg]
  · rw [resLE_globalRes, resLE_globalRes]

end OuterPoints
end UniqueGames.KMS
