import Hardness.BhangaleKhot.AKS.Map

/-!
# The encoded Austrin–Khot–Safra instance against the abstract AKS graph

This file compares the encoded instance `aksCore` of `Hardness.BhangaleKhot.AKS.Map` with the Austrin–Khot–Safra (AKS) graph `IndependentSet.aksGraph` of §4 of Bhangale–Khot,
*UG-hardness to NP-hardness by Losing Half*.  For a unique game `Q` over `Fin L`
(`hA : Q.sA = L`, `hB : Q.sB = L`, `hU`), with `G = Q.toUG hA hB hU` and
`T = aksCore p η L Q hp`:

* `vertexWeight_map`: vertex weights agree exactly along the numbering `vEquiv`;
* `edgeWithin_abstract`: the abstract edge mass inside `I` is the `wq`-mass of the constraints
  with both endpoints in `I.map vEquiv` (endpoints computed by `firstB`, `tupv_cEquiv`);
* `abs_edgeWithin_sub_le`: the encoded edge mass inside `I.map vEquiv` is within `η` of the
  abstract one (the rounded weights are within total variation `2M/N ≤ η` of the exact ones, where
  `M` is the number of constraints and `N` the rounding precision `prec`);
* `isIndependent_map` and `isDense_of_abstract` transfer independence and density from `G`'s
  AKS graph to `T`.
-/

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.Poly BhangaleKhot.Poly.Apps Hardness.BhangaleKhot.IndependentSet

open scoped BigOperators

/-! ## Generic: the edge mass inside a set, as a sum over `(e₁, e₂, z)` -/

theorem sum_swap3 {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
  exact Finset.sum_comm

theorem sum_mem_pair {V : Type*} [DecidableEq V] (S : Finset V) (w : V × V) (X : ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, (if w = (a, b) then X else 0)
      = if w.1 ∈ S ∧ w.2 ∈ S then X else 0 := by
  obtain ⟨w1, w2⟩ := w
  simp only [Prod.mk.injEq, ite_and]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_ite_irrel _ _ _ _ |>.trans rfl)]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq]

open Classical in
theorem edgeWeightWithin_aksGraph {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (I : Finset (A × (Fin L → Bool))) :
    (aksGraph G h0 h1).edgeWeightWithin I
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
          if pull G e₁ (fun i => (z i).1) ∈ I ∧ pull G e₂ (fun i => (z i).2) ∈ I
          then condWeight G e₁ e₂ * zWeight p z else 0 := by
  classical
  unfold WGraph.edgeWeightWithin
  show ∑ a ∈ I, ∑ b ∈ I, aksEdgeWeight G p (a, b) = _
  unfold aksEdgeWeight
  rw [sum_swap3]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [sum_swap3]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [sum_swap3]
  refine Finset.sum_congr rfl fun z _ => ?_
  convert sum_mem_pair I (edgeEnds G e₁ e₂ z) (condWeight G e₁ e₂ * zWeight p z) using 3 <;> rfl

/-! ## The encoded endpoints are the abstract `pull`s -/

section View

variable {Q : MultWeightedGame} {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
  (hU : Q.toWeighted.IsUniqueGame)

theorem toUG_perm_symm_val (e : Fin Q.nE) (j : Fin L) :
    (((Q.toUG hA hB hU).perm e).symm j).val = firstB Q e j.val := rfl

theorem condWeight_toUG (e₁ e₂ : Fin Q.nE) :
    condWeight (Q.toUG hA hB hU) e₁ e₂ = condWeight (ugBase Q L) e₁ e₂ := rfl

theorem aksVertexWeight_toUG (p : ℝ) (a : Fin Q.nA × (Fin L → Bool)) :
    aksVertexWeight (Q.toUG hA hB hU) p a = aksVertexWeight (ugBase Q L) p a := rfl

/-- The `z`-coordinate `s` of a pair string. -/
def zs (z : Fin L → Bool × Bool) (s : Bool) (i : Fin L) : Bool := if s then (z i).2 else (z i).1

theorem zBit_bb (s : Bool) (t : Bool × Bool) :
    zBit s (bb.symm t).val = (if s then t.2 else t.1).toNat := by
  rcases t with ⟨_ | _, _ | _⟩ <;> cases s <;> rfl

theorem vcode_pull (e : Fin Q.nE) (z : Fin L → Bool × Bool) (s : Bool) :
    vcode Q L e (zEquiv L z) s
      = (xEquiv L (pull (Q.toUG hA hB hU) e (zs z s)).2).val := by
  rw [xEquiv_val, vcode, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hlt : firstB Q e j.val < L := (((Q.toUG hA hB hU).perm e).symm j).2
  have h1 : zDig (zEquiv L z) (firstB Q e j.val)
      = (bb.symm (z ⟨firstB Q e j.val, hlt⟩)).val := zDig_zEquiv z ⟨_, hlt⟩
  rw [h1, zBit_bb]
  have h2 : ((Q.toUG hA hB hU).perm e).symm j = ⟨firstB Q e j.val, hlt⟩ := Fin.ext rfl
  simp only [pull, h2, zs]

theorem tupv_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) (s : Bool) :
    tupv Q L (cEquiv Q L t) s
      = (vEquiv Q L (pull (Q.toUG hA hB hU) (if s then t.2.1 else t.1) (zs t.2.2 s))).val := by
  rw [vEquiv_val]
  unfold tupv eOf
  rw [zcOf_cEquiv, e1Of_cEquiv, e2Of_cEquiv]
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    rw [vcode_pull hA hB hU]
    rfl
  · simp only [ite_true]
    rw [vcode_pull hA hB hU]
    rfl

end View

/-! ## The core instance -/

section Core

variable (p η : ℚ) (L : ℕ) (Q : MultWeightedGame) (hp : 0 ≤ p ∧ p ≤ 1 / 2)

theorem aksCore_k : (aksCore p η L Q hp).k = 2 := rfl

theorem aksCore_vtx (c : Fin (nCon Q L)) (j : Fin 2) :
    ((aksCore p η L Q hp).vtx c j).val = tupv Q L c (decide (j.val = 1)) := rfl

theorem aksCore_vw (v : Fin (Q.nA * 2 ^ L)) :
    (aksCore p η L Q hp).vw v = (vmult Q L p v : ℝ) / ((totW Q * pb p ^ L : ℕ) : ℝ) := by
  show (vmult Q L p v : ℝ) / ((∑ v', vmult Q L p v' : ℕ) : ℝ) = _
  rw [sum_vmult Q L p (pa_le p hp.1 hp.2)]

theorem aksCore_vw_vEquiv (a : Fin Q.nA × (Fin L → Bool)) :
    (aksCore p η L Q hp).vw (vEquiv Q L a) = aksVertexWeight (ugBase Q L) p a := by
  rw [aksCore_vw, vmult_vEquiv]
  unfold aksVertexWeight
  rw [leftMass_ugBase, muP_eq p hp.1 hp.2]
  have hW := totW_cast_pos Q
  have hb : (0 : ℝ) < pb p := by exact_mod_cast pb_pos p
  push_cast
  field_simp

theorem aksCore_cw (c : Fin (nCon Q L)) :
    (aksCore p η L Q hp).cw c = roundWeight (prec Q L η) (wq Q L p) c := by
  show (cmult Q L p η c : ℝ) / ((∑ c', cmult Q L p η c' : ℕ) : ℝ) = _
  simp_rw [cmult_eq_roundMult]
  rfl

/-- `2M / N ≤ η`, where `M = nCon Q L` is the number of constraints and `N = prec Q L η`. -/
theorem two_card_div_prec_le {η : ℚ} (hη : 0 < η) :
    2 * (Fintype.card (Fin (nCon Q L)) : ℝ) / (prec Q L η : ℝ) ≤ η := by
  rw [Fintype.card_fin]
  have hN : (0 : ℝ) < prec Q L η := by
    have : 0 < prec Q L η := by unfold prec; omega
    exact_mod_cast this
  rw [div_le_iff₀ hN]
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hc : (2 : ℝ) / η ≤ (⌈2 / η⌉₊ : ℝ) := by
    have h := Nat.le_ceil (2 / η)
    have h' : ((2 / η : ℚ) : ℝ) ≤ ((⌈2 / η⌉₊ : ℕ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hc' : (2 : ℝ) ≤ η * (⌈2 / η⌉₊ : ℝ) := by
    rw [div_le_iff₀ hηR] at hc; linarith
  have hM : (0 : ℝ) ≤ nCon Q L := Nat.cast_nonneg _
  unfold prec cEta
  push_cast
  nlinarith

end Core

/-! ## Transfer from the abstract to the encoded instance -/

section Bridge

variable {p : ℚ} (η : ℚ) {L : ℕ} {Q : MultWeightedGame} (hp : 0 ≤ p ∧ p ≤ 1 / 2)
  (hA : Q.sA = L) (hB : Q.sB = L) (hU : Q.toWeighted.IsUniqueGame)
  (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)

/-- Vertex weights of the encoded and the abstract AKS graphs agree exactly along `vEquiv`. -/
theorem vertexWeight_map (I : Finset (Fin Q.nA × (Fin L → Bool))) :
    ((aksCore p η L Q hp).toWGraph rfl).vertexWeight (I.map (vEquiv Q L).toEmbedding)
      = (aksGraph (Q.toUG hA hB hU) h0 h1).vertexWeight I := by
  unfold WGraph.vertexWeight
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  show (aksCore p η L Q hp).vw (vEquiv Q L a) = aksVertexWeight (Q.toUG hA hB hU) p a
  rw [aksCore_vw_vEquiv, aksVertexWeight_toUG]

/-- Both endpoints of constraint `c` lie in `I.map vEquiv`. -/
def BothIn (I : Finset (Fin Q.nA × (Fin L → Bool))) (c : Fin (nCon Q L)) : Prop :=
  (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))
      ∈ I.map (vEquiv Q L).toEmbedding ∧
    (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp))
      ∈ I.map (vEquiv Q L).toEmbedding

noncomputable instance (I : Finset (Fin Q.nA × (Fin L → Bool))) : DecidablePred (BothIn η hp I) := by
  intro c; unfold BothIn; infer_instance

theorem bothIn_cEquiv (I : Finset (Fin Q.nA × (Fin L → Bool)))
    (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    BothIn η hp I (cEquiv Q L t) ↔
      pull (Q.toUG hA hB hU) t.1 (fun i => (t.2.2 i).1) ∈ I ∧
        pull (Q.toUG hA hB hU) t.2.1 (fun i => (t.2.2 i).2) ∈ I := by
  unfold BothIn
  have e0 : (aksCore p η L Q hp).vtx (cEquiv Q L t)
      (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))
      = vEquiv Q L (pull (Q.toUG hA hB hU) t.1 (fun i => (t.2.2 i).1)) := by
    apply Fin.ext
    rw [aksCore_vtx]
    exact tupv_cEquiv hA hB hU t false
  have e1 : (aksCore p η L Q hp).vtx (cEquiv Q L t)
      (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp))
      = vEquiv Q L (pull (Q.toUG hA hB hU) t.2.1 (fun i => (t.2.2 i).2)) := by
    apply Fin.ext
    rw [aksCore_vtx]
    exact tupv_cEquiv hA hB hU t true
  rw [e0, e1]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- The abstract edge mass inside `I` is the sum of the exact weights `wq` over the encoded
constraints with both endpoints in `I.map vEquiv`. -/
theorem edgeWithin_abstract (I : Finset (Fin Q.nA × (Fin L → Bool))) :
    (aksGraph (Q.toUG hA hB hU) h0 h1).edgeWeightWithin I
      = ∑ c, if BothIn η hp I c then (wq Q L p c : ℝ) else 0 := by
  classical
  rw [edgeWeightWithin_aksGraph, ← (cEquiv Q L).sum_comp]
  simp only [toUG_edges]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
    Finset.sum_congr rfl fun z _ => ?_
  have hb := bothIn_cEquiv η hp hA hB hU I (e₁, e₂, z)
  by_cases h : BothIn η hp I (cEquiv Q L (e₁, e₂, z))
  · rw [if_pos h, if_pos (hb.1 h), wq_cEquiv Q L p hp.1 hp.2, condWeight_toUG]
  · rw [if_neg h, if_neg (fun h' => h (hb.2 h'))]

/-- The encoded edge mass inside `I.map vEquiv`. -/
theorem edgeWithin_encoded (I : Finset (Fin Q.nA × (Fin L → Bool))) :
    ((aksCore p η L Q hp).toWGraph rfl).edgeWeightWithin (I.map (vEquiv Q L).toEmbedding)
      = ∑ c, if BothIn η hp I c then roundWeight (prec Q L η) (wq Q L p) c else 0 := by
  rw [WeightedTupleInstance.toWGraph_edgeWeightWithin]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aksCore_cw]
  rfl

/-- For `η > 0`, the edge mass of the encoded instance inside `I.map vEquiv` differs from the
abstract edge mass inside `I` by at most `η`. -/
theorem abs_edgeWithin_sub_le (hη : 0 < η) (I : Finset (Fin Q.nA × (Fin L → Bool))) :
    |((aksCore p η L Q hp).toWGraph rfl).edgeWeightWithin (I.map (vEquiv Q L).toEmbedding)
      - (aksGraph (Q.toUG hA hB hU) h0 h1).edgeWeightWithin I| ≤ η := by
  classical
  rw [edgeWithin_encoded, edgeWithin_abstract η hp hA hB hU h0 h1, ← Finset.sum_filter,
    ← Finset.sum_filter, abs_sub_comm]
  exact (abs_sum_subset_sub_roundWeight_le (wq_nonneg Q L p) (sum_wq Q L p hp.1 hp.2)
    (card_lt_prec Q L η) _).trans (two_card_div_prec_le L Q hη)

theorem map_symm_map (S : Finset (Fin (Q.nA * 2 ^ L))) :
    (S.map (vEquiv Q L).symm.toEmbedding).map (vEquiv Q L).toEmbedding = S := by
  rw [Finset.map_map]
  convert Finset.map_refl
  ext x
  simp

/-- An independent set of the abstract AKS graph maps to an independent set of the encoded
instance (rounding can only remove edges from the support). -/
theorem isIndependent_map {I : Finset (Fin Q.nA × (Fin L → Bool))}
    (hI : (aksGraph (Q.toUG hA hB hU) h0 h1).IsIndependent I) :
    ((aksCore p η L Q hp).toWGraph rfl).IsIndependent (I.map (vEquiv Q L).toEmbedding) := by
  classical
  rw [WeightedTupleInstance.toWGraph_isIndependent_iff]
  intro c hc hboth
  have hzero : (aksGraph (Q.toUG hA hB hU) h0 h1).edgeWeightWithin I = 0 := by
    unfold WGraph.edgeWeightWithin
    exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => hI a ha b hb
  rw [edgeWithin_abstract η hp hA hB hU h0 h1] at hzero
  have hnn : ∀ c' ∈ Finset.univ, 0 ≤ (if BothIn η hp I c' then (wq Q L p c' : ℝ) else 0) :=
    fun c' _ => by
      split_ifs
      · exact_mod_cast wq_nonneg Q L p c'
      · exact le_rfl
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero c (Finset.mem_univ c)
  rw [if_pos (show BothIn η hp I c from hboth)] at hc0
  have hw0 : wq Q L p c = 0 := by exact_mod_cast hc0
  have : (aksCore p η L Q hp).cmult c = 0 := by
    show cmult Q L p η c = 0
    rw [cmult_eq_roundMult]
    exact roundMult_eq_zero_of_eq_zero hw0
  omega

/-- If every set of weight at least `β` in the abstract AKS graph has inner edge mass at least `γ`
(`IsDense β γ`), the encoded instance satisfies `IsDense β (γ - η)`, for `η > 0`. -/
theorem isDense_of_abstract (hη : 0 < η) {β γ : ℝ}
    (hd : (aksGraph (Q.toUG hA hB hU) h0 h1).IsDense β γ) :
    ((aksCore p η L Q hp).toWGraph rfl).IsDense β (γ - η) := by
  intro S hS
  set I := S.map (vEquiv Q L).symm.toEmbedding
  have hSI : I.map (vEquiv Q L).toEmbedding = S := map_symm_map S
  rw [← hSI] at hS ⊢
  rw [vertexWeight_map η hp hA hB hU h0 h1] at hS
  have h1' := hd I hS
  have h2 := abs_edgeWithin_sub_le η hp hA hB hU h0 h1 hη I
  have h3 := (abs_le.1 h2).1
  linarith

end Bridge

end Hardness.BhangaleKhot.Poly.Apps.AKS
