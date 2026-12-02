import Hardness.BhangaleKhot.AKS.Correct
import Hardness.BhangaleKhot.Sparsify.Frac
import Hardness.BhangaleKhot.Sparsify.Map

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.Poly BhangaleKhot.Poly.Apps BhangaleKhot.Poly.Apps.AKS
  Hardness.BhangaleKhot.IndependentSet

section Bridge

variable {p : ℚ} (η : ℚ) {L : ℕ} {Q : MultWeightedGame} (hp : 0 ≤ p ∧ p ≤ 1 / 2)
  (hA : Q.sA = L) (hB : Q.sB = L) (hU : Q.toWeighted.IsUniqueGame)
  (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)

/-- The encoded slot-`0` endpoint of `cEquiv t` is the abstract first endpoint. -/
theorem vtx0_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (aksCore p η L Q hp).vtx (cEquiv Q L t) (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))
      = vEquiv Q L (pull (Q.toUG hA hB hU) t.1 (fun i => (t.2.2 i).1)) := by
  apply Fin.ext
  rw [aksCore_vtx]
  exact tupv_cEquiv hA hB hU t false

/-- The encoded slot-`1` endpoint of `cEquiv t` is the abstract second endpoint. -/
theorem vtx1_cEquiv (t : Fin Q.nE × Fin Q.nE × (Fin L → Bool × Bool)) :
    (aksCore p η L Q hp).vtx (cEquiv Q L t) (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp))
      = vEquiv Q L (pull (Q.toUG hA hB hU) t.2.1 (fun i => (t.2.2 i).2)) := by
  apply Fin.ext
  rw [aksCore_vtx]
  exact tupv_cEquiv hA hB hU t true

/-- Collapsing a double sum against an indicator of a pair (any decidability instance). -/
theorem sum_sum_ite_pair {V : Type*} [Fintype V] (w : V × V) (Y : V → V → ℝ)
    [∀ a b, Decidable (w = (a, b))] :
    (∑ a, ∑ b, if w = (a, b) then Y a b else 0) = Y w.1 w.2 := by
  classical
  rw [Finset.sum_eq_single w.1]
  · rw [Finset.sum_eq_single w.2]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (congrArg Prod.snd h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h
    exact ha (congrArg Prod.fst h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pushforward.**  Integrating `Φ` against the abstract AKS edge distribution is the
`wq`-weighted sum of `Φ` over the encoded constraints. -/
theorem sum_aksEdgeWeight_mul (Φ : (Fin Q.nA × (Fin L → Bool)) → (Fin Q.nA × (Fin L → Bool)) → ℝ) :
    ∑ a, ∑ b, (aksGraph (Q.toUG hA hB hU) h0 h1).ew a b * Φ a b
      = ∑ c, (wq Q L p c : ℝ) *
          Φ ((vEquiv Q L).symm ((aksCore p η L Q hp).vtx c
              (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))))
            ((vEquiv Q L).symm ((aksCore p η L Q hp).vtx c
              (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp)))) := by
  classical
  -- left side as a sum over `(e₁, e₂, z)`
  have hL : ∑ a, ∑ b, (aksGraph (Q.toUG hA hB hU) h0 h1).ew a b * Φ a b
      = ∑ e₁ : Fin Q.nE, ∑ e₂ : Fin Q.nE, ∑ z : Fin L → Bool × Bool,
          condWeight (Q.toUG hA hB hU) e₁ e₂ * zWeight (p : ℝ) z *
            Φ (pull (Q.toUG hA hB hU) e₁ (fun i => (z i).1))
              (pull (Q.toUG hA hB hU) e₂ (fun i => (z i).2)) := by
    show ∑ a, ∑ b, aksEdgeWeight (Q.toUG hA hB hU) (p : ℝ) (a, b) * Φ a b = _
    unfold aksEdgeWeight
    simp only [toUG_edges, Finset.sum_mul]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, zero_mul]
    exact sum_sum_ite_pair (edgeEnds (Q.toUG hA hB hU) e₁ e₂ z)
      (fun a b => condWeight (Q.toUG hA hB hU) e₁ e₂ * zWeight (p : ℝ) z * Φ a b)
  rw [hL, ← (cEquiv Q L).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [wq_cEquiv Q L p hp.1 hp.2, condWeight_toUG,
    vtx0_cEquiv η hp hA hB hU (e₁, e₂, z), vtx1_cEquiv η hp hA hB hU (e₁, e₂, z)]
  simp only [Equiv.symm_apply_apply]

/-- Vertex weights agree along `vEquiv`. -/
theorem vw_vEquiv (a : Fin Q.nA × (Fin L → Bool)) :
    (aksCore p η L Q hp).vw (vEquiv Q L a) = (aksGraph (Q.toUG hA hB hU) h0 h1).vw a := by
  show _ = aksVertexWeight (Q.toUG hA hB hU) p a
  rw [aksCore_vw_vEquiv, aksVertexWeight_toUG]

/-- Fractional vertex weights agree. -/
theorem cFracWeight_eq (f : Fin (aksCore p η L Q hp).nV → ℝ) :
    cFracWeight (aksCore p η L Q hp) f
      = fracWeight (aksGraph (Q.toUG hA hB hU) h0 h1) (fun a => f (vEquiv Q L a)) := by
  unfold cFracWeight fracWeight
  rw [← (vEquiv Q L).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vw_vEquiv η hp hA hB hU h0 h1]

/-- **Fractional edge weights move by at most `η` under rounding.** -/
theorem abs_cFracEdge_sub_le (hη : 0 < η) (f : Fin (aksCore p η L Q hp).nV → ℝ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |fracEdge (aksGraph (Q.toUG hA hB hU) h0 h1) (fun a => f (vEquiv Q L a))
      - cFracEdge (aksCore p η L Q hp) (aksCore_k p η L Q hp) f| ≤ η := by
  have habs : fracEdge (aksGraph (Q.toUG hA hB hU) h0 h1) (fun a => f (vEquiv Q L a))
      = ∑ c, (wq Q L p c : ℝ) *
          (f ((aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))) *
            f ((aksCore p η L Q hp).vtx c
              (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp)))) := by
    unfold fracEdge
    have := sum_aksEdgeWeight_mul η hp hA hB hU h0 h1
      (fun a b => f (vEquiv Q L a) * f (vEquiv Q L b))
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    simp only [mul_assoc]
  have henc : cFracEdge (aksCore p η L Q hp) (aksCore_k p η L Q hp) f
      = ∑ c, roundWeight (prec Q L η) (wq Q L p) c *
          (f ((aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))) *
            f ((aksCore p η L Q hp).vtx c
              (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp)))) := by
    unfold cFracEdge
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aksCore_cw, mul_assoc]
  rw [habs, henc]
  refine (abs_sum_sub_roundWeight_le (wq_nonneg Q L p) (sum_wq Q L p hp.1 hp.2)
    (card_lt_prec Q L η) _ (fun c => mul_nonneg (hf _).1 (hf _).1)
    (fun c => mul_le_one₀ (hf _).2 (hf _).1 (hf _).2)).trans ?_
  exact two_card_div_prec_le L Q hη

include hp in
/-- The rounding of the constraint weights `wq` at precision `prec Q L η` moves them by at most
`η` in total variation. -/
theorem tv_le (hη : 0 < η) :
    ∑ c, |(wq Q L p c : ℝ) - roundWeight (prec Q L η) (wq Q L p) c| ≤ η :=
  (tv_roundWeight_le (wq_nonneg Q L p) (sum_wq Q L p hp.1 hp.2) (card_lt_prec Q L η)).trans
    (two_card_div_prec_le L Q hη)

/-- `ℓ¹` bound for a marginal profile: if the exact marginals (with weights `wq`) are the vertex
weights, the rounded ones are within the total variation. -/
theorem sum_abs_marg_sub_le (hη : 0 < η)
    (s : Fin (nCon Q L) → Fin (aksCore p η L Q hp).nV)
    (hexact : ∀ v, (∑ c, if s c = v then (wq Q L p c : ℝ) else 0) = (aksCore p η L Q hp).vw v) :
    ∑ v, |(∑ c, if s c = v then (aksCore p η L Q hp).cw c else 0) - (aksCore p η L Q hp).vw v|
      ≤ η := by
  classical
  have hstep : ∀ v, |(∑ c, if s c = v then (aksCore p η L Q hp).cw c else 0)
      - (aksCore p η L Q hp).vw v|
      ≤ ∑ c, if s c = v then |(wq Q L p c : ℝ) - roundWeight (prec Q L η) (wq Q L p) c|
        else 0 := by
    intro v
    rw [← hexact v, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs
    · rw [aksCore_cw, abs_sub_comm]
    · simp
  refine (Finset.sum_le_sum fun v _ => hstep v).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (tv_le (L := L) (Q := Q) η hp hη)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq]
  simp

include hA hB hU h0 h1 in
/-- The exact left marginal is the vertex weight. -/
theorem exact_margL (v : Fin (aksCore p η L Q hp).nV) :
    (∑ c, if (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp)) = v
      then (wq Q L p c : ℝ) else 0) = (aksCore p η L Q hp).vw v := by
  classical
  obtain ⟨a, rfl⟩ := (vEquiv Q L).surjective v
  have h := sum_aksEdgeWeight_mul η hp hA hB hU h0 h1 (fun a' _ => if a' = a then (1 : ℝ) else 0)
  have hl : (∑ a', ∑ b, (aksGraph (Q.toUG hA hB hU) h0 h1).ew a' b *
      (if a' = a then (1 : ℝ) else 0)) = ∑ b, (aksGraph (Q.toUG hA hB hU) h0 h1).ew a b := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hl, aksGraph_sum_ew_left (Q.toUG hA hB hU) h0 h1 a] at h
  rw [vw_vEquiv η hp hA hB hU h0 h1, h]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot0 (aksCore_k p η L Q hp))
      = vEquiv Q L a
  · rw [if_pos hc, if_pos ((Equiv.symm_apply_eq _).2 hc), mul_one]
  · rw [if_neg hc, if_neg (fun h' => hc ((Equiv.symm_apply_eq _).1 h')), mul_zero]

include hA hB hU h0 h1 in
/-- The exact right marginal is the vertex weight. -/
theorem exact_margR (v : Fin (aksCore p η L Q hp).nV) :
    (∑ c, if (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp)) = v
      then (wq Q L p c : ℝ) else 0) = (aksCore p η L Q hp).vw v := by
  classical
  obtain ⟨b, rfl⟩ := (vEquiv Q L).surjective v
  have h := sum_aksEdgeWeight_mul η hp hA hB hU h0 h1 (fun _ b' => if b' = b then (1 : ℝ) else 0)
  have hl : (∑ a, ∑ b', (aksGraph (Q.toUG hA hB hU) h0 h1).ew a b' *
      (if b' = b then (1 : ℝ) else 0)) = ∑ a, (aksGraph (Q.toUG hA hB hU) h0 h1).ew a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hl, aksGraph_sum_ew_right (Q.toUG hA hB hU) h0 h1 b] at h
  rw [vw_vEquiv η hp hA hB hU h0 h1, h]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (aksCore p η L Q hp).vtx c (WeightedTupleInstance.slot1 (aksCore_k p η L Q hp))
      = vEquiv Q L b
  · rw [if_pos hc, if_pos ((Equiv.symm_apply_eq _).2 hc), mul_one]
  · rw [if_neg hc, if_neg (fun h' => hc ((Equiv.symm_apply_eq _).1 h')), mul_zero]

/-- **The encoded NO side.**  If the abstract AKS graph is fractionally `(Γ_p, ε)`-dense, the
encoded instance `aksCore` satisfies `FracNo (aksGamma p) (ε + η) (2η)`. -/
theorem aksCore_fracNo (hη : 0 < η) {ε : ℝ}
    (hd : IsFracDense (aksGraph (Q.toUG hA hB hU) h0 h1) (aksGamma p) ε) :
    FracNo (aksGamma p) (ε + η) (2 * η) (aksCore p η L Q hp) := by
  refine ⟨aksCore_k p η L Q hp, fun f hf => ?_, ?_⟩
  · have h1' := hd (fun a => f (vEquiv Q L a)) (fun a => hf _)
    have h2 := abs_cFracEdge_sub_le η hp hA hB hU h0 h1 hη f hf
    rw [cFracWeight_eq η hp hA hB hU h0 h1]
    have h3 := (abs_le.1 h2).2
    linarith
  · have hl := sum_abs_marg_sub_le η hp hη _ (exact_margL η hp hA hB hU h0 h1)
    have hr := sum_abs_marg_sub_le η hp hη _ (exact_margR η hp hA hB hU h0 h1)
    have e : (2 * η : ℚ) = ((2 * η : ℚ) : ℝ) := rfl
    push_cast
    unfold margL margR
    linarith

end Bridge

end Hardness.BhangaleKhot.Sparsify
