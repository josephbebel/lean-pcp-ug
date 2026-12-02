import Gaussian.KindlerODonnell.MaxCut.Graph
import Hardness.BhangaleKhot.Sparsify.Frac

/-!
# KKMO completeness: dictator cuts

The completeness half of the Khot–Kindler–Mossel–O'Donnell (KKMO) reduction from Unique Games to
Max-Cut, as used in Kindler–O'Donnell Theorem 2.7: if a labeling `c` of the Unique Games instance
`G` has value `≥ 1 - η`, the dictator cut `S_c = {(v, x) | x_{c(v)} = 1}` of the KKMO graph has
weight `≥ (1 - 2η)(1 - ρ)/2` (`kkmo_completeness`).

Proof. For a pair of edges `(e₁, e₂)` at a common centre `u` that are both satisfied by `c`,
`pull eᵢ x ∈ S_c` iff `x_{c(u)} = 1` (`edgeInd_dictatorSet_of_satisfies`), so the edge
`(pull e₁ x, pull e₂ y)` is cut iff `x_{c(u)} ≠ y_{c(u)}`, which has probability `(1-ρ)/2`
(`sum_rhoZWeight_coord_ne`). The pairs with an unsatisfied edge have mass `≤ 2(1 - val c)`
(`sum_condWeight_sat_sat`, using both marginals of the conditional edge distribution,
`sum_condWeight_right` and `Hardness.BhangaleKhot.Sparsify.sum_condWeight_left`).
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.KindlerODonnell.MaxCut

open Hardness.BhangaleKhot Hardness.BhangaleKhot.IndependentSet UniqueGames.DKKMS Classical

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)

/-- **The dictator cut** of a labeling: `{(v, x) | x_{c(v)} = 1}`. -/
def dictatorSet (c : G.Labeling) : Finset (A × (Fin L → Bool)) :=
  Finset.univ.filter fun a => a.2 (c.labelA a.1) = true

theorem edgeInd_compl (S : Finset (A × (Fin L → Bool))) (e : Ed) (x : Fin L → Bool) :
    edgeInd G Sᶜ e x = 1 - edgeInd G S e x := by
  unfold edgeInd
  by_cases h : pull G e x ∈ S
  · simp [h]
  · simp [h]

/-- Along a satisfied edge, the dictator coordinate of `pull e x` is `x` at the right label. -/
theorem edgeInd_dictatorSet_of_satisfies (c : G.Labeling) {e : Ed} (hs : G.game.Satisfies c e)
    (x : Fin L → Bool) :
    edgeInd G (dictatorSet G c) e x = if x (c.labelB (G.game.right e)) then 1 else 0 := by
  have h := (G.satisfies_iff c e).1 hs
  have hsymm : (G.perm e).symm (c.labelA (G.game.left e)) = c.labelB (G.game.right e) :=
    (Equiv.symm_apply_eq _).2 h.symm
  unfold edgeInd dictatorSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pull, hsymm]

/-- The indicator `s(e) ∈ {0, 1}` that the labeling `c` satisfies the edge `e`. -/
def satInd (c : G.Labeling) (e : Ed) : ℝ := if G.game.Satisfies c e then 1 else 0

omit [Fintype A] in
theorem val_eq_sum_satInd (c : G.Labeling) :
    G.val c = ∑ e ∈ G.game.edges, G.game.weight e * satInd G c e := rfl

omit [Fintype A] in
/-- `E_{(e₁,e₂)}[s(e₁) + s(e₂) - 1] = 2 val(c) - 1` for the conditional edge-pair distribution,
where `s` is the satisfied-edge indicator. Since `s(e₁) + s(e₂) - 1 = 1` exactly when both edges
are satisfied (and is otherwise `≤ 0`), the pairs with an unsatisfied member have mass
`≤ 2(1 - val c)`. -/
theorem sum_condWeight_sat_sat (c : G.Labeling) :
    ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges,
        condWeight G e₁ e₂ * (satInd G c e₁ + satInd G c e₂ - 1) = 2 * G.val c - 1 := by
  have h1 : ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂ * satInd G c e₁
      = G.val c := by
    rw [val_eq_sum_satInd]
    refine Finset.sum_congr rfl fun e₁ he₁ => ?_
    rw [← Finset.sum_mul, sum_condWeight_right G e₁ he₁]
  have h2 : ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂ * satInd G c e₂
      = G.val c := by
    rw [val_eq_sum_satInd, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ he₂ => ?_
    rw [← Finset.sum_mul, Hardness.BhangaleKhot.Sparsify.sum_condWeight_left G e₂ he₂]
  have h3 := sum_condWeight G
  have hsplit : ∀ e₁ e₂, condWeight G e₁ e₂ * (satInd G c e₁ + satInd G c e₂ - 1)
      = condWeight G e₁ e₂ * satInd G c e₁ + condWeight G e₁ e₂ * satInd G c e₂
        - condWeight G e₁ e₂ := fun _ _ => by ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- The disagreement indicator `[b₁ ≠ b₂]` of a bit pair. -/
def neInd (t : Bool × Bool) : ℝ := if t.1 = t.2 then 0 else 1

/-- `Pr[x_j ≠ y_j] = (1 - ρ)/2`. -/
theorem sum_rhoZWeight_coord_ne (ρ : ℝ) (j : Fin L) :
    ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z * neInd (z j) = (1 - ρ) / 2 := by
  have h := sum_prod_marginal (L := L) (rhoPairWeight ρ) neInd (sum_rhoPairWeight ρ) j
  unfold rhoZWeight
  rw [h, Fintype.sum_prod_type]
  simp [rhoPairWeight, neInd]
  ring

/-- For edges `e₁, e₂` with a common centre, `(s(e₁) + s(e₂) - 1) · [x_j ≠ y_j]` at the label
`j = c(centre)` is at most the indicator that the KKMO edge `(pull e₁ x, pull e₂ y)` crosses the
dictator cut, where `z = (x, y)`. -/
theorem cutInd_ge (c : G.Labeling) {e₁ e₂ : Ed} (z : Fin L → Bool × Bool)
    (hr : G.game.right e₁ = G.game.right e₂) :
    (satInd G c e₁ + satInd G c e₂ - 1) * neInd (z (c.labelB (G.game.right e₁)))
      ≤ edgeInd G (dictatorSet G c) e₁ (fun i => (z i).1) *
            edgeInd G (dictatorSet G c)ᶜ e₂ (fun i => (z i).2)
        + edgeInd G (dictatorSet G c)ᶜ e₁ (fun i => (z i).1) *
            edgeInd G (dictatorSet G c) e₂ (fun i => (z i).2) := by
  rw [edgeInd_compl, edgeInd_compl]
  set a := edgeInd G (dictatorSet G c) e₁ (fun i => (z i).1)
  set b := edgeInd G (dictatorSet G c) e₂ (fun i => (z i).2)
  have ha := edgeInd_mem G (dictatorSet G c) e₁ (fun i => (z i).1)
  have hb := edgeInd_mem G (dictatorSet G c) e₂ (fun i => (z i).2)
  have hne : 0 ≤ neInd (z (c.labelB (G.game.right e₁))) := by
    unfold neInd; split_ifs <;> norm_num
  have hne1 : neInd (z (c.labelB (G.game.right e₁))) ≤ 1 := by
    unfold neInd; split_ifs <;> norm_num
  by_cases hs : G.game.Satisfies c e₁ ∧ G.game.Satisfies c e₂
  · have hs1 : satInd G c e₁ = 1 := if_pos hs.1
    have hs2 : satInd G c e₂ = 1 := if_pos hs.2
    have ea : a = if (z (c.labelB (G.game.right e₁))).1 then 1 else 0 :=
      edgeInd_dictatorSet_of_satisfies G c hs.1 _
    have eb : b = if (z (c.labelB (G.game.right e₁))).2 then 1 else 0 := by
      rw [hr]; exact edgeInd_dictatorSet_of_satisfies G c hs.2 _
    rw [hs1, hs2, ea, eb]
    unfold neInd
    rcases z (c.labelB (G.game.right e₁)) with ⟨p, q⟩
    cases p <;> cases q <;> norm_num
  · have hle : satInd G c e₁ + satInd G c e₂ - 1 ≤ 0 := by
      unfold satInd
      by_cases h1 : G.game.Satisfies c e₁
      · have h2 : ¬ G.game.Satisfies c e₂ := fun h2 => hs ⟨h1, h2⟩
        simp [h1, h2]
      · by_cases h2 : G.game.Satisfies c e₂ <;> simp [h1, h2]
    have : (satInd G c e₁ + satInd G c e₂ - 1) * neInd (z (c.labelB (G.game.right e₁))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hne
    nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hb.2), mul_nonneg (sub_nonneg.2 ha.2) hb.1]

/-- **KKMO completeness.** For `ρ ∈ [-1, 1]`, if `val c ≥ 1 - η` then the dictator cut has
weight `≥ (1 - 2η)(1 - ρ)/2`. -/
theorem kkmo_completeness {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (c : G.Labeling) {η : ℝ}
    (hη : 1 - η ≤ G.val c) :
    (1 - 2 * η) * ((1 - ρ) / 2) ≤ cutWeight (kkmoGraph G ρ h) (dictatorSet G c) := by
  set S := dictatorSet G c
  have hcut : cutWeight (kkmoGraph G ρ h) S
      = ∑ t ∈ aksTriples G, condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2 *
          (edgeInd G S t.1 (fun i => (t.2.2 i).1) * edgeInd G Sᶜ t.2.1 (fun i => (t.2.2 i).2)
            + edgeInd G Sᶜ t.1 (fun i => (t.2.2 i).1) * edgeInd G S t.2.1 (fun i => (t.2.2 i).2))
      := by
    rw [cutWeight_eq, sum_sum_kkmoEdgeWeight G h S Sᶜ, sum_sum_kkmoEdgeWeight G h Sᶜ S,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hpt : ∀ t ∈ aksTriples G,
      condWeight G t.1 t.2.1 * (satInd G c t.1 + satInd G c t.2.1 - 1) *
          (rhoZWeight ρ t.2.2 * neInd (t.2.2 (c.labelB (G.game.right t.1))))
        ≤ condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2 *
          (edgeInd G S t.1 (fun i => (t.2.2 i).1) * edgeInd G Sᶜ t.2.1 (fun i => (t.2.2 i).2)
            + edgeInd G Sᶜ t.1 (fun i => (t.2.2 i).1) *
                edgeInd G S t.2.1 (fun i => (t.2.2 i).2)) := by
    intro t ht
    obtain ⟨h₁, h₂, -⟩ : t.1 ∈ G.game.edges ∧ t.2.1 ∈ G.game.edges ∧ t.2.2 ∈ Finset.univ := by
      simpa [aksTriples, Finset.mem_product] using ht
    by_cases hc : condWeight G t.1 t.2.1 = 0
    · rw [hc]; simp
    obtain ⟨hr, -, -⟩ := condWeight_ne_zero G h₁ h₂ hc
    have hcw := condWeight_nonneg G t.1 t.2.1 h₁ h₂
    have hz := rhoZWeight_nonneg h t.2.2
    have key := cutInd_ge G c t.2.2 hr
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hcw hz)
    calc condWeight G t.1 t.2.1 * (satInd G c t.1 + satInd G c t.2.1 - 1) *
          (rhoZWeight ρ t.2.2 * neInd (t.2.2 (c.labelB (G.game.right t.1))))
        = condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2 *
          ((satInd G c t.1 + satInd G c t.2.1 - 1) *
            neInd (t.2.2 (c.labelB (G.game.right t.1)))) := by ring
      _ ≤ _ := this
  have hsum := Finset.sum_le_sum hpt
  rw [← hcut] at hsum
  have hL : ∑ t ∈ aksTriples G,
      condWeight G t.1 t.2.1 * (satInd G c t.1 + satInd G c t.2.1 - 1) *
          (rhoZWeight ρ t.2.2 * neInd (t.2.2 (c.labelB (G.game.right t.1))))
      = (2 * G.val c - 1) * ((1 - ρ) / 2) := by
    unfold aksTriples
    rw [Finset.sum_product, ← sum_condWeight_sat_sat G c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    show ∑ y : Fin L → Bool × Bool, condWeight G e₁ e₂ * (satInd G c e₁ + satInd G c e₂ - 1) *
        (rhoZWeight ρ y * neInd (y (c.labelB (G.game.right e₁)))) = _
    rw [← Finset.mul_sum, sum_rhoZWeight_coord_ne]
  rw [hL] at hsum
  have hρ : 0 ≤ (1 - ρ) / 2 := by linarith [h.2]
  nlinarith

end Gaussian.KindlerODonnell.MaxCut
