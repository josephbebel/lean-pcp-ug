import Hardness.BhangaleKhot.GMR.Coarsen
import Hardness.BhangaleKhot.Decoding

/-!
# Soundness of the Guruswami–Manokaran–Raghavendra reduction to Maximum Acyclic Subgraph

This file proves `Hardness.BhangaleKhot.MaxAcyclic.GMRSoundness` (`gmrSoundness`), the soundness
half of Theorem 7.1 of Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard*
(GMR08), used as Lemma 5.4 of Bhangale–Khot: for every noise `ε ∈ (0,1]`, `η > 0` and slack
`ζ > 0` there is `t₀` such that for every `t ≥ t₀` and every gadget `g : GMRGadget m η t` there is
`δ > 0` with `Val(𝒢) ≤ ½ + η + ζ` for every Unique Game with `val ≤ δ`.

The proof (GMR08 §7.2):
* break ties of the ordering `O` so that it is injective on the vertices in play (`tieOrd`);
* decompose `Pr_𝒢[O a < O b] = E_{e}[Vloc(left e)]` over the left vertex (`fwdMass_eq`);
* at every left vertex `u`, either no coordinate is decodable and `Vloc(u) ≤ ½ + η + ζ/2`
  (`local_bound`, GMR08 Theorem 7.5), or the list-good edges at `u` have conditional mass
  `≥ τ/4`;
* the lists `LB(b) = Sdec(b)` have bounded size (`card_Sdec_le`, GMR08 Lemma 4.3), and so do the
  lists `LA(u)` of labels `k` whose conditional mass `Pr_e[π_e⁻¹ k ∈ LB]` is at least `τ/4`
  (Markov's inequality); weighted list decoding (`exists_labeling_of_lists'`) then gives a
  labeling of value `≥ (τ/4) · mass / (K_A K_B)`, which `val ≤ δ` forbids beyond mass `ζ/2`
  (GMR08 §7.2.2);
* small alphabets `1 ≤ L < L₀` are excluded by `val ≥ 1/L`, and for `L = 0` the test graph is
  symmetric, so its value is at most `½`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset BhangaleKhot.MaxAcyclic BhangaleKhot.Decoding

/-! ## Weighted list decoding over an arbitrary left vertex type -/

section ListDecoding

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- **Weighted list decoding**, for an arbitrary (possibly infinite) left vertex type: a version of
`Hardness.BhangaleKhot.Decoding.exists_labeling_of_lists` that randomizes only over the finitely
many left endpoints of edges, as that lemma does on the right.  If the list-good edges have
positive weight, some labeling satisfies at least a `1/(KA·KB)` fraction of their weight. -/
theorem exists_labeling_of_lists' (LA : A → Finset (Fin L)) (LB : B → Finset (Fin L))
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
  set As : Finset A := G.game.edges.image G.game.left with hAs
  let S := {a : A // a ∈ As}
  let LA' : S → Finset (Fin L) := fun a => padList i0 (LA a.1)
  let LB' : T → Finset (Fin L) := fun b => padList i0 (LB b.1)
  let PA := Fintype.piFinset LA'
  let PB := Fintype.piFinset LB'
  let mk : (S → Fin L) × (T → Fin L) → G.Labeling := fun c =>
    ⟨fun a => if h : a ∈ As then c.1 ⟨a, h⟩ else i0,
      fun b => if h : b ∈ Bs then c.2 ⟨b, h⟩ else i0⟩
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
      have hamem : G.game.left e ∈ As := Finset.mem_image_of_mem _ he
      set a : S := ⟨G.game.left e, hamem⟩
      have hiB' : i ∈ LB' b := subset_padList _ _ hiB
      have hiA' : G.perm e i ∈ LA' a := subset_padList _ _ hiA
      set FA := PA.filter fun f => f a = G.perm e i
      set FB := PB.filter fun f => f b = i
      have hcA := card_piFinset_le_mul_card_filter LA' a hiA'
      have hcB := card_piFinset_le_mul_card_filter LB' b hiB'
      have hLA : ((LA' a).card : ℝ) ≤ KA := by
        exact_mod_cast card_padList_le i0 (LA a.1) hKA (hA a.1)
      have hLB : ((LB' b).card : ℝ) ≤ KB := by
        exact_mod_cast card_padList_le i0 (LB b.1) hKB (hB b.1)
      have hsub : FA ×ˢ FB ⊆ (PA ×ˢ PB).filter fun c => G.game.Satisfies (mk c) e := by
        intro c hc
        rcases Finset.mem_product.1 hc with ⟨h1, h2⟩
        rw [Finset.mem_filter] at h1 h2 ⊢
        refine ⟨Finset.mem_product.2 ⟨h1.1, h2.1⟩, ?_⟩
        rw [UGInstance.satisfies_iff]
        show G.perm e (if h : G.game.right e ∈ Bs then c.2 ⟨G.game.right e, h⟩ else i0)
          = (if h : G.game.left e ∈ As then c.1 ⟨G.game.left e, h⟩ else i0)
        rw [dif_pos hbmem, dif_pos hamem, h1.2]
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
      unfold UGInstance.val UniqueGames.DKKMS.WeightedGame.value UniqueGames.DKKMS.wexp
      rw [Finset.sum_comm]
    rw [h1, h2]
    exact Finset.sum_le_sum hedge
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (hPA.product hPB) htotal
  exact ⟨mk c, hc⟩

end ListDecoding

/-! ## Conditional edge weights at a left vertex -/

section Weights

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- The conditional edge distribution at a left vertex `u`: `w(e) / marg(u)` on edges at `u`. -/
def wc (u : A) (e : G.game.edges) : ℝ :=
  if G.game.left e = u then G.game.weight e / margL G u else 0

theorem wc_nonneg (u : A) (e : G.game.edges) : 0 ≤ wc G u e := by
  classical
  unfold wc
  split_ifs
  · exact div_nonneg (G.game.weight_nonneg _ e.2) (margL_nonneg G u)
  · exact le_rfl

theorem sum_wc {u : A} (hu : 0 < margL G u) : ∑ e : G.game.edges, wc G u e = 1 := by
  classical
  unfold wc
  rw [Finset.sum_coe_sort G.game.edges
    (fun e => if G.game.left e = u then G.game.weight e / margL G u else 0)]
  have : ∑ e ∈ G.game.edges, (if G.game.left e = u then G.game.weight e / margL G u else 0)
      = margL G u / margL G u := by
    unfold margL
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [this, div_self hu.ne']

theorem pairWeight_comm (e₁ e₂ : Ed) : pairWeight G e₁ e₂ = pairWeight G e₂ e₁ := by
  classical
  unfold pairWeight
  by_cases h : G.game.left e₁ = G.game.left e₂
  · rw [if_pos h, if_pos h.symm, h]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem pairWeight_eq_wc (e₁ e₂ : G.game.edges) :
    pairWeight G e₁ e₂ = G.game.weight e₁ * wc G (G.game.left e₁) e₂ := by
  classical
  unfold pairWeight wc
  by_cases h : G.game.left (e₁ : Ed) = G.game.left (e₂ : Ed)
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- Reweighting: `Σ_e w(e) · wc(left e, e₁) = w(e₁)`. -/
theorem sum_w_wc (e₁ : G.game.edges) :
    ∑ e : G.game.edges, G.game.weight e * wc G (G.game.left e) e₁ = G.game.weight e₁ := by
  have h : ∀ e : G.game.edges, G.game.weight e * wc G (G.game.left e) e₁ = pairWeight G e₁ e := by
    intro e; rw [← pairWeight_eq_wc, pairWeight_comm]
  simp only [h]
  rw [Finset.sum_coe_sort G.game.edges (fun e => pairWeight G e₁ e)]
  exact sum_pairWeight G e₁.2

theorem sum_w_wc_wc (e₁ e₂ : G.game.edges) :
    ∑ e : G.game.edges, G.game.weight e * wc G (G.game.left e) e₁ * wc G (G.game.left e) e₂
      = pairWeight G e₁ e₂ := by
  classical
  have hpt : ∀ e : G.game.edges, G.game.weight e * wc G (G.game.left e) e₁ * wc G (G.game.left e) e₂
      = G.game.weight e * wc G (G.game.left e) e₁ * wc G (G.game.left e₁) e₂ := by
    intro e
    by_cases h : G.game.left (e₁ : Ed) = G.game.left (e : Ed)
    · rw [h]
    · have : wc G (G.game.left e) e₁ = 0 := by unfold wc; rw [if_neg h]
      rw [this]; ring
  simp only [hpt]
  rw [← Finset.sum_mul, sum_w_wc, pairWeight_eq_wc]

end Weights

/-! ## The forward mass as an average of local values -/

section Decomp

variable {A B Ed : Type*} {L n : ℕ} (G : UGInstance A B Ed L) {η : ℝ} {t : ℕ}
  (g : GMRGadget (n + 1) η t) {α : Type*} [LinearOrder α] (O : B × (Fin L → Fin (n + 1)) → α)

/-- **`Pr_𝒢[O a < O b] = E_e[Vloc(left e)]`**: the forward mass of `𝒢` is the average over a
random edge `e` of the local value at its left endpoint. -/
theorem fwdMass_eq (ε : Set.Icc (0 : ℝ) 1) :
    (masGraph G g ε).fwdMass O = ∑ e : G.game.edges, G.game.weight e *
      Vloc (wc G (G.game.left e)) (fun e : G.game.edges => G.game.right e) O g
        (fun e : G.game.edges => G.perm e) ε := by
  unfold WDigraph.fwdMass Vloc testE tw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := sum_w_wc_wc G q.1 q.2.1
  simp only [masGraph]
  rw [← h]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hx : pp (G.perm q.1) (xt q.2.2.1 q.2.2.2)
      = fun i => xOf q.2.2.1 (q.2.2.2 ((G.perm q.1) i)) := rfl
  have hy : pp (G.perm q.2.1) (yt q.2.2.1 q.2.2.2)
      = fun i => yOf q.2.2.1 (q.2.2.2 ((G.perm q.2.1) i)) := rfl
  rw [hx, hy]
  simp only [mul_assoc]
  congr 6

end Decomp

/-! ## Tie-breaking -/

section Tie

variable {B : Type*} {L n : ℕ}

open Classical in
/-- **Tie-breaking** an ordering into `ℕ` lexicographically by an index of the right vertex (among
the finitely many in `Bs`) and of the long-code point; injective on `Bs × [m]^L` and on every
long code. -/
def tieOrd (Bs : Finset B) (O : B × (Fin L → Fin (n + 1)) → ℕ) (v : B × (Fin L → Fin (n + 1))) :
    ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (O v, toLex ((if h : v.1 ∈ Bs then (Bs.equivFin ⟨v.1, h⟩ : ℕ) else 0),
    ((Fintype.equivFin (Fin L → Fin (n + 1)) v.2 : Fin _) : ℕ)))

theorem tieOrd_lt (Bs : Finset B) (O : B × (Fin L → Fin (n + 1)) → ℕ)
    {v w : B × (Fin L → Fin (n + 1))} (h : O v < O w) : tieOrd Bs O v < tieOrd Bs O w :=
  Prod.Lex.lt_iff.2 (Or.inl h)

theorem tieOrd_fib (Bs : Finset B) (O : B × (Fin L → Fin (n + 1)) → ℕ) (b : B)
    (z z' : Fin L → Fin (n + 1)) (h : tieOrd Bs O (b, z) = tieOrd Bs O (b, z')) : z = z' := by
  unfold tieOrd at h
  have h2 := congrArg (fun x => (ofLex (ofLex x).2).2) h
  simp only [ofLex_toLex] at h2
  exact (Fintype.equivFin _).injective (Fin.ext h2)

theorem tieOrd_supp (Bs : Finset B) (O : B × (Fin L → Fin (n + 1)) → ℕ)
    {v w : B × (Fin L → Fin (n + 1))} (hv : v.1 ∈ Bs) (hw : w.1 ∈ Bs)
    (h : tieOrd Bs O v = tieOrd Bs O w) : v = w := by
  classical
  unfold tieOrd at h
  have h1 := congrArg (fun x => (ofLex (ofLex x).2).1) h
  have h2 := congrArg (fun x => (ofLex (ofLex x).2).2) h
  simp only [ofLex_toLex, dif_pos hv, dif_pos hw] at h1 h2
  have hb : v.1 = w.1 := by
    have := Bs.equivFin.injective (Fin.ext h1)
    exact congrArg Subtype.val this
  have hz : v.2 = w.2 := (Fintype.equivFin _).injective (Fin.ext h2)
  exact Prod.ext hb hz

theorem fwdMass_mono_of {V Ed : Type*} [Fintype Ed] (H : WDigraph V Ed) {α β : Type*}
    [LinearOrder α] [LinearOrder β] (O : V → α) (O' : V → β)
    (h : ∀ v w, O v < O w → O' v < O' w) : H.fwdMass O ≤ H.fwdMass O' := by
  unfold WDigraph.fwdMass
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
  split_ifs with h1 h2 <;> norm_num
  exact h2 (h _ _ h1)

end Tie

/-! ## Constant tests and the `L = 0` case -/

section Small

variable {n L : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget (n + 1) η t) {E : Type*} [Fintype E]
  (wE : E → ℝ)

/-- A test that ignores the long-code points has value `∑ e₁, ∑ e₂, wE e₁ · wE e₂ · Φ e₁ e₂`. -/
theorem testE_const (ε : ℝ) (Φ : E → E → ℝ) :
    testE (L := L) g wE ε (fun e₁ e₂ (_ _ : Fin L → Fin (n + 1)) => Φ e₁ e₂)
      = ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * Φ e₁ e₂ := by
  rw [testE_eq]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  have hω : ∑ ω : Fin L → Seed (n + 1), (∏ i, seedW g ε (ω i)) * Φ e₁ e₂ = Φ e₁ e₂ := by
    rw [← Finset.sum_mul, sum_pi_prod _ (sum_seedW g ε), one_mul]
  beta_reduce
  simp only [hω]
  rw [← Finset.sum_mul, g.hw_total, one_mul]

theorem sum_sym_le_half (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) {β : Type*} [LinearOrder β]
    (o : E → β) :
    ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if o e₁ < o e₂ then (1 : ℝ) else 0) ≤ 1 / 2 := by
  set S := ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if o e₁ < o e₂ then (1 : ℝ) else 0)
  have hS : ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if o e₂ < o e₁ then (1 : ℝ) else 0) = S := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by ring
  have htot : S + ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if o e₂ < o e₁ then (1 : ℝ) else 0) ≤ 1 := by
    calc S + ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if o e₂ < o e₁ then (1 : ℝ) else 0)
        = ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * ((if o e₁ < o e₂ then (1 : ℝ) else 0) +
            (if o e₂ < o e₁ then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e₂ _ => by ring
      _ ≤ ∑ e₁, ∑ e₂, wE e₁ * wE e₂ := by
          refine Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => ?_
          refine mul_le_of_le_one_right (mul_nonneg (hw0 _) (hw0 _)) ?_
          split_ifs with h1 h2 <;> norm_num
          exact absurd (h1.trans h2) (lt_irrefl _)
      _ = 1 := by simp only [← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]
  rw [hS] at htot
  linarith

theorem Vloc_le_one (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) {B : Type*} (rb : E → B) {α : Type*} [LinearOrder α]
    (O : B × (Fin L → Fin (n + 1)) → α) (πe : E → Equiv.Perm (Fin L)) :
    Vloc wE rb O g πe ε ≤ 1 := by
  unfold Vloc
  calc testE g wE ε _ ≤ testE g wE ε (fun _ _ _ _ => (1 : ℝ)) :=
        testE_mono g wE hw0 h0 h1 fun _ _ _ _ => by split_ifs <;> norm_num
    _ = 1 := by
        rw [testE_const (L := L) g wE ε (fun _ _ => 1)]
        simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]

/-- **`L = 0`**: all long-code points coincide, the test graph is symmetric, and its value is
at most `½`. -/
theorem Vloc_le_half_of_L0 (hL : L = 0) (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) (ε : ℝ)
    {B : Type*} (rb : E → B) {α : Type*} [LinearOrder α] (O : B × (Fin L → Fin (n + 1)) → α)
    (πe : E → Equiv.Perm (Fin L)) :
    Vloc wE rb O g πe ε ≤ 1 / 2 := by
  subst hL
  have hpp : ∀ (π : Equiv.Perm (Fin 0)) (x : Fin 0 → Fin (n + 1)), pp π x = fun i => i.elim0 :=
    fun _ _ => funext fun i => i.elim0
  unfold Vloc
  simp only [hpp]
  rw [testE_const (L := 0) g wE ε (fun e₁ e₂ => if O (rb e₁, fun i => i.elim0) < O (rb e₂, fun i => i.elim0)
    then 1 else 0)]
  exact sum_sym_le_half wE hw0 hw1 (fun e => O (rb e, fun i => i.elim0))

end Small

/-! ## Assembly -/

section Main

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- Some labeling has value `≥ 1/L`: constant labels, averaged over the right label. -/
theorem exists_val_ge_inv (hL : 0 < L) : ∃ c : G.Labeling, 1 / (L : ℝ) ≤ G.val c := by
  classical
  by_contra hno
  push_neg at hno
  let a₀ : Fin L := ⟨0, hL⟩
  let c : Fin L → G.Labeling := fun j => ⟨fun _ => a₀, fun _ => j⟩
  have hsum : ∑ j, G.val (c j) = 1 := by
    simp only [UGInstance.val, UniqueGames.DKKMS.WeightedGame.value, UniqueGames.DKKMS.wexp]
    rw [Finset.sum_comm]
    conv_rhs => rw [← G.game.weight_total]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    have : ∑ j : Fin L, (if G.game.Satisfies (c j) e then (1 : ℝ) else 0) = 1 := by
      have hiff : ∀ j, G.game.Satisfies (c j) e ↔ j = (G.perm e).symm a₀ := by
        intro j
        rw [UGInstance.satisfies_iff, Equiv.eq_symm_apply]
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this, mul_one]
  have hlt : ∑ j, G.val (c j) < ∑ _j : Fin L, (1 / (L : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨a₀, Finset.mem_univ _⟩ fun j _ => hno (c j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hlt
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp at hlt
  linarith

theorem margL_pos_of_weight_pos {e : Ed} (he : e ∈ G.game.edges) (hw : 0 < G.game.weight e) :
    0 < margL G (G.game.left e) := by
  classical
  have hle : G.game.weight e ≤ margL G (G.game.left e) := by
    unfold margL
    have := Finset.single_le_sum (f := fun e' => if G.game.left e' = G.game.left e
      then G.game.weight e' else 0) (fun e' he' => by
        split
        · exact G.game.weight_nonneg e' he'
        · exact le_rfl) he
    simpa using this
  linarith

theorem sum_wc_le_one (u : A) : ∑ e : G.game.edges, wc G u e ≤ 1 := by
  rcases (margL_nonneg G u).lt_or_eq with hu | hu
  · exact (sum_wc G hu).le
  · have : ∀ e : G.game.edges, wc G u e = 0 := by
      intro e
      unfold wc
      rw [← hu]
      split_ifs <;> simp
    simp only [this, Finset.sum_const_zero]
    norm_num

/-- An average over edges is bounded by a bound valid on the positive-weight edges. -/
theorem wavg_le (f : G.game.edges → ℝ) {M : ℝ}
    (hf : ∀ e : G.game.edges, 0 < G.game.weight e → f e ≤ M) :
    ∑ e : G.game.edges, G.game.weight e * f e ≤ M := by
  have htot : ∑ e : G.game.edges, G.game.weight e = 1 := by
    rw [Finset.sum_coe_sort G.game.edges G.game.weight]; exact G.game.weight_total
  calc ∑ e : G.game.edges, G.game.weight e * f e ≤ ∑ e : G.game.edges, G.game.weight e * M := by
        refine Finset.sum_le_sum fun e _ => ?_
        rcases (G.game.weight_nonneg e e.2).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hf e h) h.le
        · rw [← h]; simp
    _ = M := by rw [← Finset.sum_mul, htot, one_mul]

end Main

open UniqueGames UniqueGames.RichGames UniqueGames in
/-- The conclusion of `noisy_stab_bound` (GMR08 Lemma 3.4) restated for functions on
`Fin L → Fin (n + 1)`, with averages written as `(∑ z, F z) / Mn n L`. -/
theorem mist_fin {n L : ℕ} {σ c τ ε'' : ℝ}
    (h : ∀ (F : LongCodeRealFunc (n + 1) L), (∀ z, F z ∈ Set.Icc (0 : ℝ) 1) →
      Probability.avg F ≤ 1 / 2 →
      (∀ j, longCodeInfluence (longCodeNoise (q := n + 1) (Real.sqrt σ) F) j ≤ τ) →
      longCodeInner (q := n + 1) (longCodeNoise (q := n + 1) σ F) (longCodeNoise (q := n + 1) σ F)
        ≤ Probability.avg F ^ (1 + c) + ε'') :
    ∀ F : (Fin L → Fin (n + 1)) → ℝ, (∀ z, F z ∈ Set.Icc (0 : ℝ) 1) →
      (∑ z, F z) / (Mn n L : ℝ) ≤ 1 / 2 →
      (∀ j, infl (nz (Real.sqrt σ) F) j ≤ τ) →
      (∑ z, nz σ F z ^ 2) / (Mn n L : ℝ) ≤ ((∑ z, F z) / (Mn n L : ℝ)) ^ (1 + c) + ε'' := by
  intro F h01 havg hinf
  have avg_eq : ∀ f : LongCodeRealFunc (n + 1) L,
      Probability.avg f = (∑ x, f x) / (Mn n L : ℝ) := by
    intro f; unfold Probability.avg; rw [card_lcp]
  have e1 : Probability.avg (α := LongCodePoint (n + 1) L) F = (∑ z : Fin L → Fin (n + 1), F z) / (Mn n L : ℝ) :=
    avg_eq F
  have e2 : longCodeInner (q := n + 1) (longCodeNoise (q := n + 1) σ F)
      (longCodeNoise (q := n + 1) σ F)
        = (∑ z : Fin L → Fin (n + 1), nz σ F z * nz σ F z) / (Mn n L : ℝ) :=
    avg_eq (fun x => longCodeNoise (q := n + 1) σ F x * longCodeNoise (q := n + 1) σ F x)
  have e3 : (∑ z : Fin L → Fin (n + 1), nz σ F z ^ 2)
      = ∑ z : Fin L → Fin (n + 1), nz σ F z * nz σ F z :=
    Finset.sum_congr rfl fun z _ => sq _
  have hm := h F h01 ((le_of_eq e1).trans havg) hinf
  calc (∑ z, nz σ F z ^ 2) / (Mn n L : ℝ)
      = longCodeInner (q := n + 1) (longCodeNoise (q := n + 1) σ F)
          (longCodeNoise (q := n + 1) σ F) := by rw [e3]; exact e2.symm
    _ ≤ Probability.avg (α := LongCodePoint (n + 1) L) F ^ (1 + c) + ε'' := hm
    _ = ((∑ z, F z) / (Mn n L : ℝ)) ^ (1 + c) + ε'' := congrArg (fun x => x ^ (1 + c) + ε'') e1

/-! ## The soundness theorem -/

/-- A gadget has at least two vertices (it has an edge, and edges are not loops). -/
theorem gadget_two_le {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget m η t) : 2 ≤ m := by
  obtain ⟨p, hp⟩ : ∃ p, 0 < g.hw p := by
    by_contra h
    push_neg at h
    have : ∑ p, g.hw p ≤ 0 := Finset.sum_nonpos fun p _ => h p
    linarith [g.hw_total]
  obtain ⟨r, hr⟩ := g.acyclic
  have hne : p.1 ≠ p.2 := fun h => by have := hr p hp; rw [h] at this; exact lt_irrefl _ this
  by_contra hm
  push_neg at hm
  interval_cases m
  · exact p.1.elim0
  · exact hne (Subsingleton.elim _ _)

open Classical in
/-- **GMR08 soundness** (Lemma 5.4 of Bhangale–Khot): for every noise `ε ∈ (0,1]`, `η > 0` and
`ζ > 0` there is `t₀` such that for every `t ≥ t₀` and every gadget `g : GMRGadget m η t` some
`δ > 0` makes `(masGraph G g ε).masValue ≤ ½ + η + ζ` for every Unique Games instance `G` all of
whose labelings have value `≤ δ` (`Hardness.BhangaleKhot.MaxAcyclic.GMRSoundness`). -/
theorem gmrSoundness : GMRSoundness := by
  intro ε hε η hη ζ hζ
  have hε1 : (ε : ℝ) ≤ 1 := ε.2.2
  have hσ0 : 0 ≤ 1 - (ε : ℝ) := by linarith
  have hσ1 : 1 - (ε : ℝ) < 1 := by linarith
  obtain ⟨c, hc, hstab⟩ := noisy_stab_bound hσ0 hσ1
  set s : ℝ := (ζ / 2) ^ c⁻¹ with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max 4 (⌈2 / s⌉₊ + 1), fun t ht m g => ?_⟩
  have ht4 : 4 ≤ t := le_trans (le_max_left _ _) ht
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h2t : (2 / (t : ℝ)) ^ c ≤ ζ / 2 := by
    have hle : 2 / (t : ℝ) ≤ s := by
      have h1 : ((⌈2 / s⌉₊ + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_right _ _) ht
      have h2 : 2 / s ≤ ⌈2 / s⌉₊ := Nat.le_ceil _
      push_cast at h1
      rw [div_le_iff₀ htR]
      rw [div_le_iff₀ hs] at h2
      nlinarith
    calc (2 / (t : ℝ)) ^ c ≤ s ^ c := Real.rpow_le_rpow (by positivity) hle hc.le
      _ = ζ / 2 := Real.rpow_inv_rpow (by positivity) hc.ne'
  -- the gadget's alphabet `m = n + 1 ≥ 2`
  have hm2 := gadget_two_le g
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  -- the analytic parameters
  set ε'' : ℝ := ζ / (2 * t) with hε''
  obtain ⟨τ, hτ, hmist⟩ := hstab (n + 1) ε'' (by positivity)
  set a : ℝ := Real.sqrt (1 - (ε : ℝ)) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := UniqueGames.RichGames.sqrt_lt_one_of_lt_one hσ0 hσ1
  set N : ℕ := ⌈64 / τ⌉₊ + 1 with hN_def
  have hN0 : 0 < N := Nat.succ_pos _
  have hN : 64 / τ ≤ N := by
    rw [hN_def]; push_cast; linarith [Nat.le_ceil (64 / τ)]
  set KB : ℕ := ⌈((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2)))⌉₊ + 1 with hKB_def
  set KA : ℕ := ⌈4 * (KB : ℝ) / τ⌉₊ + 1 with hKA_def
  have hKB1 : (1 : ℝ) ≤ KB := by rw [hKB_def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2)))⌉₊]
  have hKA1 : (1 : ℝ) ≤ KA := by rw [hKA_def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈4 * (KB : ℝ) / τ⌉₊]
  set L₀ : ℕ := N + t with hL₀
  refine ⟨min (τ * ζ / (8 * KA * KB)) (1 / (2 * ((L₀ : ℝ) + 1))), lt_min (by positivity)
    (by positivity), ?_⟩
  intro A B Ed L G hval
  set δ := min (τ * ζ / (8 * KA * KB)) (1 / (2 * ((L₀ : ℝ) + 1)))
  have hδ1 : δ ≤ τ * ζ / (8 * KA * KB) := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * ((L₀ : ℝ) + 1)) := min_le_right _ _
  haveI : Nonempty (B × (Fin L → Fin (n + 1)) → ℕ) := ⟨fun _ => 0⟩
  refine ciSup_le fun O => ?_
  -- `L = 0`: symmetry
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [fwdMass_eq G g O ε]
    refine (wavg_le G _ fun e he => ?_).trans (by linarith)
    have hu := margL_pos_of_weight_pos G e.2 he
    exact Vloc_le_half_of_L0 g _ hL0 (wc_nonneg G _) (sum_wc G hu) ε _ O _
  -- `1 ≤ L < L₀`: excluded by `val ≥ 1/L`
  by_cases hsmall : L < L₀
  · exfalso
    obtain ⟨c0, hc0⟩ := exists_val_ge_inv G hLpos
    have h1 := (hval c0).trans hδ2
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
    have hLL : (L : ℝ) < L₀ := by exact_mod_cast hsmall
    have : 1 / (2 * ((L₀ : ℝ) + 1)) < 1 / (L : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hLR]; linarith
    linarith
  push_neg at hsmall
  -- the main case
  have hMn : L₀ ≤ Mn n L := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ (n + 1) ^ L := Nat.pow_le_pow_left (by omega) L
    simp only [Mn]; omega
  have hNM : N ≤ Mn n L := by omega
  have htM : t ≤ Mn n L := by omega
  set Bs : Finset B := G.game.edges.image G.game.right
  set O' := tieOrd Bs O
  have hO' : (masGraph G g ε).fwdMass O ≤ (masGraph G g ε).fwdMass O' :=
    fwdMass_mono_of _ O O' fun v w h => tieOrd_lt Bs O h
  refine hO'.trans ?_
  rw [fwdMass_eq G g O' ε]
  -- the lists
  set LB : B → Finset (Fin L) := fun b => Sdec O' a τ N b
  set mass : A → Fin L → ℝ := fun u k => ∑ e : G.game.edges, wc G u e *
    (if (G.perm e).symm k ∈ LB (G.game.right e) then 1 else 0)
  set LA : A → Finset (Fin L) := fun u => univ.filter fun k => τ / 4 ≤ mass u k
  have hLB : ∀ b, (LB b).card ≤ KB := by
    intro b
    have h := card_Sdec_le O' ha0 ha1 hτ N b
    have h2 : (((LB b).card : ℕ) : ℝ) ≤ ⌈((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2)))⌉₊ :=
      h.trans (Nat.le_ceil _)
    have : (LB b).card ≤ ⌈((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2)))⌉₊ := by exact_mod_cast h2
    omega
  have hLA : ∀ u, (LA u).card ≤ KA := by
    intro u
    have hsum : ∑ k, mass u k ≤ KB := by
      simp only [mass]
      rw [Finset.sum_comm]
      calc ∑ e : G.game.edges, ∑ k : Fin L, wc G u e *
            (if (G.perm e).symm k ∈ LB (G.game.right e) then (1 : ℝ) else 0)
          = ∑ e : G.game.edges, wc G u e * ((LB (G.game.right e)).card : ℝ) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Fintype.sum_equiv (G.perm e).symm _ (fun j => if j ∈ LB (G.game.right e) then (1 : ℝ) else 0)
              (fun _ => rfl), Finset.sum_boole]
            simp
        _ ≤ ∑ e : G.game.edges, wc G u e * (KB : ℝ) := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLB _) (wc_nonneg G u e)
        _ ≤ KB := by rw [← Finset.sum_mul]; nlinarith [sum_wc_le_one G u]
    have hc := card_filter_ge_le (mass u) (fun k => Finset.sum_nonneg fun e _ =>
      mul_nonneg (wc_nonneg G u e) (by split_ifs <;> norm_num)) (c := τ / 4) (by positivity)
    have : ((LA u).card : ℝ) ≤ 4 * KB / τ := by
      refine hc.trans ?_
      rw [div_le_div_iff₀ (by positivity) hτ]
      nlinarith
    have : ((LA u).card : ℝ) ≤ ⌈4 * (KB : ℝ) / τ⌉₊ := this.trans (Nat.le_ceil _)
    have : (LA u).card ≤ ⌈4 * (KB : ℝ) / τ⌉₊ := by exact_mod_cast this
    omega
  -- decodable left vertices
  set dec : A → Prop := fun u => (LA u).Nonempty
  -- the local bound at non-decodable vertices
  have hloc : ∀ e : G.game.edges, 0 < G.game.weight e →
      Vloc (wc G (G.game.left e)) (fun e : G.game.edges => G.game.right e) O' g
        (fun e : G.game.edges => G.perm e) ε
        ≤ 1 / 2 + η + ζ / 2 + (if dec (G.game.left e) then 1 else 0) := by
    intro e he
    set u := G.game.left e
    have hu := margL_pos_of_weight_pos G e.2 he
    by_cases hd : dec u
    · rw [if_pos hd]
      have := Vloc_le_one g (wc G u) (wc_nonneg G u) (sum_wc G hu) hε.le hε1
        (fun e : G.game.edges => G.game.right e) O' (fun e : G.game.edges => G.perm e)
      linarith
    · rw [if_neg hd]
      have hnd : ∀ k : Fin L, ∑ e' : G.game.edges, wc G u e' *
          (if (G.perm e').symm k ∈ Sdec O' (Real.sqrt (1 - (ε : ℝ))) τ N (G.game.right e')
            then 1 else 0) < τ / 4 := by
        intro k
        by_contra hk
        push_neg at hk
        exact hd ⟨k, by simp only [LA, mass, LB, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk⟩
      have hb := local_bound (wc G u) (fun e : G.game.edges => G.game.right e) O' g hε hε1 hc hτ
        (mist_fin (σ := 1 - (ε : ℝ)) (hmist L)) ht4 hN0 hN hNM htM (wc_nonneg G u) (sum_wc G hu)
        (fun e : G.game.edges => G.perm e)
        (fun e₁ e₂ z z' h => tieOrd_supp Bs O (Finset.mem_image_of_mem _ e₁.2)
          (Finset.mem_image_of_mem _ e₂.2) h)
        (fun b z z' h => tieOrd_fib Bs O b z z' h) hnd
      have : ((2 / t) ^ c + t * ε'') / 2 ≤ ζ / 2 := by
        have : (t : ℝ) * ε'' = ζ / 2 := by rw [hε'']; field_simp
        linarith
      linarith
  -- the mass of decodable vertices
  obtain ⟨md, hmd⟩ : ∃ md : ℝ,
      md = ∑ e : G.game.edges, G.game.weight e * (if dec (G.game.left e) then 1 else 0) := ⟨_, rfl⟩
  have hsplit : ∑ e : G.game.edges, G.game.weight e *
      Vloc (wc G (G.game.left e)) (fun e : G.game.edges => G.game.right e) O' g
        (fun e : G.game.edges => G.perm e) ε ≤ 1 / 2 + η + ζ / 2 + md := by
    have htot : ∑ e : G.game.edges, G.game.weight e = 1 := by
      rw [Finset.sum_coe_sort G.game.edges G.game.weight]; exact G.game.weight_total
    calc _ ≤ ∑ e : G.game.edges, G.game.weight e *
          (1 / 2 + η + ζ / 2 + (if dec (G.game.left e) then 1 else 0)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rcases (G.game.weight_nonneg e e.2).lt_or_eq with h | h
          · exact mul_le_mul_of_nonneg_left (hloc e h) h.le
          · rw [← h]; simp
      _ = 1 / 2 + η + ζ / 2 + md := by
          rw [hmd]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htot, one_mul]
  -- list-good mass dominates the decodable mass
  have hgood : τ / 4 * md ≤ listGoodMass G LA LB := by
    set I : G.game.edges → ℝ := fun e' =>
      if ∃ i ∈ LB (G.game.right e'), G.perm e' i ∈ LA (G.game.left e') then 1 else 0
    have hre : listGoodMass G LA LB = ∑ e : G.game.edges, G.game.weight e *
        ∑ e' : G.game.edges, wc G (G.game.left e) e' * I e' := by
      unfold listGoodMass
      rw [← Finset.sum_coe_sort G.game.edges]
      have h1 : ∀ e' : G.game.edges,
          (if ∃ i ∈ LB (G.game.right e'), G.perm e' i ∈ LA (G.game.left e')
            then G.game.weight e' else 0) = G.game.weight e' * I e' := by
        intro e'; simp only [I]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun e' _ => h1 e']
      calc ∑ e' : G.game.edges, G.game.weight e' * I e'
          = ∑ e' : G.game.edges, (∑ e : G.game.edges, G.game.weight e * wc G (G.game.left e) e')
              * I e' := Finset.sum_congr rfl fun e' _ => by rw [sum_w_wc]
        _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
    rw [hre, hmd, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (G.game.weight_nonneg e e.2)
    by_cases hd : dec (G.game.left e)
    · rw [if_pos hd, mul_one]
      obtain ⟨k, hk⟩ := hd
      have hk' : τ / 4 ≤ mass (G.game.left e) k := (Finset.mem_filter.1 hk).2
      refine hk'.trans (Finset.sum_le_sum fun e' _ => ?_)
      rcases (wc_nonneg G (G.game.left e) e').lt_or_eq with hw | hw
      · refine mul_le_mul_of_nonneg_left ?_ hw.le
        simp only [I]
        split_ifs with h1 h2 <;> norm_num
        apply h2
        have hl : G.game.left (e' : Ed) = G.game.left (e : Ed) := by
          by_contra hne
          unfold wc at hw
          rw [if_neg hne] at hw
          exact lt_irrefl _ hw
        refine ⟨(G.perm e').symm k, h1, ?_⟩
        rw [Equiv.apply_symm_apply, hl]
        exact hk
      · rw [← hw]; simp
    · rw [if_neg hd, mul_zero]
      exact Finset.sum_nonneg fun e' _ => mul_nonneg (wc_nonneg G _ e')
        (by simp only [I]; split_ifs <;> norm_num)
  -- decoding
  have hlg : listGoodMass G LA LB ≤ KA * KB * δ := by
    rcases (listGoodMass_nonneg G LA LB).lt_or_eq with hpos | hzero
    · obtain ⟨c0, hc0⟩ := exists_labeling_of_lists' G LA LB hLA hLB hpos
      have := (hc0.trans (hval c0))
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    · rw [← hzero]; positivity
  have hmd : md ≤ ζ / 2 := by
    have h1 : τ / 4 * md ≤ KA * KB * δ := hgood.trans hlg
    have h2 : (KA : ℝ) * KB * δ ≤ (KA : ℝ) * KB * (τ * ζ / (8 * KA * KB)) :=
      mul_le_mul_of_nonneg_left hδ1 (by positivity)
    have h3 : (KA : ℝ) * KB * (τ * ζ / (8 * KA * KB)) = τ / 4 * (ζ / 2) := by
      field_simp; ring
    have : τ / 4 * md ≤ τ / 4 * (ζ / 2) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  linarith

end Hardness.BhangaleKhot.GMR
