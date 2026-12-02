import Hardness.BhangaleKhot.AKS.IndependentSet

/-!
# Fractional density and regularity of the Austrin–Khot–Safra graph

Two abstract facts about `IndependentSet.aksGraph`, the weighted graph of the Austrin–Khot–Safra
(AKS) reduction, used by the sparsification step of Bhangale–Khot Theorem 1.3 (the
post-processing theorem of [AKS11], Austrin–Khot–Safra, Section 4):

* **Fractional density** (`fracDense_of_AKSSoundness`).  The soundness statement `AKSSoundness`
  speaks about *sets*; turning the vertex-weighted graph into an unweighted one (copies
  proportional to weights) needs the same bound for *fractional* sets `f : V → [0, 1]`:
  `Γ(Σ_v vw(v) f(v)) − ε ≤ Σ_{a,b} ew(a,b) f(a) f(b)`.  We derive it from `AKSSoundness`
  applied to the `K`-fold left blow-up `G^K` of the unique game (`blowUp`): `val(G^K) ≤ δ`
  whenever `val(G) ≤ δ`, and `aksGraph (G^K)` is the uniform `K`-fold blow-up of `aksGraph G`
  (vertex weights `/K`, edge weights `/K²`), on which a fractional set is approximated by a set
  of copies with error `3/K`.  No convexity or monotonicity of `Γ` is used.  ([AKS11] argues by
  independent rounding plus convexity of `Γ`, which does not account for the self-loops of the
  AKS graph; see `ERRATA.md` E118.  The blow-up argument is not affected by loops.)
* **Regularity** (`aksGraph_sum_ew_left/right`): both marginals of the edge distribution equal
  the vertex weight (the condition in the main theorem of [AKS11], Section 3, that "the weight
  of every vertex is proportional to the sum of weights of its incident edges").
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open BhangaleKhot.IndependentSet UniqueGames.DKKMS BhangaleKhot

/-! ## Fractional sets -/

section Frac

variable {V : Type*} [Fintype V]

/-- The weight `Σ_v vw(v) f(v)` of a fractional set `f`. -/
def fracWeight (H : WGraph V) (f : V → ℝ) : ℝ := ∑ v, H.vw v * f v

/-- The inner edge weight `Σ_{a,b} ew(a,b) f(a) f(b)` of a fractional set `f`. -/
def fracEdge (H : WGraph V) (f : V → ℝ) : ℝ := ∑ a, ∑ b, H.ew a b * f a * f b

/-- **Fractional density**: every fractional set `f : V → [0, 1]` has inner edge weight at least
`Γ(w(f)) − ε`. -/
def IsFracDense (H : WGraph V) (Γ : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → Γ (fracWeight H f) - ε ≤ fracEdge H f

theorem fracWeight_nonneg (H : WGraph V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    0 ≤ fracWeight H f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (H.vw_nonneg v) (hf v).1

theorem fracWeight_le_one (H : WGraph V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    fracWeight H f ≤ 1 := by
  rw [← H.vw_total]
  exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (H.vw_nonneg v) (hf v).2

/-- Number of `j : Fin K` with `j < n`, for `n ≤ K`. -/
theorem card_fin_lt {K n : ℕ} (hn : n ≤ K) :
    (Finset.univ.filter fun j : Fin K => (j : ℕ) < n).card = n := by
  have : (Finset.univ.filter fun j : Fin K => (j : ℕ) < n) =
      (Finset.range n).attachFin (fun m hm => by simp at hm; omega) := by
    ext j; simp
  rw [this, Finset.card_attachFin, Finset.card_range]

/-- **One blow-up step.**  Let `H'` be a uniform `K`-fold blow-up of `H` (along `e`), dense at
`β = w(f)` with threshold `γ`.  Then `γ ≤ fracEdge H f + 3/K`. -/
theorem le_fracEdge_add_of_blowup {W : Type*} [Fintype W] (H : WGraph V) (H' : WGraph W)
    {K : ℕ} (hK : 0 < K) (e : W ≃ V × Fin K)
    (hvw : ∀ w, H'.vw w = H.vw (e w).1 / K)
    (hew : ∀ w w', H'.ew w w' = H.ew (e w).1 (e w').1 / (K : ℝ) ^ 2)
    {f : V → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) {γ : ℝ}
    (hd : H'.IsDense (fracWeight H f) γ) :
    γ ≤ fracEdge H f + 3 / K := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set n : V → ℕ := fun v => ⌈f v * K⌉₊ with hn
  have hnK : ∀ v, n v ≤ K := fun v => by
    simp only [hn]
    rw [Nat.ceil_le]
    have := (hf v).2
    nlinarith
  have hnlo : ∀ v, f v ≤ (n v : ℝ) / K := fun v => by
    rw [le_div_iff₀ hKr]; exact Nat.le_ceil _
  have hnhi : ∀ v, (n v : ℝ) / K ≤ f v + 1 / K := fun v => by
    rw [div_le_iff₀ hKr, add_mul, one_div, inv_mul_cancel₀ hKr.ne']
    have h := Nat.ceil_lt_add_one (mul_nonneg (hf v).1 hKr.le)
    simp only [hn]; linarith
  set S : Finset W := Finset.univ.filter fun w => ((e w).2 : ℕ) < n (e w).1 with hS
  -- indicator sums along the copies
  have hcount : ∀ v, ∑ j : Fin K, (if (j : ℕ) < n v then (1 : ℝ) else 0) = n v := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, card_fin_lt (hnK v)]
    simp
  have hvS : H'.vertexWeight S = ∑ v, H.vw v * ((n v : ℝ) / K) := by
    unfold WGraph.vertexWeight
    rw [hS, Finset.sum_filter]
    simp_rw [hvw]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.apply_symm_apply]
    rw [show (n v : ℝ) / K = (∑ j : Fin K, (if (j : ℕ) < n v then (1 : ℝ) else 0)) / K by
      rw [hcount], Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  set F : V × Fin K → V × Fin K → ℝ := fun p q =>
    if (p.2 : ℕ) < n p.1 then (if (q.2 : ℕ) < n q.1 then H.ew p.1 q.1 / (K : ℝ) ^ 2 else 0)
    else 0 with hFdef
  have heS : H'.edgeWeightWithin S
      = ∑ a, ∑ b, H.ew a b * ((n a : ℝ) / K) * ((n b : ℝ) / K) := by
    calc H'.edgeWeightWithin S = ∑ w, ∑ w', F (e w) (e w') := by
          unfold WGraph.edgeWeightWithin
          rw [hS, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_filter]
          split_ifs with h
          · refine Finset.sum_congr rfl fun w' _ => ?_
            simp only [hFdef, h, ite_true, hew]
          · simp [hFdef, h]
      _ = ∑ p, ∑ q, F p q :=
          Fintype.sum_equiv e _ _ (fun w => Fintype.sum_equiv e _ _ (fun _ => rfl))
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_assoc, ← hcount a, ← hcount b, Finset.sum_div, Finset.sum_div,
            Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hFdef]
          split_ifs <;> ring
  have hβ : fracWeight H f ≤ H'.vertexWeight S := by
    rw [hvS]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hnlo v) (H.vw_nonneg v)
  have h1 := hd S hβ
  rw [heS] at h1
  -- bound the copy-count edge mass
  have hsum : ∑ a, ∑ b, H.ew a b * ((n a : ℝ) / K) * ((n b : ℝ) / K)
      ≤ ∑ a, ∑ b, H.ew a b * (f a * f b + 3 / K) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (H.ew_nonneg a b)
    have ha := hnhi a; have hb := hnhi b
    have ha0 : 0 ≤ (n a : ℝ) / K := by positivity
    have hb0 : 0 ≤ (n b : ℝ) / K := by positivity
    have hfa := hf a; have hfb := hf b
    have hK1 : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hKr]; exact_mod_cast hK
    have hK0 : 0 ≤ 1 / (K : ℝ) := by positivity
    calc (n a : ℝ) / K * ((n b : ℝ) / K) ≤ (f a + 1 / K) * (f b + 1 / K) :=
          mul_le_mul ha hb hb0 (by linarith)
      _ = f a * f b + (f a + f b + 1 / K) * (1 / K) := by ring
      _ ≤ f a * f b + 3 * (1 / K) := by nlinarith
      _ = f a * f b + 3 / K := by ring
  have hsplit : ∑ a, ∑ b, H.ew a b * (f a * f b + 3 / K) = fracEdge H f + 3 / K := by
    unfold fracEdge
    have hx : ∀ a b, H.ew a b * (f a * f b + 3 / K) = H.ew a b * f a * f b + H.ew a b * (3 / K) :=
      fun a b => by ring
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.sum_mul, H.ew_total, one_mul]
  linarith

/-- **Passing to the limit `K → ∞`**: if `Γ(w(f)) − ε ≤ fracEdge H f + 3/K` for every fractional
set `f` and every `K > 0`, then `H` is fractionally `(Γ, ε)`-dense. -/
theorem isFracDense_of_blowups (H : WGraph V) (Γ : ℝ → ℝ) (ε : ℝ)
    (h : ∀ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → ∀ K : ℕ, 0 < K →
      Γ (fracWeight H f) - ε ≤ fracEdge H f + 3 / K) :
    IsFracDense H Γ ε := by
  intro f hf
  by_contra hlt
  push Not at hlt
  set g := Γ (fracWeight H f) - ε - fracEdge H f with hg
  have hgpos : 0 < g := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / g)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK' : 0 < K := by exact_mod_cast hKpos
  have h1 := h f hf K hK'
  have h2 : 3 / (K : ℝ) < g := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hgpos] at hK
    linarith
  linarith

end Frac

/-! ## The `K`-fold left blow-up of a unique game -/

section BlowUp

variable {A B Ed : Type} {L : ℕ}

/-- The underlying weighted game of the `K`-fold left blow-up. -/
def blowUpGame (G : UGInstance A B Ed L) (K : ℕ) (hK : 0 < K) :
    UniqueGames.DKKMS.WeightedGame (A × Fin K) B (Ed × Fin K) (fun _ => Fin L) (fun _ => Fin L) where
  edges := G.game.edges ×ˢ Finset.univ
  weight ek := G.game.weight ek.1 / K
  left ek := (G.game.left ek.1, ek.2)
  right ek := G.game.right ek.1
  accepts ek σ σ' := G.game.accepts ek.1 σ σ'
  weight_nonneg ek h :=
    div_nonneg (G.game.weight_nonneg _ (Finset.mem_product.1 h).1) (Nat.cast_nonneg _)
  weight_total := by
    have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← G.game.weight_total]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp

/-- **The `K`-fold left blow-up `G^K`**: left vertices `A × Fin K`, edges `Ed × Fin K`, the
edge `(e, k)` joins `(left e, k)` to `right e` with weight `w(e)/K` and permutation `π_e`. -/
def blowUp (G : UGInstance A B Ed L) (K : ℕ) (hK : 0 < K) :
    UGInstance (A × Fin K) B (Ed × Fin K) L where
  game := blowUpGame G K hK
  perm ek := G.perm ek.1
  accepts_iff ek σ σ' := G.accepts_iff ek.1 σ σ'

variable (G : UGInstance A B Ed L) {K : ℕ} (hK : 0 < K)

/-- The `k`-th slice of a labeling of `G^K`. -/
def sliceLabeling (c : (blowUp G K hK).Labeling) (k : Fin K) : G.Labeling :=
  ⟨fun v => c.labelA (v, k), c.labelB⟩

theorem blowUp_val (c : (blowUp G K hK).Labeling) :
    (blowUp G K hK).val c = ∑ k : Fin K, G.val (sliceLabeling G hK c k) / K := by
  classical
  simp only [UGInstance.val, UniqueGames.DKKMS.WeightedGame.value, UniqueGames.DKKMS.wexp]
  show ∑ ek ∈ G.game.edges ×ˢ Finset.univ, G.game.weight ek.1 / K * _ = _
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [div_mul_eq_mul_div]
  rfl

/-- **`val(G^K) ≤ δ` whenever `val(G) ≤ δ`.** -/
theorem blowUp_val_le {δ : ℝ} (hval : ∀ c : G.Labeling, G.val c ≤ δ)
    (c : (blowUp G K hK).Labeling) : (blowUp G K hK).val c ≤ δ := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [blowUp_val]
  calc ∑ k : Fin K, G.val (sliceLabeling G hK c k) / K ≤ ∑ _k : Fin K, δ / K :=
        Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (hval _) hKr.le
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem leftMass_blowUp (v : A) (k : Fin K) :
    leftMass (blowUp G K hK).game (v, k) = leftMass G.game v / K := by
  classical
  unfold leftMass
  show ∑ ek ∈ G.game.edges ×ˢ Finset.univ,
      @ite ℝ (((G.game.left ek.1, ek.2) : A × Fin K) = (v, k)) (Classical.propDecidable _)
        (G.game.weight ek.1 / K) 0 = _
  rw [Finset.sum_product, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

theorem rightMass_blowUp (b : B) :
    rightMass (blowUp G K hK).game b = rightMass G.game b := by
  classical
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold rightMass
  show ∑ ek ∈ G.game.edges ×ˢ Finset.univ,
      (if G.game.right ek.1 = b then G.game.weight ek.1 / K else 0) = _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · field_simp
  · simp

theorem condWeight_blowUp (e₁ e₂ : Ed) (j₁ j₂ : Fin K) :
    condWeight (blowUp G K hK) (e₁, j₁) (e₂, j₂) = condWeight G e₁ e₂ / (K : ℝ) ^ 2 := by
  classical
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold condWeight
  show (if G.game.right e₁ = G.game.right e₂ then
      G.game.weight e₁ / K * (G.game.weight e₂ / K) /
        rightMass (blowUp G K hK).game (G.game.right e₁) else 0) = _
  rw [rightMass_blowUp]
  split_ifs
  · field_simp
  · simp

theorem edgeEnds_blowUp_eq_iff (e₁ e₂ : Ed) (j₁ j₂ : Fin K) (z : Fin L → Bool × Bool)
    (v v' : A) (k k' : Fin K) (x y : Fin L → Bool) :
    edgeEnds (blowUp G K hK) (e₁, j₁) (e₂, j₂) z = (((v, k), x), ((v', k'), y)) ↔
      (j₁ = k ∧ j₂ = k') ∧ edgeEnds G e₁ e₂ z = ((v, x), (v', y)) := by
  simp only [edgeEnds, pull, Prod.mk.injEq]
  show ((((G.game.left e₁, j₁) : A × Fin K) = (v, k) ∧
      (fun j => (z ((G.perm e₁).symm j)).1) = x) ∧
      (((G.game.left e₂, j₂) : A × Fin K) = (v', k') ∧
      (fun j => (z ((G.perm e₂).symm j)).2) = y)) ↔ _
  simp only [Prod.mk.injEq]
  tauto

theorem aksEdgeWeight_blowUp (p : ℝ) (v v' : A) (k k' : Fin K) (x y : Fin L → Bool) :
    aksEdgeWeight (blowUp G K hK) p (((v, k), x), ((v', k'), y))
      = aksEdgeWeight G p ((v, x), (v', y)) / (K : ℝ) ^ 2 := by
  classical
  unfold aksEdgeWeight
  show ∑ ek₁ ∈ G.game.edges ×ˢ Finset.univ, ∑ ek₂ ∈ G.game.edges ×ˢ Finset.univ, _ = _
  simp only [Finset.sum_product]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  simp only [edgeEnds_blowUp_eq_iff, condWeight_blowUp, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- Reordering the vertices of `aksGraph (G^K)` as `(vertex of aksGraph G, copy)`. -/
def blowUpVertexEquiv :
    ((A × Fin K) × (Fin L → Bool)) ≃ (A × (Fin L → Bool)) × Fin K where
  toFun w := ((w.1.1, w.2), w.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

end BlowUp

/-! ## Fractional density from `AKSSoundness` -/

/-- **Fractional AKS soundness.**  The set-density statement `AKSSoundness` implies the same bound
for fractional sets `f : V → [0, 1]`: with the `δ > 0` of `AKSSoundness`, the AKS graph of every
unique game with `val ≤ δ` is fractionally `(Γ_p, ε)`-dense. -/
theorem fracDense_of_AKSSoundness {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {ε : ℝ}
    (hs : AKSSoundness p h0 h1 ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c : G.Labeling, G.val c ≤ δ) → IsFracDense (aksGraph G h0 h1) (aksGamma p) ε := by
  obtain ⟨δ, hδ, hsd⟩ := hs
  refine ⟨δ, hδ, fun A B Ed _ L G hval => ?_⟩
  refine isFracDense_of_blowups _ _ _ fun f hf K hK => ?_
  have hd := hsd (A × Fin K) B (Ed × Fin K) L (blowUp G K hK) (blowUp_val_le G hK hval)
    (fracWeight (aksGraph G h0 h1) f) (fracWeight_nonneg _ hf) (fracWeight_le_one _ hf)
  refine le_fracEdge_add_of_blowup (aksGraph G h0 h1) (aksGraph (blowUp G K hK) h0 h1) hK
    blowUpVertexEquiv (fun w => ?_) (fun w w' => ?_) hf hd
  · show leftMass (blowUp G K hK).game w.1 * muP p w.2 = leftMass G.game w.1.1 * muP p w.2 / K
    rw [leftMass_blowUp]; ring
  · exact aksEdgeWeight_blowUp G hK p w.1.1 w'.1.1 w.1.2 w'.1.2 w.2 w'.2

/-! ## Regularity: both marginals of the AKS edge distribution are the vertex weight -/

section Regularity

/-- Marginalizing the first coordinates of an i.i.d. pair product. -/
theorem sum_pairProd_fst {L : ℕ} (ν : Bool × Bool → ℝ) (g : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, (∏ i, ν (z i)) * g (fun i => (z i).1)
      = ∑ x : Fin L → Bool, (∏ i, ∑ s, ν (x i, s)) * g x := by
  classical
  rw [← (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i s => ν (x i, s))
  rw [Fintype.piFinset_univ] at h
  rw [h, Finset.sum_mul]
  rfl

/-- Marginalizing the second coordinates of an i.i.d. pair product. -/
theorem sum_pairProd_snd {L : ℕ} (ν : Bool × Bool → ℝ) (g : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, (∏ i, ν (z i)) * g (fun i => (z i).2)
      = ∑ y : Fin L → Bool, (∏ i, ∑ t, ν (t, y i)) * g y := by
  classical
  rw [← (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i t => ν (t, y i))
  rw [Fintype.piFinset_univ] at h
  rw [h, Finset.sum_mul]
  rfl

theorem sum_pairWeight_fst (p : ℝ) (b : Bool) : ∑ s, pairWeight p (b, s) = bitWeight p b := by
  cases b <;> simp [pairWeight, bitWeight] <;> ring

theorem sum_pairWeight_snd (p : ℝ) (b : Bool) : ∑ t, pairWeight p (t, b) = bitWeight p b := by
  cases b <;> simp [pairWeight, bitWeight] <;> ring

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- `μ_p` is invariant under permuting coordinates. -/
theorem muP_comp_perm (p : ℝ) (σ : Equiv.Perm (Fin L)) (x : Fin L → Bool) :
    muP p (fun i => x (σ i)) = muP p x :=
  Equiv.prod_comp σ (fun i => bitWeight p (x i))

open Classical in
/-- The `μ_p`-mass of the strings pulled back to a given vertex along `e`. -/
theorem sum_muP_pull (p : ℝ) (e : Ed) (a : A × (Fin L → Bool)) :
    ∑ x : Fin L → Bool, muP p x * (if pull G e x = a then (1 : ℝ) else 0)
      = if G.game.left e = a.1 then muP p a.2 else 0 := by
  classical
  have hiff : ∀ x : Fin L → Bool, pull G e x = a ↔
      G.game.left e = a.1 ∧ x = fun i => a.2 (G.perm e i) := by
    intro x
    obtain ⟨v, y⟩ := a
    simp only [pull, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, funext fun i => ?_⟩
      rw [← h2]; simp
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, funext fun j => by simp⟩
  simp_rw [hiff, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs
  · exact muP_comp_perm p (G.perm e) a.2
  · rfl

open Classical in
/-- The `zWeight`-mass of the first endpoint landing at `a`. -/
theorem sum_zWeight_fst (p : ℝ) (e : Ed) (a : A × (Fin L → Bool)) :
    ∑ z : Fin L → Bool × Bool,
        (if pull G e (fun i => (z i).1) = a then zWeight p z else 0)
      = if G.game.left e = a.1 then muP p a.2 else 0 := by
  rw [← sum_muP_pull G p e a]
  have := sum_pairProd_fst (L := L) (pairWeight p)
    (fun x => if pull G e x = a then (1 : ℝ) else 0)
  simp only [sum_pairWeight_fst] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [zWeight]

open Classical in
/-- The `zWeight`-mass of the second endpoint landing at `b`. -/
theorem sum_zWeight_snd (p : ℝ) (e : Ed) (b : A × (Fin L → Bool)) :
    ∑ z : Fin L → Bool × Bool,
        (if pull G e (fun i => (z i).2) = b then zWeight p z else 0)
      = if G.game.left e = b.1 then muP p b.2 else 0 := by
  rw [← sum_muP_pull G p e b]
  have := sum_pairProd_snd (L := L) (pairWeight p)
    (fun x => if pull G e x = b then (1 : ℝ) else 0)
  simp only [sum_pairWeight_snd] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [zWeight]

theorem condWeight_comm (e₁ e₂ : Ed) : condWeight G e₁ e₂ = condWeight G e₂ e₁ := by
  classical
  unfold condWeight
  by_cases h : G.game.right e₁ = G.game.right e₂
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

theorem sum_condWeight_left (e₂ : Ed) (h₂ : e₂ ∈ G.game.edges) :
    ∑ e₁ ∈ G.game.edges, condWeight G e₁ e₂ = G.game.weight e₂ := by
  simp_rw [condWeight_comm G _ e₂]
  exact sum_condWeight_right G e₂ h₂

open Classical in
theorem leftMass_eq_sum (a : A) :
    leftMass G.game a = ∑ e ∈ G.game.edges, G.game.weight e * (if G.game.left e = a then 1 else 0) := by
  classical
  unfold leftMass
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

variable [Fintype A] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)

/-- **Left regularity**: the first marginal of the AKS edge distribution is the vertex weight. -/
theorem aksGraph_sum_ew_left (a : A × (Fin L → Bool)) :
    ∑ b, (aksGraph G h0 h1).ew a b = (aksGraph G h0 h1).vw a := by
  classical
  show ∑ b, aksEdgeWeight G p (a, b) = leftMass G.game a.1 * muP p a.2
  unfold aksEdgeWeight
  calc ∑ b, ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
        (if edgeEnds G e₁ e₂ z = (a, b) then condWeight G e₁ e₂ * zWeight p z else 0)
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
          ∑ b, (if edgeEnds G e₁ e₂ z = (a, b) then condWeight G e₁ e₂ * zWeight p z else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e₁ ∈ G.game.edges, (∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂) *
          ∑ z : Fin L → Bool × Bool,
            (if pull G e₁ (fun i => (z i).1) = a then zWeight p z else 0) := by
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [edgeEnds, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        split_ifs <;> simp
    _ = ∑ e₁ ∈ G.game.edges, G.game.weight e₁ * (if G.game.left e₁ = a.1 then 1 else 0) *
          muP p a.2 := by
        refine Finset.sum_congr rfl fun e₁ h₁ => ?_
        rw [sum_condWeight_right G e₁ h₁, sum_zWeight_fst]
        split_ifs <;> simp
    _ = leftMass G.game a.1 * muP p a.2 := by
        rw [← Finset.sum_mul, leftMass_eq_sum]

/-- **Right regularity**: the second marginal of the AKS edge distribution is the vertex
weight. -/
theorem aksGraph_sum_ew_right (b : A × (Fin L → Bool)) :
    ∑ a, (aksGraph G h0 h1).ew a b = (aksGraph G h0 h1).vw b := by
  classical
  show ∑ a, aksEdgeWeight G p (a, b) = leftMass G.game b.1 * muP p b.2
  unfold aksEdgeWeight
  calc ∑ a, ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
        (if edgeEnds G e₁ e₂ z = (a, b) then condWeight G e₁ e₂ * zWeight p z else 0)
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
          ∑ a, (if edgeEnds G e₁ e₂ z = (a, b) then condWeight G e₁ e₂ * zWeight p z else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, condWeight G e₁ e₂ *
          ∑ z : Fin L → Bool × Bool,
            (if pull G e₂ (fun i => (z i).2) = b then zWeight p z else 0) := by
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [edgeEnds, Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        split_ifs <;> simp
    _ = ∑ e₂ ∈ G.game.edges, (∑ e₁ ∈ G.game.edges, condWeight G e₁ e₂) *
          ∑ z : Fin L → Bool × Bool,
            (if pull G e₂ (fun i => (z i).2) = b then zWeight p z else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ e₂ ∈ G.game.edges, G.game.weight e₂ * (if G.game.left e₂ = b.1 then 1 else 0) *
          muP p b.2 := by
        refine Finset.sum_congr rfl fun e₂ h₂ => ?_
        rw [sum_condWeight_left G e₂ h₂, sum_zWeight_snd]
        split_ifs <;> simp
    _ = leftMass G.game b.1 * muP p b.2 := by
        rw [← Finset.sum_mul, leftMass_eq_sum]

end Regularity

end Hardness.BhangaleKhot.Sparsify
