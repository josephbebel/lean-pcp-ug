import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# Bhangale–Khot §3.4: the split game `UG_fol`

Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half* (ToC v018a005), §3.4
"Reduction to Unique Games".  The `2`-to-`1` folded game `G_fol`
(`UniqueGames.DKKMS.ThreeLin.foldedGame`) is turned into a Unique Game by splitting every class
`𝒞` into the copies

```
𝒞_{x,b},   x ∈ R_𝒞 \ {0},  b ∈ {0,1}
```

(`SplitVertex`).  A label of `𝒞_{x,b}` is a linear function `σ : R_𝒞 → F₂` with `σ(x) = b`
(`SplitLabel`).

**Edges.**  Pick a folded edge `((U,L),(V,L'))` (a `GoodEdge`), then `y ∈ (L + H_U) \ (L' + H_U)`
and `b ∈ {0,1}` uniformly and independently.  The paper's `x` is the nonzero vector of
`span{y, H_U} ∩ R_𝒞`; here `SplitGeom.xOf y` is the `R`-component of `y` in the direct sum
`R ⊕ H_U = L + H_U`, which is that vector (`SplitGeom.span_sup_inf_eq` proves
`span{y, H_U} ∩ R = span{xOf y}`).  The edge index is `SplitEdge`, the weight is
`w_fol(x) / (2 · |Y_x|)`.

**Constraint.**  `(σ, σ')` is accepted when the witness projection of `σ` is `σ'`.

## Implementation notes: the witness projection instead of the aggregate

The paper's constraint quantifies over *every* `(U,L) ∈ 𝒞` adjacent to `(V,L')` with
`span{x, H_U} ∩ L' = 0`.  We use the projection at the edge's own witness `(U,L)`
(`UniqueGames.DKKMS.ThreeLin.FoldedEdge.projection`).  The aggregate folded constraint collapses
to this witness projection (`FoldedEdge.accepts_iff`, a consequence of the unfolding claim of
Dinur–Khot–Kindler–Minzer–Safra §4.2, `UniqueGames.DKKMS.ThreeLin.unfoldAt_agree`), and the split
constraint only adds the condition `σ(x) = b` to the label, so the two agree; using the witness
keeps the constraint a total function of the label, which is what `IsUniqueGame` needs.

## Main results

* `splitGame` — the weighted game, with `weight_total = 1` proved.
* `splitGame_isUniqueGame` — every constraint is a bijection (paper Claim 3.4).  The two
  projection preimages of `σ'` (`FoldedEdge.card_projection`) differ at `x`, because `x` together
  with `L'` and `H_U` spans `R ⊔ H_U` (`SplitGeom.span_sup_eq`).

The game assumes `1 ≤ ℓ`: at `ℓ = 0` the set `Y_x` is empty.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin Module

open scoped BigOperators
open Boolean Grassmann

/-! ## Bits as elements of `F₂` -/

/-- The bit `b` as an element of `F₂`. -/
def bitF2 : Bool → F2
  | false => 0
  | true => 1

theorem bitF2_injective : Function.Injective bitF2 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitF2_surjective : Function.Surjective bitF2 := by
  intro t
  fin_cases t
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-! ## Generic linear algebra -/

section Generic

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- Dimension of a sum of two subspaces meeting trivially. -/
theorem finrank_sup_eq_add_of_inf_eq_bot [Module.Finite F2 V] {A B : Submodule F2 V}
    (h : A ⊓ B = ⊥) : finrank F2 ↥(A ⊔ B) = finrank F2 A + finrank F2 B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rwa [h, finrank_bot, add_zero] at this

/-- A local function on a line `span{v}` is determined by its value at `v`. -/
theorem localFun_ext_span_singleton {v : V} {f g : LocalFun (F2 ∙ v)}
    (h : f ⟨v, Submodule.mem_span_singleton_self v⟩ = g ⟨v, Submodule.mem_span_singleton_self v⟩) :
    f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, hz⟩ := z
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hz' : (⟨c • v, hz⟩ : F2 ∙ v) = c • ⟨v, Submodule.mem_span_singleton_self v⟩ := rfl
  rw [hz', map_smul, map_smul, h]

end Generic

/-! ## The geometry of one edge -/

/-- The linear-algebra data of one folded edge: the class representative `R`, the equation
space `H = H_U`, the witness subspace `L` and the right subspace `L' ≤ L`, with
`R ∩ H = 0`, `L + H = R + H` (the class-representative lemma of Bhangale–Khot §3.3, Lemma 3.2 of
Dinur–Khot–Kindler–Minzer–Safra) and `L ∩ H = 0`. -/
structure SplitGeom (V : Type*) [AddCommGroup V] [Module F2 V] where
  /-- The class representative `R_𝒞`. -/
  R : Submodule F2 V
  /-- The equation space `H_U`. -/
  H : Submodule F2 V
  /-- The witness subspace `L`. -/
  L : Submodule F2 V
  /-- The right endpoint's subspace `L'`. -/
  L' : Submodule F2 V
  R_inf : R ⊓ H = ⊥
  sup_eq : L ⊔ H = R ⊔ H
  L_inf : L ⊓ H = ⊥
  nested : L' ≤ L

namespace SplitGeom

variable {V : Type*} [AddCommGroup V] [Module F2 V] (G : SplitGeom V)

theorem L'_inf : G.L' ⊓ G.H = ⊥ :=
  le_bot_iff.1 (G.L_inf ▸ inf_le_inf_right _ G.nested)

theorem L'_le_sup : G.L' ≤ G.R ⊔ G.H :=
  G.nested.trans (le_sup_left.trans G.sup_eq.le)

theorem L'_sup_le : G.L' ⊔ G.H ≤ G.R ⊔ G.H :=
  sup_le G.L'_le_sup le_sup_right

theorem R_le_sup : G.R ≤ G.L ⊔ G.H :=
  le_sup_left.trans G.sup_eq.ge

/-! ### The vector `x` attached to `y` -/

/-- **The paper's `x`.**  For `y ∈ R ⊕ H`, the `R`-component of `y`; it is the nonzero vector of
`span{y, H_U} ∩ R_𝒞` (`SplitGeom.span_sup_inf_eq`).  Outside `R ⊔ H` it is defined as `0`. -/
def xOf (y : V) : V := by
  classical
  exact if hy : y ∈ G.R ⊔ G.H then Classical.choose (Submodule.mem_sup.1 hy) else 0

theorem xOf_mem (y : V) : G.xOf y ∈ G.R := by
  unfold xOf
  split_ifs with hy
  · exact (Classical.choose_spec (Submodule.mem_sup.1 hy)).1
  · exact G.R.zero_mem

theorem sub_xOf_mem {y : V} (hy : y ∈ G.R ⊔ G.H) : y - G.xOf y ∈ G.H := by
  unfold xOf
  simp only [hy, ↓reduceDIte]
  obtain ⟨_, z, hz, hrz⟩ := Classical.choose_spec (Submodule.mem_sup.1 hy)
  rw [← eq_sub_of_add_eq' hrz]
  exact hz

/-- **Characterization of `xOf`**: it is the unique `r ∈ R` with `y - r ∈ H`. -/
theorem xOf_eq {y r : V} (hr : r ∈ G.R) (hyr : y - r ∈ G.H) : G.xOf y = r := by
  have hy : y ∈ G.R ⊔ G.H := by
    have : y = r + (y - r) := by abel
    rw [this]
    exact Submodule.add_mem_sup hr hyr
  have h1 := G.sub_xOf_mem hy
  have hmem : G.xOf y - r ∈ G.R ⊓ G.H := by
    refine Submodule.mem_inf.2 ⟨G.R.sub_mem (G.xOf_mem y) hr, ?_⟩
    have : G.xOf y - r = (y - r) - (y - G.xOf y) := by abel
    rw [this]
    exact G.H.sub_mem hyr h1
  rw [G.R_inf, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-! ### The set `Y = (L + H) \ (L' + H)` -/

open Grassmann Boolean
open Classical in
/-- `Y = (L + H_U) \ (L' + H_U)`, the set the second edge coordinate is drawn from. -/
def Y [Fintype V] : Finset V :=
  Finset.univ.filter fun y => y ∈ G.L ⊔ G.H ∧ y ∉ G.L' ⊔ G.H

theorem mem_Y [Fintype V] {y : V} : y ∈ G.Y ↔ y ∈ G.L ⊔ G.H ∧ y ∉ G.L' ⊔ G.H := by
  unfold Y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **`x ∉ H_U + L'`** (first half of paper Claim 3.3). -/
theorem xOf_not_mem [Fintype V] {y : V} (hy : y ∈ G.Y) : G.xOf y ∉ G.L' ⊔ G.H := by
  obtain ⟨hyL, hyL'⟩ := G.mem_Y.1 hy
  have hyRH : y ∈ G.R ⊔ G.H := G.sup_eq ▸ hyL
  intro hx
  apply hyL'
  have : y = (y - G.xOf y) + G.xOf y := by abel
  rw [this]
  exact (G.L' ⊔ G.H).add_mem (Submodule.mem_sup_right (G.sub_xOf_mem hyRH)) hx

theorem xOf_ne_zero [Fintype V] {y : V} (hy : y ∈ G.Y) : G.xOf y ≠ 0 := fun h =>
  G.xOf_not_mem hy (h ▸ (G.L' ⊔ G.H).zero_mem)

/-- `Y` is nonempty when `L'` has codimension one in `L`. -/
theorem Y_nonempty [Fintype V] [Module.Finite F2 V]
    (hcodim : finrank F2 G.L = finrank F2 G.L' + 1) : G.Y.Nonempty := by
  obtain ⟨v, hvL, hvL'⟩ := SetLike.exists_of_lt
    (Submodule.lt_of_le_of_finrank_lt_finrank G.nested (by omega))
  refine ⟨v, G.mem_Y.2 ⟨Submodule.mem_sup_left hvL, fun hv => hvL' ?_⟩⟩
  obtain ⟨l, hl, h, hh, rfl⟩ := Submodule.mem_sup.1 hv
  have hhL : h ∈ G.L := by
    have : h = (l + h) - l := by abel
    rw [this]
    exact G.L.sub_mem hvL (G.nested hl)
  have h0 : h = 0 := by
    have hmem : h ∈ G.L ⊓ G.H := Submodule.mem_inf.2 ⟨hhL, hh⟩
    rwa [G.L_inf, Submodule.mem_bot] at hmem
  rw [h0, add_zero]
  exact hl

/-! ### Paper Claim 3.4: `x`, `L'` and `H_U` span `R + H_U` -/

theorem span_sup_eq [Module.Finite F2 V] (hcodim : finrank F2 G.L = finrank F2 G.L' + 1)
    {v : V} (hvR : v ∈ G.R) (hv : v ∉ G.L' ⊔ G.H) :
    (F2 ∙ v) ⊔ (G.L' ⊔ G.H) = G.R ⊔ G.H := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ (G.L' ⊔ G.H).zero_mem)
  have hle : (F2 ∙ v) ⊔ (G.L' ⊔ G.H) ≤ G.R ⊔ G.H :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left hvR)) G.L'_sup_le
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdisj : (F2 ∙ v) ⊓ (G.L' ⊔ G.H) = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' (s := G.L' ⊔ G.H) hv0).2 hv).symm
  rw [finrank_sup_eq_add_of_inf_eq_bot hdisj, finrank_span_singleton hv0,
    finrank_sup_eq_add_of_inf_eq_bot G.L'_inf, ← G.sup_eq,
    finrank_sup_eq_add_of_inf_eq_bot G.L_inf, hcodim]
  ring

/-- **The uniqueness half of Claim 3.4.**  Two labels of `R` whose `(H, h)`-extensions agree on
`L'` and which agree at a vector `v ∈ R \ (L' + H)` are equal. -/
theorem eq_of_extend_agree [Module.Finite F2 V] (hcodim : finrank F2 G.L = finrank F2 G.L' + 1)
    {v : V} (hvR : v ∈ G.R) (hv : v ∉ G.L' ⊔ G.H) (σ₁ σ₂ : LocalFun G.R) (h : LocalFun G.H)
    (hL' : resLE G.L'_le_sup (extend G.R_inf σ₁ h) = resLE G.L'_le_sup (extend G.R_inf σ₂ h))
    (hval : σ₁ ⟨v, hvR⟩ = σ₂ ⟨v, hvR⟩) : σ₁ = σ₂ := by
  have hspan : G.R ⊔ G.H ≤ (F2 ∙ v) ⊔ (G.L' ⊔ G.H) := (G.span_sup_eq hcodim hvR hv).ge
  have hP : (F2 ∙ v) ≤ G.R ⊔ G.H :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left hvR)
  have hQ : resLE G.L'_sup_le (extend G.R_inf σ₁ h) = resLE G.L'_sup_le (extend G.R_inf σ₂ h) := by
    refine eq_of_resLE_eq_of_sup_le (le_sup_left : G.L' ≤ G.L' ⊔ G.H) le_sup_right le_rfl ?_ ?_
    · rw [resLE_trans, resLE_trans]
      exact hL'
    · rw [resLE_trans, resLE_trans]
      exact (extend_restrict_right G.R_inf σ₁ h).trans (extend_restrict_right G.R_inf σ₂ h).symm
  have hval' : ∀ σ : LocalFun G.R,
      extend G.R_inf σ h ⟨v, Submodule.mem_sup_left hvR⟩ = σ ⟨v, hvR⟩ := fun σ => by
    have := congrArg (fun f : LocalFun G.R => f ⟨v, hvR⟩) (extend_restrict_left G.R_inf σ h)
    exact this
  have hPeq : resLE hP (extend G.R_inf σ₁ h) = resLE hP (extend G.R_inf σ₂ h) := by
    apply localFun_ext_span_singleton
    simp only [resLE_apply]
    rw [hval', hval', hval]
  have hF := eq_of_resLE_eq_of_sup_le hP G.L'_sup_le hspan hPeq hQ
  rw [← extend_restrict_left G.R_inf σ₁ h, ← extend_restrict_left G.R_inf σ₂ h, hF]

end SplitGeom

/-! ## The geometry of a folded edge -/

section FoldedEdgeGeom

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ} {hthin : inst.PairwiseThin}

/-- The `SplitGeom` of a folded edge: `R = R_𝒞`, `H = H_U`, `L` the witness, `L'` the right
endpoint. -/
def edgeGeom (edge : FoldedEdge hthin k ell) : SplitGeom (Space ι) where
  R := edge.left.repSpace
  H := edge.witness.H
  L := edge.witness.L
  L' := edge.right.L
  R_inf := FoldedVertex.repSpace_inf edge.witness_mem
  sup_eq := FoldedVertex.sup_eq_of_mk_eq edge.witness_mem
  L_inf := edge.witness.L_inf
  nested := edge.nested

theorem edgeGeom_codim (edge : FoldedEdge hthin k ell) (hell1 : 1 ≤ ell) :
    finrank F2 (edgeGeom edge).L = finrank F2 (edgeGeom edge).L' + 1 := by
  change finrank F2 edge.witness.L = finrank F2 edge.right.L + 1
  rw [edge.witness.finrank_L, edge.right.finrank_L]
  omega

/-- The witness projection is the restriction to `L'` of the `(H_U, h_U)`-extension. -/
theorem projection_eq_resLE_extend (edge : FoldedEdge hthin k ell)
    (σ : LocalFun edge.left.repSpace) :
    edge.projection σ = resLE (edgeGeom edge).L'_le_sup
      (extend (edgeGeom edge).R_inf σ (inst.eqFun edge.witness.U)) := by
  rw [FoldedEdge.projection, FoldedVertex.unfold, unfoldAt, unfoldFull, resLE_trans]
  rfl

/-- **Paper Claim 3.4, counted.**  For `v ∈ R \ (L' + H_U)` and any bit value `t`, every right
label `σ'` has exactly one projection preimage `σ` with `σ(v) = t`. -/
theorem card_projection_bit [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    (edge : FoldedEdge hthin k ell) (hell1 : 1 ≤ ell)
    {v : edge.left.repSpace} (hv : (v : Space ι) ∉ edge.right.L ⊔ edge.witness.H) (t : F2)
    (σ' : LocalFun edge.right.L) :
    Nat.card {σ : {σ : LocalFun edge.left.repSpace // σ v = t} // edge.projection σ.1 = σ'}
      = 1 := by
  classical
  have hinj : ∀ σ₁ σ₂ : LocalFun edge.left.repSpace, edge.projection σ₁ = edge.projection σ₂ →
      σ₁ v = σ₂ v → σ₁ = σ₂ := by
    intro σ₁ σ₂ hp hv'
    rw [projection_eq_resLE_extend, projection_eq_resLE_extend] at hp
    exact (edgeGeom edge).eq_of_extend_agree (edgeGeom_codim edge hell1) v.2 hv σ₁ σ₂ _ hp hv'
  let f : {σ : LocalFun edge.left.repSpace // edge.projection σ = σ'} → F2 := fun s => s.1 v
  have hfinj : Function.Injective f := fun s₁ s₂ h =>
    Subtype.ext (hinj s₁.1 s₂.1 (s₁.2.trans s₂.2.symm) h)
  have hfbij : Function.Bijective f := hfinj.bijective_of_nat_card_le (by
    rw [FoldedEdge.card_projection edge hell1 σ', Nat.card_eq_fintype_card, ZMod.card])
  obtain ⟨s, hs⟩ := hfbij.2 t
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⟨s.1, hs⟩, s.2⟩, fun a => ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  exact hinj _ _ (a.2.trans s.2.symm) (a.1.2.trans hs.symm)

end FoldedEdgeGeom

/-! ## The split game -/

section Game

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}

/-- **The split left vertex set `Ã^split`**: copies `𝒞_{x,b}` with `x ∈ R_𝒞 \ {0}`,
`b ∈ {0,1}`. -/
def SplitVertex (hthin : inst.PairwiseThin) (k ell : ℕ) : Type _ :=
  Σ c : FoldedVertex hthin k ell, {v : c.repSpace // v ≠ 0} × Bool

/-- **Labels of `𝒞_{x,b}`**: linear functions `σ : R_𝒞 → F₂` with `σ(x) = b`. -/
def SplitLabel {hthin : inst.PairwiseThin} (s : SplitVertex hthin k ell) : Type _ :=
  {σ : LocalFun s.1.repSpace // σ s.2.1.1 = bitF2 s.2.2}

/-- The geometry of a good edge. -/
abbrev goodEdgeGeom (hthin : inst.PairwiseThin) (x : GoodEdge inst ell k) : SplitGeom (Space ι) :=
  edgeGeom (foldedEdgeOf hthin x.2)

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- **Edges of the split game**: a good folded edge `x`, a vector `y ∈ Y_x` and a bit `b`. -/
abbrev SplitEdge (hthin : inst.PairwiseThin) (ell k : ℕ) : Type _ :=
  Σ x : GoodEdge inst ell k, {y // y ∈ (goodEdgeGeom hthin x).Y} × Bool

/-- The left endpoint `𝒞_{x,b}` of a split edge. -/
def splitLeft {hthin : inst.PairwiseThin} (e : SplitEdge hthin ell k) : SplitVertex hthin k ell :=
  ⟨(foldedEdgeOf hthin e.1.2).left,
    ⟨⟨(goodEdgeGeom hthin e.1).xOf e.2.1.1, (goodEdgeGeom hthin e.1).xOf_mem _⟩,
      fun h => (goodEdgeGeom hthin e.1).xOf_ne_zero e.2.1.2 (congrArg Subtype.val h)⟩,
    e.2.2⟩

/-- The weight of a split edge: the folded weight of its good edge spread uniformly over
`Y_x × {0,1}`, i.e. `w_fol(x) / (2 · |Y_x|)`. -/
def splitWeight (hthin : inst.PairwiseThin) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (e : SplitEdge hthin ell k) : ℝ :=
  (foldedGame hthin β h0 h1 hne hell hlk).weight e.1 /
    (2 * ((goodEdgeGeom hthin e.1).Y.card : ℝ))

/-- **`UG_fol`** (paper §3.4) as a weighted game: left vertices `𝒞_{x,b}`, right vertices
`(V, L')`, edges `SplitEdge` with weight `splitWeight`, and `(σ, σ')` accepted when the witness
projection of `σ` is `σ'`. -/
def splitGame (hthin : inst.PairwiseThin) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (hell1 : 1 ≤ ell) :
    WeightedGame (SplitVertex hthin k ell) (BVertex ι ell) (SplitEdge hthin ell k)
      (fun s => SplitLabel s) (fun b => LocalFun b.L) where
  edges := (validGoodEdges inst ell k).sigma fun _ => Finset.univ
  weight := splitWeight hthin β h0 h1 hne hell hlk
  left := splitLeft
  right e := bVertexOf e.1.2
  accepts e σ σ' := (foldedEdgeOf hthin e.1.2).projection σ.1 = σ'
  weight_nonneg e he := by
    refine div_nonneg ((foldedGame hthin β h0 h1 hne hell hlk).weight_nonneg e.1
      (Finset.mem_sigma.1 he).1) (by positivity)
  weight_total := by
    rw [Finset.sum_sigma]
    have hinner : ∀ x ∈ validGoodEdges inst ell k,
        ∑ p ∈ (Finset.univ : Finset ({y // y ∈ (goodEdgeGeom hthin x).Y} × Bool)),
          splitWeight hthin β h0 h1 hne hell hlk ⟨x, p⟩
        = (foldedGame hthin β h0 h1 hne hell hlk).weight x := by
      intro x _
      have hY : ((goodEdgeGeom hthin x).Y.card : ℝ) ≠ 0 := by
        have := ((goodEdgeGeom hthin x).Y_nonempty
          (edgeGeom_codim (foldedEdgeOf hthin x.2) hell1)).card_pos
        exact_mod_cast this.ne'
      simp only [splitWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hinner]
    exact (foldedGame hthin β h0 h1 hne hell hlk).weight_total

variable {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k} {hell1 : 1 ≤ ell}

@[simp] theorem splitGame_edges :
    (splitGame hthin β h0 h1 hne hell hlk hell1).edges
      = (validGoodEdges inst ell k).sigma fun _ => Finset.univ := rfl

@[simp] theorem splitGame_weight (e : SplitEdge hthin ell k) :
    (splitGame hthin β h0 h1 hne hell hlk hell1).weight e
      = (foldedGame hthin β h0 h1 hne hell hlk).weight e.1 /
        (2 * ((goodEdgeGeom hthin e.1).Y.card : ℝ)) := rfl

/-- **`UG_fol` is a Unique Game** (paper §3.4, "every `σ'` has a unique preimage", via
Claim 3.4). -/
theorem splitGame_isUniqueGame : (splitGame hthin β h0 h1 hne hell hlk hell1).IsUniqueGame := by
  intro e _
  refine ⟨fun σ => (foldedEdgeOf hthin e.1.2).projection σ.1, fun σ σ' => Iff.rfl, fun σ' => ?_⟩
  exact card_projection_bit (foldedEdgeOf hthin e.1.2) hell1
    (v := ⟨(goodEdgeGeom hthin e.1).xOf e.2.1.1, (goodEdgeGeom hthin e.1).xOf_mem _⟩)
    ((goodEdgeGeom hthin e.1).xOf_not_mem e.2.1.2) (bitF2 e.2.2) σ'

end Game

end Hardness.BhangaleKhot
