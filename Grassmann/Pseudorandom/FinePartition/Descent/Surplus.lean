import Grassmann.Pseudorandom.FinePartition.Descent.BalancedConstruction

/-!
# Lemma A.3: projection-surplus peels

The `P`- and `Q`-surplus peels of the recursion in the proof of Lemma A.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006, Appendix A)
(`exists_pSurplusPeel`, `exists_qSurplusPeel`).  The *surplus* of `W ≤ P × Q` is the difference
`dim W_P − dim W_Q` (or its negative) of the dimensions of its two projections; peeling it off
leaves a residual whose projections have equal dimension.  The file also contains the complement
of a prescribed dimension containing a given subspace, used by the matched change of basis
(`exists_adaptedQComplement`), and rank identities for the *fresh-`p` family* of a triangular
partition (the matched `p`-basis vectors at `Δ₁ ∪ Ω₁ ∪ Ω₂`, the first coordinates of the
families A₈ and A₁₀ of basis (19)): `TriangularPartition.freshPv_card_le`,
`TriangularPartition.finrank_map_fst_le`, `TriangularPartition.finrank_map_fst_eq`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

section LemmaA3FinePartition

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-!
### The projection-surplus peel (the `Δ₁` step of the proof of Lemma A.3)

`exists_peeledBlock_or_pure` peels all of `W_P` in one block, leaving a pure-`Q` residual
(`W'_P = ⊥`), which for `W` with unequal projection dimensions is not the balanced terminal
core.  The first step of the proof of Lemma A.3 instead peels exactly the projection surplus
`dim W_P − dim W_Q`: it chooses a subspace `S ≤ W_P` of dimension `dim W_Q`, splits a basis of
`W_P` as `S ⊕ Δ₁` with `Δ₁` the surplus pivots, graph-lifts the `Δ₁` pivots into `W`, and
recurses on `W' = W ⊓ (S ×ˢ ⊤)`.  The rank fact used is `W'_P = S`, so the residual
`P`-projection rank drops exactly to `dim W_Q`.
-/

/-- For `S ≤ W_P` (the first-coordinate projection of `W`), the residual
`W' = W ⊓ (S ×ˢ ⊤)` has first-coordinate projection exactly `S`.  (`⊆` is clear;
`⊇` lifts each `s ∈ S ≤ W_P` to a member of `W` whose first coordinate `s` lies
in `S`, hence to a member of `W'`.)  This is the rank identity of the surplus peel. -/
theorem inf_prod_map_fst_eq
    (W : Submodule K (P × Q)) (S : Submodule K P)
    (hS : S ≤ W.map (LinearMap.fst K P Q)) :
    (W ⊓ (S.prod (⊤ : Submodule K Q))).map (LinearMap.fst K P Q) = S := by
  apply le_antisymm
  · rintro _ ⟨w, ⟨_hwW, hwS, _⟩, rfl⟩
    exact hwS
  · intro s hsS
    obtain ⟨w, hwW, hw1⟩ := hS hsS
    refine ⟨w, ⟨hwW, ?_, trivial⟩, hw1⟩
    show w.1 ∈ S
    rw [show w.1 = s from hw1]; exact hsS

/-- Mirror of `inf_prod_map_fst_eq` for the second coordinate: for
`S ≤ W_Q`, the residual `W' = W ⊓ (⊤ ×ˢ S)` has second-coordinate projection
exactly `S`.  The rank identity of the `Q`-surplus peel. -/
theorem inf_prod_map_snd_eq
    (W : Submodule K (P × Q)) (S : Submodule K Q)
    (hS : S ≤ W.map (LinearMap.snd K P Q)) :
    (W ⊓ ((⊤ : Submodule K P).prod S)).map (LinearMap.snd K P Q) = S := by
  apply le_antisymm
  · rintro _ ⟨w, ⟨_hwW, _, hwS⟩, rfl⟩
    exact hwS
  · intro s hsS
    obtain ⟨w, hwW, hw2⟩ := hS hsS
    refine ⟨w, ⟨hwW, trivial, ?_⟩, hw2⟩
    show w.2 ∈ S
    rw [show w.2 = s from hw2]; exact hsS

/--
**Projection-surplus peel of Lemma A.3 (the `Δ₁` step).**

If `dim W_P > dim W_Q`, there are a `δ₁`-indexed graph block `gv` in `W` (the `Δ₁`/`A₈`
pivots), a subspace `S ≤ P` and a residual `W' = W ⊓ (S ×ˢ ⊤)` with

* `gv` nonempty, lying in `W`, with first coordinates independent and spanning a subspace
  disjoint from `S`;
* internal direct sum `Span(gv) ⊕ W' = W`;
* **the surplus identity** `dim W'_P = dim S = dim W_Q`;
* strict descents `dim W'_P < dim W_P` and `dim W' < dim W`.

Projecting the direct sum to `P` shows that `gv` has `dim W_P − dim W_Q` vectors.  The proof
splits a basis of `W_P` into `S ⊕ Δ₁` (`LinearIndependent.disjoint_span_image`), lifts the
`Δ₁` part into `W` (`exists_graphLiftFamily`), and applies the peel step
`peelStepP_finrank_lt` and the rank identity `inf_prod_map_fst_eq`.
-/
theorem exists_pSurplusPeel
    [FiniteDimensional K (P × Q)]
    (W : Submodule K (P × Q))
    (hgt : finrank K ↥(W.map (LinearMap.fst K P Q)) >
        finrank K ↥(W.map (LinearMap.snd K P Q))) :
    ∃ (δ₁ : Type (max v w)) (S : Submodule K P) (gv : δ₁ → P × Q)
      (W' : Submodule K (P × Q)),
      Nonempty δ₁ ∧
      (∀ i, gv i ∈ W) ∧
      LinearIndependent K (fun i => (gv i).1) ∧
      Disjoint (Submodule.span K (Set.range fun i => (gv i).1)) S ∧
      W' = W ⊓ (S.prod (⊤ : Submodule K Q)) ∧
      Disjoint (Submodule.span K (Set.range gv)) W' ∧
      Submodule.span K (Set.range gv) ⊔ W' = W ∧
      finrank K ↥(W'.map (LinearMap.fst K P Q)) = finrank K ↥S ∧
      finrank K ↥S = finrank K ↥(W.map (LinearMap.snd K P Q)) ∧
      finrank K ↥(W'.map (LinearMap.fst K P Q)) <
        finrank K ↥(W.map (LinearMap.fst K P Q)) ∧
      finrank K ↥W' < finrank K ↥W := by
  classical
  have : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  set WP : Submodule K P := W.map (LinearMap.fst K P Q) with hWP
  set WQ : Submodule K Q := W.map (LinearMap.snd K P Q) with hWQ
  -- A basis of `W_P`, lifted into `P`.
  let bWP := Basis.ofVectorSpace K WP
  have : Fintype (Basis.ofVectorSpaceIndex K WP) :=
    FiniteDimensional.fintypeBasisIndex bWP
  let p : (Basis.ofVectorSpaceIndex K WP) → P := fun i => ((bWP i : WP) : P)
  have hp_li : LinearIndependent K p :=
    (bWP.linearIndependent).map' WP.subtype (by simp)
  have hp_span : Submodule.span K (Set.range p) = WP := by
    have hcomp : (Set.range p) = WP.subtype '' (Set.range bWP) := by
      rw [show p = (fun i => ((bWP i : WP) : P)) from rfl, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, bWP.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- `card idx = dim W_P`.
  have hcard_idx : Fintype.card (Basis.ofVectorSpaceIndex K WP) = finrank K ↥WP :=
    (finrank_eq_card_basis bWP).symm
  -- Choose `T : Finset idx` of size = the projection surplus `dim W_P − dim W_Q`.
  have hsurplus_le : finrank K ↥WP - finrank K ↥WQ ≤
      (Finset.univ : Finset (Basis.ofVectorSpaceIndex K WP)).card := by
    rw [Finset.card_univ, hcard_idx]; omega
  obtain ⟨T, _hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsurplus_le
  -- `Δ₁` = the surplus pivots, indexed by `T`; `S` = span of the complement `Tᶜ`.
  let δ₁ : Type (max v w) := ULift.{max v w} {x : Basis.ofVectorSpaceIndex K WP // x ∈ T}
  let eδ₁ : δ₁ ≃ {x : Basis.ofVectorSpaceIndex K WP // x ∈ T} := Equiv.ulift
  have : Fintype δ₁ := Fintype.ofEquiv _ eδ₁.symm
  let gv1 : δ₁ → P := fun i => p ((eδ₁ i : Basis.ofVectorSpaceIndex K WP))
  set S : Submodule K P :=
    Submodule.span K (p '' (↑Tᶜ : Set (Basis.ofVectorSpaceIndex K WP))) with hS_def
  -- `p i ∈ W_P` for each basis index.
  have hp_mem : ∀ i, p i ∈ WP := fun i => (bWP i).2
  -- `S ≤ W_P` (it is spanned by `p`-values).
  have hSle : S ≤ WP := by
    rw [hS_def, Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩; exact hp_mem i
  -- The two halves of the basis span `W_P` and are disjoint.
  have hrange_gv1 : Set.range gv1 = p '' (↑T : Set (Basis.ofVectorSpaceIndex K WP)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨(eδ₁ i : Basis.ofVectorSpaceIndex K WP), (eδ₁ i).2, rfl⟩
    · rintro ⟨i, hiT, rfl⟩; exact ⟨eδ₁.symm ⟨i, hiT⟩, by simp [gv1]⟩
  have hdis_split : Disjoint (Submodule.span K (Set.range gv1)) S := by
    rw [hrange_gv1, hS_def]
    refine hp_li.disjoint_span_image ?_
    rw [Finset.coe_compl]; exact disjoint_compl_right
  have hsup_split : Submodule.span K (Set.range gv1) ⊔ S = WP := by
    rw [hrange_gv1, hS_def, ← Submodule.span_union, ← Set.image_union]
    have huniv : (↑T : Set (Basis.ofVectorSpaceIndex K WP)) ∪ ↑Tᶜ = Set.univ := by
      rw [Finset.coe_compl, Set.union_compl_self]
    rw [huniv, Set.image_univ, hp_span]
  -- `δ₁` (the surplus pivots) is nonempty: `card T = surplus > 0`.
  have hsurplus_pos : 0 < finrank K ↥WP - finrank K ↥WQ := by omega
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]; exact hsurplus_pos
  have hδ₁ne : Nonempty δ₁ := by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨eδ₁.symm ⟨x, hx⟩⟩
  -- `dim S = card Tᶜ = dim W_P − surplus = dim W_Q`.
  have hScard : finrank K ↥S = finrank K ↥WQ := by
    have hpTc_li : LinearIndependent K
        (fun i : {x : Basis.ofVectorSpaceIndex K WP // x ∈ Tᶜ} => p (i : _)) :=
      hp_li.comp Subtype.val Subtype.val_injective
    have hrange : Set.range
        (fun i : {x : Basis.ofVectorSpaceIndex K WP // x ∈ Tᶜ} => p (i : _)) =
        p '' (↑Tᶜ : Set (Basis.ofVectorSpaceIndex K WP)) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact ⟨(i : _), i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    have hSfin : finrank K ↥S = Tᶜ.card := by
      rw [hS_def, ← hrange, finrank_span_eq_card hpTc_li, Fintype.card_coe]
    rw [hSfin, Finset.card_compl, hcard_idx, hTcard]
    omega
  -- Graph-lift the surplus pivots `gv1` into `W`.
  obtain ⟨gv, hgvW, hgv1⟩ :=
    exists_graphLiftFamily W gv1 (fun i => hp_mem _)
  have hgv_fst : (fun i => (gv i).1) = gv1 := by funext i; exact hgv1 i
  have hgvfst_li : LinearIndependent K (fun i => (gv i).1) := by
    rw [hgv_fst]
    have : LinearIndependent K gv1 :=
      hp_li.comp (fun i => (eδ₁ i : _)) (fun a b h => eδ₁.injective (Subtype.ext h))
    exact this
  have hdis : Disjoint (Submodule.span K (Set.range fun i => (gv i).1)) S := by
    rw [hgv_fst]; exact hdis_split
  -- The covering hypothesis: every `w.1 ∈ W_P = S ⊔ Span(gv1)`.
  have hcover : ∀ w ∈ W,
      (w.1) ∈ S ⊔ Submodule.span K (Set.range fun i => (gv i).1) := by
    intro w hw
    rw [hgv_fst]
    have hw1 : w.1 ∈ WP := ⟨w, hw, rfl⟩
    rw [sup_comm, hsup_split]; exact hw1
  -- The single-step direct sum with strict residual `finrank` descent.
  obtain ⟨hstep_dis, hstep_sup, hfinlt⟩ :=
    peelStepP_finrank_lt S W gv hδ₁ne hgvW hgvfst_li hdis hcover
  -- The surplus rank identity: `W'_P = S`.
  have hmapfst : (W ⊓ (S.prod (⊤ : Submodule K Q))).map (LinearMap.fst K P Q) = S :=
    inf_prod_map_fst_eq W S (by rw [← hWP]; exact hSle)
  refine ⟨δ₁, S, gv, W ⊓ (S.prod (⊤ : Submodule K Q)), hδ₁ne, hgvW, hgvfst_li,
    hdis, rfl, hstep_dis, hstep_sup, ?_, hScard, ?_, hfinlt⟩
  · rw [hmapfst]
  · rw [hmapfst, hScard]; exact hgt

/--
**Complement of prescribed dimension containing a given subspace.**

For a finite-dimensional subspace `WQ ≤ Q`, a subspace `T₀ ≤ WQ`, and a target
dimension `d` with `dim T₀ ≤ d` and `d < dim WQ`, there is a split of `WQ` into a
nonempty block `gv2` of surplus pivots (independent, `dim WQ − d` of them) and a complement
`S` of dimension `d` that contains `T₀`.  This is the matched change of basis in the proof of
Lemma A.3: choosing the surplus pivots among the vectors extending a basis of `T₀` keeps all
of `T₀` in the residual core `S`.

The proof extends a basis of `T₀` to a basis of `WQ` (`Module.Basis.sumExtend`) and takes
`dim WQ − d` of the extension vectors as the surplus pivots. -/
theorem exists_adaptedQComplement
    (WQ : Submodule K Q) [FiniteDimensional K ↥WQ]
    (T₀ : Submodule K Q) (hT₀ : T₀ ≤ WQ) (d : ℕ)
    (hdge : finrank K ↥T₀ ≤ d) (hdlt : d < finrank K ↥WQ) :
    ∃ (δ : Type (max v w)) (gv2 : δ → Q) (S : Submodule K Q),
      Nonempty δ ∧
      (∀ i, gv2 i ∈ WQ) ∧
      LinearIndependent K gv2 ∧
      S ≤ WQ ∧
      T₀ ≤ S ∧
      Disjoint (Submodule.span K (Set.range gv2)) S ∧
      Submodule.span K (Set.range gv2) ⊔ S = WQ ∧
      finrank K ↥S = d := by
  classical
  -- `T₀` viewed inside `↥WQ`.
  set T₀' : Submodule K ↥WQ := T₀.comap WQ.subtype with hT₀'
  -- A basis of `T₀'`, lifted into `↥WQ`.
  let b0 := Basis.ofVectorSpace K ↥T₀'
  have : Fintype (Basis.ofVectorSpaceIndex K ↥T₀') :=
    FiniteDimensional.fintypeBasisIndex b0
  let v0 : (Basis.ofVectorSpaceIndex K ↥T₀') → ↥WQ := fun i => ((b0 i : ↥T₀') : ↥WQ)
  have hv0_li : LinearIndependent K v0 :=
    (b0.linearIndependent).map' T₀'.subtype (by simp)
  -- Extend `v0` to a basis of `↥WQ`.
  let ιT₀ := Basis.ofVectorSpaceIndex K ↥T₀'
  let Ext := Module.Basis.sumExtendIndex hv0_li
  let bExt : Basis (ιT₀ ⊕ Ext) K ↥WQ := Module.Basis.sumExtend hv0_li
  have : Fintype Ext := by
    have : FiniteDimensional K ↥WQ := inferInstance
    exact (FiniteDimensional.fintypeBasisIndex bExt).ofInjective Sum.inr Sum.inr_injective
  -- The basis vectors pushed down into `Q`.
  let bv : (ιT₀ ⊕ Ext) → Q := fun j => ((bExt j : ↥WQ) : Q)
  have hbv_li : LinearIndependent K bv :=
    (bExt.linearIndependent).map' WQ.subtype (by simp)
  have hbv_mem : ∀ j, bv j ∈ WQ := fun j => (bExt j).2
  have hbv_span : Submodule.span K (Set.range bv) = WQ := by
    have hcomp : Set.range bv = WQ.subtype '' (Set.range bExt) := by
      rw [show bv = (fun j => ((bExt j : ↥WQ) : Q)) from rfl, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, bExt.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- Cardinalities.
  have hT₀'eq : finrank K ↥T₀' = finrank K ↥T₀ :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hT₀)
  have hcardT₀ : Fintype.card ιT₀ = finrank K ↥T₀ := by
    rw [← finrank_eq_card_basis b0, hT₀'eq]
  have hcardWQ : Fintype.card ιT₀ + Fintype.card Ext = finrank K ↥WQ := by
    rw [← Fintype.card_sum, ← finrank_eq_card_basis bExt]
  -- Pick `Ext_S ⊆ Ext` of size `d − dim T₀`; pivots are the complement.
  have hExtSle : d - finrank K ↥T₀ ≤ (Finset.univ : Finset Ext).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨ES, _hESsub, hEScard⟩ := Finset.exists_subset_card_eq hExtSle
  -- Pivot index `δ` = the complement `ESᶜ` of `ES` in `Ext`, lifted.
  let δ : Type (max v w) := ULift.{max v w} {x : Ext // x ∈ ESᶜ}
  let eδ : δ ≃ {x : Ext // x ∈ ESᶜ} := Equiv.ulift
  have : Fintype δ := Fintype.ofEquiv _ eδ.symm
  -- Surplus pivots: the `bv`-values over `Sum.inr '' ESᶜ`.
  let gv2 : δ → Q := fun i => bv (Sum.inr ((eδ i : {x : Ext // x ∈ ESᶜ}) : Ext))
  -- `S` = span of `bv` over the complementary index set `J`: all of `ιT₀` plus `ES ⊆ Ext`.
  set Jset : Set (ιT₀ ⊕ Ext) :=
    (Sum.inl '' Set.univ) ∪ (Sum.inr '' (↑ES : Set Ext)) with hJset
  set S : Submodule K Q := Submodule.span K (bv '' Jset) with hS_def
  -- Pivot index set inside `ιT₀ ⊕ Ext`.
  set Iset : Set (ιT₀ ⊕ Ext) := Sum.inr '' (↑ESᶜ : Set Ext) with hIset
  have hrange_gv2 : Set.range gv2 = bv '' Iset := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inr ((eδ i : {x : Ext // x ∈ ESᶜ}) : Ext),
        ⟨(eδ i : {x : Ext // x ∈ ESᶜ}), (eδ i).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, heES, rfl⟩, rfl⟩
      exact ⟨eδ.symm ⟨e, heES⟩, by simp [gv2]⟩
  -- `Iset` and `Jset` are disjoint and cover `univ`.
  have hIJ_disjoint : Disjoint Iset Jset := by
    rw [hIset, hJset, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_iff]; rintro _ ⟨⟨_, _, rfl⟩, ⟨_, _, h⟩⟩; simp at h
    · rw [Set.disjoint_iff]
      rintro _ ⟨⟨e, heESc, rfl⟩, ⟨e', heES, he⟩⟩
      cases (Sum.inr_injective he)
      rw [Finset.mem_coe, Finset.mem_compl] at heESc
      exact (heESc heES).elim
  have hIJ_union : Iset ∪ Jset = Set.univ := by
    rw [hIset, hJset]
    ext j; rcases j with a | e
    · simp
    · by_cases he : e ∈ ES <;> simp [he]
  -- The `Sum.inl` part of `bExt` is the original family `v0`.
  have hbExt_inl : ∀ i, (bExt (Sum.inl i) : ↥WQ) = v0 i := by
    intro i
    simp only [bExt, Module.Basis.sumExtend, Module.Basis.reindex_apply,
      Module.Basis.coe_extend]
    change ((Equiv.ofInjective v0 hv0_li.injective) i : ↥WQ) = v0 i
    rfl
  -- `δ` is nonempty: `|ESᶜ| = dim WQ − d > 0`.
  have hESccard : Fintype.card {x : Ext // x ∈ ESᶜ} = finrank K ↥WQ - d := by
    rw [Fintype.card_coe, Finset.card_compl, hEScard, ← Finset.card_univ]
    have : (Finset.univ : Finset Ext).card = finrank K ↥WQ - finrank K ↥T₀ := by
      rw [Finset.card_univ]; omega
    rw [this]; omega
  have hδne : Nonempty δ := by
    rw [← Fintype.card_pos_iff, Fintype.card_congr eδ, hESccard]; omega
  -- `gv2 i ∈ WQ`.
  have hgv2_mem : ∀ i, gv2 i ∈ WQ := fun i => hbv_mem _
  -- `gv2` is linearly independent (subfamily of `bv` along an injection).
  have hgv2_li : LinearIndependent K gv2 := by
    have hinj : Function.Injective
        (fun i : δ => (Sum.inr ((eδ i : {x : Ext // x ∈ ESᶜ}) : Ext) : ιT₀ ⊕ Ext)) := by
      intro a b hab
      simp only [Sum.inr.injEq] at hab
      exact eδ.injective (Subtype.ext hab)
    exact hbv_li.comp _ hinj
  -- `S ≤ WQ`.
  have hSle : S ≤ WQ := by
    rw [hS_def, Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩; exact hbv_mem j
  -- `T₀ ≤ S`: `T₀ = span(bv over ιT₀) ⊆ span(bv over Jset)`.
  have hT₀le : T₀ ≤ S := by
    -- `bv` over `ιT₀` (= `Sum.inl '' univ`) spans `T₀`.
    have hspanιT₀ : Submodule.span K (bv '' (Sum.inl '' Set.univ)) = T₀ := by
      have himg : bv '' (Sum.inl '' (Set.univ : Set ιT₀)) =
          WQ.subtype '' (Set.range v0) := by
        ext z; constructor
        · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩
          refine ⟨v0 i, ⟨i, rfl⟩, ?_⟩
          show WQ.subtype (v0 i) = bv (Sum.inl i)
          rw [← hbExt_inl i]; rfl
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          refine ⟨Sum.inl i, ⟨i, Set.mem_univ _, rfl⟩, ?_⟩
          show bv (Sum.inl i) = WQ.subtype (v0 i)
          rw [← hbExt_inl i]; rfl
      rw [himg, ← Submodule.map_span]
      have hv0span : Submodule.span K (Set.range v0) = T₀' := by
        have hcomp : Set.range v0 = T₀'.subtype '' (Set.range b0) := by
          rw [show v0 = (fun i => ((b0 i : ↥T₀') : ↥WQ)) from rfl, ← Set.range_comp]; rfl
        rw [hcomp, ← Submodule.map_span, b0.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      rw [hv0span, hT₀', Submodule.map_comap_subtype, inf_eq_right.mpr hT₀]
    rw [← hspanιT₀]
    apply Submodule.span_mono
    apply Set.image_mono
    rw [hJset]; exact Set.subset_union_left
  -- `Disjoint (span gv2) S`.
  have hdis : Disjoint (Submodule.span K (Set.range gv2)) S := by
    rw [hrange_gv2, hS_def]
    exact hbv_li.disjoint_span_image hIJ_disjoint
  -- `span gv2 ⊔ S = WQ`.
  have hsup : Submodule.span K (Set.range gv2) ⊔ S = WQ := by
    rw [hrange_gv2, hS_def, ← Submodule.span_union, ← Set.image_union, hIJ_union,
      Set.image_univ, hbv_span]
  -- `dim S = d`.
  have hScard : finrank K ↥S = d := by
    have hJsetli : LinearIndependent K (fun j : Jset => bv (j : ιT₀ ⊕ Ext)) :=
      hbv_li.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : Jset => bv (j : ιT₀ ⊕ Ext)) = bv '' Jset := by
      ext z; constructor
      · rintro ⟨j, rfl⟩; exact ⟨(j : ιT₀ ⊕ Ext), j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    have hSfin : finrank K ↥S = Nat.card Jset := by
      rw [hS_def, ← hrange, finrank_span_eq_card hJsetli, Nat.card_eq_fintype_card]
    rw [hSfin]
    -- `|Jset| = |ιT₀| + |ES| = dim T₀ + (d − dim T₀) = d`.
    have hJcard : Nat.card Jset = Fintype.card ιT₀ + ES.card := by
      rw [hJset]
      have hdisj : Disjoint (Sum.inl '' (Set.univ : Set ιT₀))
          (Sum.inr '' (↑ES : Set Ext)) := by
        rw [Set.disjoint_iff]; rintro _ ⟨⟨_, _, rfl⟩, ⟨_, _, h⟩⟩; simp at h
      classical
      rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj]
      rw [Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      rw [Set.ncard_univ, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    rw [hJcard, hcardT₀, hEScard]; omega
  exact ⟨δ, gv2, S, hδne, hgv2_mem, hgv2_li, hSle, hT₀le, hdis, hsup, hScard⟩

/--
**Projection-surplus peel of Lemma A.3, `Q`-surplus mirror (the `Δ_m` step).**

If `dim W_Q > dim W_P`, there are a nonempty `Δtail`/`A₉` block `gv` in `W`, whose second
coordinates are independent and span a subspace disjoint from `S`, and a residual
`W' = W ⊓ (⊤ ×ˢ S)` with `W = Span(gv) ⊕ W'`, `dim W'_Q = dim S = dim W_P`,
`dim W'_Q < dim W_Q`, `dim W' < dim W`, and in addition `W'_P = W_P`.  For the last
property `S` is chosen by `exists_adaptedQComplement` to contain the second coordinates of
lifts of a basis of `W_P`.  The proof then uses `exists_graphLiftFamilySnd`,
`peelStepQ_finrank_lt` and the rank identity `inf_prod_map_snd_eq`. -/
theorem exists_qSurplusPeel
    [FiniteDimensional K (P × Q)]
    (W : Submodule K (P × Q))
    (hgt : finrank K ↥(W.map (LinearMap.snd K P Q)) >
        finrank K ↥(W.map (LinearMap.fst K P Q))) :
    ∃ (δt : Type (max v w)) (S : Submodule K Q) (gv : δt → P × Q)
      (W' : Submodule K (P × Q)),
      Nonempty δt ∧
      (∀ i, gv i ∈ W) ∧
      LinearIndependent K (fun i => (gv i).2) ∧
      Disjoint (Submodule.span K (Set.range fun i => (gv i).2)) S ∧
      W' = W ⊓ ((⊤ : Submodule K P).prod S) ∧
      Disjoint (Submodule.span K (Set.range gv)) W' ∧
      Submodule.span K (Set.range gv) ⊔ W' = W ∧
      finrank K ↥(W'.map (LinearMap.snd K P Q)) = finrank K ↥S ∧
      finrank K ↥S = finrank K ↥(W.map (LinearMap.fst K P Q)) ∧
      finrank K ↥(W'.map (LinearMap.snd K P Q)) <
        finrank K ↥(W.map (LinearMap.snd K P Q)) ∧
      finrank K ↥W' < finrank K ↥W ∧
      W.map (LinearMap.fst K P Q) = W'.map (LinearMap.fst K P Q) := by
  classical
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  have : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  set WP : Submodule K P := W.map (LinearMap.fst K P Q) with hWP
  set WQ : Submodule K Q := W.map (LinearMap.snd K P Q) with hWQ
  -- **Matched change of basis.**  Lift a basis of `W_P` into `W`,
  -- and let `T₀` be the second-coordinate span of those lifts.  Any residual core
  -- `S ⊇ T₀` then keeps every `W_P` direction, so `W'_P = W_P` and the `A₉` lifts
  -- land in the later `P`-span.
  let bWP := Basis.ofVectorSpace K WP
  have : Fintype (Basis.ofVectorSpaceIndex K WP) :=
    FiniteDimensional.fintypeBasisIndex bWP
  let pv : (Basis.ofVectorSpaceIndex K WP) → P := fun i => ((bWP i : WP) : P)
  have hpv_mem : ∀ i, pv i ∈ WP := fun i => (bWP i).2
  have hpv_span : Submodule.span K (Set.range pv) = WP := by
    have hcomp : (Set.range pv) = WP.subtype '' (Set.range bWP) := by
      rw [show pv = (fun i => ((bWP i : WP) : P)) from rfl, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, bWP.span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨ℓ, hℓW, hℓ1⟩ :=
    exists_graphLiftFamily W pv (fun i => hpv_mem i)
  set T₀ : Submodule K Q := Submodule.span K (Set.range (fun i => (ℓ i).2)) with hT₀def
  have hT₀le : T₀ ≤ WQ := by
    rw [hT₀def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact ⟨ℓ i, hℓW i, rfl⟩
  -- `dim T₀ ≤ dim W_P` (spanned by `dim W_P`-many vectors).
  have hT₀card : finrank K ↥T₀ ≤ finrank K ↥WP := by
    have h := finrank_range_le_card (R := K) (fun i => (ℓ i).2)
    rw [show Set.finrank K (Set.range (fun i => (ℓ i).2)) = finrank K ↥T₀ from rfl,
      ← finrank_eq_card_basis bWP] at h
    exact h
  -- `dim W_P < dim W_Q`, so `dim T₀ ≤ dim W_P < dim W_Q`.
  have hWPlt : finrank K ↥WP < finrank K ↥WQ := by rw [hWP, hWQ]; exact hgt
  -- Build the adapted complement `S ⊇ T₀` of dimension `dim W_P`.
  obtain ⟨δt, gv2, S, hδtne, hgv2mem, hgv2li, hSle, hT₀leS, hdis_split, hsup_split,
      hScard⟩ :=
    exists_adaptedQComplement WQ T₀ hT₀le (finrank K ↥WP)
      hT₀card hWPlt
  -- Graph-lift the surplus pivots `gv2` into `W`.
  obtain ⟨gv, hgvW, hgv2⟩ :=
    exists_graphLiftFamilySnd W gv2 (fun i => hgv2mem i)
  have hgv_snd : (fun i => (gv i).2) = gv2 := by funext i; exact hgv2 i
  have hgvsnd_li : LinearIndependent K (fun i => (gv i).2) := by
    rw [hgv_snd]; exact hgv2li
  have hdis : Disjoint (Submodule.span K (Set.range fun i => (gv i).2)) S := by
    rw [hgv_snd]; exact hdis_split
  have hcover : ∀ w ∈ W,
      (w.2) ∈ S ⊔ Submodule.span K (Set.range fun i => (gv i).2) := by
    intro w hw
    rw [hgv_snd]
    have hw2 : w.2 ∈ WQ := ⟨w, hw, rfl⟩
    rw [sup_comm, hsup_split]; exact hw2
  obtain ⟨hstep_dis, hstep_sup, hfinlt⟩ :=
    peelStepQ_finrank_lt S W gv hδtne hgvW hgvsnd_li hdis hcover
  have hmapsnd : (W ⊓ ((⊤ : Submodule K P).prod S)).map (LinearMap.snd K P Q) = S :=
    inf_prod_map_snd_eq W S (by rw [← hWQ]; exact hSle)
  -- **`W_P = W'_P`.**  Each `W_P` basis vector `pv i = (ℓ i).1` lifts via `ℓ i ∈ W`
  -- whose `snd` lies in `T₀ ≤ S`, so `ℓ i ∈ W' = W ⊓ (⊤ ×ˢ S)` and `pv i ∈ W'_P`.
  have hWPeq : WP = (W ⊓ ((⊤ : Submodule K P).prod S)).map (LinearMap.fst K P Q) := by
    refine le_antisymm ?_ ?_
    · rw [← hpv_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨ℓ i, ⟨hℓW i, trivial, ?_⟩, hℓ1 i⟩
      show (ℓ i).2 ∈ S
      exact hT₀leS (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨w, ⟨hwW, _, _⟩, rfl⟩; exact ⟨w, hwW, rfl⟩
  refine ⟨δt, S, gv, W ⊓ ((⊤ : Submodule K P).prod S), hδtne, hgvW, hgvsnd_li,
    hdis, rfl, hstep_dis, hstep_sup, ?_, hScard, ?_, hfinlt, hWPeq⟩
  · rw [hmapsnd]
  · rw [hmapsnd, hScard]; rw [hWP, hWQ] at hgt ⊢; exact hgt

/-- **Fresh-`p` family of a fine triangular partition.**  The matched `pBasis` vectors indexed
by the blocks `Δ₁ ⊕ (Ω₁ ⊕ Ω₂)` (through the partition embedding), the first coordinates of the
`A₈` and `A₁₀` basis vectors of `W`. -/
def TriangularPartition.freshPv
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W) :
    H.delta1 ⊕ (H.omega1 ⊕ H.omega2) → P :=
  fun s => H.pBasis (H.partition.symm
    (Sum.elim
      (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
      (Sum.elim
        (fun o => Sum.inl (Sum.inr o))
        (fun o => Sum.inr o)) s))

/-- The fresh-`p` family is linearly independent: it is the basis `pBasis`
precomposed with an injection (the partition embedding of the disjoint blocks
`Δ₁`, `Ω₁`, `Ω₂`). -/
theorem TriangularPartition.freshPv_linearIndependent
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W) :
    LinearIndependent K H.freshPv := by
  have hemb_inj : Function.Injective
      (fun s : H.delta1 ⊕ (H.omega1 ⊕ H.omega2) =>
        (Sum.elim
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
          (Sum.elim
            (fun o => Sum.inl (Sum.inr o))
            (fun o => Sum.inr o)) s :
          ((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2))) := by
    rintro (a | (a | a)) (b | (b | b)) hab <;> simp_all
  have : H.freshPv =
      H.pBasis ∘ (fun s => H.partition.symm
        (Sum.elim
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
          (Sum.elim
            (fun o => Sum.inl (Sum.inr o))
            (fun o => Sum.inr o)) s)) := rfl
  rw [this]
  exact (H.pBasis.linearIndependent).comp _
    (H.partition.symm.injective.comp hemb_inj)

/-- **Each fresh-`p` family value lies in `W_P`.**  The `Δ₁` (`A₈`) and `Ω₁⊕Ω₂`
(`A₁₀`) blocks have displayed first coordinate `= pBasis (…)`, and the underlying
`wBasis` vector lies in `W`, so its first coordinate (= the `freshPv` value) lies in
`W_P = W.map fst`. -/
theorem TriangularPartition.freshPv_mem
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W)
    (s : H.delta1 ⊕ (H.omega1 ⊕ H.omega2)) :
    H.freshPv s ∈ W.map (LinearMap.fst K P Q) := by
  classical
  rcases s with i | o
  · -- `Δ₁` / `A₈`: `freshPv (Sum.inl i) = pBasis (…) = (wBasis (A₈ i)).1`.
    refine ⟨(H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W), (H.wBasis _).2, ?_⟩
    show ((H.wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q).1 = _
    rw [H.a8_fst i]; rfl
  · -- `Ω₁⊕Ω₂` / `A₁₀`: `freshPv (Sum.inr o) = pBasis (…) = (wBasis (A₁₀ o)).1`.
    refine ⟨(H.wBasis (Sum.inl (Sum.inr o)) : ↥W), (H.wBasis _).2, ?_⟩
    show ((H.wBasis (Sum.inl (Sum.inr o)) : ↥W) : P × Q).1 = _
    rw [H.a10_fst o]
    rcases o with o | o <;> rfl

/-- **`IsEmpty Δtail` ⇒ the `W_P`-span equality.**  Always `span freshPv ≤ W_P`
(`freshPv_mem`); and `hWP_le` gives `W_P ≤` the non-`Δ₀` span which, when `Δtail` is
empty, equals `span freshPv`.  Hence equality. -/
theorem TriangularPartition.hWP_eq_of_noTail
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W)
    (hnoTail : IsEmpty H.deltaTail) :
    W.map (LinearMap.fst K P Q) = Submodule.span K (Set.range H.freshPv) := by
  classical
  refine le_antisymm ?_ ?_
  · -- `W_P ≤` non-`Δ₀` span `= span freshPv` (since `Δtail` empty).
    refine le_trans H.hWP_le (Submodule.span_mono ?_)
    rintro _ ⟨s, rfl⟩
    rcases s with (((i | j) | o) | o)
    · exact ⟨Sum.inl i, rfl⟩
    · exact (hnoTail.false j).elim
    · exact ⟨Sum.inr (Sum.inl o), rfl⟩
    · exact ⟨Sum.inr (Sum.inr o), rfl⟩
  · -- `span freshPv ≤ W_P` always.
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact H.freshPv_mem s

/-- **The fresh-`p` blocks have total size at most `finrank W_P`.**  `freshPv` is an
independent family in `W_P` (`freshPv_mem`), so `card Δ₁ + card Ω₁ + card Ω₂ ≤ finrank W_P`.
The reverse inequality is `finrank_map_fst_le`, which needs `Δtail` empty. -/
theorem TriangularPartition.freshPv_card_le
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W) :
    Nat.card H.delta1 + Nat.card H.omega1 + Nat.card H.omega2 ≤
      finrank K ↥(W.map (LinearMap.fst K P Q)) := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) (LinearMap.inl_injective)
  have hfd1 : Fintype H.delta1 :=
    Fintype.ofInjective (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hfo1 : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hfo2 : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hle : Submodule.span K (Set.range H.freshPv) ≤ W.map (LinearMap.fst K P Q) := by
    rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact H.freshPv_mem s
  have hmono := Submodule.finrank_mono hle
  rw [finrank_span_eq_card H.freshPv_linearIndependent] at hmono
  rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum] at hmono
  omega

/-- Under `IsEmpty H.deltaTail`, the non-Δ₀ span in `hWP_le` reduces to the
fresh-`p` span.  Independence of `freshPv` then bounds `finrank W_P` by
`card Δ₁ + card Ω₁ + card Ω₂`.  Without the no-tail hypothesis, the span
also contains the Δtail block and this fresh-block bound need not hold. -/
theorem TriangularPartition.finrank_map_fst_le
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition hPQ W)
    (hnoTail : IsEmpty H.deltaTail) :
    finrank K ↥(W.map (LinearMap.fst K P Q)) ≤
      Nat.card H.delta1 + Nat.card H.omega1 + Nat.card H.omega2 := by
  classical
  have : Fintype (((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2)) :=
    Fintype.ofEquiv _ H.partition
  have hfd1 : Fintype H.delta1 :=
    Fintype.ofInjective (fun i => H.partition.symm
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by
        have := H.partition.symm.injective hab; simp_all)
  have hfo1 : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by
        have := H.partition.symm.injective hab; simp_all)
  have hfo2 : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by
        have := H.partition.symm.injective hab; simp_all)
  have : Fintype (H.delta1 ⊕ (H.omega1 ⊕ H.omega2)) := inferInstance
  -- When `Δtail` is empty, the non-`Δ₀` range of `hWP_le` sits inside `range freshPv`.
  have hrange_sub :
      Set.range (fun s : ((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2 =>
        H.pBasis (H.partition.symm
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                (fun j => Sum.inl (Sum.inl (Sum.inr j))))
              (fun o => Sum.inl (Sum.inr o)))
            (fun o => Sum.inr o) s)))
        ⊆ Set.range H.freshPv := by
    rintro _ ⟨s, rfl⟩
    rcases s with (((i | j) | o) | o)
    · exact ⟨Sum.inl i, rfl⟩
    · exact (hnoTail.false j).elim
    · exact ⟨Sum.inr (Sum.inl o), rfl⟩
    · exact ⟨Sum.inr (Sum.inr o), rfl⟩
  have hle : W.map (LinearMap.fst K P Q) ≤ Submodule.span K (Set.range H.freshPv) :=
    le_trans H.hWP_le (Submodule.span_mono hrange_sub)
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) (LinearMap.inl_injective)
  calc finrank K ↥(W.map (LinearMap.fst K P Q))
      ≤ finrank K ↥(Submodule.span K (Set.range H.freshPv)) :=
        Submodule.finrank_mono hle
    _ = Nat.card H.delta1 + Nat.card H.omega1 + Nat.card H.omega2 := by
        rw [finrank_span_eq_card H.freshPv_linearIndependent,
          ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum, Nat.add_assoc]

/-- **The full non-`Δ₀` matched-`pBasis` family** (`Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂`), i.e.
the index family of `hWP_le`.  Unlike `freshPv` (which omits `Δtail`), this includes
the `Δtail` block, so `hWP_le` reads as `W_P ≤ span (range fullFreshPv)`. -/
def TriangularPartition.fullFreshPv
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W) :
    ((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2 → P :=
  fun s => H.pBasis (H.partition.symm
    (Sum.elim
      (Sum.elim
        (Sum.elim
          (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
          (fun j => Sum.inl (Sum.inl (Sum.inr j))))
        (fun o => Sum.inl (Sum.inr o)))
      (fun o => Sum.inr o) s))

/-- The full non-`Δ₀` family is linearly independent (a `pBasis` subfamily along an
injective index embedding). -/
theorem TriangularPartition.fullFreshPv_linearIndependent
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W) :
    LinearIndependent K H.fullFreshPv := by
  have hemb_inj : Function.Injective
      (fun s : ((H.delta1 ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2 =>
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
              (fun j => Sum.inl (Sum.inl (Sum.inr j))))
            (fun o => Sum.inl (Sum.inr o)))
          (fun o => Sum.inr o) s :
          ((((H.delta0 ⊕ H.delta1) ⊕ H.deltaTail) ⊕ H.omega1) ⊕ H.omega2))) := by
    rintro (((a | a) | a) | a) (((b | b) | b) | b) hab <;> simp_all
  have : H.fullFreshPv =
      H.pBasis ∘ (fun s => H.partition.symm
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
              (fun j => Sum.inl (Sum.inl (Sum.inr j))))
            (fun o => Sum.inl (Sum.inr o)))
          (fun o => Sum.inr o) s)) := rfl
  rw [this]
  exact (H.pBasis.linearIndependent).comp _
    (H.partition.symm.injective.comp hemb_inj)

/-- **`finrank W_P` equals the number of non-`Δ₀` indices**, provided every `Δtail`
matched-`pBasis` vector lies in `W_P` (`hTailMem`): then
`finrank W_P = card Δ₁ + card Δtail + card Ω₁ + card Ω₂`.  This is the paper's
`W_P = Span p_{non-Δ₀}`.  The upper bound follows from `hWP_le` and the independence of
`fullFreshPv`, with no assumption on `Δtail`; the lower bound uses `freshPv_mem` and
`hTailMem`. -/
theorem TriangularPartition.finrank_map_fst_eq
    [FiniteDimensional K (P × Q)] {hPQ : finrank K P = finrank K Q}
    {W : Submodule K (P × Q)} (H : TriangularPartition hPQ W)
    (hTailMem : ∀ j : H.deltaTail,
      H.pBasis (H.partition.symm (Sum.inl (Sum.inl (Sum.inr j)))) ∈
        W.map (LinearMap.fst K P Q)) :
    finrank K ↥(W.map (LinearMap.fst K P Q)) =
      Nat.card H.delta1 + Nat.card H.deltaTail + Nat.card H.omega1 + Nat.card H.omega2 := by
  classical
  have : FiniteDimensional K P :=
    FiniteDimensional.of_injective (LinearMap.inl K P Q) (LinearMap.inl_injective)
  have hfd1 : Fintype H.delta1 :=
    Fintype.ofInjective (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hft : Fintype H.deltaTail :=
    Fintype.ofInjective (fun i => H.partition.symm (Sum.inl (Sum.inl (Sum.inr i))))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hfo1 : Fintype H.omega1 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inl (Sum.inr o)))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  have hfo2 : Fintype H.omega2 :=
    Fintype.ofInjective (fun o => H.partition.symm (Sum.inr o))
      (fun a b hab => by have := H.partition.symm.injective hab; simp_all)
  -- `span fullFreshPv ≤ W_P` from `freshPv_mem` (`Δ₁`/`Ω`) and `hTailMem` (`Δtail`).
  have hge : Submodule.span K (Set.range H.fullFreshPv) ≤ W.map (LinearMap.fst K P Q) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    show H.fullFreshPv s ∈ _
    rcases s with (((i | j) | o) | o)
    · exact H.freshPv_mem (Sum.inl i)
    · exact hTailMem j
    · exact H.freshPv_mem (Sum.inr (Sum.inl o))
    · exact H.freshPv_mem (Sum.inr (Sum.inr o))
  -- `W_P ≤ span fullFreshPv` is exactly `hWP_le`.
  have hle : W.map (LinearMap.fst K P Q) ≤ Submodule.span K (Set.range H.fullFreshPv) :=
    H.hWP_le
  have heq : W.map (LinearMap.fst K P Q) = Submodule.span K (Set.range H.fullFreshPv) :=
    le_antisymm hle hge
  rw [heq, finrank_span_eq_card H.fullFreshPv_linearIndependent,
    ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum, Nat.card_sum]


end LemmaA3FinePartition
end FinePartition
end Grassmann.Pseudorandom
