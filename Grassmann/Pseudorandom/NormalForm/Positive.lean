import Grassmann.Pseudorandom.Theorem215.GeneralCaseEndpoint
import Grassmann.HGraph.FourRowSpan
import Grassmann.Pseudorandom.NormalForm.FourthRow.PQPresentation

/-!
# Positive normal form

This file isolates the construction of §§5.1–5.5 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), needed in the positive-normal
case of Theorem 2.15: the case `hnormal` in which each row space of `M₁, …, M₄` lies in the span
of the other three (otherwise Lemma 5.1 makes the correlation zero). The record
`NormalForm.Positive` is about coordinate data and dimension bookkeeping only: it does not
contain the post-Fourier pair-square estimates of Sections 6 and 7. Its numeric fields are the
§5.5 block sizes (`sigma1`, …, `psi7b` are the sizes of the Lemma A.2 index sets `Σ₁`, …, `Ψ₇b`,
`d0Left = |Δ₀'|`, and so on) and the dimensions `d13 = d₁`, `d42 = d₂` of the two terms of
eq. (30). Matrix indices `s : Fin 4` are zero-based, so `C s` represents `M_{s+1}`.
-/

noncomputable section

namespace Grassmann.Pseudorandom



open Boolean
open Module in
/-- An independent family `P : κ → M` of vectors of `W`, placed at prescribed positions given
by an injective `ρ`, extends to a
`Fin (finrank W)`-indexed basis family of `W`: there are rows `T` that are linearly
independent, span `W`, and satisfy `T (ρ k) = P k`. -/
theorem exists_full_rows_extending_independent_subfamily
    {M : Type*} [AddCommGroup M] [Module F2 M] [FiniteDimensional F2 M]
    {W : Submodule F2 M} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : κ → Fin (Module.finrank F2 W)) (hρ : Function.Injective ρ)
    (P : κ → M) (hPli : LinearIndependent F2 P) (hPmem : ∀ k, P k ∈ W) :
    ∃ T : Fin (Module.finrank F2 W) → M,
      LinearIndependent F2 T ∧
        Submodule.span F2 (Set.range T) = W ∧ ∀ k, T (ρ k) = P k := by
  classical
  -- Lift P into W.
  let P' : κ → W := fun k => ⟨P k, hPmem k⟩
  have hsub : (W.subtype ∘ P') = P := by funext k; rfl
  have hP'li : LinearIndependent F2 P' := by
    apply LinearIndependent.of_comp W.subtype
    rw [hsub]; exact hPli
  -- The span of P' and a complement in W.
  let S : Submodule F2 W := Submodule.span F2 (Set.range P')
  let bS : Basis κ F2 S := Basis.span hP'li
  obtain ⟨C, hCcompl⟩ := Submodule.exists_isCompl S
  let bC : Basis (Fin (Module.finrank F2 C)) F2 C := Module.finBasis F2 C
  -- A basis of W indexed by `κ ⊕ Fin (finrank C)`.
  let bW : Basis (κ ⊕ Fin (Module.finrank F2 C)) F2 W :=
    (bS.prod bC).map (Submodule.prodEquivOfIsCompl S C hCcompl)
  have hcardW :
      Module.finrank F2 W = Fintype.card κ + Module.finrank F2 C := by
    have hcard :
        Module.finrank F2 W =
          Fintype.card (κ ⊕ Fin (Module.finrank F2 C)) :=
      Module.finrank_eq_card_basis bW
    simpa [Fintype.card_sum, Fintype.card_fin] using hcard
  -- Index equiv placing `κ` at positions `ρ`.
  have hcardRange : Fintype.card ↥(Set.range ρ) = Fintype.card κ :=
    (Fintype.card_congr (Equiv.ofInjective ρ hρ)).symm
  have hcardCompl :
      Fintype.card ↥(Set.range ρ)ᶜ = Module.finrank F2 C := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hcardRange]
    omega
  let complEquiv : ↥(Set.range ρ)ᶜ ≃ Fin (Module.finrank F2 C) :=
    Fintype.equivFinOfCardEq hcardCompl
  let e : Fin (Module.finrank F2 W) ≃ κ ⊕ Fin (Module.finrank F2 C) :=
    (Equiv.Set.sumCompl (Set.range ρ)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective ρ hρ).symm complEquiv)
  have he : ∀ k, e (ρ k) = Sum.inl k := by
    intro k
    simp only [e, Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self k),
      Equiv.sumCongr_apply, Sum.map_inl]
    rw [Equiv.ofInjective_symm_apply hρ k]
  -- Reindex to `Fin (finrank W)`.
  let bWr : Basis (Fin (Module.finrank F2 W)) F2 W := bW.reindex e.symm
  refine ⟨fun j => (bWr j : M), ?_, ?_, ?_⟩
  · exact (bWr.linearIndependent).map' W.subtype (Submodule.ker_subtype W)
  · have : (fun j => (bWr j : M)) = W.subtype ∘ bWr := rfl
    rw [this, Set.range_comp, Submodule.span_image, bWr.span_eq,
      Submodule.map_subtype_top]
  · intro k
    show (bWr (ρ k) : M) = P k
    have h1 : bWr (ρ k) = bW (e (ρ k)) := by
      simp [bWr, Basis.reindex_apply]
    rw [h1, he k]
    have h2 : bW (Sum.inl k) = P' k := by
      simp only [bW, Basis.map_apply]
      have hfst : (bS.prod bC (Sum.inl k)).1 = bS k := bS.prod_apply_inl_fst bC k
      have hsnd : (bS.prod bC (Sum.inl k)).2 = 0 := bS.prod_apply_inl_snd bC k
      have hpair : bS.prod bC (Sum.inl k) = (bS k, 0) := Prod.ext hfst hsnd
      rw [hpair, Submodule.coe_prodEquivOfIsCompl']
      have hbS : (bS k : W) = P' k :=
        congrArg Subtype.val (Basis.span_apply hP'li k)
      simpa using hbS
    rw [h2]


open Boolean
open Module in
/-- Variant of `exists_full_rows_extending_independent_subfamily` with a dual family: if
`c : M →ₗ (κ → F2)` satisfies `c (P k) = Pi.single k 1`, the extension `T` can be chosen so
that `c (T j) k = 1` exactly when `j = ρ k`, i.e. the added rows lie in the kernel of `c`. -/
theorem exists_full_rows_extending_independent_subfamily_vanishing
    {M : Type*} [AddCommGroup M] [Module F2 M] [FiniteDimensional F2 M]
    {W : Submodule F2 M} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : κ → Fin (Module.finrank F2 W)) (hρ : Function.Injective ρ)
    (P : κ → M) (hPli : LinearIndependent F2 P) (hPmem : ∀ k, P k ∈ W)
    (c : M →ₗ[F2] (κ → F2)) (hc : ∀ k, c (P k) = Pi.single k 1) :
    ∃ T : Fin (Module.finrank F2 W) → M,
      LinearIndependent F2 T ∧
        Submodule.span F2 (Set.range T) = W ∧
        (∀ k, T (ρ k) = P k) ∧
        (∀ j k, c (T j) k = if j = ρ k then 1 else 0) := by
  classical
  -- Lift P into W.
  let P' : κ → W := fun k => ⟨P k, hPmem k⟩
  have hsub : (W.subtype ∘ P') = P := by funext k; rfl
  have hP'li : LinearIndependent F2 P' := by
    apply LinearIndependent.of_comp W.subtype
    rw [hsub]; exact hPli
  -- The span of P' and the kernel complement `C = ker (c ∘ subtype)`.
  let S : Submodule F2 W := Submodule.span F2 (Set.range P')
  let bS : Basis κ F2 S := Basis.span hP'li
  let cW : W →ₗ[F2] (κ → F2) := c.comp W.subtype
  have hcWP' : ∀ k, cW (P' k) = Pi.single k 1 := fun k => hc k
  -- The section `L` of `cW`.
  let L : (κ → F2) →ₗ[F2] W := Fintype.linearCombination F2 P'
  have hcWL : ∀ a, cW (L a) = a := by
    intro a
    simp only [L, Fintype.linearCombination_apply, map_sum, map_smul, hcWP']
    exact piSingleExpansion a
  have hrangeL : LinearMap.range L = S := Fintype.range_linearCombination F2 P'
  let C : Submodule F2 W := LinearMap.ker cW
  have hCcompl : IsCompl S C := by
    constructor
    · rw [Submodule.disjoint_def]
      intro w hwS hwC
      rw [← hrangeL] at hwS
      obtain ⟨a, rfl⟩ := hwS
      have : a = 0 := by rw [← hcWL a]; exact hwC
      rw [this, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hw0 : w - L (cW w) ∈ C := by
        simp only [C, LinearMap.mem_ker, map_sub, hcWL, sub_self]
      have hLmem : L (cW w) ∈ S := by rw [← hrangeL]; exact ⟨_, rfl⟩
      have : w = L (cW w) + (w - L (cW w)) := by abel
      rw [this]
      exact Submodule.add_mem_sup hLmem hw0
  -- Basis of `W` indexed by `κ ⊕ Fin (finrank C)`.
  let bC : Basis (Fin (Module.finrank F2 C)) F2 C := Module.finBasis F2 C
  let bW : Basis (κ ⊕ Fin (Module.finrank F2 C)) F2 W :=
    (bS.prod bC).map (Submodule.prodEquivOfIsCompl S C hCcompl)
  have hcardW :
      Module.finrank F2 W = Fintype.card κ + Module.finrank F2 C := by
    have hcard :
        Module.finrank F2 W =
          Fintype.card (κ ⊕ Fin (Module.finrank F2 C)) :=
      Module.finrank_eq_card_basis bW
    simpa [Fintype.card_sum, Fintype.card_fin] using hcard
  -- Index equiv placing `κ` at positions `ρ`.
  have hcardRange : Fintype.card ↥(Set.range ρ) = Fintype.card κ :=
    (Fintype.card_congr (Equiv.ofInjective ρ hρ)).symm
  have hcardCompl :
      Fintype.card ↥(Set.range ρ)ᶜ = Module.finrank F2 C := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hcardRange]; omega
  let complEquiv : ↥(Set.range ρ)ᶜ ≃ Fin (Module.finrank F2 C) :=
    Fintype.equivFinOfCardEq hcardCompl
  let e : Fin (Module.finrank F2 W) ≃ κ ⊕ Fin (Module.finrank F2 C) :=
    (Equiv.Set.sumCompl (Set.range ρ)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective ρ hρ).symm complEquiv)
  have he : ∀ k, e (ρ k) = Sum.inl k := by
    intro k
    simp only [e, Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self k),
      Equiv.sumCongr_apply, Sum.map_inl]
    rw [Equiv.ofInjective_symm_apply hρ k]
  have heInr : ∀ j, j ∉ Set.range ρ → ∃ jc, e j = Sum.inr jc := by
    intro j hj
    refine ⟨complEquiv ⟨j, hj⟩, ?_⟩
    simp only [e, Equiv.trans_apply,
      Equiv.Set.sumCompl_symm_apply_of_notMem hj, Equiv.sumCongr_apply,
      Sum.map_inr]
  -- Reindex to `Fin (finrank W)`.
  let bWr : Basis (Fin (Module.finrank F2 W)) F2 W := bW.reindex e.symm
  have hbWr : ∀ j, bWr j = bW (e j) := by
    intro j; simp [bWr, Basis.reindex_apply]
  -- Value of `bW` on the two blocks.
  have h2inl : ∀ k, bW (Sum.inl k) = P' k := by
    intro k
    simp only [bW, Basis.map_apply]
    have hfst : (bS.prod bC (Sum.inl k)).1 = bS k := bS.prod_apply_inl_fst bC k
    have hsnd : (bS.prod bC (Sum.inl k)).2 = 0 := bS.prod_apply_inl_snd bC k
    have hpair : bS.prod bC (Sum.inl k) = (bS k, 0) := Prod.ext hfst hsnd
    rw [hpair, Submodule.coe_prodEquivOfIsCompl']
    have hbS : (bS k : W) = P' k :=
      congrArg Subtype.val (Basis.span_apply hP'li k)
    simpa using hbS
  have h2inrMemC : ∀ jc, bW (Sum.inr jc) ∈ C := by
    intro jc
    simp only [bW, Basis.map_apply]
    have hfst : (bS.prod bC (Sum.inr jc)).1 = 0 := bS.prod_apply_inr_fst bC jc
    have hsnd : (bS.prod bC (Sum.inr jc)).2 = bC jc := bS.prod_apply_inr_snd bC jc
    have hpair : bS.prod bC (Sum.inr jc) = (0, bC jc) := Prod.ext hfst hsnd
    rw [hpair, Submodule.coe_prodEquivOfIsCompl']
    simp
  refine ⟨fun j => (bWr j : M), ?_, ?_, ?_, ?_⟩
  · exact (bWr.linearIndependent).map' W.subtype (Submodule.ker_subtype W)
  · have : (fun j => (bWr j : M)) = W.subtype ∘ bWr := rfl
    rw [this, Set.range_comp, Submodule.span_image, bWr.span_eq,
      Submodule.map_subtype_top]
  · intro k
    show (bWr (ρ k) : M) = P k
    rw [hbWr, he k, h2inl k]
  · intro j k
    have hcj : c ((bWr j : M)) = cW (bWr j) := rfl
    by_cases hj : j ∈ Set.range ρ
    · obtain ⟨k0, rfl⟩ := hj
      have hb : bWr (ρ k0) = P' k0 := by rw [hbWr, he k0, h2inl k0]
      rw [hcj, hb, hcWP' k0, Pi.single_apply]
      by_cases hk : k0 = k
      · subst hk; simp
      · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right (fun h => hk (hρ h))]
    · obtain ⟨jc, hjc⟩ := heInr j hj
      have hb0 : cW (bWr j) = 0 := by
        rw [hbWr, hjc]; exact h2inrMemC jc
      rw [hcj, hb0, Pi.zero_apply, ite_eq_right (fun h => hj ⟨k, h.symm⟩)]


/--
Reindex an arbitrary finite independent row family of cardinality `i` as a
`Fin i`-indexed full-row-rank map.

Section 5 constructs row bases with paper block index types; Theorem 2.15 wants
the final common-ambient representative as `FullRowRankMap (Fin i) (Fin d)`.
This construction is the finite reindexing step between those two forms.
-/
noncomputable def NormalForm.Positive.fullRowRankMapOfCardIndexedRows
    {κ : Type*} [Fintype κ] {i d : ℕ}
    (T : κ → Fin d → F2) (hT : LinearIndependent F2 T)
    (hcard : Fintype.card κ = i) :
    FullRowRankMap (Fin i) (Fin d) :=
  let e : κ ≃ Fin i := Fintype.equivFinOfCardEq hcard
  FullRowRankMap.ofRows (fun j : Fin i => T (e.symm j)) (hT.comp e.symm e.symm.injective)

/--
The reindexed full-row-rank map has exactly the span of the original Section 5
row family.
-/
theorem NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows
    {κ : Type*} [Fintype κ] {i d : ℕ}
    (T : κ → Fin d → F2) (hT : LinearIndependent F2 T)
    (hcard : Fintype.card κ = i) :
    (NormalForm.Positive.fullRowRankMapOfCardIndexedRows T hT hcard).rowSpace =
      Submodule.span F2 (Set.range T) := by
  classical
  let e : κ ≃ Fin i := Fintype.equivFinOfCardEq hcard
  dsimp [NormalForm.Positive.fullRowRankMapOfCardIndexedRows]
  rw [FullRowRankMap.rowSpace_ofRows]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨e.symm j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨e k, by simp [e]⟩

/--
A Section 5 row basis spanning one canonical factor rowspace automatically has
the row count `i`.

This removes a bookkeeping hypothesis from the final positive-normal assembly:
linear independence gives the dimension of the span as `card κ`, while the
canonical factor map is full row rank with `i` rows.
-/
theorem NormalForm.Positive.card_eq_rows_of_span_factorMap
    {κ : Type*} [Fintype κ] {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (T : κ → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hT : LinearIndependent F2 T)
    (hspan :
      Submodule.span F2 (Set.range T) =
        (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace) :
    Fintype.card κ = i := by
  have hspanDim :
      Module.finrank F2 (Submodule.span F2 (Set.range T)) = Fintype.card κ :=
    finrank_span_eq_card hT
  have hrowDim :
      Module.finrank F2 (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace = i := by
    simp [FullRowRankMap.finrank_rowSpace]
  rw [hspan] at hspanDim
  exact hspanDim.symm.trans hrowDim

/--
Build the common-ambient four-map family required by Theorem 2.15 from four
Section 5 row bases.

This is the rowspace part of the positive-normal construction: once Section 5
has produced, for each of the four rows, an independent basis family of size
`i` spanning the canonical generated-span factor rowspace, those families
assemble into the `C` used by the later pair-square/Fourier argument.
-/
theorem NormalForm.Positive.exists_commonAmbientMaps_of_indexedRowFamilies
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (κ : Fin 4 → Type*) [∀ s : Fin 4, Fintype (κ s)]
    (T : ∀ s : Fin 4, κ s → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hT : ∀ s : Fin 4, LinearIndependent F2 (T s))
    (hcard : ∀ s : Fin 4, Fintype.card (κ s) = i)
    (hspan : ∀ s : Fin 4,
      Submodule.span F2 (Set.range (T s)) =
        (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace) :
    ∃ C : Fin 4 →
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      ∀ s : Fin 4,
        (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
  let C : Fin 4 →
      FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
    fun s =>
      NormalForm.Positive.fullRowRankMapOfCardIndexedRows (T s) (hT s) (hcard s)
  refine ⟨C, ?_⟩
  intro s
  calc
    (C s).rowSpace = Submodule.span F2 (Set.range (T s)) := by
      dsimp [C]
      exact NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows
        (T s) (hT s) (hcard s)
    _ = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := hspan s

/--
Build the common-ambient four-map family from spanning Section 5 row bases,
deriving the `i`-row count from dimension rather than taking it as a separate
input.
-/
theorem NormalForm.Positive.exists_commonAmbientMaps_of_spanningRowFamilies
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (κ : Fin 4 → Type*) [∀ s : Fin 4, Fintype (κ s)]
    (T : ∀ s : Fin 4, κ s → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hT : ∀ s : Fin 4, LinearIndependent F2 (T s))
    (hspan : ∀ s : Fin 4,
      Submodule.span F2 (Set.range (T s)) =
        (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace) :
    ∃ C : Fin 4 →
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      ∀ s : Fin 4,
        (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
  exact NormalForm.Positive.exists_commonAmbientMaps_of_indexedRowFamilies
    A κ T hT
    (fun s =>
      NormalForm.Positive.card_eq_rows_of_span_factorMap A s (T s) (hT s) (hspan s))
    hspan

/--
Four generated-coordinate row-family basis facts assemble into the
common-ambient row maps used by Section 5.

Stating it for four separate index types rather than a dependent `Fin 4 → Type*` lets each
row of the Section 5.1 pullback keep its natural paper block index, as long as it
satisfies `RowFamilyGood`.
-/
theorem NormalForm.Positive.exists_commonAmbientMaps_of_generatedFactorRowFamilyGood
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {κ0 κ1 κ2 κ3 : Type*}
    (inst0 : Fintype κ0) (inst1 : Fintype κ1)
    (inst2 : Fintype κ2) (inst3 : Fintype κ3)
    (T0 : κ0 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T1 : κ1 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T2 : κ2 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T3 : κ3 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (h0 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 0 κ0 inst0 T0)
    (h1 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 1 κ1 inst1 T1)
    (h2 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 2 κ2 inst2 T2)
    (h3 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 3 κ3 inst3 T3) :
    ∃ C : Fin 4 →
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      ∀ s : Fin 4,
        (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
  let : Fintype κ0 := inst0
  let : Fintype κ1 := inst1
  let : Fintype κ2 := inst2
  let : Fintype κ3 := inst3
  let C0 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T0 h0.1 h0.2.2
  let C1 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T1 h1.1 h1.2.2
  let C2 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T2 h2.1 h2.2.2
  let C3 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T3 h3.1 h3.2.2
  let C : Fin 4 →
      FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
    fun s => if s = 0 then C0 else if s = 1 then C1 else if s = 2 then C2 else C3
  refine ⟨C, ?_⟩
  intro s
  fin_cases s
  · calc
      (C 0).rowSpace = Submodule.span F2 (Set.range T0) := by
        simpa [C, C0] using
          NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T0 h0.1 h0.2.2
      _ = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
        simpa [NormalForm.Assembly.generatedFactorRowSpace] using h0.2.1
  · calc
      (C 1).rowSpace = Submodule.span F2 (Set.range T1) := by
        simpa [C, C1] using
          NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T1 h1.1 h1.2.2
      _ = (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
        simpa [NormalForm.Assembly.generatedFactorRowSpace] using h1.2.1
  · calc
      (C 2).rowSpace = Submodule.span F2 (Set.range T2) := by
        simpa [C, C2] using
          NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T2 h2.1 h2.2.2
      _ = (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
        simpa [NormalForm.Assembly.generatedFactorRowSpace] using h2.2.1
  · calc
      (C 3).rowSpace = Submodule.span F2 (Set.range T3) := by
        simpa [C, C3] using
          NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T3 h3.1 h3.2.2
      _ = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace := by
        simpa [NormalForm.Assembly.generatedFactorRowSpace] using h3.2.1

/--
The original generated-coordinate pullback families construct the
common-ambient row maps.
-/
theorem NormalForm.Positive.exists_commonAmbientMaps_of_originalPullbackRowFamilies
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel))
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :
    ∃ C : Fin 4 →
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      ∀ s : Fin 4,
        (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
  classical
  have hgood :=
    NormalForm.Assembly.generatedFactor_originalPullbackRowFamilies_good
      A hUdis hUsup coeffLift coeffKernel hEvalLI hEvalSpan
  exact NormalForm.Positive.exists_commonAmbientMaps_of_generatedFactorRowFamilyGood
    A
    _ _ _ _
    (NormalForm.Assembly.generatedFactorFirstRowOriginalFamily A)
    (NormalForm.Assembly.generatedFactorSecondRowOriginalFamily A)
    (NormalForm.Assembly.generatedFactorThirdRowOriginalFamily A U hUsup)
    (NormalForm.Assembly.generatedFactorFourthRowOriginalFamily
      A hPairDis coeffLift coeffKernel hEvalSpan)
    hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2

/--
Positive-normal generated-coordinate construction of the common-ambient row
maps, before the remaining Section 5.5 block-count data is assembled.
-/
theorem NormalForm.Positive.positiveNormal_exists_commonAmbientMaps
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C : Fin 4 →
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)),
      ∀ s : Fin 4,
        (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
  rcases NormalForm.Assembly.exists_fourthPullbackFamilies
      A hnormal with
    ⟨U, _hUle, hUdis, hPairDis, hUsup, _hFirstLI, _hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hFourth,
      _hrow0, _hrow1, _hrow2, _n₁, _n₂, _n₃, _n₄, _n₅, _n₆, _n₇, coeffLift,
      coeffKernel, hEvalLI, hEvalSpan, _hFourthCard⟩
  exact NormalForm.Positive.exists_commonAmbientMaps_of_originalPullbackRowFamilies
    A hUdis hUsup coeffLift coeffKernel hEvalLI hEvalSpan

/--
Positive normality produces the original generated-coordinate pullback data
used by the Section 5 normal-form assembly.

This is the constructive row-family input to the Section 5 normal-form assembly:
the quotient-level form-(18) and Lemma 5.2 data are pulled back through the
Section 5.1 quotients, giving four independent bases of the canonical generated
factor rowspaces.  `Basis26.exists_normalForm` uses these families
together with the Section 5.5 block-count data.
-/
theorem NormalForm.Positive.positiveNormal_exists_originalPullbackData
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ U : Submodule F2
        (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
          NormalForm.Assembly.generatedFactorFirstThreeIntersection A),
      Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U ∧
        NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 ∧
          ∃ hPairDis :
              Disjoint
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
                  NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                U,
            ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
              ∃ coeffLift :
                  FourCorrelation.Lemma52.SevenBlockIndex
                    (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄)
                    (Fin n₅) (Fin n₆) (Fin n₇) →
                    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                      A hPairDis,
                ∃ coeffKernel :
                    Fin
                        (Module.finrank F2
                          (LinearMap.ker
                            (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
                              A hPairDis))) →
                      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                        A hPairDis,
                  LinearIndependent F2
                      (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                        A hPairDis coeffLift coeffKernel) ∧
                    Submodule.span F2
                        (Set.range
                          (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
                            A hPairDis coeffLift coeffKernel)) =
                      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace
                        A 3 := by
  rcases NormalForm.Assembly.exists_fourthPullbackFamilies
      A hnormal with
    ⟨U, _hUle, hUdis, hPairDis, hUsup, _hFirstLI, _hFirstSpan, _hSecondLI,
      _hSecondSpan, _hThirdLI, _hThirdSpan, _hFullLI, _hFullSpan, _hFourth,
      _hrow0, _hrow1, _hrow2, n₁, n₂, n₃, n₄, n₅, n₆, n₇, coeffLift,
      coeffKernel, hEvalLI, hEvalSpan, _hFourthCard⟩
  exact ⟨U, hUdis, hUsup, hPairDis, n₁, n₂, n₃, n₄, n₅, n₆, n₇,
    coeffLift, coeffKernel, hEvalLI, hEvalSpan⟩

/--
The Section 5 final normal-form output for a positive-normal four-rowspace
configuration.

The matrix family `C` is the common-ambient representative of the four canonical
generated-span factor rowspaces.  The remaining fields record the block counts
from Sections 5.1--5.5 in the form used by Lemma 7.4: the two displayed
term dimensions `d13` and `d42` (the exponents `d₁`, `d₂` of `Term₁`, `Term₂` in eq. (30)), the
ambient dimension, the two removed-row decompositions, the `A₇` image-pivot cardinality identity
`hpsi : psi7a = d0Left` (`|Ψ₇a| = |Δ₀'|`, from the Step 2 split of
`A₇ = {z_k + σ(p, u) : k ∈ Ψ₇}`), and the two input row-count identities.
-/
structure NormalForm.Positive {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) where
  C : Fin 4 → FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))
  g : ℕ
  rRows : ℕ
  v : ℕ
  d0Left : ℕ
  d0Right : ℕ
  delta1 : ℕ
  deltaTail : ℕ
  omega1 : ℕ
  omega2 : ℕ
  gamma : ℕ
  gammaBar : ℕ
  w : ℕ
  sigma1 : ℕ
  sigma2 : ℕ
  sigma3 : ℕ
  sigma4 : ℕ
  phi5 : ℕ
  phi6 : ℕ
  psi7a : ℕ
  psi7b : ℕ
  r13 : ℕ
  r24 : ℕ
  r3 : ℕ
  r2 : ℕ
  d13 : ℕ
  d42 : ℕ
  rowSpace_eq : ∀ s : Fin 4,
    (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace
  d13_eq :
    d13 = FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6
  d42_eq :
    d42 = FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1
  ambient_eq :
    FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b =
        FullRowRankMap.fourRowSpaceDim A
  hr13 : rRows = r3 + r13
  hr24 : rRows = r2 + r24
  hpsi : psi7a = d0Left
  hthird :
    FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
      d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
      i
  hsecond :
    FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail
      omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
      i

/--
**Adapt the first row.**  Replace `C 0` of a positive-normal
form by any `C0` with the same (M₁-factor) rowspace, keeping every other field.
All numeric block data are independent of the matrix entries, so only the
`rowSpace_eq` field is re-proved (from `hC0` at `s = 0`, from `H` elsewhere).
This lets §5.5 supply an eq. (26)-adapted first row without
changing the removed-row/A₇/numeric data.
-/
def NormalForm.Positive.withFirstRow {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (C0 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hC0 : C0.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace) :
    NormalForm.Positive A :=
  { H with
    C := fun s => if s = 0 then C0 else H.C s
    rowSpace_eq := by
      intro s
      by_cases h : s = 0
      · subst h; simpa using hC0
      · simp only [ite_eq_right h]; exact H.rowSpace_eq s }

@[simp] theorem NormalForm.Positive.withFirstRow_C_zero {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (C0 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hC0 : C0.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace) :
    (H.withFirstRow C0 hC0).C 0 = C0 := by
  simp [NormalForm.Positive.withFirstRow]

/--
**Adapt the fourth row.**  Row-4 sibling of `NormalForm.Positive.withFirstRow`:
replace `C 3` of a positive-normal form by any `C3` with the same
(M₄-factor) rowspace, keeping every other field.  All numeric block data are
independent of the matrix entries, so only the `rowSpace_eq` field is re-proved.

This is how the basis-(26) construction installs the eq.-(26)-adapted
fourth row supplied by `Basis26.exists_fourthRowWithBasis26Law` without
changing the removed-row/A₇/numeric data or the adapted first row.
-/
def NormalForm.Positive.withFourthRow {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (C3 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hC3 : C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace) :
    NormalForm.Positive A :=
  { H with
    C := fun s => if s = 3 then C3 else H.C s
    rowSpace_eq := by
      intro s
      by_cases h : s = 3
      · subst h; simpa using hC3
      · simp only [ite_eq_right h]; exact H.rowSpace_eq s }

@[simp] theorem NormalForm.Positive.withFourthRow_C_three {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (C3 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hC3 : C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace) :
    (H.withFourthRow C3 hC3).C 3 = C3 := by
  simp [NormalForm.Positive.withFourthRow]

/-- Replacing the fourth row leaves the other three rows untouched. -/
@[simp] theorem NormalForm.Positive.withFourthRow_C_of_ne {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (C3 : FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hC3 : C3.rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace)
    {s : Fin 4} (hs : s ≠ 3) :
    (H.withFourthRow C3 hC3).C s = H.C s := by
  simp [NormalForm.Positive.withFourthRow, hs]

/--
The Section 5 normal-form block data imply the Lemma 7.4 dimension identity
`d13 + i + (d42 + i) = 2d`.
-/
theorem NormalForm.Positive.dimension_identity
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A) :
    H.d13 + i + (H.d42 + i) = 2 * FullRowRankMap.fourRowSpaceDim A := by
  have hdim :=
    Fourier.Section7.term_dims_add_level_eq_two_ambient
      (i := i) (g := H.g) (rRows := H.rRows) (v := H.v)
      (d0Left := H.d0Left) (d0Right := H.d0Right) (delta1 := H.delta1)
      (deltaTail := H.deltaTail) (omega1 := H.omega1) (omega2 := H.omega2)
      (gamma := H.gamma) (gammaBar := H.gammaBar) (w := H.w)
      (sigma1 := H.sigma1) (sigma2 := H.sigma2) (sigma3 := H.sigma3)
      (sigma4 := H.sigma4) (phi5 := H.phi5) (phi6 := H.phi6)
      (psi7a := H.psi7a) (psi7b := H.psi7b) (r13 := H.r13)
      (r24 := H.r24) (r3 := H.r3) (r2 := H.r2)
      H.hr13 H.hr24 H.hpsi H.hthird H.hsecond
  rw [← H.d13_eq, ← H.d42_eq, H.ambient_eq] at hdim
  exact hdim

/--
Each common-ambient rowspace in the Section 5 normal form maps back to the
corresponding original rowspace under the generated-coordinate map.
-/
theorem NormalForm.Positive.rowSpace_map_fourRowSpaceFullRowRankMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A) (s : Fin 4) :
    (H.C s).rowSpace.map
        (FullRowRankMap.fourRowSpaceFullRowRankMap A :
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin l → F2)) =
      (A s).rowSpace := by
  rw [H.rowSpace_eq s]
  exact FullRowRankMap.rowSpace_fourRowSpaceFactorMap_map A s

/--
The four common-ambient rowspaces in a Section 5 normal form generate the
whole generated-coordinate ambient space.
-/
theorem NormalForm.Positive.fourRowSpaceSpan_eq_top
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A) :
    FullRowRankMap.fourRowSpaceSpan H.C = ⊤ := by
  have hfactor := FullRowRankMap.fourRowSpaceSpan_factorMap_eq_top A
  unfold FullRowRankMap.fourRowSpaceSpan at hfactor ⊢
  rw [H.rowSpace_eq 0, H.rowSpace_eq 1, H.rowSpace_eq 2, H.rowSpace_eq 3]
  exact hfactor

/--
The generated dimension of the Section 5 common-ambient representative is the
generated dimension of the original four-rowspace tuple.
-/
theorem NormalForm.Positive.fourRowSpaceDim_eq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A) :
    FullRowRankMap.fourRowSpaceDim H.C = FullRowRankMap.fourRowSpaceDim A := by
  change Module.finrank F2 (FullRowRankMap.fourRowSpaceSpan H.C) =
    FullRowRankMap.fourRowSpaceDim A
  rw [H.fourRowSpaceSpan_eq_top]
  simp

/--
In the positive-normal case, the span of the three common-ambient rowspaces
other than any fixed row is the whole generated-coordinate ambient.
-/
theorem NormalForm.Positive.otherThreeRowSpaceSpan_eq_top
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) :
    FullRowRankMap.otherThreeRowSpaceSpan H.C s = ⊤ := by
  have hspan_eq :
      FullRowRankMap.otherThreeRowSpaceSpan H.C s =
        FullRowRankMap.otherThreeRowSpaceSpan
          (fun t : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A t) s := by
    fin_cases s
    · simp [FullRowRankMap.otherThreeRowSpaceSpan, H.rowSpace_eq 1,
        H.rowSpace_eq 2, H.rowSpace_eq 3]
    · simp [FullRowRankMap.otherThreeRowSpaceSpan, H.rowSpace_eq 0,
        H.rowSpace_eq 2, H.rowSpace_eq 3]
    · simp [FullRowRankMap.otherThreeRowSpaceSpan, H.rowSpace_eq 0,
        H.rowSpace_eq 1, H.rowSpace_eq 3]
    · simp [FullRowRankMap.otherThreeRowSpaceSpan, FullRowRankMap.firstThreeRowSpaceSpan,
        H.rowSpace_eq 0, H.rowSpace_eq 1, H.rowSpace_eq 2]
  rw [hspan_eq]
  exact FullRowRankMap.forall_otherThreeRowSpaceSpan_factorMap_eq_top_of_forall_le
    A hnormal s

/--
In the positive-normal case, every common-ambient other-three span has
dimension `d`, the generated dimension of the original four-rowspace tuple.
-/
theorem NormalForm.Positive.otherThreeRowSpaceDim_eq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) :
    FullRowRankMap.otherThreeRowSpaceDim H.C s = FullRowRankMap.fourRowSpaceDim A := by
  unfold FullRowRankMap.otherThreeRowSpaceDim
  rw [H.otherThreeRowSpaceSpan_eq_top hnormal s]
  simp

/--
The Section 5 normal-form representative still satisfies the no-fresh
positive-normal containment.
-/
theorem NormalForm.Positive.rowSpace_le_otherThreeRowSpaceSpan
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Positive A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) :
    (H.C s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan H.C s := by
  rw [H.otherThreeRowSpaceSpan_eq_top hnormal s]
  exact le_top

/--
Construct the Section 5 positive-normal form record from the four row
basis families and the paper block-count identities.

The substantive input here is the family-level Section 5 output: four
independent row bases, their span identities with the canonical generated-span
factor rowspaces, and the Section 5.5 block numerology.  The row count `i` is
derived from the span identities and full row rank of the factor maps.
-/
noncomputable def NormalForm.Positive.positiveNormalFormOfIndexedRowFamilies
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (κ : Fin 4 → Type*) [∀ s : Fin 4, Fintype (κ s)]
    (T : ∀ s : Fin 4, κ s → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hT : ∀ s : Fin 4, LinearIndependent F2 (T s))
    (hspan : ∀ s : Fin 4,
      Submodule.span F2 (Set.range (T s)) =
        (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace)
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w : ℕ)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (r13 r24 r3 r2 : ℕ)
    (hambient :
      FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a psi7b =
          FullRowRankMap.fourRowSpaceDim A)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail
        omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    NormalForm.Positive A := by
  have hcard : ∀ s : Fin 4, Fintype.card (κ s) = i := fun s =>
    NormalForm.Positive.card_eq_rows_of_span_factorMap A s (T s) (hT s) (hspan s)
  let C : Fin 4 →
      FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
    fun s => NormalForm.Positive.fullRowRankMapOfCardIndexedRows (T s) (hT s) (hcard s)
  have hC : ∀ s : Fin 4,
      (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
    intro s
    calc
      (C s).rowSpace = Submodule.span F2 (Set.range (T s)) := by
        dsimp [C]
        exact NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows
          (T s) (hT s) (hcard s)
      _ = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := hspan s
  exact {
    C := C
    g := g
    rRows := rRows
    v := v
    d0Left := d0Left
    d0Right := d0Right
    delta1 := delta1
    deltaTail := deltaTail
    omega1 := omega1
    omega2 := omega2
    gamma := gamma
    gammaBar := gammaBar
    w := w
    sigma1 := sigma1
    sigma2 := sigma2
    sigma3 := sigma3
    sigma4 := sigma4
    phi5 := phi5
    phi6 := phi6
    psi7a := psi7a
    psi7b := psi7b
    r13 := r13
    r24 := r24
    r3 := r3
    r2 := r2
    d13 := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar
      sigma1 sigma2 d0Right psi7a delta1 phi5 phi6
    d42 := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
      sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1
    rowSpace_eq := hC
    d13_eq := rfl
    d42_eq := rfl
    ambient_eq := hambient
    hr13 := hr13
    hr24 := hr24
    hpsi := hpsi
    hthird := hthird
    hsecond := hsecond }

/--
Construct the Section 5 positive-normal form from the generated-factor
row-family basis facts, with the Section 5.1 removed-row bookkeeping and the
Section 5.5 `A₇` image-pivot cardinality identity discharged from paper data.

The four row families keep their natural paper index types, and the remaining
numeric hypotheses are exactly the ambient-dimension identity and the two
input row-count identities for the Section 5.5 block decomposition.
-/
noncomputable def NormalForm.Positive.positiveNormalFormOfRowFamilyGood_removedRowsA7
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {κ0 κ1 κ2 κ3 : Type*}
    (inst0 : Fintype κ0) (inst1 : Fintype κ1)
    (inst2 : Fintype κ2) (inst3 : Fintype κ3)
    (T0 : κ0 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T1 : κ1 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T2 : κ2 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (T3 : κ3 → Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (h0 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 0 κ0 inst0 T0)
    (h1 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 1 κ1 inst1 T1)
    (h2 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 2 κ2 inst2 T2)
    (h3 : @NormalForm.Assembly.generatedFactorRowFamilyGood i l A 3 κ3 inst3 T3)
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w : ℕ}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (hambient :
      FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b =
          FullRowRankMap.fourRowSpaceDim A)
    (hthird :
      FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4
        d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1
        deltaTail omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    NormalForm.Positive A := by
  letI : Fintype κ0 := inst0
  letI : Fintype κ1 := inst1
  letI : Fintype κ2 := inst2
  letI : Fintype κ3 := inst3
  let C0 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T0 h0.1 h0.2.2
  let C1 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T1 h1.1 h1.2.2
  let C2 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T2 h2.1 h2.2.2
  let C3 := NormalForm.Positive.fullRowRankMapOfCardIndexedRows T3 h3.1 h3.2.2
  let C : Fin 4 →
      FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
    fun s => if s = 0 then C0 else if s = 1 then C1 else if s = 2 then C2 else C3
  have hC : ∀ s : Fin 4,
      (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace := by
    intro s
    fin_cases s
    · calc
        (C 0).rowSpace = Submodule.span F2 (Set.range T0) := by
          simpa [C, C0] using
            NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T0 h0.1 h0.2.2
        _ = (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
          simpa [NormalForm.Assembly.generatedFactorRowSpace] using h0.2.1
    · calc
        (C 1).rowSpace = Submodule.span F2 (Set.range T1) := by
          simpa [C, C1] using
            NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T1 h1.1 h1.2.2
        _ = (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
          simpa [NormalForm.Assembly.generatedFactorRowSpace] using h1.2.1
    · calc
        (C 2).rowSpace = Submodule.span F2 (Set.range T2) := by
          simpa [C, C2] using
            NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T2 h2.1 h2.2.2
        _ = (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
          simpa [NormalForm.Assembly.generatedFactorRowSpace] using h2.2.1
    · calc
        (C 3).rowSpace = Submodule.span F2 (Set.range T3) := by
          simpa [C, C3] using
            NormalForm.Positive.rowSpace_fullRowRankMapOfCardIndexedRows T3 h3.1 h3.2.2
        _ = (FullRowRankMap.fourRowSpaceFactorMap A 3).rowSpace := by
          simpa [NormalForm.Assembly.generatedFactorRowSpace] using h3.2.1
  have hcards :=
    NormalForm.threewiseRemovedRows_card_decompositions R1 R2 R3 R4 hexact
  exact {
    C := C
    g := g
    rRows := Fintype.card ρ
    v := v
    d0Left := d0Left
    d0Right := d0Right
    delta1 := delta1
    deltaTail := deltaTail
    omega1 := omega1
    omega2 := omega2
    gamma := gamma
    gammaBar := gammaBar
    w := w
    sigma1 := sigma1
    sigma2 := sigma2
    sigma3 := sigma3
    sigma4 := sigma4
    phi5 := phi5
    phi6 := phi6
    psi7a := psi7a
    psi7b := psi7b
    r13 := (R1 \ R3).card
    r24 := (R4 \ R2).card
    r3 := R3.card
    r2 := R2.card
    d13 :=
      FourWiseGeneral.termOneDim (R1 \ R3).card deltaTail omega1 omega2 v
        gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5 phi6
    d42 :=
      FourWiseGeneral.termTwoDim (R4 \ R2).card deltaTail omega1 omega2 gamma
        psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1
    rowSpace_eq := hC
    d13_eq := rfl
    d42_eq := rfl
    ambient_eq := hambient
    hr13 := hcards.1
    hr24 := hcards.2
    hpsi := FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases
      f imageBasis pivotBasis
    hthird := hthird
    hsecond := hsecond }

/--
Construct the Section 5 positive-normal form from the original generated-factor
pullback data plus the Section 5.5 block-count identities.

Positive normality already supplies the original pullback data in
`NormalForm.Positive.positiveNormal_exists_originalPullbackData`; this constructor
turns that data into the final `NormalForm.Positive`, leaving only
the paper's removed-row/`A₇`/numeric normal-form identifications as inputs.
-/
noncomputable def NormalForm.Positive.positiveNormalFormOfOriginalPullbackData_removedRowsA7
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (coeffLift :
      FourCorrelation.Lemma52.SevenBlockIndex
        (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (coeffKernel :
      Fin
          (Module.finrank F2
            (LinearMap.ker
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis))) →
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
    (hEvalLI :
      LinearIndependent F2
        (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
          A hPairDis coeffLift coeffKernel))
    (hEvalSpan :
      Submodule.span F2
          (Set.range
            (NormalForm.Assembly.generatedFactorFourthPullbackEvaluatedFamily
              A hPairDis coeffLift coeffKernel)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (R1 R2 R3 R4 : Finset ρ)
    (hexact : ∀ x : ρ,
      (if x ∈ R1 then 1 else 0) + (if x ∈ R2 then 1 else 0) +
          (if x ∈ R3 then 1 else 0) + (if x ∈ R4 then 1 else 0) =
        3)
    {g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w : ℕ}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ}
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (hambient :
      FourWiseGeneral.ambientDim g (Fintype.card ρ) v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b =
          FullRowRankMap.fourRowSpaceDim A)
    (hthird :
      FourWiseGeneral.thirdInputRows g R3.card sigma1 sigma2 sigma3 sigma4
        d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g R2.card v d0Left d0Right delta1
        deltaTail omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i) :
    NormalForm.Positive A := by
  have hgood :=
    NormalForm.Assembly.generatedFactor_originalPullbackRowFamilies_good
      A hUdis hUsup coeffLift coeffKernel hEvalLI hEvalSpan
  exact NormalForm.Positive.positiveNormalFormOfRowFamilyGood_removedRowsA7
    A
    _ _ _ _
    (NormalForm.Assembly.generatedFactorFirstRowOriginalFamily A)
    (NormalForm.Assembly.generatedFactorSecondRowOriginalFamily A)
    (NormalForm.Assembly.generatedFactorThirdRowOriginalFamily A U hUsup)
    (NormalForm.Assembly.generatedFactorFourthRowOriginalFamily
      A hPairDis coeffLift coeffKernel hEvalSpan)
    hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
    R1 R2 R3 R4 hexact
    f imageBasis pivotBasis
    hambient hthird hsecond

/--
Finite index type for the three-wise removed rows `H₃`, realised as a disjoint
sum of four blocks; block `s` (zero-based) collects the rows omitted from `M_{s+1}` (hence
present in the other three matrices).  This models the paper's row lists
`r(1), r(2), r(3), r(4)` directly: every removed three-wise row is omitted from
exactly one matrix.
-/
abbrev ThreeWiseRemovedIndex (n0 n1 n2 n3 : ℕ) : Type :=
  Fin n0 ⊕ (Fin n1 ⊕ (Fin n2 ⊕ Fin n3))

/-- The zero-based matrix index (`0..3`) that a three-wise removed row is omitted from. -/
def threeWiseRemovedAbsentFrom {n0 n1 n2 n3 : ℕ} :
    ThreeWiseRemovedIndex n0 n1 n2 n3 → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

/--
The paper's row list `r(s+1)`: the three-wise removed rows present in `M_{s+1}` (`s` is
zero-based), i.e. those omitted from some matrix other than `M_{s+1}`.
-/
def threeWiseRemovedPresent {n0 n1 n2 n3 : ℕ} (s : Fin 4) :
    Finset (ThreeWiseRemovedIndex n0 n1 n2 n3) :=
  Finset.univ.filter (fun x => threeWiseRemovedAbsentFrom x ≠ s)

/-- The first row-list `r(1)` consists of the rows omitted from `M₂`, `M₃` or `M₄`. -/
def threeWiseRemovedPresent0Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
          0} ≃
      (Fin n1 ⊕ (Fin n2 ⊕ Fin n3)) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · exact Sum.inl b
    · exact Sum.inr (Sum.inl c)
    · exact Sum.inr (Sum.inr d)
  invFun y := by
    rcases y with b | c | d
    · exact ⟨Sum.inr (Sum.inl b), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl c)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr d)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · rfl
    · rfl
    · rfl
  right_inv y := by
    rcases y with b | c | d <;> rfl

/-- The second row-list `r(2)` consists of the rows omitted from `M₁`, `M₃` or `M₄`. -/
def threeWiseRemovedPresent1Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
          1} ≃
      (Fin n0 ⊕ (Fin n2 ⊕ Fin n3)) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · exact Sum.inl a
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · exact Sum.inr (Sum.inl c)
    · exact Sum.inr (Sum.inr d)
  invFun y := by
    rcases y with a | c | d
    · exact ⟨Sum.inl a, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl c)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr d)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · rfl
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · rfl
    · rfl
  right_inv y := by
    rcases y with a | c | d <;> rfl

/-- The third row-list `r(3)` consists of the rows omitted from `M₁`, `M₂` or `M₄`. -/
def threeWiseRemovedPresent2Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
          2} ≃
      (Fin n0 ⊕ (Fin n1 ⊕ Fin n3)) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · exact Sum.inl a
    · exact Sum.inr (Sum.inl b)
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · exact Sum.inr (Sum.inr d)
  invFun y := by
    rcases y with a | b | d
    · exact ⟨Sum.inl a, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inl b), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr d)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · rfl
    · rfl
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
    · rfl
  right_inv y := by
    rcases y with a | b | d <;> rfl

/-- The fourth row-list `r(4)` consists of the rows omitted from `M₁`, `M₂` or `M₃`. -/
def threeWiseRemovedPresent3Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
          3} ≃
      (Fin n0 ⊕ (Fin n1 ⊕ Fin n2)) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · exact Sum.inl a
    · exact Sum.inr (Sum.inl b)
    · exact Sum.inr (Sum.inr c)
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
  invFun y := by
    rcases y with a | b | c
    · exact ⟨Sum.inl a, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inl b), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl c)), by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        have hval := congrArg Fin.val h
        norm_num [threeWiseRemovedAbsentFrom] at hval⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | b | c | d
    · rfl
    · rfl
    · rfl
    · exact False.elim ((Finset.mem_filter.mp hx).2 rfl)
  right_inv y := by
    rcases y with a | b | c <;> rfl

/--
Each three-wise removed row is present in exactly three of the four matrices:
the pointwise `hexact` hypothesis required by the Section 5/Section 7 removed-row
bookkeeping (`NormalForm.threewiseRemovedRows_card_decompositions`).
-/
theorem threeWiseRemovedPresent_hexact {n0 n1 n2 n3 : ℕ}
    (x : ThreeWiseRemovedIndex n0 n1 n2 n3) :
    (if x ∈ threeWiseRemovedPresent 0 then 1 else 0) +
        (if x ∈ threeWiseRemovedPresent 1 then 1 else 0) +
        (if x ∈ threeWiseRemovedPresent 2 then 1 else 0) +
        (if x ∈ threeWiseRemovedPresent 3 then 1 else 0) = 3 := by
  have h01 : (0 : Fin 4) ≠ 1 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h02 : (0 : Fin 4) ≠ 2 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h03 : (0 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h12 : (1 : Fin 4) ≠ 2 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h13 : (1 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h23 : (2 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have mem_present (y : ThreeWiseRemovedIndex n0 n1 n2 n3) (s : Fin 4) :
      y ∈ threeWiseRemovedPresent s ↔ threeWiseRemovedAbsentFrom y ≠ s := by
    simp only [threeWiseRemovedPresent, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [mem_present]
  rcases x with a | a | a | a <;>
    simp [threeWiseRemovedAbsentFrom, h01, h02, h03, h12, h13, h23]

@[simp] theorem card_threeWiseRemovedIndex (n0 n1 n2 n3 : ℕ) :
    Fintype.card (ThreeWiseRemovedIndex n0 n1 n2 n3) = n0 + n1 + n2 + n3 := by
  simp only [ThreeWiseRemovedIndex, Fintype.card_sum, Fintype.card_fin]
  ring

/--
Paper row-count decompositions `|r| = |r(3)| + |r(1) \ r(3)|` and
`|r| = |r(2)| + |r(4) \ r(2)|` for the concrete three-wise removed-row index,
obtained from `threeWiseRemovedPresent_hexact` via the Section 5/Section 7
finite bookkeeping lemma.  These are exactly the `hr13`/`hr24` identities the
normal-form record stores.
-/
theorem threeWiseRemovedPresent_card_decompositions {n0 n1 n2 n3 : ℕ} :
    Fintype.card (ThreeWiseRemovedIndex n0 n1 n2 n3) =
        (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
            2).card +
          (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 0 \
            threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
              2).card ∧
      Fintype.card (ThreeWiseRemovedIndex n0 n1 n2 n3) =
        (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
            1).card +
          (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 3 \
            threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
              1).card :=
  NormalForm.threewiseRemovedRows_card_decompositions
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 0)
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 1)
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 2)
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 3)
    threeWiseRemovedPresent_hexact

/--
Explicit cardinality of a three-wise removed-row row list `r(s+1)`: it counts all
blocks except the one omitted from `M_{s+1}`.
-/
theorem threeWiseRemovedPresent_card {n0 n1 n2 n3 : ℕ} (s : Fin 4) :
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) s).card =
      (if (0 : Fin 4) = s then 0 else n0) + (if (1 : Fin 4) = s then 0 else n1) +
      (if (2 : Fin 4) = s then 0 else n2) +
        (if (3 : Fin 4) = s then 0 else n3) := by
  have h01 : (0 : Fin 4) ≠ 1 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h02 : (0 : Fin 4) ≠ 2 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h03 : (0 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h12 : (1 : Fin 4) ≠ 2 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h13 : (1 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have h23 : (2 : Fin 4) ≠ 3 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num at hval
  have hsval : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
  rcases hsval with hs | hs | hs | hs
  · have hs' : s = 0 := Fin.ext hs
    subst s
    rw [← Fintype.card_coe]
    rw [Fintype.card_congr threeWiseRemovedPresent0Equiv]
    simp
    omega
  · have hs' : s = 1 := Fin.ext hs
    subst s
    rw [← Fintype.card_coe]
    rw [Fintype.card_congr threeWiseRemovedPresent1Equiv]
    simp [h01]
    omega
  · have hs' : s = 2 := Fin.ext hs
    subst s
    rw [← Fintype.card_coe]
    rw [Fintype.card_congr threeWiseRemovedPresent2Equiv]
    simp [h02, h12]
    omega
  · have hs' : s = 3 := Fin.ext hs
    subst s
    rw [← Fintype.card_coe]
    rw [Fintype.card_congr threeWiseRemovedPresent3Equiv]
    simp [h03, h13, h23]
    omega

/--
The paper difference block `r(1) \ r(3)` is exactly the three-wise block
omitted from matrix `3` (zero-based index `2`).
-/
def threeWiseRemovedPresent0Sdiff2Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2)
          (n3 := n3) 0 \
          threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
            2)} ≃
      Fin n2 where
  toFun x := by
    rcases x with ⟨x, hx⟩
    have hx' := Finset.mem_sdiff.mp hx
    have habs : threeWiseRemovedAbsentFrom x = 2 := by
      by_contra hne
      exact hx'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rcases x with a | b | c | d
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · exact c
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
  invFun c := by
    refine ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · intro hmem
      exact (Finset.mem_filter.mp hmem).2 rfl
  left_inv x := by
    rcases x with ⟨x, hx⟩
    have hx' := Finset.mem_sdiff.mp hx
    have habs : threeWiseRemovedAbsentFrom x = 2 := by
      by_contra hne
      exact hx'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rcases x with a | b | c | d <;>
      try
        have hval := congrArg Fin.val habs
        norm_num [threeWiseRemovedAbsentFrom] at hval
    rfl
  right_inv c := rfl

/--
The paper difference block `r(4) \ r(2)` is exactly the three-wise block
omitted from matrix `2` (zero-based index `1`).
-/
def threeWiseRemovedPresent3Sdiff1Equiv {n0 n1 n2 n3 : ℕ} :
    {x : ThreeWiseRemovedIndex n0 n1 n2 n3 //
        x ∈ (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2)
          (n3 := n3) 3 \
          threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
            1)} ≃
      Fin n1 where
  toFun x := by
    rcases x with ⟨x, hx⟩
    have hx' := Finset.mem_sdiff.mp hx
    have habs : threeWiseRemovedAbsentFrom x = 1 := by
      by_contra hne
      exact hx'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rcases x with a | b | c | d
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · exact b
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · have hval := congrArg Fin.val habs
      norm_num [threeWiseRemovedAbsentFrom] at hval
  invFun b := by
    refine ⟨Sum.inr (Sum.inl b), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      norm_num [threeWiseRemovedAbsentFrom] at hval
    · intro hmem
      exact (Finset.mem_filter.mp hmem).2 rfl
  left_inv x := by
    rcases x with ⟨x, hx⟩
    have hx' := Finset.mem_sdiff.mp hx
    have habs : threeWiseRemovedAbsentFrom x = 1 := by
      by_contra hne
      exact hx'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rcases x with a | b | c | d <;>
      try
        have hval := congrArg Fin.val habs
        norm_num [threeWiseRemovedAbsentFrom] at hval
    rfl
  right_inv b := rfl

/--
Explicit paper `|r(1) \ r(3)|` count for the concrete three-wise removed-row
index: it is exactly the block of rows omitted from matrix `3` (zero-based
index `2`).
-/
theorem threeWiseRemovedPresent_card_sdiff_0_2 {n0 n1 n2 n3 : ℕ} :
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 0 \
      threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        2).card = n2 := by
  have hdecomp := (threeWiseRemovedPresent_card_decompositions
    (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)).1
  have htotal :
      Fintype.card (ThreeWiseRemovedIndex n0 n1 n2 n3) = n0 + n1 + n2 + n3 := by
    rw [card_threeWiseRemovedIndex]
  have hthird :
      (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        2).card = n0 + n1 + n3 := by
    rw [threeWiseRemovedPresent_card]
    simp
  omega

/--
Explicit paper `|r(4) \ r(2)|` count for the concrete three-wise removed-row
index: it is exactly the block of rows omitted from matrix `2` (zero-based
index `1`).
-/
theorem threeWiseRemovedPresent_card_sdiff_3_1 {n0 n1 n2 n3 : ℕ} :
    (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3) 3 \
      threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        1).card = n1 := by
  have hdecomp := (threeWiseRemovedPresent_card_decompositions
    (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)).2
  have htotal :
      Fintype.card (ThreeWiseRemovedIndex n0 n1 n2 n3) = n0 + n1 + n2 + n3 := by
    rw [card_threeWiseRemovedIndex]
  have hsecond :
      (threeWiseRemovedPresent (n0 := n0) (n1 := n1) (n2 := n2) (n3 := n3)
        1).card = n0 + n2 + n3 := by
    rw [threeWiseRemovedPresent_card]
    simp
  omega

end Grassmann.Pseudorandom
