import Grassmann.Pseudorandom.FinePartition.Partition

/-!
# Lemma A.3: peeling steps and the terminal cases

Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), used in §5.4 to produce the families `A₈ … A₁₁` of basis (19), puts
a subspace `W ⊆ P × Q` into a fine triangular normal form (`FinePartition.TriangularPartition`)
by repeatedly splitting off a block of rows with fresh `P` or fresh `Q` coordinates. This file
proves the two splitting steps, each with a strict decrease of `finrank`
(`peelStepP_finrank_lt`, `peelStepQ_finrank_lt`), and constructs the triangular partition in the
two terminal cases: balanced `W`, with `finrank W_P = finrank W_Q`
(`fineTriangular_of_balanced`), and `W ⊆ 0 × Q` (`fineTriangular_of_pureQ`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

variable {R : Type u} {P : Type v} {Q : Type w}
variable [Ring R] [AddCommGroup P] [AddCommGroup Q]
variable [Module R P] [Module R Q]

section LemmaA3FinePartition

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-!
### Splitting off one `Δ₁` or `Δtail` block, with `finrank` descent

The two lemmas below combine the direct-sum split of one step
(`step_isInternalDirectSum` and its symmetric form) with the `finrank` decrease
(`residual_finrank_lt`): given one fresh graph block (`P`-fresh for `Δ₁`/`A₈`, `Q`-fresh for
`Δtail`/`A₉`), they produce the block, the internal direct-sum split, and a strictly smaller
residual. These are the inductive steps of the well-founded recursion behind the Lemma A.3
triangular partition. -/

/--
**Splitting off one `P`-fresh `Δ₁` block.**

Given a residual `W`, a subspace `S ⊆ P`, and a nonempty `P`-fresh graph block `gv` in `W`
(`A₈`: first coordinates `p_i`, independent, disjoint from `S`, spanning `W_P` modulo `S`), the
residual `W' = W ⊓ (S ×ˢ ⊤)` is an internal complement of `Span(gv)` in `W`,
`W = Span(gv) ⊕ W'`, and `finrank W' < finrank W`. Built from `step_isInternalDirectSum` and
`residual_finrank_lt`. -/
theorem peelStepP_finrank_lt
    [FiniteDimensional K (P × Q)] {κ : Type*}
    (S : Submodule K P) (W : Submodule K (P × Q)) (gv : κ → P × Q)
    (hne : Nonempty κ)
    (hgvW : ∀ k, gv k ∈ W)
    (hp_li : LinearIndependent K (fun k => (gv k).1))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).1))) S)
    (hfst_cover : ∀ w ∈ W,
      (w.1) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).1))) :
    Disjoint (Submodule.span K (Set.range gv)) (W ⊓ (S.prod (⊤ : Submodule K Q))) ∧
      Submodule.span K (Set.range gv) ⊔ (W ⊓ (S.prod (⊤ : Submodule K Q))) = W ∧
      finrank K ↥(W ⊓ (S.prod (⊤ : Submodule K Q))) < finrank K ↥W := by
  classical
  have hstep :=
    step_isInternalDirectSum S W gv hgvW hp_li hdis hfst_cover
  refine ⟨hstep.1, hstep.2, ?_⟩
  -- The peeled block has positive dimension (nonempty independent first coords).
  have hpos : 0 < finrank K ↥(Submodule.span K (Set.range gv)) := by
    have hgv_li : LinearIndependent K gv :=
      LinearIndependent.of_comp (LinearMap.fst K P Q)
        (by
          have hfun : (LinearMap.fst K P Q) ∘ gv = fun k => (gv k).1 := by funext k; rfl
          rw [hfun]; exact hp_li)
    obtain ⟨k₀⟩ := hne
    have hmem : gv k₀ ∈ Submodule.span K (Set.range gv) := Submodule.subset_span ⟨k₀, rfl⟩
    have hne0 : (⟨gv k₀, hmem⟩ : ↥(Submodule.span K (Set.range gv))) ≠ 0 := by
      intro hz
      have : gv k₀ = 0 := by simpa using congrArg (Submodule.subtype _) hz
      exact (hgv_li.ne_zero k₀) this
    have : Nontrivial ↥(Submodule.span K (Set.range gv)) := nontrivial_of_ne _ 0 hne0
    exact Module.finrank_pos
  exact residual_finrank_lt W (W ⊓ (S.prod (⊤ : Submodule K Q)))
    (Submodule.span K (Set.range gv)) hstep.1 hstep.2 hpos

/--
**Splitting off one `Q`-fresh `Δtail` block.**

The mirror image of `peelStepP_finrank_lt`: given a residual `W`, a subspace `S ⊆ Q`, and a
nonempty `Q`-fresh graph block `gv` in `W` (`A₉`: second coordinates `q_j + σ(p_later)` with
independent fresh `Q`-coordinates, disjoint from `S`, spanning `W_Q` modulo `S`), the residual
`W' = W ⊓ (⊤ ×ˢ S)` is an internal complement of `Span(gv)` in `W` with
`finrank W' < finrank W`. Built from `stepSymm_isInternalDirectSum` and `residual_finrank_lt`. -/
theorem peelStepQ_finrank_lt
    [FiniteDimensional K (P × Q)] {κ : Type*}
    (S : Submodule K Q) (W : Submodule K (P × Q)) (gv : κ → P × Q)
    (hne : Nonempty κ)
    (hgvW : ∀ k, gv k ∈ W)
    (hq_li : LinearIndependent K (fun k => (gv k).2))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).2))) S)
    (hsnd_cover : ∀ w ∈ W,
      (w.2) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).2))) :
    Disjoint (Submodule.span K (Set.range gv))
        (W ⊓ ((⊤ : Submodule K P).prod S)) ∧
      Submodule.span K (Set.range gv) ⊔ (W ⊓ ((⊤ : Submodule K P).prod S)) = W ∧
      finrank K ↥(W ⊓ ((⊤ : Submodule K P).prod S)) < finrank K ↥W := by
  classical
  have hstep :=
    stepSymm_isInternalDirectSum S W gv hgvW hq_li hdis hsnd_cover
  refine ⟨hstep.1, hstep.2, ?_⟩
  have hpos : 0 < finrank K ↥(Submodule.span K (Set.range gv)) := by
    have hgv_li : LinearIndependent K gv :=
      LinearIndependent.of_comp (LinearMap.snd K P Q)
        (by
          have hfun : (LinearMap.snd K P Q) ∘ gv = fun k => (gv k).2 := by funext k; rfl
          rw [hfun]; exact hq_li)
    obtain ⟨k₀⟩ := hne
    have hmem : gv k₀ ∈ Submodule.span K (Set.range gv) := Submodule.subset_span ⟨k₀, rfl⟩
    have hne0 : (⟨gv k₀, hmem⟩ : ↥(Submodule.span K (Set.range gv))) ≠ 0 := by
      intro hz
      have : gv k₀ = 0 := by simpa using congrArg (Submodule.subtype _) hz
      exact (hgv_li.ne_zero k₀) this
    have : Nontrivial ↥(Submodule.span K (Set.range gv)) := nontrivial_of_ne _ 0 hne0
    exact Module.finrank_pos
  exact residual_finrank_lt W (W ⊓ ((⊤ : Submodule K P).prod S))
    (Submodule.span K (Set.range gv)) hstep.1 hstep.2 hpos

/--
**The Lemma A.3 triangular partition for a balanced `W`.**

If `finrank W_P = finrank W_Q` (the terminal case of the general recursion), `W` has a triangular
partition with `Δ₁` and `Δtail` empty: `W` splits as the diagonal graph block `A₁₀` over
`Ω₁ ⊕ Ω₂` plus the pure-`Q` block `A₁₁` over the same `Ω₂` (the `Ω₂` tie), as given by
`terminal_omegaPartition`. The matched bases `pBasis`, `qBasis` of `P` and `Q` over the common
index `ι = Δ₀ ⊕ Ω₁ ⊕ Ω₂` are obtained from the bases `pΩ`, `qΩ` of `terminal_omegaPartition` and
bases of complements; the displayed `A₁₀`/`A₁₁` forms hold by construction. -/
theorem fineTriangular_of_balanced
    [FiniteDimensional K (P × Q)] (hPQ : finrank K P = finrank K Q)
    (W : Submodule K (P × Q))
    (hbal : finrank K ↥(W.map (LinearMap.fst K P Q)) =
      finrank K ↥(W.map (LinearMap.snd K P Q))) :
    ∃ H : TriangularPartition (K := K) (P := P) (Q := Q) hPQ W,
      IsEmpty H.delta1 ∧ IsEmpty H.deltaTail := by
  classical
  obtain ⟨omega1, omega2, hfΩ1, hfΩ2, pΩ, qΩ, wB, hpΩ_li, hpΩ_span, hqΩ_li,
      _, ha10, ha11_fst, ha11_snd⟩ :=
    terminal_omegaPartition (K := K) W hbal
  have : Fintype omega1 := hfΩ1
  have : Fintype omega2 := hfΩ2
  have : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  -- === Full matched `P`-basis: `pΩ` (active, spans `W_P`) ⊕ a `Δ₀` complement. ===
  set WP : Submodule K P := W.map (LinearMap.fst K P Q) with hWP
  obtain ⟨WPc, hWPc⟩ := Submodule.exists_isCompl WP
  let δ₀B := Basis.ofVectorSpace K WPc
  let delta0 : Type (max v w) := ULift.{w} (Basis.ofVectorSpaceIndex K WPc)
  let eδ₀ : delta0 ≃ Basis.ofVectorSpaceIndex K WPc := Equiv.ulift
  have : Fintype (Basis.ofVectorSpaceIndex K WPc) :=
    FiniteDimensional.fintypeBasisIndex δ₀B
  have : Fintype delta0 := Fintype.ofEquiv _ eδ₀.symm
  let δ₀v : delta0 → P := fun j => ((δ₀B (eδ₀ j) : WPc) : P)
  have hδ₀_li : LinearIndependent K δ₀v := by
    have h := (δ₀B.linearIndependent).map' WPc.subtype (by simp)
    exact h.comp eδ₀ eδ₀.injective
  have hδ₀_span : Submodule.span K (Set.range δ₀v) = WPc := by
    have hcomp : Set.range δ₀v = WPc.subtype '' (Set.range δ₀B) := by
      rw [show δ₀v = (fun i => ((δ₀B i : WPc) : P)) ∘ eδ₀ from rfl, Set.range_comp,
        eδ₀.surjective.range_eq, Set.image_univ, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, δ₀B.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- Glue `pΩ` (spanning `WP`) with the `Δ₀` complement basis to a full `P`-basis.
  let pFam : ((omega1 ⊕ omega2) ⊕ delta0) → P := Sum.elim pΩ δ₀v
  have hpFam_li : LinearIndependent K pFam := by
    apply LinearIndependent.sum_type hpΩ_li hδ₀_li
    rw [hpΩ_span, hδ₀_span]; exact hWPc.disjoint
  have hpFam_span : Submodule.span K (Set.range pFam) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hpΩ_span, hδ₀_span]
    exact hWPc.sup_eq_top
  let pBasis0 : Module.Basis ((omega1 ⊕ omega2) ⊕ delta0) K P :=
    Basis.mk hpFam_li (by rw [hpFam_span])
  -- === Full matched `Q`-basis: `qΩ` (on `Ω₂`) ⊕ a complement of `span qΩ` in `Q`. ===
  set QΩ : Submodule K Q := Submodule.span K (Set.range qΩ) with hQΩ
  obtain ⟨QΩc, hQΩc⟩ := Submodule.exists_isCompl QΩ
  let γB := Basis.ofVectorSpace K QΩc
  have : Fintype (Basis.ofVectorSpaceIndex K QΩc) :=
    FiniteDimensional.fintypeBasisIndex γB
  let γv : Basis.ofVectorSpaceIndex K QΩc → Q := fun j => ((γB j : QΩc) : Q)
  have hγ_li : LinearIndependent K γv :=
    (γB.linearIndependent).map' QΩc.subtype (by simp)
  have hγ_span : Submodule.span K (Set.range γv) = QΩc := by
    have hcomp : Set.range γv = QΩc.subtype '' (Set.range γB) := by
      rw [← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, γB.span_eq, Submodule.map_top, Submodule.range_subtype]
  let qFam : (omega2 ⊕ Basis.ofVectorSpaceIndex K QΩc) → Q := Sum.elim qΩ γv
  have hqFam_li : LinearIndependent K qFam := by
    apply LinearIndependent.sum_type hqΩ_li hγ_li
    have : Submodule.span K (Set.range qΩ) = QΩ := rfl
    rw [this, hγ_span]; exact hQΩc.disjoint
  have hqFam_span : Submodule.span K (Set.range qFam) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hγ_span]
    have : Submodule.span K (Set.range qΩ) = QΩ := rfl
    rw [this]; exact hQΩc.sup_eq_top
  let qBasis0 : Module.Basis (omega2 ⊕ Basis.ofVectorSpaceIndex K QΩc) K Q :=
    Basis.mk hqFam_li (by rw [hqFam_span])
  -- === Common index `ι = Δ₀ ⊕ (Ω₁ ⊕ Ω₂)` and the matched reindexed bases. ===
  let ι : Type (max v w) := delta0 ⊕ (omega1 ⊕ omega2)
  have : Fintype ι := inferInstance
  -- Reindex `pBasis0` (`(Ω₁⊕Ω₂)⊕Δ₀`) onto `ι = Δ₀ ⊕ (Ω₁⊕Ω₂)`.
  let ePι : ι ≃ (omega1 ⊕ omega2) ⊕ delta0 :=
    (Equiv.sumComm delta0 (omega1 ⊕ omega2))
  let pBasis : Module.Basis ι K P := pBasis0.reindex ePι.symm
  -- `card` of the `Q`-complement index equals `card (Δ₀ ⊕ Ω₁)` (balanced bases).
  have hcardQ : Fintype.card (Basis.ofVectorSpaceIndex K QΩc) =
      Fintype.card (delta0 ⊕ omega1) := by
    have hP : Fintype.card ((omega1 ⊕ omega2) ⊕ delta0) = finrank K P :=
      (finrank_eq_card_basis pBasis0).symm
    have hQ : Fintype.card (omega2 ⊕ Basis.ofVectorSpaceIndex K QΩc) = finrank K Q :=
      (finrank_eq_card_basis qBasis0).symm
    simp only [Fintype.card_sum] at hP hQ ⊢
    omega
  -- Any equivalence `Δ₀ ⊕ Ω₁ ≃ Q-complement index` (the two have the same cardinality).
  let eQc : (delta0 ⊕ omega1) ≃ Basis.ofVectorSpaceIndex K QΩc :=
    (Fintype.equivOfCardEq hcardQ.symm)
  -- Reindex `qBasis0` (`Ω₂ ⊕ Q-complement`) onto `ι = Δ₀ ⊕ (Ω₁ ⊕ Ω₂)`.
  let eQι : ι ≃ omega2 ⊕ Basis.ofVectorSpaceIndex K QΩc :=
    (Equiv.sumCongr (Equiv.refl delta0) (Equiv.sumComm omega1 omega2)).trans
      ((Equiv.sumAssoc delta0 omega2 omega1).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm delta0 omega2) (Equiv.refl omega1)).trans
          ((Equiv.sumAssoc omega2 delta0 omega1).trans
            (Equiv.sumCongr (Equiv.refl omega2) eQc))))
  let qBasis : Module.Basis ι K Q := qBasis0.reindex eQι.symm
  -- The five-way partition (with empty `Δ₁`, `Δtail`).
  let partition : ι ≃ ((((delta0 ⊕ PEmpty.{max v w + 1}) ⊕ PEmpty.{max v w + 1})
      ⊕ omega1) ⊕ omega2) :=
    (Equiv.sumAssoc delta0 omega1 omega2).symm.trans
      (Equiv.sumCongr
        ((Equiv.sumCongr (Equiv.sumEmpty delta0 _).symm (Equiv.refl omega1)).trans
          (Equiv.sumCongr (Equiv.sumEmpty _ _).symm (Equiv.refl omega1)))
        (Equiv.refl omega2))
  -- Reindex `wB` (`(Ω₁⊕Ω₂)⊕Ω₂`) onto the target wBasis index shape.
  let ew : ((((PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1}) ⊕ (omega1 ⊕ omega2)) ⊕ omega2))
      ≃ ((omega1 ⊕ omega2) ⊕ omega2) :=
    Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.sumEmpty PEmpty.{max v w + 1} PEmpty.{max v w + 1})
        (Equiv.refl (omega1 ⊕ omega2))).trans (Equiv.emptySum _ _))
      (Equiv.refl omega2)
  let wBasis : Module.Basis ((((PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1})
      ⊕ (omega1 ⊕ omega2)) ⊕ omega2)) K ↥W := wB.reindex ew.symm
  -- `wBasis` agrees with `wB` on its two displayed blocks.
  have hwBasis_inl : ∀ i : omega1 ⊕ omega2,
      ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q) = (wB (Sum.inl i) : ↥W) := by
    intro i; simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    congr 1
  have hwBasis_inr : ∀ j : omega2,
      ((wBasis (Sum.inr j) : ↥W) : P × Q) = (wB (Sum.inr j) : ↥W) := by
    intro j; simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    congr 1
  -- `pBasis` at the active `ι`-positions equals `pΩ`.
  have hpBasis_active : ∀ i : omega1 ⊕ omega2,
      pBasis (Sum.inr i) = pΩ i := by
    intro i
    have he : ePι.symm.symm (Sum.inr i) = Sum.inl i := rfl
    simp only [pBasis, Module.Basis.reindex_apply, he, pBasis0, Basis.mk_apply]
    rfl
  -- `qBasis` at the `Ω₂` `ι`-position equals `qΩ`.
  have hqBasis_omega2 : ∀ j : omega2,
      qBasis (Sum.inr (Sum.inr j)) = qΩ j := by
    intro j
    have he : eQι.symm.symm (Sum.inr (Sum.inr j)) = Sum.inl j := rfl
    simp only [qBasis, Module.Basis.reindex_apply, he, qBasis0, Basis.mk_apply]
    rfl
  refine ⟨{
    ι := ι
    pBasis := pBasis
    qBasis := qBasis
    delta0 := delta0
    delta1 := PEmpty
    deltaTail := PEmpty
    omega1 := omega1
    omega2 := omega2
    partition := partition
    wBasis := wBasis
    a8_fst := fun i => i.elim
    a9_snd := fun j => j.elim
    a10_fst := ?_
    a11_fst := ?_
    a11_snd := ?_
    hWP_le := ?_
    a9_fst_mem_tailOmega := fun j => j.elim }, ?_, ?_⟩
  · -- A₁₀: first coordinate is `pBasis` at the active index.
    intro i
    rw [hwBasis_inl i, ha10 i]
    have hpart : partition.symm
        (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i) = Sum.inr i := by
      cases i with
      | inl o => simp only [partition, Sum.elim_inl]; rfl
      | inr o => simp only [partition, Sum.elim_inr]; rfl
    rw [hpart, hpBasis_active i]
  · -- A₁₁: first coordinate vanishes.
    intro j
    rw [hwBasis_inr j, ha11_fst j]
  · -- A₁₁ Ω₂ tie: second coordinate is `qBasis` at the `Ω₂` index.
    intro j
    rw [hwBasis_inr j, ha11_snd j]
    have hpart : partition.symm (Sum.inr j) = Sum.inr (Sum.inr j) := by
      simp only [partition]; rfl
    rw [hpart, hqBasis_omega2 j]
  · -- `W_P = span pΩ` lies in the span of the matched `P`-basis vectors outside `Δ₀`: each
    -- `pΩ i` (`i : Ω₁⊕Ω₂`) is the vector at the `Ω₁` or `Ω₂` index, and the empty `Δ₁`, `Δtail`
    -- contribute nothing.
    rw [← hWP, ← hpΩ_span]
    apply Submodule.span_mono
    -- The non-`Δ₀` family at the `Ω₁`/`Ω₂` index equals `pΩ` there.
    have hfam : ∀ i : omega1 ⊕ omega2,
        pBasis (partition.symm
          (Sum.elim
            (Sum.elim
              (Sum.elim
                (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                (fun j => Sum.inl (Sum.inl (Sum.inr j))))
              (fun o => Sum.inl (Sum.inr o)))
            (fun o => Sum.inr o)
            (Sum.elim
              (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i :
              ((PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1}) ⊕ omega1) ⊕ omega2)))
          = pΩ i := by
      intro i
      cases i with
      | inl o =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hpart : partition.symm (Sum.inl (Sum.inr o)) = Sum.inr (Sum.inl o) := by
          simp only [partition]; rfl
        rw [hpart, hpBasis_active (Sum.inl o)]
      | inr o =>
        simp only [Sum.elim_inr]
        have hpart : partition.symm (Sum.inr o) = Sum.inr (Sum.inr o) := by
          simp only [partition]; rfl
        rw [hpart, hpBasis_active (Sum.inr o)]
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i, hfam i⟩
  · -- `Δ₁` is empty.
    exact inferInstanceAs (IsEmpty PEmpty)
  · -- `Δtail` is empty.
    exact inferInstanceAs (IsEmpty PEmpty)

/--
**The Lemma A.3 triangular partition for `W ⊆ 0 × Q`.**

If `W ⊆ {0} ×ˢ Q` (i.e. `W_P = ⊥`), every vector of `W` is `(0, q)`. A basis of `W` then has the
`A₉`/`Δtail` displayed form `q_j + σ(p_later)` with zero correction, so `W` has a triangular
partition with `Δ₁ = Ω₁ = Ω₂ = ∅` and `Δtail` indexed by a basis of `W`. The matched `qBasis`
extends the second coordinates of that basis (independent because the second projection is
injective on `W`) by a basis of a complement of `W_Q`; the matched `pBasis` is any basis of `P`
over the same index, which has the right cardinality by `hPQ`. -/
theorem fineTriangular_of_pureQ
    [FiniteDimensional K (P × Q)] (hPQ : finrank K P = finrank K Q)
    (W : Submodule K (P × Q))
    (hpure : W ≤ (⊥ : Submodule K P).prod (⊤ : Submodule K Q)) :
    Nonempty (TriangularPartition (K := K) (P := P) (Q := Q) hPQ W) := by
  classical
  have : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  -- Every vector of `W` has vanishing first coordinate.
  have hW1 : ∀ w : ↥W, ((w : P × Q)).1 = 0 := by
    intro w
    have : (w : P × Q) ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := hpure w.2
    simpa using this.1
  -- A basis `bW` of `W`, its index `ιW` (already in `Type (max v w)`).
  let ιW : Type (max v w) := Module.Free.ChooseBasisIndex K ↥W
  have : Fintype ιW := Module.Free.ChooseBasisIndex.fintype K ↥W
  let bW : Module.Basis ιW K ↥W := Module.Free.chooseBasis K ↥W
  -- The pure-`Q` pivots `qFresh i = (bW i).2`.
  let qFresh : ιW → Q := fun i => ((bW i : ↥W) : P × Q).2
  -- The second projection is injective on `W` (first coordinate vanishes), so `qFresh` is
  -- independent.
  have hsndInj : Function.Injective (fun w : ↥W => ((w : P × Q)).2) := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext ((hW1 a).trans (hW1 b).symm) hab
  have hqFresh_li : LinearIndependent K qFresh := by
    have hcomp : qFresh = (fun w : ↥W => ((w : P × Q)).2) ∘ bW := by
      funext i; rfl
    rw [hcomp]
    exact (bW.linearIndependent).map'
      (LinearMap.comp (LinearMap.snd K P Q) W.subtype)
      (by
        rw [LinearMap.ker_eq_bot]
        intro a b hab
        exact hsndInj hab)
  -- Span of `qFresh` and its complement `QΩc` in `Q`.
  set WQ : Submodule K Q := Submodule.span K (Set.range qFresh) with hWQ
  obtain ⟨QΩc, hQΩc⟩ := Submodule.exists_isCompl WQ
  let γB := Basis.ofVectorSpace K QΩc
  have : Fintype (Basis.ofVectorSpaceIndex K QΩc) :=
    FiniteDimensional.fintypeBasisIndex γB
  let γidx : Type (max v w) := ULift.{v} (Basis.ofVectorSpaceIndex K QΩc)
  let eγ : γidx ≃ Basis.ofVectorSpaceIndex K QΩc := Equiv.ulift
  have : Fintype γidx := Fintype.ofEquiv _ eγ.symm
  let γv : γidx → Q := fun j => ((γB (eγ j) : QΩc) : Q)
  have hγ_li : LinearIndependent K γv := by
    have h := (γB.linearIndependent).map' QΩc.subtype (by simp)
    exact h.comp eγ eγ.injective
  have hγ_span : Submodule.span K (Set.range γv) = QΩc := by
    have hcomp : Set.range γv = QΩc.subtype '' (Set.range γB) := by
      rw [show γv = (fun i => ((γB i : QΩc) : Q)) ∘ eγ from rfl, Set.range_comp,
        eγ.surjective.range_eq, Set.image_univ, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, γB.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- The matched `Q`-basis: `qFresh` (the `Δtail` pivots) ⊕ the complement.
  let qFam : (ιW ⊕ γidx) → Q := Sum.elim qFresh γv
  have hqFam_li : LinearIndependent K qFam := by
    apply LinearIndependent.sum_type hqFresh_li hγ_li
    rw [show Submodule.span K (Set.range qFresh) = WQ from rfl, hγ_span]
    exact hQΩc.disjoint
  have hqFam_span : Submodule.span K (Set.range qFam) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union,
      show Submodule.span K (Set.range qFresh) = WQ from rfl, hγ_span]
    exact hQΩc.sup_eq_top
  let qBasis : Module.Basis (ιW ⊕ γidx) K Q := Basis.mk hqFam_li (by rw [hqFam_span])
  -- The matched `P`-basis over the same index `ι` (of cardinality `finrank P` by `hPQ`).
  let ι : Type (max v w) := ιW ⊕ γidx
  have : Fintype ι := inferInstance
  have hcardι : Fintype.card ι = finrank K P := by
    have hQ : finrank K Q = Fintype.card ι := finrank_eq_card_basis qBasis
    rw [hPQ, hQ]
  let pBasis0 := Module.Free.chooseBasis K P
  have : Fintype (Module.Free.ChooseBasisIndex K P) :=
    Module.Free.ChooseBasisIndex.fintype K P
  have hcardP : Fintype.card (Module.Free.ChooseBasisIndex K P) = Fintype.card ι := by
    rw [hcardι, ← finrank_eq_card_basis pBasis0]
  let ePι : ι ≃ Module.Free.ChooseBasisIndex K P := Fintype.equivOfCardEq hcardP.symm
  let pBasis : Module.Basis ι K P := pBasis0.reindex ePι.symm
  -- The five-way partition with `Δtail = ιW`, `Δ₀ = γidx`, others empty.
  let partition : ι ≃ ((((γidx ⊕ PEmpty.{max v w + 1}) ⊕ ιW)
      ⊕ PEmpty.{max v w + 1}) ⊕ PEmpty.{max v w + 1}) :=
    (Equiv.sumComm ιW γidx).trans
      ((Equiv.sumCongr (Equiv.sumEmpty γidx PEmpty.{max v w + 1}).symm (Equiv.refl ιW)).trans
        ((Equiv.sumEmpty ((γidx ⊕ PEmpty.{max v w + 1}) ⊕ ιW)
          PEmpty.{max v w + 1}).symm.trans
          (Equiv.sumEmpty (((γidx ⊕ PEmpty.{max v w + 1}) ⊕ ιW)
            ⊕ PEmpty.{max v w + 1}) PEmpty.{max v w + 1}).symm))
  -- Reindex `bW` onto the target `wBasis` index `((∅⊕ιW)⊕(∅⊕∅))⊕∅ ≃ ιW`.
  let ew : (((PEmpty.{max v w + 1} ⊕ ιW) ⊕ (PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1}))
      ⊕ PEmpty.{max v w + 1}) ≃ ιW :=
    (Equiv.sumEmpty _ PEmpty.{max v w + 1}).trans
      ((Equiv.sumEmpty _ (PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1})).trans
        (Equiv.emptySum PEmpty.{max v w + 1} ιW))
  let wBasis : Module.Basis (((PEmpty.{max v w + 1} ⊕ ιW)
      ⊕ (PEmpty.{max v w + 1} ⊕ PEmpty.{max v w + 1})) ⊕ PEmpty.{max v w + 1}) K ↥W :=
    bW.reindex ew.symm
  -- `wBasis` at a `Δtail`-index reads off `bW`.
  have hwBasis_tail : ∀ i : ιW,
      ((wBasis (Sum.inl (Sum.inl (Sum.inr i))) : ↥W) : P × Q) = (bW i : ↥W) := by
    intro i; simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    congr 1
  -- `qBasis` at the `Δtail` `ι`-position equals `qFresh`.
  have hqBasis_tail : ∀ i : ιW, qBasis (Sum.inl i) = qFresh i := by
    intro i; simp only [qBasis, Basis.mk_apply, qFam, Sum.elim_inl]
  refine ⟨{
    ι := ι
    pBasis := pBasis
    qBasis := qBasis
    delta0 := γidx
    delta1 := PEmpty
    deltaTail := ιW
    omega1 := PEmpty
    omega2 := PEmpty
    partition := partition
    wBasis := wBasis
    a8_fst := fun i => i.elim
    a9_snd := ?_
    a10_fst := fun i => i.rec (fun o => o.elim) (fun o => o.elim)
    a11_fst := fun j => j.elim
    a11_snd := fun j => j.elim
    hWP_le := ?_
    a9_fst_mem_tailOmega := ?_ }⟩
  · -- A₉: second coordinate is `qBasis` at the `Δtail` index.
    intro i
    rw [hwBasis_tail i]
    have hpart : partition.symm (Sum.inl (Sum.inl (Sum.inr i))) = Sum.inl i := by
      simp only [partition]; rfl
    rw [hpart, hqBasis_tail i]
  · -- `W` lies in `0 × Q`, so `W_P = ⊥`.
    have hWPbot : W.map (LinearMap.fst K P Q) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨w, hw, rfl⟩
      exact hW1 ⟨w, hw⟩
    rw [hWPbot]; exact bot_le
  · -- `W` lies in `0 × Q`, so every `A₉` first coordinate is `0`.
    intro j
    have h0 : ((wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).1 = 0 := by
      rw [hwBasis_tail j]; exact hW1 (bW j)
    rw [h0]; exact Submodule.zero_mem _


end LemmaA3FinePartition
end FinePartition
end Grassmann.Pseudorandom
