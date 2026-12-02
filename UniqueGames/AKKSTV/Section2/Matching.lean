import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Extending a partial matching to a permutation

§2.4 ("Matching between two label sets") of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV),
*Unique Games on Expanding Constraint Graphs are Easy*, considers, for a pair `u, v` of vertices,
the set of label pairs

`M = {(i, j) | ⟪ūᵢ, v̄ⱼ⟫² > 1/2}`,

observes that `M` is a *partial matching* between the two label sets, and then says: "let `σ` be
an arbitrary permutation of `[k]` that agrees with `M` on the matched labels".  This file proves
that such a `σ` exists.

The construction: the matched labels of `u` biject with the matched labels of `v`, so the
*unmatched* labels are equinumerous too, and any bijection between them completes the matching
to a permutation.
-/

namespace UniqueGames.AKKSTV

/-- **A partial matching extends to a permutation.**

`R` is a relation on a finite type in which every element is related to at most one element on
each side (`hrow`, `hcol`).  Then some permutation `σ` satisfies `σ i = j` whenever `R i j`. -/
theorem exists_perm_of_partial_matching {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop)
    (hrow : ∀ i j j', R i j → R i j' → j = j')
    (hcol : ∀ i i' j, R i j → R i' j → i = i') :
    ∃ σ : Equiv.Perm α, ∀ i j, R i j → σ i = j := by
  classical
  set p : α → Prop := fun i => ∃ j, R i j with hp
  set q : α → Prop := fun j => ∃ i, R i j with hq
  have hg : ∀ i : {i // p i}, q (Classical.choose i.2) := fun i => ⟨i.1, Classical.choose_spec i.2⟩
  set g : {i // p i} → {j // q j} := fun i => ⟨Classical.choose i.2, hg i⟩ with hgdef
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      have h1 : R a.1 (Classical.choose a.2) := Classical.choose_spec a.2
      have h2 : R b.1 (Classical.choose b.2) := Classical.choose_spec b.2
      have hc : Classical.choose a.2 = Classical.choose b.2 := congrArg Subtype.val hab
      rw [hc] at h1
      exact Subtype.ext (hcol _ _ _ h1 h2)
    · rintro ⟨j, i, hij⟩
      refine ⟨⟨i, ⟨j, hij⟩⟩, ?_⟩
      have h1 : R i (Classical.choose (⟨j, hij⟩ : ∃ j, R i j)) :=
        Classical.choose_spec (⟨j, hij⟩ : ∃ j, R i j)
      exact Subtype.ext (hrow _ _ _ h1 hij)
  set ge : {i // p i} ≃ {j // q j} := Equiv.ofBijective g hbij with hge
  have hcard : Fintype.card {i // ¬ p i} = Fintype.card {j // ¬ q j} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr ge]
  set h2 : {i // ¬ p i} ≃ {j // ¬ q j} := Fintype.equivOfCardEq hcard with hh2
  refine ⟨((Equiv.sumCompl p).symm.trans (Equiv.sumCongr ge h2)).trans (Equiv.sumCompl q), ?_⟩
  intro i j hij
  have hpi : p i := ⟨j, hij⟩
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hpi, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]
  have h1 : R i (Classical.choose hpi) := Classical.choose_spec hpi
  exact hrow _ _ _ h1 hij

end UniqueGames.AKKSTV
