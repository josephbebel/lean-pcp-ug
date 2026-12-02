import UniqueGames.DKKMS.Completeness.LabelUnfold
import UniqueGames.DKKMS.Completeness.ClassAssignment

/-!
# DKKMS Section 5.1: the class label unfolds to the decomposition label

Part of the completeness lemma of Section 5.1 of the paper of Dinur, Khot, Kindler, Minzer and
Safra (DKKMS). `UniqueGames.DKKMS.Completeness.ClassAssignment` proves the paper's item 1 for the
*repair* presentation: the class label `⟪x, ·⟫|_R` unfolds at a member to `⟪y, ·⟫|_L` for a
repair `y`.  The `B`-side counterpart there is only an existential
(`foldedEdge_accepts_of_assignable`), because the repair depends on the edge, so it does not
define a `B` label depending only on the `B` vertex.

This file proves that the canonical `A`-side class label unfolds to the decomposition label.
Canonical `A`/`B` consistency is proved separately in
`UniqueGames.DKKMS.Completeness.LabelConsistency` and used in
`UniqueGames.DKKMS.Completeness.EdgeLabels`.  The `A`-side identification uses two facts:

* `repSpace_support_subset`: the class representative `R` is supported on `I(𝒞)`.  So by
  `reductionOff_eq_zero_of_light` the decomposition label on `R` needs no correction at all, and
  is literally `⟪a, ·⟫|_R` (`decompRes_repSpace`).  The class label is therefore *already* the
  decomposition label, with no per-member tuple dependence, which is what lets one function
  serve the whole class.
* `unfoldFull_decompRes`: unfolding that label by `(H_U, h_U)` at a member gives the
  decomposition label at that member.

Composing them is `unfold_decompRes`: the paper's "the unfolding of `Ã(𝒞)` coincides with `A` for
every `(U,L) ∈ 𝒞`", with `A(U,L)` the canonical decomposition label rather than a repair.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ} {hthin : inst.PairwiseThin}

open UniqueGames.DKKMS.ThreeLin.FoldedVertex Grassmann

/-! ## The representative singles out nothing new -/

/-- **`I_U(R) ⊆ I(𝒞)`.**  A coordinate singled out by a vector of the representative is already in
`I(𝒞)`: if the vector is `1` there, that is `repSpace_support_subset`; if it is `0` there, the
other two variables of the equation carry `1`, hence lie in `I(𝒞)`, and two of them force the
third by `vars_subset_singledSet_of_two`. -/
theorem singledSet_repSpace_subset {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    singledSet inst a.U c.repSpace ⊆ classSingled c := by
  classical
  rintro p ⟨z, hz, e, he, hpe, hsing⟩
  have hIeq : singledSet inst a.U a.L = classSingled c := singledSet_eq_of_mk_eq ha
  rcases f2_eq_zero_or_one (z p) with h0 | h1
  swap
  · exact repSpace_support_subset (c := c) hz (by rw [h1]; decide)
  -- `z` vanishes at `p`, so it is `1` at the other two variables of `e`
  have hother : ∀ j ∈ inst.vars e, j ≠ p → z j = 1 := by
    intro j hj hjp
    have := hsing j hj hjp
    rw [h0] at this
    exact (f2_eq_zero_or_one (z j)).resolve_left this
  -- pick two of them
  have hcard : 1 < ((inst.vars e).erase p).card := by
    rw [Finset.card_erase_of_mem hpe, inst.card_vars e]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨hip, hie⟩ := Finset.mem_erase.1 hi
  obtain ⟨hjp, hje⟩ := Finset.mem_erase.1 hj
  have hiI : i ∈ classSingled c :=
    repSpace_support_subset (c := c) hz (by rw [hother i hie hip]; decide)
  have hjI : j ∈ classSingled c :=
    repSpace_support_subset (c := c) hz (by rw [hother j hje hjp]; decide)
  rw [← hIeq] at hiI hjI ⊢
  exact vars_subset_singledSet_of_two a.legit he hij hie hje hiI hjI (by simpa using hpe)

/-! ## The class label *is* the decomposition label -/

open Classical in
/-- The support hypothesis at the representative: `R` lives on `I(𝒞)`. -/
theorem repSpace_support_or_mem {c : FoldedVertex hthin k ell} (U : Finset E) :
    ∀ z ∈ c.repSpace, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ classSingled c :=
  fun _ hz _q hq => Or.inr (repSpace_support_subset (c := c) hz hq)

open Classical in
/-- **The decomposition label on the representative is the global functional.**  `R` is supported
on `I(𝒞)`, so it is light on every equation outside `I(𝒞)` and the correction never fires.

This is why one function can label the whole class: the formula makes no reference to a tuple. -/
theorem decompRes_repSpace {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) (α : Space ι) :
    decompRes a.legit (singledSet_repSpace_subset ha) (repSpace_support_or_mem a.U) α
      = globalRes (dotFun α) c.repSpace := by
  classical
  have hIeq : singledSet inst a.U a.L = classSingled c := singledSet_eq_of_mk_eq ha
  ext z
  rw [decompRes_apply, globalRes_apply]
  refine decompLabel_eq_dotFun_of_light ?_
  intro e he hoff
  rw [← hIeq] at hoff
  exact weightOn_le_one_of_support_singledSet a.legit he hoff
    (fun q hq => by rw [hIeq]; exact repSpace_support_subset (c := c) z.2 hq)

/-! ## The paper's item 1, canonically -/

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- The support hypothesis at a member: `L ⊆ X_U`. -/
theorem aVertex_support_or_mem (a : AVertex inst k ell) (I : Set ι) :
    ∀ z ∈ a.L, ∀ q, z q ≠ 0 → q ∈ a.U.biUnion inst.vars ∨ q ∈ I :=
  fun _ hz => support_or_mem_of_le_varSpace a.L_le I hz

open Classical in
/-- **Item 1 of the completeness lemma, with the canonical label.**  The unfolding of the class
label `⟪a, ·⟫|_R` at a member `(U, L)` of the class is the decomposition label at `(U, L)`: no
repair, no choice.

The hypothesis is the paper's assignability at the member, which `assignable_of_foldRel` makes a
class invariant, so it is a condition on the class rather than on the member. -/
theorem unfold_decompRes {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) {α : Space ι}
    (hass : Assignable inst α a.U a.L) :
    FoldedVertex.unfold (globalRes (dotFun α) c.repSpace) ha
      = decompRes a.legit (le_of_eq (singledSet_eq_of_mk_eq ha))
          (aVertex_support_or_mem a (classSingled c)) α := by
  classical
  have hIeq : singledSet inst a.U a.L = classSingled c := singledSet_eq_of_mk_eq ha
  have hsat : ∀ e ∈ a.U, (inst.vars e : Set ι) ⊆ classSingled c →
      dotFun α (inst.eqVec e) = inst.rhs e := by
    intro e he hsub
    exact hass e (by rwa [hIeq])
  ext z
  rw [FoldedVertex.unfold, ← decompRes_repSpace ha α,
    unfoldAt_decompRes a.legit (repSpace_inf ha) (singledSet_repSpace_subset ha)
      (repSpace_support_or_mem a.U) hsat (le_sup_repSpace ha) z,
    decompRes_apply]

open Classical in
/-- `unfold_decompRes` with the member's own `I_U(L)` in place of `I(𝒞)`.  The two agree by
`singledSet_eq_of_mk_eq`; this form can be rewritten with directly at a member. -/
theorem unfold_decompRes' {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) {α : Space ι}
    (hass : Assignable inst α a.U a.L) :
    FoldedVertex.unfold (globalRes (dotFun α) c.repSpace) ha
      = decompRes a.legit (Set.Subset.refl (singledSet inst a.U a.L))
          (fun _z hz => support_or_mem_of_le_varSpace a.L_le _ hz) α := by
  classical
  ext z
  rw [unfold_decompRes ha hass, decompRes_apply, decompRes_apply,
    singledSet_eq_of_mk_eq ha]

end ThreeLin

end UniqueGames.DKKMS
