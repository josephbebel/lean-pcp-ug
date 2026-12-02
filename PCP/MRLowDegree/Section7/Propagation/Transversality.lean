import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transversality facts for large cliques

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
uses one elementary linear-geometric fact after the interpolation argument: two distinct selected
hyperplane directions span the ambient space, so a proper hyperplane direction cannot contain
both of them, and an arbitrary hyperplane is transverse to at least one selected parallel family.

This file proves these facts for submodules, including the codimension count for the
intersection of a selected direction with a transverse hyperplane
(`codim_one_inf_quotient_in_right_eq_one`) and the combined statement
`codim_one_transverse_to_one_of_two_selected`.
-/

namespace PCP.MRLowDegree
section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/--
If two selected directions span the ambient space, no proper direction can
contain both.  This is the linear-geometric sentence in MR Lemma 7.3:
otherwise the arbitrary hyperplane direction would contain the span of the two
selected hyperplane directions, hence all of `V`.
-/
theorem not_le_both_of_sup_eq_top_of_ne_top
    (W W' S : Submodule K V) (hspan : W ⊔ W' = ⊤) (hS_ne_top : S ≠ ⊤) :
    ¬ (W ≤ S ∧ W' ≤ S) := by
  rintro ⟨hW, hW'⟩
  have htop_le : (⊤ : Submodule K V) ≤ S := by
    rw [← hspan]
    exact sup_le hW hW'
  exact hS_ne_top (le_antisymm le_top htop_le)

/--
Equivalent disjunctive form: a proper direction is transverse to at least one
of two spanning selected directions.
-/
theorem not_le_left_or_not_le_right_of_sup_eq_top_of_ne_top
    (W W' S : Submodule K V) (hspan : W ⊔ W' = ⊤) (hS_ne_top : S ≠ ⊤) :
    ¬ W ≤ S ∨ ¬ W' ≤ S := by
  by_cases hW : W ≤ S
  · exact Or.inr fun hW' =>
      not_le_both_of_sup_eq_top_of_ne_top W W' S hspan hS_ne_top ⟨hW, hW'⟩
  · exact Or.inl hW

/--
Distinct codimension-one linear hyperplanes span the ambient space.
-/
theorem codim_one_sup_eq_top_of_ne
    [FiniteDimensional K V] (W W' : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hW' : Module.finrank K (V ⧸ W') = 1)
    (hne : W ≠ W') :
    W ⊔ W' = ⊤ := by
  classical
  have hnot_le : ¬ W' ≤ W := by
    intro hle
    have hfin : Module.finrank K W' = Module.finrank K W := by
      have hsumW := W.finrank_quotient_add_finrank
      have hsumW' := W'.finrank_quotient_add_finrank
      rw [hW] at hsumW
      rw [hW'] at hsumW'
      omega
    have heq : W' = W := Submodule.eq_of_le_of_finrank_eq hle hfin
    exact hne heq.symm
  rcases (show ∃ v : V, v ∈ W' ∧ v ∉ W by
      simpa [IsConcreteLE.le_iff] using hnot_le) with
    ⟨v, hvW', hvW⟩
  have hspan_singleton :
      W ⊔ Submodule.span K ({v} : Set V) = ⊤ := by
    exact (Submodule.sup_span_singleton_eq_top_iff hvW).2 hW
  have hsingleton_le : Submodule.span K ({v} : Set V) ≤ W' := by
    exact Submodule.span_le.mpr (by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hvW')
  have htop_le : (⊤ : Submodule K V) ≤ W ⊔ W' := by
    rw [← hspan_singleton]
    exact sup_le le_sup_left (hsingleton_le.trans le_sup_right)
  exact le_antisymm le_top htop_le

/-- A codimension-one submodule is proper. -/
theorem codim_one_ne_top
    [FiniteDimensional K V] (S : Submodule K V)
    (hS : Module.finrank K (V ⧸ S) = 1) :
    S ≠ ⊤ := by
  intro htop
  have hsum := S.finrank_quotient_add_finrank
  rw [hS, htop, finrank_top] at hsum
  omega

/--
If `W` and `S` are distinct codimension-one directions, then their
intersection has codimension one inside `S`.  This is the quotient-coordinate
form of the MR transversality fact: a selected parallel family cuts a
transverse hyperplane in a one-parameter family of parallel codimension-one
slices.
-/
theorem codim_one_inf_quotient_in_right_eq_one
    [FiniteDimensional K V] (W S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hne : W ≠ S) :
    Module.finrank K (S ⧸ W.comap S.subtype) = 1 := by
  classical
  let C : Submodule K S := W.comap S.subtype
  have hCmap : C.map S.subtype = W ⊓ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  have hCfin : Module.finrank K C = Module.finrank K (W ⊓ S : Submodule K V) := by
    have hmap := Submodule.finrank_map_subtype_eq S C
    rw [hCmap] at hmap
    exact hmap.symm
  have hsup : W ⊔ S = ⊤ :=
    codim_one_sup_eq_top_of_ne W S hW hS hne
  have hsumW := W.finrank_quotient_add_finrank
  have hsumS := S.finrank_quotient_add_finrank
  have hsumC := C.finrank_quotient_add_finrank
  have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq W S
  rw [hW] at hsumW
  rw [hS] at hsumS
  rw [hCfin] at hsumC
  rw [hsup, finrank_top] at hsupinf
  change Module.finrank K (S ⧸ C) = 1
  omega

/-- Symmetric version of `codim_one_inf_quotient_in_right_eq_one`. -/
theorem codim_one_inf_quotient_in_left_eq_one
    [FiniteDimensional K V] (W S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hne : W ≠ S) :
    Module.finrank K (W ⧸ S.comap W.subtype) = 1 := by
  exact codim_one_inf_quotient_in_right_eq_one S W hS hW hne.symm

/--
Parameterized codimension-one transversality.

If direction labels inject into codimension-one submodules, then distinct
labels give a transverse cut: the first direction is not contained in
the second, and its intersection has codimension one inside the second
direction.  This is the form needed when MR's selected families are
indexed by direction labels rather than by raw submodules.
-/
theorem codim_one_direction_transverse_of_ne
    [FiniteDimensional K V] {Direction : Type*}
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ a : Direction, Module.finrank K (V ⧸ dir a) = 1)
    (hdir_inj : Function.Injective dir)
    {a b : Direction} (hab : a ≠ b) :
    ¬ dir a ≤ dir b ∧
      Module.finrank K (dir b ⧸ (dir a).comap (dir b).subtype) = 1 := by
  have hdir_ne : dir a ≠ dir b := by
    intro h
    exact hab (hdir_inj h)
  refine ⟨?_, codim_one_inf_quotient_in_right_eq_one
    (dir a) (dir b) (hdir_codim a) (hdir_codim b) hdir_ne⟩
  intro hle
  have hfin : Module.finrank K (dir a) = Module.finrank K (dir b) := by
    have hsum_a := (dir a).finrank_quotient_add_finrank
    have hsum_b := (dir b).finrank_quotient_add_finrank
    rw [hdir_codim a] at hsum_a
    rw [hdir_codim b] at hsum_b
    omega
  exact hdir_ne (Submodule.eq_of_le_of_finrank_eq hle hfin)

/--
MR transversality: given two distinct codimension-one directions `W ≠ W'` and an arbitrary
codimension-one direction `S`, one of `W`, `W'` is not contained in `S` and meets `S` in a
submodule of codimension one in `S`.
-/
theorem codim_one_transverse_to_one_of_two_selected
    [FiniteDimensional K V] (W W' S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hW' : Module.finrank K (V ⧸ W') = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hWW' : W ≠ W') :
    (¬ W ≤ S ∧ Module.finrank K (S ⧸ W.comap S.subtype) = 1) ∨
      (¬ W' ≤ S ∧ Module.finrank K (S ⧸ W'.comap S.subtype) = 1) := by
  have hspan : W ⊔ W' = ⊤ :=
    codim_one_sup_eq_top_of_ne W W' hW hW' hWW'
  have hS_ne_top : S ≠ ⊤ := codim_one_ne_top S hS
  rcases not_le_left_or_not_le_right_of_sup_eq_top_of_ne_top
      W W' S hspan hS_ne_top with hnot | hnot
  · left
    refine ⟨hnot, ?_⟩
    have hne : W ≠ S := by
      intro h
      exact hnot (by rw [h])
    exact codim_one_inf_quotient_in_right_eq_one W S hW hS hne
  · right
    refine ⟨hnot, ?_⟩
    have hne : W' ≠ S := by
      intro h
      exact hnot (by rw [h])
    exact codim_one_inf_quotient_in_right_eq_one W' S hW' hS hne

end
end PCP.MRLowDegree
