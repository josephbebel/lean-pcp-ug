import PCP.MRLowDegree.Section7.Propagation.Transversality

/-!
# Transverse directions for distinct hyperplanes

Linear algebra for the last geometric step of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*. Knowing that `S / (S ∩ W)` is one-dimensional is
not enough there: the step needs an explicit direction inside the target hyperplane `S` that is
transverse to `W`, so that the intersections of `S` with the hyperplanes parallel to `W` become
coordinate slices.

This file proves that two distinct codimension-one subspaces `W ≠ S` admit a vector of `S` outside
`W`, that its class generates the quotient `S / (W ∩ S)`, and that every class of that quotient is
a scalar multiple of it.
-/

namespace PCP.MRLowDegree
section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/--
If `W` and `S` are distinct codimension-one subspaces, then `S` contains a
vector not lying in `W`. This is the transverse direction used to
parameterize the cuts of `S` by hyperplanes parallel to `W`.
-/
theorem exists_mem_right_not_mem_left_of_codim_one_ne
    [FiniteDimensional K V] (W S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hne : W ≠ S) :
    ∃ v : S, (v : V) ∉ W := by
  have hnot_le : ¬ S ≤ W := by
    intro hle
    have hfin : Module.finrank K S = Module.finrank K W := by
      have hsumW := W.finrank_quotient_add_finrank
      have hsumS := S.finrank_quotient_add_finrank
      rw [hW] at hsumW
      rw [hS] at hsumS
      omega
    have heq : S = W := Submodule.eq_of_le_of_finrank_eq hle hfin
    exact hne heq.symm
  rcases (show ∃ v : V, v ∈ S ∧ v ∉ W by
      simpa [IsConcreteLE.le_iff] using hnot_le) with
    ⟨v, hvS, hvW⟩
  exact ⟨⟨v, hvS⟩, hvW⟩

/--
A transverse vector in `S` has nonzero image in the quotient
`S / (W ∩ S)`.
-/
theorem quotient_mk_ne_zero_of_mem_right_not_mem_left
    (W S : Submodule K V) {v : S} (hv : (v : V) ∉ W) :
    (Submodule.Quotient.mk v : S ⧸ W.comap S.subtype) ≠ 0 := by
  intro hzero
  have hvcomap : v ∈ W.comap S.subtype :=
    (Submodule.Quotient.mk_eq_zero (W.comap S.subtype)).1 hzero
  exact hv hvcomap

/--
In the transverse codimension-one situation, there is a quotient generator for
`S / (W ∩ S)`.  This is the one-dimensional coordinate axis inside the target
hyperplane.
-/
theorem exists_quotient_generator_of_codim_one_ne
    [FiniteDimensional K V] (W S : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1)
    (hS : Module.finrank K (V ⧸ S) = 1)
    (hne : W ≠ S) :
    ∃ v : S, (Submodule.Quotient.mk v : S ⧸ W.comap S.subtype) ≠ 0 := by
  rcases exists_mem_right_not_mem_left_of_codim_one_ne W S hW hS hne with
    ⟨v, hv⟩
  exact ⟨v, quotient_mk_ne_zero_of_mem_right_not_mem_left W S hv⟩

/--
Any nonzero transverse quotient class spans the one-dimensional quotient
`S / (W ∩ S)`.
-/
theorem quotient_generated_by_transverse_vector
    [FiniteDimensional K V] (W S : Submodule K V)
    (hquot : Module.finrank K (S ⧸ W.comap S.subtype) = 1)
    {v : S} (hv : (Submodule.Quotient.mk v : S ⧸ W.comap S.subtype) ≠ 0)
    (x : S) :
    ∃ c : K,
      c • (Submodule.Quotient.mk v : S ⧸ W.comap S.subtype) =
        Submodule.Quotient.mk x := by
  exact exists_smul_eq_of_finrank_eq_one hquot hv (Submodule.Quotient.mk x)

end
end PCP.MRLowDegree
