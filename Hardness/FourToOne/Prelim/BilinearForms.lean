import Hardness.FourToOne.Prelim.Ambient
import Grassmann.NonExpanding.Counting

/-!
# Basic linear algebra of bilinear forms (Appendix B)

This file formalizes Appendix B ("Basic Linear Algebra") of Fei, Minzer and Wang, *On the Hardness
of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179), together with Definition 4.12 (tensor
decomposition), which Lemma B.4 produces.

## Main results

* `bilinRank_sub_le_bilinRankOn_and_le`: Proposition B.1, restriction to a subspace `U` lowers
  the rank by at most `2 · codim U`;
* `exists_mem_forall_apply_eq_of_bilinRankOn_eq`: Corollary B.2;
* `exists_coord_subset_bilinRankOn_eq`: Corollary B.3, a coordinate set on which the rank is kept;
* `exists_isTensorDecomposition`, `exists_vectors_sum_eq`: Lemma B.4, tensor decompositions of
  length at most `3r/2`;
* `prob_bilinRankOn_le_one`: Lemma B.5, a random `ℓ`-space above `Q` rarely restricts `f` to
  rank at most one.

## Conventions

Everything is stated for the ambient coordinate space `F2Vec ι` of
`Hardness.FourToOne.Prelim.Ambient` (so `V = 𝔽₂^ι` with `ι` a fixed finite index type), rather
than for an abstract finite-dimensional `𝔽₂`-space.  This is not a loss of generality, since every
finite-dimensional `𝔽₂`-space is isomorphic to some `𝔽₂^ι`, and it is what the rest of the
formalization needs: Corollary B.3 and Lemma B.5 are statements about coordinates and about
*finite sets of subspaces*, both of which need the ambient space to be a `Fintype`.

The induction of Lemma B.4 never leaves the ambient space (it replaces `f` by a modified form on
the *same* `V`), so working on a fixed `F2Vec ι` costs nothing there either.

The generic rank estimates behind Proposition B.1 are proved in the first section for an
arbitrary field and arbitrary finite-dimensional vector spaces.
-/

namespace Hardness.FourToOne

open scoped BigOperators
open Module

noncomputable section

/-! ## Generic rank estimates

These are the "composing with `ι` on the right, or with `ι†` on the left, reduces the rank by at
most `codim U`" facts used in the proof of Proposition B.1. -/

section GenericRank

variable {K : Type*} [Field K]
variable {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

/-- The preimage in a subspace `U` of a subspace `P` is no bigger than `P` itself. -/
theorem finrank_comap_subtype_le [FiniteDimensional K V₁] (U P : Submodule K V₁) :
    finrank K (P.comap U.subtype) ≤ finrank K P := by
  have h := (Submodule.equivMapOfInjective U.subtype (U.injective_subtype)
    (P.comap U.subtype)).finrank_eq
  rw [h, Submodule.map_comap_subtype]
  exact Submodule.finrank_mono inf_le_right

/-- Postcomposition can only decrease the rank. -/
theorem finrank_range_comp_le_left [FiniteDimensional K V₂]
    (g : V₂ →ₗ[K] V₃) (h : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range (g ∘ₗ h)) ≤ finrank K (LinearMap.range h) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- Precomposition can only decrease the rank. -/
theorem finrank_range_comp_le_right [FiniteDimensional K V₃]
    (h : V₂ →ₗ[K] V₃) (k : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range (h ∘ₗ k)) ≤ finrank K (LinearMap.range h) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range k h)

/-- Postcomposing with `g` drops the rank by at most `dim ker g`. -/
theorem finrank_range_le_comp_add_finrank_ker [FiniteDimensional K V₂]
    (g : V₂ →ₗ[K] V₃) (h : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range h)
      ≤ finrank K (LinearMap.range (g ∘ₗ h)) + finrank K (LinearMap.ker g) := by
  have key := LinearMap.finrank_range_add_finrank_ker (g ∘ₗ (LinearMap.range h).subtype)
  have hrange : LinearMap.range (g ∘ₗ (LinearMap.range h).subtype)
      = LinearMap.range (g ∘ₗ h) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have hker : finrank K (LinearMap.ker (g ∘ₗ (LinearMap.range h).subtype))
      ≤ finrank K (LinearMap.ker g) := by
    rw [LinearMap.ker_comp]
    exact finrank_comap_subtype_le _ _
  rw [hrange] at key
  omega

/-- Precomposing with the inclusion of a subspace `U` drops the rank by at most `codim U`. -/
theorem finrank_range_le_comp_subtype_add_codim [FiniteDimensional K V₁]
    (h : V₁ →ₗ[K] V₂) (U : Submodule K V₁) :
    finrank K (LinearMap.range h)
      ≤ finrank K (LinearMap.range (h ∘ₗ U.subtype)) + (finrank K V₁ - finrank K U) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker h
  have h2 := LinearMap.finrank_range_add_finrank_ker (h ∘ₗ U.subtype)
  have hle : finrank K (LinearMap.ker (h ∘ₗ U.subtype)) ≤ finrank K (LinearMap.ker h) := by
    rw [LinearMap.ker_comp]
    exact finrank_comap_subtype_le _ _
  have hU : finrank K U ≤ finrank K V₁ := Submodule.finrank_le U
  omega

/-- The kernel of `ι† : V* → U*` (restriction of functionals to `U`) has dimension `codim U`. -/
theorem finrank_ker_dualMap_subtype [FiniteDimensional K V₁] (U : Submodule K V₁) :
    finrank K (LinearMap.ker (U.subtype).dualMap) = finrank K V₁ - finrank K U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (U.subtype).dualMap
  have h2 : LinearMap.range (U.subtype).dualMap = ⊤ :=
    LinearMap.range_eq_top.2
      (LinearMap.dualMap_surjective_of_injective (U.injective_subtype))
  rw [h2, finrank_top, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h1
  have hU : finrank K U ≤ finrank K V₁ := Submodule.finrank_le U
  omega

end GenericRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The codimension of a subspace of the ambient space `𝔽₂^ι`. -/
def codim (U : Submodule (ZMod 2) (F2Vec ι)) : ℕ :=
  finrank (ZMod 2) (F2Vec ι) - finrank (ZMod 2) U

/-! ## Proposition B.1 -/

/-- `f|_{U ⊗ U}`, as a map `U → U*`, factors as `ι† ∘ T_f ∘ ι`.  This is the commutative diagram
in the proof of Proposition B.1 of TR26-179. -/
theorem restrict_eq_dualMap_comp (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    f.restrict U = (U.subtype).dualMap ∘ₗ (f ∘ₗ U.subtype) := rfl

/-- `bilinRankOn U f` is the rank of `ι† ∘ T_f ∘ ι`. -/
theorem bilinRankOn_eq_finrank_range_dual (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRankOn U f
      = finrank (ZMod 2) (LinearMap.range ((U.subtype).dualMap ∘ₗ (f ∘ₗ U.subtype))) := rfl

/-- Proposition B.1 of TR26-179 (upper bound): restricting a bilinear form to a subspace can only
decrease its rank. -/
theorem bilinRankOn_le_bilinRank (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRankOn U f ≤ bilinRank f := by
  rw [bilinRankOn_eq_finrank_range_dual]
  calc finrank (ZMod 2) (LinearMap.range ((U.subtype).dualMap ∘ₗ (f ∘ₗ U.subtype)))
      ≤ finrank (ZMod 2) (LinearMap.range (f ∘ₗ U.subtype)) := finrank_range_comp_le_left _ _
    _ ≤ finrank (ZMod 2) (LinearMap.range f) := finrank_range_comp_le_right _ _

omit [DecidableEq ι] in
/-- Restricting a bilinear form to a smaller subspace can only decrease its rank; this is
Proposition B.1 of TR26-179 with `coordSubspace S` replaced by an arbitrary pair `U' ≤ U`. -/
theorem bilinRankOn_mono {U U' : Submodule (ZMod 2) (F2Vec ι)} (h : U' ≤ U)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRankOn U' f ≤ bilinRankOn U f := by
  classical
  set incl : U' →ₗ[ZMod 2] U := Submodule.inclusion h with hincl
  have hle : LinearMap.range (f.restrict U')
      ≤ Submodule.map incl.dualMap (LinearMap.range (f.restrict U)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f.restrict U (incl x), LinearMap.mem_range_self _ _, rfl⟩
  calc Module.finrank (ZMod 2) (LinearMap.range (f.restrict U'))
      ≤ Module.finrank (ZMod 2)
          (Submodule.map incl.dualMap (LinearMap.range (f.restrict U))) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range (f.restrict U)) :=
        Submodule.finrank_map_le _ _

/-- Proposition B.1 of TR26-179 (lower bound): restricting a bilinear form to a subspace `U`
decreases its rank by at most `2 · codim U`.  Stated additively to avoid truncated subtraction. -/
theorem bilinRank_le_bilinRankOn_add (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRank f ≤ bilinRankOn U f + 2 * codim U := by
  have step1 : finrank (ZMod 2) (LinearMap.range f)
      ≤ finrank (ZMod 2) (LinearMap.range (f ∘ₗ U.subtype)) + codim U :=
    finrank_range_le_comp_subtype_add_codim f U
  have step2 := finrank_range_le_comp_add_finrank_ker (U.subtype).dualMap (f ∘ₗ U.subtype)
  rw [finrank_ker_dualMap_subtype] at step2
  calc bilinRank f
      ≤ finrank (ZMod 2) (LinearMap.range (f ∘ₗ U.subtype)) + codim U := step1
    _ ≤ (finrank (ZMod 2) (LinearMap.range ((U.subtype).dualMap ∘ₗ (f ∘ₗ U.subtype)))
          + codim U) + codim U := Nat.add_le_add_right step2 _
    _ = bilinRankOn U f + 2 * codim U := by
        rw [bilinRankOn_eq_finrank_range_dual]; ring

/-- Proposition B.1 of TR26-179: for a subspace `U ⊆ V` and a bilinear form `f` on `V`,
`rank f - 2 · codim U ≤ rank (f|_{U ⊗ U}) ≤ rank f`. -/
theorem bilinRank_sub_le_bilinRankOn_and_le (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    bilinRank f - 2 * codim U ≤ bilinRankOn U f ∧ bilinRankOn U f ≤ bilinRank f := by
  have h1 := bilinRank_le_bilinRankOn_add U f
  have h2 := bilinRankOn_le_bilinRank U f
  omega

/-! ## Corollary B.2 -/

/-- Auxiliary form of Corollary B.2 of TR26-179: if `rank (f|_{U ⊗ U}) = rank f`, then
`image (T_f ∘ ι) = image (T_f)`. -/
theorem range_comp_subtype_eq_range_of_bilinRankOn_eq
    (U : Submodule (ZMod 2) (F2Vec ι)) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (h : bilinRankOn U f = bilinRank f) :
    LinearMap.range (f ∘ₗ U.subtype) = LinearMap.range f := by
  refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range _ _) ?_
  have hle : finrank (ZMod 2) (LinearMap.range (f ∘ₗ U.subtype))
      ≤ finrank (ZMod 2) (LinearMap.range f) := finrank_range_comp_le_right _ _
  have hge : finrank (ZMod 2) (LinearMap.range ((U.subtype).dualMap ∘ₗ (f ∘ₗ U.subtype)))
      ≤ finrank (ZMod 2) (LinearMap.range (f ∘ₗ U.subtype)) := finrank_range_comp_le_left _ _
  rw [bilinRankOn_eq_finrank_range_dual] at h
  have hbr : bilinRank f = finrank (ZMod 2) (LinearMap.range f) := rfl
  omega

/-- Corollary B.2 of TR26-179: if `rank (f|_{U ⊗ U}) = rank f` then every `v ∈ V` is matched by
some `u ∈ U` with `f (v ⊗ x) = f (u ⊗ x)` for all `x ∈ V`. -/
theorem exists_mem_forall_apply_eq_of_bilinRankOn_eq
    (U : Submodule (ZMod 2) (F2Vec ι)) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (h : bilinRankOn U f = bilinRank f) (v : F2Vec ι) :
    ∃ u ∈ U, ∀ x, f v x = f u x := by
  have hrange := range_comp_subtype_eq_range_of_bilinRankOn_eq U f h
  have hv : f v ∈ LinearMap.range (f ∘ₗ U.subtype) := by
    rw [hrange]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  refine ⟨u.1, u.2, fun x => ?_⟩
  have hfu : f (u : F2Vec ι) = f v := hu
  rw [hfu]

/-- Corollary B.2 of TR26-179, restated: with `g = f|_{U ⊗ U}`, every `h ∈ image (T_f)`
restricts on `U` to an element of `image (T_g)`. -/
theorem restrict_mem_range_restrict_of_bilinRankOn_eq
    (U : Submodule (ZMod 2) (F2Vec ι)) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (hrk : bilinRankOn U f = bilinRank f)
    (h : F2Vec ι →ₗ[ZMod 2] ZMod 2) (hh : h ∈ LinearMap.range f) :
    (U.subtype).dualMap h ∈ LinearMap.range (f.restrict U) := by
  have hrange := range_comp_subtype_eq_range_of_bilinRankOn_eq U f hrk
  rw [← hrange] at hh
  obtain ⟨u, hu⟩ := hh
  exact ⟨u, congrArg (⇑(U.subtype).dualMap) hu⟩

/-! ## Coordinate complements, towards Corollary B.3 -/

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- `𝔽₂^ι` is spanned by the coordinate vectors. -/
theorem eq_top_of_forall_single_mem (P : Submodule (ZMod 2) (F2Vec ι))
    (h : ∀ i : ι, (Pi.single i (1 : ZMod 2) : F2Vec ι) ∈ P) : P = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = ∑ i : ι, (x i) • (Pi.single i (1 : ZMod 2) : F2Vec ι) := by
    have hsingle : ∀ i : ι,
        (x i) • (Pi.single i (1 : ZMod 2) : F2Vec ι) = Pi.single i (x i) := by
      intro i; funext j; by_cases hj : j = i <;> simp [hj]
    simp only [hsingle]
    exact (Finset.univ_sum_single x).symm
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

/-- Splitting a vector supported on `insert i S` into its `S`-part and its `i`-part. -/
theorem sub_coordProj_eq_single {S : Finset ι} {i : ι} (hi : i ∉ S) {x : F2Vec ι}
    (hx : x ∈ coordSubspace (insert i S)) :
    x - coordProj S x = (x i) • (Pi.single i (1 : ZMod 2) : F2Vec ι) := by
  rw [mem_coordSubspace_iff] at hx
  funext j
  by_cases hjS : j ∈ S
  · have hji : j ≠ i := fun hEq => hi (hEq ▸ hjS)
    simp [hjS, hji]
  · by_cases hji : j = i
    · subst hji
      simp [hjS]
    · have hxj : x j = 0 := hx j (by simp [hjS, hji])
      simp [hjS, hji, hxj]

/-- Greedy step towards `exists_coordSubspace_isCompl`: from a coordinate subspace meeting `K`
trivially, one can grow the coordinate set until it spans a complement of `K`. -/
theorem exists_coordSubspace_isCompl_aux (K : Submodule (ZMod 2) (F2Vec ι)) :
    ∀ (n : ℕ) (S : Finset ι), Sᶜ.card ≤ n → coordSubspace S ⊓ K = ⊥ →
      ∃ T : Finset ι, coordSubspace T ⊓ K = ⊥ ∧ coordSubspace T ⊔ K = ⊤ := by
  intro n
  induction n with
  | zero =>
      intro S hS hdisj
      have hSc : Sᶜ = (∅ : Finset ι) := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      have hSu : S = Finset.univ := by
        have hc := congrArg (fun T : Finset ι => Tᶜ) hSc
        simpa using hc
      refine ⟨S, hdisj, ?_⟩
      subst hSu
      have htop : coordSubspace (Finset.univ : Finset ι) = ⊤ := by
        refine eq_top_iff.2 fun x _ => ?_
        rw [mem_coordSubspace_iff]
        intro i hi; simp at hi
      rw [htop, top_sup_eq]
  | succ n ih =>
      intro S hS hdisj
      by_cases hsup : coordSubspace S ⊔ K = ⊤
      · exact ⟨S, hdisj, hsup⟩
      · have hex : ∃ i : ι, (Pi.single i (1 : ZMod 2) : F2Vec ι) ∉ coordSubspace S ⊔ K := by
          by_contra hcon
          push_neg at hcon
          exact hsup (eq_top_of_forall_single_mem _ hcon)
        obtain ⟨i, hi⟩ := hex
        have hiS : i ∉ S := by
          intro hmem
          refine hi (Submodule.mem_sup_left ?_)
          rw [mem_coordSubspace_iff]
          intro j hj
          by_cases hji : j = i
          · exact absurd (hji ▸ hmem) hj
          · simp [hji]
        have hcard : (insert i S)ᶜ.card ≤ n := by
          have h1 : (insert i S)ᶜ = Sᶜ.erase i := by
            ext j; simp [Finset.mem_erase]
          have h2 : i ∈ Sᶜ := by simpa using hiS
          rw [h1, Finset.card_erase_of_mem h2]
          have h3 : 1 ≤ Sᶜ.card := Finset.card_pos.2 ⟨i, h2⟩
          omega
        refine ih (insert i S) hcard ?_
        rw [eq_bot_iff]
        rintro x ⟨hxS, hxK⟩
        rcases zmod_two_eq_zero_or_one (x i) with h0 | h1
        · have hsplit := sub_coordProj_eq_single hiS hxS
          rw [h0, zero_smul, sub_eq_zero] at hsplit
          have hxmem : x ∈ coordSubspace S := by
            rw [hsplit]; exact coordProj_mem S x
          have hxin : x ∈ coordSubspace S ⊓ K := ⟨hxmem, hxK⟩
          rw [hdisj] at hxin
          exact hxin
        · exfalso
          have hsplit := sub_coordProj_eq_single hiS hxS
          rw [h1, one_smul] at hsplit
          refine hi ?_
          rw [← hsplit]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right hxK)
            (Submodule.mem_sup_left (coordProj_mem S x))

/-- Every subspace `K ⊆ 𝔽₂^ι` has a complement which is a *coordinate* subspace `𝔽₂^S`.
This is Equation (B.1) in the proof of Corollary B.3 of TR26-179. -/
theorem exists_coordSubspace_isCompl (K : Submodule (ZMod 2) (F2Vec ι)) :
    ∃ S : Finset ι, coordSubspace S ⊓ K = ⊥ ∧ coordSubspace S ⊔ K = ⊤ := by
  refine exists_coordSubspace_isCompl_aux K ((Finset.univ : Finset ι).card) ∅ ?_ ?_
  · exact Finset.card_le_card (Finset.subset_univ _)
  · rw [eq_bot_iff]
    intro x hx
    have hxS : x ∈ coordSubspace (∅ : Finset ι) := (Submodule.mem_inf.1 hx).1
    rw [mem_coordSubspace_iff] at hxS
    have hx0 : x = 0 := by funext i; exact hxS i (by simp)
    simpa using hx0

/-! ## Corollary B.3 -/

/-- Corollary B.3 of TR26-179: a symmetric bilinear form on `𝔽₂^ι` of rank `r` has an `r`-element
coordinate set `S` on which the restriction still has rank `r`.

The conclusion is phrased with `bilinRankOn (coordSubspace S) f`, i.e. the rank of the restriction
to the subspace `𝔽₂^S ⊆ 𝔽₂^ι`, following the conventions of `Hardness.FourToOne.Prelim.Ambient`. -/
theorem exists_coord_subset_bilinRankOn_eq (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (hsymm : IsSymm f) :
    ∃ S : Finset ι, S.card = bilinRank f ∧
      bilinRankOn (coordSubspace S) f = bilinRank f := by
  obtain ⟨S, hinf, hsup⟩ := exists_coordSubspace_isCompl (LinearMap.ker f)
  -- the dimension count: `|S| = codim (ker f) = rank f`
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (coordSubspace S) (LinearMap.ker f)
  rw [hinf, hsup, finrank_top, finrank_bot, finrank_coordSubspace] at hdim
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hcard : S.card = bilinRank f := by
    have hbr : bilinRank f = finrank (ZMod 2) (LinearMap.range f) := rfl
    omega
  refine ⟨S, hcard, ?_⟩
  -- the restriction of `f` to `𝔽₂^S` is nondegenerate
  have hker : LinearMap.ker (f.restrict (coordSubspace S)) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    have hu0 : f.restrict (coordSubspace S) u = 0 := hu
    have hu' : ∀ y : coordSubspace S, f (u : F2Vec ι) (y : F2Vec ι) = 0 := by
      intro y
      have hy := congrArg (fun g => g y) hu0
      simpa using hy
    have hzero : ∀ z : F2Vec ι, f (u : F2Vec ι) z = 0 := by
      intro z
      have hz : z ∈ coordSubspace S ⊔ LinearMap.ker f := by rw [hsup]; trivial
      rw [Submodule.mem_sup] at hz
      obtain ⟨a, ha, k, hk, rfl⟩ := hz
      have h1 : f (u : F2Vec ι) a = 0 := hu' ⟨a, ha⟩
      have h2 : f (u : F2Vec ι) k = 0 := by
        rw [hsymm]
        have hk0 : f k = 0 := hk
        rw [hk0]; rfl
      simp [map_add, h1, h2]
    have humem : (u : F2Vec ι) ∈ coordSubspace S ⊓ LinearMap.ker f := by
      refine ⟨u.2, ?_⟩
      exact LinearMap.ext fun z => by simpa using hzero z
    rw [hinf] at humem
    have hu00 : (u : F2Vec ι) = 0 := humem
    exact (Submodule.mem_bot _).2 (Subtype.ext hu00)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (f.restrict (coordSubspace S))
  rw [hker, finrank_bot, add_zero] at hrn2
  have hbro : bilinRankOn (coordSubspace S) f
      = finrank (ZMod 2) (LinearMap.range (f.restrict (coordSubspace S))) := rfl
  rw [hbro, hrn2, finrank_coordSubspace, hcard]

/-! ## Definition 4.12: tensor decompositions -/

/-- Definition 4.12 of TR26-179: `(f⁽¹⁾, …, f⁽ᵏ⁾)` is a *tensor decomposition* of the symmetric
bilinear form `f` when each `f⁽ⁱ⁾` lies in `image (T_f)` and
`f (x ⊗ y) = ∑ᵢ f⁽ⁱ⁾(x) · f⁽ⁱ⁾(y)` for all `x, y`.

We index the functionals by a `List` rather than by `Fin r`; this is what makes the induction of
Lemma B.4 (which prepends one, respectively three, functionals) painless. -/
structure IsTensorDecomposition (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2)) : Prop where
  /-- Condition (1) of Definition 4.12: each functional is in the image of `T_f`. -/
  mem_range : ∀ g ∈ L, g ∈ LinearMap.range f
  /-- Condition (2) of Definition 4.12, Equation (4.2). -/
  sum_eq : ∀ x y, f x y = (L.map fun g => g x * g y).sum

/-! ## Lemma B.4 -/

/-- The rank-one symmetric bilinear form `(x, y) ↦ φ x · φ y`. -/
def rankOneForm (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) : LinearMap.BilinForm (ZMod 2) (F2Vec ι) :=
  LinearMap.smulRight φ φ

@[simp] theorem rankOneForm_apply_left (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) (x : F2Vec ι) :
    rankOneForm φ x = φ x • φ := rfl

@[simp] theorem rankOneForm_apply (φ : F2Vec ι →ₗ[ZMod 2] ZMod 2) (x y : F2Vec ι) :
    rankOneForm φ x y = φ x * φ y := rfl

/-- A bilinear form of rank `0` is identically zero. -/
theorem apply_eq_zero_of_bilinRank_eq_zero {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}
    (h : bilinRank f = 0) (x y : F2Vec ι) : f x y = 0 := by
  have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.1 h
  have hfx : f x = 0 := by
    have hmem : f x ∈ LinearMap.range f := ⟨x, rfl⟩
    rw [hbot] at hmem
    simpa using hmem
  rw [hfx]; rfl

/-- If `ker f` is strictly smaller than `ker f'` then `rank f' < rank f`. -/
theorem bilinRank_lt_of_ker_lt {f f' : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}
    (h : LinearMap.ker f < LinearMap.ker f') : bilinRank f' < bilinRank f := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker f'
  have h3 := Submodule.finrank_lt_finrank_of_lt h
  have hb1 : bilinRank f = finrank (ZMod 2) (LinearMap.range f) := rfl
  have hb2 : bilinRank f' = finrank (ZMod 2) (LinearMap.range f') := rfl
  omega

/-- If `ker f` grows by at least two dimensions in `f'` then `rank f' + 2 ≤ rank f`. -/
theorem bilinRank_add_two_le_of_finrank_ker
    {f f' : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}
    (h : finrank (ZMod 2) (LinearMap.ker f) + 2 ≤ finrank (ZMod 2) (LinearMap.ker f')) :
    bilinRank f' + 2 ≤ bilinRank f := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker f'
  have hb1 : bilinRank f = finrank (ZMod 2) (LinearMap.range f) := rfl
  have hb2 : bilinRank f' = finrank (ZMod 2) (LinearMap.range f') := rfl
  omega

/-- The characteristic-two expansion behind Case 2 of Lemma B.4:
`t - pr - qs - (p+q)(r+s) = t + ps + qr` over `𝔽₂`. -/
theorem zmod_two_case_two_expand (p q r s t : ZMod 2) :
    t - p * r - q * s - (p + q) * (r + s) = t + p * s + q * r := by
  revert p q r s t; decide

/-- A bilinear form of nonzero rank takes the value `1` somewhere (over `𝔽₂` the only nonzero
value is `1`).  Used to start Case 2 of Lemma B.4 of TR26-179. -/
theorem exists_apply_eq_one_of_bilinRank_ne_zero
    {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)} (hzero : bilinRank f ≠ 0) :
    ∃ v w : F2Vec ι, f v w = 1 := by
  by_contra hcon
  push_neg at hcon
  refine hzero ?_
  have hrange : LinearMap.range f = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨x, rfl⟩
    have hx : f x = 0 := by
      refine LinearMap.ext fun y => ?_
      rcases zmod_two_eq_zero_or_one (f x y) with h | h
      · simpa using h
      · exact absurd h (hcon x y)
    simp [hx]
  have hb : bilinRank f = finrank (ZMod 2) (LinearMap.range f) := rfl
  rw [hb, hrange, finrank_bot]

/-- Lemma B.4 of TR26-179, the inductive core: a symmetric form of rank at most `n` has a tensor
decomposition (Definition 4.12) of length `k` with `2k ≤ 3 · rank f`.  The induction is on the rank
and carries the decomposition as functionals in the image of `T_f`, which is how the gap in the
paper's Case 1 is closed (ERRATA.md E92).  In Case 1 (some `v` with `f (v ⊗ v) = 1`) we pass to
`f - (T_f v) ⊗ (T_f v)`, whose kernel strictly contains `ker f`, and prepend one functional; in
Case 2 (`f (v ⊗ v) = 0` for all `v`) the kernel grows by at least two dimensions and we prepend
three functionals `T_f v`, `T_f w`, `T_f (v + w)`. -/
theorem exists_isTensorDecomposition_aux :
    ∀ (n : ℕ) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)), IsSymm f → bilinRank f ≤ n →
      ∃ L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2),
        IsTensorDecomposition f L ∧ 2 * L.length ≤ 3 * bilinRank f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hsymm hle
    by_cases hzero : bilinRank f = 0
    · refine ⟨[], ⟨by simp, fun x y => ?_⟩, by simp [hzero]⟩
      simp [apply_eq_zero_of_bilinRank_eq_zero hzero]
    by_cases hdiag : ∃ v : F2Vec ι, f v v = 1
    · -- Case 1
      obtain ⟨v, hv⟩ := hdiag
      set φ : F2Vec ι →ₗ[ZMod 2] ZMod 2 := f v with hφ
      set f' : LinearMap.BilinForm (ZMod 2) (F2Vec ι) := f - rankOneForm φ with hf'
      have hφv : φ v = 1 := by rw [hφ]; exact hv
      have hφx : ∀ x : F2Vec ι, φ x = f x v := by
        intro x; rw [hφ]; exact hsymm v x
      have hf'x : ∀ x : F2Vec ι, f' x = f x - φ x • φ := by
        intro x; rw [hf']; simp
      have hf'apply : ∀ x y : F2Vec ι, f' x y = f x y - φ x * φ y := by
        intro x y; rw [hf']; simp
      have hsymm' : IsSymm f' := by
        intro x y
        rw [hf'apply, hf'apply, hsymm x y, mul_comm]
      have hrangele : LinearMap.range f' ≤ LinearMap.range f := by
        rintro g ⟨x, rfl⟩
        rw [hf'x x]
        exact Submodule.sub_mem _ ⟨x, rfl⟩ (Submodule.smul_mem _ _ ⟨v, hφ.symm⟩)
      have hkerle : LinearMap.ker f ≤ LinearMap.ker f' := by
        intro x hx
        have hx0 : f x = 0 := hx
        have hφx0 : φ x = 0 := by rw [hφx x, hx0]; rfl
        show f' x = 0
        rw [hf'x x, hx0, hφx0, zero_smul, sub_zero]
      have hvmem : v ∈ LinearMap.ker f' := by
        show f' v = 0
        rw [hf'x v, hφv, one_smul, hφ, sub_self]
      have hvnot : v ∉ LinearMap.ker f := by
        intro hcon
        have hc : f v = 0 := hcon
        rw [hφ, hc] at hφv
        simp at hφv
      have hlt : LinearMap.ker f < LinearMap.ker f' :=
        lt_of_le_of_ne hkerle (fun hEq => hvnot (hEq ▸ hvmem))
      have hrk : bilinRank f' < bilinRank f := bilinRank_lt_of_ker_lt hlt
      obtain ⟨L, hL, hLlen⟩ := ih (bilinRank f') (by omega) f' hsymm' le_rfl
      refine ⟨φ :: L, ⟨?_, ?_⟩, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨v, hφ.symm⟩
        · exact hrangele (hL.mem_range g hg)
      · intro x y
        have hs := hL.sum_eq x y
        rw [hf'apply] at hs
        simp only [List.map_cons, List.sum_cons]
        rw [← hs]
        ring
      · simp only [List.length_cons]
        omega
    · -- Case 2
      push_neg at hdiag
      have hdiag0 : ∀ u : F2Vec ι, f u u = 0 := by
        intro u
        rcases zmod_two_eq_zero_or_one (f u u) with h | h
        · exact h
        · exact absurd h (hdiag u)
      obtain ⟨v, w, hvw⟩ := exists_apply_eq_one_of_bilinRank_ne_zero (f := f) hzero
      set a : F2Vec ι →ₗ[ZMod 2] ZMod 2 := f v with ha
      set b : F2Vec ι →ₗ[ZMod 2] ZMod 2 := f w with hb
      set f' : LinearMap.BilinForm (ZMod 2) (F2Vec ι) :=
        f - rankOneForm a - rankOneForm b - rankOneForm (a + b) with hf'
      have hax : ∀ x : F2Vec ι, a x = f x v := by intro x; rw [ha]; exact hsymm v x
      have hbx : ∀ x : F2Vec ι, b x = f x w := by intro x; rw [hb]; exact hsymm w x
      have haw : a w = 1 := hvw
      have hbv : b v = 1 := by rw [hb, ← hsymm v w, ← ha]; exact haw
      have hav : a v = 0 := by rw [ha]; exact hdiag0 v
      have hbw : b w = 0 := by rw [hb]; exact hdiag0 w
      have hf'x : ∀ x : F2Vec ι,
          f' x = f x - a x • a - b x • b - ((a + b) x) • (a + b) := by
        intro x; rw [hf']; simp
      have hf'apply : ∀ x y : F2Vec ι, f' x y = f x y + a x * b y + b x * a y := by
        intro x y
        rw [hf']
        simp only [LinearMap.sub_apply, rankOneForm_apply, LinearMap.add_apply]
        exact zmod_two_case_two_expand (a x) (b x) (a y) (b y) (f x y)
      have hsymm' : IsSymm f' := by
        intro x y
        rw [hf'apply, hf'apply, hsymm x y]
        ring
      have hamem : a ∈ LinearMap.range f := ⟨v, ha.symm⟩
      have hbmem : b ∈ LinearMap.range f := ⟨w, hb.symm⟩
      have habmem : a + b ∈ LinearMap.range f := Submodule.add_mem _ hamem hbmem
      have hrangele : LinearMap.range f' ≤ LinearMap.range f := by
        rintro g ⟨x, rfl⟩
        rw [hf'x x]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ⟨x, rfl⟩
          (Submodule.smul_mem _ _ hamem)) (Submodule.smul_mem _ _ hbmem))
          (Submodule.smul_mem _ _ habmem)
      have hkerle : LinearMap.ker f ≤ LinearMap.ker f' := by
        intro x hx
        have hx0 : f x = 0 := hx
        have hax0 : a x = 0 := by rw [hax x, hx0]; rfl
        have hbx0 : b x = 0 := by rw [hbx x, hx0]; rfl
        refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
        rw [hf'apply, hax0, hbx0, hx0]
        simp
      have hvmem : v ∈ LinearMap.ker f' := by
        refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
        rw [hf'apply, hav, hbv, ← ha]
        simp [CharTwo.add_self_eq_zero]
      have hwmem : w ∈ LinearMap.ker f' := by
        refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
        rw [hf'apply, haw, hbw, ← hb]
        simp [CharTwo.add_self_eq_zero]
      have hvnot : v ∉ LinearMap.ker f := by
        intro hcon
        have hc : f v = 0 := hcon
        rw [ha, hc] at haw
        simp at haw
      -- `w` is not in `ker f ⊔ span {v}`
      have hwnot : w ∉ LinearMap.ker f ⊔ (Submodule.span (ZMod 2) {v}) := by
        intro hcon
        rw [Submodule.mem_sup] at hcon
        obtain ⟨k, hk, z, hz, hkz⟩ := hcon
        rw [Submodule.mem_span_singleton] at hz
        obtain ⟨c, rfl⟩ := hz
        have hk0 : f k = 0 := hk
        have hfvw : f v w = 0 := by
          rw [← hkz, map_add]
          have h1 : f v k = 0 := by rw [hsymm v k, hk0]; rfl
          have h2 : f v (c • v) = 0 := by
            rw [LinearMap.map_smul, smul_eq_mul, hdiag0 v, mul_zero]
          rw [h1, h2, add_zero]
        rw [← ha, haw] at hfvw
        exact one_ne_zero hfvw
      -- the kernel grows by at least two dimensions
      have hP1 : LinearMap.ker f < LinearMap.ker f ⊔ Submodule.span (ZMod 2) {v} := by
        refine lt_of_le_of_ne le_sup_left fun hEq => hvnot ?_
        rw [hEq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      have hP2 : LinearMap.ker f ⊔ Submodule.span (ZMod 2) {v}
          < (LinearMap.ker f ⊔ Submodule.span (ZMod 2) {v}) ⊔ Submodule.span (ZMod 2) {w} := by
        refine lt_of_le_of_ne le_sup_left fun hEq => hwnot ?_
        rw [hEq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
      have hP2le : (LinearMap.ker f ⊔ Submodule.span (ZMod 2) {v})
          ⊔ Submodule.span (ZMod 2) {w} ≤ LinearMap.ker f' := by
        refine sup_le (sup_le hkerle ?_) ?_
        · rw [Submodule.span_le]
          rintro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hvmem
        · rw [Submodule.span_le]
          rintro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hwmem
      have hkerbig : finrank (ZMod 2) (LinearMap.ker f) + 2
          ≤ finrank (ZMod 2) (LinearMap.ker f') := by
        have h1 := Submodule.finrank_lt_finrank_of_lt hP1
        have h2 := Submodule.finrank_lt_finrank_of_lt hP2
        have h3 := Submodule.finrank_mono hP2le
        omega
      have hrk : bilinRank f' + 2 ≤ bilinRank f := bilinRank_add_two_le_of_finrank_ker hkerbig
      obtain ⟨L, hL, hLlen⟩ := ih (bilinRank f') (by omega) f' hsymm' le_rfl
      refine ⟨a :: b :: (a + b) :: L, ⟨?_, ?_⟩, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hamem
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hbmem
        rcases List.mem_cons.1 hg with rfl | hg
        · exact habmem
        · exact hrangele (hL.mem_range g hg)
      · intro x y
        have hs := hL.sum_eq x y
        rw [hf'apply] at hs
        simp only [List.map_cons, List.sum_cons, LinearMap.add_apply]
        rw [← hs]
        generalize (a x : ZMod 2) = p
        generalize (b x : ZMod 2) = q
        generalize (a y : ZMod 2) = r
        generalize (b y : ZMod 2) = s
        generalize ((f x) y : ZMod 2) = t
        revert p q r s t
        decide
      · simp only [List.length_cons]
        omega

/-- Lemma B.4 of TR26-179: every symmetric bilinear form of rank `r` on `𝔽₂^ι` has a tensor
decomposition (Definition 4.12) into `k ≤ 3r/2` linear functionals.  (`2k ≤ 3r` is the integer
form of `k ≤ 3r/2`.) -/
theorem exists_isTensorDecomposition (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (hsymm : IsSymm f) :
    ∃ L : List (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      IsTensorDecomposition f L ∧ 2 * L.length ≤ 3 * bilinRank f :=
  exists_isTensorDecomposition_aux (bilinRank f) f hsymm le_rfl

/-- Lemma B.4 of TR26-179 (vector form, as stated in the paper): every symmetric bilinear form of
rank `r` on `𝔽₂^ι` admits `k ≤ 3r/2` vectors `v₁, …, v_k` with
`f (x ⊗ y) = ∑ᵢ f (x ⊗ vᵢ) · f (y ⊗ vᵢ)`. -/
theorem exists_vectors_sum_eq (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hsymm : IsSymm f) :
    ∃ L : List (F2Vec ι), 2 * L.length ≤ 3 * bilinRank f ∧
      ∀ x y, f x y = (L.map fun v => f x v * f y v).sum := by
  classical
  obtain ⟨L, hL, hLlen⟩ := exists_isTensorDecomposition f hsymm
  have hchoice : ∀ g : F2Vec ι →ₗ[ZMod 2] ZMod 2,
      ∃ x : F2Vec ι, g ∈ LinearMap.range f → f x = g := by
    intro g
    by_cases hg : g ∈ LinearMap.range f
    · obtain ⟨x, hx⟩ := hg; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose u hu using hchoice
  refine ⟨L.map u, by simpa using hLlen, fun x y => ?_⟩
  rw [hL.sum_eq x y, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hg' : f (u g) = g := hu g (hL.mem_range g hg)
  simp only [Function.comp_apply]
  rw [hsymm x (u g), hsymm y (u g), hg']

/-! ## Lemma B.5 -/

/-- **The opening step of the proof of Lemma B.5.**  The proof of Lemma B.5 puts
`g = f|_{W ⊗ W}` and appeals to Proposition B.1 to see that the hypothesis
`rank f ≥ 2 + 2·codim W` forces `rank g ≥ 2`; everything after that works with `g` alone. -/
theorem two_le_bilinRankOn_of_bilinRank (W : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hf : 2 + 2 * codim W ≤ bilinRank f) :
    2 ≤ bilinRankOn W f := by
  have h := bilinRank_le_bilinRankOn_add W f
  omega

/-! ### Grassmann interval counts

The combinatorial content of Lemma B.5 is carried by the *zoom window*
`{U : A ≤ U ≤ B, dim U = t}` and two facts about it:

* its size depends only on the three numbers `dim A`, `dim B`, `t` (`card_sliceFinset_congr`).
  This justifies the sampling identity the paper uses without proof, "to pick a uniform `U ⊇ Q` of
  dimension `ℓ`, first pick `U₁` and then `U ⊇ U₁`": a flag `Q ≤ U₁ ≤ U` may be sampled in
  either order, because both fibre counts are constant.  No transitivity of `GL(W)` on flags is
  needed; the interval count already encodes it.
* shrinking `B` by `j` dimensions shrinks the window by a factor at least `2^{(t - dim A)·j}`
  (`card_sliceFinset_mul_two_pow_le`).  This replaces the Gaussian-binomial ratio estimate of the
  paper's proof; it comes from the Pascal identity `[k+1, i] = 2^i [k, i] + [k, i-1]`.
-/

section IntervalCount

open Grassmann.NonExpanding

/-- Shrinking the ambient space by one dimension divides the number of `i`-dimensional subspaces
by at least `2^i`.  This is the Pascal identity `[k+1, i] = 2^i·[k, i] + [k, i-1]` of
`gauss2_succ_succ'`, read as an inequality. -/
theorem two_pow_mul_gauss2_le (k i : ℕ) : 2 ^ i * gauss2 k i ≤ gauss2 (k + 1) i := by
  match i with
  | 0 => simp
  | (j + 1) => rw [gauss2_succ_succ' k j]; exact Nat.le_add_right _ _

/-- Iterating `two_pow_mul_gauss2_le`: shrinking by `j` dimensions costs a factor `2^{i·j}`. -/
theorem two_pow_mul_gauss2_le_add (i j k : ℕ) :
    2 ^ (i * j) * gauss2 k i ≤ gauss2 (k + j) i := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc 2 ^ (i * (j + 1)) * gauss2 k i
          = 2 ^ i * (2 ^ (i * j) * gauss2 k i) := by
            rw [Nat.mul_succ, pow_add]; ring
        _ ≤ 2 ^ i * gauss2 (k + j) i := Nat.mul_le_mul_left _ ih
        _ ≤ gauss2 (k + (j + 1)) i := by
            rw [← Nat.add_assoc]
            exact two_pow_mul_gauss2_le _ _

open Grassmann
open scoped Classical in
/-- The zoom window `{U : A ≤ U ≤ B, dim U = t}`, as a `Finset` of ambient subspaces. -/
def sliceFinset (A B : Submodule (ZMod 2) (F2Vec ι)) (t : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun U => A ≤ U ∧ U ≤ B ∧ finrank (ZMod 2) U = t

theorem mem_sliceFinset {A B U : Submodule (ZMod 2) (F2Vec ι)} {t : ℕ} :
    U ∈ sliceFinset A B t ↔ A ≤ U ∧ U ≤ B ∧ finrank (ZMod 2) U = t := by
  classical
  rw [sliceFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The interval count.**  The zoom window has `[dim B - dim A, t - dim A]` elements; in
particular its size depends only on the three dimensions.  This is
`Grassmann.NonExpanding.card_grSlice_eq_gauss2`, transported to ambient subspaces. -/
theorem card_sliceFinset_eq_gauss2 {A B : Submodule (ZMod 2) (F2Vec ι)} (hAB : A ≤ B) {t : ℕ}
    (ht : finrank (ZMod 2) A ≤ t) :
    (sliceFinset A B t).card
      = gauss2 (finrank (ZMod 2) B - finrank (ZMod 2) A) (t - finrank (ZMod 2) A) := by
  classical
  rw [← card_grSlice_eq_gauss2 (V := F2Vec ι) hAB ht]
  refine Finset.card_bij (fun U hU => (⟨U, (mem_sliceFinset.1 hU).2.2⟩ : GrVertex t (F2Vec ι)))
    (fun U hU => ?_) (fun U₁ h₁ U₂ h₂ h => ?_) (fun L hL => ?_)
  · exact mem_grSlice.2 ⟨(mem_sliceFinset.1 hU).1, (mem_sliceFinset.1 hU).2.1⟩
  · exact congrArg Subtype.val h
  · exact ⟨(L : Submodule (ZMod 2) (F2Vec ι)),
      mem_sliceFinset.2 ⟨(mem_grSlice.1 hL).1, (mem_grSlice.1 hL).2, L.2⟩, Subtype.ext rfl⟩

/-- The window size depends only on `dim A`, `dim B` and `t`. -/
theorem card_sliceFinset_congr {A B A' B' : Submodule (ZMod 2) (F2Vec ι)}
    (hAB : A ≤ B) (hAB' : A' ≤ B') {t : ℕ} (ht : finrank (ZMod 2) A ≤ t)
    (hA : finrank (ZMod 2) A = finrank (ZMod 2) A')
    (hB : finrank (ZMod 2) B = finrank (ZMod 2) B') :
    (sliceFinset A B t).card = (sliceFinset A' B' t).card := by
  rw [card_sliceFinset_eq_gauss2 hAB ht, card_sliceFinset_eq_gauss2 hAB' (hA ▸ ht), hA, hB]

/-- A nonempty window: if `dim A ≤ t ≤ dim B` there is at least one `t`-space in between. -/
theorem one_le_card_sliceFinset {A B : Submodule (ZMod 2) (F2Vec ι)} (hAB : A ≤ B) {t : ℕ}
    (ht : finrank (ZMod 2) A ≤ t) (ht' : t ≤ finrank (ZMod 2) B) :
    1 ≤ (sliceFinset A B t).card := by
  rw [card_sliceFinset_eq_gauss2 hAB ht]
  exact gauss2_pos (by omega)

/-- **Shrinking the upper space.**  Replacing `B` by a subspace `X` of codimension `j` divides
the window by at least `2^{(t - dim A)·j}`.  No relation between `A` and `X` is assumed: if
`A ≰ X` the smaller window is empty. -/
theorem card_sliceFinset_mul_two_pow_le {A X B : Submodule (ZMod 2) (F2Vec ι)}
    (hXB : X ≤ B) {t j : ℕ} (ht : finrank (ZMod 2) A ≤ t)
    (hj : finrank (ZMod 2) X + j = finrank (ZMod 2) B) :
    2 ^ ((t - finrank (ZMod 2) A) * j) * (sliceFinset A X t).card
      ≤ (sliceFinset A B t).card := by
  classical
  by_cases hAX : A ≤ X
  · have hAB : A ≤ B := le_trans hAX hXB
    have hAXle : finrank (ZMod 2) A ≤ finrank (ZMod 2) X := Submodule.finrank_mono hAX
    rw [card_sliceFinset_eq_gauss2 hAX ht, card_sliceFinset_eq_gauss2 hAB ht,
      show finrank (ZMod 2) B - finrank (ZMod 2) A
        = (finrank (ZMod 2) X - finrank (ZMod 2) A) + j from by omega]
    exact two_pow_mul_gauss2_le_add _ _ _
  · have : sliceFinset A X t = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun U hU => ?_
      obtain ⟨h1, h2, _⟩ := mem_sliceFinset.1 hU
      exact hAX (le_trans h1 h2)
    simp [this]

end IntervalCount

/-! ### The three-probe lemma

`bilinRankOn U f ≤ 1` is a statement about the rank of `x ↦ f(x, ·)|_U`.  Over `𝔽₂` a subspace of
dimension at most one has at most one nonzero element, so among any two vectors `x₁, x₂ ∈ U` one
of the three functionals `f(x₁,·)|_U`, `f(x₂,·)|_U`, `f(x₁+x₂,·)|_U` must vanish
(`exists_apply_eq_zero_of_bilinRankOn_le_one`).  This is how a low-rank restriction forces `U` into
one of *three* hyperplanes of `W`, and it replaces the paper's rectangular-rank estimate. -/

section Probes

variable {W : Submodule (ZMod 2) (F2Vec ι)} {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}

omit [DecidableEq ι] in
/-- In an `𝔽₂`-space, `x + x = 0`. -/
theorem add_self_eq_zero_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have : ((2 : ZMod 2)) • x = x + x := two_smul (ZMod 2) x
  rw [← this, show ((2 : ZMod 2)) = 0 from by decide, zero_smul]

omit [DecidableEq ι] in
/-- Two nonzero elements of a subspace of dimension at most one coincide (over `𝔽₂`). -/
theorem eq_of_mem_of_finrank_le_one {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {S : Submodule (ZMod 2) M} [FiniteDimensional (ZMod 2) S]
    (hS : finrank (ZMod 2) S ≤ 1) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  have hspan : Submodule.span (ZMod 2) ({x} : Set M) ≤ S := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hx
  have hfx : finrank (ZMod 2) (Submodule.span (ZMod 2) ({x} : Set M)) = 1 :=
    finrank_span_singleton hx0
  have heq : Submodule.span (ZMod 2) ({x} : Set M) = S :=
    Submodule.eq_of_le_of_finrank_le hspan (by omega)
  have hy' : y ∈ Submodule.span (ZMod 2) ({x} : Set M) := heq ▸ hy
  rw [Submodule.mem_span_singleton] at hy'
  obtain ⟨c, rfl⟩ := hy'
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hzmod c with rfl | rfl
  · exact absurd (zero_smul _ x) hy0
  · exact (one_smul _ x).symm

omit [DecidableEq ι] in
/-- **The three-probe lemma.**  If `f` restricted to `U ⊗ U` has rank at most one, then for any
two vectors of `U` one of `f(x₁,·)`, `f(x₂,·)`, `f(x₁+x₂,·)` annihilates `U`. -/
theorem exists_apply_eq_zero_of_bilinRankOn_le_one {U : Submodule (ZMod 2) (F2Vec ι)}
    (hU : bilinRankOn U f ≤ 1) {x₁ x₂ : F2Vec ι} (h₁ : x₁ ∈ U) (h₂ : x₂ ∈ U) :
    (∀ y ∈ U, f x₁ y = 0) ∨ (∀ y ∈ U, f x₂ y = 0) ∨ (∀ y ∈ U, f (x₁ + x₂) y = 0) := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hc1, hc2, hc3⟩ := hcon
  set T := f.restrict U with hT
  have hzero : ∀ (x : F2Vec ι) (hx : x ∈ U),
      (T ⟨x, hx⟩ = 0) ↔ ∀ y ∈ U, f x y = 0 := by
    intro x hx
    constructor
    · intro h y hy
      have hcong := congrArg (fun g => g ⟨y, hy⟩) h
      exact hcong
    · intro h
      ext y
      exact h y y.2
  have hne1 : T ⟨x₁, h₁⟩ ≠ 0 := fun h => by
    obtain ⟨y, hy, hne⟩ := hc1
    exact hne (((hzero x₁ h₁).1 h) y hy)
  have hne2 : T ⟨x₂, h₂⟩ ≠ 0 := fun h => by
    obtain ⟨y, hy, hne⟩ := hc2
    exact hne (((hzero x₂ h₂).1 h) y hy)
  have hadd : x₁ + x₂ ∈ U := U.add_mem h₁ h₂
  have hne3 : T ⟨x₁ + x₂, hadd⟩ ≠ 0 := fun h => by
    obtain ⟨y, hy, hne⟩ := hc3
    exact hne (((hzero (x₁ + x₂) hadd).1 h) y hy)
  have hsum : T ⟨x₁ + x₂, hadd⟩ = T ⟨x₁, h₁⟩ + T ⟨x₂, h₂⟩ := by
    rw [← map_add]
    exact congrArg T (Subtype.ext rfl)
  have h12 : T ⟨x₁, h₁⟩ = T ⟨x₂, h₂⟩ :=
    eq_of_mem_of_finrank_le_one (S := LinearMap.range T) hU
      (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _) hne1 hne2
  exact hne3 (by rw [hsum, h12, add_self_eq_zero_two])

omit [DecidableEq ι] in
/-- A functional that does not vanish identically on `W` cuts a hyperplane out of `W`. -/
theorem finrank_inf_ker_add_one {φ : F2Vec ι →ₗ[ZMod 2] ZMod 2} (h : ∃ y ∈ W, φ y ≠ 0) :
    finrank (ZMod 2) ↥(W ⊓ LinearMap.ker φ) + 1 = finrank (ZMod 2) W := by
  classical
  obtain ⟨y, hy, hne⟩ := h
  set g : ↥W →ₗ[ZMod 2] ZMod 2 := φ ∘ₗ W.subtype with hgdef
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hval : g ⟨y, hy⟩ = 1 := by
    rcases hzmod (g ⟨y, hy⟩) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hsurj : Function.Surjective g := fun z => ⟨z • ⟨y, hy⟩, by
    rw [map_smul, hval, smul_eq_mul, mul_one]⟩
  have hrange : finrank (ZMod 2) (LinearMap.range g) = 1 := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hker : LinearMap.ker g = Submodule.comap W.subtype (LinearMap.ker φ) := by
    rw [hgdef, LinearMap.ker_comp]
  have hmap : finrank (ZMod 2) (Submodule.comap W.subtype (LinearMap.ker φ))
      = finrank (ZMod 2) ↥(W ⊓ LinearMap.ker φ) := by
    have he := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
      (Submodule.comap W.subtype (LinearMap.ker φ))).finrank_eq
    rw [he, Submodule.map_comap_subtype]
  rw [hrange, hker, hmap] at hrn
  omega

/-- `Ψ_W f : x ↦ f(x, ·)|_W`, the left action of `f` read as a map into the dual of `W`.  It is
the ambient form of the paper's `T_f` followed by restriction to `W`. -/
def restrictLeft (W : Submodule (ZMod 2) (F2Vec ι)) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    F2Vec ι →ₗ[ZMod 2] (↥W →ₗ[ZMod 2] ZMod 2) where
  toFun x := (f x).comp W.subtype
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

@[simp] theorem restrictLeft_apply (W : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (x : F2Vec ι) (z : ↥W) :
    restrictLeft W f x z = f x z := rfl

omit [DecidableEq ι] in
theorem restrictLeft_eq_zero_iff (x : F2Vec ι) :
    restrictLeft W f x = 0 ↔ ∀ y ∈ W, f x y = 0 := by
  constructor
  · intro h y hy
    exact congrArg (fun g => g ⟨y, hy⟩) h
  · intro h
    ext z
    exact h z z.2

omit [DecidableEq ι] in
theorem restrict_eq_restrictLeft_comp :
    f.restrict W = (restrictLeft W f) ∘ₗ W.subtype := rfl

omit [DecidableEq ι] in
theorem range_restrict_eq_map_restrictLeft :
    LinearMap.range (f.restrict W) = Submodule.map (restrictLeft W f) W := by
  rw [restrict_eq_restrictLeft_comp, LinearMap.range_comp, Submodule.range_subtype]

/-- The subspace of `W` on which `f(·, ·)|_W` is proportional to a fixed functional `ψ`.  When
`ψ` is a nonzero element of the range, this has codimension `rank(f|_W) - 1` in `W`
(`finrank_colineSpace_add`). -/
def colineSpace (W : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (ψ : ↥W →ₗ[ZMod 2] ZMod 2) :
    Submodule (ZMod 2) (F2Vec ι) :=
  W ⊓ Submodule.comap (restrictLeft W f) (Submodule.span (ZMod 2) {ψ})

omit [DecidableEq ι] in
theorem colineSpace_le {ψ : ↥W →ₗ[ZMod 2] ZMod 2} : colineSpace W f ψ ≤ W := inf_le_left

omit [DecidableEq ι] in
/-- **The codimension of a coline space.**  For `ψ ≠ 0` in the range of `f|_W`,
`dim (colineSpace W f ψ) + rank (f|_W) = dim W + 1`. -/
theorem finrank_colineSpace_add {ψ : ↥W →ₗ[ZMod 2] ZMod 2}
    (hψ : ψ ∈ LinearMap.range (f.restrict W)) (hψ0 : ψ ≠ 0) :
    finrank (ZMod 2) (colineSpace W f ψ) + bilinRankOn W f = finrank (ZMod 2) W + 1 := by
  classical
  have hkerP : LinearMap.ker (f.restrict W)
      ≤ Submodule.comap (f.restrict W) (Submodule.span (ZMod 2) {ψ}) := by
    intro z hz
    refine Submodule.mem_comap.2 ?_
    rw [show (f.restrict W) z = 0 from hz]
    exact Submodule.zero_mem _
  -- the preimage of the line is `ker T ⊔ span{z}` for any `z` with `T z = ψ`
  obtain ⟨z, hz⟩ := hψ
  have hz0 : z ≠ 0 := fun h => hψ0 (by rw [← hz, h, map_zero])
  have hznk : z ∉ LinearMap.ker (f.restrict W) := fun h => hψ0 (by rw [← hz]; exact h)
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hPeq : Submodule.comap (f.restrict W) (Submodule.span (ZMod 2) {ψ})
      = LinearMap.ker (f.restrict W) ⊔ Submodule.span (ZMod 2) {z} := by
    refine le_antisymm (fun u hu => ?_) (sup_le hkerP ?_)
    · have hu' : (f.restrict W) u ∈ Submodule.span (ZMod 2) {ψ} := hu
      rw [Submodule.mem_span_singleton] at hu'
      obtain ⟨c, hc⟩ := hu'
      rcases hzmod c with rfl | rfl
      · refine Submodule.mem_sup_left ?_
        show (f.restrict W) u = 0
        rw [← hc, zero_smul]
      · have hsub : u - z ∈ LinearMap.ker (f.restrict W) := by
          show (f.restrict W) (u - z) = 0
          rw [map_sub, hz, ← hc, one_smul, sub_self]
        have hrw : u = (u - z) + z := by abel
        rw [hrw]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hsub)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_comap.2 (by rw [hz]; exact Submodule.mem_span_singleton_self ψ)
  have hinf : LinearMap.ker (f.restrict W) ⊓ Submodule.span (ZMod 2) {z} = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have hu1 : u ∈ LinearMap.ker (f.restrict W) := hu.1
    have hu2 : u ∈ Submodule.span (ZMod 2) ({z} : Set ↥W) := hu.2
    rw [Submodule.mem_span_singleton] at hu2
    obtain ⟨c, rfl⟩ := hu2
    rcases hzmod c with rfl | rfl
    · rw [zero_smul]
    · rw [one_smul] at hu1 ⊢
      exact absurd hu1 hznk
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (f.restrict W)) (Submodule.span (ZMod 2) ({z} : Set ↥W))
  rw [hinf, finrank_bot, finrank_span_singleton hz0] at hsup
  have hrnT := LinearMap.finrank_range_add_finrank_ker (f.restrict W)
  have hcol : colineSpace W f ψ = Submodule.map W.subtype
      (Submodule.comap (f.restrict W) (Submodule.span (ZMod 2) {ψ})) := by
    rw [restrict_eq_restrictLeft_comp, Submodule.comap_comp, Submodule.map_comap_subtype]
    rfl
  have hcolrank : finrank (ZMod 2) (colineSpace W f ψ)
      = finrank (ZMod 2) (Submodule.comap (f.restrict W) (Submodule.span (ZMod 2) {ψ})) := by
    rw [hcol]
    exact ((Submodule.equivMapOfInjective W.subtype
      (Submodule.injective_subtype W) _).finrank_eq).symm
  have hbr : bilinRankOn W f = finrank (ZMod 2) (LinearMap.range (f.restrict W)) := rfl
  rw [hcolrank, hPeq, hbr]
  omega

omit [DecidableEq ι] in
/-- **Probe-free subspaces lie in a coline space.**  If for every pair of vectors of `U₁` one of
the three probes `f(x₁,·)`, `f(x₂,·)`, `f(x₁+x₂,·)` vanishes on `W`, then the image of `U₁` under
`restrictLeft W f` is at most a line, so `U₁ ≤ colineSpace W f ψ` for some nonzero `ψ` in the range
of `f|_W`. -/
theorem exists_colineSpace_of_no_probe {U₁ : Submodule (ZMod 2) (F2Vec ι)} (hU₁ : U₁ ≤ W)
    (hr : 1 ≤ bilinRankOn W f)
    (hbad : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₁,
      (∀ y ∈ W, f x₁ y = 0) ∨ (∀ y ∈ W, f x₂ y = 0) ∨ (∀ y ∈ W, f (x₁ + x₂) y = 0)) :
    ∃ ψ ∈ LinearMap.range (f.restrict W), ψ ≠ 0 ∧ U₁ ≤ colineSpace W f ψ := by
  classical
  set Ψ := restrictLeft W f with hΨ
  set S := Submodule.map Ψ U₁ with hS
  -- any two nonzero elements of `S` coincide
  have hpair : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ = 0 ∨ z₂ = 0 ∨ z₁ = z₂ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rcases hbad x₁ hx₁ x₂ hx₂ with h | h | h
    · exact Or.inl ((restrictLeft_eq_zero_iff (W := W) (f := f) x₁).2 h)
    · exact Or.inr (Or.inl ((restrictLeft_eq_zero_iff (W := W) (f := f) x₂).2 h))
    · refine Or.inr (Or.inr ?_)
      have h0 : Ψ x₁ + Ψ x₂ = 0 := by
        rw [← map_add]
        exact (restrictLeft_eq_zero_iff (W := W) (f := f) (x₁ + x₂)).2 h
      have := congrArg (fun z => z + Ψ x₂) h0
      simpa [add_assoc, add_self_eq_zero_two] using this
  have hSle : S ≤ LinearMap.range (f.restrict W) := by
    rw [range_restrict_eq_map_restrictLeft, hS]
    exact Submodule.map_mono hU₁
  by_cases hS0 : ∀ z ∈ S, z = 0
  · -- `U₁` is in the radical; any nonzero `ψ` in the range will do
    have hne : ∃ ψ ∈ LinearMap.range (f.restrict W), ψ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have : LinearMap.range (f.restrict W) = ⊥ :=
        Submodule.eq_bot_iff _ |>.2 fun z hz => hcon z hz
      have : bilinRankOn W f = 0 := by
        rw [bilinRankOn, this, finrank_bot]
      omega
    obtain ⟨ψ, hψ, hψ0⟩ := hne
    refine ⟨ψ, hψ, hψ0, fun x hx => ⟨hU₁ hx, ?_⟩⟩
    have hx0 : Ψ x = 0 := hS0 _ ⟨x, hx, rfl⟩
    show restrictLeft W f x ∈ Submodule.span (ZMod 2) {ψ}
    rw [show restrictLeft W f x = 0 from hx0]
    exact Submodule.zero_mem _
  · push_neg at hS0
    obtain ⟨ψ, hψS, hψ0⟩ := hS0
    refine ⟨ψ, hSle hψS, hψ0, fun x hx => ⟨hU₁ hx, ?_⟩⟩
    have hmem : Ψ x ∈ S := ⟨x, hx, rfl⟩
    show restrictLeft W f x ∈ Submodule.span (ZMod 2) {ψ}
    rcases hpair _ hmem _ hψS with h | h | h
    · rw [show restrictLeft W f x = 0 from h]
      exact Submodule.zero_mem _
    · exact absurd h hψ0
    · rw [show restrictLeft W f x = ψ from h]
      exact Submodule.mem_span_singleton_self ψ

end Probes

/-! ### The two stages of the proof of Lemma B.5

Sample a flag `Q ≤ U₁ ≤ U ≤ W` with `dim U₁ = p` and `dim U = ℓ`.  Either

* `U₁` carries a *probe pair* — two vectors `x₁, x₂` such that none of `f(x₁,·)`, `f(x₂,·)`,
  `f(x₁+x₂,·)` vanishes identically on `W` — in which case `rank (f|_U) ≤ 1` forces `U` into one
  of three hyperplanes of `W` (`card_bad_above_le`); or
* it does not, in which case `U₁` itself lies in one of the `≤ 2^r` coline spaces, each of
  codimension `r - 1` in `W` (`card_noProbePair_le`).

Because the interval count depends only on dimensions, both estimates are exactly the conditional
probabilities the paper's two-stage sampling wants, with no group action needed. -/

section Stages

open scoped Classical
open Grassmann.NonExpanding

variable {W Q : Submodule (ZMod 2) (F2Vec ι)} {f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)}

/-- `U₁` carries a *probe pair* for `f` on `W`: there are `x₁, x₂ ∈ U₁` such that none of the three
functionals `f(x₁,·)`, `f(x₂,·)`, `f(x₁+x₂,·)` vanishes identically on `W`. -/
def ProbePair (W : Submodule (ZMod 2) (F2Vec ι)) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (U₁ : Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  ∃ x₁ ∈ U₁, ∃ x₂ ∈ U₁,
    (∃ y ∈ W, f x₁ y ≠ 0) ∧ (∃ y ∈ W, f x₂ y ≠ 0) ∧ (∃ y ∈ W, f (x₁ + x₂) y ≠ 0)

/-- **Stage two.**  If `U₁` carries a probe pair, at most a `3·2^{-(ℓ-p)}` fraction of the
`ℓ`-spaces `U` between `U₁` and `W` can have `rank (f|_{U⊗U}) ≤ 1`: each such `U` lies in one of
the three hyperplanes `W ∩ ker f(x,·)`. -/
theorem card_bad_above_le {U₁ : Submodule (ZMod 2) (F2Vec ι)} {p ℓ : ℕ}
    (hp : finrank (ZMod 2) U₁ = p) (hpl : p ≤ ℓ) (hprobe : ProbePair W f U₁) :
    2 ^ (ℓ - p) * ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
      ≤ 3 * (sliceFinset U₁ W ℓ).card := by
  classical
  obtain ⟨x₁, hx₁, x₂, hx₂, h1, h2, h3⟩ := hprobe
  have hcover : (sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)
      ⊆ (sliceFinset U₁ (W ⊓ LinearMap.ker (f x₁)) ℓ)
        ∪ ((sliceFinset U₁ (W ⊓ LinearMap.ker (f x₂)) ℓ)
          ∪ (sliceFinset U₁ (W ⊓ LinearMap.ker (f (x₁ + x₂))) ℓ)) := by
    intro U hU
    rw [Finset.mem_filter] at hU
    obtain ⟨hUmem, hUbad⟩ := hU
    obtain ⟨hU₁U, hUW, hUdim⟩ := mem_sliceFinset.1 hUmem
    have hmk : ∀ x : F2Vec ι, (∀ y ∈ U, f x y = 0) →
        U ∈ sliceFinset U₁ (W ⊓ LinearMap.ker (f x)) ℓ := by
      intro x hx
      exact mem_sliceFinset.2 ⟨hU₁U, le_inf hUW (fun y hy => hx y hy), hUdim⟩
    rcases exists_apply_eq_zero_of_bilinRankOn_le_one hUbad (hU₁U hx₁) (hU₁U hx₂) with
      h | h | h
    · exact Finset.mem_union_left _ (hmk _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hmk _ h))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hmk _ h))
  have hstep : ∀ x : F2Vec ι, (∃ y ∈ W, f x y ≠ 0) →
      2 ^ (ℓ - p) * (sliceFinset U₁ (W ⊓ LinearMap.ker (f x)) ℓ).card
        ≤ (sliceFinset U₁ W ℓ).card := by
    intro x hx
    have := card_sliceFinset_mul_two_pow_le (A := U₁) (X := W ⊓ LinearMap.ker (f x)) (B := W)
      inf_le_left (t := ℓ) (j := 1) (by omega) (finrank_inf_ker_add_one hx)
    rwa [hp, mul_one] at this
  have hcard := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (sliceFinset U₁ (W ⊓ LinearMap.ker (f x₁)) ℓ)
    ((sliceFinset U₁ (W ⊓ LinearMap.ker (f x₂)) ℓ)
      ∪ (sliceFinset U₁ (W ⊓ LinearMap.ker (f (x₁ + x₂))) ℓ))
  have hu2 := Finset.card_union_le (sliceFinset U₁ (W ⊓ LinearMap.ker (f x₂)) ℓ)
    (sliceFinset U₁ (W ⊓ LinearMap.ker (f (x₁ + x₂))) ℓ)
  have s1 := hstep x₁ h1
  have s2 := hstep x₂ h2
  have s3 := hstep (x₁ + x₂) h3
  calc 2 ^ (ℓ - p) * ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
      ≤ 2 ^ (ℓ - p) * ((sliceFinset U₁ (W ⊓ LinearMap.ker (f x₁)) ℓ).card
          + ((sliceFinset U₁ (W ⊓ LinearMap.ker (f x₂)) ℓ).card
            + (sliceFinset U₁ (W ⊓ LinearMap.ker (f (x₁ + x₂))) ℓ).card)) := by
        refine Nat.mul_le_mul_left _ ?_
        omega
    _ ≤ 3 * (sliceFinset U₁ W ℓ).card := by
        rw [Nat.mul_add, Nat.mul_add]
        omega

/-- The elementary exponent inequality behind stage one: `a + r ≤ a·(r-1) + 2` for `a ≥ 1`,
`r ≥ 2`. -/
theorem add_le_mul_pred_add_two {a r : ℕ} (ha : 1 ≤ a) (hr : 2 ≤ r) :
    a + r ≤ a * (r - 1) + 2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [show r' + 2 - 1 = r' + 1 from by omega]
  have : (a' + 1) * (r' + 1) = a' * r' + a' + r' + 1 := by ring
  omega

/-- **Stage one.**  The `p`-spaces `U₁` between `Q` and `W` that carry *no* probe pair are at most
a `4·2^{-(p-q)}` fraction of all of them: each lies in one of the at most `2^r` coline spaces,
which have codimension `r - 1` in `W`. -/
theorem card_noProbePair_le {p : ℕ} (hQW : Q ≤ W)
    (hqp : finrank (ZMod 2) Q + 1 ≤ p) (hr : 2 ≤ bilinRankOn W f) :
    2 ^ (p - finrank (ZMod 2) Q) * ((sliceFinset Q W p).filter
        (fun U₁ => ¬ ProbePair W f U₁)).card
      ≤ 4 * (sliceFinset Q W p).card := by
  classical
  letI : Finite (↥W →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun g : ↥W →ₗ[ZMod 2] ZMod 2 => (g : ↥W → ZMod 2))
      DFunLike.coe_injective
  letI : Fintype (↥W →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  set r := bilinRankOn W f with hrdef
  set q := finrank (ZMod 2) Q with hqdef
  set Dnz : Finset (↥W →ₗ[ZMod 2] ZMod 2) :=
    Finset.univ.filter (fun ψ => ψ ∈ LinearMap.range (f.restrict W) ∧ ψ ≠ 0) with hDnz
  -- every probe-free `U₁` lies in one of the coline spaces
  have hcover : (sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)
      ⊆ Dnz.biUnion (fun ψ => sliceFinset Q (colineSpace W f ψ) p) := by
    intro U₁ hU₁
    rw [Finset.mem_filter] at hU₁
    obtain ⟨hmem, hnp⟩ := hU₁
    obtain ⟨hQU₁, hU₁W, hdim⟩ := mem_sliceFinset.1 hmem
    have hbad : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₁,
        (∀ y ∈ W, f x₁ y = 0) ∨ (∀ y ∈ W, f x₂ y = 0) ∨ (∀ y ∈ W, f (x₁ + x₂) y = 0) := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hcon
      push_neg at hcon
      exact hnp ⟨x₁, hx₁, x₂, hx₂, hcon.1, hcon.2.1, hcon.2.2⟩
    obtain ⟨ψ, hψ, hψ0, hle⟩ := exists_colineSpace_of_no_probe hU₁W (by omega) hbad
    refine Finset.mem_biUnion.2 ⟨ψ, ?_, mem_sliceFinset.2 ⟨hQU₁, hle, hdim⟩⟩
    rw [hDnz, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hψ, hψ0⟩
  -- each coline space is `(r-1)`-codimensional in `W`
  have hstep : ∀ ψ ∈ Dnz, 2 ^ ((p - q) * (r - 1)) * (sliceFinset Q (colineSpace W f ψ) p).card
      ≤ (sliceFinset Q W p).card := by
    intro ψ hψ
    rw [hDnz, Finset.mem_filter] at hψ
    have hdimcol := finrank_colineSpace_add hψ.2.1 hψ.2.2
    exact card_sliceFinset_mul_two_pow_le (A := Q) (X := colineSpace W f ψ) (B := W)
      colineSpace_le (t := p) (j := r - 1) (by omega) (by omega)
  -- the number of candidate lines is at most `2^r`
  have hDcard : Dnz.card ≤ 2 ^ r := by
    have hsub : Dnz ⊆ Finset.univ.filter (fun ψ => ψ ∈ LinearMap.range (f.restrict W)) := by
      intro ψ hψ
      rw [hDnz, Finset.mem_filter] at hψ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ.2.1⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [← Fintype.card_subtype,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range (f.restrict W)), ZMod.card]
    exact le_rfl
  -- union bound
  have hsum : 2 ^ ((p - q) * (r - 1))
      * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card
      ≤ 2 ^ r * (sliceFinset Q W p).card := by
    calc 2 ^ ((p - q) * (r - 1))
        * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card
        ≤ 2 ^ ((p - q) * (r - 1))
            * (∑ ψ ∈ Dnz, (sliceFinset Q (colineSpace W f ψ) p).card) :=
          Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le)
      _ = ∑ ψ ∈ Dnz, 2 ^ ((p - q) * (r - 1)) * (sliceFinset Q (colineSpace W f ψ) p).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _ψ ∈ Dnz, (sliceFinset Q W p).card := Finset.sum_le_sum hstep
      _ = Dnz.card * (sliceFinset Q W p).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ r * (sliceFinset Q W p).card := Nat.mul_le_mul_right _ hDcard
  -- cancel the common factor `2^{(p-q)(r-1)}`
  have hexp : 2 ^ (p - q) * 2 ^ r ≤ 4 * 2 ^ ((p - q) * (r - 1)) := by
    have hle : (p - q) + r ≤ (p - q) * (r - 1) + 2 :=
      add_le_mul_pred_add_two (by omega) hr
    calc 2 ^ (p - q) * 2 ^ r = 2 ^ ((p - q) + r) := by rw [pow_add]
      _ ≤ 2 ^ ((p - q) * (r - 1) + 2) := Nat.pow_le_pow_right (by norm_num) hle
      _ = 4 * 2 ^ ((p - q) * (r - 1)) := by rw [pow_add]; ring
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ ((p - q) * (r - 1)) from by positivity)
  calc 2 ^ ((p - q) * (r - 1)) * (2 ^ (p - q)
        * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card)
      = 2 ^ (p - q) * (2 ^ ((p - q) * (r - 1))
          * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card) := by ring
    _ ≤ 2 ^ (p - q) * (2 ^ r * (sliceFinset Q W p).card) := Nat.mul_le_mul_left _ hsum
    _ = (2 ^ (p - q) * 2 ^ r) * (sliceFinset Q W p).card := by ring
    _ ≤ (4 * 2 ^ ((p - q) * (r - 1))) * (sliceFinset Q W p).card :=
        Nat.mul_le_mul_right _ hexp
    _ = 2 ^ ((p - q) * (r - 1)) * (4 * (sliceFinset Q W p).card) := by ring

/-! ### Assembling the two stages -/

/-- **The flag double count.**  Both sides count the flags `Q ≤ U₁ ≤ U ≤ W` with `dim U₁ = p`,
`dim U = ℓ` and `P U`.  This is the sampling identity the paper's proof of Lemma B.5 uses without
proof; here it is a `Finset.sum_comm`, because the interval count is dimension-only. -/
theorem sum_card_flag (Q W : Submodule (ZMod 2) (F2Vec ι)) (p ℓ : ℕ)
    (P : Submodule (ZMod 2) (F2Vec ι) → Prop) [DecidablePred P] :
    ∑ U₁ ∈ sliceFinset Q W p, ((sliceFinset U₁ W ℓ).filter P).card
      = ∑ U ∈ (sliceFinset Q W ℓ).filter P, (sliceFinset Q U p).card := by
  classical
  have h1 : ∀ U₁ ∈ sliceFinset Q W p,
      ((sliceFinset U₁ W ℓ).filter P).card
        = (((sliceFinset Q W ℓ).filter P).filter (fun U => U₁ ≤ U)).card := by
    intro U₁ hU₁
    obtain ⟨hQU₁, _, _⟩ := mem_sliceFinset.1 hU₁
    congr 1
    ext U
    simp only [Finset.mem_filter, mem_sliceFinset]
    constructor
    · rintro ⟨⟨k1, k2, k3⟩, hP⟩
      exact ⟨⟨⟨le_trans hQU₁ k1, k2, k3⟩, hP⟩, k1⟩
    · rintro ⟨⟨⟨_, k2, k3⟩, hP⟩, k1⟩
      exact ⟨⟨k1, k2, k3⟩, hP⟩
  have h2 : ∀ U ∈ (sliceFinset Q W ℓ).filter P,
      (sliceFinset Q U p).card
        = ((sliceFinset Q W p).filter (fun U₁ => U₁ ≤ U)).card := by
    intro U hU
    rw [Finset.mem_filter] at hU
    obtain ⟨_, hUW, _⟩ := mem_sliceFinset.1 hU.1
    congr 1
    ext U₁
    simp only [Finset.mem_filter, mem_sliceFinset]
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact ⟨⟨k1, le_trans k2 hUW, k3⟩, k2⟩
    · rintro ⟨⟨k1, _, k3⟩, k2⟩
      exact ⟨k1, k2, k3⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- The flag double count with no predicate. -/
theorem sum_card_flag_total (Q W : Submodule (ZMod 2) (F2Vec ι)) (p ℓ : ℕ) :
    ∑ U₁ ∈ sliceFinset Q W p, (sliceFinset U₁ W ℓ).card
      = ∑ U ∈ sliceFinset Q W ℓ, (sliceFinset Q U p).card := by
  classical
  have h := sum_card_flag Q W p ℓ (fun _ => True)
  simpa using h

/-- The arithmetic that combines the two stage estimates `card_bad_above_le` and
`card_noProbePair_le` into the counting bound `card_bad_mul_two_pow_le`. -/
theorem b5_arith {X K A B Sg Sn M G N m n : ℕ} (hKA : 0 < K * A)
    (hXK : X * K = Sg + Sn) (hg : B * Sg ≤ 3 * M * G) (hn : Sn ≤ M * N)
    (hN : A * N ≤ 4 * m) (hG : G ≤ m) (hBA : B ≤ A) (hmM : m * M = n * K) :
    X * B ≤ 8 * n := by
  refine Nat.le_of_mul_le_mul_right ?_ hKA
  calc (X * B) * (K * A) = A * (B * (X * K)) := by ring
    _ = A * (B * Sg) + B * (A * Sn) := by rw [hXK]; ring
    _ ≤ A * (3 * M * G) + B * (A * (M * N)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hg)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))
    _ = 3 * M * (A * G) + B * M * (A * N) := by ring
    _ ≤ 3 * M * (A * m) + B * M * (4 * m) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG))
          (Nat.mul_le_mul_left _ hN)
    _ = (m * M) * (3 * A + 4 * B) := by ring
    _ ≤ (m * M) * (8 * A) := Nat.mul_le_mul_left _ (by omega)
    _ = (8 * n) * (K * A) := by rw [hmM]; ring

/-- **Lemma B.5, counting form.**  At most `8·2^{-⌊(ℓ-q)/2⌋}` of the `ℓ`-spaces between `Q` and
`W` restrict `f` to rank at most one. -/
theorem card_bad_mul_two_pow_le {ℓ : ℕ} (hQW : Q ≤ W)
    (hqℓ : finrank (ZMod 2) Q + 2 ≤ ℓ) (hℓW : ℓ ≤ finrank (ZMod 2) W)
    (hr : 2 ≤ bilinRankOn W f) :
    ((sliceFinset Q W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
        * 2 ^ ((ℓ - finrank (ZMod 2) Q) / 2)
      ≤ 8 * (sliceFinset Q W ℓ).card := by
  classical
  set q := finrank (ZMod 2) Q with hqdef
  set b := (ℓ - q) / 2 with hbdef
  set p := ℓ - b with hpdef
  have hq2 : q + 2 ≤ ℓ := hqℓ
  have hqp : q + 1 ≤ p := by omega
  have hpl : p ≤ ℓ := by omega
  have hlp : ℓ - p = b := by omega
  have hba : b ≤ p - q := by omega
  set M := gauss2 (finrank (ZMod 2) W - p) (ℓ - p) with hMdef
  set K := gauss2 (ℓ - q) (p - q) with hKdef
  have hKpos : 0 < K := gauss2_pos (by omega)
  have hKA : 0 < K * 2 ^ (p - q) := by positivity
  -- the two fibre counts are constant
  have hKval : ∀ U ∈ sliceFinset Q W ℓ, (sliceFinset Q U p).card = K := by
    intro U hU
    obtain ⟨hQU, _, hUdim⟩ := mem_sliceFinset.1 hU
    rw [card_sliceFinset_eq_gauss2 hQU (by omega), hUdim, hKdef]
  have hMval : ∀ U₁ ∈ sliceFinset Q W p, (sliceFinset U₁ W ℓ).card = M := by
    intro U₁ hU₁
    obtain ⟨_, hU₁W, hU₁dim⟩ := mem_sliceFinset.1 hU₁
    rw [card_sliceFinset_eq_gauss2 hU₁W (by omega), hU₁dim, hMdef]
  -- the two double counts
  have hnumsum : ∑ U₁ ∈ sliceFinset Q W p,
      ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
      = ((sliceFinset Q W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card * K := by
    rw [sum_card_flag Q W p ℓ (fun U => bilinRankOn U f ≤ 1),
      Finset.sum_congr rfl (fun U hU => hKval U (Finset.mem_filter.1 hU).1),
      Finset.sum_const, smul_eq_mul]
  have htot : (sliceFinset Q W p).card * M = (sliceFinset Q W ℓ).card * K := by
    have h1 : ∑ U₁ ∈ sliceFinset Q W p, (sliceFinset U₁ W ℓ).card
        = (sliceFinset Q W p).card * M := by
      rw [Finset.sum_congr rfl hMval, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ U ∈ sliceFinset Q W ℓ, (sliceFinset Q U p).card
        = (sliceFinset Q W ℓ).card * K := by
      rw [Finset.sum_congr rfl hKval, Finset.sum_const, smul_eq_mul]
    rw [← h1, ← h2, sum_card_flag_total]
  -- split the outer sum on whether `U₁` carries a probe pair
  have hsplit := Finset.sum_filter_add_sum_filter_not (sliceFinset Q W p) (ProbePair W f)
    (fun U₁ => ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card)
  have hg : 2 ^ b * (∑ U₁ ∈ (sliceFinset Q W p).filter (ProbePair W f),
      ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card)
      ≤ 3 * M * ((sliceFinset Q W p).filter (ProbePair W f)).card := by
    rw [Finset.mul_sum]
    calc ∑ U₁ ∈ (sliceFinset Q W p).filter (ProbePair W f),
          2 ^ b * ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
        ≤ ∑ _U₁ ∈ (sliceFinset Q W p).filter (ProbePair W f), 3 * M := by
          refine Finset.sum_le_sum fun U₁ hU₁ => ?_
          rw [Finset.mem_filter] at hU₁
          obtain ⟨_, hU₁W, hU₁dim⟩ := mem_sliceFinset.1 hU₁.1
          have := card_bad_above_le (W := W) (f := f) hU₁dim hpl hU₁.2
          rw [hlp, hMval U₁ hU₁.1] at this
          exact this
      _ = 3 * M * ((sliceFinset Q W p).filter (ProbePair W f)).card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hn : (∑ U₁ ∈ (sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁),
      ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card)
      ≤ M * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card := by
    calc ∑ U₁ ∈ (sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁),
          ((sliceFinset U₁ W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card
        ≤ ∑ _U₁ ∈ (sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁), M := by
          refine Finset.sum_le_sum fun U₁ hU₁ => ?_
          rw [Finset.mem_filter] at hU₁
          rw [← hMval U₁ hU₁.1]
          exact Finset.card_filter_le _ _
      _ = M * ((sliceFinset Q W p).filter (fun U₁ => ¬ ProbePair W f U₁)).card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hN := card_noProbePair_le (W := W) (Q := Q) (f := f) (p := p) hQW (by omega) hr
  have hG : ((sliceFinset Q W p).filter (ProbePair W f)).card ≤ (sliceFinset Q W p).card :=
    Finset.card_filter_le _ _
  refine b5_arith (K := K) (A := 2 ^ (p - q)) (B := 2 ^ b) (M := M) hKA ?_ hg hn ?_ hG ?_ htot
  · rw [← hnumsum, ← hsplit]
  · rw [← hqdef] at hN
    exact hN
  · exact Nat.pow_le_pow_right (by norm_num) hba

end Stages

open scoped Classical in
/-- **Lemma B.5 of TR26-179, relative form.**  The hypothesis of Lemma B.5 is used only to know
that `f` already has rank at least two *on `W`*, so the lemma may be stated with that hypothesis
directly.  This is the form Step 1 of Lemma 5.16 needs: there the codimension of the zoom-out has
to be measured inside `𝔽₂^E` rather than in the ambient `𝔽₂^ι`, and
`2 + 2·codim_{𝔽₂^E} W ≤ rank f` gives `2 ≤ rank (f|_{W ⊗ W})` just as well
(via `bilinRank_le_bilinRankOn_add` applied inside `𝔽₂^E`). -/
theorem prob_bilinRankOn_le_one_of_two_le
    (W Q : Submodule (ZMod 2) (F2Vec ι)) (hQW : Q ≤ W) (ℓ : ℕ)
    (hq : finrank (ZMod 2) Q + 2 ≤ ℓ) (hℓ : ℓ ≤ finrank (ZMod 2) W)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hr : 2 ≤ bilinRankOn W f) :
    ((Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
        Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ ∧ bilinRankOn U f ≤ 1)).card : ℝ)
      / ((Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
        Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ)).card : ℝ)
      ≤ (2 : ℝ) ^ ((4 : ℝ) - ((ℓ : ℝ) - (finrank (ZMod 2) Q : ℝ)) / 2) := by
  classical
  have hden : (Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
      Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ)) = sliceFinset Q W ℓ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sliceFinset]
  have hnum : (Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
      Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ ∧ bilinRankOn U f ≤ 1))
      = (sliceFinset Q W ℓ).filter (fun U => bilinRankOn U f ≤ 1) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sliceFinset]
    tauto
  rw [hden, hnum]
  set q := finrank (ZMod 2) Q with hqdef
  set b := (ℓ - q) / 2 with hbdef
  set X := ((sliceFinset Q W ℓ).filter (fun U => bilinRankOn U f ≤ 1)).card with hXdef
  set n := (sliceFinset Q W ℓ).card with hndef
  have hmain : X * 2 ^ b ≤ 8 * n := card_bad_mul_two_pow_le hQW hq hℓ hr
  -- the target bound, rewritten as `8 / 2^b`
  have hbnat : ℓ ≤ q + 2 * b + 1 := by omega
  have hexp : (3 : ℝ) - (b : ℝ) ≤ (4 : ℝ) - ((ℓ : ℝ) - (q : ℝ)) / 2 := by
    have hc : (ℓ : ℝ) ≤ (q : ℝ) + 2 * (b : ℝ) + 1 := by exact_mod_cast hbnat
    linarith
  have hrhs : (8 : ℝ) / 2 ^ b ≤ (2 : ℝ) ^ ((4 : ℝ) - ((ℓ : ℝ) - (q : ℝ)) / 2) := by
    have h1 : (2 : ℝ) ^ ((3 : ℝ) - (b : ℝ)) = (8 : ℝ) / 2 ^ b := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
      norm_num
    rw [← h1]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hexp
  refine le_trans ?_ hrhs
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have hX0 : X = 0 := by
      have : X ≤ n := by rw [hXdef, hndef]; exact Finset.card_filter_le _ _
      omega
    rw [hX0, hn0]
    norm_num
    positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hbR : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [div_le_div_iff₀ hnR hbR]
    have : ((X * 2 ^ b : ℕ) : ℝ) ≤ ((8 * n : ℕ) : ℝ) := by exact_mod_cast hmain
    push_cast at this
    linarith

open scoped Classical in
/-- Lemma B.5 of TR26-179: for `Q ⊆ W ⊆ V` with `dim Q = q` and `q + 2 ≤ ℓ ≤ dim W`, and any
bilinear form `f` with `rank f ≥ 2 + 2 · codim W`,

`P_{U ∈ Gr(W, ℓ)} [ rank (f|_{U ⊗ U}) ≤ 1 | Q ⊆ U ] ≤ 2 ^ (4 - (ℓ - q)/2)`.

The probability is expressed as an explicit counting ratio over the (finite) set of
`ℓ`-dimensional subspaces of `W` containing `Q`; the conditioning event is nonempty
(`one_le_card_zoom_window`), so the ratio is a conditional probability. -/
theorem prob_bilinRankOn_le_one
    (W Q : Submodule (ZMod 2) (F2Vec ι)) (hQW : Q ≤ W) (ℓ : ℕ)
    (hq : finrank (ZMod 2) Q + 2 ≤ ℓ) (hℓ : ℓ ≤ finrank (ZMod 2) W)
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) (hf : 2 + 2 * codim W ≤ bilinRank f) :
    ((Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
        Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ ∧ bilinRankOn U f ≤ 1)).card : ℝ)
      / ((Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
        Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ)).card : ℝ)
      ≤ (2 : ℝ) ^ ((4 : ℝ) - ((ℓ : ℝ) - (finrank (ZMod 2) Q : ℝ)) / 2) :=
  prob_bilinRankOn_le_one_of_two_le W Q hQW ℓ hq hℓ f (two_le_bilinRankOn_of_bilinRank W f hf)

open scoped Classical in
/-- **Non-vacuity of Lemma B.5.**  Under its hypotheses the conditioning event `Q ⊆ U ⊆ W`,
`dim U = ℓ` is nonempty, so the ratio bounded by `prob_bilinRankOn_le_one` is a conditional
probability and not the `0/0 = 0` of an empty sample space. -/
theorem one_le_card_zoom_window (W Q : Submodule (ZMod 2) (F2Vec ι)) (hQW : Q ≤ W) (ℓ : ℕ)
    (hq : finrank (ZMod 2) Q ≤ ℓ) (hℓ : ℓ ≤ finrank (ZMod 2) W) :
    1 ≤ (Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
      Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ)).card := by
  classical
  have h : (Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec ι) =>
      Q ≤ U ∧ U ≤ W ∧ finrank (ZMod 2) U = ℓ)) = sliceFinset Q W ℓ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sliceFinset]
  rw [h]
  exact one_le_card_sliceFinset hQW hq hℓ

end

end Hardness.FourToOne
