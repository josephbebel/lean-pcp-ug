import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Quotient pullback completion

Lemmas 5.2–5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), repeatedly use the same algebraic step: choose vectors whose images
span a quotient, then add vectors spanning the part killed by the quotient map. This file proves
that step in general form: the combined family spans (`span_pullback_completion_eq_top`), is
linearly independent, and is a basis (`pullbackCompletionBasis` and its quotient and
submodule versions), and the lifted-block coordinates of a vector depend only on its image in
the quotient.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y

variable {K : Type u} {E : Type v} {F : Type w} {ι : Type x} {κ : Type y}
variable [DivisionRing K] [AddCommGroup E] [AddCommGroup F]
variable [Module K E] [Module K F]

/--
TR18-006 Section 5 quotient-pullback completion step.

If the `u`-vectors span the image of a linear map `f`, and the `v`-vectors
span everything in the kernel of `f`, then the combined family spans the whole
domain.  This is the abstract form of "pull back a quotient basis, then
complete inside the quotient kernel" used in Lemmas 5.2--5.4.
-/
theorem NormalForm.PullbackBasis.span_pullback_completion_eq_top
    (f : E →ₗ[K] F) (u : ι → E) (v : κ → E)
    (hu : (Submodule.span K (Set.range u)).map f = LinearMap.range f)
    (hv : LinearMap.ker f ≤ Submodule.span K (Set.range v)) :
    Submodule.span K (Set.range (Sum.elim u v)) = ⊤ := by
  rw [Set.Sum.elim_range, Submodule.span_union]
  apply le_antisymm le_top
  intro x _hx
  have hfx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  have hfx_map : f x ∈ (Submodule.span K (Set.range u)).map f := by
    rwa [hu]
  rcases hfx_map with ⟨y, hy, hfy⟩
  have hdiff_ker : x - y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    simp [map_sub, hfy]
  have hdiff_v : x - y ∈ Submodule.span K (Set.range v) := hv hdiff_ker
  have hy_sup :
      y ∈ Submodule.span K (Set.range u) ⊔ Submodule.span K (Set.range v) :=
    (show Submodule.span K (Set.range u) ≤
      Submodule.span K (Set.range u) ⊔ Submodule.span K (Set.range v) from le_sup_left) hy
  have hdiff_sup :
      x - y ∈ Submodule.span K (Set.range u) ⊔ Submodule.span K (Set.range v) :=
    (show Submodule.span K (Set.range v) ≤
      Submodule.span K (Set.range u) ⊔ Submodule.span K (Set.range v) from le_sup_right)
      hdiff_v
  have hsum :
      y + (x - y) ∈ Submodule.span K (Set.range u) ⊔
          Submodule.span K (Set.range v) :=
    Submodule.add_mem _ hy_sup hdiff_sup
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum

/--
TR18-006 Section 5 quotient-map form of pullback completion.

For a quotient map `N.mkQ`, it is enough for the lifted vectors to span
the whole quotient and for the completion vectors to span `N`.
-/
theorem NormalForm.PullbackBasis.span_quotient_pullback_completion_eq_top
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv : N ≤ Submodule.span K (Set.range v)) :
    Submodule.span K (Set.range (Sum.elim u v)) = ⊤ := by
  apply NormalForm.PullbackBasis.span_pullback_completion_eq_top
    (f := N.mkQ) (u := u) (v := v)
  · rw [hu, N.range_mkQ]
  · rw [N.ker_mkQ]
    exact hv

/--
If the image family `f ∘ u` is linearly independent, then the span of `u` is
disjoint from the kernel of `f`.  This is the independence half of the Section
5 quotient-pullback move.
-/
theorem NormalForm.PullbackBasis.disjoint_span_ker_of_linearIndependent_image
    (f : E →ₗ[K] F) (u : ι → E)
    (hu : LinearIndependent K (f ∘ u)) :
    Disjoint (Submodule.span K (Set.range u)) (LinearMap.ker f) := by
  rw [Submodule.disjoint_def]
  intro x hxspan hxker
  rw [LinearMap.mem_ker] at hxker
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxspan
  subst x
  simp only [map_finsuppSum, map_smul] at hxker
  obtain rfl := linearIndependent_iff.mp hu c hxker
  simp

/--
TR18-006 Section 5 quotient-pullback independence step.

If the lifted quotient vectors have independent images under `f`, and the
completion vectors are independent inside the kernel of `f`, then the combined
family is independent.
-/
theorem NormalForm.PullbackBasis.linearIndependent_pullback_completion
    (f : E →ₗ[K] F) (u : ι → E) (v : κ → E)
    (hu : LinearIndependent K (f ∘ u))
    (hv : LinearIndependent K v)
    (hvker : Submodule.span K (Set.range v) ≤ LinearMap.ker f) :
    LinearIndependent K (Sum.elim u v) := by
  have hu_upstairs : LinearIndependent K u :=
    LinearIndependent.of_comp f hu
  have hdis_u_ker :
      Disjoint (Submodule.span K (Set.range u)) (LinearMap.ker f) :=
    NormalForm.PullbackBasis.disjoint_span_ker_of_linearIndependent_image f u hu
  have hdis :
      Disjoint (Submodule.span K (Set.range u)) (Submodule.span K (Set.range v)) :=
    Disjoint.mono le_rfl hvker hdis_u_ker
  exact LinearIndependent.sum_type hu_upstairs hv hdis

/--
TR18-006 Section 5 quotient-map form of pullback independence.

For a quotient map `N.mkQ`, independent quotient lifts together with an
independent family spanning a subspace of `N` form an independent family.
-/
theorem NormalForm.PullbackBasis.linearIndependent_quotient_pullback_completion
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu : LinearIndependent K (N.mkQ ∘ u))
    (hv : LinearIndependent K v)
    (hvN : Submodule.span K (Set.range v) ≤ N) :
    LinearIndependent K (Sum.elim u v) := by
  apply NormalForm.PullbackBasis.linearIndependent_pullback_completion
    (f := N.mkQ) (u := u) (v := v) hu hv
  rwa [N.ker_mkQ]

/--
TR18-006 Section 5 pullback basis completion for an arbitrary linear map.

If the `u`-family maps to a basis of `range f` and the `v`-family is a basis of
`ker f`, then their union is a basis of the domain.  This is the exact
linear-algebra statement behind the paper's quotient pullback language.
-/
noncomputable def NormalForm.PullbackBasis.pullbackCompletionBasis
    (f : E →ₗ[K] F) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (f ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map f = LinearMap.range f)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = LinearMap.ker f) :
    Basis (ι ⊕ κ) K E :=
  Basis.mk
    (NormalForm.PullbackBasis.linearIndependent_pullback_completion f u v hu_ind hv_ind
      (by rw [hv_span]))
    (by
      rw [NormalForm.PullbackBasis.span_pullback_completion_eq_top f u v hu_span
        (by rw [hv_span])])

/--
In a quotient-pullback completion basis, the `Sum.inl` coordinates depend only
on the image under the quotient map.  Equivalently, adding a vector in the
completed kernel block can only change `Sum.inr` coordinates.

This is the coordinate transport used in §5.5: once a row is known after passing
to the next quotient, the arbitrary kernel-completion rows of the chosen basis
cannot alter the coordinates in the lifted quotient block.
-/
theorem NormalForm.PullbackBasis.pullbackCompletionBasis_repr_inl_eq_of_map_eq
    (f : E →ₗ[K] F) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (f ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map f = LinearMap.range f)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = LinearMap.ker f)
    {x y : E} (hxy : f x = f y) (j : ι) :
    (NormalForm.PullbackBasis.pullbackCompletionBasis f u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl j) =
      (NormalForm.PullbackBasis.pullbackCompletionBasis f u v hu_ind hu_span hv_ind hv_span).repr y
        (Sum.inl j) := by
  classical
  let b := NormalForm.PullbackBasis.pullbackCompletionBasis f u v hu_ind hu_span hv_ind hv_span
  have hdiffKer : x - y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    simp [map_sub, hxy]
  have hdiffSpanV : x - y ∈ Submodule.span K (Set.range v) := by
    rwa [hv_span]
  have hspanImage :
      (⇑b) '' Set.range (Sum.inr : κ → ι ⊕ κ) = Set.range v := by
    ext z
    constructor
    · rintro ⟨coord, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      simp [b, NormalForm.PullbackBasis.pullbackCompletionBasis]
    · rintro ⟨k, rfl⟩
      refine ⟨Sum.inr k, ⟨k, rfl⟩, ?_⟩
      simp [b, NormalForm.PullbackBasis.pullbackCompletionBasis]
  have hdiffSpanB :
      x - y ∈ Submodule.span K ((⇑b) '' Set.range (Sum.inr : κ → ι ⊕ κ)) := by
    rwa [hspanImage]
  have hsupp :=
    Module.Basis.repr_support_subset_of_mem_span b
      (Set.range (Sum.inr : κ → ι ⊕ κ)) hdiffSpanB
  have hcoordZero : b.repr (x - y) (Sum.inl j) = 0 := by
    by_contra hne
    have hmem : Sum.inl j ∈ (b.repr (x - y)).support :=
      Finsupp.mem_support_iff.mpr hne
    rcases hsupp hmem with ⟨k, hk⟩
    cases hk
  have hsubCoord : (b.repr x - b.repr y) (Sum.inl j) = 0 := by
    simpa [map_sub] using hcoordZero
  rw [Finsupp.sub_apply] at hsubCoord
  exact sub_eq_zero.mp hsubCoord

/--
TR18-006 Section 5 ambient independence for an arbitrary rowspace projection.
The family produced inside a rowspace remains linearly independent after
viewing it as an ambient family.
-/
theorem NormalForm.PullbackBasis.pullback_ambient_linearIndependent
    (W : Submodule K E) (f : W →ₗ[K] F) (u : ι → W) (v : κ → W)
    (hu_ind : LinearIndependent K (f ∘ u))
    (hv_ind : LinearIndependent K v)
    (hv_kernel : Submodule.span K (Set.range v) ≤ LinearMap.ker f) :
    LinearIndependent K (fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) := by
  have hliW : LinearIndependent K (Sum.elim u v) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion f u v hu_ind hv_ind
      hv_kernel
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := Sum.elim u v) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
TR18-006 Section 5 ambient span for an arbitrary rowspace projection.  If the
lifted quotient vectors span the projection image and the completion vectors
span the killed part, then the ambient span is exactly the rowspace.
-/
theorem NormalForm.PullbackBasis.pullback_ambient_span_eq
    (W : Submodule K E) (f : W →ₗ[K] F) (u : ι → W) (v : κ → W)
    (hu_span : (Submodule.span K (Set.range u)).map f = LinearMap.range f)
    (hv_span : LinearMap.ker f ≤ Submodule.span K (Set.range v)) :
    Submodule.span K (Set.range fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) =
      W := by
  let family : ι ⊕ κ → W := Sum.elim u v
  have hspanW : Submodule.span K (Set.range family) = ⊤ :=
    NormalForm.PullbackBasis.span_pullback_completion_eq_top f u v hu_span hv_span
  calc
    Submodule.span K (Set.range fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) =
        (Submodule.span K (Set.range family)).map W.subtype := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨family s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = (⊤ : Submodule K W).map W.subtype := by
          rw [hspanW]
    _ = W := by
          ext x
          constructor
          · rintro ⟨w, _hw, rfl⟩
            exact w.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
The ambient span of a basis of a submodule is exactly that submodule.
This is the range-basis analogue of including a kernel basis into its ambient
domain.
-/
theorem submodule_span_subtype_basis_eq
    (S : Submodule K F) {η : Type*} (b : Basis η K S) :
    Submodule.span K (Set.range fun i => (b i : F)) = S := by
  calc
    Submodule.span K (Set.range fun i => (b i : F)) =
        (Submodule.span K (Set.range b)).map S.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
    _ = (⊤ : Submodule K S).map S.subtype := by
          rw [b.span_eq]
    _ = S := by
          ext x
          constructor
          · rintro ⟨s, _hs, rfl⟩
            exact s.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/-- A fixed finite basis of the range of a linear map. -/
noncomputable def linearMapRangeFinBasis
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    Module.Basis (Fin (Module.finrank K (LinearMap.range f))) K (LinearMap.range f) :=
  Module.finBasisOfFinrankEq K (LinearMap.range f) rfl

/-- Choose representatives in the domain for the fixed finite range basis. -/
noncomputable def linearMapRangeBasisLift
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    Fin (Module.finrank K (LinearMap.range f)) → E :=
  fun j => Classical.choose (linearMapRangeFinBasis f j).2

/-- The chosen range-basis representatives map to the range basis. -/
theorem linearMapRangeBasisLift_apply
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)]
    (j : Fin (Module.finrank K (LinearMap.range f))) :
    f (linearMapRangeBasisLift f j) = linearMapRangeFinBasis f j :=
  Classical.choose_spec (linearMapRangeFinBasis f j).2

/-- The chosen range-basis representatives are linearly independent in the domain. -/
theorem linearMapRangeBasisLift_linearIndependent
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    LinearIndependent K (linearMapRangeBasisLift f) := by
  have hb_ind :
      LinearIndependent K (fun j => (linearMapRangeFinBasis f j : F)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun j => linearMapRangeFinBasis f j)
        (linearMapRangeFinBasis f).linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have hfun :
      f ∘ linearMapRangeBasisLift f =
        fun j => (linearMapRangeFinBasis f j : F) := by
    funext j
    exact linearMapRangeBasisLift_apply f j
  have himage : LinearIndependent K (f ∘ linearMapRangeBasisLift f) := by
    rw [hfun]
    exact hb_ind
  exact LinearIndependent.of_comp f himage

/-- The chosen range-basis representatives span the whole range after applying `f`. -/
theorem linearMapRangeBasisLift_span
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.range f)] :
    (Submodule.span K (Set.range (linearMapRangeBasisLift f))).map f =
      LinearMap.range f := by
  have hfun :
      f ∘ linearMapRangeBasisLift f =
        fun j => (linearMapRangeFinBasis f j : F) := by
    funext j
    exact linearMapRangeBasisLift_apply f j
  have hbasis_span :
      Submodule.span K (Set.range fun j => (linearMapRangeFinBasis f j : F)) =
        LinearMap.range f :=
    submodule_span_subtype_basis_eq (LinearMap.range f) (linearMapRangeFinBasis f)
  rw [Submodule.map_span, ← Set.range_comp]
  change Submodule.span K (Set.range (f ∘ linearMapRangeBasisLift f)) =
    LinearMap.range f
  rw [hfun, hbasis_span]

/-- A fixed finite basis of the kernel of a linear map. -/
noncomputable def linearMapKernelFinBasis
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.ker f)] :
    Module.Basis (Fin (Module.finrank K (LinearMap.ker f))) K (LinearMap.ker f) :=
  Module.finBasisOfFinrankEq K (LinearMap.ker f) rfl

/-- Include the fixed finite kernel basis into the domain of the map. -/
noncomputable def linearMapKernelBasisInclusion
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.ker f)] :
    Fin (Module.finrank K (LinearMap.ker f)) → E :=
  fun j => linearMapKernelFinBasis f j

/-- The included finite kernel basis is linearly independent in the domain. -/
theorem linearMapKernelBasisInclusion_linearIndependent
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.ker f)] :
    LinearIndependent K (linearMapKernelBasisInclusion f) := by
  exact LinearIndependent.map' (linearMapKernelFinBasis f).linearIndependent
    (LinearMap.ker f).subtype (Submodule.ker_subtype _)

/-- The included finite kernel basis spans exactly the kernel. -/
theorem linearMapKernelBasisInclusion_span
    (f : E →ₗ[K] F) [Module.Finite K (LinearMap.ker f)] :
    Submodule.span K (Set.range (linearMapKernelBasisInclusion f)) =
      LinearMap.ker f := by
  have hrange :
      Set.range (linearMapKernelBasisInclusion f) =
        (⇑(LinearMap.ker f).subtype) '' Set.range (linearMapKernelFinBasis f) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange]
  calc
    Submodule.span K
        ((⇑(LinearMap.ker f).subtype) '' Set.range (linearMapKernelFinBasis f)) =
        (Submodule.span K (Set.range (linearMapKernelFinBasis f))).map
          (LinearMap.ker f).subtype := by
          rw [Submodule.map_span]
    _ = (⊤ : Submodule K (LinearMap.ker f)).map (LinearMap.ker f).subtype := by
          rw [(linearMapKernelFinBasis f).span_eq]
    _ = LinearMap.ker f := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
TR18-006 Section 5 quotient-pullback basis completion.

If the lifted `u`-family is a basis of the quotient image and the `v`-family is
a basis of the killed subspace `N`, then their union is a basis of the original
space.  This is the basis-level algebraic core behind the pullback/completion
steps in Lemmas 5.2--5.4.
-/
noncomputable def NormalForm.PullbackBasis.quotientPullbackCompletionBasis
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N) :
    Basis (ι ⊕ κ) K E :=
  NormalForm.PullbackBasis.pullbackCompletionBasis N.mkQ u v hu_ind (by rw [hu_span, N.range_mkQ])
    hv_ind (by rw [hv_span, N.ker_mkQ])

/--
The quotient basis induced by the lifted family used in
`NormalForm.PullbackBasis.quotientPullbackCompletionBasis`.
-/
noncomputable def NormalForm.PullbackBasis.quotientPullbackImageBasis
    (N : Submodule K E) (u : ι → E)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤) :
    Basis ι K (E ⧸ N) :=
  Basis.mk hu_ind (by
    rw [← hu_span, Submodule.map_span, ← Set.range_comp])

/--
Quotient-map specialization of
`NormalForm.PullbackBasis.pullbackCompletionBasis_repr_inl_eq_of_map_eq`.
-/
theorem NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_of_mkQ_eq
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N)
    {x y : E} (hxy : N.mkQ x = N.mkQ y) (j : ι) :
    (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl j) =
      (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr y
        (Sum.inl j) := by
  exact NormalForm.PullbackBasis.pullbackCompletionBasis_repr_inl_eq_of_map_eq N.mkQ u v hu_ind
    (by rw [hu_span, N.range_mkQ]) hv_ind (by rw [hv_span, N.ker_mkQ]) hxy j

/--
In a quotient-pullback completion basis, an upstairs `Sum.inl` coordinate is
exactly the corresponding coordinate of the quotient image in any quotient
basis whose vectors are the images of the lifted family.

This is the coordinate form needed to transport §5.2 row displays through the
nested §5.1 quotient-pullback completions.
-/
theorem NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_basis_repr
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (q : Basis ι K (E ⧸ N))
    (hlift : N.mkQ ∘ u = q)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N)
    (x : E) (j : ι) :
    (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl j) =
      q.repr (N.mkQ x) j := by
  classical
  let b := NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span
  let coordInl : (ι ⊕ κ →₀ K) →ₗ[K] K :=
    { toFun := fun c => c (Sum.inl j)
      map_add' := by intro c d; simp
      map_smul' := by intro a c; simp }
  let coordQ : (ι →₀ K) →ₗ[K] K :=
    { toFun := fun c => c j
      map_add' := by intro c d; simp
      map_smul' := by intro a c; simp }
  let lhs : E →ₗ[K] K := coordInl.comp b.repr.toLinearMap
  let rhs : E →ₗ[K] K := (coordQ.comp q.repr.toLinearMap).comp N.mkQ
  have hlin : lhs = rhs := by
    apply b.ext
    intro s
    cases s with
    | inl k =>
      have hb : b (Sum.inl k) = u k := by
        simp [b, NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
          NormalForm.PullbackBasis.pullbackCompletionBasis]
      have hq : q k = N.mkQ (u k) := by
        exact (congrFun hlift k).symm
      have hmk : N.mkQ (b (Sum.inl k)) = q k := by
        rw [hb, ← hq]
      by_cases hkj : k = j
      · subst j
        simp [lhs, rhs, coordInl, coordQ, hmk]
        change (Finsupp.single (Sum.inl k) 1) (Sum.inl k) =
          (Finsupp.single k 1) k
        simp
      · simp [lhs, rhs, coordInl, coordQ, hmk]
        change (Finsupp.single (Sum.inl k) 1) (Sum.inl j) =
          (Finsupp.single k 1) j
        simp [hkj]
    | inr k =>
      have hb : b (Sum.inr k) = v k := by
        simp [b, NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
          NormalForm.PullbackBasis.pullbackCompletionBasis]
      have hvk : v k ∈ N := by
        rw [← hv_span]
        exact Submodule.subset_span ⟨k, rfl⟩
      have hmk : N.mkQ (v k) = 0 := by
        have hker : v k ∈ LinearMap.ker N.mkQ := by
          rwa [N.ker_mkQ]
        rwa [LinearMap.mem_ker] at hker
      have hmk' : N.mkQ (b (Sum.inr k)) = 0 := by
        rw [hb, hmk]
      simp [lhs, rhs, coordInl, coordQ, hmk']
      change (Finsupp.single (Sum.inr k) 1) (Sum.inl j) = 0
      simp
  have happ := congrArg (fun f : E →ₗ[K] K => f x) hlin
  change (b.repr x) (Sum.inl j) = (q.repr (N.mkQ x)) j at happ
  simpa [b] using happ

/--
Image-basis specialization of
`NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_basis_repr`.
-/
theorem NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_imageBasis_repr
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N)
    (x : E) (j : ι) :
    (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl j) =
      (NormalForm.PullbackBasis.quotientPullbackImageBasis N u hu_ind hu_span).repr (N.mkQ x) j := by
  apply NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_basis_repr
  funext k
  simp [NormalForm.PullbackBasis.quotientPullbackImageBasis]

/--
Diagonal-row form of the quotient-pullback coordinate invariant.  If a vector
has quotient image equal to the sum of two lifted quotient-basis vectors, then
the two corresponding `Sum.inl` coordinates in the completed upstairs basis are
equal.

This is the abstract algebra behind the §5.5 `p+q` mixed rows: kernel-completion
choices can change only the kernel coordinates, while the two named quotient
coordinates both see the same diagonal row coefficient.
-/
theorem NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_of_mkQ_eq_add
    (N : Submodule K E) (u : ι → E) (v : κ → E)
    (hu_ind : LinearIndependent K (N.mkQ ∘ u))
    (hu_span : (Submodule.span K (Set.range u)).map N.mkQ = ⊤)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N)
    {x : E} {jP jQ : ι} (hx : N.mkQ x = N.mkQ (u jP + u jQ)) :
    (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl jP) =
      (NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span).repr x
        (Sum.inl jQ) := by
  classical
  let b := NormalForm.PullbackBasis.quotientPullbackCompletionBasis N u v hu_ind hu_span hv_ind hv_span
  have hP := NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_of_mkQ_eq
    N u v hu_ind hu_span hv_ind hv_span hx (j := jP)
  have hQ := NormalForm.PullbackBasis.quotientPullbackCompletionBasis_repr_inl_eq_of_mkQ_eq
    N u v hu_ind hu_span hv_ind hv_span hx (j := jQ)
  suffices hs :
      b.repr (u jP + u jQ) (Sum.inl jP) =
        b.repr (u jP + u jQ) (Sum.inl jQ) by
    rw [hP, hQ]
    exact hs
  by_cases h : jP = jQ
  · subst jQ
    rfl
  · have hbP :
        b (Sum.inl jP) = u jP := by
      simp [b, NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
        NormalForm.PullbackBasis.pullbackCompletionBasis]
    have hbQ :
        b (Sum.inl jQ) = u jQ := by
      simp [b, NormalForm.PullbackBasis.quotientPullbackCompletionBasis,
        NormalForm.PullbackBasis.pullbackCompletionBasis]
    rw [← hbP, ← hbQ, map_add, Finsupp.add_apply, Finsupp.add_apply,
      b.repr_self_apply, b.repr_self_apply, b.repr_self_apply, b.repr_self_apply]
    simp [h, Ne.symm h]

/--
For a subspace `W`, the range of the restricted quotient map
`W → E ⧸ N` is exactly the image `W.map N.mkQ`.
-/
theorem NormalForm.PullbackBasis.submoduleQuotientRange_eq_map
    (W N : Submodule K E) :
    LinearMap.range (N.mkQ.comp W.subtype) = W.map N.mkQ := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, w.2, rfl⟩
  · rintro ⟨x, hxW, rfl⟩
    exact ⟨⟨x, hxW⟩, rfl⟩

/--
For a subspace `W`, the kernel of the restricted quotient map `W → E ⧸ N` is
the part of `W` lying in the killed subspace `N`.
-/
theorem NormalForm.PullbackBasis.submoduleQuotientKernel_eq_comap
    (W N : Submodule K E) :
    LinearMap.ker (N.mkQ.comp W.subtype) = N.comap W.subtype := by
  ext w
  simp [LinearMap.mem_ker]

/--
TR18-006 Section 5 submodule quotient-pullback basis completion.

Inside a rowspace `W`, if lifted vectors span and are independent in the
quotient image `W.map N.mkQ`, and completion vectors form a basis for the part
of `W` killed by the quotient, then their union is a basis of `W`.
-/
noncomputable def NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis
    (W N : Submodule K E) (u : ι → W) (v : κ → W)
    (hu_ind : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ u))
    (hu_span :
      (Submodule.span K (Set.range u)).map (N.mkQ.comp W.subtype) = W.map N.mkQ)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N.comap W.subtype) :
    Basis (ι ⊕ κ) K W :=
  NormalForm.PullbackBasis.pullbackCompletionBasis (N.mkQ.comp W.subtype) u v hu_ind
    (by rw [hu_span, NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N])
    hv_ind
    (by rw [hv_span, NormalForm.PullbackBasis.submoduleQuotientKernel_eq_comap W N])

/--
TR18-006 Section 5 ambient independence for a submodule quotient pullback.
The family produced inside a rowspace `W` remains linearly independent after
viewing it as an ambient family in `E`.
-/
theorem NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
    (W N : Submodule K E) (u : ι → W) (v : κ → W)
    (hu_ind : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ u))
    (hv_ind : LinearIndependent K v)
    (hv_kernel : Submodule.span K (Set.range v) ≤ N.comap W.subtype) :
    LinearIndependent K (fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) := by
  have hliW : LinearIndependent K (Sum.elim u v) := by
    apply NormalForm.PullbackBasis.linearIndependent_pullback_completion
      (f := N.mkQ.comp W.subtype) (u := u) (v := v) hu_ind hv_ind
    rwa [NormalForm.PullbackBasis.submoduleQuotientKernel_eq_comap W N]
  simpa [Function.comp_def] using
    LinearIndependent.map' (R := K) (v := Sum.elim u v) hliW
      (f := W.subtype) (Submodule.ker_subtype W)

/--
TR18-006 Section 5 ambient spanning statement for a submodule quotient
pullback.  The produced rowspace family spans exactly `W` when viewed in the
ambient space.
-/
theorem NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
    (W N : Submodule K E) (u : ι → W) (v : κ → W)
    (hu_span :
      (Submodule.span K (Set.range u)).map (N.mkQ.comp W.subtype) = W.map N.mkQ)
    (hv_span : N.comap W.subtype ≤ Submodule.span K (Set.range v)) :
    Submodule.span K (Set.range fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) =
      W := by
  let family : ι ⊕ κ → W := Sum.elim u v
  have hspanW : Submodule.span K (Set.range family) = ⊤ := by
    apply NormalForm.PullbackBasis.span_pullback_completion_eq_top
      (f := N.mkQ.comp W.subtype) (u := u) (v := v)
    · rw [hu_span, NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N]
    · rwa [NormalForm.PullbackBasis.submoduleQuotientKernel_eq_comap W N]
  calc
    Submodule.span K (Set.range fun s : ι ⊕ κ => ((Sum.elim u v s : W) : E)) =
        (Submodule.span K (Set.range family)).map W.subtype := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨family s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = (⊤ : Submodule K W).map W.subtype := by
          rw [hspanW]
    _ = W := by
          ext x
          constructor
          · rintro ⟨w, _hw, rfl⟩
            exact w.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
TR18-006 Section 5 block-count consequence of the submodule quotient pullback:
if the quotient-image block and the killed-part block are bases, then the
rowspace dimension is the sum of their index sizes.
-/
theorem NormalForm.PullbackBasis.finrank_submodule_eq_card_sum_of_quotientPullback
    (W N : Submodule K E) (u : ι → W) (v : κ → W)
    [Fintype ι] [Fintype κ]
    (hu_ind : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ u))
    (hu_span :
      (Submodule.span K (Set.range u)).map (N.mkQ.comp W.subtype) = W.map N.mkQ)
    (hv_ind : LinearIndependent K v)
    (hv_span : Submodule.span K (Set.range v) = N.comap W.subtype) :
    Module.finrank K W = Fintype.card ι + Fintype.card κ := by
  let b :=
    NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis W N u v hu_ind hu_span
      hv_ind hv_span
  simpa using (Module.finrank_eq_card_basis b)

/--
TR18-006 Section 5 dimension count for a quotient pullback inside a
rowspace: the dimension of `W` is the dimension of its image modulo `N`
plus the dimension of the part of `W` lying in `N`.
-/
theorem NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W N : Submodule K E) [FiniteDimensional K W] :
    Module.finrank K (W.map N.mkQ) + Module.finrank K (N.comap W.subtype) =
      Module.finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.mkQ.comp W.subtype)
  rwa [NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N,
    NormalForm.PullbackBasis.submoduleQuotientKernel_eq_comap W N] at h

end Grassmann.Pseudorandom
