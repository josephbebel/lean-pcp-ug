import Grassmann.Pseudorandom.FourCorrelation.Lemma53

/-!
# Graph and projection splits

Section 5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), refines the basis from Lemmas 5.2–5.4 before the general four-wise
analysis.  This file proves the linear-algebra steps of that refinement in a product `Z × P`:

* Step 2, the adapted graph split of the `A₇` block (`a7GraphSplitBasis`): viewing the
  `p_{Δ₀}` dependence as a linear map `f` from the `z_{Ψ₇}` coordinates to the `p_{Δ₀}`
  coordinates, choose a basis of the image of `f`, lift it, and complete by a basis of the
  kernel.  The lifted image vectors become `z_k + p_s` (the `Ψ₇a` block) and the kernel vectors
  are independent of `p_{Δ₀}` (the `Ψ₇b` block), with `|Ψ₇a| = |Δ₀'|`.
* Step 3, the split of the `A₁₁` block into a graph over its `u`-projection and the kernel in
  the `q_{Ω₂}, v` coordinates (`a11ProjectionSplitBasis`).
* Step 1, the shear `pivotAbsorbShear` that absorbs a linear noise term into the pivot
  coordinate, and its effect on the `A₇` split basis.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y

variable {K : Type u} {Z : Type v} {P : Type w}
variable [DivisionRing K]
variable [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

section A7GraphSplit

variable {ι : Type x} {κ : Type y}

/-- The graph map `z ↦ (z, f z)` of the Section 5.5 `A₇` dependence `f` on `p_{Δ₀}`. -/
def FinePartition.GraphSplits.a7GraphMap (f : Z →ₗ[K] P) : Z →ₗ[K] Z × P where
  toFun z := (z, f z)
  map_add' z z' := by
    ext <;> simp [map_add]
  map_smul' a z := by
    ext <;> simp

/-- The `z ↦ (z, f z)` graph map has trivial kernel. -/
theorem FinePartition.GraphSplits.a7GraphMap_ker_eq_bot
    (f : Z →ₗ[K] P) :
    LinearMap.ker (FinePartition.GraphSplits.a7GraphMap f) = ⊥ := by
  ext z
  constructor
  · intro hz
    rw [LinearMap.mem_ker] at hz
    have hz0 : z = 0 := by
      have := congrArg Prod.fst hz
      simpa [FinePartition.GraphSplits.a7GraphMap] using this
    simp [hz0]
  · intro hz
    rw [Submodule.mem_bot] at hz
    rw [LinearMap.mem_ker, hz]
    simp [FinePartition.GraphSplits.a7GraphMap]

/--
The graph of a linear map is linearly equivalent to its domain by first
projection.  This lets a domain basis be read as a basis of the displayed
`z + σ(p)` graph block.
-/
def FinePartition.GraphSplits.a7GraphRangeEquiv
    (f : Z →ₗ[K] P) :
    Z ≃ₗ[K] LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) where
  toFun z := ⟨FinePartition.GraphSplits.a7GraphMap f z, ⟨z, rfl⟩⟩
  invFun x := x.1.1
  left_inv z := rfl
  right_inv x := by
    rcases x with ⟨x, z, rfl⟩
    rfl
  map_add' z z' := by
    apply Subtype.ext
    change (z + z', f (z + z')) = (z, f z) + (z', f z')
    ext <;> simp [map_add]
  map_smul' a z := by
    apply Subtype.ext
    change (a • z, f (a • z)) = a • (z, f z)
    ext <;> simp

/--
The pure `z`-axis part of the `A₇` graph is exactly the image of the kernel of
the unwanted `p_{Δ₀}` dependence.
-/
theorem FinePartition.GraphSplits.a7GraphMap_ker_map_inl_eq_inf_leftAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.ker f).map (LinearMap.inl K Z P) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
        LinearMap.range (LinearMap.inl K Z P) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzero : f z = 0 := by
      simpa [LinearMap.mem_ker] using hz
    constructor
    · exact ⟨z, by ext <;> simp [FinePartition.GraphSplits.a7GraphMap, hzero]⟩
    · exact ⟨z, rfl⟩
  · rintro ⟨hgraph, hleft⟩
    rcases hgraph with ⟨z, rfl⟩
    rcases hleft with ⟨z0, hz0⟩
    have hzero : f z = 0 := by
      have := congrArg Prod.snd hz0
      simpa [FinePartition.GraphSplits.a7GraphMap] using this.symm
    refine ⟨z, ?_, ?_⟩
    · simp [LinearMap.mem_ker, hzero]
    · ext <;> simp [FinePartition.GraphSplits.a7GraphMap, hzero]

/--
The displayed Section 5.5 `A₇` graph-split family: lifted image vectors
`z_i + p_i` followed by kernel vectors `z_k` with no `p_{Δ₀}` component.
-/
def FinePartition.GraphSplits.a7GraphSplitFamily
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    ι ⊕ κ → LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) :=
  Sum.elim
    (fun i =>
      ⟨(lift i, (imageBasis i : P)), ⟨lift i, by
        ext <;> simp [FinePartition.GraphSplits.a7GraphMap, hlift i]⟩⟩)
    (fun k =>
      ⟨(kernel k, 0), ⟨kernel k, by
        have hmem : kernel k ∈ LinearMap.ker f := by
          rw [← hk_span]
          exact Submodule.subset_span ⟨k, rfl⟩
        have hzero : f (kernel k) = 0 := by
          simpa [LinearMap.mem_ker] using hmem
        ext <;> simp [FinePartition.GraphSplits.a7GraphMap, hzero]⟩⟩)

@[simp] theorem FinePartition.GraphSplits.a7GraphSplitFamily_apply_image
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (i : ι) :
    ((FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span
        (Sum.inl i) :
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      (lift i, (imageBasis i : P)) := by
  rfl

@[simp] theorem FinePartition.GraphSplits.a7GraphSplitFamily_apply_kernel
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (k : κ) :
    ((FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span
        (Sum.inr k) :
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      (kernel k, 0) := by
  rfl

/--
The displayed Section 5.5 `A₇` graph-split family is linearly independent.
This is the independence half of the paper's image-lift plus kernel split.
-/
theorem FinePartition.GraphSplits.a7GraphSplitFamily_linearIndependent
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    LinearIndependent K
      (FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span) := by
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : P)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have hq_ind : LinearIndependent K (f ∘ lift) := by
    have hfun : f ∘ lift = fun i => (imageBasis i : P) := by
      funext i
      exact hlift i
    rw [hfun]
    exact hb_ind
  have hdomain_ind : LinearIndependent K (Sum.elim lift kernel) :=
    NormalForm.PullbackBasis.linearIndependent_pullback_completion f lift kernel hq_ind hk_ind
      (by rw [hk_span])
  have hgraph_ind :
      LinearIndependent K (FinePartition.GraphSplits.a7GraphMap f ∘ Sum.elim lift kernel) :=
    LinearIndependent.map' (R := K) (v := Sum.elim lift kernel) hdomain_ind
      (f := FinePartition.GraphSplits.a7GraphMap f)
      (FinePartition.GraphSplits.a7GraphMap_ker_eq_bot f)
  have hsubtype :
      (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).subtype ∘
          FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span =
        FinePartition.GraphSplits.a7GraphMap f ∘ Sum.elim lift kernel := by
    funext s
    cases s with
    | inl i =>
        ext
        · rfl
        · exact (hlift i).symm
    | inr k =>
        have hmem : kernel k ∈ LinearMap.ker f := by
          rw [← hk_span]
          exact Submodule.subset_span ⟨k, rfl⟩
        have hzero : f (kernel k) = 0 := by
          simpa [LinearMap.mem_ker] using hmem
        ext
        · rfl
        · exact hzero.symm
  have hsubtype_ind :
      LinearIndependent K
        ((LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).subtype ∘
          FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span) := by
    rwa [hsubtype]
  exact LinearIndependent.of_comp
    (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).subtype hsubtype_ind

/--
The displayed Section 5.5 `A₇` graph-split family spans the whole graph
subspace.  This is the spanning half of the paper's image-lift plus kernel
split.
-/
theorem FinePartition.GraphSplits.a7GraphSplitFamily_span_eq_top
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range
          (FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span)) =
      ⊤ := by
  have hq_span :
      (Submodule.span K (Set.range lift)).map f = LinearMap.range f := by
    have hfun : f ∘ lift = fun i => (imageBasis i : P) := by
      funext i
      exact hlift i
    have hspanBasis :
        Submodule.span K (Set.range fun i => (imageBasis i : P)) =
          LinearMap.range f :=
      FourCorrelation.Lemma53.span_subtype_basis_eq (LinearMap.range f) imageBasis
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span K (Set.range (f ∘ lift)) = LinearMap.range f
    rw [hfun, hspanBasis]
  have hdomain_span : Submodule.span K (Set.range (Sum.elim lift kernel)) = ⊤ :=
    NormalForm.PullbackBasis.span_pullback_completion_eq_top f lift kernel hq_span
      (by rw [hk_span])
  have hfamily :
      FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span =
        (FinePartition.GraphSplits.a7GraphRangeEquiv f : Z →ₗ[K]
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) ∘ Sum.elim lift kernel := by
    funext s
    cases s with
    | inl i =>
        apply Subtype.ext
        ext
        · rfl
        · exact (hlift i).symm
    | inr k =>
        have hmem : kernel k ∈ LinearMap.ker f := by
          rw [← hk_span]
          exact Submodule.subset_span ⟨k, rfl⟩
        have hzero : f (kernel k) = 0 := by
          simpa [LinearMap.mem_ker] using hmem
        apply Subtype.ext
        ext
        · rfl
        · exact hzero.symm
  calc
    Submodule.span K
        (Set.range
          (FinePartition.GraphSplits.a7GraphSplitFamily f imageBasis lift kernel hlift hk_span)) =
        (Submodule.span K (Set.range (Sum.elim lift kernel))).map
          (FinePartition.GraphSplits.a7GraphRangeEquiv f : Z →ₗ[K]
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) := by
          rw [hfamily, Submodule.map_span, ← Set.range_comp]
    _ = ⊤ := by
          rw [hdomain_span]
          ext x
          constructor
          · intro _hx
            trivial
          · intro _hx
            exact ⟨(FinePartition.GraphSplits.a7GraphRangeEquiv f).symm x, trivial, by simp⟩

/--
Section 5.5, Step 2: adapted basis of the `A₇` graph block.

`imageBasis` is the chosen `p_{Δ₀'}` basis of the image of the
`p_{Δ₀}` dependence `f`.  The lifted vectors indexed by `ι` are the `Ψ₇a` block,
and the kernel vectors indexed by `κ` are the `Ψ₇b` block.  Because the same
index `ι` is used for the image basis and its lifted `z` vectors, the paper's
cardinality equality `|Ψ₇a| = |Δ₀'|` holds by construction.
-/
noncomputable def FinePartition.GraphSplits.a7GraphSplitBasis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Basis (ι ⊕ κ) K (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) :=
  Basis.mk
    (FinePartition.GraphSplits.a7GraphSplitFamily_linearIndependent f imageBasis lift kernel
      hlift hk_ind hk_span)
    (by
      rw [FinePartition.GraphSplits.a7GraphSplitFamily_span_eq_top f imageBasis lift kernel
        hlift hk_span])

@[simp] theorem FinePartition.GraphSplits.a7GraphSplitBasis_apply_image
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (i : ι) :
    ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift hk_ind hk_span
        (Sum.inl i) :
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      (lift i, (imageBasis i : P)) := by
  rw [FinePartition.GraphSplits.a7GraphSplitBasis, Module.Basis.mk_apply]
  exact FinePartition.GraphSplits.a7GraphSplitFamily_apply_image f imageBasis lift kernel
    hlift hk_span i

@[simp] theorem FinePartition.GraphSplits.a7GraphSplitBasis_apply_kernel
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (k : κ) :
    ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift hk_ind hk_span
        (Sum.inr k) :
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      (kernel k, 0) := by
  rw [FinePartition.GraphSplits.a7GraphSplitBasis, Module.Basis.mk_apply]
  exact FinePartition.GraphSplits.a7GraphSplitFamily_apply_kernel f imageBasis lift kernel
    hlift hk_span k

/--
The `A₇a` image branch spans the full unwanted `p_{Δ₀}` image.  This is the
coordinate-span form of the paper's equality `|Ψ₇a| = |Δ₀'|` together with the
choice of `p_{Δ₀'}` as an image basis.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_image_snd_span_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun i : ι =>
          (((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P).2)) =
      LinearMap.range f := by
  have hcoords :
      (fun i : ι =>
          (((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P).2)) =
        (fun i : ι => (imageBasis i : P)) := by
    funext i
    simp
  rw [hcoords]
  exact FourCorrelation.Lemma53.span_subtype_basis_eq (LinearMap.range f) imageBasis

/--
The full Section 5.5 Step 2 `A₇` split basis spans the original graph block
when viewed in ambient coordinates.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_ambient_span_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span s :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  change Submodule.span K
      (Set.range fun s : ι ⊕ κ =>
        ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
    LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)
  have hbspan :
      Submodule.span K (Set.range b) =
        (⊤ : Submodule K (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f))) :=
    b.span_eq
  calc
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        (Submodule.span K (Set.range b)).map
          (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).subtype := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨b s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ =
        (⊤ : Submodule K (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f))).map
          (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).subtype := by
          rw [hbspan]
    _ = LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) := by
          ext x
          constructor
          · rintro ⟨w, _hw, rfl⟩
            exact w.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
The `A₇b` kernel part of the Section 5.5 Step 2 split spans exactly the pure
`z`-axis part of the original `A₇` graph block.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_kernel_span_eq_inf_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
        LinearMap.range (LinearMap.inl K Z P) := by
  have hbasis_kernel :
      (fun k : κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        fun k : κ => LinearMap.inl K Z P (kernel k) := by
    funext k
    rw [FinePartition.GraphSplits.a7GraphSplitBasis, Module.Basis.mk_apply]
    rfl
  rw [hbasis_kernel]
  calc
    Submodule.span K (Set.range fun k : κ => LinearMap.inl K Z P (kernel k)) =
        (Submodule.span K (Set.range kernel)).map (LinearMap.inl K Z P) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
    _ = (LinearMap.ker f).map (LinearMap.inl K Z P) := by
          rw [hk_span]
    _ = LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
          LinearMap.range (LinearMap.inl K Z P) :=
          FinePartition.GraphSplits.a7GraphMap_ker_map_inl_eq_inf_leftAxis f

/--
The Section 5.5 Step 2 split is a spanning decomposition of the old `A₇` graph
block into the image-pivot branch and the retained pure-`z` kernel branch.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_image_sup_kernel_span_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun i : ι =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  change
    Submodule.span K
        (Set.range fun i : ι =>
          ((b (Sum.inl i) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          ((b (Sum.inr k) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)
  let imageSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun i : ι =>
        ((b (Sum.inl i) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  let kernelSpan : Submodule K (Z × P) :=
    Submodule.span K
      (Set.range fun k : κ =>
        ((b (Sum.inr k) :
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))
  change imageSpan ⊔ kernelSpan = LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)
  have hfull :=
    FinePartition.GraphSplits.a7GraphSplitBasis_ambient_span_eq f imageBasis lift kernel
      hlift hk_ind hk_span
  change Submodule.span K
      (Set.range fun s : ι ⊕ κ =>
        ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
    LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) at hfull
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      exact (b (Sum.inl i)).2
    · apply Submodule.span_le.mpr
      rintro x ⟨k, rfl⟩
      exact (b (Sum.inr k)).2
  · rw [← hfull]
    apply Submodule.span_le.mpr
    rintro x ⟨s, rfl⟩
    cases s with
    | inl i =>
        exact (le_sup_left : imageSpan ≤ imageSpan ⊔ kernelSpan)
          (Submodule.subset_span ⟨i, rfl⟩)
    | inr k =>
        exact (le_sup_right : kernelSpan ≤ imageSpan ⊔ kernelSpan)
          (Submodule.subset_span ⟨k, rfl⟩)

/--
The two branches in the Section 5.5 Step 2 `A₇` split are disjoint.  This is
the direct-sum half of the paper's image-pivot plus kernel decomposition.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_image_disjoint_kernel_span
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Disjoint
      (Submodule.span K
        (Set.range fun i : ι =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)))
      (Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))) := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  change Disjoint
      (Submodule.span K
        (Set.range fun i : ι =>
          ((b (Sum.inl i) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)))
      (Submodule.span K
        (Set.range fun k : κ =>
          ((b (Sum.inr k) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)))
  let imageFamily : ι → Z × P := fun i =>
    ((b (Sum.inl i) : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  let kernelFamily : κ → Z × P := fun k =>
    ((b (Sum.inr k) : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  change Disjoint (Submodule.span K (Set.range imageFamily))
    (Submodule.span K (Set.range kernelFamily))
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : P)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have himage_snd :
      LinearIndependent K ((LinearMap.snd K Z P) ∘ imageFamily) := by
    have hcoords :
        (LinearMap.snd K Z P) ∘ imageFamily =
          (fun i : ι => (imageBasis i : P)) := by
      funext i
      simp [imageFamily, b]
    rw [hcoords]
    exact hb_ind
  have hdis :
      Disjoint (Submodule.span K (Set.range imageFamily))
        (LinearMap.ker (LinearMap.snd K Z P)) :=
    NormalForm.PullbackBasis.disjoint_span_ker_of_linearIndependent_image
      (LinearMap.snd K Z P) imageFamily himage_snd
  have hkernel_le :
      Submodule.span K (Set.range kernelFamily) ≤
        LinearMap.ker (LinearMap.snd K Z P) := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    simp [kernelFamily, b]
  exact Disjoint.mono_right hkernel_le hdis

/--
Block-count consequence of the Section 5.5 `A₇` split.  The graph block has
one vector for each image pivot and one vector for each kernel vector.
-/
theorem FinePartition.GraphSplits.a7GraphSplit_finrank_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) =
      Fintype.card ι + Fintype.card κ := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift hk_ind hk_span
  simpa using (Module.finrank_eq_card_basis b)

/--
The Section 5.5 `A₇` split accounts for every original `z_{Ψ₇}` coordinate:
image pivots plus kernel coordinates have total rank equal to the domain rank.
-/
theorem FinePartition.GraphSplits.a7GraphSplit_card_add_eq_finrank_domain
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Fintype.card ι + Fintype.card κ = Module.finrank K Z := by
  have hsplit :=
    FinePartition.GraphSplits.a7GraphSplit_finrank_eq f imageBasis lift kernel hlift hk_ind
      hk_span
  have hequiv := LinearEquiv.finrank_eq (FinePartition.GraphSplits.a7GraphRangeEquiv f)
  rw [← hequiv] at hsplit
  exact hsplit.symm

/--
The `A₇a` image-pivot branch has exactly one independent vector for each
chosen image pivot.  This is the branch-level rank form of
`|Ψ₇a| = |Δ₀'|`.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_imageBranch_finrank_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype ι]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun i : ι =>
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))) =
      Fintype.card ι := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  let imageFamily : ι → Z × P := fun i =>
    ((b (Sum.inl i) : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  change Module.finrank K (Submodule.span K (Set.range imageFamily)) =
    Fintype.card ι
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : P)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range f).subtype)
        (Submodule.ker_subtype (LinearMap.range f))
  have himage_snd :
      LinearIndependent K ((LinearMap.snd K Z P) ∘ imageFamily) := by
    have hcoords :
        (LinearMap.snd K Z P) ∘ imageFamily =
          (fun i : ι => (imageBasis i : P)) := by
      funext i
      simp [imageFamily, b]
    rw [hcoords]
    exact hb_ind
  exact finrank_span_eq_card (LinearIndependent.of_comp (LinearMap.snd K Z P)
    himage_snd)

/--
The retained `A₇b` branch has rank equal to the pure `z`-axis part of the old
`A₇` graph block.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_kernelBranch_finrank_eq_inf_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    [Fintype κ]
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Module.finrank K ↥
        (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
          LinearMap.range (LinearMap.inl K Z P)) =
      Fintype.card κ := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  let kernelFamily : κ → Z × P := fun k =>
    ((b (Sum.inr k) : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)
  have hbasis_kernel :
      kernelFamily = fun k : κ => LinearMap.inl K Z P (kernel k) := by
    funext k
    simp [kernelFamily, b]
  have hinl_ker : (LinearMap.inl K Z P).ker = ⊥ := by
    ext z
    simp
  have hli : LinearIndependent K kernelFamily := by
    rw [hbasis_kernel]
    exact LinearIndependent.map' hk_ind (LinearMap.inl K Z P) hinl_ker
  have hspan :=
    FinePartition.GraphSplits.a7GraphSplitBasis_kernel_span_eq_inf_leftAxis f imageBasis
      lift kernel hlift hk_ind hk_span
  have hfin := finrank_span_eq_card hli
  rw [hspan] at hfin
  exact hfin

/--
Section 5.5 Step 2: the paper's cardinality identity `|Ψ₇a| = |Δ₀'|`.

If `Fin psi7a` and `Fin delta0Left` both index bases of the image of the `p_{Δ₀}`
dependence `f`, then `psi7a = delta0Left`.
-/
theorem FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases
    (f : Z →ₗ[K] P) {psi7a delta0Left : ℕ}
    (imageBasis : Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Basis (Fin delta0Left) K (LinearMap.range f)) :
    psi7a = delta0Left := by
  have hpsi := Module.finrank_eq_card_basis imageBasis
  have hdelta := Module.finrank_eq_card_basis pivotBasis
  rw [Fintype.card_fin] at hpsi hdelta
  exact hpsi.symm.trans hdelta

end A7GraphSplit

section A11ProjectionSplit

variable {ι : Type x} {κ : Type y}

/--
The first-coordinate projection used in Section 5.5, Step 3 for the `A₁₁`
block.  Here `Z` is the remaining `u` coordinate space and `P` is the
`q_{Ω₂},v` coordinate space.
-/
def FinePartition.GraphSplits.a11Projection (C : Submodule K (Z × P)) : C →ₗ[K] Z :=
  (LinearMap.fst K Z P).comp C.subtype

/--
The kernel retained in Section 5.5, Step 3 is exactly the part of the `A₁₁`
subspace already lying in the right coordinate axis.
-/
theorem FinePartition.GraphSplits.a11Projection_ker_map_subtype_eq_inf_rightAxis
    (C : Submodule K (Z × P)) :
    (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)).map C.subtype =
      C ⊓ LinearMap.range (LinearMap.inr K Z P) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · exact y.2
    · refine ⟨y.1.2, ?_⟩
      have hy0 : FinePartition.GraphSplits.a11Projection C y = 0 := by
        simp [LinearMap.mem_ker] at hy ⊢
        exact hy
      ext
      · exact hy0.symm
      · rfl
  · rintro ⟨hC, hright⟩
    refine ⟨⟨x, hC⟩, ?_, rfl⟩
    rcases hright with ⟨p, hp⟩
    have hfst : x.1 = 0 := by
      rw [← hp]
      rfl
    show FinePartition.GraphSplits.a11Projection C ⟨x, hC⟩ = 0
    exact hfst

/--
Section 5.5, Step 3: a basis of the `A₁₁` span `C` consisting of a graph over its
`u`-projection together with a basis of the kernel lying in the `q_{Ω₂},v` coordinates.

The `imageBasis` indices are the new `Γ̄₀` pivots merged into `A₁₂`; the
`kernel` indices are the retained `A₁₁` vectors.
-/
noncomputable def FinePartition.GraphSplits.a11ProjectionSplitBasis
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Basis (ι ⊕ κ) K C :=
  NormalForm.PullbackBasis.pullbackCompletionBasis
    (FinePartition.GraphSplits.a11Projection C) lift kernel
    (by
      have hb_ind : LinearIndependent K (fun i => (imageBasis i : Z)) := by
        simpa [Function.comp_def] using
          LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
            imageBasis.linearIndependent
            (f := (LinearMap.range (FinePartition.GraphSplits.a11Projection C)).subtype)
            (Submodule.ker_subtype
              (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
      have hfun :
          FinePartition.GraphSplits.a11Projection C ∘ lift =
            fun i => (imageBasis i : Z) := by
        funext i
        exact hlift i
      rw [hfun]
      exact hb_ind)
    (by
      have hfun :
          FinePartition.GraphSplits.a11Projection C ∘ lift =
            fun i => (imageBasis i : Z) := by
        funext i
        exact hlift i
      have hspanBasis :
          Submodule.span K (Set.range fun i => (imageBasis i : Z)) =
            LinearMap.range (FinePartition.GraphSplits.a11Projection C) :=
        FourCorrelation.Lemma53.span_subtype_basis_eq
          (LinearMap.range (FinePartition.GraphSplits.a11Projection C)) imageBasis
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K
          (Set.range (FinePartition.GraphSplits.a11Projection C ∘ lift)) =
        LinearMap.range (FinePartition.GraphSplits.a11Projection C)
      rw [hfun, hspanBasis])
    hk_ind hk_span

/-- The image part of the Step 3 basis has the chosen `u` projection. -/
@[simp] theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_apply_image_fst
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (i : ι) :
    (((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inl i) : C) : Z × P).1) =
      (imageBasis i : Z) := by
  rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  change FinePartition.GraphSplits.a11Projection C (lift i) = (imageBasis i : Z)
  exact hlift i

/--
The kernel part of the Step 3 basis has zero `u` projection, hence is contained
in the retained `q_{Ω₂},v` coordinate block.
-/
@[simp] theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_apply_kernel_fst
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (k : κ) :
    (((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inr k) : C) : Z × P).1) =
      0 := by
  rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
    NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
  have hmem : kernel k ∈ LinearMap.ker (FinePartition.GraphSplits.a11Projection C) := by
    rw [← hk_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  change FinePartition.GraphSplits.a11Projection C (kernel k) = 0
  simpa [LinearMap.mem_ker] using hmem

/-- The retained `A₁₁` basis vectors lie in the right coordinate axis. -/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_apply_kernel_mem_rightAxis
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (k : κ) :
    ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inr k) : C) : Z × P) ∈
      LinearMap.range (LinearMap.inr K Z P) := by
  refine ⟨(((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
    hk_ind hk_span (Sum.inr k) : C) : Z × P).2), ?_⟩
  ext
  · exact
      (FinePartition.GraphSplits.a11ProjectionSplitBasis_apply_kernel_fst C imageBasis lift
        kernel hlift hk_ind hk_span k).symm
  · rfl

/--
The Step 3 image branch spans the whole remaining `u`-projection of the old
`A₁₁` block.  These are exactly the pivots merged into the enlarged `A₁₂`
block in the final paper form.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_image_fst_span_eq
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Submodule.span K
        (Set.range fun i : ι =>
          (((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) : C) : Z × P).1)) =
      LinearMap.range (FinePartition.GraphSplits.a11Projection C) := by
  have hcoords :
      (fun i : ι =>
          (((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) : C) : Z × P).1)) =
        (fun i : ι => (imageBasis i : Z)) := by
    funext i
    simp
  rw [hcoords]
  exact FourCorrelation.Lemma53.span_subtype_basis_eq
    (LinearMap.range (FinePartition.GraphSplits.a11Projection C)) imageBasis

/--
The full Section 5.5 Step 3 split basis spans the original `A₁₁` subspace when
viewed in ambient coordinates.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_ambient_span_eq
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span s : C) : Z × P)) =
      C := by
  let b := FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
    hk_ind hk_span
  change Submodule.span K (Set.range fun s : ι ⊕ κ => ((b s : C) : Z × P)) = C
  have hbspan : Submodule.span K (Set.range b) = (⊤ : Submodule K C) := b.span_eq
  calc
    Submodule.span K (Set.range fun s : ι ⊕ κ => ((b s : C) : Z × P)) =
        (Submodule.span K (Set.range b)).map C.subtype := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨b s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = (⊤ : Submodule K C).map C.subtype := by
          rw [hbspan]
    _ = C := by
          ext x
          constructor
          · rintro ⟨w, _hw, rfl⟩
            exact w.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
The retained `A₁₁` kernel basis spans exactly the part of the old `A₁₁` block
already lying in the `q_{Ω₂}, v` coordinate axis.  This is the subspace form of
Section 5.5 Step 3 after the image pivots have been merged into `A₁₂`.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_kernel_span_eq_inf_rightAxis
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) : C) : Z × P)) =
      C ⊓ LinearMap.range (LinearMap.inr K Z P) := by
  have hbasis_kernel :
      (fun k : κ =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) : C) : Z × P)) =
        fun k : κ => ((kernel k : C) : Z × P) := by
    funext k
    rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
      NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
    rfl
  rw [hbasis_kernel]
  calc
    Submodule.span K (Set.range fun k : κ => ((kernel k : C) : Z × P)) =
        (Submodule.span K (Set.range kernel)).map C.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
    _ = (LinearMap.ker (FinePartition.GraphSplits.a11Projection C)).map C.subtype := by
          rw [hk_span]
    _ = C ⊓ LinearMap.range (LinearMap.inr K Z P) :=
          FinePartition.GraphSplits.a11Projection_ker_map_subtype_eq_inf_rightAxis C

/--
The Section 5.5 Step 3 split is a spanning decomposition of the old `A₁₁`
subspace into the image pivots merged into `A₁₂` and the retained right-axis
kernel branch.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_image_sup_kernel_span_eq
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Submodule.span K
        (Set.range fun i : ι =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) : C) : Z × P)) ⊔
      Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) : C) : Z × P)) =
      C := by
  let b := FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
    hk_ind hk_span
  change
    Submodule.span K
        (Set.range fun i : ι => ((b (Sum.inl i) : C) : Z × P)) ⊔
      Submodule.span K
        (Set.range fun k : κ => ((b (Sum.inr k) : C) : Z × P)) =
      C
  let imageSpan : Submodule K (Z × P) :=
    Submodule.span K (Set.range fun i : ι => ((b (Sum.inl i) : C) : Z × P))
  let kernelSpan : Submodule K (Z × P) :=
    Submodule.span K (Set.range fun k : κ => ((b (Sum.inr k) : C) : Z × P))
  change imageSpan ⊔ kernelSpan = C
  have hfull :=
    FinePartition.GraphSplits.a11ProjectionSplitBasis_ambient_span_eq C imageBasis lift kernel
      hlift hk_ind hk_span
  change Submodule.span K
      (Set.range fun s : ι ⊕ κ => ((b s : C) : Z × P)) =
    C at hfull
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      exact (b (Sum.inl i)).2
    · apply Submodule.span_le.mpr
      rintro x ⟨k, rfl⟩
      exact (b (Sum.inr k)).2
  · rw [← hfull]
    apply Submodule.span_le.mpr
    rintro x ⟨s, rfl⟩
    cases s with
    | inl i =>
        exact (le_sup_left : imageSpan ≤ imageSpan ⊔ kernelSpan)
          (Submodule.subset_span ⟨i, rfl⟩)
    | inr k =>
        exact (le_sup_right : kernelSpan ≤ imageSpan ⊔ kernelSpan)
          (Submodule.subset_span ⟨k, rfl⟩)

/--
The two branches in the Section 5.5 Step 3 `A₁₁` split are disjoint.  This is
the direct-sum half of the paper's statement before the image branch is merged
into `A₁₂`.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_image_disjoint_kernel_span
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Disjoint
      (Submodule.span K
        (Set.range fun i : ι =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inl i) : C) : Z × P)))
      (Submodule.span K
        (Set.range fun k : κ =>
          ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) : C) : Z × P))) := by
  let b := FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
    hk_ind hk_span
  change Disjoint
      (Submodule.span K
        (Set.range fun i : ι => ((b (Sum.inl i) : C) : Z × P)))
      (Submodule.span K
        (Set.range fun k : κ => ((b (Sum.inr k) : C) : Z × P)))
  let imageFamily : ι → Z × P := fun i => ((b (Sum.inl i) : C) : Z × P)
  let kernelFamily : κ → Z × P := fun k => ((b (Sum.inr k) : C) : Z × P)
  change Disjoint (Submodule.span K (Set.range imageFamily))
    (Submodule.span K (Set.range kernelFamily))
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : Z)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range (FinePartition.GraphSplits.a11Projection C)).subtype)
        (Submodule.ker_subtype
          (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
  have himage_fst :
      LinearIndependent K ((LinearMap.fst K Z P) ∘ imageFamily) := by
    have hcoords :
        (LinearMap.fst K Z P) ∘ imageFamily =
          (fun i : ι => (imageBasis i : Z)) := by
      funext i
      simp [imageFamily, b]
    rw [hcoords]
    exact hb_ind
  have hdis :
      Disjoint (Submodule.span K (Set.range imageFamily))
        (LinearMap.ker (LinearMap.fst K Z P)) :=
    NormalForm.PullbackBasis.disjoint_span_ker_of_linearIndependent_image
      (LinearMap.fst K Z P) imageFamily himage_fst
  have hkernel_le :
      Submodule.span K (Set.range kernelFamily) ≤
        LinearMap.ker (LinearMap.fst K Z P) := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    simp [kernelFamily, b]
  exact Disjoint.mono_right hkernel_le hdis

/--
Block-count consequence of the Section 5.5 `A₁₁` projection split: the block
has one vector for each new `u` pivot and one vector for each retained right-axis
kernel vector.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplit_finrank_eq
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype ι] [Fintype κ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K C = Fintype.card ι + Fintype.card κ := by
  let b :=
    FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift hk_ind
      hk_span
  simpa using (Module.finrank_eq_card_basis b)

/--
The Step 3 image branch has exactly one independent vector for each new
remaining-`u` pivot that is merged into `A₁₂`.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_imageBranch_finrank_eq
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype ι]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K
        (Submodule.span K
          (Set.range fun i : ι =>
            ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel
              hlift hk_ind hk_span (Sum.inl i) : C) : Z × P))) =
      Fintype.card ι := by
  let b :=
    FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift hk_ind
      hk_span
  let imageFamily : ι → Z × P := fun i => ((b (Sum.inl i) : C) : Z × P)
  change Module.finrank K (Submodule.span K (Set.range imageFamily)) =
    Fintype.card ι
  have hb_ind : LinearIndependent K (fun i => (imageBasis i : Z)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := fun i => imageBasis i)
        imageBasis.linearIndependent
        (f := (LinearMap.range (FinePartition.GraphSplits.a11Projection C)).subtype)
        (Submodule.ker_subtype
          (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
  have himage_fst :
      LinearIndependent K ((LinearMap.fst K Z P) ∘ imageFamily) := by
    have hcoords :
        (LinearMap.fst K Z P) ∘ imageFamily =
          (fun i : ι => (imageBasis i : Z)) := by
      funext i
      simp [imageFamily, b]
    rw [hcoords]
    exact hb_ind
  exact finrank_span_eq_card (LinearIndependent.of_comp (LinearMap.fst K Z P)
    himage_fst)

/--
The retained Step 3 `A₁₁` branch has rank equal to the old `A₁₁` subspace
lying in the `q_{Ω₂}, v` coordinate axis.
-/
theorem FinePartition.GraphSplits.a11ProjectionSplitBasis_kernelBranch_finrank_eq_inf_rightAxis
    (C : Submodule K (Z × P))
    (imageBasis : Basis ι K (LinearMap.range (FinePartition.GraphSplits.a11Projection C)))
    (lift : ι → C)
    (kernel : κ → C)
    [Fintype κ]
    (hlift : ∀ i, FinePartition.GraphSplits.a11Projection C (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span :
      Submodule.span K (Set.range kernel) =
        LinearMap.ker (FinePartition.GraphSplits.a11Projection C)) :
    Module.finrank K ↥
        (C ⊓ LinearMap.range (LinearMap.inr K Z P)) =
      Fintype.card κ := by
  let b :=
    FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift hk_ind
      hk_span
  let kernelFamily : κ → Z × P := fun k => ((b (Sum.inr k) : C) : Z × P)
  have hbasis_kernel :
      kernelFamily = fun k : κ => ((kernel k : C) : Z × P) := by
    funext k
    change
      ((FinePartition.GraphSplits.a11ProjectionSplitBasis C imageBasis lift kernel hlift
        hk_ind hk_span (Sum.inr k) : C) : Z × P) = ((kernel k : C) : Z × P)
    rw [FinePartition.GraphSplits.a11ProjectionSplitBasis,
      NormalForm.PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply]
    rfl
  have hli : LinearIndependent K kernelFamily := by
    rw [hbasis_kernel]
    simpa [Function.comp_def] using
      LinearIndependent.map' (R := K) (v := kernel) hk_ind
        (f := C.subtype) (Submodule.ker_subtype C)
  have hspan :=
    FinePartition.GraphSplits.a11ProjectionSplitBasis_kernel_span_eq_inf_rightAxis C
      imageBasis lift kernel hlift hk_ind hk_span
  have hfin := finrank_span_eq_card hli
  rw [hspan] at hfin
  exact hfin

end A11ProjectionSplit

section PivotAbsorption

/--
The Section 5.5 Step 1 coordinate shear that absorbs a linear noise term into
the pivot coordinate.  It fixes the pivot coordinate and subtracts the displayed
noise from the auxiliary coordinate.
-/
def FinePartition.GraphSplits.pivotAbsorbShear (f : Z →ₗ[K] P) : (Z × P) ≃ₗ[K] (Z × P) where
  toFun x := (x.1, x.2 - f x.1)
  invFun x := (x.1, x.2 + f x.1)
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp [map_add, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  map_smul' a x := by
    ext <;> simp [smul_sub]

@[simp] theorem FinePartition.GraphSplits.pivotAbsorbShear_apply
    (f : Z →ₗ[K] P) (z : Z) (p : P) :
    FinePartition.GraphSplits.pivotAbsorbShear f (z, p) = (z, p - f z) := by
  rfl

@[simp] theorem FinePartition.GraphSplits.pivotAbsorbShear_symm_apply
    (f : Z →ₗ[K] P) (z : Z) (p : P) :
    (FinePartition.GraphSplits.pivotAbsorbShear f).symm (z, p) = (z, p + f z) := by
  rfl

/--
The Step 1 shear sends a noisy pivot graph vector to the corresponding pure
pivot-axis vector.
-/
@[simp] theorem FinePartition.GraphSplits.pivotAbsorbShear_apply_graphMap
    (f : Z →ₗ[K] P) (z : Z) :
    FinePartition.GraphSplits.pivotAbsorbShear f (FinePartition.GraphSplits.a7GraphMap f z) =
      LinearMap.inl K Z P z := by
  ext <;> simp [FinePartition.GraphSplits.a7GraphMap]

/-- The Step 1 shear fixes the auxiliary coordinate axis. -/
@[simp] theorem FinePartition.GraphSplits.pivotAbsorbShear_apply_inr
    (f : Z →ₗ[K] P) (p : P) :
    FinePartition.GraphSplits.pivotAbsorbShear f (LinearMap.inr K Z P p) =
      LinearMap.inr K Z P p := by
  ext <;> simp

/-- The two coordinate axes in the pivot/auxiliary product are disjoint. -/
theorem FinePartition.GraphSplits.leftAxis_disjoint_rightAxis :
    Disjoint (LinearMap.range (LinearMap.inl K Z P))
      (LinearMap.range (LinearMap.inr K Z P)) := by
  rw [Submodule.disjoint_def]
  intro x hxLeft hxRight
  rcases hxLeft with ⟨z, rfl⟩
  rcases hxRight with ⟨p, hp⟩
  have hz : z = 0 := by
    have := congrArg Prod.fst hp
    simpa using this.symm
  simp [hz]

/-- The two coordinate axes span the whole pivot/auxiliary product. -/
theorem FinePartition.GraphSplits.leftAxis_sup_rightAxis_eq_top :
    LinearMap.range (LinearMap.inl K Z P) ⊔
      LinearMap.range (LinearMap.inr K Z P) =
        (⊤ : Submodule K (Z × P)) := by
  ext x
  constructor
  · intro hx
    trivial
  · intro hx
    rcases x with ⟨z, p⟩
    have hz : LinearMap.inl K Z P z ∈ LinearMap.range (LinearMap.inl K Z P) :=
      ⟨z, rfl⟩
    have hp : LinearMap.inr K Z P p ∈ LinearMap.range (LinearMap.inr K Z P) :=
      ⟨p, rfl⟩
    simpa using Submodule.add_mem_sup hz hp

/-- The noisy pivot graph and the auxiliary coordinate axis are disjoint. -/
theorem FinePartition.GraphSplits.a7GraphMap_disjoint_rightAxis
    (f : Z →ₗ[K] P) :
    Disjoint (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f))
      (LinearMap.range (LinearMap.inr K Z P)) := by
  rw [Submodule.disjoint_def]
  intro x hxGraph hxRight
  rcases hxGraph with ⟨z, rfl⟩
  rcases hxRight with ⟨p, hp⟩
  have hz : z = 0 := by
    have := congrArg Prod.fst hp
    simpa [FinePartition.GraphSplits.a7GraphMap] using this.symm
  simp [FinePartition.GraphSplits.a7GraphMap, hz]

/--
The noisy pivot graph together with the fixed auxiliary axis spans the whole
pivot/auxiliary product.  This is the subspace form of absorbing graph noise
into the pivot coordinate.
-/
theorem FinePartition.GraphSplits.a7GraphMap_sup_rightAxis_eq_top
    (f : Z →ₗ[K] P) :
    LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊔
      LinearMap.range (LinearMap.inr K Z P) =
        (⊤ : Submodule K (Z × P)) := by
  ext x
  constructor
  · intro hx
    trivial
  · intro hx
    rcases x with ⟨z, p⟩
    have hgraph :
        FinePartition.GraphSplits.a7GraphMap f z ∈
          LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) :=
      ⟨z, rfl⟩
    have hright :
        LinearMap.inr K Z P (p - f z) ∈
          LinearMap.range (LinearMap.inr K Z P) :=
      ⟨p - f z, rfl⟩
    have hsum :
        (z, p) =
          FinePartition.GraphSplits.a7GraphMap f z + LinearMap.inr K Z P (p - f z) := by
      ext <;> simp [FinePartition.GraphSplits.a7GraphMap, sub_eq_add_neg, add_left_comm]
    rw [hsum]
    exact Submodule.add_mem_sup hgraph hright

/--
Subspace form of Section 5.5 Step 1: after the pivot-absorption shear, the
graph of the noise map is exactly the pure pivot axis.
-/
theorem FinePartition.GraphSplits.pivotAbsorbShear_map_graphRange
    (f : Z →ₗ[K] P) :
    (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).map
        (FinePartition.GraphSplits.pivotAbsorbShear f : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (LinearMap.inl K Z P) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨z, rfl⟩
    exact ⟨z, by simp [FinePartition.GraphSplits.a7GraphMap]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨FinePartition.GraphSplits.a7GraphMap f z, ⟨z, rfl⟩, ?_⟩
    simp [FinePartition.GraphSplits.a7GraphMap]

/--
Inverse subspace form of Section 5.5 Step 1: the inverse coordinate change
sends the pure pivot axis back to the noisy graph.
-/
theorem FinePartition.GraphSplits.pivotAbsorbShear_symm_map_leftAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.range (LinearMap.inl K Z P)).map
        ((FinePartition.GraphSplits.pivotAbsorbShear f).symm : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨z, rfl⟩
    exact ⟨z, by simp [FinePartition.GraphSplits.a7GraphMap]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨LinearMap.inl K Z P z, ⟨z, rfl⟩, ?_⟩
    simp [FinePartition.GraphSplits.a7GraphMap]

/--
The auxiliary coordinate axis is invariant under the Step 1 shear.  This
records that absorbing noise into pivot coordinates leaves the non-pivot axis
available for the later blocks.
-/
theorem FinePartition.GraphSplits.pivotAbsorbShear_map_rightAxis
    (f : Z →ₗ[K] P) :
    (LinearMap.range (LinearMap.inr K Z P)).map
        (FinePartition.GraphSplits.pivotAbsorbShear f : (Z × P) →ₗ[K] (Z × P)) =
      LinearMap.range (LinearMap.inr K Z P) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨p, rfl⟩
    exact ⟨p, by simp⟩
  · rintro ⟨p, rfl⟩
    refine ⟨LinearMap.inr K Z P p, ⟨p, rfl⟩, ?_⟩
    simp

/--
After the Section 5.5 Step 1 shear, an `A₇a` image-pivot vector is the pure
left-axis lift vector.
-/
@[simp] theorem FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_image
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (i : ι) :
    FinePartition.GraphSplits.pivotAbsorbShear f
        ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
          hk_ind hk_span (Sum.inl i) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      LinearMap.inl K Z P (lift i) := by
  rw [FinePartition.GraphSplits.a7GraphSplitBasis_apply_image]
  ext <;> simp [FinePartition.GraphSplits.pivotAbsorbShear, hlift i]

/--
After the Section 5.5 Step 1 shear, an `A₇b` kernel vector remains a pure
left-axis kernel vector.
-/
@[simp] theorem FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_kernel
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f)
    (k : κ) :
    FinePartition.GraphSplits.pivotAbsorbShear f
        ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
          hk_ind hk_span (Sum.inr k) :
            LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) =
      LinearMap.inl K Z P (kernel k) := by
  have hmem : kernel k ∈ LinearMap.ker f := by
    rw [← hk_span]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hzero : f (kernel k) = 0 := by
    simpa [LinearMap.mem_ker] using hmem
  rw [FinePartition.GraphSplits.a7GraphSplitBasis_apply_kernel]
  ext <;> simp [hzero]

/--
The sheared `A₇a` branch spans precisely the left-axis image of the lifted
pivot vectors.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_sheared_image_span_eq
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun i : ι =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inl i) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      (Submodule.span K (Set.range lift)).map (LinearMap.inl K Z P) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨lift i, ⟨i, rfl⟩, by
      simp [FinePartition.GraphSplits.pivotAbsorbShear, hlift i]⟩
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by
      simp [FinePartition.GraphSplits.pivotAbsorbShear, hlift i]⟩

/--
The sheared `A₇b` branch spans the same pure left-axis kernel part isolated by
the Step 2 graph split.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_sheared_kernel_span_eq_inf_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) ⊓
        LinearMap.range (LinearMap.inl K Z P) := by
  have hkernel :
      (fun k : κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span (Sum.inr k) :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        fun k : κ =>
          ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
            hk_ind hk_span (Sum.inr k) :
              LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P) := by
    funext k
    rw [FinePartition.GraphSplits.a7GraphSplitBasis_sheared_apply_kernel,
      FinePartition.GraphSplits.a7GraphSplitBasis_apply_kernel]
    rfl
  rw [hkernel]
  exact FinePartition.GraphSplits.a7GraphSplitBasis_kernel_span_eq_inf_leftAxis f imageBasis
    lift kernel hlift hk_ind hk_span

/--
After the Section 5.5 pivot-absorption shear, the `A₇` split basis spans the
pure pivot axis.  This is the basis-level form of replacing the noisy graph
block by pure `z` pivots.
-/
theorem FinePartition.GraphSplits.a7GraphSplitBasis_sheared_ambient_span_eq_leftAxis
    (f : Z →ₗ[K] P)
    (imageBasis : Basis ι K (LinearMap.range f))
    (lift : ι → Z)
    (kernel : κ → Z)
    (hlift : ∀ i, f (lift i) = imageBasis i)
    (hk_ind : LinearIndependent K kernel)
    (hk_span : Submodule.span K (Set.range kernel) = LinearMap.ker f) :
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          FinePartition.GraphSplits.pivotAbsorbShear f
            ((FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
              hk_ind hk_span s :
                LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
      LinearMap.range (LinearMap.inl K Z P) := by
  let b := FinePartition.GraphSplits.a7GraphSplitBasis f imageBasis lift kernel hlift
    hk_ind hk_span
  let shear : (Z × P) →ₗ[K] Z × P := FinePartition.GraphSplits.pivotAbsorbShear f
  change Submodule.span K
      (Set.range fun s : ι ⊕ κ =>
        shear ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
    LinearMap.range (LinearMap.inl K Z P)
  have hspan :
      Submodule.span K
          (Set.range fun s : ι ⊕ κ =>
            ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        LinearMap.range (FinePartition.GraphSplits.a7GraphMap f) :=
    FinePartition.GraphSplits.a7GraphSplitBasis_ambient_span_eq f imageBasis lift kernel
      hlift hk_ind hk_span
  calc
    Submodule.span K
        (Set.range fun s : ι ⊕ κ =>
          shear ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P)) =
        (Submodule.span K
          (Set.range fun s : ι ⊕ κ =>
            ((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) : Z × P))).map
            shear := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨((b s : LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)) :
              Z × P), ⟨s, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = (LinearMap.range (FinePartition.GraphSplits.a7GraphMap f)).map shear := by
          rw [hspan]
    _ = LinearMap.range (LinearMap.inl K Z P) :=
          FinePartition.GraphSplits.pivotAbsorbShear_map_graphRange f

end PivotAbsorption

end Grassmann.Pseudorandom
