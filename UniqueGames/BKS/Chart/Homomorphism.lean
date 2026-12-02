import UniqueGames.BKS.Shortcode.Graph

/-!
# The graph chart between the Grassmann graph and the shortcode graph

For the standard coordinate split `F₂^ell × F₂^m`, an `ell × m` matrix defines the graph of the
row map `x ↦ xᵀM`.  This is the standard-basis version of the chart `φ_B` of
Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2 conjecture*,
Section 3.

## Main results

* `graphVertex_step_finrank_inf`: a nondegenerate rank-one matrix step produces graph subspaces
  whose intersection has dimension `ell - 1` (the chart is a homomorphism, BKS Lemma 3.3);
* `exists_rankOne_of_graphVertex_finrank_inf`: the converse;
* `chartEquiv`: the chart is a bijection between matrices and Grassmann vertices whose projection
  to the first factor is onto (`FullProjection`);
* `chartLabeling`: the transport of a Grassmann assignment to a shortcode labeling;
* `mulVec_eq_iff_graphSubmodule_le_ker`, `vecMul_eq_iff_mem_graphSubmodule`: right and left
  affine constraints on matrices as hyperplane and point-membership conditions on graph
  subspaces (the algebra behind BKS Lemma 3.7).
-/

noncomputable section

namespace UniqueGames.BKS

open DKKMS
open scoped Matrix
open Boolean Grassmann

/-- The coordinate ambient space of a Grassmann chart. -/
abbrev ChartAmbient (ell m : ℕ) := (Fin ell → F2) × (Fin m → F2)

/-- The chart ambient additive group induced by its module structure, so the
product group and module instances are coherent in `AdjacentPair` types. -/
instance chartAmbientAddCommGroup {ell m : ℕ} :
    AddCommGroup (ChartAmbient ell m) :=
  Module.addCommMonoidToAddCommGroup F2

/-- The linear parametrization `x ↦ (x, xᵀM)` of the graph of a matrix. -/
def graphMap {ell m : ℕ} (M : Mat ell m) :
    (Fin ell → F2) →ₗ[F2] ChartAmbient ell m where
  toFun x := (x, Matrix.vecMul x M)
  map_add' x y := by
    ext i
    · rfl
    · simp [Matrix.vecMul]
  map_smul' c x := by
    ext i
    · rfl
    · simp [Matrix.vecMul]

theorem graphMap_injective {ell m : ℕ} (M : Mat ell m) :
    Function.Injective (graphMap M) := by
  intro x y h
  exact congrArg Prod.fst h

/-- The graph subspace represented by a matrix in the standard chart. -/
def graphSubmodule {ell m : ℕ} (M : Mat ell m) :
    Submodule F2 (ChartAmbient ell m) :=
  LinearMap.range (graphMap M)

theorem graphSubmodule_finrank {ell m : ℕ} (M : Mat ell m) :
    Module.finrank F2 (graphSubmodule M) = ell := by
  change Module.finrank F2 (LinearMap.range (graphMap M)) = ell
  rw [← LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective (graphMap M) (graphMap_injective M))]
  simp

/-- A matrix as an `ell`-dimensional Grassmann vertex in its graph chart. -/
def graphVertex {ell m : ℕ} (M : Mat ell m) :
    GrVertex ell (ChartAmbient ell m) :=
  ⟨graphSubmodule M, graphSubmodule_finrank M⟩

/-- A graph subspace determines its matrix uniquely. -/
theorem graphSubmodule_injective {ell m : ℕ} :
    Function.Injective (graphSubmodule : Mat ell m →
      Submodule F2 (ChartAmbient ell m)) := by
  intro M N hMN
  ext i j
  let e : Fin ell → F2 := fun k => if i = k then 1 else 0
  have hmemM : graphMap M e ∈ graphSubmodule M := ⟨e, rfl⟩
  have hmemN : graphMap M e ∈ graphSubmodule N := by
    rw [← hMN]
    exact hmemM
  rcases hmemN with ⟨x, hx⟩
  have hxe : x = e := by
    apply congrArg Prod.fst at hx
    simpa [graphMap] using hx
  subst x
  have htail := congrArg Prod.snd hx
  have hcoord := congrFun htail j
  have heval (A : Mat ell m) : Matrix.vecMul e A j = A i j := by
    unfold Matrix.vecMul dotProduct
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro k _ hki
      simp [e, Ne.symm hki]
    · simp
  change Matrix.vecMul e N j = Matrix.vecMul e M j at hcoord
  rw [heval M, heval N] at hcoord
  exact hcoord.symm

theorem graphVertex_injective {ell m : ℕ} :
    Function.Injective (graphVertex : Mat ell m →
      GrVertex ell (ChartAmbient ell m)) := by
  intro M N hMN
  apply graphSubmodule_injective
  exact congrArg Subtype.val hMN

/-- The row-action form of the rank-one update identity. -/
theorem vecMul_step {ell m : ℕ} (M : Mat ell m) (a x : Fin ell → F2)
    (b : Fin m → F2) :
    Matrix.vecMul x (step M a b) = Matrix.vecMul x M + (x ⬝ᵥ a) • b := by
  rw [step, Matrix.vecMul_add, Matrix.vecMul_vecMulVec]

/-- The binary functional `x ↦ ⟪x,a⟫`. -/
def leftDotMap {ell : ℕ} (a : Fin ell → F2) : (Fin ell → F2) →ₗ[F2] F2 where
  toFun x := x ⬝ᵥ a
  map_add' x y := add_dotProduct x y a
  map_smul' c x := smul_dotProduct c x a

theorem leftDotMap_ne_zero {ell : ℕ} {a : Fin ell → F2} (ha : a ≠ 0) :
    leftDotMap a ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply ha
    funext i
    exact h i
  intro hmap
  have heval := LinearMap.congr_fun hmap (fun j => if j = i then 1 else 0)
  simp [leftDotMap, dotProduct] at heval
  exact hi heval

/-- A vector lies in both graph subspaces exactly when its graph parameter is
annihilated by the left rank-one direction. -/
def rankOneKernelGraphEquiv {ell m : ℕ} (M : Mat ell m)
    (a : Fin ell → F2) (b : Fin m → F2) (hb : b ≠ 0) :
    LinearMap.ker (leftDotMap a) ≃ₗ[F2]
      ↥(graphSubmodule M ⊓ graphSubmodule (step M a b)) where
  toFun x := by
    refine ⟨graphMap M x.1, ?_, ?_⟩
    · exact ⟨x.1, rfl⟩
    · refine ⟨x.1, ?_⟩
      have hxzero : x.1 ⬝ᵥ a = 0 := x.2
      change (x.1, Matrix.vecMul x.1 (step M a b)) =
        (x.1, Matrix.vecMul x.1 M)
      rw [vecMul_step, hxzero, zero_smul, add_zero]
  invFun v := by
    refine ⟨v.1.1, ?_⟩
    rcases v.2.1 with ⟨x, hx⟩
    rcases v.2.2 with ⟨y, hy⟩
    have hxy : x = y := by
      apply congrArg Prod.fst at hx
      apply congrArg Prod.fst at hy
      simpa [graphMap] using hx.trans hy.symm
    subst y
    have htail := congrArg Prod.snd (hx.trans hy.symm)
    simp only [graphMap, vecMul_step] at htail
    have hzero : (x ⬝ᵥ a) • b = 0 := by
      exact add_eq_left.mp htail.symm
    have hscalar : x ⬝ᵥ a = 0 := by
      rcases Grassmann.f2_eq_zero_or_one (x ⬝ᵥ a) with h0 | h1
      · exact h0
      · exfalso
        apply hb
        simpa [h1] using hzero
    have hxfirst : v.1.1 = x := by
      apply congrArg Prod.fst at hx
      simpa [graphMap] using hx.symm
    change v.1.1 ⬝ᵥ a = 0
    rw [hxfirst, hscalar]
  map_add' x y := by
    apply Subtype.ext
    exact map_add (graphMap M) x.1 y.1
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul (graphMap M) c x.1
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    rcases v.2.1 with ⟨x, hx⟩
    have hxfirst : v.1.1 = x := by
      apply congrArg Prod.fst at hx
      simpa [graphMap] using hx.symm
    change graphMap M v.1.1 = v.1
    rw [hxfirst, hx]

/-- **BKS chart homomorphism, rank-one direction.**  A nondegenerate rank-one
shortcode step gives two graph vertices meeting in dimension `ell - 1`. -/
theorem graphVertex_step_finrank_inf {ell m : ℕ} (M : Mat ell m)
    (a : Fin ell → F2) (b : Fin m → F2) (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.finrank F2 ↥(graphSubmodule M ⊓ graphSubmodule (step M a b)) = ell - 1 := by
  rw [← LinearEquiv.finrank_eq (rankOneKernelGraphEquiv M a b hb)]
  have hcodim := submoduleCodim_ker_linearMap_to_f2 (leftDotMap_ne_zero ha)
  unfold submoduleCodim at hcodim
  have hdim : Module.finrank F2 (Fin ell → F2) = ell := by simp
  omega

/-- Row `i` of `D` is exactly the row map applied to the `i`-th standard basis vector. -/
theorem vecMulLinear_single {ell m : ℕ} (D : Mat ell m) (i : Fin ell) :
    D.vecMulLinear (Pi.single i 1) = D i := by
  rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  rfl

/-- **Converse rank-one representation.** If the row map `x ↦ xᵀD` of a matrix `D` has
one-dimensional range, then `D` is literally the outer product of two nonzero vectors.  This is
the paper's implicit fact (used in the converse-homomorphism direction of the chart) that a
rank-one matrix `M_{V'}` can be written as `1_S(w + w')ᵀ`. -/
theorem rankOne_of_finrank_range_vecMulLinear_eq_one {ell m : ℕ} (D : Mat ell m)
    (hD : Module.finrank F2 (LinearMap.range D.vecMulLinear) = 1) :
    ∃ a : Fin ell → F2, ∃ b : Fin m → F2, a ≠ 0 ∧ b ≠ 0 ∧ D = Matrix.vecMulVec a b := by
  have hzero : (0 : Mat ell m).vecMulLinear = 0 := by
    ext x
    simp
  have hbot : LinearMap.range D.vecMulLinear ≠ ⊥ := by
    intro h
    rw [h] at hD
    simp at hD
  obtain ⟨b, hbmem, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hbne' : (⟨b, hbmem⟩ : LinearMap.range D.vecMulLinear) ≠ 0 := by
    intro h
    exact hbne (congrArg Subtype.val h)
  have hspan := (finrank_eq_one_iff_of_nonzero'
    (⟨b, hbmem⟩ : LinearMap.range D.vecMulLinear) hbne').mp hD
  choose a ha using fun i =>
    hspan ⟨D i, ⟨Pi.single i 1, vecMulLinear_single D i⟩⟩
  have haD : ∀ i, a i • b = D i := by
    intro i
    have hval := congrArg Subtype.val (ha i)
    simpa using hval
  have hDeq : D = Matrix.vecMulVec a b := by
    ext i j
    have hij := congrFun (haD i) j
    simp only [Matrix.vecMulVec_apply]
    exact hij.symm
  have hDne : D ≠ 0 := by
    intro h
    apply hbot
    rw [h, hzero, LinearMap.range_zero]
  have hane : a ≠ 0 := by
    intro h
    apply hDne
    rw [hDeq, h]
    simp
  exact ⟨a, b, hane, hbne, hDeq⟩

/-- The intersection of the graph of `M` with the graph of a perturbed matrix `M + D` is
exactly the image, under the graph parametrization of `M`, of the row-kernel of the
perturbation `D`.  This generalizes `rankOneKernelGraphEquiv` from the rank-one perturbation
`D = vecMulVec a b` to an arbitrary additive perturbation. -/
theorem graphSubmodule_inf_eq_map_ker {ell m : ℕ} (M D : Mat ell m) :
    graphSubmodule M ⊓ graphSubmodule (M + D) =
      Submodule.map (graphMap M) (LinearMap.ker D.vecMulLinear) := by
  ext v
  simp only [Submodule.mem_inf, graphSubmodule, LinearMap.mem_range, Submodule.mem_map,
    LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxy : x = y := by
      apply congrArg Prod.fst at hx
      apply congrArg Prod.fst at hy
      simpa [graphMap] using hx.trans hy.symm
    subst hxy
    refine ⟨x, ?_, hx⟩
    have htail := congrArg Prod.snd (hx.trans hy.symm)
    have heq : Matrix.vecMul x M = Matrix.vecMul x M + Matrix.vecMul x D := by
      simpa [graphMap, Matrix.vecMul_add] using htail
    have := add_eq_left.mp heq.symm
    simpa [Matrix.vecMulLinear_apply] using this
  · rintro ⟨x, hx0, hx⟩
    refine ⟨⟨x, hx⟩, ⟨x, ?_⟩⟩
    have hx0' : Matrix.vecMul x D = 0 := by
      simpa [Matrix.vecMulLinear_apply] using hx0
    rw [← hx]
    change (x, Matrix.vecMul x (M + D)) = (x, Matrix.vecMul x M)
    rw [Matrix.vecMul_add, hx0', add_zero]

/-- **BKS chart homomorphism, general perturbation direction.**  For an arbitrary additive
perturbation `D` of `M`, the two graph vertices `M` and `M + D` meet in dimension
`ell - finrank (range D.vecMulLinear)`.  This generalizes `graphVertex_step_finrank_inf`,
which is the special case `D = vecMulVec a b` with `a ≠ 0`. -/
theorem finrank_graphSubmodule_inf {ell m : ℕ} (M D : Mat ell m) :
    Module.finrank F2 ↥(graphSubmodule M ⊓ graphSubmodule (M + D))
      = ell - Module.finrank F2 (LinearMap.range D.vecMulLinear) := by
  rw [graphSubmodule_inf_eq_map_ker]
  have hkerrange := LinearMap.finrank_range_add_finrank_ker D.vecMulLinear
  set K := LinearMap.ker D.vecMulLinear
  have hrange : LinearMap.range ((graphMap M).comp K.subtype) = Submodule.map (graphMap M) K := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Function.Injective ((graphMap M).comp K.subtype) :=
    (graphMap_injective M).comp K.injective_subtype
  have hequiv := LinearEquiv.ofInjective ((graphMap M).comp K.subtype) hinj
  rw [← hrange, ← LinearEquiv.finrank_eq hequiv]
  have hdim : Module.finrank F2 (Fin ell → F2) = ell := by simp
  change Module.finrank F2 ↥K = ell - Module.finrank F2 (LinearMap.range D.vecMulLinear)
  omega

/-- **BKS chart homomorphism, converse direction.**  If the graphs of `M` and `N` meet in
codimension exactly `1` inside `graphSubmodule M` (equivalently, `graphSubmodule M ⊓
graphSubmodule N` has dimension `ell - 1`, stated additively as `finrank + 1 = ell` to avoid `ℕ`
truncated subtraction), then `N` is a nondegenerate rank-one step of `M`.  This is the
converse to `graphVertex_step_finrank_inf`, combining `finrank_graphSubmodule_inf` (to identify
the perturbation `D := N - M` as having one-dimensional row-map range) with
`rankOne_of_finrank_range_vecMulLinear_eq_one` (to write that `D` as an outer product). -/
theorem exists_rankOne_of_graphVertex_finrank_inf {ell m : ℕ} (M N : Mat ell m)
    (h : Module.finrank F2 ↥(graphSubmodule M ⊓ graphSubmodule N) + 1 = ell) :
    ∃ a : Fin ell → F2, ∃ b : Fin m → F2, a ≠ 0 ∧ b ≠ 0 ∧ N = step M a b := by
  set D := N - M with hD
  have hMD : M + D = N := by
    rw [hD]; abel
  have hfr := finrank_graphSubmodule_inf M D
  rw [hMD] at hfr
  have hkerrange := LinearMap.finrank_range_add_finrank_ker D.vecMulLinear
  have hdomdim : Module.finrank F2 (Fin ell → F2) = ell := by simp
  have hr1 : Module.finrank F2 (LinearMap.range D.vecMulLinear) = 1 := by omega
  obtain ⟨a, b, ha, hb, hDeq⟩ := rankOne_of_finrank_range_vecMulLinear_eq_one D hr1
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← hMD, hDeq]
  rfl

/-- **Chart domain.** The Lean rendering, for the standard coordinate split, of the paper's
condition `L ∈ 𝒱_ℓ(B)`: the projection of `L` to the first `ell` coordinates is onto, i.e.
`L`'s graph is "full-dimensional" over the first factor. -/
def FullProjection {ell m : ℕ} (L : GrVertex ell (ChartAmbient ell m)) : Prop :=
  Submodule.map (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2))
    (L : Submodule F2 (ChartAmbient ell m)) = ⊤

/-- Under `FullProjection`, the restriction of the first-coordinate projection to `L` is a
linear isomorphism onto `Fin ell → F2`: it is onto by hypothesis, and then injective by
rank-nullity since `L` and `Fin ell → F2` share the same finite dimension `ell`. -/
noncomputable def fullProjectionEquiv {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) :
    (L : Submodule F2 (ChartAmbient ell m)) ≃ₗ[F2] (Fin ell → F2) := by
  have hrange : LinearMap.range
      ((LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)).domRestrict
        (L : Submodule F2 (ChartAmbient ell m))) = ⊤ := by
    rw [LinearMap.range_domRestrict]; exact hL
  have hsurj := LinearMap.range_eq_top.mp hrange
  have hdim : Module.finrank F2 (L : Submodule F2 (ChartAmbient ell m))
      = Module.finrank F2 (Fin ell → F2) := by
    rw [L.2]; simp
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩

theorem fullProjectionEquiv_apply {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) (x : (L : Submodule F2 (ChartAmbient ell m))) :
    fullProjectionEquiv hL x = (x : ChartAmbient ell m).1 :=
  rfl

/-- The `i`-th row-vector recovered from a full-projection vertex `L`: the unique element of
`L` whose first coordinate is the `i`-th standard basis vector.  This mirrors the paper's
canonical basis `v_i = (e_i, v_i')` of `V` used to build `φ_B(V)`. -/
noncomputable def chartRow {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) (i : Fin ell) : ChartAmbient ell m :=
  ((fullProjectionEquiv hL).symm (Pi.single i 1) : (L : Submodule F2 (ChartAmbient ell m)))

theorem chartRow_mem {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) (i : Fin ell) :
    chartRow hL i ∈ (L : Submodule F2 (ChartAmbient ell m)) :=
  ((fullProjectionEquiv hL).symm (Pi.single i 1)).2

theorem chartRow_fst {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) (i : Fin ell) :
    (chartRow hL i).1 = Pi.single i 1 := by
  have h := fullProjectionEquiv_apply hL ((fullProjectionEquiv hL).symm (Pi.single i 1))
  rw [(fullProjectionEquiv hL).apply_symm_apply] at h
  exact h.symm

/-- The matrix recovered from a full-projection vertex: row `i` is the second coordinate of
`chartRow hL i`. This is the paper's canonical-basis construction `φ_B(V) := ` the matrix of
the `v_i'` in `v_i = (e_i, v_i')`. -/
noncomputable def chartMatrix {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) : Mat ell m :=
  fun i j => (chartRow hL i).2 j

/-- `graphMap (chartMatrix hL)` agrees with `chartRow hL` on the standard basis vectors. -/
theorem graphMap_chartMatrix_single {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) (i : Fin ell) :
    graphMap (chartMatrix hL) (Pi.single i 1) = chartRow hL i := by
  have hfst : (Pi.single i 1 : Fin ell → F2) = (chartRow hL i).1 := (chartRow_fst hL i).symm
  ext j
  · exact congrFun hfst j
  · show Matrix.vecMul (Pi.single i 1) (chartMatrix hL) j = (chartRow hL i).2 j
    rw [Matrix.single_one_vecMul]
    rfl

/-- The graph parametrization of `chartMatrix hL` agrees everywhere with the linear map sending
`x` to `(chartRow hL) (i)` reindexed through the equivalence, since both are linear and agree on
the standard basis. -/
theorem graphMap_chartMatrix_eq {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) :
    graphMap (chartMatrix hL)
      = (L : Submodule F2 (ChartAmbient ell m)).subtype.comp
          (fullProjectionEquiv hL).symm.toLinearMap := by
  apply Module.Basis.ext (Pi.basisFun F2 (Fin ell))
  intro i
  rw [Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
  exact graphMap_chartMatrix_single hL i

/-- **Chart existence.** A full-projection Grassmann vertex `L` is literally the graph of the
matrix recovered from it. -/
theorem graphVertex_chartMatrix {ell m : ℕ} {L : GrVertex ell (ChartAmbient ell m)}
    (hL : FullProjection L) :
    graphVertex (chartMatrix hL) = L := by
  apply GrVertex.ext
  show graphSubmodule (chartMatrix hL) = (L : Submodule F2 (ChartAmbient ell m))
  unfold graphSubmodule
  rw [graphMap_chartMatrix_eq, LinearMap.range_comp]
  rw [LinearMap.range_eq_top.mpr (fullProjectionEquiv hL).symm.surjective,
    Submodule.map_top, Submodule.range_subtype]

/-- **BKS chart bijection.** For the standard coordinate split, the graph chart `M ↦ graphVertex
M` is a bijection between `ell × m` matrices and full-projection `ell`-dimensional Grassmann
vertices of `ChartAmbient ell m`.  This is the Lean rendering of the paper's statement (in the
definition of `φ_B`) that `φ` is a bijection from `𝒱_ℓ(B)` onto `Mat_{ℓ,n-ℓ}`. -/
theorem exists_unique_graphVertex_eq_of_fullProjection {ell m : ℕ}
    (L : GrVertex ell (ChartAmbient ell m)) (hL : FullProjection L) :
    ∃! M : Mat ell m, graphVertex M = L :=
  ⟨chartMatrix hL, graphVertex_chartMatrix hL,
    fun N hN => show N = chartMatrix hL from
      graphVertex_injective (hN.trans (graphVertex_chartMatrix hL).symm)⟩

/-- Every graph vertex is a full-projection vertex: `x ↦ graphMap M x` already surjects onto
the first coordinate via the identity map. -/
theorem fullProjection_graphVertex {ell m : ℕ} (M : Mat ell m) :
    FullProjection (graphVertex M) := by
  show Submodule.map (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)) (graphSubmodule M) = ⊤
  rw [eq_top_iff]
  rintro x -
  exact ⟨graphMap M x, ⟨x, rfl⟩, rfl⟩

/-- **BKS chart equivalence.** The standard-basis Grassmann chart, packaged as a bijection
between matrices and full-projection vertices. -/
noncomputable def chartEquiv (ell m : ℕ) :
    Mat ell m ≃ {L : GrVertex ell (ChartAmbient ell m) // FullProjection L} where
  toFun M := ⟨graphVertex M, fullProjection_graphVertex M⟩
  invFun L := chartMatrix L.2
  left_inv M := graphVertex_injective (graphVertex_chartMatrix (fullProjection_graphVertex M))
  right_inv L := Subtype.ext (graphVertex_chartMatrix L.2)

/-- **Chart labeling.** The paper's `G(φ(V))_i := f(v_i)`: transport a Grassmann assignment `F`
to a shortcode labeling by evaluating the local function `F (graphVertex M)` on the canonical row
`v_i = graphMap M e_i` of `M`'s graph chart. -/
def chartLabeling {ell m : ℕ} (F : Assignment ell (ChartAmbient ell m)) :
    Labeling ell m :=
  fun M i => F (graphVertex M) ⟨graphMap M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩

@[simp] theorem chartLabeling_apply {ell m : ℕ} (F : Assignment ell (ChartAmbient ell m))
    (M : Mat ell m) (i : Fin ell) :
    chartLabeling F M i =
      F (graphVertex M) ⟨graphMap M (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ :=
  rfl

/-- **Chart labeling of a global functional.** Chart-transporting the
restriction table of a single global functional `g : ChartAmbient ell m →ₗ[F2] F2`
(`UniqueGames.DKKMS.globalAssignment`) yields the `UniqueGames.BKS.affine z u` labeling, with
`z j := g(0, e_j)` and `u i := g(e_i, 0)`.  So `chartLabeling` sends the paper's intended
(perfectly accepting) tables to the shortcode graph's own intended (perfectly accepting)
strategies. -/
theorem chartLabeling_globalAssignment {ell m : ℕ} (g : ChartAmbient ell m →ₗ[F2] F2) :
    chartLabeling (DKKMS.globalAssignment (ell := ell) g)
      = affine (fun j => g (0, Pi.single j 1)) (fun i => g (Pi.single i 1, 0)) := by
  set z : Fin m → F2 := fun j => g (0, Pi.single j 1) with hz
  set u : Fin ell → F2 := fun i => g (Pi.single i 1, 0) with hu
  have hg2 : g.comp (LinearMap.inr F2 (Fin ell → F2) (Fin m → F2)) = leftDotMap z := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin m))
    intro j
    rw [Pi.basisFun_apply]
    show g (0, Pi.single j 1) = leftDotMap z (Pi.single j 1)
    rw [hz]
    show g (0, Pi.single j 1) = (Pi.single j 1) ⬝ᵥ z
    rw [single_one_dotProduct]
  funext M i
  show g (graphMap M (Pi.single i 1) : ChartAmbient ell m) = affine z u M i
  have hsplit : (graphMap M (Pi.single i 1) : ChartAmbient ell m)
      = (Pi.single i 1, (0 : Fin m → F2)) + (0, M i) := by
    show (Pi.single i 1, Matrix.vecMul (Pi.single i 1) M) = (Pi.single i 1 + 0, 0 + M i)
    rw [Matrix.single_one_vecMul]
    simp [Matrix.row_apply']
  rw [hsplit, map_add]
  have hsecond : g (0, M i) = leftDotMap z (M i) := by
    rw [← hg2]
    rfl
  rw [hsecond, affine_apply]
  show u i + leftDotMap z (M i) = (M *ᵥ z + u) i
  show u i + (M i ⬝ᵥ z) = (M *ᵥ z) i + u i
  rw [Matrix.mulVec, add_comm]

/-- **Right-constraint functional.** The linear functional on the chart ambient space
encoding a right affine constraint `M q = t` (`UniqueGames.BKS.RightConstraint`): acting on
`(x, y) ∈ ChartAmbient ell m` as `⟪x, t⟫ + ⟪y, q⟫`. Its kernel, restricted to a graph subspace
`graphSubmodule M`, captures exactly the matrices `M` satisfying `M *ᵥ q = t`; see
`mulVec_eq_iff_graphSubmodule_le_ker`. -/
def rightConstraintFunctional {ell m : ℕ} (q : Fin m → F2) (t : Fin ell → F2) :
    ChartAmbient ell m →ₗ[F2] F2 :=
  (leftDotMap t).comp (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2)) +
    (leftDotMap q).comp (LinearMap.snd F2 (Fin ell → F2) (Fin m → F2))

@[simp] theorem rightConstraintFunctional_apply {ell m : ℕ} (q : Fin m → F2) (t : Fin ell → F2)
    (v : ChartAmbient ell m) :
    rightConstraintFunctional q t v = v.1 ⬝ᵥ t + v.2 ⬝ᵥ q :=
  rfl

/-- **Right constraint as a Grassmann hyperplane condition.** A matrix `M` satisfies the right
affine constraint `M q = t` exactly when its graph subspace lies in the kernel of the associated
`rightConstraintFunctional`. This is the algebraic core of the right-constraint direction of BKS
Lemma 3.7 (nice sets correspond to nice sets under the chart): a right constraint in
`UniqueGames.BKS.NiceSet.Holds` becomes a hyperplane condition on the Grassmann side. -/
theorem mulVec_eq_iff_graphSubmodule_le_ker {ell m : ℕ} (M : Mat ell m) (q : Fin m → F2)
    (t : Fin ell → F2) :
    M *ᵥ q = t ↔ graphSubmodule M ≤ LinearMap.ker (rightConstraintFunctional q t) := by
  constructor
  · rintro rfl v ⟨x, rfl⟩
    show rightConstraintFunctional q (M *ᵥ q) (graphMap M x) = 0
    rw [rightConstraintFunctional_apply]
    show x ⬝ᵥ (M *ᵥ q) + Matrix.vecMul x M ⬝ᵥ q = 0
    rw [Matrix.dotProduct_mulVec]
    exact add_self_eq_zero_of_f2 _
  · intro hle
    have hw : leftDotMap (t + M *ᵥ q) = 0 := by
      apply LinearMap.ext
      intro x
      have hz := hle (show graphMap M x ∈ graphSubmodule M from ⟨x, rfl⟩)
      rw [LinearMap.mem_ker, rightConstraintFunctional_apply] at hz
      show x ⬝ᵥ (t + M *ᵥ q) = 0
      rw [dotProduct_add, Matrix.dotProduct_mulVec]
      simpa [graphMap] using hz
    have hzero : t + M *ᵥ q = 0 := by
      by_contra hne
      exact leftDotMap_ne_zero hne hw
    exact (add_eq_zero_iff_eq_of_f2 t (M *ᵥ q)).mp hzero |>.symm

/-- **Left constraint as a Grassmann point-membership condition.** A matrix `M` satisfies the
left affine constraint `rᵀ M = s` (`UniqueGames.BKS.LeftConstraint`) exactly when the chart point
`(r, s)` lies in the graph subspace `graphSubmodule M`. This is the other half of the algebra
behind BKS Lemma 3.7: a right constraint cuts `graphSubmodule M` down with a hyperplane
(`mulVec_eq_iff_graphSubmodule_le_ker`), while a left constraint forces `graphSubmodule M` to
contain a specific point. -/
theorem vecMul_eq_iff_mem_graphSubmodule {ell m : ℕ} (M : Mat ell m) (r : Fin ell → F2)
    (s : Fin m → F2) :
    Matrix.vecMul r M = s ↔ (r, s) ∈ graphSubmodule M := by
  simp only [graphSubmodule, LinearMap.mem_range]
  constructor
  · intro h
    exact ⟨r, by simp [graphMap, h]⟩
  · rintro ⟨x, hx⟩
    have hx' : (x, Matrix.vecMul x M) = (r, s) := hx
    have h1 : x = r := (Prod.ext_iff.mp hx').1
    have h2 : Matrix.vecMul x M = s := (Prod.ext_iff.mp hx').2
    rw [← h1]
    exact h2

end UniqueGames.BKS
