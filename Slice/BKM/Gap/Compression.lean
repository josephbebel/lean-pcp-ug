import Slice.BKM.Gap.Junta
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The compression lemma for the BKM walk

The level bound of Section 6 of the BKM multislice notes starts with a compression step taken from
Braverman–Khot–Lifshitz–Minzer (BKLM), *An Invariance Principle for the Multi-slice, with
Applications*, Section 3: a bound on the quadratic form of `T_n` over completely degenerate
`k`-coordinate juntas extends to the whole level-`k` space (`walkE_levelE_bound`).
`Slice.BKM.Gap.Junta` proves that juntas are characterized by stabilizer invariance and that
equivariant operators preserve junta spaces. This file sets up the spectral part:

* `walkE`: `T_n` as a linear map on `EuclideanSpace ℝ (MultiSlice n)`, symmetric by
  `walkE_symmetric`;
* `actE`: the coordinate action as a linear isometry equivalence;
* `juntaE`, `lowDegE`, `levelE`, `degenJuntaE`: junta spaces, the low-degree filtration, the
  level spaces and the completely degenerate junta spaces, as submodules;
* `exists_degenJunta_eigenvector`: an eigenvector in the level-`k` space yields a completely
  degenerate `k`-junta eigenvector with the same eigenvalue.

The `EuclideanSpace` inner product is the sum `∑ₓ f x g x`, which is `Fintype.card (MultiSlice n)`
times the normalized `innerProd` used elsewhere in this development; every statement below is
invariant under that rescaling.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-- The function space with its Euclidean inner product. -/
abbrev FnSpace (n : ℕ) := EuclideanSpace ℝ (MultiSlice n)

/-! ## The walk operator as a linear map -/

lemma walkOp_add (n : ℕ) (f g : MultiSlice n → ℝ) :
    walkOp n (f + g) = walkOp n f + walkOp n g := by
  funext x
  show Probability.avgOn (neighbors n x) (f + g)
    = Probability.avgOn (neighbors n x) f + Probability.avgOn (neighbors n x) g
  unfold Probability.avgOn
  by_cases hc : (neighbors n x).card = 0
  · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc, add_zero]
  · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc, ← add_div]
    congr 1
    exact Finset.sum_add_distrib

lemma walkOp_smul (n : ℕ) (c : ℝ) (f : MultiSlice n → ℝ) :
    walkOp n (c • f) = c • walkOp n f := by
  funext x
  show Probability.avgOn (neighbors n x) (c • f) = c * Probability.avgOn (neighbors n x) f
  unfold Probability.avgOn
  by_cases hc : (neighbors n x).card = 0
  · rw [dite_eq_left hc, dite_eq_left hc, mul_zero]
  · rw [dite_eq_right hc, dite_eq_right hc]
    have hsum : (neighbors n x).sum (c • f) = c * (neighbors n x).sum f := by
      show ∑ y ∈ neighbors n x, c * f y = c * ∑ y ∈ neighbors n x, f y
      rw [Finset.mul_sum]
    rw [hsum]
    ring

/-- `T_n` as a linear map on the Euclidean function space. -/
def walkE (n : ℕ) : FnSpace n →ₗ[ℝ] FnSpace n where
  toFun v := (WithLp.toLp 2 (walkOp n (WithLp.ofLp v)) : FnSpace n)
  map_add' u v := by
    have h : walkOp n (WithLp.ofLp u + WithLp.ofLp v)
        = walkOp n (WithLp.ofLp u) + walkOp n (WithLp.ofLp v) :=
      walkOp_add n (WithLp.ofLp u) (WithLp.ofLp v)
    exact congrArg (WithLp.toLp 2) h
  map_smul' c v := by
    have h : walkOp n (c • WithLp.ofLp v) = c • walkOp n (WithLp.ofLp v) :=
      walkOp_smul n c (WithLp.ofLp v)
    exact congrArg (WithLp.toLp 2) h

@[simp] lemma walkE_apply (n : ℕ) (v : FnSpace n) (x : MultiSlice n) :
    walkE n v x = walkOp n (WithLp.ofLp v) x := rfl

/-! ## Regularity and symmetry -/

/-- The BKM graph is regular: all neighbour sets have the same size. -/
lemma neighbors_card_eq (n : ℕ) (x y : MultiSlice n) :
    (neighbors n x).card = (neighbors n y).card := by
  classical
  have hxy : coordAct n (coordinatePerm n x y) x = y := by
    apply Subtype.ext
    funext i
    exact coordinatePerm_color n x y i
  have h := neighbors_coordAct n (coordinatePerm n x y) x
  rw [hxy] at h
  have hinj : Function.Injective (coordAct n (coordinatePerm n x y)) :=
    fun a b hab => (coordActAverageEquiv n (coordinatePerm n x y)).injective hab
  rw [h]
  exact (Finset.card_image_of_injective _ hinj).symm

/-- Membership in the neighbour set is symmetric. -/
lemma mem_neighbors_comm (n : ℕ) (x y : MultiSlice n) :
    y ∈ neighbors n x ↔ x ∈ neighbors n y := by
  classical
  constructor <;> intro h <;>
    · simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact isBKMEdge_symm h

/-- The Euclidean inner product against the walk operator, written as a double sum. -/
lemma sum_walkOp_mul (n : ℕ) (hn : 1 ≤ n) (f g : MultiSlice n → ℝ) :
    ∑ x : MultiSlice n, walkOp n f x * g x
      = (∑ x : MultiSlice n, ∑ y ∈ neighbors n x, f y * g x)
        / ((neighbors n (balancedWord n hn)).card : ℝ) := by
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show Probability.avgOn (neighbors n x) f * g x = _
  unfold Probability.avgOn
  rw [neighbors_card_eq n x (balancedWord n hn)] at *
  by_cases hc : (neighbors n (balancedWord n hn)).card = 0
  · rw [dite_eq_left hc, hc]
    simp
  · rw [dite_eq_right hc]
    rw [div_mul_eq_mul_div, Finset.sum_mul]

/-- **`T_n` is symmetric** for the Euclidean inner product. -/
lemma walkE_symmetric (n : ℕ) (hn : 1 ≤ n) : (walkE n).IsSymmetric := by
  classical
  intro u v
  have hu : ∀ f g : MultiSlice n → ℝ,
      ∑ x : MultiSlice n, ∑ y ∈ neighbors n x, f y * g x
        = ∑ y : MultiSlice n, ∑ x ∈ neighbors n y, f y * g x := by
    intro f g
    rw [Finset.sum_comm']
    intro x y
    constructor
    · rintro ⟨-, hy⟩
      exact ⟨(mem_neighbors_comm n x y).mp hy, Finset.mem_univ _⟩
    · rintro ⟨hx, -⟩
      exact ⟨Finset.mem_univ _, (mem_neighbors_comm n y x).mp hx⟩
  have hinner : ∀ a b : FnSpace n,
      ⟪a, b⟫_ℝ = ∑ x : MultiSlice n, a x * b x := by
    intro a b
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, hinner]
  have hL : ∑ x : MultiSlice n, walkE n u x * v x
      = (∑ x : MultiSlice n, ∑ y ∈ neighbors n x,
          (WithLp.ofLp u) y * (WithLp.ofLp v) x)
        / ((neighbors n (balancedWord n hn)).card : ℝ) :=
    sum_walkOp_mul n hn (WithLp.ofLp u) (WithLp.ofLp v)
  have hR : ∑ x : MultiSlice n, u x * walkE n v x
      = (∑ x : MultiSlice n, ∑ y ∈ neighbors n x,
          (WithLp.ofLp v) y * (WithLp.ofLp u) x)
        / ((neighbors n (balancedWord n hn)).card : ℝ) := by
    rw [← sum_walkOp_mul n hn (WithLp.ofLp v) (WithLp.ofLp u)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show WithLp.ofLp u x * walkOp n (WithLp.ofLp v) x
      = walkOp n (WithLp.ofLp v) x * WithLp.ofLp u x
    ring
  rw [hL, hR]
  congr 1
  rw [hu (WithLp.ofLp u) (WithLp.ofLp v)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-! ## The coordinate action on the Euclidean space -/

/-- The coordinate action as a linear isometry equivalence. -/
def actE (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) : FnSpace n ≃ₗᵢ[ℝ] FnSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordActAverageEquiv n σ).symm

lemma actE_ofLp (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n) :
    WithLp.ofLp (actE n σ v) = actOnFun n σ (WithLp.ofLp v) := rfl

lemma actE_walkE_comm (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n) :
    actE n σ (walkE n v) = walkE n (actE n σ v) := by
  have h : actOnFun n σ (walkOp n (WithLp.ofLp v))
      = walkOp n (actOnFun n σ (WithLp.ofLp v)) :=
    actOnFun_walkOp_comm n σ (WithLp.ofLp v)
  exact congrArg (WithLp.toLp 2) h

/-! ## Junta submodules -/

/-- The space of `J`-juntas, as a submodule of the Euclidean function space. -/
def juntaE (n : ℕ) (J : Finset (Fin (6 * n))) : Submodule ℝ (FnSpace n) where
  carrier := {v | IsJunta n J (WithLp.ofLp v)}
  add_mem' := by
    intro u v hu hv
    exact IsJunta.add hu hv
  zero_mem' := isJunta_const n J 0
  smul_mem' := by
    intro c v hv
    exact IsJunta.smul c hv

lemma mem_juntaE {n : ℕ} {J : Finset (Fin (6 * n))} {v : FnSpace n} :
    v ∈ juntaE n J ↔ IsJunta n J (WithLp.ofLp v) := Iff.rfl

/-- An operator commuting with the coordinate action preserves every junta submodule. -/
lemma juntaE_map_of_equivariant (n : ℕ) (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n),
      actE n σ (R v) = R (actE n σ v))
    (J : Finset (Fin (6 * n))) (v : FnSpace n) (hv : v ∈ juntaE n J) :
    R v ∈ juntaE n J := by
  refine isJunta_of_equivariant (fun f => WithLp.ofLp (R (WithLp.toLp 2 f))) ?_ hv
  intro σ f
  have := hcomm σ (WithLp.toLp 2 f)
  have h2 : WithLp.ofLp (actE n σ (R (WithLp.toLp 2 f)))
      = actOnFun n σ (WithLp.ofLp (R (WithLp.toLp 2 f))) := actE_ofLp n σ _
  rw [this] at h2
  rw [← h2]
  rfl

lemma walkE_mem_juntaE (n : ℕ) (J : Finset (Fin (6 * n))) (v : FnSpace n)
    (hv : v ∈ juntaE n J) : walkE n v ∈ juntaE n J :=
  juntaE_map_of_equivariant n (walkE n) (fun σ w => actE_walkE_comm n σ w) J v hv

/-- The coordinate action carries junta spaces to junta spaces. -/
lemma actE_mem_juntaE (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (J : Finset (Fin (6 * n)))
    (v : FnSpace n) (hv : v ∈ juntaE n J) :
    actE n σ v ∈ juntaE n (J.image σ.symm) := by
  show IsJunta n (J.image σ.symm) (actOnFun n σ (WithLp.ofLp v))
  exact IsJunta.actOnFun σ hv

/-! ## The low-degree filtration -/

/-- The span of all `d`-juntas. -/
def lowDegE (n : ℕ) (d : ℕ) : Submodule ℝ (FnSpace n) :=
  ⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ d}, juntaE n J.1

lemma juntaE_le_lowDegE (n : ℕ) {d : ℕ} {J : Finset (Fin (6 * n))} (hJ : J.card ≤ d) :
    juntaE n J ≤ lowDegE n d :=
  le_iSup (fun K : {J : Finset (Fin (6 * n)) // J.card ≤ d} => juntaE n K.1) ⟨J, hJ⟩

lemma lowDegE_mono (n : ℕ) {d e : ℕ} (hde : d ≤ e) : lowDegE n d ≤ lowDegE n e := by
  refine iSup_le (fun J => ?_)
  exact juntaE_le_lowDegE n (le_trans J.2 hde)

/-- Any operator commuting with the coordinate action preserves the low-degree filtration. -/
lemma lowDegE_map_of_equivariant (n : ℕ) (R : FnSpace n →ₗ[ℝ] FnSpace n)
    (hcomm : ∀ (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n),
      actE n σ (R v) = R (actE n σ v))
    (d : ℕ) (v : FnSpace n) (hv : v ∈ lowDegE n d) : R v ∈ lowDegE n d := by
  refine Submodule.iSup_induction
    (motive := fun x => R x ∈ lowDegE n d) _ hv ?_ ?_ ?_
  · intro J w hw
    exact juntaE_le_lowDegE n J.2 (juntaE_map_of_equivariant n R hcomm J.1 w hw)
  · rw [map_zero]
    exact (lowDegE n d).zero_mem
  · intro a b ha hb
    rw [map_add]
    exact (lowDegE n d).add_mem ha hb

lemma walkE_mem_lowDegE (n : ℕ) (d : ℕ) (v : FnSpace n) (hv : v ∈ lowDegE n d) :
    walkE n v ∈ lowDegE n d :=
  lowDegE_map_of_equivariant n (walkE n) (fun σ w => actE_walkE_comm n σ w) d v hv

/-- The coordinate action preserves the low-degree filtration. -/
lemma actE_mem_lowDegE (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (d : ℕ) (v : FnSpace n)
    (hv : v ∈ lowDegE n d) : actE n σ v ∈ lowDegE n d := by
  refine Submodule.iSup_induction
    (motive := fun x => actE n σ x ∈ lowDegE n d) _ hv ?_ ?_ ?_
  · intro J w hw
    refine juntaE_le_lowDegE n ?_ (actE_mem_juntaE n σ J.1 w hw)
    calc (J.1.image σ.symm).card ≤ J.1.card := Finset.card_image_le
      _ ≤ d := J.2
  · rw [map_zero]
    exact (lowDegE n d).zero_mem
  · intro a b ha hb
    rw [map_add]
    exact (lowDegE n d).add_mem ha hb

/-! ## Orthogonal projections onto invariant subspaces -/

lemma actE_symm_apply_eq (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n) :
    (actE n σ).symm w = actE n σ.symm w := by
  have h : (actE n σ).symm
      = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordActAverageEquiv n σ) := by
    unfold actE
    rw [LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm]
  rw [h]
  ext x
  show WithLp.ofLp w ((coordActAverageEquiv n σ).symm x)
    = WithLp.ofLp w (coordAct n σ.symm x)
  rfl

/-- An `S_N`-invariant subspace has an equivariant orthogonal projection. -/
lemma starProjection_actE_comm (n : ℕ) (S : Submodule ℝ (FnSpace n))
    (hS : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ S → actE n τ w ∈ S)
    (σ : Equiv.Perm (Fin (6 * n))) (v : FnSpace n) :
    S.starProjection (actE n σ v) = actE n σ (S.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hS σ _ (Submodule.coe_mem _)) ?_
  intro w hw
  have hsub : actE n σ v - actE n σ (S.starProjection v)
      = actE n σ (v - S.starProjection v) := by
    rw [map_sub]
  rw [hsub]
  have hinv : (actE n σ).symm w ∈ S := by
    rw [actE_symm_apply_eq]
    exact hS σ.symm w hw
  have hmove : ⟪actE n σ (v - S.starProjection v), w⟫_ℝ
      = ⟪v - S.starProjection v, (actE n σ).symm w⟫_ℝ := by
    conv_lhs => rw [show w = actE n σ ((actE n σ).symm w) from
      ((actE n σ).apply_symm_apply w).symm]
    exact LinearIsometryEquiv.inner_map_map (actE n σ) _ _
  rw [hmove]
  exact Submodule.starProjection_inner_eq_zero v _ hinv

/-- The orthogonal projection onto an `S_N`-invariant subspace preserves juntas. -/
lemma starProjection_mem_juntaE (n : ℕ) (S : Submodule ℝ (FnSpace n))
    (hS : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ S → actE n τ w ∈ S)
    (J : Finset (Fin (6 * n))) (v : FnSpace n) (hv : v ∈ juntaE n J) :
    S.starProjection v ∈ juntaE n J :=
  juntaE_map_of_equivariant n (S.starProjection : FnSpace n →ₗ[ℝ] FnSpace n)
    (fun σ w => (starProjection_actE_comm n S hS σ w).symm) J v hv

/-! ## The junta decomposition of an invariant subspace -/

/-- **The decomposition step of BKLM's compression argument.** Inside any `S_N`-invariant
subspace `S`, the low-degree part is spanned by the juntas that already lie in `S`. -/
lemma lowDegE_inf_le (n : ℕ) (d : ℕ) (S : Submodule ℝ (FnSpace n))
    (hS : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ S → actE n τ w ∈ S) :
    lowDegE n d ⊓ S
      ≤ ⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ d}, (juntaE n J.1 ⊓ S) := by
  rintro f ⟨hf1, hf2⟩
  have hPf : S.starProjection f = f := Submodule.starProjection_eq_self_iff.mpr hf2
  have hstep : S.starProjection f
      ∈ ⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ d}, (juntaE n J.1 ⊓ S) := by
    refine Submodule.iSup_induction
      (motive := fun x => S.starProjection x
        ∈ ⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ d}, (juntaE n J.1 ⊓ S))
      _ hf1 ?_ ?_ ?_
    · intro J w hw
      refine le_iSup
        (fun K : {J : Finset (Fin (6 * n)) // J.card ≤ d} => juntaE n K.1 ⊓ S) J ?_
      exact ⟨starProjection_mem_juntaE n S hS J.1 w hw, Submodule.coe_mem _⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  rwa [hPf] at hstep

/-! ## Level spaces and invariance -/

/-- The level-`k` space: degree at most `k`, orthogonal to degree `k-1`. -/
def levelE (n k : ℕ) : Submodule ℝ (FnSpace n) := lowDegE n k ⊓ (lowDegE n (k - 1))ᗮ

/-- The completely degenerate `J`-junta space `Q_J`. -/
def degenJuntaE (n : ℕ) (J : Finset (Fin (6 * n))) (k : ℕ) : Submodule ℝ (FnSpace n) :=
  juntaE n J ⊓ (lowDegE n (k - 1))ᗮ

/-- A symmetric operator preserves the orthogonal complement of an invariant subspace. -/
lemma mem_orthogonal_of_invariant (n : ℕ) (hn : 1 ≤ n) (S : Submodule ℝ (FnSpace n))
    (hS : ∀ w ∈ S, walkE n w ∈ S) (v : FnSpace n) (hv : v ∈ Sᗮ) :
    walkE n v ∈ Sᗮ := by
  intro w hw
  have h := walkE_symmetric n hn w v
  rw [← h]
  exact hv (walkE n w) (hS w hw)

lemma walkE_mem_levelE (n k : ℕ) (hn : 1 ≤ n) (v : FnSpace n) (hv : v ∈ levelE n k) :
    walkE n v ∈ levelE n k :=
  ⟨walkE_mem_lowDegE n k v hv.1,
    mem_orthogonal_of_invariant n hn (lowDegE n (k - 1))
      (fun w hw => walkE_mem_lowDegE n (k - 1) w hw) v hv.2⟩

lemma actE_mem_orthogonal_lowDegE (n : ℕ) (σ : Equiv.Perm (Fin (6 * n))) (d : ℕ)
    (v : FnSpace n) (hv : v ∈ (lowDegE n d)ᗮ) : actE n σ v ∈ (lowDegE n d)ᗮ := by
  intro w hw
  have hw' : (actE n σ).symm w ∈ lowDegE n d := by
    rw [actE_symm_apply_eq]
    exact actE_mem_lowDegE n σ.symm d w hw
  have : ⟪w, actE n σ v⟫_ℝ = ⟪(actE n σ).symm w, v⟫_ℝ := by
    conv_lhs => rw [show w = actE n σ ((actE n σ).symm w) from
      ((actE n σ).apply_symm_apply w).symm]
    exact LinearIsometryEquiv.inner_map_map (actE n σ) _ _
  rw [this]
  exact hv _ hw'

/-! ## The compression lemma -/

/-- **Compression.** If a `walkE`-eigenvector lies in the level-`k` space (`k ≥ 1`), then some
completely degenerate `k`-coordinate junta is an eigenvector with the same eigenvalue. This is
BKLM's decomposition of low-degree eigenvectors (Section 3), specialized to the BKM walk. -/
theorem exists_degenJunta_eigenvector (n k : ℕ) (hk : 1 ≤ k)
    (μ : ℝ) (f : FnSpace n) (hf : f ∈ levelE n k) (hf0 : f ≠ 0)
    (hfe : walkE n f = μ • f) :
    ∃ (J : Finset (Fin (6 * n))) (g : FnSpace n),
      J.card = k ∧ g ∈ degenJuntaE n J k ∧ g ≠ 0 ∧ walkE n g = μ • g := by
  classical
  set K : Submodule ℝ (FnSpace n) :=
    LinearMap.ker (walkE n - μ • LinearMap.id) with hKdef
  have hmemK : ∀ w : FnSpace n, w ∈ K ↔ walkE n w = μ • w := by
    intro w
    rw [hKdef, LinearMap.mem_ker]
    constructor
    · intro h
      have h' : walkE n w - μ • w = 0 := h
      exact sub_eq_zero.mp h'
    · intro h
      show walkE n w - μ • w = 0
      rw [h, sub_self]
  have hKinv : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ K → actE n τ w ∈ K := by
    intro τ w hw
    rw [hmemK] at hw ⊢
    rw [← actE_walkE_comm, hw, map_smul]
  set S : Submodule ℝ (FnSpace n) := K ⊓ (lowDegE n (k - 1))ᗮ with hSdef
  have hSinv : ∀ (τ : Equiv.Perm (Fin (6 * n))) (w : FnSpace n), w ∈ S → actE n τ w ∈ S := by
    intro τ w hw
    exact ⟨hKinv τ w hw.1, actE_mem_orthogonal_lowDegE n τ (k - 1) w hw.2⟩
  have hfS : f ∈ lowDegE n k ⊓ S := ⟨hf.1, (hmemK f).mpr hfe, hf.2⟩
  have hmem := lowDegE_inf_le n k S hSinv hfS
  by_contra hcon
  push Not at hcon
  have hbot : ∀ J : {J : Finset (Fin (6 * n)) // J.card ≤ k}, juntaE n J.1 ⊓ S = ⊥ := by
    intro J
    rw [Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    have hgJ : g ∈ juntaE n J.1 := hg.1
    have hgK : g ∈ K := hg.2.1
    have hgperp : g ∈ (lowDegE n (k - 1))ᗮ := hg.2.2
    have hcard : J.1.card = k := by
      by_contra hne
      have hlt : J.1.card ≤ k - 1 := by
        have := J.2
        omega
      have hglow : g ∈ lowDegE n (k - 1) := juntaE_le_lowDegE n hlt hgJ
      have hzero : ⟪g, g⟫_ℝ = 0 := hgperp g hglow
      exact hg0 (inner_self_eq_zero.mp hzero)
    exact hcon J.1 g hcard ⟨hgJ, hgperp⟩ hg0 ((hmemK g).mp hgK)
  have hsupbot :
      (⨆ J : {J : Finset (Fin (6 * n)) // J.card ≤ k}, (juntaE n J.1 ⊓ S)) = ⊥ := by
    rw [iSup_congr hbot, iSup_bot]
  rw [hsupbot] at hmem
  exact hf0 (Submodule.mem_bot ℝ |>.mp hmem)

/-- An eigenvalue on the level-`k` space is bounded by any bound valid on the degenerate
`k`-coordinate juntas. -/
lemma abs_eigenvalue_le_of_degenJunta_bound (n k : ℕ) (hk : 1 ≤ k) (β : ℝ)
    (hβ : ∀ (J : Finset (Fin (6 * n))) (g : FnSpace n), J.card = k →
      g ∈ degenJuntaE n J k → |⟪g, walkE n g⟫_ℝ| ≤ β * ‖g‖ ^ 2)
    (μ : ℝ) (v : FnSpace n) (hv : v ∈ levelE n k) (hv0 : v ≠ 0)
    (hve : walkE n v = μ • v) : |μ| ≤ β := by
  obtain ⟨J, g, hJ, hg, hg0, hge⟩ := exists_degenJunta_eigenvector n k hk μ v hv hv0 hve
  have h1 := hβ J g hJ hg
  have h2 : ⟪g, walkE n g⟫_ℝ = μ * ‖g‖ ^ 2 := by
    rw [hge, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [h2, abs_mul] at h1
  have hgpos : 0 < ‖g‖ ^ 2 := by
    have : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
    positivity
  have habs : |‖g‖ ^ 2| = ‖g‖ ^ 2 := abs_of_pos hgpos
  rw [habs] at h1
  exact le_of_mul_le_mul_right (by linarith [h1]) hgpos

/-- **Level bound from degenerate juntas.** For `n, k ≥ 1`, if `|⟪g, T_n g⟫| ≤ β ‖g‖²` for every
completely degenerate `k`-coordinate junta `g`, then the same bound holds on the whole level-`k`
space. This is the first step of the level bound of Section 6 of the BKM notes.

This is BKLM's compression argument: every level-`k` eigenvector produces a degenerate `k`-junta
eigenvector with the same eigenvalue (`exists_degenJunta_eigenvector`), and the extrema of the
Rayleigh quotient on the level space are attained at eigenvectors. -/
theorem walkE_levelE_bound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (β : ℝ)
    (hβ : ∀ (J : Finset (Fin (6 * n))) (g : FnSpace n), J.card = k →
      g ∈ degenJuntaE n J k → |⟪g, walkE n g⟫_ℝ| ≤ β * ‖g‖ ^ 2)
    (h : FnSpace n) (hh : h ∈ levelE n k) :
    |⟪h, walkE n h⟫_ℝ| ≤ β * ‖h‖ ^ 2 := by
  classical
  by_cases hh0 : h = 0
  · subst hh0
    simp
  have hinv : ∀ w ∈ levelE n k, walkE n w ∈ levelE n k :=
    fun w hw => walkE_mem_levelE n k hn w hw
  set A : levelE n k →ₗ[ℝ] levelE n k := (walkE n).restrict hinv with hAdef
  have hAcoe : ∀ w : levelE n k, ((A w : FnSpace n)) = walkE n (w : FnSpace n) :=
    fun w => rfl
  have hAsymm : A.IsSymmetric := by
    intro x y
    have := walkE_symmetric n hn (x : FnSpace n) (y : FnSpace n)
    simpa [Submodule.coe_inner, hAcoe] using this
  set A' : levelE n k →L[ℝ] levelE n k := A.toContinuousLinearMap with hA'def
  have hA'coe : ∀ w : levelE n k, ((A' w : FnSpace n)) = walkE n (w : FnSpace n) :=
    fun w => hAcoe w
  have hA'sa : IsSelfAdjoint A' := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have := hAsymm x y
    simpa [hA'def] using this
  set h' : levelE n k := ⟨h, hh⟩ with hh'def
  have hh'0 : h' ≠ 0 := by
    intro hc
    exact hh0 (congrArg Subtype.val hc)
  have hnorm0 : ‖h'‖ ≠ 0 := norm_ne_zero_iff.mpr hh'0
  have hnormeq : ‖h'‖ = ‖h‖ := rfl
  -- the extremum machinery on the sphere of the level space
  have hcompact : IsCompact (Metric.sphere (0 : levelE n k) ‖h'‖) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : levelE n k) ‖h'‖).Nonempty := ⟨h', by simp⟩
  have hcont : Continuous A'.reApplyInnerSelf := A'.reApplyInnerSelf_continuous
  -- the maximum and the minimum
  obtain ⟨vp, hvp_mem, hvp_max⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨vm, hvm_mem, hvm_min⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hvp_norm : ‖vp‖ = ‖h'‖ := by simpa using hvp_mem
  have hvm_norm : ‖vm‖ = ‖h'‖ := by simpa using hvm_mem
  have hvp0 : vp ≠ 0 := by
    intro hc
    rw [hc] at hvp_norm
    simp at hvp_norm
    exact hnorm0 hvp_norm.symm
  have hvm0 : vm ≠ 0 := by
    intro hc
    rw [hc] at hvm_norm
    simp at hvm_norm
    exact hnorm0 hvm_norm.symm
  -- each extremum is an eigenvector
  have hvp_eig : A' vp = A'.rayleighQuotient vp • vp := by
    refine hA'sa.eq_smul_self_of_isLocalExtrOn_real ?_
    refine Or.inr (IsMaxOn.isLocalMaxOn ?_)
    rw [hvp_norm]
    exact hvp_max
  have hvm_eig : A' vm = A'.rayleighQuotient vm • vm := by
    refine hA'sa.eq_smul_self_of_isLocalExtrOn_real ?_
    refine Or.inl (IsMinOn.isLocalMinOn ?_)
    rw [hvm_norm]
    exact hvm_min
  -- transfer the eigenvalue bounds
  have hbound : ∀ (v : levelE n k), v ≠ 0 → A' v = A'.rayleighQuotient v • v →
      |A'.rayleighQuotient v| ≤ β := by
    intro v hv0 hveig
    refine abs_eigenvalue_le_of_degenJunta_bound n k hk β hβ _ (v : FnSpace n) v.2 ?_ ?_
    · intro hc
      exact hv0 (Subtype.ext hc)
    · have := congrArg (fun w : levelE n k => (w : FnSpace n)) hveig
      simpa [hA'coe] using this
  have hp := hbound vp hvp0 hvp_eig
  have hm := hbound vm hvm0 hvm_eig
  -- the Rayleigh quotient at `h'` lies between the two extreme values
  have hkey : A'.reApplyInnerSelf h' = ⟪h, walkE n h⟫_ℝ := by
    show ⟪A' h', h'⟫_ℝ = _
    rw [real_inner_comm]
    simp only [Submodule.coe_inner, hA'coe]
    try rfl
  have hnormsq : (0 : ℝ) < ‖h'‖ ^ 2 := by
    have := hnorm0
    positivity
  have hup : ⟪h, walkE n h⟫_ℝ ≤ A'.rayleighQuotient vp * ‖h‖ ^ 2 := by
    have hle : A'.reApplyInnerSelf h' ≤ A'.reApplyInnerSelf vp := hvp_max (by simp)
    have hval : A'.reApplyInnerSelf vp = A'.rayleighQuotient vp * ‖vp‖ ^ 2 := by
      unfold ContinuousLinearMap.rayleighQuotient
      field_simp
    rw [hkey] at hle
    rw [hval, hvp_norm, hnormeq] at hle
    exact hle
  have hlow : A'.rayleighQuotient vm * ‖h‖ ^ 2 ≤ ⟪h, walkE n h⟫_ℝ := by
    have hle : A'.reApplyInnerSelf vm ≤ A'.reApplyInnerSelf h' := hvm_min (by simp)
    have hval : A'.reApplyInnerSelf vm = A'.rayleighQuotient vm * ‖vm‖ ^ 2 := by
      unfold ContinuousLinearMap.rayleighQuotient
      field_simp
    rw [hkey] at hle
    rw [hval, hvm_norm, hnormeq] at hle
    exact hle
  have hnormsq' : (0 : ℝ) ≤ ‖h‖ ^ 2 := by positivity
  have hp' : A'.rayleighQuotient vp ≤ β := le_trans (le_abs_self _) hp
  have hm' : -β ≤ A'.rayleighQuotient vm := by
    have := neg_abs_le (A'.rayleighQuotient vm)
    linarith [hm, this]
  rw [abs_le]
  constructor
  · nlinarith [hlow, hm', hnormsq']
  · nlinarith [hup, hp', hnormsq']

end Slice.BKM.Gap
