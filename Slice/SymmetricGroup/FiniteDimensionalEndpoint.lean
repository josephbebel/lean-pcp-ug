import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fourth moments on a translation-invariant function space of a finite group

If `W` is a `D`-dimensional space of functions on a finite group `G` that is invariant under left
translation, then every `F ∈ W` satisfies `E F⁴ ≤ D (E F²)²`
(`fourth_mean_le_of_groupInvariantSubmodule`). The inner product on `EuclideanSpace` is the
unnormalised sum inner product, so translation invariance makes the evaluation kernel
`∑_i b_i(g)²` of an orthonormal basis constant, equal to `D / |G|`
(`evaluationKernel_eq_card_div`); Cauchy–Schwarz then gives the bound.
`hypercontractivity_symmetricGroup_finite_dimensional` applies it to the degree-`d` functions on
`S_n` to prove Theorem 2.9 of Braverman–Khot–Minzer in the range `n ≤ 2^(19d)`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-! ## The `L²` realization of a submodule of functions -/

/-- The submodule `W` of functions `G → ℝ`, viewed inside `EuclideanSpace ℝ G`. -/
abbrev lpSubmodule {G : Type*} [Fintype G] (W : Submodule ℝ (G → ℝ)) :=
  W.comap (WithLp.linearEquiv 2 ℝ (G → ℝ)).toLinearMap

/-! ## Translation and restriction to an invariant submodule -/

/-- Left translation `f ↦ (x ↦ f (a * x))` as a linear isometry of `EuclideanSpace ℝ G`. -/
def groupLeftTranslate {G : Type*} [Fintype G] [Group G] (a : G) :
    EuclideanSpace ℝ G ≃ₗᵢ[ℝ] EuclideanSpace ℝ G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft a⁻¹)

/-- The restriction to `W` of a linear isometry `L` that maps `W` into itself. -/
def restrictedLinearMap {G : Type*} [Fintype G] [Group G]
    (W : Submodule ℝ (EuclideanSpace ℝ G))
    (L : EuclideanSpace ℝ G ≃ₗᵢ[ℝ] EuclideanSpace ℝ G)
    (hL : ∀ x, x ∈ W → L x ∈ W) : W →ₗ[ℝ] W where
  toFun x := ⟨L x, hL x x.property⟩
  map_add' x y := by
    ext
    simp
  map_smul' c x := by
    ext
    simp

/-- The restriction to `W` of a linear isometry `L` such that `L` and `L⁻¹` map `W` into itself,
as a linear equivalence of `W`. -/
def restrictedLinearEquiv {G : Type*} [Fintype G] [Group G]
    (W : Submodule ℝ (EuclideanSpace ℝ G))
    (L : EuclideanSpace ℝ G ≃ₗᵢ[ℝ] EuclideanSpace ℝ G)
    (hL : ∀ x, x ∈ W → L x ∈ W)
    (hLi : ∀ x, x ∈ W → L.symm x ∈ W) : W ≃ₗ[ℝ] W :=
  LinearEquiv.ofBijective (restrictedLinearMap W L hL)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      exact L.injective (Subtype.ext_iff.mp hxy),
      by
        intro y
        refine ⟨⟨L.symm y, hLi y y.property⟩, ?_⟩
        apply Subtype.ext
        simp [restrictedLinearMap]⟩

/-- The restriction of `L` to `W`, as a linear isometry equivalence of `W`. -/
def restrictedIsometryEquiv {G : Type*} [Fintype G] [Group G]
    (W : Submodule ℝ (EuclideanSpace ℝ G))
    (L : EuclideanSpace ℝ G ≃ₗᵢ[ℝ] EuclideanSpace ℝ G)
    (hL : ∀ x, x ∈ W → L x ∈ W)
    (hLi : ∀ x, x ∈ W → L.symm x ∈ W) : W ≃ₗᵢ[ℝ] W :=
  LinearIsometryEquiv.mk (restrictedLinearEquiv W L hL hLi)
    (fun x => by
      change ‖L x‖ = ‖x‖
      exact L.norm_map x)

theorem lpSubmodule_translate {G : Type*} [Fintype G] [Group G]
    {W : Submodule ℝ (G → ℝ)} (a : G)
    (hW : ∀ f : G → ℝ, f ∈ W → (fun x => f (a * x)) ∈ W) :
    ∀ x : EuclideanSpace ℝ G, x ∈ lpSubmodule W →
      groupLeftTranslate a x ∈ lpSubmodule W := by
  intro x hx
  change (groupLeftTranslate a x).ofLp ∈ W
  rw [show (groupLeftTranslate a x).ofLp = fun y => x.ofLp (a * y) by
    funext y
    simp [groupLeftTranslate, Equiv.piCongrLeft']]
  exact hW x.ofLp (by exact hx)

/-! ## The evaluation representer -/

/-- The evaluation representer at `g` with respect to an orthonormal basis `b` of `W`:
`∑_i b_i(g) b_i`, whose inner product with `x ∈ W` is `x g`. -/
def evaluationRepresenter {G : Type*} [Fintype G]
    {W : Submodule ℝ (G → ℝ)}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))) (g : G) : ↥(lpSubmodule W) :=
  ∑ i, ((b i).1.ofLp g) • b i

theorem evaluationRepresenter_apply {G : Type*} [Fintype G]
    {W : Submodule ℝ (G → ℝ)}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))) (x : ↥(lpSubmodule W)) (g : G) :
    x.1.ofLp g = inner ℝ (evaluationRepresenter b g) x := by
  have h := congrArg (fun y : ↥(lpSubmodule W) => y.1.ofLp g) (b.sum_repr' x)
  have hi :
      inner ℝ (evaluationRepresenter b g) x =
        ∑ i, ((b i).1.ofLp g) * inner ℝ (b i) x := by
    rw [evaluationRepresenter, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    change inner ℝ (((b i).1.ofLp g) • (b i).1) x.1 =
      ((b i).1.ofLp g) * inner ℝ (b i).1 x.1
    rw [real_inner_smul_left]
  rw [hi, ← h]
  rw [Submodule.coe_sum]
  rw [WithLp.ofLp_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Submodule.coe_smul]
  rw [WithLp.ofLp_smul]
  change inner ℝ (b i) x * (b i).1.ofLp g =
    (b i).1.ofLp g * inner ℝ (b i) x
  ring

theorem evaluationRepresenter_sq_sum {G : Type*} [Fintype G]
    {W : Submodule ℝ (G → ℝ)}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))) (g : G) :
    (∑ i, ((b i).1.ofLp g) ^ 2) =
      ‖evaluationRepresenter b g‖ ^ 2 := by
  rw [← b.sum_sq_inner_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← evaluationRepresenter_apply b (b i) g]

theorem evaluationRepresenter_eq {G : Type*} [Fintype G]
    {W : Submodule ℝ (G → ℝ)}
    {b c : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))} (g : G) :
    evaluationRepresenter b g = evaluationRepresenter c g := by
  apply ext_inner_left ℝ
  intro x
  calc
    inner ℝ x (evaluationRepresenter b g) =
        inner ℝ (evaluationRepresenter b g) x := real_inner_comm _ _
    _ = x.1.ofLp g := (evaluationRepresenter_apply b x g).symm
    _ = inner ℝ (evaluationRepresenter c g) x := evaluationRepresenter_apply c x g
    _ = inner ℝ x (evaluationRepresenter c g) := real_inner_comm _ _

/-! ## Translation makes the evaluation kernel constant -/

theorem evaluationKernel_translate {G : Type*} [Fintype G] [Group G]
    {W : Submodule ℝ (G → ℝ)}
    (hW : ∀ a : G, ∀ f : G → ℝ, f ∈ W → (fun x => f (a * x)) ∈ W)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))) (a g : G) :
    (∑ i, ((b i).1.ofLp (a * g)) ^ 2) =
      ∑ i, ((b i).1.ofLp g) ^ 2 := by
  let hL : ∀ x : EuclideanSpace ℝ G, x ∈ lpSubmodule W →
      groupLeftTranslate a x ∈ lpSubmodule W :=
    lpSubmodule_translate a (hW a)
  let hLi : ∀ x : EuclideanSpace ℝ G, x ∈ lpSubmodule W →
      (groupLeftTranslate a).symm x ∈ lpSubmodule W := by
    intro x hx
    simpa [groupLeftTranslate, Equiv.piCongrLeft'] using
      (lpSubmodule_translate (a⁻¹) (hW a⁻¹) x hx)
  let c := b.map (restrictedIsometryEquiv (lpSubmodule W) (groupLeftTranslate a) hL hLi)
  have hcoord (i : Fin (Module.finrank ℝ (↥(lpSubmodule W)))) :
      (c i).1.ofLp g = (b i).1.ofLp (a * g) := by
    rw [OrthonormalBasis.map_apply]
    change (groupLeftTranslate a (b i).1).ofLp g = _
    simp [groupLeftTranslate, Equiv.piCongrLeft']
  calc
    ∑ i, ((b i).1.ofLp (a * g)) ^ 2 =
        ∑ i, ((c i).1.ofLp g) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcoord]
    _ = ‖evaluationRepresenter c g‖ ^ 2 := evaluationRepresenter_sq_sum c g
    _ = ‖evaluationRepresenter b g‖ ^ 2 := by rw [evaluationRepresenter_eq]
    _ = ∑ i, ((b i).1.ofLp g) ^ 2 :=
      (evaluationRepresenter_sq_sum b g).symm

theorem evaluationKernel_eq_card_div {G : Type*} [Fintype G] [Group G]
    {W : Submodule ℝ (G → ℝ)}
    (hW : ∀ a : G, ∀ f : G → ℝ, f ∈ W → (fun x => f (a * x)) ∈ W)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) ℝ
      (↥(lpSubmodule W))) (g : G) :
    (∑ i, ((b i).1.ofLp g) ^ 2) =
      (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
        (Fintype.card G : ℝ) := by
  let K : G → ℝ := fun x => ∑ i, ((b i).1.ofLp x) ^ 2
  have hconst : ∀ x : G, K x = K 1 := by
    intro x
    simpa [K] using evaluationKernel_translate hW b x 1
  have hcoord (i : Fin (Module.finrank ℝ (↥(lpSubmodule W)))) :
      (∑ x : G, ((b i).1.ofLp x) ^ 2) = 1 := by
    have hnonneg : 0 ≤ ∑ x : G, ‖(b i).1.ofLp x‖ ^ 2 :=
      Finset.sum_nonneg (fun x _ => sq_nonneg _)
    have hnormsq : ‖(b i).1‖ ^ 2 =
        ∑ x : G, ‖(b i).1.ofLp x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnonneg]
    have hcoord' :
        (∑ x : G, ‖(b i).1.ofLp x‖ ^ 2) =
          ∑ x : G, ((b i).1.ofLp x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Real.norm_eq_abs, sq_abs]
    calc
      (∑ x : G, ((b i).1.ofLp x) ^ 2) =
          ∑ x : G, ‖(b i).1.ofLp x‖ ^ 2 := hcoord'.symm
      _ = ‖(b i).1‖ ^ 2 := hnormsq.symm
      _ = 1 := by
        have h : ‖(b i).1‖ = 1 := b.norm_eq_one i
        rw [h]
        norm_num
  have htotal :
      (∑ x : G, K x) =
        (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) := by
    simp only [K]
    rw [Finset.sum_comm]
    simp_rw [hcoord]
    simp
  have hsumconst : (∑ x : G, K x) = ∑ x : G, K 1 := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hconst x
  have hcardpos : 0 < (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hmul :
      (Fintype.card G : ℝ) * K 1 =
        (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) := by
    calc
      (Fintype.card G : ℝ) * K 1 = ∑ x : G, K 1 := by simp
      _ = ∑ x : G, K x := hsumconst.symm
      _ = (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) := htotal
  have hKone : K 1 =
      (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
        (Fintype.card G : ℝ) := by
    apply (eq_div_iff (ne_of_gt hcardpos)).2
    simpa [mul_comm] using hmul
  calc
    (∑ i, ((b i).1.ofLp g) ^ 2) = K g := rfl
    _ = K 1 := hconst g
    _ = (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
        (Fintype.card G : ℝ) := hKone

/-! ## The fourth-moment bound -/

/-- For a left-translation-invariant subspace `W` of functions on a finite group `G` and `F ∈ W`,
`E F⁴ ≤ (dim W) · (E F²)²`, with expectations under the uniform measure on `G`. -/
theorem fourth_mean_le_of_groupInvariantSubmodule {G : Type*} [Fintype G] [Group G]
    {W : Submodule ℝ (G → ℝ)}
    (hW : ∀ a : G, ∀ f : G → ℝ, f ∈ W → (fun x => f (a * x)) ∈ W)
    {F : G → ℝ} (hF : F ∈ W) :
    (∑ g : G, F g ^ 4) / (Fintype.card G : ℝ) ≤
      (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) *
        ((∑ g : G, F g ^ 2) / (Fintype.card G : ℝ)) ^ 2 := by
  let x : ↥(lpSubmodule W) := ⟨WithLp.toLp 2 F, by
    change F ∈ W
    simpa using hF⟩
  let b := stdOrthonormalBasis ℝ (↥(lpSubmodule W))
  have hnorm : ‖x‖ ^ 2 = ∑ g : G, F g ^ 2 := by
    change ‖WithLp.toLp 2 F‖ ^ 2 = _
    have hnonneg : 0 ≤ ∑ g : G, ‖F g‖ ^ 2 :=
      Finset.sum_nonneg (fun g _ => sq_nonneg _)
    have hnormsq : ‖WithLp.toLp 2 F‖ ^ 2 =
        ∑ g : G, ‖F g‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnonneg]
    calc
      ‖WithLp.toLp 2 F‖ ^ 2 = ∑ g : G, ‖F g‖ ^ 2 := hnormsq
      _ = ∑ g : G, F g ^ 2 := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [Real.norm_eq_abs, sq_abs]
  have hrepr (g : G) :
      F g = ∑ i, inner ℝ (b i) x * ((b i).1.ofLp g) := by
    have h := congrArg (fun y : ↥(lpSubmodule W) => y.1.ofLp g) (b.sum_repr' x)
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply] at h
    apply h.symm.trans
    apply Finset.sum_congr rfl
    intro i hi
    rw [Submodule.coe_smul, WithLp.ofLp_smul]
    change inner ℝ (b i) x * (b i).1.ofLp g =
      inner ℝ (b i) x * (b i).1.ofLp g
    rfl
  have hpoint (g : G) :
      F g ^ 2 ≤ ‖x‖ ^ 2 *
        ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
          (Fintype.card G : ℝ)) := by
    rw [hrepr]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq
      (s := (Finset.univ : Finset (Fin (Module.finrank ℝ (↥(lpSubmodule W)))))
      )
      (fun i => inner ℝ (b i) x) (fun i => (b i).1.ofLp g)
    calc
      (∑ i, inner ℝ (b i) x * (b i).1.ofLp g) ^ 2 ≤
          (∑ i, inner ℝ (b i) x ^ 2) *
            ∑ i, ((b i).1.ofLp g) ^ 2 := by simpa using hc
      _ = ‖x‖ ^ 2 * ∑ i, ((b i).1.ofLp g) ^ 2 := by
        rw [b.sum_sq_inner_right]
      _ = ‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ)) := by
        rw [evaluationKernel_eq_card_div hW b g]
  have hpoint4 (g : G) :
      F g ^ 4 ≤
        (‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ))) * F g ^ 2 := by
    calc
      F g ^ 4 = F g ^ 2 * F g ^ 2 := by ring
      _ ≤ (‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ))) * F g ^ 2 :=
        mul_le_mul_of_nonneg_right (hpoint g) (sq_nonneg _)
  have hsum4 :
      ∑ g : G, F g ^ 4 ≤
        (‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ))) * ∑ g : G, F g ^ 2 := by
    calc
      ∑ g : G, F g ^ 4 ≤
          ∑ g : G, (‖x‖ ^ 2 *
            ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
              (Fintype.card G : ℝ))) * F g ^ 2 :=
        Finset.sum_le_sum (fun g hg => hpoint4 g)
      _ = (‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ))) * ∑ g : G, F g ^ 2 := by
        rw [Finset.mul_sum]
  have hcardpos : 0 < (Fintype.card G : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  calc
    (∑ g : G, F g ^ 4) / (Fintype.card G : ℝ) ≤
        ((‖x‖ ^ 2 *
          ((Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) /
            (Fintype.card G : ℝ))) * ∑ g : G, F g ^ 2) /
          (Fintype.card G : ℝ) :=
      div_le_div_of_nonneg_right hsum4 (le_of_lt hcardpos)
    _ = (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule W)))) : ℝ) *
        ((∑ g : G, F g ^ 2) / (Fintype.card G : ℝ)) ^ 2 := by
      rw [hnorm]
      field_simp

end
end Slice.SymmetricGroup
