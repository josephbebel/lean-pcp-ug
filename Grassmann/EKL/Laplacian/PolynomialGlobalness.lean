import Grassmann.EKL.Laplacian.Polynomial
import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.Derivative.Composition
import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.CompositionBounds
import Grassmann.EKL.Semantic.Definitions

/-!
# Restriction-globalness and generalized influences

This file proves Proposition 7.5 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL): if `f` is `(d, ε)`-restriction global, then
`‖D_{(V₁,W₁)→T} f^{=d}‖₂² ≤ q^{10d²} ε` whenever `dim V₁ + codim W₁ ≤ d`
(`influences_measure_globalness`).

The inductive step is Lemma 7.6 of EKL: for a `(d + 1, ε)`-restriction global `f` and an
order-one direction `U` (a line in `V` or a hyperplane in `W`), the restriction of the polynomial
Laplacian `𝓣_{d+1,U} f` to `U` is `(d, 4 q^{4(d+1)} ε)`-restriction global
(`polynomialLaplacianV_order_one_global`, `polynomialLaplacianW_order_one_global`).  Combined
with Lemma 7.3 (`polynomialLaplacianV_restriction_level_shift`) this lowers `d` by one.  The
bounds on the averages `𝓔_U f` follow the paper's convexity argument.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical BigOperators

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance globalnessFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance globalnessFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance globalnessFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance globalnessFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance globalnessFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance globalnessFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance globalnessFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _
local instance globalnessFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance globalnessFiniteDualQuot (R : Submodule K (Module.Dual K W)) :
    Finite (Module.Dual K W ⧸ R) :=
  Finite.of_surjective R.mkQ R.mkQ_surjective
local instance globalnessFiniteDualRestricted (R : Submodule K (Module.Dual K W)) :
    Finite ((Module.Dual K W ⧸ R) →ₗ[K] Module.Dual K V) :=
  Finite.of_injective
    (fun f : (Module.Dual K W ⧸ R) →ₗ[K] Module.Dual K V => (f : Module.Dual K W ⧸ R → Module.Dual K V))
    DFunLike.coe_injective
local instance globalnessFintypeDualRestricted (R : Submodule K (Module.Dual K W)) :
    Fintype ((Module.Dual K W ⧸ R) →ₗ[K] Module.Dual K V) := Fintype.ofFinite _

lemma l2NormSq_finset_average_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (F : α → β → ℂ) {ε : ℝ}
    (hF : ∀ a, l2NormSq (F a) ≤ ε) :
    l2NormSq (fun b => (∑ a, F a b) / (Fintype.card α : ℂ)) ≤ ε := by
  classical
  have hα : (Fintype.card α : ℝ) > 0 := by positivity
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by positivity
  have hpoint (b : β) :
      ‖(∑ a, F a b) / (Fintype.card α : ℂ)‖ ^ 2 ≤
        (∑ a, ‖F a b‖ ^ 2) / (Fintype.card α : ℝ) := by
    rw [norm_div, norm_natCast, div_pow]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset α) (fun _ => (1 : ℝ))
      (fun a => ‖F a b‖)
    have hc' : (∑ a, ‖F a b‖) ^ 2 ≤
        (Fintype.card α : ℝ) * ∑ a, ‖F a b‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] using hc
    have hn : ‖∑ a, F a b‖ ≤ ∑ a, ‖F a b‖ := norm_sum_le _ _
    have hn2 : ‖∑ a, F a b‖ ^ 2 ≤ (∑ a, ‖F a b‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    calc
      ‖∑ a, F a b‖ ^ 2 / (Fintype.card α : ℝ) ^ 2 ≤
          ((Fintype.card α : ℝ) * ∑ a, ‖F a b‖ ^ 2) /
            (Fintype.card α : ℝ) ^ 2 := by
        gcongr
        exact hn2.trans hc'
      _ = (∑ a, ‖F a b‖ ^ 2) / (Fintype.card α : ℝ) := by
        field_simp
  unfold l2NormSq at *
  have hsum :
      ∑ b, ‖(∑ a, F a b) / (Fintype.card α : ℂ)‖ ^ 2 ≤
        ∑ b, ((∑ a, ‖F a b‖ ^ 2) / (Fintype.card α : ℝ)) :=
    Finset.sum_le_sum (fun b hb => hpoint b)
  calc
    (∑ b, ‖(∑ a, F a b) / (Fintype.card α : ℂ)‖ ^ 2) /
        (Fintype.card β : ℝ)
      ≤ (∑ b, ((∑ a, ‖F a b‖ ^ 2) / (Fintype.card α : ℝ))) /
        (Fintype.card β : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = (∑ a, l2NormSq (F a)) / (Fintype.card α : ℝ) := by
          unfold l2NormSq
          have hswap : (∑ b : β, ∑ a : α, ‖F a b‖ ^ 2) =
              ∑ a : α, ∑ b : β, ‖F a b‖ ^ 2 := by
            exact Finset.sum_comm
          conv_lhs => rw [← Finset.sum_div]
          conv_rhs => rw [← Finset.sum_div]
          rw [hswap]
          field_simp [hα.ne', hβ]
    _ ≤ ε := by
      apply (div_le_iff₀ hα).2
      calc
        ∑ a, l2NormSq (F a) ≤ ∑ a, ε :=
          Finset.sum_le_sum (fun a ha => hF a)
        _ = (Fintype.card α : ℝ) * ε := by simp
        _ = ε * (Fintype.card α : ℝ) := by ring

lemma hyperplaneAverage_restriction_global
    {v : V} (hv : v ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hsize : Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d + 1) :
    l2NormSq (restrictFunction P Q T (hyperplaneAverage (v := v) f)) ≤ ε := by
  classical
  let H := {R : Submodule K V //
    Module.finrank K R + 1 = Module.finrank K V ∧ v ∉ R}
  have hH : Nonempty H := by
    obtain ⟨φ, hφ⟩ := evalAtNat_surjective (K := K) (V := V) hv 1
    exact ⟨⟨LinearMap.ker φ, functionalKernel_codim_one ⟨φ, hφ⟩⟩⟩
  letI : Fintype H := Fintype.ofFinite H
  letI : Nonempty H := hH
  have hquot (R : H) :
      l2NormSq (restrictFunction P Q T (quotientAverage R.1 f)) ≤ ε := by
    have hJ := l2NormSq_finset_average_le
      (fun B : (V ⧸ R.1) →ₗ[K] W =>
        restrictFunction P Q (T + B.comp R.1.mkQ) f) (ε := ε) (by
          intro B
          exact hglobal P Q (T + B.comp R.1.mkQ) hsize)
    have heq : restrictFunction P Q T (quotientAverage R.1 f) =
        (fun A' => (∑ B : (V ⧸ R.1) →ₗ[K] W,
          restrictFunction P Q (T + B.comp R.1.mkQ) f A') /
            (Fintype.card ((V ⧸ R.1) →ₗ[K] W) : ℂ)) := by
      funext A'
      simp [quotientAverage, restrictFunction, add_assoc]
    rw [heq]
    exact hJ
  have hrepr : restrictFunction P Q T (hyperplaneAverage (v := v) f) =
      (fun A' => (∑ R : H,
        restrictFunction P Q T (quotientAverage R.1 f) A') /
          (Fintype.card H : ℂ)) := by
    funext A'
    simp [hyperplaneAverage, restrictFunction, H]
  rw [hrepr]
  exact l2NormSq_finset_average_le (fun R : H =>
    restrictFunction P Q T (quotientAverage R.1 f)) hquot

lemma dualHyperplaneAverage_restriction_global
    {φ : Module.Dual K W} (hφ : φ ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hsize : Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d + 1) :
    l2NormSq (restrictFunction P Q T (dualHyperplaneAverage φ f)) ≤ ε := by
  classical
  let H := {R : Submodule K (Module.Dual K W) //
    Module.finrank K R + 1 = Module.finrank K (Module.Dual K W) ∧ φ ∉ R}
  have hH : Nonempty H := by
    obtain ⟨ψ, hψ⟩ := evalAtNat_surjective (K := K)
      (V := Module.Dual K W) hφ 1
    exact ⟨⟨LinearMap.ker ψ, functionalKernel_codim_one ⟨ψ, hψ⟩⟩⟩
  letI : Fintype H := Fintype.ofFinite H
  letI : Nonempty H := hH
  have hC (R : H) (C : (Module.Dual K W ⧸ R.1) →ₗ[K] Module.Dual K V) :
      l2NormSq (fun A' =>
        restrictFunction P Q
            (T + (dualMapEquiv (K := K) (V := V) (W := W)).symm
              (C.comp R.1.mkQ)) f A') ≤ ε := by
    exact hglobal P Q
      (T + (dualMapEquiv (K := K) (V := V) (W := W)).symm
        (C.comp R.1.mkQ)) hsize
  have hinner (R : H) :
      l2NormSq (fun A' =>
        (∑ C : (Module.Dual K W ⧸ R.1) →ₗ[K] Module.Dual K V,
          restrictFunction P Q
            (T + (dualMapEquiv (K := K) (V := V) (W := W)).symm
              (C.comp R.1.mkQ)) f A') /
          (Fintype.card ((Module.Dual K W ⧸ R.1) →ₗ[K] Module.Dual K V) : ℂ)) ≤ ε := by
    apply l2NormSq_finset_average_le
    exact hC R
  have hrepr : restrictFunction P Q T (dualHyperplaneAverage φ f) =
      (fun A' =>
        (∑ R : H, (∑ C : (Module.Dual K W ⧸ R.1) →ₗ[K] Module.Dual K V,
          restrictFunction P Q
            (T + (dualMapEquiv (K := K) (V := V) (W := W)).symm
              (C.comp R.1.mkQ)) f A') /
          (Fintype.card ((Module.Dual K W ⧸ R.1) →ₗ[K] Module.Dual K V) : ℂ)) /
        (Fintype.card H : ℂ)) := by
    funext A'
    simp [dualHyperplaneAverage, hyperplaneAverage, quotientAverage,
      restrictFunction, dualStar, H, map_add, add_comm, add_left_comm, add_assoc]
  rw [hrepr]
  apply l2NormSq_finset_average_le
  exact hinner

lemma l2NormSq_const_mul {α : Type*} [Fintype α] [Nonempty α]
    (c : ℂ) (g : α → ℂ) :
    l2NormSq (fun x => c * g x) = ‖c‖ ^ 2 * l2NormSq g := by
  unfold l2NormSq
  simp only [norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

lemma l2NormSq_linearEquiv_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℂ) :
    l2NormSq (fun x => g (e x)) = l2NormSq g := by
  unfold l2NormSq
  change (∑ x, ‖g (e x)‖ ^ 2) / (Fintype.card α : ℝ) =
    (∑ x, ‖g x‖ ^ 2) / (Fintype.card β : ℝ)
  calc
    _ = (∑ x, ‖g x‖ ^ 2) / (Fintype.card α : ℝ) := by
      congr 1
      exact e.sum_comp (fun x => ‖g x‖ ^ 2)
    _ = _ := by rw [Fintype.card_congr e]

/-- For `Q' ≤ R ≤ W`, the linear equivalence between `Q'` and its image `Q'.map R.subtype` in
`W`. -/
noncomputable def mapSubtypeLinearEquiv
    (R : Submodule K W) (Q' : Submodule K R) :
    Q' ≃ₗ[K] Q'.map R.subtype := by
  let q0 : Q' →ₗ[K] Q'.map R.subtype :=
    LinearMap.codRestrict (Q'.map R.subtype) (R.subtype.comp Q'.subtype) (by
      intro x
      exact ⟨x.1, x.2, rfl⟩)
  have hq0inj : Function.Injective q0 := by
    intro x y hxy
    have hw : (x.1 : W) = (y.1 : W) := by
      exact congrArg (fun z : Q'.map R.subtype => (z : W)) hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hw
  have hq0surj : Function.Surjective q0 := by
    intro y
    rcases y.property with ⟨x, hx, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    change (x : W) = (y : W)
    exact hxy
  exact LinearEquiv.ofBijective q0 ⟨hq0inj, hq0surj⟩

lemma finrank_comap_mkQ
    (S : Submodule K V) (P' : Submodule K (V ⧸ S)) :
    Module.finrank K (P'.comap S.mkQ) =
      Module.finrank K S + Module.finrank K P' := by
  let P : Submodule K V := P'.comap S.mkQ
  have hSP : S ≤ P := by
    intro x hx
    change S.mkQ x ∈ P'
    have hz : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    rw [hz]
    exact P'.zero_mem
  let L := S.mkQ.comp P.subtype
  have hL : LinearMap.range L = P' := by
    apply le_antisymm
    · rintro z ⟨x, rfl⟩
      change S.mkQ (P.subtype x) ∈ P'
      exact x.property
    · intro z hz
      rcases Submodule.Quotient.mk_surjective S z with ⟨x, rfl⟩
      have hx : x ∈ P := hz
      refine ⟨⟨x, hx⟩, ?_⟩
      rfl
  have hker : LinearMap.ker L = S.comap P.subtype := by
    simp [L, LinearMap.ker_comp]
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  rw [hL, hker] at hrank
  have hfin : Module.finrank K (S.comap P.subtype) = Module.finrank K S :=
    (Submodule.comapSubtypeEquivOfLe hSP).finrank_eq
  rw [hfin] at hrank
  simpa [P, add_comm] using hrank.symm

lemma finrank_restriction_order_eq
    (S : Submodule K V) (R : Submodule K W)
    (P' : Submodule K (V ⧸ S)) (Q' : Submodule K R) :
    Module.finrank K (P'.comap S.mkQ) +
        (Module.finrank K W - Module.finrank K (Q'.map R.subtype)) =
      (Module.finrank K S + (Module.finrank K W - Module.finrank K R)) +
        (Module.finrank K P' + (Module.finrank K R - Module.finrank K Q')) := by
  have hS := finrank_comap_mkQ S P'
  have hQ := Submodule.finrank_map_subtype_eq R Q'
  have hRle := Submodule.finrank_le R
  have hQ'le := Submodule.finrank_le Q'
  rw [hS, hQ]
  omega

/-- Restrictions compose: if `g` is `(d + dim S + codim R, ε)`-restriction global, then its
restriction `g_{(S,R)→T}` is `(d, ε)`-restriction global. A restriction of
`restrictFunction S R T g` is identified, through quotient and subtype linear equivalences, with a
restriction of `g`, and the identification preserves the normalized squared norm. -/
theorem restrictFunction_restriction_global
    (S : Submodule K V) (R : Submodule K W) (d : ℕ) {ε : ℝ}
    (T : V →ₗ[K] W) (g : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem
      (d + (Module.finrank K S + (Module.finrank K W - Module.finrank K R))) ε g) :
    IsRestrictionGlobalSem d ε (restrictFunction S R T g) := by
  intro P' Q' T' hsize
  let P : Submodule K V := P'.comap S.mkQ
  let Q : Submodule K W := Q'.map R.subtype
  have horder := finrank_restriction_order_eq S R P' Q'
  have hbase : l2NormSq (restrictFunction P Q
      (R.subtype.comp (T'.comp S.mkQ) + T) g) ≤ ε := by
    apply hglobal P Q (R.subtype.comp (T'.comp S.mkQ) + T)
    rw [show Module.finrank K P = Module.finrank K (P'.comap S.mkQ) by rfl,
      show Module.finrank K Q = Module.finrank K (Q'.map R.subtype) by rfl]
    rw [horder]
    omega
  have hSP : S ≤ P := by
    intro x hx
    change S.mkQ x ∈ P'
    have hz : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    rw [hz]
    exact P'.zero_mem
  have hmap : P.map S.mkQ = P' := by
    dsimp [P]
    exact Submodule.map_comap_eq_of_surjective S.mkQ_surjective P'
  let eV := compositionQuotientEquiv S P hSP
  let eQ := mapSubtypeLinearEquiv R Q'
  let eA : (((V ⧸ S) ⧸ (P.map S.mkQ)) →ₗ[K] Q') ≃ₗ[K]
      ((V ⧸ P) →ₗ[K] Q) := LinearEquiv.arrowCongr eV eQ
  have hcoord : l2NormSq (restrictFunction (P.map S.mkQ) Q' T'
      (restrictFunction S R T g)) =
      l2NormSq (restrictFunction P Q
        (R.subtype.comp (T'.comp S.mkQ) + T) g) := by
    have hfun : restrictFunction (P.map S.mkQ) Q' T'
        (restrictFunction S R T g) =
        (fun A' => restrictFunction P Q
          (R.subtype.comp (T'.comp S.mkQ) + T) g (eA A')) := by
      funext A'
      change g ((R.subtype.comp
          (((Q'.subtype.comp A').comp (P.map S.mkQ).mkQ + T').comp S.mkQ)) + T) =
        g ((Q.subtype.comp ((eA A').comp P.mkQ)) +
          (R.subtype.comp (T'.comp S.mkQ) + T))
      congr 1
      ext x
      have he : eV.symm (P.mkQ x) =
          (P.map S.mkQ).mkQ (S.mkQ x) := by
        apply eV.injective
        simp only [LinearEquiv.apply_symm_apply]
        exact Submodule.quotientQuotientEquivQuotientAux_mk_mk S P hSP x
      have hA' : A' (eV.symm.toLinearMap (P.mkQ x)) =
          A' ((P.map S.mkQ).mkQ (S.mkQ x)) := by
        change A' (eV.symm (P.mkQ x)) =
          A' ((P.map S.mkQ).mkQ (S.mkQ x))
        exact congrArg A' he
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      have hcore :
          (Q.subtype ((eA A') (P.mkQ x)) : W) =
            (R.subtype (Q'.subtype
              (A' ((P.map S.mkQ).mkQ (S.mkQ x))) : R) : W) := by
        dsimp [eA]
        change ((mapSubtypeLinearEquiv R Q')
            (A' (eV.symm.toLinearMap (P.mkQ x))) : W) =
          (R.subtype (Q'.subtype
            (A' ((P.map S.mkQ).mkQ (S.mkQ x))) : R) : W)
        rw [hA']
        rfl
      rw [hcore]
      abel
    rw [hfun]
    exact l2NormSq_linearEquiv_comp eA.toEquiv
      (restrictFunction P Q
        (R.subtype.comp (T'.comp S.mkQ) + T) g)
  calc
    l2NormSq (restrictFunction P' Q' T'
        (restrictFunction S R T g)) =
        l2NormSq (restrictFunction (P.map S.mkQ) Q' T'
          (restrictFunction S R T g)) := by rw [hmap]
    _ = l2NormSq (restrictFunction P Q
        (R.subtype.comp (T'.comp S.mkQ) + T) g) := hcoord
    _ ≤ ε := hbase

lemma l2NormSq_four_term_le {α : Type*} [Fintype α] [Nonempty α]
    (f₀ f₁ f₂ f₃ : α → ℂ) :
    l2NormSq (fun x => f₀ x + f₁ x + f₂ x + f₃ x) ≤
      4 * (l2NormSq f₀ + l2NormSq f₁ + l2NormSq f₂ + l2NormSq f₃) := by
  classical
  unfold l2NormSq
  have hp (x : α) : ‖f₀ x + f₁ x + f₂ x + f₃ x‖ ^ 2 ≤
      4 * (‖f₀ x‖ ^ 2 + ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2 + ‖f₃ x‖ ^ 2) := by
    have hn : ‖f₀ x + f₁ x + f₂ x + f₃ x‖ ≤
        ‖f₀ x‖ + ‖f₁ x‖ + ‖f₂ x‖ + ‖f₃ x‖ := by
      calc
        ‖f₀ x + f₁ x + f₂ x + f₃ x‖ ≤
            ‖f₀ x + f₁ x + f₂ x‖ + ‖f₃ x‖ :=
          norm_add_le (f₀ x + f₁ x + f₂ x) (f₃ x)
        _ ≤ (‖f₀ x + f₁ x‖ + ‖f₂ x‖) + ‖f₃ x‖ :=
          add_le_add_left (norm_add_le (f₀ x + f₁ x) (f₂ x)) _
        _ ≤ (‖f₀ x‖ + ‖f₁ x‖ + ‖f₂ x‖) + ‖f₃ x‖ := by
          gcongr
          exact norm_add_le (f₀ x) (f₁ x)
    have hsq := (sq_le_sq₀ (norm_nonneg (f₀ x + f₁ x + f₂ x + f₃ x))
      (by positivity)).2 hn
    nlinarith [sq_nonneg (‖f₀ x‖ - ‖f₁ x‖),
      sq_nonneg (‖f₀ x‖ - ‖f₂ x‖), sq_nonneg (‖f₀ x‖ - ‖f₃ x‖),
      sq_nonneg (‖f₁ x‖ - ‖f₂ x‖), sq_nonneg (‖f₁ x‖ - ‖f₃ x‖),
      sq_nonneg (‖f₂ x‖ - ‖f₃ x‖)]
  have hs : (∑ x : α, ‖f₀ x + f₁ x + f₂ x + f₃ x‖ ^ 2) ≤
      ∑ x : α, 4 * (‖f₀ x‖ ^ 2 + ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2 + ‖f₃ x‖ ^ 2) :=
    Finset.sum_le_sum (fun x hx => hp x)
  calc
    (∑ x, ‖f₀ x + f₁ x + f₂ x + f₃ x‖ ^ 2) /
        (Fintype.card α : ℝ) ≤
      (∑ x, 4 * (‖f₀ x‖ ^ 2 + ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2 + ‖f₃ x‖ ^ 2)) /
        (Fintype.card α : ℝ) := by
      exact div_le_div_of_nonneg_right hs (by positivity)
    _ = 4 * ((∑ x, ‖f₀ x‖ ^ 2) / (Fintype.card α : ℝ) +
        (∑ x, ‖f₁ x‖ ^ 2) / (Fintype.card α : ℝ) +
        (∑ x, ‖f₂ x‖ ^ 2) / (Fintype.card α : ℝ) +
        (∑ x, ‖f₃ x‖ ^ 2) / (Fintype.card α : ℝ)) := by
      simp only [mul_add, Finset.sum_add_distrib]
      field_simp
      simp only [mul_add]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * (l2NormSq f₀ + l2NormSq f₁ + l2NormSq f₂ + l2NormSq f₃) := by rfl

lemma polynomialLaplacianW_restriction_sq_le
    {φ : Module.Dual K W} (hφ : φ ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hsize : Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d + 1) :
    l2NormSq (restrictFunction P Q T (polynomialLaplacianW φ d f)) ≤
      4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
  classical
  letI : Nonempty ((V ⧸ P) →ₗ[K] Q) := ⟨0⟩
  let E : ((V →ₗ[K] W) → ℂ) → ((V →ₗ[K] W) → ℂ) :=
    fun g => dualHyperplaneAverage φ g
  have hE : IsRestrictionGlobalSem (d + 1) ε (E f) := by
    intro P' Q' T' hs
    exact dualHyperplaneAverage_restriction_global hφ d f hglobal P' Q' T' hs
  have hE2 : IsRestrictionGlobalSem (d + 1) ε (E (E f)) := by
    intro P' Q' T' hs
    exact dualHyperplaneAverage_restriction_global hφ d (E f) hE P' Q' T' hs
  have hpoly : restrictFunction P Q T (polynomialLaplacianW φ d f) =
      (fun A' => restrictFunction P Q T f A' +
        (-(Nat.card K : ℂ) ^ (d + 1)) * restrictFunction P Q T (E f) A' +
        (-(Nat.card K : ℂ) ^ d) * restrictFunction P Q T (E f) A' +
        (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A') := by
    funext A'
    simp [restrictFunction, polynomialLaplacianW, E, sub_eq_add_neg,
      add_mul]
    ring
  rw [hpoly]
  have hfour := l2NormSq_four_term_le
    (restrictFunction P Q T f)
    (fun A' => (-(Nat.card K : ℂ) ^ (d + 1)) *
      restrictFunction P Q T (E f) A')
    (fun A' => (-(Nat.card K : ℂ) ^ d) *
      restrictFunction P Q T (E f) A')
    (fun A' => (Nat.card K : ℂ) ^ (2 * d + 1) *
      restrictFunction P Q T (E (E f)) A')
  have hf := hglobal P Q T hsize
  have hEf := hE P Q T hsize
  have hE2f := hE2 P Q T hsize
  calc
    l2NormSq (fun A' => restrictFunction P Q T f A' +
        (-(Nat.card K : ℂ) ^ (d + 1)) * restrictFunction P Q T (E f) A' +
        (-(Nat.card K : ℂ) ^ d) * restrictFunction P Q T (E f) A' +
        (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A') ≤
      4 * (l2NormSq (restrictFunction P Q T f) +
        l2NormSq (fun A' => (-(Nat.card K : ℂ) ^ (d + 1)) *
          restrictFunction P Q T (E f) A') +
        l2NormSq (fun A' => (-(Nat.card K : ℂ) ^ d) *
          restrictFunction P Q T (E f) A') +
        l2NormSq (fun A' => (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A')) := hfour
    _ = 4 * (l2NormSq (restrictFunction P Q T f) +
        ((Nat.card K : ℝ) ^ (2 * (d + 1)) *
          l2NormSq (restrictFunction P Q T (E f))) +
        ((Nat.card K : ℝ) ^ (2 * d) *
          l2NormSq (restrictFunction P Q T (E f))) +
        ((Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
          l2NormSq (restrictFunction P Q T (E (E f))))) := by
      rw [l2NormSq_const_mul, l2NormSq_const_mul, l2NormSq_const_mul]
      simp only [norm_neg, norm_natCast, norm_pow]
      congr 1 <;> ring
    _ ≤ 4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
      have hq2 : (2 : ℝ) ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card]
        have hc : 1 < Fintype.card K := Fintype.one_lt_card
        exact_mod_cast (show 2 ≤ Fintype.card K by omega)
      have hq1 : (1 : ℝ) ≤ Nat.card K := le_trans (by norm_num) hq2
      have heps : 0 ≤ ε := by
        apply le_trans (show 0 ≤ l2NormSq (restrictFunction P Q T f) by
          unfold l2NormSq
          positivity) hf
      have hqpow : (4 : ℝ) ≤ (Nat.card K : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((Nat.card K : ℝ) - 2)]
      have h1 : (1 : ℝ) ≤ (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        one_le_pow₀ hq1
      have h2 : (Nat.card K : ℝ) ^ (2 * (d + 1)) ≤
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        pow_le_pow_right₀ hq1 (by omega)
      have h3 : (Nat.card K : ℝ) ^ (2 * d) ≤
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        pow_le_pow_right₀ hq1 (by omega)
      have hsum : (1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
          (Nat.card K : ℝ) ^ (2 * d) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) ≤
          4 * (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := by
        nlinarith
      have hscalar : (1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
          (Nat.card K : ℝ) ^ (2 * d) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) ≤
          (Nat.card K : ℝ) ^ (4 * (d + 1)) := by
        calc
          _ ≤ 4 * (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := hsum
          _ ≤ (Nat.card K : ℝ) ^ 2 *
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := by
            gcongr
          _ = (Nat.card K : ℝ) ^ (4 * (d + 1)) := by
            rw [← pow_add]
            congr 1
            omega
      have hS : l2NormSq (restrictFunction P Q T f) +
          (Nat.card K : ℝ) ^ (2 * (d + 1)) *
            l2NormSq (restrictFunction P Q T (E f)) +
          (Nat.card K : ℝ) ^ (2 * d) *
            l2NormSq (restrictFunction P Q T (E f)) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
            l2NormSq (restrictFunction P Q T (E (E f))) ≤
          (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
        calc
          _ ≤ ε + (Nat.card K : ℝ) ^ (2 * (d + 1)) * ε +
              (Nat.card K : ℝ) ^ (2 * d) * ε +
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) * ε := by
            gcongr
          _ = ((1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
              (Nat.card K : ℝ) ^ (2 * d) +
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1))) * ε := by ring
          _ ≤ (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
            gcongr
      calc
        4 * (l2NormSq (restrictFunction P Q T f) +
            (Nat.card K : ℝ) ^ (2 * (d + 1)) *
              l2NormSq (restrictFunction P Q T (E f)) +
            (Nat.card K : ℝ) ^ (2 * d) *
              l2NormSq (restrictFunction P Q T (E f)) +
            (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
              l2NormSq (restrictFunction P Q T (E (E f)))) ≤
          4 * ((Nat.card K : ℝ) ^ (4 * (d + 1)) * ε) :=
            mul_le_mul_of_nonneg_left hS (by norm_num)
        _ = 4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by ring

lemma polynomialLaplacianV_restriction_sq_le
    {v : V} (hv : v ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hsize : Module.finrank K P + (Module.finrank K W - Module.finrank K Q) ≤ d + 1) :
    l2NormSq (restrictFunction P Q T (polynomialLaplacianV v d f)) ≤
      4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
  classical
  letI : Nonempty ((V ⧸ P) →ₗ[K] Q) := ⟨0⟩
  let E : ((V →ₗ[K] W) → ℂ) → ((V →ₗ[K] W) → ℂ) :=
    fun g => hyperplaneAverage (v := v) g
  have hE : IsRestrictionGlobalSem (d + 1) ε (E f) := by
    intro P' Q' T' hs
    exact hyperplaneAverage_restriction_global hv d f hglobal P' Q' T' hs
  have hE2 : IsRestrictionGlobalSem (d + 1) ε (E (E f)) := by
    intro P' Q' T' hs
    exact hyperplaneAverage_restriction_global hv d (E f) hE P' Q' T' hs
  have hpoly : restrictFunction P Q T (polynomialLaplacianV v d f) =
      (fun A' => restrictFunction P Q T f A' +
        (-(Nat.card K : ℂ) ^ (d + 1)) * restrictFunction P Q T (E f) A' +
        (-(Nat.card K : ℂ) ^ d) * restrictFunction P Q T (E f) A' +
        (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A') := by
    funext A'
    simp [restrictFunction, polynomialLaplacianV, E, sub_eq_add_neg,
      mul_add, add_mul]
    ring
  rw [hpoly]
  have hfour := l2NormSq_four_term_le
    (restrictFunction P Q T f)
    (fun A' => (-(Nat.card K : ℂ) ^ (d + 1)) *
      restrictFunction P Q T (E f) A')
    (fun A' => (-(Nat.card K : ℂ) ^ d) *
      restrictFunction P Q T (E f) A')
    (fun A' => (Nat.card K : ℂ) ^ (2 * d + 1) *
      restrictFunction P Q T (E (E f)) A')
  have hf := hglobal P Q T hsize
  have hEf := hE P Q T hsize
  have hE2f := hE2 P Q T hsize
  calc
    l2NormSq (fun A' => restrictFunction P Q T f A' +
        (-(Nat.card K : ℂ) ^ (d + 1)) * restrictFunction P Q T (E f) A' +
        (-(Nat.card K : ℂ) ^ d) * restrictFunction P Q T (E f) A' +
        (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A') ≤
      4 * (l2NormSq (restrictFunction P Q T f) +
        l2NormSq (fun A' => (-(Nat.card K : ℂ) ^ (d + 1)) *
          restrictFunction P Q T (E f) A') +
        l2NormSq (fun A' => (-(Nat.card K : ℂ) ^ d) *
          restrictFunction P Q T (E f) A') +
        l2NormSq (fun A' => (Nat.card K : ℂ) ^ (2 * d + 1) *
          restrictFunction P Q T (E (E f)) A')) := hfour
    _ = 4 * (l2NormSq (restrictFunction P Q T f) +
        ((Nat.card K : ℝ) ^ (2 * (d + 1)) *
          l2NormSq (restrictFunction P Q T (E f))) +
        ((Nat.card K : ℝ) ^ (2 * d) *
          l2NormSq (restrictFunction P Q T (E f))) +
        ((Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
          l2NormSq (restrictFunction P Q T (E (E f))))) := by
      rw [l2NormSq_const_mul, l2NormSq_const_mul, l2NormSq_const_mul]
      simp only [norm_neg, norm_natCast, norm_pow]
      congr 1 <;> ring
    _ ≤ 4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
      have hq2 : (2 : ℝ) ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card]
        have hc : 1 < Fintype.card K := Fintype.one_lt_card
        exact_mod_cast (show 2 ≤ Fintype.card K by omega)
      have hq1 : (1 : ℝ) ≤ Nat.card K := le_trans (by norm_num) hq2
      have heps : 0 ≤ ε := by
        apply le_trans (show 0 ≤ l2NormSq (restrictFunction P Q T f) by
          unfold l2NormSq
          positivity) hf
      have hqpow : (4 : ℝ) ≤ (Nat.card K : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((Nat.card K : ℝ) - 2)]
      have h1 : (1 : ℝ) ≤ (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        one_le_pow₀ hq1
      have h2 : (Nat.card K : ℝ) ^ (2 * (d + 1)) ≤
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        pow_le_pow_right₀ hq1 (by omega)
      have h3 : (Nat.card K : ℝ) ^ (2 * d) ≤
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) :=
        pow_le_pow_right₀ hq1 (by omega)
      have hsum : (1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
          (Nat.card K : ℝ) ^ (2 * d) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) ≤
          4 * (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := by
        nlinarith
      have hscalar : (1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
          (Nat.card K : ℝ) ^ (2 * d) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) ≤
          (Nat.card K : ℝ) ^ (4 * (d + 1)) := by
        calc
          _ ≤ 4 * (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := hsum
          _ ≤ (Nat.card K : ℝ) ^ 2 *
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) := by
            gcongr
          _ = (Nat.card K : ℝ) ^ (4 * (d + 1)) := by
            rw [← pow_add]
            congr 1
            omega
      have hS : l2NormSq (restrictFunction P Q T f) +
          (Nat.card K : ℝ) ^ (2 * (d + 1)) *
            l2NormSq (restrictFunction P Q T (E f)) +
          (Nat.card K : ℝ) ^ (2 * d) *
            l2NormSq (restrictFunction P Q T (E f)) +
          (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
            l2NormSq (restrictFunction P Q T (E (E f))) ≤
          (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
        calc
          _ ≤ ε + (Nat.card K : ℝ) ^ (2 * (d + 1)) * ε +
              (Nat.card K : ℝ) ^ (2 * d) * ε +
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) * ε := by
            gcongr
          _ = ((1 : ℝ) + (Nat.card K : ℝ) ^ (2 * (d + 1)) +
              (Nat.card K : ℝ) ^ (2 * d) +
              (Nat.card K : ℝ) ^ (2 * (2 * d + 1))) * ε := by ring
          _ ≤ (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by
            gcongr
      calc
        4 * (l2NormSq (restrictFunction P Q T f) +
            (Nat.card K : ℝ) ^ (2 * (d + 1)) *
              l2NormSq (restrictFunction P Q T (E f)) +
            (Nat.card K : ℝ) ^ (2 * d) *
              l2NormSq (restrictFunction P Q T (E f)) +
            (Nat.card K : ℝ) ^ (2 * (2 * d + 1)) *
              l2NormSq (restrictFunction P Q T (E (E f)))) ≤
          4 * ((Nat.card K : ℝ) ^ (4 * (d + 1)) * ε) :=
            mul_le_mul_of_nonneg_left hS (by norm_num)
        _ = 4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε := by ring

/-- **EKL Lemma 7.6** for a line `span {v}`: if `f` is `(d + 1, ε)`-restriction global, then the
restriction of `𝓣_{d+1,v} f` to `(span {v}, W) → T` is `(d, 4 q^{4(d+1)} ε)`-restriction global. -/
theorem polynomialLaplacianV_order_one_global
    {v : V} (hv : v ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ) (T : V →ₗ[K] W)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f) :
    IsRestrictionGlobalSem d
      (4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε)
      (restrictFunction (Submodule.span K ({v} : Set V))
        (⊤ : Submodule K W) T (polynomialLaplacianV v d f)) := by
  have hpoly : IsRestrictionGlobalSem
      (d + (Module.finrank K (Submodule.span K ({v} : Set V)) +
        (Module.finrank K W - Module.finrank K (⊤ : Submodule K W))))
      (4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε)
      (polynomialLaplacianV v d f) := by
    intro P Q T hs
    apply polynomialLaplacianV_restriction_sq_le hv d f hglobal P Q T
    simpa [finrank_span_singleton hv, finrank_top] using hs
  exact restrictFunction_restriction_global
    (Submodule.span K ({v} : Set V)) (⊤ : Submodule K W) d T
    (polynomialLaplacianV v d f) hpoly

/-- **EKL Lemma 7.6** for a hyperplane `ker φ`: if `f` is `(d + 1, ε)`-restriction global, then the
restriction of `𝓣_{d+1,ker φ} f` to `(0, ker φ) → T` is `(d, 4 q^{4(d+1)} ε)`-restriction
global. -/
theorem polynomialLaplacianW_order_one_global
    {φ : Module.Dual K W} (hφ : φ ≠ 0) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ) (T : V →ₗ[K] W)
    (hglobal : IsRestrictionGlobalSem (d + 1) ε f) :
    IsRestrictionGlobalSem d
      (4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε)
      (restrictFunction (⊥ : Submodule K V) (LinearMap.ker φ) T
        (polynomialLaplacianW φ d f)) := by
  have hker : Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K W :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  have hcodim : Module.finrank K W - Module.finrank K (LinearMap.ker φ) = 1 := by
    omega
  have hpoly : IsRestrictionGlobalSem
      (d + (Module.finrank K (⊥ : Submodule K V) +
        (Module.finrank K W - Module.finrank K (LinearMap.ker φ))))
      (4 * (Nat.card K : ℝ) ^ (4 * (d + 1)) * ε)
      (polynomialLaplacianW φ d f) := by
    intro P Q T hs
    apply polynomialLaplacianW_restriction_sq_le hφ d f hglobal P Q T
    simpa [finrank_bot, hcodim] using hs
  exact restrictFunction_restriction_global
    (⊥ : Submodule K V) (LinearMap.ker φ) d T
    (polynomialLaplacianW φ d f) hpoly

theorem semanticLevel_l2NormSq_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (r : ℕ)
    (g : (V →ₗ[K] W) → ℂ) :
    l2NormSq (semanticLevel ψ hψ r g) ≤ l2NormSq g := by
  rw [semantic_parseval ψ hψ (semanticLevel ψ hψ r g),
    semantic_parseval ψ hψ g]
  apply Finset.sum_le_sum
  intro X hX
  rw [semanticCoeff_semanticLevel]
  by_cases h : Module.finrank K (LinearMap.range X) = r <;> simp [h]

theorem hybridDerivative_order_zero_eq_restrict
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (T : V →ₗ[K] W) :
    hybridDerivative ψ hψ (⊥ : Submodule K V) (⊤ : Submodule K W) T f =
      restrictFunction (⊥ : Submodule K V) (⊤ : Submodule K W) T f := by
  rw [hybridDerivative_eq_restrict_hybridLaplacian]
  have he : hybridLaplacian ψ hψ (⊥ : Submodule K V) (⊤ : Submodule K W) f = f := by
    let b := traceCharBasis (K := K) (V := V) (W := W) ψ hψ
    have hh := b.sum_repr f
    funext A
    have ha := congrFun hh A
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    simpa [hybridLaplacian, derivativeRetained, semanticCoeff, b,
      traceCharBasis_apply] using ha
  rw [he]

theorem restrictFunction_bot_top_l2NormSq_eq
    (g : (V →ₗ[K] W) → ℂ) (T : V →ₗ[K] W) :
    l2NormSq (restrictFunction (⊥ : Submodule K V) (⊤ : Submodule K W) T g) =
      l2NormSq g := by
  let eV := Submodule.quotEquivOfEqBot (⊥ : Submodule K V) rfl
  let eW := Submodule.topEquiv (R := K) (M := W)
  let eA : ((V ⧸ (⊥ : Submodule K V)) →ₗ[K] (⊤ : Submodule K W)) ≃ₗ[K]
      (V →ₗ[K] W) := LinearEquiv.arrowCongr eV eW
  have hfun : restrictFunction (⊥ : Submodule K V) (⊤ : Submodule K W) T g =
      (fun A' => g (eA A' + T)) := by
    funext A'
    dsimp [restrictFunction, eA, eV, eW]
    congr 1
  rw [hfun]
  calc
    l2NormSq (fun A' => g (eA A' + T)) =
        l2NormSq (fun A' => (fun A => g (A + T)) (eA A')) := by rfl
    _ = l2NormSq (fun A => g (A + T)) :=
      l2NormSq_linearEquiv_comp eA.toEquiv (fun A => g (A + T))
    _ = l2NormSq g := by
      rw [show (fun A => g (A + T)) = (fun A => g A) ∘ Equiv.addRight T by rfl]
      exact l2NormSq_linearEquiv_comp (Equiv.addRight T) g

/-- The case `V₁ = 0`, `W₁ = W` of `influences_measure_globalness`, with the sharper bound `ε`:
`‖D_{(0,W)→T} f^{=d}‖₂² ≤ ε`. -/
theorem influences_measure_globalness_order_zero
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem d ε f) (T : V →ₗ[K] W) :
    l2NormSq (hybridDerivative ψ hψ (⊥ : Submodule K V) (⊤ : Submodule K W)
      T (semanticLevel ψ hψ d f)) ≤ ε := by
  rw [hybridDerivative_order_zero_eq_restrict]
  rw [restrictFunction_bot_top_l2NormSq_eq]
  have hbound := hglobal ⊥ ⊤ 0 (by simp)
  rw [restrictFunction_bot_top_l2NormSq_eq] at hbound
  exact (semanticLevel_l2NormSq_le ψ hψ d f).trans hbound

/-- **EKL Proposition 7.5**: if `f` is `(d, ε)`-restriction global, then for all `V₁ ≤ V`, `W₁ ≤ W`
with `dim V₁ + codim W₁ ≤ d` and all `T`, `‖D_{(V₁,W₁)→T} f^{=d}‖₂² ≤ q^{10d²} ε`. -/
theorem influences_measure_globalness
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (d : ℕ) {ε : ℝ}
    (f : (V →ₗ[K] W) → ℂ)
    (hglobal : IsRestrictionGlobalSem d ε f)
    (P : Submodule K V) (Q : Submodule K W) (T : V →ₗ[K] W)
    (hsize : Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) ≤ d) :
    l2NormSq (hybridDerivative ψ hψ P Q T
      (semanticLevel ψ hψ d f)) ≤
      (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
  induction d using Nat.strong_induction_on generalizing V W ε with
  | ind d ih =>
    by_cases hord : Module.finrank K P +
      (Module.finrank K W - Module.finrank K Q) = 0
    · have hPdim : Module.finrank K P = 0 := by omega
      have hcodim : Module.finrank K W - Module.finrank K Q = 0 := by omega
      have hP : P = ⊥ := Submodule.finrank_eq_zero.mp hPdim
      have hQdim : Module.finrank K Q = Module.finrank K W := by
        apply le_antisymm
        · exact Submodule.finrank_le Q
        · exact Nat.sub_eq_zero_iff_le.mp hcodim
      have hQ : Q = ⊤ := Submodule.eq_top_of_finrank_eq hQdim
      subst P
      subst Q
      rw [hybridDerivative_order_zero_eq_restrict]
      rw [restrictFunction_bot_top_l2NormSq_eq]
      have hzero := influences_measure_globalness_order_zero ψ hψ d f hglobal T
      rw [hybridDerivative_order_zero_eq_restrict,
        restrictFunction_bot_top_l2NormSq_eq] at hzero
      have hbound := hglobal ⊥ ⊤ T (by simp)
      rw [restrictFunction_bot_top_l2NormSq_eq] at hbound
      have heps : 0 ≤ ε := (show 0 ≤ l2NormSq f by unfold l2NormSq; positivity).trans hbound
      have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
          (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
      have hpow : (1 : ℝ) ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) := one_le_pow₀ hq1
      calc
        l2NormSq (semanticLevel ψ hψ d f) ≤ ε := hzero
        _ ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
          calc
            ε ≤ 1 * ε := by rw [one_mul]
            _ ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by gcongr
    · have hdpos : 0 < d := by
        by_contra hd
        have : d = 0 := Nat.eq_zero_of_not_pos hd
        subst d
        exact hord (by omega)
      by_cases hP : P = ⊥
      · by_cases hQ : Q = ⊤
        · have hz : Module.finrank K P +
              (Module.finrank K W - Module.finrank K Q) = 0 := by
            rw [hP, hQ]
            simp
          exact (hord hz).elim
        · have hQlt : Q < (⊤ : Submodule K W) :=
            lt_of_le_of_ne le_top hQ
          obtain ⟨φ, hφ, hQker⟩ :=
            Submodule.exists_le_ker_of_lt_top Q hQlt
          let R : Submodule K W := LinearMap.ker φ
          let P' : Submodule K (V ⧸ (⊥ : Submodule K V)) :=
            P.map (⊥ : Submodule K V).mkQ
          let Q' : Submodule K R := Q.comap R.subtype
          have hQ' : Q'.map R.subtype = Q := by
            dsimp [Q', R]
            rw [Submodule.map_comap_subtype]
            simpa [inf_comm] using
              (inf_eq_left.mpr (show Q ≤ LinearMap.ker φ from hQker))
          have hPcomap : P'.comap (⊥ : Submodule K V).mkQ = P := by
            dsimp [P']
            rw [Submodule.comap_map_mkQ]
            exact sup_eq_right.mpr bot_le
          have hPdim : Module.finrank K P =
              Module.finrank K (⊥ : Submodule K V) + Module.finrank K P' := by
            have hh := finrank_comap_mkQ (⊥ : Submodule K V) P'
            rw [hPcomap] at hh
            exact hh
          have hQdim : Module.finrank K Q' = Module.finrank K Q := by
            have hh := Submodule.finrank_map_subtype_eq R Q'
            rw [hQ'] at hh
            exact hh.symm
          have hRdim : Module.finrank K R + 1 = Module.finrank K W := by
            dsimp [R]
            exact Module.Dual.finrank_ker_add_one_of_ne_zero hφ
          have horder : Module.finrank K P' +
              (Module.finrank K R - Module.finrank K Q') ≤ d - 1 := by
            have hs := hsize
            have hbot : Module.finrank K (⊥ : Submodule K V) = 0 := by simp
            have hP'zero : Module.finrank K P' = 0 := by
              have hh := hPdim
              rw [hP, hbot] at hh
              omega
            rw [hP, hbot, zero_add, ← hQdim, ← hRdim] at hs
            rw [hP'zero]
            omega
          let g : ((V ⧸ (⊥ : Submodule K V)) →ₗ[K] R) → ℂ :=
            restrictFunction (⊥ : Submodule K V) R T
              (polynomialLaplacianW φ (d - 1) f)
          have hg : IsRestrictionGlobalSem (d - 1)
              (4 * (Nat.card K : ℝ) ^ (4 * d) * ε) g := by
            have hh := polynomialLaplacianW_order_one_global hφ (d - 1) f T
              (ε := ε) (by simpa [Nat.sub_add_cancel hdpos] using hglobal)
            simpa [g, R, Nat.sub_add_cancel hdpos] using hh
          have hIH := ih (d - 1) (by omega) g hg P' Q' 0 horder
          have hlevel := polynomialLaplacianW_restriction_level_shift ψ hψ φ hφ R
            rfl (d - 1) T f
          rw [Nat.sub_add_cancel hdpos] at hlevel
          have hcomp := hybridDerivative_composition ψ hψ
            (⊥ : Submodule K V) P Q R bot_le hQker T 0
            (semanticLevel ψ hψ d f)
          rw [hlevel] at hcomp
          have hcomp' : compositionTransportFunction
              (⊥ : Submodule K V) P Q R bot_le hQker
              (hybridDerivative ψ hψ P' Q' 0
                (semanticLevel ψ hψ (d - 1) g)) =
              hybridDerivative ψ hψ P Q T
                (semanticLevel ψ hψ d f) := by
            simpa [compositionLiftTranslation, g, R, P', Q'] using hcomp
          rw [← hcomp', compositionTransportFunction_l2NormSq]
          have heps : 0 ≤ ε := by
            have hb := hglobal ⊥ ⊤ 0 (by simp)
            rw [restrictFunction_bot_top_l2NormSq_eq] at hb
            exact (show 0 ≤ l2NormSq f by unfold l2NormSq; positivity).trans hb
          have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
              (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
          have hpow : (1 : ℝ) ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) :=
            one_le_pow₀ hq1
          have hscalar : (Nat.card K : ℝ) ^ (10 * (d - 1) ^ 2) *
              (4 * (Nat.card K : ℝ) ^ (4 * d) * ε) ≤
              (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
            have hq2 : (4 : ℝ) ≤ (Nat.card K : ℝ) ^ 2 := by
              have : (2 : ℝ) ≤ (Nat.card K : ℝ) := by
                exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card K)
              nlinarith
            calc
              _ = (4 * (Nat.card K : ℝ) ^
                  (10 * (d - 1) ^ 2 + 4 * d)) * ε := by ring_nf
              _ ≤ ((Nat.card K : ℝ) ^ 2 * (Nat.card K : ℝ) ^
                  (10 * (d - 1) ^ 2 + 4 * d)) * ε := by gcongr
              _ = (Nat.card K : ℝ) ^
                  (10 * (d - 1) ^ 2 + 4 * d + 2) * ε := by
                rw [← pow_add]
                ring
              _ ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
                  (Nat.ne_of_gt hdpos)
                simp only [Nat.succ_sub_one]
                gcongr
                nlinarith
          exact hIH.trans hscalar
      · obtain ⟨v, hvP, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
        let U : Submodule K V := Submodule.span K ({v} : Set V)
        have hU : U ≤ P := by
          exact Submodule.span_le.2 (by simpa [U] using hvP)
        let P' : Submodule K (V ⧸ U) := P.map U.mkQ
        let Q' : Submodule K (⊤ : Submodule K W) :=
          Q.comap (⊤ : Submodule K W).subtype
        have hQ' : Q'.map (⊤ : Submodule K W).subtype = Q := by
          dsimp [Q']
          rw [Submodule.map_comap_subtype]
          simpa [inf_comm] using
            (inf_eq_left.mpr (show Q ≤ (⊤ : Submodule K W) from le_top))
        have hPcomap : P'.comap U.mkQ = P := by
          dsimp [P']
          rw [Submodule.comap_map_mkQ]
          exact sup_eq_right.mpr hU
        have hPdim : Module.finrank K P = Module.finrank K U +
            Module.finrank K P' := by
          have hh := finrank_comap_mkQ U P'
          rw [hPcomap] at hh
          exact hh
        have hQdim : Module.finrank K Q' = Module.finrank K Q := by
          have hh := Submodule.finrank_map_subtype_eq (⊤ : Submodule K W) Q'
          rw [hQ'] at hh
          exact hh.symm
        have horder : Module.finrank K P' +
            (Module.finrank K (⊤ : Submodule K W) - Module.finrank K Q') ≤ d - 1 := by
          have hs := hsize
          rw [hPdim, finrank_span_singleton hv] at hs
          rw [hQdim]
          simp only [finrank_top]
          omega
        let g : ((V ⧸ U) →ₗ[K] (⊤ : Submodule K W)) → ℂ :=
          restrictFunction U (⊤ : Submodule K W) T
            (polynomialLaplacianV v (d - 1) f)
        have hg : IsRestrictionGlobalSem (d - 1)
            (4 * (Nat.card K : ℝ) ^ (4 * d) * ε) g := by
          have hh := polynomialLaplacianV_order_one_global hv (d - 1) f T
            (ε := ε) (by simpa [Nat.sub_add_cancel hdpos] using hglobal)
          simpa [g, U, Nat.sub_add_cancel hdpos] using hh
        have hIH := ih (d - 1) (by omega) g hg P' Q' 0 horder
        have hlevel := polynomialLaplacianV_restriction_level_shift ψ hψ hv
          (d - 1) T f
        rw [Nat.sub_add_cancel hdpos] at hlevel
        have hcomp := hybridDerivative_composition ψ hψ U P Q
          (⊤ : Submodule K W) hU le_top T 0 (semanticLevel ψ hψ d f)
        rw [hlevel] at hcomp
        have hcomp' : compositionTransportFunction U P Q
            (⊤ : Submodule K W) hU le_top
            (hybridDerivative ψ hψ P' Q' 0 (semanticLevel ψ hψ (d - 1) g)) =
            hybridDerivative ψ hψ P Q T (semanticLevel ψ hψ d f) := by
          simpa [compositionLiftTranslation, g, U, P', Q'] using hcomp
        rw [← hcomp', compositionTransportFunction_l2NormSq]
        have heps : 0 ≤ ε := by
          have hb := hglobal ⊥ ⊤ 0 (by simp)
          rw [restrictFunction_bot_top_l2NormSq_eq] at hb
          exact (show 0 ≤ l2NormSq f by unfold l2NormSq; positivity).trans hb
        have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
            (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
        have hpow : (1 : ℝ) ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) := one_le_pow₀ hq1
        have hscalar : (Nat.card K : ℝ) ^ (10 * (d - 1) ^ 2) *
            (4 * (Nat.card K : ℝ) ^ (4 * d) * ε) ≤
            (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
          have hq2 : (4 : ℝ) ≤ (Nat.card K : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (Nat.card K : ℝ) := by
              exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card K)
            nlinarith
          calc
            _ = (4 * (Nat.card K : ℝ) ^
                (10 * (d - 1) ^ 2 + 4 * d)) * ε := by
              ring_nf
            _ ≤ ((Nat.card K : ℝ) ^ 2 * (Nat.card K : ℝ) ^
                (10 * (d - 1) ^ 2 + 4 * d)) * ε := by
              gcongr
            _ = (Nat.card K : ℝ) ^
                (10 * (d - 1) ^ 2 + 4 * d + 2) * ε := by
              rw [← pow_add]
              ring
            _ ≤ (Nat.card K : ℝ) ^ (10 * d ^ 2) * ε := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
                (Nat.ne_of_gt hdpos)
              simp only [Nat.succ_sub_one]
              gcongr
              nlinarith
        exact hIH.trans hscalar

end Grassmann.EKL
