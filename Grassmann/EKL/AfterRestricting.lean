import Grassmann.EKL.CompositionBounds
import Grassmann.EKL.F1.DegreeReductionBound

/-!
# The fourth-moment inequality after restricting

This file proves the fourth-moment inequality of the lemma "after restricting" of
Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of linear maps* (EKL)
(`after_restricting_fourth_moment_bound`): for `f` of degree at most `d`, `‖f²‖₂² / 162` is at most
`q^{6d²} ‖f‖₂⁴` plus a weighted sum, over all triples `(V₂, W₂, X)` of positive total order, of
translation-averaged fourth moments of `X`-derivatives of hybrid derivatives. The proof averages
`bounds_on_composition` over the shift and reindexes the finite sums: a triple `(V₂, W₂, X)`
determines the outer subspaces `V₁`, `W₁` as the preimage of `range X` and the image of `ker X`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance afterRestrictingFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance afterRestrictingFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance afterRestrictingFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance afterRestrictingFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance afterRestrictingFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance afterRestrictingFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance afterRestrictingFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance afterRestrictingFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance afterRestrictingFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _
local instance afterRestrictingFintypeComposition (P : Submodule K V) (H : Submodule K W) :
    Fintype (compositionBoundsIndex P H) := by
  dsimp [compositionBoundsIndex]
  infer_instance

theorem composition_recovered_conditions
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (X : W₂ →ₗ[K] (V ⧸ V₂)) :
    V₂ ≤ (LinearMap.range X).comap V₂.mkQ ∧
      (LinearMap.ker X).map W₂.subtype ≤ W₂ ∧
      LinearMap.range X =
        ((LinearMap.range X).comap V₂.mkQ).map V₂.mkQ ∧
      LinearMap.ker X =
        ((LinearMap.ker X).map W₂.subtype).comap W₂.subtype := by
  have hV : V₂ ≤ (LinearMap.range X).comap V₂.mkQ := by
    intro v hv
    change V₂.mkQ v ∈ LinearMap.range X
    have hz : V₂.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V₂).mpr hv
    rw [hz]
    exact ⟨0, by simp⟩
  have hW : (LinearMap.ker X).map W₂.subtype ≤ W₂ := by
    intro w hw
    rcases Submodule.mem_map.mp hw with ⟨w', hw', rfl⟩
    exact w'.property
  have hR : LinearMap.range X =
      ((LinearMap.range X).comap V₂.mkQ).map V₂.mkQ := by
    exact (Submodule.map_comap_eq_of_surjective V₂.mkQ_surjective
      (LinearMap.range X)).symm
  have hN : LinearMap.ker X =
      ((LinearMap.ker X).map W₂.subtype).comap W₂.subtype := by
    rw [Submodule.comap_map_eq]
    simp
  exact ⟨hV, hW, hR, hN⟩

theorem composition_outer_recovery
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : W₂ →ₗ[K] (V ⧸ V₂))
    (hXr : LinearMap.range X = V₁.map V₂.mkQ)
    (hXk : LinearMap.ker X = W₁.comap W₂.subtype) :
    (LinearMap.range X).comap V₂.mkQ = V₁ ∧
      (LinearMap.ker X).map W₂.subtype = W₁ := by
  constructor
  · rw [hXr, Submodule.comap_map_mkQ]
    exact sup_eq_right.mpr hV
  · rw [hXk, Submodule.map_comap_subtype]
    simpa [inf_comm] using inf_eq_left.mpr hW

theorem composition_outer_rank_relation
    (V₁ V₂ : Submodule K V) (hV : V₂ ≤ V₁)
    (X : V₁ →ₗ[K] (V ⧸ V₂))
    (hX : LinearMap.range X = V₁.map V₂.mkQ) :
    Module.finrank K V₁ = Module.finrank K V₂ +
      Module.finrank K (LinearMap.range X) := by
  let L := V₂.mkQ.comp V₁.subtype
  have hL : LinearMap.range L = LinearMap.range X := by
    rw [hX]
    simp [L, LinearMap.range_comp]
  have hker : LinearMap.ker L = V₂.comap V₁.subtype := by
    simp [L, LinearMap.ker_comp]
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  rw [hL, hker] at hrank
  rw [← hrank]
  rw [← (Submodule.comapSubtypeEquivOfLe hV).finrank_eq]
  ac_rfl

theorem composition_outer_codim_relation
    (W₁ W₂ : Submodule K W) (hW : W₁ ≤ W₂)
    {E : Type*} [AddCommGroup E] [Module K E]
    (X : W₂ →ₗ[K] E)
    (hX : LinearMap.ker X = W₁.comap W₂.subtype) :
    Module.finrank K (W ⧸ W₁) = Module.finrank K (W ⧸ W₂) +
      Module.finrank K (LinearMap.range X) := by
  have hfull₁ := Submodule.finrank_quotient_add_finrank W₁
  have hfull₂ := Submodule.finrank_quotient_add_finrank W₂
  have hrank := LinearMap.finrank_range_add_finrank_ker X
  have hker : Module.finrank K (LinearMap.ker X) = Module.finrank K W₁ := by
    rw [hX]
    exact (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  omega

theorem composition_outer_size_le_twice_inner
    (V₁ V₂ : Submodule K V) (W₁ W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : W₂ →ₗ[K] (V ⧸ V₂))
    (hXr : LinearMap.range X = V₁.map V₂.mkQ)
    (hXk : LinearMap.ker X = W₁.comap W₂.subtype) :
    Module.finrank K V₁ + Module.finrank K (W ⧸ W₁) ≤
      2 * (Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
        Module.finrank K (LinearMap.range X)) := by
  have hv := composition_outer_rank_relation V₁ V₂ hV
    (V₂.mkQ.comp V₁.subtype) (by
      simp [LinearMap.range_comp])
  have hL : LinearMap.range (V₂.mkQ.comp V₁.subtype) = LinearMap.range X := by
    rw [hXr]
    simp [LinearMap.range_comp]
  rw [hL] at hv
  have hw := composition_outer_codim_relation W₁ W₂ hW X hXk
  omega

theorem after_restricting_exponent_le
    (d i j s : ℕ) (hi : i ≤ d) (hj : j ≤ d) (hij : i + j ≤ 2 * s) :
    7 * d * (i + j) + 5 * (i ^ 2 + j ^ 2) ≤ 24 * d * s := by
  have hi2 : i ^ 2 ≤ d * i := by
    simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right i hi
  have hj2 : j ^ 2 ≤ d * j := by
    simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right j hj
  have hsum : 12 * d * (i + j) ≤ 24 * d * s := by
    calc
      12 * d * (i + j) ≤ 12 * d * (2 * s) :=
        Nat.mul_le_mul_left (12 * d) hij
      _ = 24 * d * s := by ring
  nlinarith

/-- The nested index of the composition bound: pairs `(V₁, W₁)` together with an element of
`compositionBoundsIndex V₁ W₁`. -/
def compositionAllIndex : Type _ :=
  Σ V₁ : Submodule K V, Σ W₁ : Submodule K W, compositionBoundsIndex V₁ W₁

/-- The direct index: triples `(V₂, W₂, X)` with `X : W₂ →ₗ[K] V ⧸ V₂` arbitrary. -/
def compositionTripleIndex : Type _ :=
  Σ V₂ : Submodule K V, Σ W₂ : Submodule K W,
    (W₂ →ₗ[K] (V ⧸ V₂))

local instance afterRestrictingFintypeTriple :
    Fintype (compositionTripleIndex (K := K) (V := V) (W := W)) := by
  dsimp [compositionTripleIndex]
  infer_instance

/-- Forget the outer subspaces of a nested index, keeping the triple `(V₂, W₂, X)`. -/
def compositionAllToTriple : compositionAllIndex (K := K) (V := V) (W := W) →
    compositionTripleIndex (K := K) (V := V) (W := W) := fun p =>
  ⟨p.2.2.1.1, p.2.2.2.1.1, p.2.2.2.2.1⟩

/-- Reconstruct the nested index from a triple `(V₂, W₂, X)`, with outer subspaces
`V₁ = π⁻¹(range X)` and `W₁ = ker X` viewed in `W`. -/
def compositionTripleToAll : compositionTripleIndex (K := K) (V := V) (W := W) →
    compositionAllIndex (K := K) (V := V) (W := W) := fun p =>
  let V₂ := p.1
  let W₂ := p.2.1
  let X := p.2.2
  let V₁ := (LinearMap.range X).comap V₂.mkQ
  let W₁ := (LinearMap.ker X).map W₂.subtype
  ⟨V₁, W₁, ⟨⟨V₂, by
      intro v hv
      change V₂.mkQ v ∈ LinearMap.range X
      have hz : V₂.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V₂).mpr hv
      rw [hz]
      exact ⟨0, by simp⟩⟩, ⟨W₂, by
      intro w hw
      rcases Submodule.mem_map.mp hw with ⟨w', hw', rfl⟩
      exact w'.property⟩, ⟨X, by
      exact (Submodule.map_comap_eq_of_surjective V₂.mkQ_surjective
        (LinearMap.range X)).symm, by
      rw [Submodule.comap_map_eq]
      simp⟩⟩⟩

theorem compositionAllToTriple_injective :
    Function.Injective
      (compositionAllToTriple (K := K) (V := V) (W := W)) := by
  intro p q hpq
  rcases p with ⟨A, B, ⟨⟨P, hPA⟩, ⟨Q, hBQ⟩, ⟨X, hXR, hXK⟩⟩⟩
  rcases q with ⟨A', B', ⟨⟨P', hPA'⟩, ⟨Q', hBQ'⟩, ⟨X', hXR', hXK'⟩⟩⟩
  change (Sigma.mk P (Sigma.mk Q X) : compositionTripleIndex) =
    Sigma.mk P' (Sigma.mk Q' X') at hpq
  have hP := congrArg Sigma.fst hpq
  dsimp at hP
  subst P'
  have hsecond := (Sigma.mk.inj hpq).2
  have hsecond' :
      (Sigma.mk Q X : Σ Q : Submodule K W, Q →ₗ[K] (V ⧸ P)) =
        Sigma.mk Q' X' := eq_of_heq hsecond
  have hQ := congrArg Sigma.fst hsecond'
  dsimp at hQ
  subst Q'
  have hX : X = X' := eq_of_heq (Sigma.mk.inj hsecond').2
  subst X'
  have hA : A = A' := by
    have h := congrArg (Submodule.comap P.mkQ) (hXR.symm.trans hXR')
    simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hPA,
      sup_eq_right.mpr hPA'] using h
  have hB : B = B' := by
    have h := congrArg (Submodule.map Q.subtype) (hXK.symm.trans hXK')
    simpa only [Submodule.map_comap_subtype, inf_eq_right.mpr hBQ,
      inf_eq_right.mpr hBQ'] using h
  subst A'
  subst B'
  rfl

theorem compositionAllToTriple_surjective :
    Function.Surjective
      (compositionAllToTriple (K := K) (V := V) (W := W)) := by
  intro p
  refine ⟨compositionTripleToAll p, ?_⟩
  rfl

/-- The finite-sum reindexing used in the proof: the nested and direct indices are in
bijection. -/
def compositionAllEquivTriple :
    compositionAllIndex (K := K) (V := V) (W := W) ≃
      compositionTripleIndex (K := K) (V := V) (W := W) :=
  Equiv.ofBijective compositionAllToTriple
    ⟨compositionAllToTriple_injective, compositionAllToTriple_surjective⟩

/-- Averaging the squared norm of the restriction `restrictFunction P Q T g` over all shifts `T`
gives the squared norm of `g`; this turns the fixed-`T` composition estimate into an
expectation over `T`. -/
theorem restrict_l2NormSq_average
    (P : Submodule K V) (Q : Submodule K W)
    (g : (V →ₗ[K] W) → ℂ) :
    (∑ T : V →ₗ[K] W,
      l2NormSq (restrictFunction P Q T g)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) = l2NormSq g := by
  classical
  let φ : (V →ₗ[K] W) → ℝ := fun A => ‖g A‖ ^ 2
  have hterm (T : V →ₗ[K] W) :
      l2NormSq (restrictFunction P Q T g) =
        (∑ A' : (V ⧸ P) →ₗ[K] Q,
          φ (Q.subtype.comp (A'.comp P.mkQ) + T)) /
          (Fintype.card ((V ⧸ P) →ₗ[K] Q) : ℝ) := by
    unfold l2NormSq φ
    rfl
  simp_rw [hterm]
  simp_rw [← Finset.sum_div]
  rw [translation_sum_normSq]
  unfold l2NormSq
  dsimp [φ]
  have hq : (Fintype.card ((V ⧸ P) →ₗ[K] Q) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hfull : (Fintype.card (V →ₗ[K] W) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The fixed-shift composition estimate `bounds_on_composition_native`, averaged over the shift:
the first inequality in the proof of the lemma "after restricting". -/
theorem bounds_on_composition_average
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (i j : ℕ) (hV : Module.finrank K V₁ = i)
    (hW : Module.finrank K (W ⧸ W₁) = j)
    (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun A =>
      laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A *
        laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f) A) ≤
      (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              (∑ T : V →ₗ[K] W,
                l2NormSq (fun A => xDerivative ψ hψ X.1 0
                  (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
                  xDerivative ψ hψ X.1 0
                    (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A)) /
                (Fintype.card (V →ₗ[K] W) : ℝ) := by
  classical
  let G : (V →ₗ[K] W) → ℂ :=
    laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)
  have hrestrict (T : V →ₗ[K] W) :
      restrictFunction V₁ W₁ T (fun A => G A * G A) =
        (fun B => restrictFunction V₁ W₁ T G B *
          restrictFunction V₁ W₁ T G B) := by
    funext B
    rfl
  rw [← restrict_l2NormSq_average V₁ W₁ (fun A => G A * G A)]
  simp_rw [hrestrict]
  let u : (V →ₗ[K] W) → ℝ := fun T =>
    ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
      ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
        ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
          LinearMap.range X = V₁.map V₂.1.mkQ ∧
          LinearMap.ker X = W₁.comap W₂.1.subtype},
          l2NormSq (fun A => xDerivative ψ hψ X.1 0
            (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
            xDerivative ψ hψ X.1 0
              (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A)
  have hsum :
      ∑ T : V →ₗ[K] W,
          l2NormSq (fun B => restrictFunction V₁ W₁ T G B *
            restrictFunction V₁ W₁ T G B) ≤
        (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) * ∑ T, u T := by
    calc
      ∑ T : V →ₗ[K] W,
          l2NormSq (fun B => restrictFunction V₁ W₁ T G B *
            restrictFunction V₁ W₁ T G B) =
          ∑ T : V →ₗ[K] W,
            l2NormSq (fun B => restrictFunction V₁ W₁ T
              (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B *
              restrictFunction V₁ W₁ T
                (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B) := by
        rfl
      _ ≤ ∑ T : V →ₗ[K] W,
          (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
            ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
              ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
                ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
                  LinearMap.range X = V₁.map V₂.1.mkQ ∧
                  LinearMap.ker X = W₁.comap W₂.1.subtype},
                  l2NormSq (fun A => xDerivative ψ hψ X.1 0
                    (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
                    xDerivative ψ hψ X.1 0
                      (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A) := by
        exact Finset.sum_le_sum
          (fun T (_ : T ∈ (Finset.univ : Finset (V →ₗ[K] W))) =>
            bounds_on_composition_native ψ hψ V₁ W₁ i j hV hW T f)
      _ = (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) * ∑ T, u T := by
        dsimp [u]
        rw [← Finset.mul_sum]
  have hcard : (Fintype.card (V →ₗ[K] W) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hreorder :
      ∑ T : V →ₗ[K] W, u T =
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              ∑ T : V →ₗ[K] W,
                l2NormSq (fun A => xDerivative ψ hψ X.1 0
                  (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
                  xDerivative ψ hψ X.1 0
                    (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A) := by
    dsimp [u]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro V₂ hV₂
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro W₂ hW₂
    rw [Finset.sum_comm]
  calc
    (∑ T : V →ₗ[K] W,
        l2NormSq (fun B => restrictFunction V₁ W₁ T G B *
          restrictFunction V₁ W₁ T G B)) /
        (Fintype.card (V →ₗ[K] W) : ℝ) ≤
      ((Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) * ∑ T, u T) /
        (Fintype.card (V →ₗ[K] W) : ℝ) := by
      exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              (∑ T : V →ₗ[K] W,
                l2NormSq (fun A => xDerivative ψ hψ X.1 0
                  (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
                  xDerivative ψ hψ X.1 0
                    (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A)) /
                (Fintype.card (V →ₗ[K] W) : ℝ) := by
      rw [hreorder]
      simp_rw [← Finset.sum_div]
      ring

/-- The lemma "after restricting" of EKL, in its fourth-moment form, obtained by averaging and
reindexing the composition bound. -/
theorem after_restricting_fourth_moment_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    (1 / 162 : ℝ) * l2NormSq (fun A => f A * f A) ≤
      (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
      ∑ V₂ : Submodule K V, ∑ W₂ : Submodule K W,
        ∑ X : W₂ →ₗ[K] (V ⧸ V₂),
          if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
              Module.finrank K (LinearMap.range X) then
            (Nat.card K : ℝ) ^
                (24 * d * (Module.finrank K V₂ +
                  Module.finrank K (W ⧸ W₂) +
                  Module.finrank K (LinearMap.range X))) *
              ((∑ T : V →ₗ[K] W,
                l2NormSq (fun A => xDerivative ψ hψ X 0
                  (hybridDerivative ψ hψ V₂ W₂ T f) A *
                  xDerivative ψ hψ X 0
                    (hybridDerivative ψ hψ V₂ W₂ T f) A)) /
                (Fintype.card (V →ₗ[K] W) : ℝ))
          else 0 := by
  classical
  let q : ℝ := Nat.card K
  have hdeg4 := degree_reduction_fourth_moment_bound ψ hψ f d hdeg
  have hqpos : 0 < q := by
    dsimp [q]
    exact_mod_cast Nat.card_pos
  have hqnonneg : 0 ≤ q := le_of_lt hqpos
  have hqone : 1 ≤ q := by
    dsimp [q]
    have hk : Nat.card K ≠ 0 := (Nat.card_pos : 0 < Nat.card K).ne'
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  let inner (P : Submodule K V) (H : Submodule K W)
      (p : compositionBoundsIndex P H) : ℝ :=
    (∑ T : V →ₗ[K] W,
      l2NormSq (fun A => xDerivative ψ hψ p.2.2.1 0
        (hybridDerivative ψ hψ p.1.1 p.2.1.1 T f) A *
        xDerivative ψ hψ p.2.2.1 0
          (hybridDerivative ψ hψ p.1.1 p.2.1.1 T f) A)) /
      (Fintype.card (V →ₗ[K] W) : ℝ)
  let outerSize (P : Submodule K V) (H : Submodule K W) : ℕ :=
    Module.finrank K P + Module.finrank K (W ⧸ H)
  let tripleSize (P : Submodule K V) (H : Submodule K W)
      (p : compositionBoundsIndex P H) : ℕ :=
    Module.finrank K p.1.1 + Module.finrank K (W ⧸ p.2.1.1) +
      Module.finrank K (LinearMap.range p.2.2.1)
  have hinner_nonneg (P : Submodule K V) (H : Submodule K W)
      (p : compositionBoundsIndex P H) : 0 ≤ inner P H p := by
    dsimp [inner]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro T hT
      unfold l2NormSq
      positivity
    · positivity
  have hPH (P : Submodule K V) (H : Submodule K W)
      (i j : ℕ) (hPi : Module.finrank K P = i)
      (hHj : Module.finrank K (W ⧸ H) = j) :
      l2NormSq (fun A => laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
          laplacianV ψ hψ P (laplacianW ψ hψ H f) A) ≤
        (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
          ∑ p : compositionBoundsIndex P H, inner P H p := by
    simpa [compositionBoundsIndex, inner, Fintype.sum_sigma] using
      (bounds_on_composition_average ψ hψ P H i j hPi hHj f)
  have hreplace :
      (∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then (0 : ℝ) else
            q ^ (7 * d * (i + j)) *
              ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                  Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    Module.finrank K (W ⧸ H) = j),
                  l2NormSq (fun A =>
                    laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                      laplacianV ψ hψ P (laplacianW ψ hψ H f) A)) ≤
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then (0 : ℝ) else
            ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                Module.finrank K P = i),
              ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                  Module.finrank K (W ⧸ H) = j),
                ∑ p : compositionBoundsIndex P H,
                  q ^ (7 * d * outerSize P H +
                    5 * (Module.finrank K P ^ 2 + Module.finrank K (W ⧸ H) ^ 2)) *
                    inner P H p := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : i = 0 ∧ j = 0
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
      have hc := hPH P H i j hP hH
      have hc' := mul_le_mul_of_nonneg_left hc (by positivity :
        0 ≤ q ^ (7 * d * (i + j)))
      change q ^ (7 * d * (i + j)) *
          l2NormSq (fun A =>
            laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
              laplacianV ψ hψ P (laplacianW ψ hψ H f) A) ≤
        q ^ (7 * d * (i + j)) *
          (q ^ (5 * (i^2 + j^2)) * ∑ p : compositionBoundsIndex P H,
            inner P H p) at hc'
      calc
        q ^ (7 * d * (i + j)) *
            l2NormSq (fun A =>
              laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                laplacianV ψ hψ P (laplacianW ψ hψ H f) A) ≤
            q ^ (7 * d * (i + j)) *
              (q ^ (5 * (i^2 + j^2)) *
                ∑ p : compositionBoundsIndex P H, inner P H p) := hc'
        _ = ∑ p : compositionBoundsIndex P H,
              q ^ (7 * d * outerSize P H +
                5 * (Module.finrank K P ^ 2 + Module.finrank K (W ⧸ H) ^ 2)) *
                inner P H p := by
          rw [Finset.mul_sum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          rw [← mul_assoc, ← pow_add]
          simp [outerSize, hP, hH, add_assoc, add_left_comm, add_comm]
  let directTerm (p : compositionTripleIndex (K := K) (V := V) (W := W)) : ℝ :=
    match p with
    | ⟨V₂, ⟨W₂, X⟩⟩ =>
      if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
          Module.finrank K (LinearMap.range X) then
        q ^ (24 * d * (Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
          Module.finrank K (LinearMap.range X))) *
        ((∑ T : V →ₗ[K] W,
          l2NormSq (fun A => xDerivative ψ hψ X 0
            (hybridDerivative ψ hψ V₂ W₂ T f) A *
            xDerivative ψ hψ X 0
              (hybridDerivative ψ hψ V₂ W₂ T f) A)) /
          (Fintype.card (V →ₗ[K] W) : ℝ))
      else 0
  have htarget :
      (∑ V₂ : Submodule K V, ∑ W₂ : Submodule K W,
        ∑ X : W₂ →ₗ[K] (V ⧸ V₂),
          if 0 < Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
              Module.finrank K (LinearMap.range X) then
            q ^ (24 * d * (Module.finrank K V₂ + Module.finrank K (W ⧸ W₂) +
                Module.finrank K (LinearMap.range X))) *
              ((∑ T : V →ₗ[K] W,
                l2NormSq (fun A => xDerivative ψ hψ X 0
                  (hybridDerivative ψ hψ V₂ W₂ T f) A *
                  xDerivative ψ hψ X 0
                    (hybridDerivative ψ hψ V₂ W₂ T f) A)) /
                (Fintype.card (V →ₗ[K] W) : ℝ))
          else 0) =
      ∑ p : compositionTripleIndex (K := K) (V := V) (W := W), directTerm p := by
    symm
    let B := Σ V₂ : Submodule K V, Σ W₂ : Submodule K W,
      (W₂ →ₗ[K] (V ⧸ V₂))
    let e : compositionTripleIndex (K := K) (V := V) (W := W) ≃ B :=
      Equiv.refl _
    calc
      (∑ p : compositionTripleIndex (K := K) (V := V) (W := W), directTerm p) =
          ∑ p : B, directTerm (e.symm p) := by
        exact Fintype.sum_equiv e directTerm (fun p => directTerm (e.symm p))
          (by intro p; rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro V₂ hV₂
        rw [Fintype.sum_sigma]
        rfl
  let sourceIndex : Type _ :=
    Σ i : {i : ℕ // i ∈ Finset.range (d + 1)},
      Σ j : {j : ℕ // j ∈ Finset.range (d + 1)},
        Σ P : {P : Submodule K V // Module.finrank K P = i},
          Σ H : {H : Submodule K W // Module.finrank K (W ⧸ H) = j},
            compositionBoundsIndex (P : Submodule K V) (H : Submodule K W)
  letI : Fintype sourceIndex := by
    dsimp [sourceIndex]
    infer_instance
  let sourceTerm (s : sourceIndex) : ℝ :=
    match s with
    | ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩ =>
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 0
      else q ^ (7 * d * ((i : ℕ) + j) +
          5 * ((i : ℕ) ^ 2 + (j : ℕ) ^ 2)) * inner (P : Submodule K V) (H : Submodule K W) p
  have hsource :
      (∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then (0 : ℝ) else
            ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                Module.finrank K P = i),
              ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                  Module.finrank K (W ⧸ H) = j),
                ∑ p : compositionBoundsIndex P H,
                  q ^ (7 * d * outerSize P H +
                    5 * (Module.finrank K P ^ 2 +
                      Module.finrank K (W ⧸ H) ^ 2)) * inner P H p) =
      ∑ s : sourceIndex, sourceTerm s := by
    dsimp [sourceIndex]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_subtype (Finset.range (d + 1)) (by intro i; rfl)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_sigma]
    rw [Finset.sum_subtype (Finset.range (d + 1)) (by intro j; rfl)]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i.val = 0 ∧ j.val = 0
    · simp [sourceTerm, hij]
    · simp only [if_neg hij, Fintype.sum_sigma]
      rw [Finset.sum_subtype
        (p := fun P : Submodule K V => Module.finrank K P = i.val)
        (Finset.univ.filter (fun P : Submodule K V => Module.finrank K P = i.val))
        (by intro P; simp)]
      apply Finset.sum_congr rfl
      intro P hP
      rw [Finset.sum_subtype
        (p := fun H : Submodule K W => Module.finrank K (W ⧸ H) = j.val)
        (Finset.univ.filter (fun H : Submodule K W =>
          Module.finrank K (W ⧸ H) = j.val)) (by intro H; simp)]
      apply Finset.sum_congr rfl
      intro H hH
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [sourceTerm]
      simp only [if_neg hij]
      simp only [outerSize]
      rw [P.property, H.property]
  let allOfSource (s : sourceIndex) :
      compositionAllIndex (K := K) (V := V) (W := W) :=
    match s with
    | ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩ =>
      ⟨(P : Submodule K V), ⟨(H : Submodule K W), p⟩⟩
  let sourceToTriple (s : sourceIndex) :
      compositionTripleIndex (K := K) (V := V) (W := W) :=
    compositionAllToTriple (allOfSource s)
  have hsource_injective : Function.Injective sourceToTriple := by
    intro s t hst
    rcases s with ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩
    rcases t with ⟨i', ⟨j', ⟨P', ⟨H', p'⟩⟩⟩⟩
    have ha : allOfSource ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩ =
        allOfSource ⟨i', ⟨j', ⟨P', ⟨H', p'⟩⟩⟩⟩ := by
      exact compositionAllToTriple_injective hst
    dsimp [allOfSource] at ha
    have hP : (P : Submodule K V) = P' := congrArg Sigma.fst ha
    have hi : i = i' := by
      apply Subtype.ext
      exact P.property.symm.trans
        ((congrArg (fun R : Submodule K V => Module.finrank K R) hP).trans P'.property)
    cases hi
    have hPP : P = P' := Subtype.ext hP
    cases hPP
    have hrest := (Sigma.mk.inj ha).2
    have hH : (H : Submodule K W) = H' := congrArg Sigma.fst (eq_of_heq hrest)
    have hj : j = j' := by
      apply Subtype.ext
      exact H.property.symm.trans
        ((congrArg (fun R : Submodule K W => Module.finrank K (W ⧸ R)) hH).trans H'.property)
    cases hj
    have hHH : H = H' := Subtype.ext hH
    cases hHH
    have hp : p = p' := by
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq hrest)).2
    subst p'
    rfl
  have hsource_nonneg : ∀ s : sourceIndex, 0 ≤ sourceTerm s := by
    intro s
    rcases s with ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩
    dsimp [sourceTerm]
    split
    · positivity
    · apply mul_nonneg
      · exact pow_nonneg hqnonneg _
      · exact hinner_nonneg (P : Submodule K V) (H : Submodule K W) p
  have hdirect_nonneg : ∀ p : compositionTripleIndex (K := K) (V := V) (W := W),
      0 ≤ directTerm p := by
    intro p
    rcases p with ⟨V₂, ⟨W₂, X⟩⟩
    dsimp [directTerm]
    split
    · apply mul_nonneg
      · positivity
      · apply div_nonneg
        · apply Finset.sum_nonneg
          intro T hT
          unfold l2NormSq
          positivity
        · positivity
    · positivity
  have hpoint (s : sourceIndex) :
      sourceTerm s ≤ directTerm (sourceToTriple s) := by
    rcases s with ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩
    have hi : (i : ℕ) ≤ d := by
      have := Finset.mem_range.mp i.property
      omega
    have hj : (j : ℕ) ≤ d := by
      have := Finset.mem_range.mp j.property
      omega
    have hsize : (i : ℕ) + j ≤ 2 * tripleSize (P : Submodule K V)
        (H : Submodule K W) p := by
      simpa [tripleSize, P.property, H.property] using
        (composition_outer_size_le_twice_inner
          (V₁ := (P : Submodule K V)) (V₂ := p.1.1)
          (W₁ := (H : Submodule K W)) (W₂ := p.2.1.1)
          p.1.2 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    by_cases hij : (i : ℕ) = 0 ∧ (j : ℕ) = 0
    · dsimp [sourceTerm]
      rw [if_pos hij]
      exact hdirect_nonneg (sourceToTriple
        ⟨i, ⟨j, ⟨P, ⟨H, p⟩⟩⟩⟩)
    · have hpos : 0 < tripleSize (P : Submodule K V)
          (H : Submodule K W) p := by
        omega
      have hexp := after_restricting_exponent_le d (i : ℕ) (j : ℕ)
        (tripleSize (P : Submodule K V) (H : Submodule K W) p) hi hj hsize
      dsimp only [sourceTerm]
      rw [if_neg hij]
      change q ^ (7 * d * ((i : ℕ) + j) +
          5 * ((i : ℕ) ^ 2 + (j : ℕ) ^ 2)) * inner (P : Submodule K V) (H : Submodule K W) p ≤
        if 0 < tripleSize (P : Submodule K V) (H : Submodule K W) p then
          q ^ (24 * d * tripleSize (P : Submodule K V) (H : Submodule K W) p) *
            ((∑ T : V →ₗ[K] W,
              l2NormSq (fun A => xDerivative ψ hψ p.2.2.1 0
                (hybridDerivative ψ hψ p.1.1 p.2.1.1 T f) A *
                xDerivative ψ hψ p.2.2.1 0
                  (hybridDerivative ψ hψ p.1.1 p.2.1.1 T f) A)) /
              (Fintype.card (V →ₗ[K] W) : ℝ))
        else 0
      rw [if_pos hpos]
      apply mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hqone hexp)
        (hinner_nonneg (P : Submodule K V) (H : Submodule K W) p)
  have hsum_le :
      (∑ s : sourceIndex, sourceTerm s) ≤
        ∑ p : compositionTripleIndex (K := K) (V := V) (W := W), directTerm p := by
    have h := Finset.sum_le_sum_of_injOn
      (f := sourceTerm) (g := directTerm)
      (s := (Finset.univ : Finset sourceIndex))
      (t := (Finset.univ : Finset (compositionTripleIndex (K := K) (V := V) (W := W))))
      sourceToTriple
      (by
        intro s hs t ht hst
        exact hsource_injective hst)
      (by
        intro p hp
        simp)
      (by
        intro s hs
        exact hpoint s)
      (by
        intro p hp hpm
        exact hdirect_nonneg p)
    simpa using h
  have hreplace' := hreplace
  rw [hsource] at hreplace'
  have hmain :
      l2NormSq (fun A => f A * f A) ≤
        162 * (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
          2 * (∑ p : compositionTripleIndex (K := K) (V := V) (W := W),
            directTerm p) := by
    nlinarith [hdeg4, hreplace', hsum_le]
  have hdirect_sum_nonneg :
      0 ≤ (∑ p : compositionTripleIndex (K := K) (V := V) (W := W),
        directTerm p) := by
    apply Finset.sum_nonneg
    intro p hp
    exact hdirect_nonneg p
  have hscaled :
      (1 / 162 : ℝ) * l2NormSq (fun A => f A * f A) ≤
        (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
          ∑ p : compositionTripleIndex (K := K) (V := V) (W := W),
            directTerm p := by
    nlinarith [hmain, hdirect_sum_nonneg]
  calc
    (1 / 162 : ℝ) * l2NormSq (fun A => f A * f A) ≤
        (Nat.card K : ℝ) ^ (6 * d ^ 2) * (l2NormSq f) ^ 2 +
          ∑ p : compositionTripleIndex (K := K) (V := V) (W := W),
            directTerm p := hscaled
    _ = _ := by
      rw [← htarget]

end Grassmann.EKL
