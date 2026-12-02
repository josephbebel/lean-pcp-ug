import Grassmann.EKL.Switching.Aggregate
import Grassmann.EKL.Switching.Scalar
import Grassmann.EKL.Derivative.XFibre

/-!
# The aggregate bound after switching the derivatives

After the switching proposition of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL), the terms of the inductive step are fourth moments
`𝔼_T ‖D_Y D_{R, S, T} f‖₂⁴` of an `X`-derivative applied to a hybrid derivative
(`nativeSwitchingMass`). This file collects these terms over all `(R, S)`, all source triples and
all ranks `k`, and bounds the total by `2 q^{100 d²} q^{-28 d} ∑_{R, S} 𝔼_T ‖D_{R, S, T} f‖₂⁴` for
`f` of degree at most `d` (`switching_native_full_aggregate_le`).

The rank filter `rank Y = k` is kept while applying the incidence count, so that the sum over
`k` can use the rank-weighted `X`-derivative estimate.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance nativeAggregateFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance nativeAggregateFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance nativeAggregateFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance nativeAggregateFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance nativeAggregateFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance nativeAggregateFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun P : Submodule K W => (P : Set W)) SetLike.coe_injective
local instance nativeAggregateFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance nativeAggregateFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance nativeAggregateFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance nativeAggregateFiniteSubmodule (P : Submodule K W) : Finite P :=
  Finite.of_injective (fun x : P => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance nativeAggregateFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance nativeAggregateFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _

local instance nativeAggregateFintypeSource (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) : Fintype (switchingSourceIndex R S i j k) := by
  dsimp [switchingSourceIndex]
  infer_instance

/-- The fourth moment `𝔼_T ‖D_Y D_{R, S, T} f‖₂⁴` over shifts `T : V →ₗ[K] W` of the
`Y`-derivative of the hybrid derivative of `f` along `(R, S)`. -/
def nativeSwitchingMass
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ)
    (R : Submodule K V) (S : Submodule K W)
    (Y : S →ₗ[K] (V ⧸ R)) : ℝ :=
  (∑ T : V →ₗ[K] W,
    (l2NormSq (xDerivative ψ hψ Y 0
      (hybridDerivative ψ hψ R S T f))) ^ 2) /
      (Fintype.card (V →ₗ[K] W) : ℝ)

lemma nativeSwitchingMass_nonneg
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ)
    (R : Submodule K V) (S : Submodule K W)
    (Y : S →ₗ[K] (V ⧸ R)) :
    0 ≤ nativeSwitchingMass ψ hψ f R S Y := by
  unfold nativeSwitchingMass
  apply div_nonneg
  · exact Finset.sum_nonneg (fun T _ => by
      unfold l2NormSq
      positivity)
  · positivity

lemma switchingSourceComposite_rank_eq
    (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) (z : switchingSourceIndex R S i j k) :
    Module.finrank K (LinearMap.range (switchingSourceComposite R S i j k z)) = k := by
  let P : Submodule K V := z.1
  let Q : Submodule K W := z.2.1
  let X : Q →ₗ[K] (V ⧸ P) := z.2.2.1
  let Y : S →ₗ[K] (V ⧸ R) := switchingSourceComposite R S i j k z
  have hP : P ≤ R := z.1.2.1
  have hQ : S ≤ Q := z.2.1.2.1
  let Z : switchingFibreX R S Y P Q hP hQ k :=
    ⟨X, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, rfl⟩
  have h := switchingFibreX_rank_eq R S Y P Q hP hQ k Z
  have hx : Module.finrank K (LinearMap.range X) = k := z.2.2.2.1
  simpa [Y, X, P, Q] using h.trans hx

/-- The sum of `nativeSwitchingMass f R S Y` over the frequencies `Y : S →ₗ[K] (V ⧸ R)` of
rank `k`. -/
def nativeSwitchingRankMass
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ)
    (R : Submodule K V) (S : Submodule K W) (k : ℕ) : ℝ :=
  ∑ Y : S →ₗ[K] (V ⧸ R),
    if Module.finrank K (LinearMap.range Y) = k then
      nativeSwitchingMass ψ hψ f R S Y else 0

lemma nativeSwitchingRankMass_nonneg
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ)
    (R : Submodule K V) (S : Submodule K W) (k : ℕ) :
    0 ≤ nativeSwitchingRankMass ψ hψ f R S k := by
  unfold nativeSwitchingRankMass
  exact Finset.sum_nonneg (fun Y _ => by
    split
    · exact nativeSwitchingMass_nonneg ψ hψ f R S Y
    · positivity)

theorem switching_native_fixed_outer_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ)
    (R : Submodule K V) (S : Submodule K W) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d ∧
              0 < i + j + k ∧ i + j + k ≤ d then
            (Nat.card K : ℝ) ^
                (100 * (d - (i + j + k)) ^ 2 +
                  24 * d * (i + j + k) + 6 * d * k) *
              ∑ z : switchingSourceIndex R S i j k,
                (if Module.finrank K
                    (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                  nativeSwitchingMass ψ hψ f R S
                    (switchingSourceComposite R S i j k z) else 0)
          else 0) ≤
      (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ k ∈ Finset.range (d + 1),
          (Nat.card K : ℝ) ^ (-(8 * d * k : ℤ)) *
            nativeSwitchingRankMass ψ hψ f R S k := by
  classical
  let q : ℝ := Nat.card K
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Nat.card K by
      rw [Nat.card_eq_fintype_card]
      have hp : 0 < Fintype.card K := Fintype.card_pos
      by_contra hn
      have hl : Fintype.card K < 2 := Nat.lt_of_not_ge hn
      have he : Fintype.card K = 1 := by omega
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp he
      exact zero_ne_one (hx 0 |>.trans (hx 1).symm))
  have hqone : 1 ≤ q := by
    exact le_trans (by norm_num) hq
  have hM : ∀ k, 0 ≤ nativeSwitchingRankMass ψ hψ f R S k :=
    fun k => nativeSwitchingRankMass_nonneg ψ hψ f R S k
  let weightedRankMass (k : ℕ) : ℝ :=
    q ^ (-(8 * d * k : ℤ)) * nativeSwitchingRankMass ψ hψ f R S k
  have hweightedM : ∀ k, 0 ≤ weightedRankMass k := by
    intro k
    dsimp [weightedRankMass]
    exact mul_nonneg (by positivity) (hM k)
  have hpoint (i j k : ℕ)
      (hi : i ∈ Finset.range (d + 1))
      (hj : j ∈ Finset.range (d + 1))
      (hk : k ∈ Finset.range (d + 1)) :
      (if Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d ∧
          0 < i + j + k ∧ i + j + k ≤ d then
        q ^ (100 * (d - (i + j + k)) ^ 2 +
          24 * d * (i + j + k) + 6 * d * k) *
          ∑ z : switchingSourceIndex R S i j k,
            (if Module.finrank K
                (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
              nativeSwitchingMass ψ hψ f R S
                (switchingSourceComposite R S i j k z) else 0)
      else 0) ≤
      (if 0 < i + j + k ∧ i + j + k ≤ d then
        q ^ (100 * (d - (i + j + k)) ^ 2 +
          27 * d * (i + j + k) + 6 * d * k + 8 * d * k) *
          weightedRankMass k
      else 0) := by
    by_cases hout : Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d
    · by_cases hs : 0 < i + j + k ∧ i + j + k ≤ d
      · rw [if_pos ⟨hout, hs.1, hs.2⟩, if_pos hs]
        have hagg := switching_aggregate_weighted_sum_le R S i j k d
          hout
          (fun Y => if Module.finrank K (LinearMap.range Y) = k then
            nativeSwitchingMass ψ hψ f R S Y else 0) (by
              intro Y
              split
              · exact nativeSwitchingMass_nonneg ψ hψ f R S Y
              · positivity)
        have hagg' :
            (∑ z : switchingSourceIndex R S i j k,
              (if Module.finrank K
                  (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                nativeSwitchingMass ψ hψ f R S
                  (switchingSourceComposite R S i j k z) else 0)) ≤
              q ^ (3 * d * (i + j + k)) *
                nativeSwitchingRankMass ψ hψ f R S k := by
          simpa [nativeSwitchingRankMass, q] using hagg
        have hagg'' := mul_le_mul_of_nonneg_left hagg'
          (by positivity : 0 ≤ q ^
            (100 * (d - (i + j + k)) ^ 2 +
              24 * d * (i + j + k) + 6 * d * k))
        calc
          q ^ (100 * (d - (i + j + k)) ^ 2 +
              24 * d * (i + j + k) + 6 * d * k) *
              ∑ z : switchingSourceIndex R S i j k,
                (if Module.finrank K
                    (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                  nativeSwitchingMass ψ hψ f R S
                    (switchingSourceComposite R S i j k z) else 0) ≤
            q ^ (100 * (d - (i + j + k)) ^ 2 +
              24 * d * (i + j + k) + 6 * d * k) *
              (q ^ (3 * d * (i + j + k)) *
                nativeSwitchingRankMass ψ hψ f R S k) := hagg''
          _ = q ^ (100 * (d - (i + j + k)) ^ 2 +
              27 * d * (i + j + k) + 6 * d * k) *
              nativeSwitchingRankMass ψ hψ f R S k := by
            calc
              _ = (q ^ (100 * (d - (i + j + k)) ^ 2 +
                    24 * d * (i + j + k) + 6 * d * k) *
                    q ^ (3 * d * (i + j + k))) *
                    nativeSwitchingRankMass ψ hψ f R S k := by ring
              _ = q ^ (100 * (d - (i + j + k)) ^ 2 +
                    24 * d * (i + j + k) + 6 * d * k +
                    3 * d * (i + j + k)) *
                    nativeSwitchingRankMass ψ hψ f R S k := by
                rw [← pow_add]
              _ = _ := by congr 1 <;> ring
          _ = q ^ (100 * (d - (i + j + k)) ^ 2 +
              27 * d * (i + j + k) + 6 * d * k + 8 * d * k) *
              weightedRankMass k := by
            dsimp [weightedRankMass]
            have hqne : q ≠ 0 := by positivity
            have hw : q ^ (-(8 * d * k : ℤ)) =
                (q ^ (8 * d * k : ℕ))⁻¹ := by
              rw [zpow_neg]
              congr 1
            rw [hw, pow_add]
            field_simp
            conv_rhs =>
              rw [pow_add, pow_add]
            ring
      · have hnot : ¬ ((Module.finrank K R +
              (Module.finrank K W - Module.finrank K S) + k ≤ d) ∧
              (0 < i + j + k ∧ i + j + k ≤ d)) := by
          intro h
          exact hs h.2
        rw [if_neg hnot, if_neg hs]
    · by_cases hpos : 0 < i + j + k ∧ i + j + k ≤ d
      · have hnot : ¬ ((Module.finrank K R +
              (Module.finrank K W - Module.finrank K S) + k ≤ d) ∧
              (0 < i + j + k ∧ i + j + k ≤ d)) := by
          intro h
          exact hout h.1
        rw [if_neg hnot, if_pos hpos]
        exact mul_nonneg (by positivity) (hweightedM k)
      · have hnot : ¬ ((Module.finrank K R +
              (Module.finrank K W - Module.finrank K S) + k ≤ d) ∧
              (0 < i + j + k ∧ i + j + k ≤ d)) := by
          intro h
          exact hout h.1
        rw [if_neg hnot, if_neg hpos]
  have hscalar := switching_scalar_residual_le q d hq
    (fun k => weightedRankMass k) hweightedM
  dsimp [q] at hpoint hscalar ⊢
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            if 0 < i + j + k ∧ i + j + k ≤ d then
              (Nat.card K : ℝ) ^
                  (100 * (d - (i + j + k)) ^ 2 +
                    27 * d * (i + j + k) + 6 * d * k + 8 * d * k) *
                weightedRankMass k
            else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpoint i j k hi hj hk
    _ ≤ _ := by simpa [weightedRankMass, q] using hscalar

/-- For `f` of degree at most `d`, the rank-weighted sum
`∑_k q^{-8dk} nativeSwitchingRankMass f R S k` is at most `2 𝔼_T ‖D_{R, S, T} f‖₂⁴`.
Coefficients above degree `d` vanish by the nested cutoff, so the rank guard can be removed
before applying the weighted `X`-derivative estimate. -/
theorem switching_native_weighted_mass_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (R : Submodule K V) (S : Submodule K W)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    ∑ k ∈ Finset.range (d + 1),
        (Nat.card K : ℝ) ^ (-(8 * d * k : ℤ)) *
          nativeSwitchingRankMass ψ hψ f R S k ≤
      2 * ((∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
        (Fintype.card (V →ₗ[K] W) : ℝ)) := by
  classical
  let q : ℝ := Nat.card K
  have hcut (T : V →ₗ[K] W) (Z : S →ₗ[K] (V ⧸ R))
      (hsize : d < Module.finrank K (LinearMap.range Z) +
        (Module.finrank K R + (Module.finrank K W - Module.finrank K S))) :
      semanticCoeff ψ hψ (hybridDerivative ψ hψ R S T f) Z = 0 := by
    let n := Module.finrank K (LinearMap.range Z)
    let s := Module.finrank K R + (Module.finrank K W - Module.finrank K S)
    have hlevel : semanticLevel ψ hψ (n + s) f = 0 := by
      funext A
      unfold semanticLevel
      apply Finset.sum_eq_zero
      intro Y hY'
      have hy := (Finset.mem_filter.mp hY').2
      rw [hdeg Y]
      · simp
      · omega
    have hhyb : hybridDerivative ψ hψ R S T
        (semanticLevel ψ hψ (n + s) f) =
        semanticLevel ψ hψ n (hybridDerivative ψ hψ R S T f) := by
      exact hybridDerivative_degree_shift ψ hψ f R S T n
    have hzero : semanticLevel ψ hψ n
        (hybridDerivative ψ hψ R S T f) = 0 := by
      calc
        semanticLevel ψ hψ n (hybridDerivative ψ hψ R S T f) =
            hybridDerivative ψ hψ R S T
              (semanticLevel ψ hψ (n + s) f) := hhyb.symm
        _ = hybridDerivative ψ hψ R S T 0 := by rw [hlevel]
        _ = 0 := by
          funext A
          simp [hybridDerivative, semanticCoeff]
    have hc := congrArg (fun g => semanticCoeff ψ hψ g Z) hzero
    rw [semanticCoeff_semanticLevel] at hc
    simpa [n, semanticCoeff] using hc
  have hzero (Y : S →ₗ[K] (V ⧸ R))
      (hY : d < Module.finrank K (LinearMap.range Y)) :
      nativeSwitchingMass ψ hψ f R S Y = 0 := by
    unfold nativeSwitchingMass
    rw [div_eq_zero_iff]
    left
    apply Finset.sum_eq_zero
    intro T hT
    have hx : xDerivative ψ hψ Y 0
        (hybridDerivative ψ hψ R S T f) = 0 := by
      funext A
      unfold xDerivative
      simp only [Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro Z hZ
      have hmap : MapLE Y Z := (Finset.mem_filter.mp hZ).2
      have hlin := linearAlgebraic2_rank Y Z hmap
      have hzr : d < Module.finrank K (LinearMap.range Z) := by
        omega
      simp [hcut T Z (by omega)]
    rw [hx]
    simp [l2NormSq]
  have hflat :
      ∑ k ∈ Finset.range (d + 1),
          q ^ (-(8 * d * k : ℤ)) *
            nativeSwitchingRankMass ψ hψ f R S k =
        ∑ Y : S →ₗ[K] (V ⧸ R),
          if Module.finrank K (LinearMap.range Y) ≤ d then
            q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
              nativeSwitchingMass ψ hψ f R S Y else 0 := by
    unfold nativeSwitchingRankMass
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro Y
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (d + 1))
      (Module.finrank K (LinearMap.range Y))]
    simp
  have hremove :
      (∑ Y : S →ₗ[K] (V ⧸ R),
        if Module.finrank K (LinearMap.range Y) ≤ d then
          q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
            nativeSwitchingMass ψ hψ f R S Y else 0) =
      ∑ Y : S →ₗ[K] (V ⧸ R),
        q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
          nativeSwitchingMass ψ hψ f R S Y := by
    apply Fintype.sum_congr
    intro Y
    by_cases hY : Module.finrank K (LinearMap.range Y) ≤ d
    · simp [hY]
    · rw [if_neg hY, hzero Y (Nat.lt_of_not_ge hY)]
      simp
  have hT (T : V →ₗ[K] W) :
      ∑ Y : S →ₗ[K] (V ⧸ R),
          q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
            (l2NormSq (xDerivative ψ hψ Y 0
              (hybridDerivative ψ hψ R S T f))) ^ 2 ≤
        2 * (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2 := by
    have hcut' : ∀ Z : S →ₗ[K] (V ⧸ R),
        d < Module.finrank K (LinearMap.range Z) →
          semanticCoeff ψ hψ (hybridDerivative ψ hψ R S T f) Z = 0 := by
      intro Z hZ
      exact hcut T Z (by omega)
    simpa [q] using xDerivative_weighted_fourth_moment_le
      ψ hψ (hybridDerivative ψ hψ R S T f) d hcut'
  rw [hflat, hremove]
  calc
    ∑ Y : S →ₗ[K] (V ⧸ R),
        q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
          nativeSwitchingMass ψ hψ f R S Y =
      (1 / (Fintype.card (V →ₗ[K] W) : ℝ)) *
        ∑ T : V →ₗ[K] W, ∑ Y : S →ₗ[K] (V ⧸ R),
          q ^ (-(8 * d * Module.finrank K (LinearMap.range Y) : ℤ)) *
            (l2NormSq (xDerivative ψ hψ Y 0
              (hybridDerivative ψ hψ R S T f))) ^ 2 := by
      simp only [nativeSwitchingMass, div_eq_mul_inv, one_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro Y hY
      ring
    _ ≤ (1 / (Fintype.card (V →ₗ[K] W) : ℝ)) *
        ∑ T : V →ₗ[K] W,
          2 * (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (fun T _ => hT T)
      · positivity
    _ = 2 * ((∑ T : V →ₗ[K] W,
        (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
        (Fintype.card (V →ₗ[K] W) : ℝ)) := by
      simp only [div_eq_mul_inv, one_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      ring

/-- The sum over all `(R, S)` of the bound `switching_native_fixed_outer_le`: the reindexed
terms are at most `q^{100 d²} q^{-28 d} ∑_{R, S} ∑_k q^{-8 d k} nativeSwitchingRankMass f R S k`. -/
theorem switching_native_aggregate_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ) :
    ∑ R : Submodule K V, ∑ S : Submodule K W,
      ∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            (if Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d ∧
                0 < i + j + k ∧ i + j + k ≤ d then
              (Nat.card K : ℝ) ^
                  (100 * (d - (i + j + k)) ^ 2 +
                    24 * d * (i + j + k) + 6 * d * k) *
                ∑ z : switchingSourceIndex R S i j k,
                  (if Module.finrank K
                      (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                    nativeSwitchingMass ψ hψ f R S
                      (switchingSourceComposite R S i j k z) else 0)
            else 0) ≤
      (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          ∑ k ∈ Finset.range (d + 1),
            (Nat.card K : ℝ) ^ (-(8 * d * k : ℤ)) *
              nativeSwitchingRankMass ψ hψ f R S k := by
  classical
  have hfixed (R : Submodule K V) (S : Submodule K W) :=
    switching_native_fixed_outer_le ψ hψ f R S d
  calc
    _ ≤ ∑ R : Submodule K V, ∑ S : Submodule K W,
        (Nat.card K : ℝ) ^ (100 * d ^ 2) *
        (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
          ∑ k ∈ Finset.range (d + 1),
            (Nat.card K : ℝ) ^ (-(8 * d * k : ℤ)) *
              nativeSwitchingRankMass ψ hψ f R S k := by
      apply Finset.sum_le_sum
      intro R hR
      apply Finset.sum_le_sum
      intro S hS
      exact hfixed R S
    _ = _ := by
      simp only [Finset.mul_sum]

/-- The aggregate bound after switching: for `f` of degree at most `d`, the reindexed terms
over all `(R, S)`, source triples and ranks are at most
`2 q^{100 d²} q^{-28 d} ∑_{R, S} 𝔼_T ‖D_{R, S, T} f‖₂⁴`. -/
theorem switching_native_full_aggregate_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    ∑ R : Submodule K V, ∑ S : Submodule K W,
      ∑ k ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            (if Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d ∧
                0 < i + j + k ∧ i + j + k ≤ d then
              (Nat.card K : ℝ) ^
                  (100 * (d - (i + j + k)) ^ 2 +
                    24 * d * (i + j + k) + 6 * d * k) *
                ∑ z : switchingSourceIndex R S i j k,
                  (if Module.finrank K
                      (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                    nativeSwitchingMass ψ hψ f R S
                      (switchingSourceComposite R S i j k z) else 0)
            else 0) ≤
      2 * (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          ((∑ T : V →ₗ[K] W,
            (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
  classical
  have hagg := switching_native_aggregate_le ψ hψ f d
  calc
    _ ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          ∑ k ∈ Finset.range (d + 1),
            (Nat.card K : ℝ) ^ (-(8 * d * k : ℤ)) *
              nativeSwitchingRankMass ψ hψ f R S k := hagg
    _ ≤ (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          2 * ((∑ T : V →ₗ[K] W,
            (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro R hR
        apply Finset.sum_le_sum
        intro S hS
        exact switching_native_weighted_mass_le ψ hψ f d R S hdeg
      · positivity
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R hR
      apply Finset.sum_congr rfl
      intro S hS
      ring

end Grassmann.EKL
