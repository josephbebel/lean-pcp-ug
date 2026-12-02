import Grassmann.EKL.Derivative.Calculus
import Grassmann.EKL.F2.SubspaceCounting
import Grassmann.EKL.Semantic.Parseval

/-!
# The X-derivative frequency fibre

Counting bounds for the `X`-derivative of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL). For a fixed restricted frequency `Q`, at most
`q^{2 d rank X}` frequencies `Y` of rank at most `d` with `MapLE X Y` restrict to `Q`
(`xDerivative_fibre_factor_card_le`, with `q = |K|`). This gives the bound `xDerivative_l2NormSq_le`
on the squared norm of the `X`-derivative of a degree-`≤ d` function, and the weighted fourth-moment
bound `xDerivative_weighted_fourth_moment_le`: `∑_X q^{-8 d rank X} ‖D_X f‖₂⁴ ≤ 2 ‖f‖₂⁴`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance xDerivativeFibreFiniteHom : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective

local instance xDerivativeFibreFiniteQuot (P : Submodule K W) : Finite (W ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective

theorem xDerivative_linearMap_card (E F : Type*) [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Finite E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [Finite F] :
    Nat.card (E →ₗ[K] F) = Nat.card K ^
      (Module.finrank K E * Module.finrank K F) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]

theorem xDerivative_fibre_kernel_eq
    (X Y Z : W →ₗ[K] V) (hY : MapLE X Y) (hZ : MapLE X Z)
    (hQ : restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) =
      restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X)) :
    LinearMap.ker Y = LinearMap.ker Z := by
  have hone (A B : W →ₗ[K] V) (hA : MapLE X A) (hB : MapLE X B)
      (he : restrictionFrequency A (LinearMap.range X) (LinearMap.ker X) =
        restrictionFrequency B (LinearMap.range X) (LinearMap.ker X)) :
      LinearMap.ker A ≤ LinearMap.ker B := by
    intro w hw
    have haw : A w = 0 := hw
    have hxw : X w = 0 := by
      rw [hA.2 w (by rw [haw]; exact Submodule.zero_mem _), haw]
    have hh := LinearMap.congr_fun he ⟨w, hxw⟩
    change (LinearMap.range X).mkQ (A w) = (LinearMap.range X).mkQ (B w) at hh
    rw [haw, map_zero] at hh
    have hbmem : B w ∈ LinearMap.range X :=
      (Submodule.Quotient.mk_eq_zero _).mp hh.symm
    change B w = 0
    rw [← hB.2 w hbmem, hxw]
  exact le_antisymm (hone Y Z hY hZ hQ) (hone Z Y hZ hY hQ.symm)

theorem xDerivative_fibre_range_eq
    (X Y Z : W →ₗ[K] V) (hY : MapLE X Y) (hZ : MapLE X Z)
    (hQ : restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) =
      restrictionFrequency Z (LinearMap.range X) (LinearMap.ker X)) :
    LinearMap.range Y = LinearMap.range Z := by
  have hone (A B : W →ₗ[K] V) (hA : MapLE X A) (hB : MapLE X B)
      (he : restrictionFrequency A (LinearMap.range X) (LinearMap.ker X) =
        restrictionFrequency B (LinearMap.range X) (LinearMap.ker X)) :
      LinearMap.range A ≤ LinearMap.range B := by
    rintro v ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := hA.1 (show X w ∈ LinearMap.range X from ⟨w, rfl⟩)
    have hxu : X u = X w := (hA.2 u (by rw [hu]; exact ⟨w, rfl⟩)).trans hu
    have hker : w - u ∈ LinearMap.ker X := by
      change X (w - u) = 0
      rw [map_sub, hxu, sub_self]
    have hh := LinearMap.congr_fun he ⟨w - u, hker⟩
    change (LinearMap.range X).mkQ (A (w - u)) =
      (LinearMap.range X).mkQ (B (w - u)) at hh
    have hdiff : A (w - u) - B (w - u) ∈ LinearMap.range X :=
      (Submodule.Quotient.eq _).mp hh
    have hsum := (LinearMap.range B).add_mem
      ((LinearMap.range B).add_mem (hB.1 ⟨w, rfl⟩) (hB.1 hdiff))
      (show B (w - u) ∈ LinearMap.range B from ⟨w - u, rfl⟩)
    have hid : X w + (A (w - u) - B (w - u)) + B (w - u) = A w := by
      rw [map_sub, hu]
      abel
    rw [hid] at hsum
    exact hsum
  exact le_antisymm (hone Y Z hY hZ hQ) (hone Z Y hZ hY hQ.symm)

/-- The factorization `W ⧸ N →ₗ[K] U` of a linear map `Y : W →ₗ[K] V` that vanishes on `N` and
takes values in `U`. -/
def xDerivative_factor (N : Submodule K W) (U : Submodule K V)
    (Y : W →ₗ[K] V) (hN : N ≤ LinearMap.ker Y)
    (hU : ∀ w, Y w ∈ U) : (W ⧸ N) →ₗ[K] U :=
  N.liftQ (LinearMap.codRestrict U Y hU) (by
    intro w hw
    exact Subtype.ext (LinearMap.mem_ker.mp (hN hw)))

theorem xDerivative_factor_comp_mkQ (N : Submodule K W) (U : Submodule K V)
    (Y : W →ₗ[K] V) (hN : N ≤ LinearMap.ker Y)
    (hU : ∀ w, Y w ∈ U) :
    (xDerivative_factor N U Y hN hU).comp N.mkQ = LinearMap.codRestrict U Y hU := by
  apply Submodule.liftQ_mkQ

theorem xDerivative_fibre_factor_card_le
    (X : W →ₗ[K] V) (Q : (LinearMap.ker X) →ₗ[K]
      (V ⧸ LinearMap.range X)) (d : ℕ) :
    Nat.card {Y : W →ₗ[K] V // MapLE X Y ∧
      Module.finrank K (LinearMap.range Y) ≤ d ∧
      restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q} ≤
      Nat.card K ^ (2 * d * Module.finrank K (LinearMap.range X)) := by
  classical
  let S := {Y : W →ₗ[K] V // MapLE X Y ∧
    Module.finrank K (LinearMap.range Y) ≤ d ∧
    restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q}
  let R := LinearMap.range X
  let KX := LinearMap.ker X
  letI : Finite S := Finite.of_injective (fun Y : S => Y.1)
    (fun _ _ h => Subtype.ext h)
  obtain hS | hS := isEmpty_or_nonempty S
  · letI := hS
    simp [S]
  · letI := hS
    let Z : S := Classical.choice ‹Nonempty S›
    let N := LinearMap.ker Z.1
    let U := LinearMap.range Z.1
    have hker (Y : S) : LinearMap.ker Y.1 = N := by
      exact xDerivative_fibre_kernel_eq X Y.1 Z.1 Y.2.1 Z.2.1
        (Y.2.2.2.trans Z.2.2.2.symm)
    have hrange (Y : S) : LinearMap.range Y.1 = U := by
      exact xDerivative_fibre_range_eq X Y.1 Z.1 Y.2.1 Z.2.1
        (Y.2.2.2.trans Z.2.2.2.symm)
    have hN (Y : S) : N ≤ LinearMap.ker Y.1 := by
      rw [hker Y]
    have hU (Y : S) : ∀ w, Y.1 w ∈ U := by
      intro w
      rw [← hrange Y]
      exact ⟨w, rfl⟩
    let A : S → (W ⧸ N) →ₗ[K] U := fun Y =>
      xDerivative_factor N U Y.1 (hN Y) (hU Y)
    let AZ := A Z
    let D : S → (W ⧸ N) →ₗ[K] U := fun Y => A Y - AZ
    let P : Submodule K (W ⧸ N) := KX.map N.mkQ
    let I : Submodule K U := R.comap U.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl P
    let DP : S → P →ₗ[K] I := fun Y =>
      LinearMap.codRestrict I ((D Y).comp P.subtype) (by
        intro p
        change U.subtype ((D Y) p.1) ∈ R
        rcases p.2 with ⟨w, hw, hp⟩
        rw [← hp]
        change U.subtype ((D Y) (N.mkQ w)) ∈ R
        have hwx : w ∈ KX := hw
        have hq := LinearMap.congr_fun
          (Y.2.2.2.trans Z.2.2.2.symm) ⟨w, hwx⟩
        change R.mkQ (Y.1 w) = R.mkQ (Z.1 w) at hq
        have hdiff : Y.1 w - Z.1 w ∈ R := (Submodule.Quotient.eq _).mp hq
        have hAY := congrArg Subtype.val
          (LinearMap.congr_fun (xDerivative_factor_comp_mkQ N U Y.1 (hN Y) (hU Y)) w)
        have hAZ := congrArg Subtype.val
          (LinearMap.congr_fun (xDerivative_factor_comp_mkQ N U Z.1 (hN Z) (hU Z)) w)
        have hAY' : U.subtype (A Y (N.mkQ w)) = Y.1 w := by
          simpa [A, LinearMap.comp_apply, LinearMap.codRestrict_apply] using hAY
        have hAZ' : U.subtype (AZ (N.mkQ w)) = Z.1 w := by
          simpa [AZ, A, LinearMap.comp_apply, LinearMap.codRestrict_apply] using hAZ
        rw [show U.subtype ((D Y) (N.mkQ w)) = Y.1 w - Z.1 w by
          rw [show (D Y) (N.mkQ w) = A Y (N.mkQ w) - AZ (N.mkQ w) by rfl]
          rw [map_sub, hAY', hAZ']]
        exact hdiff)
    let DC : S → C →ₗ[K] U := fun Y => (D Y).comp C.subtype
    let F : S → (P →ₗ[K] I) × (C →ₗ[K] U) := fun Y => (DP Y, DC Y)
    have hFinj : Function.Injective F := by
      intro Y Y' hFF
      have hD : D Y = D Y' := by
        apply LinearMap.ext
        intro z
        obtain ⟨p, c, hp, hc, hpc⟩ :=
          Submodule.codisjoint_iff_exists_add_eq.mp hC.codisjoint z
        have hp' : D Y (P.subtype ⟨p, hp⟩) = D Y' (P.subtype ⟨p, hp⟩) := by
          have h := congrArg (fun L => L ⟨p, hp⟩) (congrArg Prod.fst hFF)
          exact congrArg I.subtype h
        have hc' : D Y (C.subtype ⟨c, hc⟩) = D Y' (C.subtype ⟨c, hc⟩) := by
          have h := congrArg (fun L => L ⟨c, hc⟩) (congrArg Prod.snd hFF)
          exact h
        have hsum : P.subtype ⟨p, hp⟩ + C.subtype ⟨c, hc⟩ = z := hpc
        rw [← hsum, map_add, map_add, hp', hc']
      have hA : A Y = A Y' := by
        dsimp [D] at hD
        exact sub_left_injective hD
      apply Subtype.ext
      apply LinearMap.ext
      intro w
      have hY := congrArg Subtype.val
        (LinearMap.congr_fun (xDerivative_factor_comp_mkQ N U Y.1 (hN Y) (hU Y)) w)
      have hY' := congrArg Subtype.val
        (LinearMap.congr_fun (xDerivative_factor_comp_mkQ N U Y'.1 (hN Y') (hU Y')) w)
      have hfac := LinearMap.congr_fun hA (N.mkQ w)
      have hY0 : U.subtype (A Y (N.mkQ w)) = Y.1 w := by
        simpa [A, LinearMap.comp_apply, LinearMap.codRestrict_apply] using hY
      have hY0' : U.subtype (A Y' (N.mkQ w)) = Y'.1 w := by
        simpa [A, LinearMap.comp_apply, LinearMap.codRestrict_apply] using hY'
      have hfac' : Y.1 w = Y'.1 w := by
        have hh : U.subtype (A Y (N.mkQ w)) = U.subtype (A Y' (N.mkQ w)) :=
          congrArg U.subtype hfac
        exact hY0.symm.trans (hh.trans hY0')
      exact hfac'
    have hNle : N ≤ KX := by
      intro w hw
      have hz : Z.1 w = 0 := hw
      change X w = 0
      rw [Z.2.1.2 w (by rw [hz]; exact Submodule.zero_mem _), hz]
    have hdimI : Module.finrank K I = Module.finrank K R := by
      exact (Submodule.comapSubtypeEquivOfLe Z.2.1.1).finrank_eq
    have hdimC : Module.finrank K C = Module.finrank K R := by
      exact ((Submodule.quotientEquivOfIsCompl _ C hC).finrank_eq).symm.trans
        ((Submodule.quotientQuotientEquivQuotient _ _ hNle).finrank_eq.trans
          (LinearMap.quotKerEquivRange X).finrank_eq)
    have hdimP : Module.finrank K P ≤ d := by
      calc
        Module.finrank K P ≤ Module.finrank K (W ⧸ N) := Submodule.finrank_le P
        _ = Module.finrank K U := (LinearMap.quotKerEquivRange Z.1).finrank_eq
        _ ≤ d := Z.2.2.1
    have hcard := Nat.card_le_card_of_injective F hFinj
    calc
      Nat.card S ≤ Nat.card ((P →ₗ[K] I) × (C →ₗ[K] U)) := hcard
      _ = Nat.card (P →ₗ[K] I) * Nat.card (C →ₗ[K] U) := Nat.card_prod _ _
      _ = Nat.card K ^ (Module.finrank K P * Module.finrank K I) *
          (Nat.card K ^ (Module.finrank K C * Module.finrank K U)) := by
        rw [xDerivative_linearMap_card, xDerivative_linearMap_card]
      _ ≤ Nat.card K ^ (2 * d * Module.finrank K R) := by
        rw [hdimI, hdimC]
        rw [← pow_add]
        apply Nat.pow_le_pow_right (Nat.card_pos)
        nlinarith [Nat.mul_le_mul_right (Module.finrank K R) hdimP,
          Nat.mul_le_mul_left (Module.finrank K R) (show Module.finrank K U ≤ d from Z.2.2.1)]

local instance xDerivativeFiniteRestricted (X : W →ₗ[K] V) :
    Finite ((V ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective
    (fun f : (V ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X) =>
      (f : (V ⧸ LinearMap.range X) → (LinearMap.ker X))) DFunLike.coe_injective

local instance xDerivativeFintypeRestricted (X : W →ₗ[K] V) :
    Fintype ((V ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) := Fintype.ofFinite _

local instance xDerivativeFintypeHom : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

local instance xDerivativeFiniteFrequency (X : W →ₗ[K] V) :
    Finite ((LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) :=
  Finite.of_injective
    (fun f : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X) =>
      (f : (LinearMap.ker X) → (V ⧸ LinearMap.range X))) DFunLike.coe_injective

local instance xDerivativeFintypeFrequency (X : W →ₗ[K] V) :
    Fintype ((LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) := Fintype.ofFinite _

theorem xDerivative_semanticCoeff
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : W →ₗ[K] V) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (Q : (LinearMap.ker X) →ₗ[K]
      (V ⧸ LinearMap.range X)) :
    semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q =
      ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
        if restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q then
          semanticCoeff ψ hψ f Y * traceChar ψ Y T else 0 := by
  let b := traceCharBasis (K := K) (V := V ⧸ LinearMap.range X)
    (W := LinearMap.ker X) ψ hψ
  rw [show semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q =
      b.repr (xDerivative ψ hψ X T f) Q by rfl]
  rw [show xDerivative ψ hψ X T f =
      ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
        (semanticCoeff ψ hψ f Y * traceChar ψ Y T) •
          b (restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X)) by
    funext A'
    simp only [xDerivative, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [b, traceCharBasis_apply, mul_assoc]]
  rw [map_sum]
  simp_rw [map_smul, Module.Basis.repr_self]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro Y hY
  by_cases he : restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q
  · simp [he]
  · simp [he]

/-- For `f` of degree at most `d`, the squared norm of the `X`-derivative is at most
`q^{2 d rank X}` times the Fourier mass of `f` on the frequencies `Y` with `MapLE X Y`. -/
theorem xDerivative_l2NormSq_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : W →ₗ[K] V) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    l2NormSq (xDerivative ψ hψ X T f) ≤
      (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
        ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
          ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
  classical
  rw [semantic_parseval ψ hψ (xDerivative ψ hψ X T f)]
  let sMap : Finset (W →ₗ[K] V) := Finset.univ.filter
    (fun Y : W →ₗ[K] V => MapLE X Y)
  let sQ : (LinearMap.ker X →ₗ[K] (V ⧸ LinearMap.range X)) →
      Finset (W →ₗ[K] V) := fun Q => Finset.univ.filter
        (fun Y : W →ₗ[K] V => MapLE X Y ∧
          Module.finrank K (LinearMap.range Y) ≤ d ∧
          restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q)
  have hcoeff (Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) :
      semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q =
        ∑ Y ∈ sQ Q, semanticCoeff ψ hψ f Y * traceChar ψ Y T := by
    rw [xDerivative_semanticCoeff]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro Y hY
      simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
      exact hY.1
    · intro Y hY
      have hYmap := (Finset.mem_sdiff.mp hY).1
      have hYnQ := (Finset.mem_sdiff.mp hY).2
      simp only [sMap, Finset.mem_filter, Finset.mem_univ, true_and] at hYmap
      by_cases hQY : restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X) = Q
      · by_cases hdY : Module.finrank K (LinearMap.range Y) ≤ d
        · exact (hYnQ (by
            simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hYmap, hdY, hQY⟩)).elim
        · rw [if_pos hQY]
          rw [hdeg Y (Nat.lt_of_not_ge hdY)]
          simp
      · rw [if_neg hQY]
    · intro Y hY
      simp only [sQ, Finset.mem_filter, Finset.mem_univ, true_and] at hY
      simp [hY.2.2]
  have hcoeff_sq (Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) :
      ‖semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q‖ ^ 2 ≤
        (sQ Q).card * ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
    rw [hcoeff Q]
    have hsumNorm := norm_sum_le (sQ Q)
      (fun Y : W →ₗ[K] V => semanticCoeff ψ hψ f Y * traceChar ψ Y T)
    have hsumNonneg : 0 ≤ ∑ Y ∈ sQ Q,
        ‖semanticCoeff ψ hψ f Y * traceChar ψ Y T‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc
      ‖∑ Y ∈ sQ Q, semanticCoeff ψ hψ f Y * traceChar ψ Y T‖ ^ 2 ≤
          (∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y * traceChar ψ Y T‖) ^ 2 := by
        nlinarith [hsumNorm, hsumNonneg, norm_nonneg
          (∑ Y ∈ sQ Q, semanticCoeff ψ hψ f Y * traceChar ψ Y T)]
      _ ≤ (sQ Q).card *
          ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y * traceChar ψ Y T‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = (sQ Q).card * ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
        apply congrArg (fun z : ℝ => (sQ Q).card * z)
        apply Finset.sum_congr rfl
        intro Y hY
        rw [norm_mul, AddChar.norm_apply]
        ring
  have hcardQ (Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) :
      (sQ Q).card ≤
        Nat.card K ^ (2 * d * Module.finrank K (LinearMap.range X)) := by
    have h := xDerivative_fibre_factor_card_le X Q d
    simpa [sQ, Fintype.card_subtype, Nat.card_eq_fintype_card] using h
  have hQbound (Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X)) :
      ‖semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q‖ ^ 2 ≤
        (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
          ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
    calc
      _ ≤ (sQ Q).card * ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 :=
        hcoeff_sq Q
      _ ≤ (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
          ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast hcardQ Q
        · positivity
  let sLow : Finset (W →ₗ[K] V) := Finset.univ.filter
    (fun Y : W →ₗ[K] V => MapLE X Y ∧
      Module.finrank K (LinearMap.range Y) ≤ d)
  have hfiber :
      (∑ Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X),
        ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2) =
      ∑ Y ∈ sLow, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := sLow)
      (t := (Finset.univ :
        Finset ((LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X))))
      (g := fun Y : W →ₗ[K] V =>
        restrictionFrequency Y (LinearMap.range X) (LinearMap.ker X))
      (fun _ _ => Finset.mem_univ _)
      (fun Y => ‖semanticCoeff ψ hψ f Y‖ ^ 2)
    simpa [sQ, sLow, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using h
  calc
    ∑ Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X),
        ‖semanticCoeff ψ hψ (xDerivative ψ hψ X T f) Q‖ ^ 2 ≤
      ∑ Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X),
        (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
          ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact hQbound Q
    _ = (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
        ∑ Q : (LinearMap.ker X) →ₗ[K] (V ⧸ LinearMap.range X),
          ∑ Y ∈ sQ Q, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
        ∑ Y ∈ sLow, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by rw [hfiber]
    _ ≤ (Nat.card K : ℝ) ^ (2 * d * Module.finrank K (LinearMap.range X)) *
        ∑ Y ∈ sMap, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro Y hY
          simp only [sLow, sMap, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
          exact hY.1
        · intro Y hY hYn
          positivity
      · positivity

local instance xDerivativeFintypeSubmodule (E : Type*) [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Finite E] : Fintype (Submodule K E) := Fintype.ofFinite _

theorem linearMap_rank_card_le
    (E F : Type*) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Finite E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] [Finite F] (k : ℕ) :
    Nat.card {A : E →ₗ[K] F // Module.finrank K (LinearMap.range A) = k} ≤
      Nat.card K ^ ((Module.finrank K E + Module.finrank K F) * k) := by
  classical
  let S := {A : E →ₗ[K] F // Module.finrank K (LinearMap.range A) = k}
  let I := {P : Submodule K F // Module.finrank K P = k}
  letI : Fintype I := Fintype.ofFinite _
  letI (P : I) : Finite (E →ₗ[K] P) :=
    Finite.of_injective (fun f : E →ₗ[K] P => (f : E → P.1)) DFunLike.coe_injective
  let B : S → Sigma (fun P : I => E →ₗ[K] P) := fun A =>
    ⟨⟨LinearMap.range A.1, A.2⟩,
      LinearMap.codRestrict (LinearMap.range A.1) A.1
        (fun x => ⟨x, rfl⟩)⟩
  have hB : Function.Injective B := by
    intro A A' hAA'
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hx := congrArg
      (fun p : Sigma (fun P : I => E →ₗ[K] P) => (p.2 x : F)) hAA'
    change (A.1 x : F) = (A'.1 x : F) at hx
    exact hx
  have hcardB := Nat.card_le_card_of_injective B hB
  have hsum : Nat.card (Sigma (fun P : I => E →ₗ[K] P)) =
      ∑ P : I, Nat.card (E →ₗ[K] P) := Nat.card_sigma
  have hmap (P : I) : Nat.card (E →ₗ[K] P) =
      Nat.card K ^ (Module.finrank K E * k) := by
    rw [xDerivative_linearMap_card (K := K) E P.1, P.2]
  have hI : Nat.card I ≤ Nat.card K ^ (Module.finrank K F * k) := by
    exact submodule_finrank_card_le (K := K) (E := F) k
  calc
    Nat.card S ≤ Nat.card (Sigma (fun P : I => E →ₗ[K] P)) := hcardB
    _ = ∑ P : I, Nat.card (E →ₗ[K] P) := hsum
    _ = Nat.card I * (Nat.card K ^ (Module.finrank K E * k)) := by
      simp_rw [hmap]
      rw [Finset.sum_const]
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ ≤ Nat.card K ^ ((Module.finrank K E + Module.finrank K F) * k) := by
      calc
        Nat.card I * (Nat.card K ^ (Module.finrank K E * k)) ≤
            (Nat.card K ^ (Module.finrank K F * k)) *
              (Nat.card K ^ (Module.finrank K E * k)) :=
          Nat.mul_le_mul_right _ hI
        _ = Nat.card K ^ (Module.finrank K F * k + Module.finrank K E * k) := by
          rw [← Nat.pow_add]
        _ = Nat.card K ^ ((Module.finrank K E + Module.finrank K F) * k) := by
          rw [Nat.add_mul]
          ac_rfl

theorem mapLE_rank_fibre_card_le
    (Y : W →ₗ[K] V) (k : ℕ) :
    Nat.card {X : W →ₗ[K] V // MapLE X Y ∧
      Module.finrank K (LinearMap.range X) = k} ≤
      Nat.card K ^ (2 * Module.finrank K (LinearMap.range Y) * k) := by
  classical
  let D := W ⧸ LinearMap.ker Y
  let R := LinearMap.range Y
  let S := {X : W →ₗ[K] V // MapLE X Y ∧
    Module.finrank K (LinearMap.range X) = k}
  let T := {A : D →ₗ[K] R // Module.finrank K (LinearMap.range A) = k}
  let F : S → T := fun X =>
    ⟨mapLE_factor X.1 Y X.2.1, by
      have hr := congrArg LinearMap.range (mapLE_factor_comp X.1 Y X.2.1)
      rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top,
        LinearMap.range_codRestrict] at hr
      rw [hr]
      exact (Submodule.comapSubtypeEquivOfLe X.2.1.1).finrank_eq.trans X.2.2⟩
  have hF : Function.Injective F := by
    intro A B hab
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    have hh := congrArg (fun f : T => f.1 ((LinearMap.ker Y).mkQ w)) hab
    have hcompA := congrArg (fun f => f w)
      (mapLE_factor_comp A.1 Y A.2.1)
    have hcompB := congrArg (fun f => f w)
      (mapLE_factor_comp B.1 Y B.2.1)
    have hsub :
        (LinearMap.codRestrict (LinearMap.range Y) A.1
          (fun w => A.2.1.1 ⟨w, rfl⟩)) w =
        (LinearMap.codRestrict (LinearMap.range Y) B.1
          (fun w => B.2.1.1 ⟨w, rfl⟩)) w := by
      rw [← hcompA, ← hcompB]
      simpa using hh
    exact congrArg Subtype.val hsub
  have hcard : Nat.card S ≤ Nat.card T :=
    Nat.card_le_card_of_injective F hF
  calc
    Nat.card S ≤ Nat.card T := hcard
    _ ≤ Nat.card K ^ ((Module.finrank K D + Module.finrank K R) * k) :=
      linearMap_rank_card_le D R k
    _ = Nat.card K ^ (2 * Module.finrank K R * k) := by
      rw [show Module.finrank K D = Module.finrank K R by
        exact (LinearMap.quotKerEquivRange Y).finrank_eq]
      congr 2
      omega

lemma xDerivative_zpow_square
    (q : ℝ) (hq : 0 < q) (n : ℕ) (s L : ℝ)
    (hL : 0 ≤ L) (hs : 0 ≤ s) (h : L ≤ q ^ (2 * n) * s) :
    q ^ (-(8 * n : ℤ)) * L ^ 2 ≤
      q ^ (-(4 * n : ℤ)) * s ^ 2 := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hq2 : 0 ≤ q ^ (2 * n) := by positivity
  have hsquare : L ^ 2 ≤ (q ^ (2 * n) * s) ^ 2 :=
    (sq_le_sq₀ hL (mul_nonneg hq2 hs)).2 h
  have hqn : 0 ≤ q ^ (-(8 * n : ℤ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsquare hqn
  calc
    q ^ (-(8 * n : ℤ)) * L ^ 2 ≤
        q ^ (-(8 * n : ℤ)) * (q ^ (2 * n) * s) ^ 2 := hm
    _ = q ^ (-(4 * n : ℤ)) * s ^ 2 := by
      rw [zpow_neg, zpow_neg]
      field_simp [hq0]
      ring_nf
      calc
        q ^ (n * 4) * s ^ 2 * q ^ (↑n * 4) =
            s ^ 2 * (q ^ (n * 4) * q ^ (↑n * 4)) := by ring
        _ = s ^ 2 * q ^ (n * 8) := by
          rw [← pow_add]
          congr 1
          ring
        _ = s ^ 2 * q ^ (↑n * 8) := by norm_num

lemma xDerivative_weighted_term_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (X : W →ₗ[K] V)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    (Nat.card K : ℝ) ^
        (-(8 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
        (l2NormSq (xDerivative ψ hψ X 0 f)) ^ 2 ≤
      (Nat.card K : ℝ) ^
        (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
        (∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
          ‖semanticCoeff ψ hψ f Y‖ ^ 2) ^ 2 := by
  classical
  let r := Module.finrank K (LinearMap.range X)
  let s : ℝ := ∑ Y ∈ Finset.univ.filter
      (fun Y : W →ₗ[K] V => MapLE X Y),
      ‖semanticCoeff ψ hψ f Y‖ ^ 2
  have hq : 0 < (Nat.card K : ℝ) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  have hs : 0 ≤ s := by
    dsimp [s]
    exact Finset.sum_nonneg (fun Y _ => sq_nonneg _)
  have hL : 0 ≤ l2NormSq (xDerivative ψ hψ X 0 f) := by
    unfold l2NormSq
    positivity
  have hfixed := xDerivative_l2NormSq_le ψ hψ X 0 f d hdeg
  have hfixed' : l2NormSq (xDerivative ψ hψ X 0 f) ≤
      (Nat.card K : ℝ) ^ (2 * d * r) * s := by
    simpa [r, s] using hfixed
  have hfixed'' : l2NormSq (xDerivative ψ hψ X 0 f) ≤
      (Nat.card K : ℝ) ^ (2 * (d * r)) * s := by
    convert hfixed' using 1 <;> ring
  have h := xDerivative_zpow_square (Nat.card K : ℝ) hq
    (d * r) s (l2NormSq (xDerivative ψ hψ X 0 f)) hL hs hfixed''
  dsimp [r, s] at h ⊢
  have he8 : (-(8 * d * Module.finrank K (LinearMap.range X) : ℤ)) =
      -(8 * (d * Module.finrank K (LinearMap.range X)) : ℤ) := by
    push_cast
    ring
  have he4 : (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) =
      -(4 * (d * Module.finrank K (LinearMap.range X)) : ℤ) := by
    push_cast
    ring
  rw [he8, he4]
  exact h

lemma mapLE_weighted_rank_partition
    (Y : W →ₗ[K] V) (q : ℝ) (d : ℕ) :
    (∑ X : W →ₗ[K] V, if MapLE X Y then
      q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) else 0) =
      ∑ k ∈ Finset.range (Module.finrank K W + 1),
        (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
          Module.finrank K (LinearMap.range X) = k} : ℝ) *
          q ^ (-(4 * d * k : ℤ)) := by
  classical
  let r : (W →ₗ[K] V) → ℕ := fun X => Module.finrank K (LinearMap.range X)
  have hr (X : W →ₗ[K] V) : r X ≤ Module.finrank K W :=
    LinearMap.finrank_range_le X
  have hp := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (W →ₗ[K] V)))
    (t := Finset.range (Module.finrank K W + 1))
    (g := r)
    (fun X _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hr X)))
    (fun X => if MapLE X Y then
      q ^ (-(4 * d * r X : ℤ)) else 0)
  rw [← hp]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    (∑ x ∈ Finset.univ with r x = k,
        if MapLE x Y then q ^ (-(4 * d * r x : ℤ)) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x =>
          MapLE x Y ∧ r x = k), q ^ (-(4 * d * k : ℤ)) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x hx
            rcases eq_or_ne (r x) k with hrx | hrx
            · by_cases hxy : MapLE x Y <;> simp [hrx, hxy]
            · simp [hrx]
    _ = (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
          Module.finrank K (LinearMap.range X) = k} : ℝ) *
          q ^ (-(4 * d * k : ℤ)) := by
      rw [Finset.sum_const, Fintype.card_subtype]
      ring

lemma xDerivative_weighted_scalar_le
    {q : ℝ} (hq : 2 ≤ q) (d r k : ℕ)
    (hd : 1 ≤ d) (hr : r ≤ d) :
    q ^ (2 * r * k) * q ^ (-(4 * d * k : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
  have hq0 : q ≠ 0 := by positivity
  have he : (-(4 * d * k : ℤ)) + (2 * r * k : ℤ) ≤ -(k : ℤ) := by
    have hk : (0 : ℤ) ≤ k := by omega
    nlinarith [mul_le_mul_of_nonneg_right (show (r : ℤ) ≤ d by exact_mod_cast hr) hk,
      mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by exact_mod_cast hd) hk]
  rw [← zpow_natCast, ← zpow_add₀ hq0]
  have hqgt : 1 < q := lt_of_lt_of_le (by norm_num) hq
  have hz := zpow_le_zpow_right₀ (le_of_lt hqgt) he
  have hz' : q ^ ((2 * r * k : ℕ) + (-(4 * d * k : ℤ))) ≤
      q ^ (-(k : ℤ)) := by
    convert hz using 1
    · congr 1
      push_cast
      ring
  calc
    q ^ ((2 * r * k : ℕ) + (-(4 * d * k : ℤ))) ≤ q ^ (-(k : ℤ)) := hz'
    _ = (1 / q) ^ k := by simp [zpow_neg]
    _ ≤ (1 / 2 : ℝ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      apply one_div_le_one_div_of_le (by norm_num) hq

lemma mapLE_weighted_row_le
    (Y : W →ₗ[K] V) (d : ℕ)
    (hY : Module.finrank K (LinearMap.range Y) ≤ d) :
    (∑ X : W →ₗ[K] V, if MapLE X Y then
      (Nat.card K : ℝ) ^
        (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) else 0) ≤ 2 := by
  classical
  let q : ℝ := Nat.card K
  have hqNat : 2 ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    have hp : 0 < Fintype.card K := Fintype.card_pos
    by_contra hn
    have hl : Fintype.card K < 2 := Nat.lt_of_not_ge hn
    have he : Fintype.card K = 1 := by omega
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp he
    exact zero_ne_one (hx 0 |>.trans (hx 1).symm)
  have hq : (2 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hqNat
  by_cases hd : 0 < d
  · rw [mapLE_weighted_rank_partition]
    calc
      (∑ k ∈ Finset.range (Module.finrank K W + 1),
          (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
            Module.finrank K (LinearMap.range X) = k} : ℝ) *
            q ^ (-(4 * d * k : ℤ))) ≤
          ∑ k ∈ Finset.range (Module.finrank K W + 1), (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hcount := mapLE_rank_fibre_card_le Y k
        have hcountR :
            (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
              Module.finrank K (LinearMap.range X) = k} : ℝ) ≤
              q ^ (2 * Module.finrank K (LinearMap.range Y) * k) := by
          change (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
              Module.finrank K (LinearMap.range X) = k} : ℝ) ≤
            (Nat.card K : ℝ) ^ (2 * Module.finrank K (LinearMap.range Y) * k)
          have hcount' : Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
              Module.finrank K (LinearMap.range X) = k} ≤
              Nat.card K ^ (2 * Module.finrank K (LinearMap.range Y) * k) := by
            simpa [Nat.card_eq_fintype_card] using hcount
          exact_mod_cast hcount'
        calc
          (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
              Module.finrank K (LinearMap.range X) = k} : ℝ) *
              q ^ (-(4 * d * k : ℤ)) ≤
              q ^ (2 * Module.finrank K (LinearMap.range Y) * k) *
                q ^ (-(4 * d * k : ℤ)) := by
            apply mul_le_mul_of_nonneg_right hcountR
            positivity
          _ ≤ (1 / 2 : ℝ) ^ k := by
            apply xDerivative_weighted_scalar_le hq d
              (Module.finrank K (LinearMap.range Y)) k hd hY
      _ ≤ 2 := sum_geometric_two_le _
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    have hY0 : Module.finrank K (LinearMap.range Y) = 0 := by omega
    rw [mapLE_weighted_rank_partition]
    have hzero (k : ℕ) (hk : k ≠ 0) :
        IsEmpty {X : W →ₗ[K] V // MapLE X Y ∧
          Module.finrank K (LinearMap.range X) = k} := by
      constructor
      intro X
      have hmono := Submodule.finrank_mono X.2.1.1
      omega
    have hterm0 :
        (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
          Module.finrank K (LinearMap.range X) = 0} : ℝ) *
          q ^ (-(4 * 0 * 0 : ℤ)) ≤ 1 := by
      have hcount := mapLE_rank_fibre_card_le Y 0
      have hcountR :
          (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
          Module.finrank K (LinearMap.range X) = 0} : ℝ) ≤ 1 := by
        have hcount' : Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
            Module.finrank K (LinearMap.range X) = 0} ≤
            Nat.card K ^ (2 * Module.finrank K (LinearMap.range Y) * 0) := by
          simpa [Nat.card_eq_fintype_card] using hcount
        exact_mod_cast hcount'
      simpa using hcountR
    calc
      (∑ k ∈ Finset.range (Module.finrank K W + 1),
          (Fintype.card {X : W →ₗ[K] V // MapLE X Y ∧
            Module.finrank K (LinearMap.range X) = k} : ℝ) *
            q ^ (-(4 * 0 * k : ℤ))) ≤ 1 := by
        rw [Finset.sum_eq_single 0]
        · simpa using hterm0
        · intro k hk hne
          letI := hzero k hne
          simp
        · simp
      _ ≤ 2 := by norm_num

lemma xDerivative_weighted_coefficient_mass_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    ∑ X : W →ₗ[K] V,
        (Nat.card K : ℝ) ^
            (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y),
            ‖semanticCoeff ψ hψ f Y‖ ^ 2 ≤
      2 * ∑ Y : W →ₗ[K] V, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
  classical
  let q : ℝ := Nat.card K
  let a : (W →ₗ[K] V) → ℝ := fun Y => ‖semanticCoeff ψ hψ f Y‖ ^ 2
  have ha (Y : W →ₗ[K] V) : 0 ≤ a Y := by
    dsimp [a]
    exact sq_nonneg _
  have hzero (Y : W →ₗ[K] V)
      (hY : d < Module.finrank K (LinearMap.range Y)) : a Y = 0 := by
    dsimp [a]
    rw [hdeg Y hY]
    simp
  have hmass :
      (∑ Y : W →ₗ[K] V, a Y) =
        ∑ Y : W →ₗ[K] V, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by
    rfl
  have hrow (Y : W →ₗ[K] V)
      (hY : Module.finrank K (LinearMap.range Y) ≤ d) :
      (∑ X : W →ₗ[K] V, if MapLE X Y then
          q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) else 0) ≤ 2 := by
    simpa [q] using mapLE_weighted_row_le Y d hY
  calc
    ∑ X : W →ₗ[K] V,
        q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y), a Y =
      ∑ Y : W →ₗ[K] V, a Y *
        ∑ X : W →ₗ[K] V, if MapLE X Y then
          q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) else 0 := by
      simp_rw [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Y hY
      apply Finset.sum_congr rfl
      intro X hX
      by_cases hXY : MapLE X Y <;> simp [hXY] <;> ring
    _ ≤ ∑ Y : W →ₗ[K] V, 2 * a Y := by
      apply Finset.sum_le_sum
      intro Y hY
      by_cases hdY : Module.finrank K (LinearMap.range Y) ≤ d
      · have hr := hrow Y hdY
        have hnon : 0 ≤ a Y := ha Y
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hr hnon
      · rw [hzero Y (Nat.lt_of_not_ge hdY)]
        simp
    _ = 2 * ∑ Y : W →ₗ[K] V, a Y := by
      rw [Finset.mul_sum]
    _ = 2 * ∑ Y : W →ₗ[K] V, ‖semanticCoeff ψ hψ f Y‖ ^ 2 := by rw [hmass]

/-- For `f` of degree at most `d`, `∑_X q^{-8 d rank X} ‖D_X f‖₂⁴ ≤ 2 ‖f‖₂⁴`, where `D_X` is the
`X`-derivative at shift `0` and `q = |K|`. -/
theorem xDerivative_weighted_fourth_moment_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    ∑ X : W →ₗ[K] V,
        (Nat.card K : ℝ) ^
            (-(8 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (l2NormSq (xDerivative ψ hψ X 0 f)) ^ 2 ≤
      2 * (l2NormSq f) ^ 2 := by
  classical
  let q : ℝ := Nat.card K
  let mass : ℝ := l2NormSq f
  let a : (W →ₗ[K] V) → ℝ := fun Y => ‖semanticCoeff ψ hψ f Y‖ ^ 2
  have ha (Y : W →ₗ[K] V) : 0 ≤ a Y := by
    dsimp [a]
    exact sq_nonneg _
  have hmass : mass = ∑ Y : W →ₗ[K] V, a Y := by
    dsimp [mass, a]
    exact semantic_parseval ψ hψ f
  have hmass_nonneg : 0 ≤ mass := by
    rw [hmass]
    exact Finset.sum_nonneg (fun Y _ => ha Y)
  have hrow_sum (X : W →ₗ[K] V) :
      ∑ Y ∈ Finset.univ.filter (fun Y : W →ₗ[K] V => MapLE X Y), a Y ≤ mass := by
    rw [hmass]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      exact Finset.mem_univ _
    · intro Y hY hYn
      exact ha Y
  have hterm (X : W →ₗ[K] V) :
      q ^ (-(8 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (l2NormSq (xDerivative ψ hψ X 0 f)) ^ 2 ≤
        q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y) ^ 2 := by
    simpa [q, a] using xDerivative_weighted_term_le ψ hψ X f d hdeg
  calc
    ∑ X : W →ₗ[K] V,
        q ^ (-(8 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (l2NormSq (xDerivative ψ hψ X 0 f)) ^ 2 ≤
      ∑ X : W →ₗ[K] V,
        q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y) ^ 2 := by
      apply Finset.sum_le_sum
      intro X hX
      exact hterm X
    _ ≤ ∑ X : W →ₗ[K] V,
        q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          (mass * ∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y) := by
      apply Finset.sum_le_sum
      intro X hX
      have hs : 0 ≤ ∑ Y ∈ Finset.univ.filter
          (fun Y : W →ₗ[K] V => MapLE X Y), a Y :=
        Finset.sum_nonneg (fun Y _ => ha Y)
      have hsq :
          (∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y) ^ 2 ≤
          mass * ∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y := by
        nlinarith [hrow_sum X]
      apply mul_le_mul_of_nonneg_left hsq
      positivity
    _ = mass * ∑ X : W →ₗ[K] V,
        q ^ (-(4 * d * Module.finrank K (LinearMap.range X) : ℤ)) *
          ∑ Y ∈ Finset.univ.filter
            (fun Y : W →ₗ[K] V => MapLE X Y), a Y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X hX
      ring
    _ ≤ mass * (2 * ∑ Y : W →ₗ[K] V, a Y) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [q] using xDerivative_weighted_coefficient_mass_le ψ hψ f d hdeg
      · exact hmass_nonneg
    _ = 2 * mass ^ 2 := by rw [hmass]; ring
    _ = 2 * (l2NormSq f) ^ 2 := by rfl

end Grassmann.EKL
