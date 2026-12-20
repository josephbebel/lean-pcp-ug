import Grassmann.EKL.Definitions
import Grassmann.EKL.Derivative.Calculus
import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.Semantic.Definitions

/-!
# Matrices and linear maps

The identification of the matrix model `Bil K n m` of `Grassmann.EKL.Basic` with the space of
linear maps `K^m → K^n` used in the rest of the Ellis–Kindler–Lifshitz, *An analogue of Bonami's
lemma for functions on spaces of linear maps* (EKL) formalization. It transfers Fourier coefficients
(`matrix_semanticCoeff_eq_fourierCoeff`), level parts, the second and fourth moments, and
restriction-globalness (`matrix_isRestrictionGlobal_to_semantic`).

The transpose is part of the frequency identification: a matrix `S : Bil K n m` represents the
frequency `S.transpose.toLin' : (Fin n → K) →ₗ[K] (Fin m → K)`.  Each statement is obtained from
the same finite equivalence and keeps the normalized averages explicit.
-/

noncomputable section

namespace Grassmann.EKL

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {n m : ℕ}

local instance matrixFiniteHom :
    Finite ((Fin m → K) →ₗ[K] (Fin n → K)) :=
  Finite.of_injective
    (fun L : (Fin m → K) →ₗ[K] (Fin n → K) =>
      (L : (Fin m → K) → (Fin n → K))) DFunLike.coe_injective

local instance matrixFintypeHom :
    Fintype ((Fin m → K) →ₗ[K] (Fin n → K)) := Fintype.ofFinite _

local instance matrixFiniteDual :
    Finite ((Fin n → K) →ₗ[K] (Fin m → K)) :=
  Finite.of_injective
    (fun X : (Fin n → K) →ₗ[K] (Fin m → K) =>
      (X : (Fin n → K) → (Fin m → K))) DFunLike.coe_injective

local instance matrixFintypeDual :
    Fintype ((Fin n → K) →ₗ[K] (Fin m → K)) := Fintype.ofFinite _

local instance matrixFiniteRestricted (P : Submodule K (Fin m → K))
    (Q : Submodule K (Fin n → K)) :
    Finite ((Fin m → K) ⧸ P →ₗ[K] Q) :=
  Finite.of_injective
    (fun L : (Fin m → K) ⧸ P →ₗ[K] Q =>
      (L : (Fin m → K) ⧸ P → Q)) DFunLike.coe_injective

local instance matrixFintypeRestricted (P : Submodule K (Fin m → K))
    (Q : Submodule K (Fin n → K)) :
    Fintype ((Fin m → K) ⧸ P →ₗ[K] Q) := Fintype.ofFinite _

/-- Matrices `S : Bil K n m` as frequencies `K^n → K^m`, via `S ↦ Sᵀ.toLin'`. -/
def matrix_frequency_equiv :
    Bil K n m ≃ ((Fin n → K) →ₗ[K] (Fin m → K)) :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin m) K K).toEquiv.trans
    (Matrix.toLin').toEquiv

lemma matrix_frequency_equiv_apply (S : Bil K n m) :
    matrix_frequency_equiv S = S.transpose.toLin' := by
  rfl

lemma matrix_frequency_rank (S : Bil K n m) :
    Module.finrank K (LinearMap.range (matrix_frequency_equiv S)) = S.rank := by
  rw [matrix_frequency_equiv_apply, ← Matrix.rank_transpose S]
  exact Matrix.finrank_range_mulVecLin _

lemma matrix_traceChar_eq_bilChar (ψ : AddChar K ℂ)
    (S A : Bil K n m) :
    traceChar ψ (matrix_frequency_equiv S) A.toLin' = bilChar ψ S A := by
  change ψ (LinearMap.trace K (Fin m → K)
      (S.transpose.toLin'.comp A.toLin')) = ψ (S.transpose * A).trace
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, Matrix.trace_mulVecLin_eq]

theorem matrix_semanticCoeff_eq_fourierCoeff
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : Bil K n m → ℂ)
    (S : Bil K n m) :
    semanticCoeff (V := Fin m → K) (W := Fin n → K) ψ hψ
      (fun L => f (LinearMap.toMatrix' L)) (matrix_frequency_equiv S) =
      fourierCoeff ψ f S := by
  have hcard : Fintype.card ((Fin m → K) →ₗ[K] (Fin n → K)) =
      Fintype.card (Bil K n m) :=
    Fintype.card_congr (Matrix.toLin').toEquiv.symm
  rw [semanticCoeff_eq_normalized_average]
  unfold fourierCoeff cavg
  congr 1
  · rw [← Equiv.sum_comp (Matrix.toLin').toEquiv]
    apply Finset.sum_congr rfl
    intro A hA
    have hA' : (Matrix.toLin').toEquiv A = Matrix.toLin' A := rfl
    rw [hA']
    rw [matrix_frequency_equiv_apply]
    rw [LinearMap.toMatrix'_toLin']
    change f A * star (traceChar ψ (Matrix.toLin' (Matrix.transpose S))
      (Matrix.toLin' A)) = f A * star (bilChar ψ S A)
    have ht : traceChar ψ (Matrix.toLin' (Matrix.transpose S))
        (Matrix.toLin' A) = bilChar ψ S A := by
      exact matrix_traceChar_eq_bilChar ψ S A
    rw [ht]
  · exact_mod_cast hcard

theorem matrix_semanticLevel_eq_levelPart
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (d : ℕ)
    (f : Bil K n m → ℂ) (A : Bil K n m) :
    semanticLevel (V := Fin m → K) (W := Fin n → K) ψ hψ d
      (fun L => f (LinearMap.toMatrix' L)) A.toLin' =
      levelPart ψ d f A := by
  have hcoeff (S : Bil K n m) :
      semanticCoeff ψ hψ (fun L => f (LinearMap.toMatrix' L))
          (matrix_frequency_equiv S) = fourierCoeff ψ f S :=
    matrix_semanticCoeff_eq_fourierCoeff ψ hψ f S
  unfold semanticLevel levelPart
  symm
  apply Finset.sum_equiv matrix_frequency_equiv
  · intro S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [matrix_frequency_rank]
  · intro S hS
    rw [← hcoeff S]
    have ht := matrix_traceChar_eq_bilChar (K := K) ψ S A
    exact congrArg
      (fun z => semanticCoeff ψ hψ (fun L => f (LinearMap.toMatrix' L))
        (matrix_frequency_equiv S) * z) ht.symm

theorem matrix_l2NormSq_eq_mom2
    (f : Bil K n m → ℂ) :
    l2NormSq (fun L : (Fin m → K) →ₗ[K] (Fin n → K) =>
      f (LinearMap.toMatrix' L)) = mom 2 f := by
  have hcard : Fintype.card ((Fin m → K) →ₗ[K] (Fin n → K)) =
      Fintype.card (Bil K n m) :=
    Fintype.card_congr (Matrix.toLin').toEquiv.symm
  unfold l2NormSq mom avgOn
  rw [← Equiv.sum_comp (Matrix.toLin').toEquiv]
  apply congrArg₂ (· / ·)
  · apply Finset.sum_congr rfl
    intro A hA
    have hA' : (Matrix.toLin').toEquiv A = Matrix.toLin' A := rfl
    rw [hA']
    change ‖f (LinearMap.toMatrix' (Matrix.toLin' A))‖ ^ 2 = ‖f A‖ ^ 2
    rw [LinearMap.toMatrix'_toLin']
  · simp only [Finset.card_univ]
    exact_mod_cast hcard

theorem matrix_l4NormSq_eq_mom4
    (f : Bil K n m → ℂ) :
    l2NormSq (fun L : (Fin m → K) →ₗ[K] (Fin n → K) =>
      f (LinearMap.toMatrix' L) * f (LinearMap.toMatrix' L)) = mom 4 f := by
  unfold l2NormSq mom avgOn
  rw [← Equiv.sum_comp (Matrix.toLin').toEquiv]
  apply congrArg₂ (· / ·)
  · apply Finset.sum_congr rfl
    intro A hA
    have hA' : (Matrix.toLin').toEquiv A = Matrix.toLin' A := rfl
    rw [hA']
    change ‖f (LinearMap.toMatrix' (Matrix.toLin' A)) *
      f (LinearMap.toMatrix' (Matrix.toLin' A))‖ ^ 2 = ‖f A‖ ^ 4
    rw [LinearMap.toMatrix'_toLin', norm_mul]
    ring
  · have hcard : Fintype.card ((Fin m → K) →ₗ[K] (Fin n → K)) =
        Fintype.card (Bil K n m) :=
      Fintype.card_congr (Matrix.toLin').toEquiv.symm
    exact_mod_cast hcard

/-- Restriction-globalness transfers from the matrix model: if `f : Bil K n m → ℝ` is
`(d, ε)`-restriction global in the sense of `IsRestrictionGlobal`, then the corresponding function
on linear maps is `(d, ε)`-restriction global in the sense of `IsRestrictionGlobalSem`. Every
affine restriction of the linear-map model is one of the matrix zoom fibres; both affine
equations are kept until the fibre equivalence is built, because the matrix hypothesis applies
only to nonempty zoom sets. -/
theorem matrix_isRestrictionGlobal_to_semantic
    {d : ℕ} {ε : ℝ} {f : Bil K n m → ℝ}
    (hf : IsRestrictionGlobal d ε f) :
    IsRestrictionGlobalSem (K := K) (V := Fin m → K) (W := Fin n → K) d ε
      (fun L => (f (LinearMap.toMatrix' L) : ℂ)) := by
  classical
  intro P Q T hdim
  let i := Module.finrank K P
  let j := Module.finrank K ((Fin n → K) ⧸ Q)
  let bP := Module.finBasisOfFinrankEq K P rfl
  let bQ := Module.finBasisOfFinrankEq K ((Fin n → K) ⧸ Q) rfl
  let Up : (Fin i → K) →ₗ[K] (Fin m → K) :=
    P.subtype.comp bP.equivFun.symm.toLinearMap
  let Xp : (Fin n → K) →ₗ[K] (Fin j → K) :=
    bQ.equivFun.toLinearMap.comp Q.mkQ
  let e (B : ((Fin m → K) ⧸ P) →ₗ[K] Q) : Bil K n m :=
    LinearMap.toMatrix' (Q.subtype.comp (B.comp P.mkQ) + T)
  have hPzero (x : P) : P.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero P).2 x.property
  have hQzero (x : Q) : Q.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero Q).2 x.property
  have hcompP : P.mkQ.comp P.subtype = 0 := by
    ext x
    exact hPzero x
  have hcompQ : Q.mkQ.comp Q.subtype = 0 := by
    ext x
    exact hQzero x
  have he_mem (B : ((Fin m → K) ⧸ P) →ₗ[K] Q) :
      e B ∈ zoomSet (LinearMap.toMatrix' Up)
        (LinearMap.toMatrix' (T.comp Up))
        (LinearMap.toMatrix' Xp) (LinearMap.toMatrix' (Xp.comp T)) := by
    simp only [zoomSet, Finset.mem_filter, Finset.mem_univ, true_and, e]
    constructor
    · rw [← LinearMap.toMatrix'_comp]
      apply congrArg LinearMap.toMatrix'
      apply LinearMap.ext
      intro v
      change Q.subtype (B (P.mkQ (Up v))) + T (Up v) = T (Up v)
      have hz (x : Fin i) : P.mkQ (bP x) = 0 := hPzero (bP x)
      simp [Up, hz]
    · rw [← LinearMap.toMatrix'_comp]
      apply congrArg LinearMap.toMatrix'
      apply LinearMap.ext
      intro v
      change bQ.equivFun (Q.mkQ (Q.subtype (B (P.mkQ v)) + T v)) =
        bQ.equivFun (Q.mkQ (T v))
      rw [map_add]
      simp [hcompQ]
  have he_inj : Function.Injective e := by
    intro B₁ B₂ hB
    have hmap : Q.subtype.comp (B₁.comp P.mkQ) + T =
        Q.subtype.comp (B₂.comp P.mkQ) + T := by
      have hM := congrArg Matrix.toLin' hB
      simpa [e] using hM
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := P.mkQ_surjective z
    apply Q.subtype_injective
    have hx := congrArg (fun L => L x) hmap
    have hx' : Q.subtype (B₁ (P.mkQ x)) + T x =
        Q.subtype (B₂ (P.mkQ x)) + T x := by
      simpa only [LinearMap.add_apply, LinearMap.comp_apply] using hx
    exact add_right_cancel hx'
  let ee : ((Fin m → K) ⧸ P →ₗ[K] Q) ≃
      {M : Bil K n m // M ∈ zoomSet (LinearMap.toMatrix' Up)
        (LinearMap.toMatrix' (T.comp Up))
        (LinearMap.toMatrix' Xp) (LinearMap.toMatrix' (Xp.comp T))} :=
    Equiv.ofBijective (fun B => ⟨e B, he_mem B⟩) ⟨(by
      intro B₁ B₂ hB
      apply he_inj
      exact congrArg Subtype.val hB), by
      intro M
      let L : (Fin m → K) →ₗ[K] (Fin n → K) := Matrix.toLin' M.1
      let D : (Fin m → K) →ₗ[K] (Fin n → K) := L - T
      have hM := Finset.mem_filter.mp M.2
      have hsource : P ≤ D.ker := by
        intro x hx
        let px : P := ⟨x, hx⟩
        let v := bP.equivFun px
        have hlin : L.comp Up = T.comp Up := by
          have hmul := hM.2.1
          have h' := congrArg Matrix.toLin' hmul
          simpa [L, Up] using h'
        have hv := congrArg (fun F => F v) hlin
        have hup : Up v = x := by
          simp [Up, v, px]
        have hv' : L x = T x := by simpa [hup] using hv
        simpa [D, sub_eq_zero] using hv'
      have hQ : ∀ x, D x ∈ Q := by
        intro x
        have hlin : Xp.comp L = Xp.comp T := by
          have hmul := hM.2.2
          have h' := congrArg Matrix.toLin' hmul
          simpa [L, Xp] using h'
        have hx' := congrArg (fun F => F x) hlin
        have hzero : Q.mkQ (D x) = 0 := by
          apply bQ.equivFun.injective
          simpa [D, Xp, map_sub, sub_eq_zero] using hx'
        exact (Submodule.Quotient.mk_eq_zero Q).1 hzero
      have hsource' : P ≤ (D.codRestrict Q hQ).ker := by
        intro x hx
        apply Subtype.ext
        exact hsource hx
      let B := P.liftQ (D.codRestrict Q hQ) hsource'
      refine ⟨B, ?_⟩
      apply Subtype.ext
      dsimp [e]
      have hmap : Q.subtype.comp (B.comp P.mkQ) + T = L := by
        apply LinearMap.ext
        intro x
        change Q.subtype (B (P.mkQ x)) + T x = L x
        rw [show B (P.mkQ x) = D.codRestrict Q hQ x by
          exact Submodule.liftQ_apply P (D.codRestrict Q hQ) x]
        simp [D]
      rw [hmap]
      exact LinearMap.toMatrix'_toLin' M.1⟩
  have hquot : Module.finrank K ((Fin n → K) ⧸ Q) =
      Module.finrank K (Fin n → K) - Module.finrank K Q := by
    have h := Submodule.finrank_quotient_add_finrank Q
    omega
  have hdim' : i + j ≤ d := by
    dsimp [i, j]
    rw [hquot]
    exact hdim
  let s := zoomSet (LinearMap.toMatrix' Up)
      (LinearMap.toMatrix' (T.comp Up))
      (LinearMap.toMatrix' Xp) (LinearMap.toMatrix' (Xp.comp T))
  have hsnon : s.Nonempty := by
    obtain ⟨M, hM⟩ := ee (0 : ((Fin m → K) ⧸ P) →ₗ[K] Q)
    exact ⟨M, hM⟩
  have hbound := hf i j hdim' (LinearMap.toMatrix' Up)
      (LinearMap.toMatrix' (T.comp Up)) (LinearMap.toMatrix' Xp)
      (LinearMap.toMatrix' (Xp.comp T)) hsnon
  have hsum := Fintype.sum_equiv ee
      (fun B => ‖restrictFunction P Q T
        (fun L => (f (LinearMap.toMatrix' L) : ℂ)) B‖ ^ 2)
      (fun M => ‖(f M.1 : ℂ)‖ ^ 2) (by
        intro B
        change ‖(f (e B) : ℂ)‖ ^ 2 = ‖(f (e B) : ℂ)‖ ^ 2
        rfl)
  have hcard := Fintype.card_congr ee
  simp only [Fintype.card_coe] at hcard
  have hsum' : (∑ B, ‖restrictFunction P Q T
        (fun L => (f (LinearMap.toMatrix' L) : ℂ)) B‖ ^ 2) =
      ∑ M ∈ s, ‖(f M : ℂ)‖ ^ 2 := by
    rw [hsum]
    exact (Finset.sum_subtype (p := fun M => M ∈ s) s
      (fun _ => Iff.rfl) (fun M => ‖(f M : ℂ)‖ ^ 2)).symm
  unfold l2NormSq at ⊢
  unfold avgOn at hbound
  rw [hsum', hcard]
  simpa [s] using hbound

end Grassmann.EKL

end
