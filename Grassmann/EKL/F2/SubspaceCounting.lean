import Grassmann.EKL.F1.MapOrderCounting
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Counting subspaces of a finite vector space

Bounds on the number of subspaces of a given dimension or codimension in a finite-dimensional
space `E` over a finite field: at most `q^{dim E · k}` subspaces of dimension `k`
(`submodule_finrank_card_le`), of codimension `k` (`quotient_finrank_card_le`), and at most
`q^{dim E · (dim E - k)}` of dimension `k` (`submodule_finrank_card_le_complement`).  A subspace
is encoded by a basis, viewed as an injective linear map from `K^k`; the codimension bound is
transported through the dual annihilator.  These are the counts used in the proof of
Lemma 5.5 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of
linear maps*.
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- The linear map `K^k → E` sending the standard basis to a chosen basis of the `k`-dimensional
subspace `P`; its range is `P`. -/
private noncomputable def coordinateMap (k : ℕ)
    (P : {P : Submodule K E // Module.finrank K P = k}) :
    (Fin k → K) →ₗ[K] E :=
  P.1.subtype.comp
    ((Module.finBasisOfFinrankEq K P.1 P.2).equivFun.symm).toLinearMap

theorem submodule_finrank_card_le (k : ℕ) :
    Nat.card {P : Submodule K E // Module.finrank K P = k} ≤
      Nat.card K ^ (Module.finrank K E * k) := by
  let bE := Module.Free.chooseBasis K E
  letI := FiniteDimensional.fintypeBasisIndex bE
  letI : Finite E := Finite.of_injective bE.equivFun bE.equivFun.injective
  let bQ := Pi.basisFun K (Fin k)
  letI : Finite ((Fin k → K) →ₗ[K] E) :=
    Finite.of_injective (bQ.constr K).symm (bQ.constr K).symm.injective
  have hcoord : Function.Injective (coordinateMap (K := K) (E := E) k) := by
    intro P Q h
    apply Subtype.ext
    have hrP : LinearMap.range (coordinateMap k P) = P.1 := by
      rw [coordinateMap, LinearMap.range_comp]
      rw [LinearEquiv.range]
      rw [Submodule.map_subtype_top]
    have hrQ : LinearMap.range (coordinateMap k Q) = Q.1 := by
      rw [coordinateMap, LinearMap.range_comp]
      rw [LinearEquiv.range]
      rw [Submodule.map_subtype_top]
    rw [← hrP, ← hrQ, h]
  have hcard := Nat.card_le_card_of_injective
    (coordinateMap (K := K) (E := E) k) hcoord
  have hmaps : Nat.card ((Fin k → K) →ₗ[K] E) =
      Nat.card E ^ Nat.card (Fin k) := by
    calc
      Nat.card ((Fin k → K) →ₗ[K] E) = Nat.card ((Fin k) → E) :=
        Nat.card_congr (bQ.constr K).toEquiv.symm
      _ = Nat.card E ^ Nat.card (Fin k) := Nat.card_fun
  calc
    Nat.card {P : Submodule K E // Module.finrank K P = k} ≤
        Nat.card ((Fin k → K) →ₗ[K] E) := hcard
    _ = Nat.card E ^ Nat.card (Fin k) := hmaps
    _ = Nat.card K ^ (Module.finrank K E * k) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E)]
      simp [Nat.pow_mul]

theorem quotient_finrank_card_le (k : ℕ) :
    Nat.card {P : Submodule K E // Module.finrank K (E ⧸ P) = k} ≤
      Nat.card K ^ (Module.finrank K E * k) := by
  let bE' := Module.Free.chooseBasis K (Module.Dual K E)
  letI := FiniteDimensional.fintypeBasisIndex bE'
  letI : Finite (Module.Dual K E) :=
    Finite.of_injective bE'.equivFun bE'.equivFun.injective
  letI : Fintype (Module.Dual K E) := Fintype.ofFinite _
  letI : Finite (Submodule K (Module.Dual K E)) :=
    Finite.of_injective (fun P : Submodule K (Module.Dual K E) => (P : Set (Module.Dual K E)))
      SetLike.coe_injective
  let annihilatorMap :
      {P : Submodule K E // Module.finrank K (E ⧸ P) = k} →
        {Q : Submodule K (Module.Dual K E) // Module.finrank K Q = k} :=
    fun P => ⟨P.1.dualAnnihilator, by
      have hq := Submodule.finrank_quotient_add_finrank P.1
      have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq P.1
      omega⟩
  have hinj : Function.Injective annihilatorMap := by
    intro P Q h
    apply Subtype.ext
    have hann : P.1.dualAnnihilator = Q.1.dualAnnihilator :=
      congrArg Subtype.val h
    have hdouble := congrArg
      (fun R : Submodule K (Module.Dual K E) => R.dualAnnihilator) hann
    rw [Subspace.dualAnnihilator_dualAnnihilator_eq,
      Subspace.dualAnnihilator_dualAnnihilator_eq] at hdouble
    exact (Module.mapEvalEquiv K E).injective hdouble
  have hcard := Nat.card_le_card_of_injective annihilatorMap hinj
  calc
    Nat.card {P : Submodule K E // Module.finrank K (E ⧸ P) = k} ≤
        Nat.card {Q : Submodule K (Module.Dual K E) // Module.finrank K Q = k} := hcard
    _ ≤ Nat.card K ^ (Module.finrank K (Module.Dual K E) * k) :=
      submodule_finrank_card_le (K := K) (E := Module.Dual K E) k
    _ = Nat.card K ^ (Module.finrank K E * k) := by
      rw [Subspace.dual_finrank_eq]

theorem submodule_finrank_card_le_complement (k : ℕ)
    (hk : k ≤ Module.finrank K E) :
    Nat.card {P : Submodule K E // Module.finrank K P = k} ≤
      Nat.card K ^ (Module.finrank K E * (Module.finrank K E - k)) := by
  let bE := Module.Free.chooseBasis K E
  letI := FiniteDimensional.fintypeBasisIndex bE
  letI : Finite E := Finite.of_injective bE.equivFun bE.equivFun.injective
  letI : Fintype E := Fintype.ofFinite _
  letI : Finite (Submodule K E) :=
    Finite.of_injective (fun P : Submodule K E => (P : Set E)) SetLike.coe_injective
  let complementMap :
      {P : Submodule K E // Module.finrank K P = k} →
        {Q : Submodule K E // Module.finrank K (E ⧸ Q) =
          Module.finrank K E - k} :=
    fun P => ⟨P.1, by
      have hq := Submodule.finrank_quotient_add_finrank P.1
      omega⟩
  have hinj : Function.Injective complementMap := by
    intro P Q h
    apply Subtype.ext
    exact congrArg (fun R : {Q : Submodule K E // Module.finrank K (E ⧸ Q) =
      Module.finrank K E - k} => R.1) h
  have hcard := Nat.card_le_card_of_injective complementMap hinj
  calc
    Nat.card {P : Submodule K E // Module.finrank K P = k} ≤
        Nat.card {Q : Submodule K E // Module.finrank K (E ⧸ Q) =
          Module.finrank K E - k} := hcard
    _ ≤ Nat.card K ^ (Module.finrank K E * (Module.finrank K E - k)) :=
      quotient_finrank_card_le (K := K) (E := E) (Module.finrank K E - k)

noncomputable instance submoduleFinite [Finite E] : Finite (Submodule K E) :=
  Finite.of_injective (fun P : Submodule K E => (P : Set E)) SetLike.coe_injective

noncomputable instance submoduleLocallyFiniteOrder [Finite E] :
    LocallyFiniteOrder (Submodule K E) :=
  LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)

end Grassmann.EKL
