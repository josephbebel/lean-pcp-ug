import PCP.DHK.SubspaceAgreement.LocalAffine
import Grassmann.Affine.Sampler.Incidence
import Grassmann.Affine.Flat.Quadrilateral

/-!
# Affine Grassmannian samplers for the Hadamard linearity test

This file connects the affine Grassmannian of `Grassmann.Affine` (affine `h`-flats
`CarrierAffFlat K V h`, each given by an `h`-dimensional direction and a coset of it) to the
local-affine interface `PCP.DHK.SubspaceAgreement.LocalAffine` used for the Hadamard linearity
test (`HadLintest`) of Dinur–Harsha–Kindler (DHK):

* affine flats give an `AffineSubspaceSampler` (`carrierAffineSubspaceSampler`);
* sampling a flat and then a point on it dominates the uniform point distribution
  (`sampler_pointMarginalDomination`);
* exact agreement of local affine answers on adjacent flats, together with the normalization
  `0 ↦ 0` of a Hadamard word, glues the local answers to one global linear map
  (`exists_global_linear_of_exact_adjacent_agreement_of_zero`), which gives
  `LocalAffineStitchingData`.

The Moshkovitz–Raz stitching theorem for approximate agreement is not proved here.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

open Grassmann.Affine

variable {K V : Type*}

section CarrierSampler

variable [Field K] [AddCommGroup V] [Module K V] {h : ℕ}

/--
The affine-Grassmann subspace sampler: views are affine `h`-flats `S`, and the fiber over `S` is
the coset of its direction `S.dir` based at the representative `CarrierAffFlat.rep S`.
-/
def carrierAffineSubspaceSampler (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (h : ℕ) : AffineSubspaceSampler K V (CarrierAffFlat K V h) where
  base := fun S => CarrierAffFlat.rep S
  direction := fun S => S.dir.carrier

namespace carrierAffineSubspaceSampler

omit [Field K] [AddCommGroup V] [Module K V] in
@[simp]
theorem base_apply [Field K] [AddCommGroup V] [Module K V] (S : CarrierAffFlat K V h) :
    (carrierAffineSubspaceSampler K V h).base S = CarrierAffFlat.rep S := rfl

omit [Field K] [AddCommGroup V] [Module K V] in
@[simp]
theorem direction_apply [Field K] [AddCommGroup V] [Module K V]
    (S : CarrierAffFlat K V h) :
    (carrierAffineSubspaceSampler K V h).direction S = S.dir.carrier := rfl

end carrierAffineSubspaceSampler

/-- `x` lies in the flat `S` if and only if `x - rep S` lies in the direction of `S`. -/
theorem mem_carrier_iff_sub_rep_mem (S : CarrierAffFlat K V h) (x : V) :
    x ∈ S.carrier ↔ x - Grassmann.Affine.CarrierAffFlat.rep S ∈ S.dir.carrier := by
  constructor
  · intro hx
    have hmk :
        Submodule.Quotient.mk (p := S.dir.carrier) x =
          Submodule.Quotient.mk (p := S.dir.carrier)
            (Grassmann.Affine.CarrierAffFlat.rep S) :=
      hx.trans (Grassmann.Affine.CarrierAffFlat.mk_rep S).symm
    exact (Submodule.Quotient.eq (p := S.dir.carrier)).mp hmk
  · intro hx
    have hmk :
        Submodule.Quotient.mk (p := S.dir.carrier) x =
          Submodule.Quotient.mk (p := S.dir.carrier)
            (Grassmann.Affine.CarrierAffFlat.rep S) :=
      (Submodule.Quotient.eq (p := S.dir.carrier)).mpr hx
    exact hmk.trans (Grassmann.Affine.CarrierAffFlat.mk_rep S)

/--
The sampler fiber over an affine flat is equivalent to the point set of that flat.
-/
def samplerFiberEquivPointSet (S : CarrierAffFlat K V h) :
    AffineCoset (K := K) (Grassmann.Affine.CarrierAffFlat.rep S) S.dir.carrier ≃
      S.PointSet where
  toFun x := ⟨x.1, (mem_carrier_iff_sub_rep_mem S x.1).2 x.2⟩
  invFun x := ⟨x.1, (mem_carrier_iff_sub_rep_mem S x.1).1 x.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/--
The randomness of `carrierAffineSubspaceSampler` (a flat and a point of its fiber) is equivalent
to the view-first incidence sample of `CarrierAffFlat.incidence`.
-/
def samplerRandEquivViewSample :
    (carrierAffineSubspaceSampler K V h).Rand ≃
      (Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).ViewSample where
  toFun R := ⟨R.1, ⟨R.2.1, (mem_carrier_iff_sub_rep_mem R.1 R.2.1).2 R.2.2⟩⟩
  invFun R := ⟨R.1, ⟨R.2.1, (mem_carrier_iff_sub_rep_mem R.1 R.2.1).1 R.2.2⟩⟩
  left_inv R := by
    cases R with
    | mk S x =>
      cases x
      rfl
  right_inv R := by
    cases R with
    | mk S x =>
      cases x
      rfl

@[simp]
theorem samplerRandEquivViewSample_point (R : (carrierAffineSubspaceSampler K V h).Rand) :
    (Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).viewSamplePoint
        (samplerRandEquivViewSample (K := K) (V := V) (h := h) R) =
      (carrierAffineSubspaceSampler K V h).point R := rfl

/--
For every event `A` of the sample and `E` of points, the probability that `A` holds and the
sampled point satisfies `E` is at most the uniform probability of `E`.
-/
theorem sampler_pointMarginalDomination
    [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Nonempty (Grassmann.Affine.CarrierAffFlat.Through (K := K) (V := V) x h)]
    (basePoint : V)
    (A : (carrierAffineSubspaceSampler K V h).Rand → Prop)
    (E : V → Prop) :
    eventProb (fun R : (carrierAffineSubspaceSampler K V h).Rand =>
        A R ∧ E ((carrierAffineSubspaceSampler K V h).point R)) ≤
      eventProb E := by
  classical
  let e := samplerRandEquivViewSample (K := K) (V := V) (h := h)
  let A' :
      (Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).ViewSample → Prop :=
    fun R => A (e.symm R)
  have heq :
      eventProb (fun R : (carrierAffineSubspaceSampler K V h).Rand =>
          A R ∧ E ((carrierAffineSubspaceSampler K V h).point R)) =
        eventProb
          (fun R :
              (Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).ViewSample =>
            A' R ∧
              E ((Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).viewSamplePoint R)) := by
    exact eventProb_equiv e
      (fun R : (carrierAffineSubspaceSampler K V h).Rand =>
        A R ∧ E ((carrierAffineSubspaceSampler K V h).point R))
      (fun R :
          (Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).ViewSample =>
        A' R ∧
          E ((Grassmann.Affine.CarrierAffFlat.incidence (K := K) (V := V) h).viewSamplePoint R))
      (by
        intro R
        simp [A', e])
  rw [heq]
  exact Grassmann.Affine.CarrierAffFlat.pointMarginalDomination
    (K := K) (V := V) (d := h) basePoint A' E

end CarrierSampler

section LocalAnswers

variable [Field K] [AddCommGroup V] [Module K V] {h : ℕ}

/--
Affine functionals on the affine flats, viewed as local affine answers of
`carrierAffineSubspaceSampler`.
-/
def localAffineAnswers
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S) :
    LocalAffineAnswers (carrierAffineSubspaceSampler K V h) where
  const := fun S => (P S).const
  linear := fun S => (P S).linear

@[simp]
theorem localAffineAnswers_const
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S)
    (S : CarrierAffFlat K V h) :
    (localAffineAnswers (K := K) (V := V) (h := h) P).const S = (P S).const := rfl

@[simp]
theorem localAffineAnswers_linear
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S)
    (S : CarrierAffFlat K V h) :
    (localAffineAnswers (K := K) (V := V) (h := h) P).linear S = (P S).linear := rfl

/--
The value of the local answer at a sample equals the evaluation of the affine functional at the
sampled point.
-/
theorem localAffineAnswers_value_eq_evalAt
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S)
    (R : (carrierAffineSubspaceSampler K V h).Rand) :
    (localAffineAnswers (K := K) (V := V) (h := h) P).value R =
      (P R.1).evalAt R.2.1
        ((mem_carrier_iff_sub_rep_mem R.1 R.2.1).2 R.2.2) := by
  unfold localAffineAnswers LocalAffineAnswers.value affineFunctionalOnCoset
    Grassmann.Affine.CarrierAffFlat.AffineFunctional.evalAt
  rfl

end LocalAnswers

section ExactLinearStitching

variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {h : ℕ}

/--
For `2 ≤ h ≤ dim V`, if affine functionals on the affine `h`-flats agree exactly on adjacent
flats and vanish at the origin, then there is a global linear map `L` with
`(P S).evalAt x = L x` for every flat `S` and every `x ∈ S`.
-/
theorem exists_global_linear_of_exact_adjacent_agreement_of_zero
    (h2 : 2 ≤ h) (hV : h ≤ Module.finrank K V)
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S)
    (hagree : Grassmann.Affine.CarrierAffFlat.AdjacentPointAgreement P)
    (hzero :
      ∀ (S : CarrierAffFlat K V h) (h0 : (0 : V) ∈ S.carrier),
        (P S).evalAt 0 h0 = 0) :
    ∃ L : V →ₗ[K] K,
      ∀ (S : CarrierAffFlat K V h) (x : V) (hx : x ∈ S.carrier),
        (P S).evalAt x hx = L x := by
  rcases Grassmann.Affine.CarrierAffFlat.exists_global_affine_of_exact_adjacent_agreement_of_two_le
      (K := K) (V := V) h2 hV P hagree with
    ⟨L, c, hLc⟩
  have : Nonempty (Grassmann.Affine.LinFlat K V h) :=
    Grassmann.Affine.CarrierAffFlat.nonempty_linFlat_of_le_finrank (K := K) (V := V) hV
  let W : Grassmann.Affine.LinFlat K V h :=
    Classical.choice (inferInstance : Nonempty (Grassmann.Affine.LinFlat K V h))
  let S0 : CarrierAffFlat K V h :=
    Grassmann.Affine.CarrierAffFlat.throughFlat (K := K) (V := V) 0 W
  have hc_zero : c = 0 := by
    have hnorm :=
      hzero S0 (Grassmann.Affine.CarrierAffFlat.mem_throughFlat_self (K := K) (V := V) 0 W)
    have hglobal :=
      hLc S0 0
        (Grassmann.Affine.CarrierAffFlat.mem_throughFlat_self (K := K) (V := V) 0 W)
    rw [hglobal] at hnorm
    simpa using hnorm
  refine ⟨L, ?_⟩
  intro S x hx
  rw [hLc S x hx, hc_zero]
  simp

/--
Under the hypotheses of `exists_global_linear_of_exact_adjacent_agreement_of_zero`, the local
answers admit `LocalAffineStitchingData`, with the glued global linear map for every view.
-/
def localAffineStitchingDataOfExactAdjacentAgreement
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    (basePoint : V)
    (h2 : 2 ≤ h) (hV : h ≤ Module.finrank K V)
    (P : ∀ S : CarrierAffFlat K V h, Grassmann.Affine.CarrierAffFlat.AffineFunctional S)
    (B : V → K)
    (candidates : Finset (V →ₗ[K] K))
    (hagree : Grassmann.Affine.CarrierAffFlat.AdjacentPointAgreement P)
    (hzero :
      ∀ (S : CarrierAffFlat K V h) (h0 : (0 : V) ∈ S.carrier),
        (P S).evalAt 0 h0 = 0) :
    LocalAffineStitchingData
      (carrierAffineSubspaceSampler K V h)
      (localAffineAnswers (K := K) (V := V) (h := h) P)
      B
      candidates := by
  classical
  haveI : Nonempty (Grassmann.Affine.LinFlat K V h) :=
    Grassmann.Affine.CarrierAffFlat.nonempty_linFlat_of_le_finrank (K := K) (V := V) hV
  haveI : Nonempty (CarrierAffFlat K V h) :=
    ⟨Grassmann.Affine.CarrierAffFlat.throughFlat (K := K) (V := V) basePoint
      (Classical.choice (inferInstance : Nonempty (Grassmann.Affine.LinFlat K V h)))⟩
  haveI : ∀ x : V,
      Nonempty (Grassmann.Affine.CarrierAffFlat.Through (K := K) (V := V) x h) := by
    intro x
    exact ⟨(Grassmann.Affine.CarrierAffFlat.throughEquivLinFlat (K := K) (V := V) x h).symm
      (Classical.choice (inferInstance : Nonempty (Grassmann.Affine.LinFlat K V h)))⟩
  let hstitch := exists_global_linear_of_exact_adjacent_agreement_of_zero
      (K := K) (V := V) h2 hV P hagree hzero
  let L : V →ₗ[K] K := Classical.choose hstitch
  have hL :
      ∀ (S : CarrierAffFlat K V h) (x : V) (hx : x ∈ S.carrier),
        (P S).evalAt x hx = L x :=
    Classical.choose_spec hstitch
  refine
    { globalOfView := fun _S => L
      local_eq_global_on_accept := ?_
      pointMarginalDomination := ?_ }
  · intro R _hacc
    rw [localAffineAnswers_value_eq_evalAt (K := K) (V := V) (h := h) P R]
    exact hL R.1 R.2.1 ((mem_carrier_iff_sub_rep_mem R.1 R.2.1).2 R.2.2)
  · intro g E
    by_cases hLg : L = g
    · simp [hLg]
      have hle := sampler_pointMarginalDomination
        (K := K) (V := V) (h := h) basePoint
        (fun R : (carrierAffineSubspaceSampler K V h).Rand =>
          (localAffineAnswers (K := K) (V := V) (h := h) P).accepts B R ∧
            outsideLinearList (carrierAffineSubspaceSampler K V h).point B candidates R)
        E
      have hsubset :
          ∀ R : (carrierAffineSubspaceSampler K V h).Rand,
            (localAffineAnswers (K := K) (V := V) (h := h) P).accepts B R ∧
                outsideLinearList (carrierAffineSubspaceSampler K V h).point B candidates R ∧
                  E ((carrierAffineSubspaceSampler K V h).point R) →
              ((localAffineAnswers (K := K) (V := V) (h := h) P).accepts B R ∧
                  outsideLinearList (carrierAffineSubspaceSampler K V h).point B candidates R) ∧
                E ((carrierAffineSubspaceSampler K V h).point R) := by
        intro R hR
        exact ⟨⟨hR.1, hR.2.1⟩, hR.2.2⟩
      exact (eventProb_mono hsubset).trans hle
    · have hevent :
          (fun R : (carrierAffineSubspaceSampler K V h).Rand =>
            (localAffineAnswers (K := K) (V := V) (h := h) P).accepts B R ∧
              outsideLinearList (carrierAffineSubspaceSampler K V h).point B candidates R ∧
                L = g ∧ E ((carrierAffineSubspaceSampler K V h).point R)) =
            (fun _R : (carrierAffineSubspaceSampler K V h).Rand => False) := by
        funext R
        apply propext
        constructor
        · intro hR
          exact hLg hR.2.2.1
        · intro hfalse
          exact False.elim hfalse
      rw [hevent, eventProb_false]
      exact eventProb_nonneg E
end ExactLinearStitching

end HadLintest

end

end PCP.DHK
