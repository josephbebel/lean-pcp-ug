import Grassmann.Affine.ReedMuller.CoveredCubePolynomialAgreement
import Codes.ReedMuller.LowDegreeAgreement

/-!
# Low-degree list certificates from covered-cube agreement

This file turns the covered-cube form of robust Reed–Muller agreement
(`exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube`) into a
list-decoder certificate (`ListDecoderCertificate`) for the low-degree test, as used by the
Reed–Muller decodable PCP of Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with
polyloglog n queries via modular composition*.

Robust agreement gives a global polynomial that equals the local view on all but a `β` fraction
of flats. This global polynomial is heavy, hence belongs to a complete heavy list, and an
accepting sample whose value misses the list must read a local view different from it. So the
certificate has list error `β` rather than zero, which is what distinguishes this construction
from the zero-error hypothesis `LowDegreeExtraction`.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes.ReedMuller Probability Codes

open scoped BigOperators

noncomputable section

namespace CoveredCubeCertificate

variable {K Rand View : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand] [Fintype View] [Nonempty View]
variable {n d : ℕ}

/--
For a nonempty second coordinate, adding an independent dummy coordinate and
forgetting it preserves the event probability.
-/
theorem eventProb_prod_fst_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : A → Prop) :
    eventProb (fun sample : A × B => E sample.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro a
  by_cases ha : E a
  · unfold Probability.avg
    have hcard : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [ha, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [ha, Probability.avg]

/--
For a nonempty first coordinate, adding an independent dummy coordinate and
forgetting it preserves the event probability.
-/
theorem eventProb_prod_snd_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (E : B → Prop) :
    eventProb (fun sample : A × B => E sample.2) = eventProb E := by
  rw [eventProb_prod_eq_avg_left]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro b
  by_cases hb : E b
  · unfold Probability.avg
    have hcard : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hb, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hb, Probability.avg]

/--
Error decomposition for the plurality point decoder: the probability that `plurality x` differs
from the global polynomial at `x` is at most the average pairwise disagreement of the local views
plus the probability that a local view is not the global polynomial. At a bad point, a random
view either misses the plurality value or differs from the global polynomial there.
-/
theorem plurality_global_eval_error_le_pairDisagreement_add_badView
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        eventProb (fun view : View =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x view = a) ≤
          eventProb (fun view : View =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x view = plurality x)) :
    eventProb
        (fun x : Fin n → K => plurality x ≠ MvPolynomial.eval x globalPoly) ≤
      Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
        eventProb (fun view : View => localPoly view ≠ globalPoly) := by
  classical
  let Point := Fin n → K
  let badPoint : Point → Prop :=
    fun x => plurality x ≠ MvPolynomial.eval x globalPoly
  let localMissPlurality : Point × View → Prop :=
    fun sample =>
      Grassmann.Affine.ReedMullerExactification.pointValue localPoly sample.1 sample.2 ≠
        plurality sample.1
  let localMissGlobal : Point × View → Prop :=
    fun sample =>
      Grassmann.Affine.ReedMullerExactification.pointValue localPoly sample.1 sample.2 ≠
        MvPolynomial.eval sample.1 globalPoly
  have hbad_subset :
      ∀ sample : Point × View,
        badPoint sample.1 → localMissPlurality sample ∨ localMissGlobal sample := by
    intro sample hbad
    by_cases hplural :
        Grassmann.Affine.ReedMullerExactification.pointValue localPoly sample.1 sample.2 =
          plurality sample.1
    · right
      intro hglobal
      exact hbad (by
        rw [← hglobal, hplural])
    · left
      exact hplural
  have hprod :
      eventProb (fun sample : Point × View => badPoint sample.1) ≤
        eventProb localMissPlurality + eventProb localMissGlobal := by
    calc
      eventProb (fun sample : Point × View => badPoint sample.1)
          ≤ eventProb (fun sample : Point × View =>
              localMissPlurality sample ∨ localMissGlobal sample) :=
            eventProb_mono hbad_subset
      _ ≤ eventProb localMissPlurality + eventProb localMissGlobal :=
            eventProb_or_le localMissPlurality localMissGlobal
  have hplurality :
      eventProb localMissPlurality ≤
        Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly := by
    rw [eventProb_prod_eq_avg_right]
    exact
      Grassmann.Affine.ReedMullerExactification.avg_plurality_error_le_pointPairDisagreementAvg
        localPoly plurality hmax
  have hglobal :
      eventProb localMissGlobal ≤
        eventProb (fun view : View => localPoly view ≠ globalPoly) := by
    have hsubset :
        ∀ sample : Point × View,
          localMissGlobal sample → localPoly sample.2 ≠ globalPoly := by
      intro sample hmiss heq
      exact hmiss (by
        simp [Grassmann.Affine.ReedMullerExactification.pointValue, heq])
    calc
      eventProb localMissGlobal
          ≤ eventProb (fun sample : Point × View => localPoly sample.2 ≠ globalPoly) :=
            eventProb_mono hsubset
      _ = eventProb (fun view : View => localPoly view ≠ globalPoly) :=
            eventProb_prod_snd_eq (fun view : View => localPoly view ≠ globalPoly)
  calc
    eventProb
        (fun x : Fin n → K => plurality x ≠ MvPolynomial.eval x globalPoly)
        = eventProb (fun sample : Point × View => badPoint sample.1) := by
          exact (eventProb_prod_fst_eq badPoint).symm
    _ ≤ eventProb localMissPlurality + eventProb localMissGlobal :=
          hprod
    _ ≤
        Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
          eventProb (fun view : View => localPoly view ≠ globalPoly) := by
          nlinarith

/--
The decomposition in agreement form: the plurality decoder agrees with `globalPoly` with
probability at least `1 - (pairwise disagreement + Pr[localPoly S ≠ globalPoly])`.
-/
theorem lowDegreeAgreementProb_ge_one_sub_pairDisagreement_add_badView
    (localPoly : View → MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (globalPoly : MvPolynomial (Fin n) K)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        eventProb (fun view : View =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x view = a) ≤
          eventProb (fun view : View =>
            Grassmann.Affine.ReedMullerExactification.pointValue localPoly x view = plurality x)) :
    1 -
        (Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
          eventProb (fun view : View => localPoly view ≠ globalPoly)) ≤
      lowDegreeAgreementProb plurality globalPoly := by
  classical
  have herr :=
    plurality_global_eval_error_le_pairDisagreement_add_badView
      (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly) hmax
  have hcomp :=
    eventProb_not_eq_one_sub
      (fun x : Fin n → K => plurality x = MvPolynomial.eval x globalPoly)
  unfold lowDegreeAgreementProb
  rw [hcomp] at herr
  nlinarith

omit [Fintype K] [DecidableEq K] [Nonempty View] in
/--
If every accepted sample reads the value of its local view, and `globalPoly` lies in the
candidate list, then the probability of accepting with a value outside the list is at most the
probability that a local view differs from `globalPoly`.
-/
theorem outsideLowDegreeList_accept_prob_le_badView_of_mem
    (localPoly : View → MvPolynomial (Fin n) K)
    (B : (Fin n → K) → K)
    (point : Rand → Fin n → K) (viewOf : Rand → View)
    (accepts : Rand → Prop)
    (candidates : Finset (MvPolynomial (Fin n) K))
    (globalPoly : MvPolynomial (Fin n) K)
    (hmem : globalPoly ∈ candidates)
    (hacceptValue :
      ∀ R : Rand, accepts R →
        B (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      eventProb (fun R : Rand => localPoly (viewOf R) ≠ globalPoly) ≤
        eventProb (fun view : View => localPoly view ≠ globalPoly)) :
    eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B candidates R) ≤
      eventProb (fun view : View => localPoly view ≠ globalPoly) := by
  classical
  have hsubset :
      ∀ R : Rand,
        accepts R ∧ outsideLowDegreeList point B candidates R →
          localPoly (viewOf R) ≠ globalPoly := by
    intro R hR hlocal
    have hB := hacceptValue R hR.1
    have hout := hR.2 globalPoly hmem
    exact hout (by
      rw [hB]
      simp [Grassmann.Affine.ReedMullerExactification.pointValue, hlocal])
  exact (eventProb_mono hsubset).trans hviewMarginal

end CoveredCubeCertificate

open CoveredCubeCertificate

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n h d : ℕ}

/--
The low-degree list-decoder certificate built from covered-cube robust Reed–Muller agreement.
The list is a complete heavy list `H` at threshold `τ`. If `εPair` bounds the average pairwise
disagreement of the local views, `(εPair + ε) / (1 - d/|K|) ≤ β` where `ε` is the robust-soundness
error bound `R.errorBound` of the covered-cube vertex error, and `τ ≤ 1 - (εPair + β)`, the
certificate's list error is `β`.
-/
def listDecoderCertificateOfCoveredCubeAgreement
    [Fintype (Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d)]
    [Nonempty (Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)]
    (R : Grassmann.Affine.FiniteDifference.RobustReedMullerSoundness K n d)
    (localPoly :
      Grassmann.Affine.CarrierAffFlat K (Fin n → K) h →
        MvPolynomial (Fin n) K)
    (plurality : (Fin n → K) → K)
    (point : Rand → Fin n → K)
    (viewOf : Rand → Grassmann.Affine.CarrierAffFlat K (Fin n → K) h)
    (accepts : Rand → Prop)
    {τ εPair β listSizeBudget : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) plurality d τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hlocalDeg : ∀ S, (localPoly S).totalDegree ≤ d)
    (hmax :
      ∀ (x : Fin n → K) (a : K),
        eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = a) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              Grassmann.Affine.ReedMullerExactification.pointValue localPoly x S = plurality x))
    (hpair :
      Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly ≤ εPair)
    (hmarginal :
      eventProb (Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality) =
        eventProb
          (fun sample :
            Grassmann.Affine.CarrierAffFlat.CoveredCubeSample K (Fin n → K) h d =>
            Grassmann.Affine.FiniteDifference.fullDerivativeReject (d := d) plurality
              sample.toFull))
    (hcoveredBudget :
      (εPair + R.errorBound
        (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
          (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card K : ℝ)) ≤ β)
    (hτ : τ ≤ 1 - (εPair + β))
    (hacceptValue :
      ∀ R : Rand, accepts R →
        plurality (point R) =
          Grassmann.Affine.ReedMullerExactification.pointValue localPoly (point R) (viewOf R))
    (hviewMarginal :
      ∀ P : MvPolynomial (Fin n) K,
        eventProb (fun R : Rand => localPoly (viewOf R) ≠ P) ≤
          eventProb
            (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
              localPoly S ≠ P))
    (hcard : (H.candidates.card : ℝ) ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K := by
  classical
  let hex :=
    Grassmann.Affine.ReedMullerExactification.exists_globalPoly_badView_eventProb_le_of_pair_disagreement_and_polynomialCoveredCube
        (R := R) (localPoly := localPoly) (plurality := plurality)
        (hfield := hfield) (hlocalDegPoly := hlocalDeg)
        (hmax := hmax) (hpair := hpair) (hmarginal := hmarginal)
  let globalPoly := Classical.choose hex
  have hglobalSpec := Classical.choose_spec hex
  have hglobalDeg : globalPoly.totalDegree ≤ d := hglobalSpec.1
  have hbadRaw :
      eventProb
          (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
            localPoly S ≠ globalPoly) ≤
        (εPair + R.errorBound
          (Grassmann.Affine.ReedMullerExactification.coveredCubePolynomialVertexErrorSum
            (h := h) (d := d) localPoly plurality)) /
          (1 - (d : ℝ) / (Fintype.card K : ℝ)) := hglobalSpec.2
  have hbad :
      eventProb
          (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
            localPoly S ≠ globalPoly) ≤ β :=
    hbadRaw.trans hcoveredBudget
  have hagreeBase :
      1 -
          (Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
            eventProb
              (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
                localPoly S ≠ globalPoly)) ≤
        lowDegreeAgreementProb plurality globalPoly :=
    lowDegreeAgreementProb_ge_one_sub_pairDisagreement_add_badView
      (localPoly := localPoly) (plurality := plurality) (globalPoly := globalPoly)
      hmax
  have hagreeBudget :
      1 - (εPair + β) ≤
        1 -
          (Grassmann.Affine.ReedMullerExactification.pointPairDisagreementAvg localPoly +
            eventProb
              (fun S : Grassmann.Affine.CarrierAffFlat K (Fin n → K) h =>
                localPoly S ≠ globalPoly)) := by
    nlinarith
  have hheavy : τ ≤ lowDegreeAgreementProb plurality globalPoly :=
    hτ.trans (hagreeBudget.trans hagreeBase)
  have hmem : globalPoly ∈ H.candidates :=
    H.complete globalPoly hglobalDeg hheavy
  have houtside :
      eventProb (fun R : Rand =>
          accepts R ∧ outsideLowDegreeList point plurality H.candidates R) ≤ β := by
    exact
      (outsideLowDegreeList_accept_prob_le_badView_of_mem
        (localPoly := localPoly) (B := plurality) (point := point) (viewOf := viewOf)
        (accepts := accepts) (candidates := H.candidates) (globalPoly := globalPoly)
        hmem hacceptValue (hviewMarginal globalPoly)).trans hbad
  exact H.toListDecoderCertificate point accepts houtside hcard

end

end ReedMuller
end PCP.DHK
