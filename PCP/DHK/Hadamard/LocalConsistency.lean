import PCP.DHK.Hadamard.FullVerifierSoundness

/-!
# Local consistency term for folded Hadamard QF soundness

This file formalizes the second half of the proof of DHK Lemma 6.12 (soundness of the
quadratic-Hadamard (QF, printed QH) identities against linear candidates).
After a bad global linear candidate fails one of the QF identities, a full
verifier sample can still accept only if the sampled local linear answer
disagrees with that candidate on the QF query points while agreeing at the
consistency point `x₁`. Since the consistency parameter is uniform on the
sampled plane, this event has probability at most `1 / |F|` whenever the
local plane answer is not the candidate restriction.
-/

namespace PCP.DHK
namespace Hadamard
open Probability Codes.Hadamard

open scoped BigOperators

noncomputable section

variable {ι F Rand : Type*} {m : ℕ}

/--
If a sampled local plane-linear answer differs from a fixed global linear
candidate on that plane, then the chance that they agree at the random
consistency point is at most `1 / |F|`.

This is the finite-plane consistency estimate used in the proof of DHK Lemma 6.12 after
conditioning on the sampled subspace.
-/
theorem linTestLocalOracle_candidateAgreement_of_planeNe_eventProb_le_inv_card
    [Field F] [Fintype F] [DecidableEq F]
    (A : HadLintest.LinTestOracle F m)
    (g : HadLintest.HadAmbient F m →ₗ[F] F) :
    eventProb (fun R : HadLintest.LinTestSample F m =>
        A R.view R.t = g R.query ∧
          A R.view ≠ g.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y))
      ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  let V := HadLintest.HadAmbient F m
  let T := HadLintest.HadPlaneParam F
  have : Nonempty V := ⟨0⟩
  let E : (V × V) × T → Prop :=
    fun R =>
      A R.1 R.2 = g (HadLintest.LinTestSample.planeLinearMap R.1.1 R.1.2 R.2) ∧
        A R.1 ≠ g.comp (HadLintest.LinTestSample.planeLinearMap R.1.1 R.1.2)
  have hprod : eventProb E ≤ 1 / (Fintype.card F : ℝ) := by
    refine eventProb_prod_le_of_right_fiber_bound
      (A := V × V) (B := T) E ?_
    intro zy
    by_cases hne : A zy ≠ g.comp (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2)
    · let d : T →ₗ[F] F :=
        A zy - g.comp (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2)
      have hd : d ≠ 0 := by
        intro hd0
        apply hne
        apply LinearMap.ext
        intro t
        have ht := congrArg (fun L : T →ₗ[F] F => L t) hd0
        have ht_raw :
            (A zy) t -
              g ((HadLintest.LinTestSample.planeLinearMap zy.1 zy.2) t) = 0 := by
          simpa only [d, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] using ht
        have ht0 :
            (A zy - g.comp (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2)) t =
              0 := by
          rw [LinearMap.sub_apply, LinearMap.comp_apply]
          exact ht_raw
        exact sub_eq_zero.mp ht0
      rcases (show ∃ t₀ : T, d t₀ ≠ 0 from by
        by_contra hnone
        apply hd
        apply LinearMap.ext
        intro t
        by_contra ht
        exact hnone ⟨t, ht⟩) with ⟨t₀, ht₀⟩
      have hevent :
          (fun t : T => E (zy, t)) = (fun t : T => d t = 0) := by
        funext t
        apply propext
        constructor
        · intro h
          dsimp [E] at h
          change A zy t - g (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0
          exact sub_eq_zero.mpr h.1
        · intro h
          refine ⟨?_, hne⟩
          change A zy t - g (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0 at h
          exact sub_eq_zero.mp h
      rw [hevent]
      exact le_of_eq
        (HadLintest.linearMapFiber_eventProb
          (K := F) (V := T) (f := d) (x₀ := t₀) ht₀ 0)
    · have hevent : (fun t : T => E (zy, t)) = (fun _t : T => False) := by
        funext t
        apply propext
        constructor
        · intro h
          exact hne h.2
        · intro h
          exact False.elim h
      rw [hevent]
      simp
  let e : HadLintest.LinTestSample F m ≃ (V × V) × T :=
    { toFun := fun R => ((R.z, R.y), R.t)
      invFun := fun R => { z := R.1.1, y := R.1.2, t := R.2 }
      left_inv := by
        intro R
        cases R
        rfl
      right_inv := by
        intro R
        rcases R with ⟨⟨z, y⟩, t⟩
        rfl }
  have hequiv :
      eventProb (fun R : HadLintest.LinTestSample F m =>
          A R.view R.t = g R.query ∧
            A R.view ≠ g.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y))
        =
      eventProb E := by
    exact eventProb_equiv e
      (fun R : HadLintest.LinTestSample F m =>
        A R.view R.t = g R.query ∧
          A R.view ≠ g.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y))
      E
      (fun R => by
        rfl)
  exact hequiv.trans_le hprod

/--
Full-verifier form of the local consistency estimate.

If every accepting, candidate-explained, QF-view-disagreement sample forces
the sampled plane oracle to differ from the candidate restriction, then that
disagreement event has probability at most `1 / |F|`.
-/
theorem foldedConcreteCandidateQFViewDisagree_prob_le_inv_card_of_planeMismatch
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    {δ : ℝ}
    {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hPlaneMismatch :
      ∀ R, FullAccept R →
        foldedConcreteFullVerifierObserved (m := m) f R =
          foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
        foldedConcreteCandidateQFViewDisagrees
          (F := F) (m := m) (Rand := Rand) coord i V inst localView R →
        A R.lintest.view ≠
          i.1.comp
            (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        FullAccept R ∧
          foldedConcreteFullVerifierObserved (m := m) f R =
            foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
          foldedConcreteCandidateQFViewDisagrees
            (F := F) (m := m) (Rand := Rand) coord i V inst localView R)
      ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hsubset :
      ∀ R : FoldedConcreteQFVerifierSample ι F m Rand,
        FullAccept R ∧
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Rand) coord i V inst localView R →
          A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y) := by
    intro R hR
    refine ⟨?_, hPlaneMismatch R hR.1 hR.2.1 hR.2.2⟩
    have hlin := hFullAccept_lintest R hR.1
    dsimp [HadLintest.linTestAccepts, HadLintest.LinTestSample.oracleValue] at hlin
    calc
      A R.lintest.view R.lintest.t = f R.lintest.query := hlin
      _ = i.1 R.lintest.query := by
        simpa [foldedConcreteFullVerifierObserved,
          foldedConcreteFullVerifierCandidateValue,
          FoldedConcreteQFVerifierSample.lintest] using hR.2.1
  have hmono :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          FullAccept R ∧
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Rand) coord i V inst localView R)
        ≤
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :=
    eventProb_mono hsubset
  have hproj :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
        =
      eventProb (fun R : HadLintest.LinTestSample F m =>
          A R.view R.t = i.1 R.query ∧
            A R.view ≠ i.1.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y)) := by
    simpa [FoldedConcreteQFVerifierSample, FoldedConcreteQFVerifierSample.lintest]
      using
        eventProb_prod_fst_eq
          (A := HadLintest.LinTestSample F m)
          (B := ((ι → F) × (ι → F)) × Rand)
          (fun R : HadLintest.LinTestSample F m =>
            A R.view R.t = i.1 R.query ∧
              A R.view ≠ i.1.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y))
  exact hmono.trans
    (hproj.trans_le
      (linTestLocalOracle_candidateAgreement_of_planeNe_eventProb_le_inv_card
        (F := F) (m := m) A i.1))

/--
Full-verifier local-bad consistency estimate for a selected candidate.

Any local-bad event that implies both consistency-point agreement with the
candidate and a mismatch between the sampled plane oracle and the candidate
restriction has probability at most `1 / |F|`.
-/
theorem foldedConcreteLocalBad_prob_le_inv_card_of_planeMismatch
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    {δ : ℝ}
    {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hLocalPlaneMismatch :
      ∀ R, LocalBad R →
        A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
          A R.lintest.view ≠
            i.1.comp
              (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    eventProb LocalBad ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hmono :
      eventProb LocalBad ≤
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :=
    eventProb_mono hLocalPlaneMismatch
  have hproj :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
        =
      eventProb (fun R : HadLintest.LinTestSample F m =>
          A R.view R.t = i.1 R.query ∧
            A R.view ≠ i.1.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y)) := by
    simpa [FoldedConcreteQFVerifierSample, FoldedConcreteQFVerifierSample.lintest]
      using
        eventProb_prod_fst_eq
          (A := HadLintest.LinTestSample F m)
          (B := ((ι → F) × (ι → F)) × Rand)
          (fun R : HadLintest.LinTestSample F m =>
            A R.view R.t = i.1 R.query ∧
              A R.view ≠ i.1.comp (HadLintest.LinTestSample.planeLinearMap R.z R.y))
  exact hmono.trans
    (hproj.trans_le
      (linTestLocalOracle_candidateAgreement_of_planeNe_eventProb_le_inv_card
        (F := F) (m := m) A i.1))

/--
List-level Hadamard bad-event bound with the local consistency term bounded
by the plane-mismatch estimate.

This is the bad-candidate part of DHK Lemma 6.10 (distributional soundness of the Hadamard
verifier): outside-list cost `2δ`, bad candidates cost
`2 / |F| + 1 / |F|`, good-candidate collisions cost the Hadamard distance
term, and the remaining good local-view events are left as the explicit
`LocalBad` budget.
-/
theorem foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidatePlaneConsistency
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateViewAccepts :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R) V inst R)
    (hBadCandidateBranch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          foldedConcreteCandidateVector coord i ≠
              quadraticHadamardVector
                (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
            ∃ π : Proof,
              ¬ V.validProof inst π ∧
                foldedConcreteCandidateVector coord i =
                  quadraticHadamardVector (V.proofVector π))
    (hBadPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Rand) coord i V inst (localView i) R →
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) *
          (2 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  refine
    foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateQFLinearSoundness
      (F := F) (m := m) (Rand := Rand) coord V inst f A hf hm hδ_pos
      hδ_le_one hfield_power hDir FullAccept Good LocalBad localView
      hFullAccept_lintest hBadCandidateViewAccepts hBadCandidateBranch ?_
      hLocal ?_ hδLocal_nonneg
  · intro i hi
    exact
      foldedConcreteCandidateQFViewDisagree_prob_le_inv_card_of_planeMismatch
        (F := F) (m := m) (Rand := Rand) (coord := coord) V inst A i FullAccept
        (localView i) hFullAccept_lintest (hBadPlaneMismatch i hi)
  · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

end

end Hadamard
end PCP.DHK
