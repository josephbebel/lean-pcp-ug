import Games.FeigeKilian.Explicit.MGG

/-!
# Feige--Kilian: the Section 4 seed-success bound for the MGG lift

The 8-regular Margulis--Gabber--Galil (MGG) lift of `Games.FeigeKilian.Explicit.MGG` is an
explicit graph for the construction of Section 5.  This file combines its `Y`-softness with
parameter `r` and the degree bound `8` of its orientation-game support with the Section 4 theorem
on clever verifiers driven by `b` random seed bits.  The result is a lower bound on the fraction of
seeds for which some fixed clever strategy is accepted.  No random-regular-graph hypothesis is
used.
-/

namespace Games.FeigeKilian
section
open Probability

noncomputable section

open Classical
open PCP.DinurReingold

private noncomputable instance mggLVtxLinearOrder (m : ℕ) [NeZero m] :
    LinearOrder (MGGLift.LVtx m) := by
  let eV : MGGLift.LVtx m ≃ Fin (Fintype.card (MGGLift.LVtx m)) :=
    Fintype.equivFin _
  exact LinearOrder.lift' eV eV.injective

private noncomputable instance mggLVtxSumLinearOrder (m : ℕ) [NeZero m] :
    LinearOrder (MGGLift.LVtx m ⊕ MGGLift.LVtx m) := by
  let eV : (MGGLift.LVtx m ⊕ MGGLift.LVtx m) ≃
      Fin (Fintype.card (MGGLift.LVtx m ⊕ MGGLift.LVtx m)) :=
    Fintype.equivFin _
  exact LinearOrder.lift' eV eV.injective

/-- The Section 4 seed-success bound for the orientation game on the MGG lift with parameter
`r ≥ 13`.  For a clever verifier whose `b ≤ c log₂ n` seed bits generate questions through
`question`, with at most `ell` question slots `phase₁`, `phase₂` per prover (`m` is the number of
slots of the question generator), there is a clever strategy accepted on at least a
`1 / (∑_{j ≤ K} choose (|phase₁| + |phase₂|) j) · (1 / (8 ell))^K` fraction of the seeds.  The
parameters satisfy `k = n^ε / (2 ell) > 0`, `φ = (1 + log₂ ell) / log₂ n < ε`,
`⌊c / (ε - φ)⌋ ≤ K`, `2 ell k ≤ r` and `8 ell ≤ r`. -/
theorem mgg_orientation_game_seed_bits_success_mass_lower_bound_of_linear_budget
    (r : ℕ) [NeZero r] (hr : 13 ≤ r)
    {m b K ell : ℕ}
    (phase₁ phase₂ : Finset (Fin m))
    (question : (Fin b → Bool) → Fin m →
      MGGLift.LVtx r ⊕ MGGLift.LVtx r)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k : ℕ) (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hdegree : 0 < k) (hell : 0 < ell)
    (fallback : MGGLift.LVtx r)
    (hpublicCarrier : 2 * ell * k ≤ r)
    (hlocalCarrier : 8 * ell ≤ r) :
    ∃ strategy :
        FeigeKilianCleverStrategy (MGGLift.LVtx r) (MGGLift.LVtx r)
          (MGGLift.LVtx r → Bool) (MGGLift.LVtx r → Bool) ell,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (8 * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((8 * ell : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun seed : (Fin b → Bool) =>
              feigeKilianCleverVerifierAccepts
                (orientationGameSupport
                  (regularGraphToSimpleGraph
                    (MGGLift.liftGraph (m := r))))
                (orientationPairAccept
                  (regularGraphToSimpleGraph
                    (MGGLift.liftGraph (m := r))) 29) strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ seed hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ seed hphase₁))
              (Finset.univ : Finset (Fin b → Bool))).card /
              (Fintype.card (Fin b → Bool) : ℝ) := by
  classical
  let G := MGGLift.liftGraph (m := r)
  let H := regularGraphToSimpleGraph G
  let : DecidableRel H.Adj := Classical.decRel _
  let eV : MGGLift.LVtx r ≃ Fin (Fintype.card (MGGLift.LVtx r)) :=
    Fintype.equivFin _
  let : LinearOrder (MGGLift.LVtx r) := LinearOrder.lift' eV eV.injective
  have hreg : H.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel G
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel (by omega : 2 ≤ r) e f h
  have hysoft :
      YSoftExtension (orientationGameSupport H)
        (orientationPairAccept H 29) r := by
    simpa [H, G] using
      (mgg_orientation_game_y_soft_of_linear_budget r hr)
  have hdegree' : ∀ x : MGGLift.LVtx r,
      ((orientationGameSupport H).filter (fun p => p.1 = x)).card ≤ 8 :=
    feigeKilian_orientation_game_support_left_degree_le H 8 hreg
  have hresult :=
    feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
      (S := orientationGameSupport H) question phase₁ phase₂ hphase₁ hphase₂
      k 8 r n c ε φ hn hbits hfactor hphi hφ hK hdegree'
      (by omega : 0 < 8) hell fallback (orientationPairAccept H 29) hysoft
      hdegree hpublicCarrier hlocalCarrier
  simpa [H, G] using hresult

/-- The seed-success bound of
`mgg_orientation_game_seed_bits_success_mass_lower_bound_of_linear_budget` for the digitized
orientation game on the MGG lift, with arbitrary digit codes of length `digitEll` (kept separate
from the slot bound `phaseEll`).  Only the softness of the digitized game is used.  The Section 5.3
value estimate does not apply to this graph: it needs degree `q ^ (2 * h)` with `q = 5 * k`, and
the lift is 8-regular. -/
theorem mgg_digit_orientation_seed_bits_success_mass_lower_bound_of_linear_budget
    (r : ℕ) [NeZero r] (hr : 13 ≤ r)
    {m b K phaseEll : ℕ}
    (phase₁ phase₂ : Finset (Fin m))
    (question : (Fin b → Bool) → Fin m →
      MGGLift.LVtx r ⊕ MGGLift.LVtx r)
    (hphase₁ : phase₁.card ≤ phaseEll) (hphase₂ : phase₂.card ≤ phaseEll)
    (q digitEll digitH : ℕ)
    (hDigitHalf : digitH ≤ digitEll)
    (codeLeft codeRight :
      (regularGraphToSimpleGraph (MGGLift.liftGraph (m := r))).Dart →
        Fin digitEll → Fin q)
    (k : ℕ) (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (phaseEll : ℝ)))
    (hphi : φ = (1 + log2 (phaseEll : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hk : 0 < k) (hphaseEll : 0 < phaseEll)
    (fallback : MGGLift.LVtx r)
    (hpublicCarrier : 2 * phaseEll * k ≤ r)
    (hlocalCarrier : 8 * phaseEll ≤ r) :
    ∃ strategy :
      FeigeKilianCleverStrategy (MGGLift.LVtx r) (MGGLift.LVtx r)
          (DigitListAnswer q digitEll 29) (DigitListAnswer q digitEll 29) phaseEll,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (8 * phaseEll),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((8 * phaseEll : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun seed : (Fin b → Bool) =>
              feigeKilianCleverVerifierAccepts
                (orientationGameSupport
                  (regularGraphToSimpleGraph
                    (MGGLift.liftGraph (m := r))))
                (digitOrientationPairAccept
                  (regularGraphToSimpleGraph
                    (MGGLift.liftGraph (m := r)))
                  q digitEll digitH 29 codeLeft codeRight) strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ seed hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ seed hphase₁))
              (Finset.univ : Finset (Fin b → Bool))).card /
              (Fintype.card (Fin b → Bool) : ℝ) := by
  classical
  let G := MGGLift.liftGraph (m := r)
  let H := regularGraphToSimpleGraph G
  let : DecidableRel H.Adj := Classical.decRel _
  let eV : MGGLift.LVtx r ≃ Fin (Fintype.card (MGGLift.LVtx r)) :=
    Fintype.equivFin _
  let : LinearOrder (MGGLift.LVtx r) := LinearOrder.lift' eV eV.injective
  have hreg : H.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel G
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel (by omega : 2 ≤ r) e f h
  have hysoft :
      YSoftExtension (orientationGameSupport H)
        (digitOrientationPairAccept H q digitEll digitH 29 codeLeft codeRight) r := by
    simpa [H, G] using
      (mgg_digit_orientation_y_soft_of_linear_budget r hr q digitEll digitH
        hDigitHalf codeLeft codeRight)
  have hdegree' : ∀ x : MGGLift.LVtx r,
      ((orientationGameSupport H).filter (fun p => p.1 = x)).card ≤ 8 :=
    feigeKilian_orientation_game_support_left_degree_le H 8 hreg
  have hresult :=
    feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
      (S := orientationGameSupport H) question phase₁ phase₂ hphase₁ hphase₂
      k 8 r n c ε φ hn hbits hfactor hphi hφ hK hdegree'
      (by omega : 0 < 8) hphaseEll fallback
      (digitOrientationPairAccept H q digitEll digitH 29 codeLeft codeRight) hysoft
      hk hpublicCarrier hlocalCarrier
  simpa [H, G] using hresult

end
end
end Games.FeigeKilian
