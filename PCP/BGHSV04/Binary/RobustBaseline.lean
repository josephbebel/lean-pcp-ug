import PCP.BGHSV04.Binary.ECC

/-!
# The one-symbol robustness baseline for mixed verifiers

`PCP.BGHSV04.PCPPVerifier.weakRobustSoundness_of_soundness_of_nonempty_acceptingViews`
(`PCP.BGHSV04.Basic`) turns ordinary soundness into `RobustSoundness ((1-s)/queryCount)`,
using nothing about the verifier beyond the fact that a rejected local view differs from every
accepting one in at least one position.  This file proves the same baseline for the mixed
verifiers of `PCP.BGHSV04.Binary.ECC`, whose robust soundness is
`PCP.BGHSV04.MixedPCPPVerifier.RobustSoundness`, and reduces its nonemptiness hypothesis to
inhabitedness of the language (`weakRobustSoundness_of_langInhabited`).

## Where the `1/queryCount` bound is useful

The value of the bound depends on the level at which it is applied.  The §6.2 verifier of
*Short PCPs Verifiable in Polylogarithmic Time* (`PCP.BGHSV05`) is obtained as

  mixed verifier  →  binary/ECC lift  →  sampler amplification,

and the query count along these steps is `153 → 153·(a + eccBlockLength a) → 153·k·(…)`.
Applied to the final verifier, the baseline gives only an inverse-polylogarithmic robustness.
Applied to the mixed verifier, the query count is
`PCP.BGHSV05.FieldCSP.fieldCSPQueryCount 65 66 18 = 153`, an absolute constant, and both later
steps preserve robustness up to factors that do not depend on the growing parameters:

* `PCP.BGHSV05.binaryPCPPVerifier_of_mixed_robustSoundness`
  (`PCP.BGHSV05.MainConstruct.SymbolRelabel`) sends `ρ ↦ spielmanRobustFactor a · ρ`, and
  `PCP.BGHSV04.spielmanRobustFactorLowerBound` bounds that factor below by an absolute constant
  independent of `a`;
* `PCP.BGHSV04.PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound`
  (`PCP.BGHSV04.Transform.ErrorReduction`) turns expected robustness after amplification into
  Definition 2.6 robust soundness, at the cost of the sampler's deviation `γ`.

So a constant robustness for the §6.2 verifier is reachable without the block/slot
decomposition of `PCP.BGHSV04.Binary.CompositeCarrier`, whose slot-pullback hypothesis `hacc`
the §6.2 local predicate does not satisfy.

## The nonemptiness hypothesis

The mixed accepting set is `{w | acceptLocal x R w ∧ queryCompatible x R w}`; the second
conjunct has no counterpart for `PCPPVerifier`.  So the nonemptiness hypothesis asks for an
accepted view that is also consistent with the query map (equal answers at repeated positions).
`MixedQueryPCPVerifier.localView_queryCompatible` (`PCP.BGHSV04.Binary.ECC`) says an honest local
view always satisfies the second conjunct, so a witness obtained by encoding an assignment
satisfies both, while a witness chosen at the level of answer tuples need only satisfy the
first.
-/

namespace PCP.BGHSV04
section

open PCP

noncomputable section

/-! ### Two finite-probability facts

These duplicate private lemmas of `PCP.BGHSV04.Basic`. -/

private theorem mixed_eventProb_eq_avg_ite {Ω : Type*} [Fintype Ω] (P : Ω → Prop)
    [DecidablePred P] :
    Probability.avg (fun ω : Ω => if P ω then (1 : ℝ) else 0) = Probability.eventProb P := by
  classical
  unfold Probability.eventProb
  refine congrArg Probability.avg ?_
  funext ω
  by_cases h : P ω <;> simp [h]

private theorem mixed_eventProb_not_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) :
    Probability.eventProb (fun ω => ¬ E ω) = 1 - Probability.eventProb E := by
  classical
  have hpointwise : ∀ ω : Ω,
      (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0) = 1 := by
    intro ω
    by_cases hω : E ω <;> simp [hω]
  have hsum : Probability.avg (fun ω : Ω =>
      (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)) = 1 := by
    calc
      Probability.avg (fun ω : Ω =>
          (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)) =
          Probability.avg (fun _ : Ω => (1 : ℝ)) := by
            congr 1
            funext ω
            exact hpointwise ω
      _ = 1 := Probability.avg_const 1
  have hadd : Probability.eventProb E + Probability.eventProb (fun ω : Ω => ¬ E ω) = 1 := by
    rw [← mixed_eventProb_eq_avg_ite E, ← mixed_eventProb_eq_avg_ite (fun ω => ¬ E ω)]
    rw [← Probability.avg_add]
    exact hsum
  linarith

namespace MixedQueryPCPVerifier

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]

/-- **A rejected mixed local view is at least one symbol from acceptance**: its local distance
to acceptance is at least `1 / queryCount`, when every random string has a query-compatible
accepting view.

The mixed counterpart of `PCP.BGHSV04.PCPPVerifier.localDistToAccept_ge_inv_queryCount_of_reject`.
The nonemptiness hypothesis is necessary: `RobustLTC.distanceToCode` takes the value `0` on an
empty accepting set, so without it the conclusion is false at every rejecting random string. -/
theorem localDistToAccept_ge_inv_queryCount_of_reject
    (V : MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (hq : 0 < queryCount)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → MixedQueryAnswer a |
        V.acceptLocal x R w ∧ V.queryCompatible x R w})
    (x : X) (y : Fin K → Bool) (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (hreject : ¬ V.accepts x y π R) :
    1 / (queryCount : ℝ) ≤ V.localDistToAccept x (V.localView x y π R) R := by
  classical
  set view := V.localView x y π R with hviewdef
  have hview : ¬ (V.acceptLocal x R view ∧ V.queryCompatible x R view) := fun h => hreject h.1
  have hqR : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hq
  have hrel : ∀ c, (V.acceptLocal x R c ∧ V.queryCompatible x R c) →
      1 / (queryCount : ℝ) ≤ RobustLTC.relativeDistance view c := by
    intro c hc
    have hfilter : (Finset.univ.filter fun i : Fin queryCount => view i ≠ c i).Nonempty := by
      by_contra hempty
      have hempty' : (Finset.univ.filter fun i : Fin queryCount => view i ≠ c i) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hempty
      have hEq : view = c := by
        funext i
        have hi : i ∉ (Finset.univ.filter fun i : Fin queryCount => view i ≠ c i) := by
          rw [hempty']
          simp
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      apply hview
      rw [hEq]
      exact hc
    have hcard : 1 ≤ RobustLTC.hammingDistance view c := by
      unfold RobustLTC.hammingDistance
      exact Finset.one_le_card.mpr hfilter
    have hcardR : (1 : ℝ) ≤ (RobustLTC.hammingDistance view c : ℝ) := by exact_mod_cast hcard
    unfold RobustLTC.relativeDistance
    simpa using (div_le_div_iff_of_pos_right hqR).2 hcardR
  exact le_distanceToCode_of_forall (haccept x R) hrel

end MixedQueryPCPVerifier

namespace MixedPCPPVerifier

variable {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
  {L : BinaryPairLanguage X K} {δ s : ℝ}

/-- **Ordinary mixed soundness yields the one-symbol robustness baseline**
`PCP.BGHSV04.MixedPCPPVerifier.RobustSoundness ((1-s)/queryCount)`, when every random string has
a query-compatible accepting view.

The mixed counterpart of
`PCP.BGHSV04.PCPPVerifier.weakRobustSoundness_of_soundness_of_nonempty_acceptingViews`. See the
module docstring for why `(1-s)/queryCount` is useful for the mixed §6.2 verifier and not for
the later ones. -/
theorem weakRobustSoundness_of_soundness_of_nonempty_acceptingViews
    [Nonempty Rand]
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hq : 0 < queryCount)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → MixedQueryAnswer a |
        V.toQueryVerifier.acceptLocal x R w ∧ V.toQueryVerifier.queryCompatible x R w}) :
    V.RobustSoundness ((1 - s) / (queryCount : ℝ)) := by
  classical
  intro x y hfar π
  set A : Rand → Prop := fun R => V.toQueryVerifier.accepts x y π R with hAdef
  have hacc : Probability.eventProb A ≤ s := by
    simpa [hAdef, MixedQueryPCPVerifier.acceptanceProb] using V.soundness x y hfar π
  have hrej : 1 - s ≤ Probability.eventProb (fun R => ¬ A R) := by
    have hcomp := mixed_eventProb_not_eq_one_sub A
    rw [hcomp]
    linarith
  have hpoint : ∀ R : Rand,
      (if ¬ A R then (1 / (queryCount : ℝ)) else 0) ≤
        V.toQueryVerifier.localDistToAccept x (V.toQueryVerifier.localView x y π R) R := by
    intro R
    by_cases hR : A R
    · simp only [hR, not_true_eq_false, ite_false]
      exact RobustLTC.distanceToCode_nonneg _ _
    · simpa [hR] using
        V.toQueryVerifier.localDistToAccept_ge_inv_queryCount_of_reject hq haccept x y π R hR
  have havg := Probability.avg_le_avg hpoint
  have hindicator :
      Probability.avg (fun R : Rand => if ¬ A R then (1 / (queryCount : ℝ)) else 0) =
        (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) := by
    calc
      Probability.avg (fun R : Rand => if ¬ A R then (1 / (queryCount : ℝ)) else 0) =
          Probability.avg (fun R : Rand =>
            (1 / (queryCount : ℝ)) * (if ¬ A R then (1 : ℝ) else 0)) := by
            apply congrArg Probability.avg
            funext R
            by_cases hR : A R <;> simp [hR]
      _ = (1 / (queryCount : ℝ)) *
          Probability.avg (fun R : Rand => if ¬ A R then (1 : ℝ) else 0) := by
            rw [Probability.avg_mul_left]
      _ = (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) := by
            rw [mixed_eventProb_eq_avg_ite]
  rw [hindicator] at havg
  refine le_trans ?_ havg
  have hqR : (0 : ℝ) < (queryCount : ℝ) := by exact_mod_cast hq
  calc (1 - s) / (queryCount : ℝ) = (1 / (queryCount : ℝ)) * (1 - s) := by ring
    _ ≤ (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) :=
        mul_le_mul_of_nonneg_left hrej (by positivity)

/-- **Completeness gives the nonemptiness hypothesis wherever the language fibre is
nonempty**: if `L x y`, then at every random string `R` some query-compatible view is accepted.

The honest local view of a satisfying pair is accepted (by completeness) and is
query-compatible (by `MixedQueryPCPVerifier.localView_queryCompatible`). No property of the query
map or of the local predicate is needed, in particular none of the block/slot structure of
`PCP.BGHSV04.Binary.CompositeCarrier`. -/
theorem acceptingViews_nonempty_of_completeness
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    {x : X} {y : Fin K → Bool} (hy : L x y) (R : Rand) :
    Set.Nonempty {w : Fin queryCount → MixedQueryAnswer a |
      V.toQueryVerifier.acceptLocal x R w ∧ V.toQueryVerifier.queryCompatible x R w} := by
  obtain ⟨π, hπ⟩ := V.completeness x y hy
  exact ⟨V.toQueryVerifier.localView x y π R, hπ R,
    MixedQueryPCPVerifier.localView_queryCompatible V.toQueryVerifier x y π R⟩

/-- **The baseline, with its hypothesis reduced to inhabitedness of the language.**

`(1-s)/queryCount` expected robustness for any mixed verifier whose language has a nonempty fibre
at every explicit input.

The fibre hypothesis cannot be dropped:
`PCP.BGHSV05.readAll_not_robustSoundnessProb_of_emptyLanguage` (`PCP.BGHSV05.Theorem26.Crossover`) exhibits a verifier that is robustly sound at no `ρ ≥ 0`
because its accepting sets are empty, where `RobustLTC.distanceToCode` takes the value `0`. -/
theorem weakRobustSoundness_of_langInhabited
    [Nonempty Rand]
    (V : MixedPCPPVerifier X K proofLen a queryCount Rand L δ s)
    (hq : 0 < queryCount)
    (hinh : ∀ x : X, ∃ y : Fin K → Bool, L x y) :
    V.RobustSoundness ((1 - s) / (queryCount : ℝ)) := by
  refine weakRobustSoundness_of_soundness_of_nonempty_acceptingViews V hq ?_
  intro x R
  obtain ⟨y, hy⟩ := hinh x
  exact acceptingViews_nonempty_of_completeness V hy R

end MixedPCPPVerifier

end

end
end PCP.BGHSV04
