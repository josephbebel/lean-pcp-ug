import PCP.GoldreichSudan.InnerVerifier.Composition
import PCP.GoldreichSudan.Lemma56.SameWitness.BinaryTuple

/-!
# Lemma 5.6 composed with an inner verifier

This file packages the regular verifier of Lemma 5.6 of Goldreich–Sudan, *Locally Testable Codes
and PCPs of Almost-Linear Length* (the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) style linear inner
verifier), as a `LinearInnerVerifier`, and proves the augmented soundness of its composition with
an arbitrary linear inner verifier, as in Lemma 5.4.

The general composition bounds in `PCP.GoldreichSudan.InnerVerifier.Composition` keep two terms
that the printed proof of Lemma 5.4 omits (`ERRATA.md` E46): the average decoding correction over
the input blocks and over the proof blocks, measured uniformly rather than under the query
distribution. For the regular ALMSS verifier, each category of queried positions (input tables,
points, lines, curves) is hit uniformly, so both corrections are bounded by the average of any
pointwise majorant of the queried block distances (`almssRegular_uniformInputCorrection_le`,
`almssRegular_uniformProofCorrection_le`). The main result is
`almssRegular_composed_augmented_soundness`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

/-- The regular ALMSS verifier data `almssRegularSupportedVerifierData` as a
`LinearInnerVerifier` over `ZMod 2` with distance `1/2` and soundness constant `10⁻⁶`, given its
encoding distance, completeness and augmented soundness as hypotheses. -/
def almssRegularLinearInnerVerifier
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (hEdist : ∀ x y : Fin ell → ZMod 2, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E x)
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E y) : ℝ))
    (hcomplete : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (x : Fin p → Sym (ZMod 2) ell), L.Sat (flatten x) → ∀ R,
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
          L R ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq
            b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
              hfresh).canonical L x))
    (haugmented : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (X : OracleIdx p (Fintype.card (Fin m → K))
        (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar)) → Sym (ZMod 2) (ellPP h m * k)),
      (1 / 1000000 : ℝ) * min ((1 / 2 : ℝ) / 2)
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
              hfresh).minEpsilon L X) ≤
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
            hfresh).rejProb L X) :
    LinearInnerVerifier (ZMod 2) p ell (p + 3) (ellPP h m * k) (1 / 2) (1 / 1000000) :=
  { almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
      nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh with
    δ_pos := by norm_num
    γ_pos := by norm_num
    n_pos := Fintype.card_pos
    E_dist := hEdist
    completeness := hcomplete
    augmented_soundness := haugmented }

/-- For the regular ALMSS verifier, if `e R` bounds `d` at every position queried on random
string `R`, then for each input block `i` the uniform average of `d` over the positions of input
table `i` is at most the average of `e`. -/
theorem almssRegular_uniformInputCorrection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (d : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → ℝ)
    (e : AlmssRegularVerifierRandomness K p h m scalar → ℝ)
    (hquery : ∀ R s,
      d (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R) s) ≤ e R) (i : Fin p) :
    Probability.avg (fun a : Fin (Fintype.card (Fin m → K)) => d (Sum.inl (i, a))) ≤ Probability.avg e := by
  have hcategories := almssRegular_categorywiseCorrection_avg_le levelTag blockTag enum nodesTwo
    hnodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfield d e hquery
  calc
    Probability.avg (fun a : Fin (Fintype.card (Fin m → K)) => d (Sum.inl (i, a))) =
        Probability.avg (fun a : Fin m → K =>
          d (Sum.inl (i, almssInputAddressEquiv (K := K) m a))) :=
      (Probability.avg_equiv (almssInputAddressEquiv (K := K) m)
        (fun a : Fin (Fintype.card (Fin m → K)) => d (Sum.inl (i, a)))).symm
    _ ≤ Probability.avg e := hcategories.1 i

/-- For the regular ALMSS verifier, if `e R` bounds `d` at every position queried on random
string `R`, then the uniform average of `d` over all proof positions (points, lines and supported
curves) is at most the average of `e`. -/
theorem almssRegular_uniformProofCorrection_le
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ} {H : Finset K}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (enum : Fin h ≃ H) (nodesTwo : Fin 2 → K)
    (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfield : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (d : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → ℝ)
    (e : AlmssRegularVerifierRandomness K p h m scalar → ℝ)
    (hquery : ∀ R s,
      d (almssSupportedFiniteQuery levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar
        (almssRegularSupportedVerifierQueryAddresses levelTag blockTag enum nodesTwo nodesFirst
          hnodesFirst nodesRestrict scalar R) s) ≤ e R) :
    Probability.avg (fun a : Fin (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) => d (Sum.inr a)) ≤ Probability.avg e := by
  let Point := Fin (mPrime m + 1) → K
  let Line := AlmssLine K m
  let Curve := AlmssVerifierCurveSupport levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
    scalar
  let Carrier := Point ⊕ (Line ⊕ Curve)
  let addressEquiv := almssSupportedProofAddressEquiv levelTag blockTag enum nodesTwo nodesFirst
    nodesRestrict scalar
  have hcategories := almssRegular_categorywiseCorrection_avg_le levelTag blockTag enum nodesTwo
    hnodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfield d e hquery
  letI : Nonempty Curve := by
    letI : Nonempty (AlmssRegularVerifierRandomness K p h m scalar) :=
      almssRegularVerifierRandomness_nonempty nodesFirst hnodesFirst scalar hfield
    exact ⟨almssRegularVerifierSupportedCurveAddress levelTag blockTag enum nodesTwo nodesFirst
      hnodesFirst nodesRestrict scalar (Classical.choice inferInstance)⟩
  have hphysical : Probability.avg (fun q : Carrier => d (Sum.inr (addressEquiv q))) ≤ Probability.avg e := by
    apply avg_sum_le_of_avg_le
    · exact hcategories.2.1
    · apply avg_sum_le_of_avg_le
      · exact hcategories.2.2.1
      · exact hcategories.2.2.2
  calc
    Probability.avg (fun a : Fin (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) => d (Sum.inr a)) =
        Probability.avg (fun q : Carrier => d (Sum.inr (addressEquiv q))) :=
      (Probability.avg_equiv addressEquiv (fun a => d (Sum.inr a))).symm
    _ ≤ Probability.avg e := hphysical

/-- If `x ≤ c` and `y ≤ c` with `0 ≤ c`, then the average of `x` and `y` weighted by
`|A| / |A ⊕ B|` and `|B| / |A ⊕ B|` is at most `c`. Used for the two halves of the composed
proof. -/
theorem cardWeighted_add_le_of_le
    {A B : Type} [Fintype A] [Fintype B]
    {x y c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c) (hy : y ≤ c) :
    (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) * x +
        (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) * y ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card (A ⊕ B)) with hzero | hpos
  · simp [hzero, hc]
  · have hden : (0 : ℝ) < Fintype.card (A ⊕ B) := by exact_mod_cast hpos
    have hfirst : 0 ≤ (Fintype.card A : ℝ) / Fintype.card (A ⊕ B) := by positivity
    have hsecond : 0 ≤ (Fintype.card B : ℝ) / Fintype.card (A ⊕ B) := by positivity
    have hsum : (Fintype.card A : ℝ) / Fintype.card (A ⊕ B) +
        (Fintype.card B : ℝ) / Fintype.card (A ⊕ B) = 1 := by
      rw [← add_div, Fintype.card_sum, Nat.cast_add]
      have hsumpos : (0 : ℝ) < (Fintype.card A : ℝ) + Fintype.card B := by
        simpa [Fintype.card_sum, Nat.cast_add] using hden
      exact div_self hsumpos.ne'
    nlinarith

set_option maxHeartbeats 4000000 in
/-- Augmented soundness of the regular ALMSS verifier composed with an inner verifier `W2`
(Lemma 5.4 applied to Lemma 5.6, in the corrected form of `ERRATA.md` E46). Suppose the outer
verifier `W1` satisfies `hclose`: whenever its rejection probability on `X` is at most `10⁻⁶`,
some satisfying `x` has `W1.epsilon L X x` and the probability that the queried view of `X`
differs from that of the canonical proof of `x` both at most `49` times the rejection
probability. Then the composed verifier satisfies augmented soundness with constant
`10⁻⁶ · γ₂ · δ₂ / 6` and distance `δ₂ / 2`. -/
theorem almssRegular_composed_augmented_soundness
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k p'' ell'' : ℕ} {H : Finset K} {delta2 gamma2 : ℝ}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (hEdist : ∀ x y : Fin ell → ZMod 2, x ≠ y →
      (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
        (PCP.RobustLTC.hammingDistance
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E x)
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b
            hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E y) : ℝ))
    (hcomplete : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (x : Fin p → Sym (ZMod 2) ell), L.Sat (flatten x) → ∀ R,
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).accepts
          L R ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq
            b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
              hfresh).canonical L x))
    (haugmented : ∀ (L : LinearConditions (ZMod 2) (p * ell))
      (X : OracleIdx p (Fintype.card (Fin m → K))
        (Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar)) → Sym (ZMod 2) (ellPP h m * k)),
      (1 / 1000000 : ℝ) * min ((1 / 2 : ℝ) / 2)
          ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
            nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
              hfresh).minEpsilon L X) ≤
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
            hfresh).rejProb L X)
    (W1 : LinearInnerVerifier (ZMod 2) p ell (p + 3) (ellPP h m * k)
      (1 / 2) (1 / 1000000))
    (hW1 : W1 = almssRegularLinearInnerVerifier enum levelTag blockTag Eorig Eaux hzero
      hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        hfresh hEdist hcomplete haugmented)
    (hclose : ∀ (L : LinearConditions (ZMod 2) (p * ell))
        (X : OracleIdx p W1.n W1.N → Sym (ZMod 2) (ellPP h m * k)),
      W1.rejProb L X ≤ 1 / 1000000 →
      ∃ x : Fin p → Sym (ZMod 2) ell,
        L.Sat (flatten x) ∧ W1.epsilon L X x ≤ 49 * W1.rejProb L X ∧
        Probability.eventProb (fun R : W1.Rand =>
          (fun s : Fin (p + 3) => X (W1.query L R s)) ≠
            fun s : Fin (p + 3) => (W1.canonical L x) (W1.query L R s)) ≤
          49 * W1.rejProb L X)
    (W2 : LinearInnerVerifier (ZMod 2) (p + 3) (ellPP h m * k) p'' ell'' delta2 gamma2)
    (hanswer : 0 < ellPP h m * k)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : IVComp.compIdx W1 W2 → Sym (ZMod 2) ell'') :
    (1 / 1000000) * gamma2 * delta2 / 6 *
        min (((1 / 2) * delta2) / 2) ((IVComp.vdata W1 W2).minEpsilon L X) ≤
      (IVComp.vdata W1 W2).rejProb L X := by
  subst W1
  classical
  let W1 := almssRegularLinearInnerVerifier enum levelTag blockTag Eorig Eaux hzero hone
    hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
      hEdist hcomplete haugmented
  let gammaC : ℝ := (1 / 1000000) * gamma2 * delta2 / 6
  let deltaC : ℝ := (1 / 2) * delta2
  let rejection : ℝ := (IVComp.vdata W1 W2).rejProb L X
  have hgammaC : 0 < gammaC := by
    have hgamma2 : 0 < gamma2 := W2.γ_pos
    have hdelta2 : 0 < delta2 := W2.δ_pos
    dsimp [gammaC]
    positivity
  have hdelta2one : delta2 ≤ 1 := IVComp.delta_le_one W2 hanswer
  by_cases hlow : rejection < gammaC * (deltaC / 2)
  · let epsilon : ℝ := rejection / gammaC
    have hrejection : rejection = gammaC * epsilon := by
      dsimp [epsilon]
      field_simp
    have hepsilon : 0 ≤ epsilon := by
      exact div_nonneg (Probability.eventProb_nonneg _) hgammaC.le
    have hepsilonlt : epsilon < deltaC / 2 := by
      rw [div_lt_iff₀ hgammaC]
      dsimp [epsilon] at *
      nlinarith
    have hepsilonone : epsilon ≤ 1 := by
      dsimp [deltaC] at hepsilonlt
      nlinarith
    have haverage : Probability.avg (fun R : W1.Rand => IVComp.p₂ W1 W2 L X R) ≤
        (1 / 1000000) * gamma2 * delta2 / 6 * epsilon := by
      rw [← IVComp.rejProb_eq_avg_p₂ W1 W2]
      simpa [rejection, gammaC] using hrejection.le
    have hp1 : IVComp.p₁ W1 W2 L X ≤ (1 / 1000000) * epsilon / 3 :=
      IVComp.markov_bound W1 W2 L X haverage
    have houterRejection : W1.rejProb L (IVComp.decoded W1 W2 X) ≤
        (1 / 1000000) * epsilon / 3 :=
      (IVComp.rejProb₁_le_p₁ W1 W2 L X).trans hp1
    have houterLow : W1.rejProb L (IVComp.decoded W1 W2 X) ≤ 1 / 1000000 := by
      nlinarith
    obtain ⟨x, hsat, houter, hlocal⟩ := hclose L (IVComp.decoded W1 W2 X) houterLow
    have houterThird : W1.epsilon L (IVComp.decoded W1 W2 X) x ≤ epsilon / 3 := by
      calc
        W1.epsilon L (IVComp.decoded W1 W2 X) x ≤
            49 * W1.rejProb L (IVComp.decoded W1 W2 X) := houter
        _ ≤ 49 * ((1 / 1000000) * epsilon / 3) := by gcongr
        _ ≤ epsilon / 3 := by nlinarith
    have hlocalThird : Probability.eventProb (fun R : W1.Rand =>
        (fun s : Fin (p + 3) => (IVComp.decoded W1 W2 X) (W1.query L R s)) ≠
          fun s : Fin (p + 3) => (W1.canonical L x) (W1.query L R s)) ≤ epsilon / 3 := by
      calc
        _ ≤ 49 * W1.rejProb L (IVComp.decoded W1 W2 X) := hlocal
        _ ≤ 49 * ((1 / 1000000) * epsilon / 3) := by gcongr
        _ ≤ epsilon / 3 := by nlinarith
    let d : OracleIdx p W1.n W1.N → ℝ := fun w =>
      PCP.RobustLTC.relativeDistance
        (fun c : Fin W2.n =>
          X (IVComp.blockIdx W1.toLinearInnerVerifierData W2.toLinearInnerVerifierData c w))
        (W2.E (IVComp.decoded W1 W2 X w))
    let e : W1.Rand → ℝ := fun R => IVComp.eps₂ gamma2 delta2 (IVComp.p₂ W1 W2 L X R)
    have hquery : ∀ R s, d (W1.query L R s) ≤ e R := by
      intro R s
      simpa [d, e] using IVComp.queriedBlockDistance_le_eps₂ W1 W2 L X R s
    have hinputCorrection : ∀ i : Fin p,
        Probability.avg (fun a : Fin W1.n => d (Sum.inl (i, a))) ≤ Probability.avg e := by
      intro i
      change Probability.avg (fun a : Fin (Fintype.card (Fin m → K)) =>
        d (Sum.inl (i, a))) ≤ Probability.avg e
      exact almssRegular_uniformInputCorrection_le levelTag blockTag enum nodesTwo
        hnodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh d e hquery i
    have hproofCorrection :
        Probability.avg (fun a : Fin W1.N => d (Sum.inr a)) ≤ Probability.avg e :=
      by
        change Probability.avg (fun a : Fin (Fintype.card
          (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar)) => d (Sum.inr a)) ≤ Probability.avg e
        exact almssRegular_uniformProofCorrection_le levelTag blockTag enum nodesTwo
          hnodesTwo nodesFirst hnodesFirst nodesRestrict scalar hcard hfresh d e hquery
    have havgE : Probability.avg e ≤
        Probability.avg (fun R : W1.Rand => IVComp.p₂ W1 W2 L X R) / gamma2 +
          IVComp.p₁ W1 W2 L X := by
      exact IVComp.avg_eps₂_le (fun R : W1.Rand => IVComp.p₂ W1 W2 L X R)
        (fun R => IVComp.p₂_nonneg W1 W2 L X R) W2.γ_pos
    have hfinal : epsilon / 3 + Probability.avg e ≤ epsilon := by
      calc
        epsilon / 3 + Probability.avg e ≤ epsilon / 3 +
            (Probability.avg (fun R : W1.Rand => IVComp.p₂ W1 W2 L X R) / gamma2 +
              IVComp.p₁ W1 W2 L X) := by gcongr
        _ ≤ epsilon := IVComp.final_bound (by norm_num) W2.γ_pos W2.δ_pos hdelta2one
          (by norm_num) hepsilon hp1 haverage
    have hinputDistance : ∀ i : Fin p,
        PCP.RobustLTC.relativeDistance
            (fun j : Fin (W1.n * W2.n) => X (Sum.inl (i, j)))
            ((IVComp.vdata W1 W2).E (x i)) ≤ epsilon := by
      intro i
      have hresidual : PCP.RobustLTC.relativeDistance
          (fun j : Fin (W1.n * W2.n) => X (Sum.inl (i, j)))
          (IVComp.liftEnc W1 W2 fun a => IVComp.decoded W1 W2 X (Sum.inl (i, a))) ≤
          Probability.avg e := by
        rw [IVComp.relativeDistance_fin_mul_eq_avg]
        simpa [d, IVComp.blockIdx, IVComp.liftEnc] using hinputCorrection i
      calc
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin (W1.n * W2.n) => X (Sum.inl (i, j)))
              (IVComp.liftEnc W1 W2 fun a => IVComp.decoded W1 W2 X (Sum.inl (i, a))) +
            W1.epsilon L (IVComp.decoded W1 W2 X) x :=
          IVComp.inputDistance_le_uniformCorrection_add_epsilon W1 W2 L X x i
        _ ≤ Probability.avg e + epsilon / 3 := add_le_add hresidual houterThird
        _ ≤ epsilon := by linarith
    have hproofDistance : PCP.RobustLTC.relativeDistance
        (fun z : IVComp.ProofIdx W1.N W2.n W1.Rand W2.N =>
          X (Sum.inr (IVComp.proofIdxEquiv W1.N W2.n W1.Rand W2.N z)))
        (IVComp.compProofPart W1.toLinearInnerVerifierData W2.toLinearInnerVerifierData L x) ≤
        epsilon := by
      have hbridge := IVComp.proofDist_bridge_corrected W1 W2 L X x
      have hfirst : Probability.avg (fun b : Fin W1.N =>
          PCP.RobustLTC.relativeDistance
            (fun c : Fin W2.n =>
              X (Sum.inr (IVComp.proofIdxEquiv W1.N W2.n W1.Rand W2.N
                (Sum.inl (b, c)))))
            (W2.E (IVComp.decoded W1 W2 X (Sum.inr b)))) +
            W1.epsilon L (IVComp.decoded W1 W2 X) x ≤ Probability.avg e + epsilon / 3 := by
        exact add_le_add hproofCorrection houterThird
      have hsecond : Probability.avg e + Probability.eventProb (fun R : W1.Rand =>
          (fun j => IVComp.decoded W1 W2 X (W1.query L R j)) ≠
            IVComp.subTuple W1.toLinearInnerVerifierData L x R) ≤ Probability.avg e + epsilon / 3 := by
        gcongr
        change Probability.eventProb (fun R : W1.Rand =>
          (fun s : Fin (p + 3) => (IVComp.decoded W1 W2 X) (W1.query L R s)) ≠
            fun s : Fin (p + 3) => (W1.canonical L x) (W1.query L R s)) ≤ epsilon / 3
        exact hlocalThird
      have hcommon : 0 ≤ Probability.avg e + epsilon / 3 := by
        have he : ∀ R, 0 ≤ e R := by
          intro R
          unfold e IVComp.eps₂
          split_ifs
          · exact div_nonneg (IVComp.p₂_nonneg W1 W2 L X R) W2.γ_pos.le
          · norm_num
        exact add_nonneg (Probability.avg_nonneg he) (by positivity)
      exact hbridge.trans ((cardWeighted_add_le_of_le hcommon hfirst hsecond).trans
        (by linarith [hfinal]))
    have hepsilonBound : (IVComp.vdata W1 W2).epsilon L X x ≤ epsilon := by
      unfold LinearInnerVerifierData.epsilon
      apply Finset.sup'_le
      intro i _
      induction i using Fin.lastCases with
      | last =>
          simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last]
          change PCP.RobustLTC.relativeDistance
            (fun j : Fin (W1.N * W2.n + Fintype.card W1.Rand * W2.N) => X (Sum.inr j))
            (IVComp.compProof W1.toLinearInnerVerifierData W2.toLinearInnerVerifierData L x) ≤
              epsilon
          rw [← IVComp.relativeDistance_congr_equiv
            (IVComp.proofIdxEquiv W1.N W2.n W1.Rand W2.N)]
          simpa only [IVComp.compProof_apply_equiv] using hproofDistance
      | cast i =>
          simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc]
          exact hinputDistance i
    have hmin : (IVComp.vdata W1 W2).minEpsilon L X ≤ epsilon :=
      ((Finset.inf'_le _ (mem_satTuples.mpr hsat))).trans hepsilonBound
    calc
      (1 / 1000000) * gamma2 * delta2 / 6 *
          min (((1 / 2) * delta2) / 2) ((IVComp.vdata W1 W2).minEpsilon L X) ≤
        gammaC * (IVComp.vdata W1 W2).minEpsilon L X := by
          dsimp [gammaC]
          gcongr
          exact min_le_right _ _
      _ ≤ gammaC * epsilon := by gcongr
      _ = rejection := hrejection.symm
      _ = (IVComp.vdata W1 W2).rejProb L X := rfl
  · have hhigh : gammaC * (deltaC / 2) ≤ rejection := le_of_not_gt hlow
    calc
      (1 / 1000000) * gamma2 * delta2 / 6 *
          min (((1 / 2) * delta2) / 2) ((IVComp.vdata W1 W2).minEpsilon L X) ≤
        gammaC * (deltaC / 2) := by
          dsimp [gammaC, deltaC]
          gcongr
          exact min_le_left _ _
      _ ≤ rejection := hhigh
      _ = (IVComp.vdata W1 W2).rejProb L X := rfl

/-- The composition of two linear inner verifiers as a `LinearInnerVerifier` with distance
`δ₁δ₂` and soundness constant `γ₁γ₂δ₂/6`, given its augmented-soundness inequality `hsound` as a
hypothesis; the other fields are proved in `PCP.GoldreichSudan.InnerVerifier.Composition`. For the
regular ALMSS verifier, `almssRegular_composed_augmented_soundness` supplies `hsound`. -/
def IVComp.composeWithAugmentedSoundness
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p ell p' ell' p'' ell'' : ℕ} {delta1 gamma1 delta2 gamma2 : ℝ}
    (W1 : LinearInnerVerifier F p ell p' ell' delta1 gamma1)
    (W2 : LinearInnerVerifier F p' ell' p'' ell'' delta2 gamma2)
    (hsound : ∀ (L : LinearConditions F (p * ell))
      (X : IVComp.compIdx W1 W2 → Sym F ell''),
      gamma1 * gamma2 * delta2 / 6 *
          min ((delta1 * delta2) / 2) ((IVComp.vdata W1 W2).minEpsilon L X) ≤
        (IVComp.vdata W1 W2).rejProb L X) :
    LinearInnerVerifier F p ell p'' ell'' (delta1 * delta2)
      (gamma1 * gamma2 * delta2 / 6) :=
  { IVComp.vdata W1 W2 with
    δ_pos := mul_pos W1.δ_pos W2.δ_pos
    γ_pos := by
      have hgamma1 : 0 < gamma1 := W1.γ_pos
      have hgamma2 : 0 < gamma2 := W2.γ_pos
      have hdelta2 : 0 < delta2 := W2.δ_pos
      positivity
    n_pos := Nat.mul_pos W1.n_pos W2.n_pos
    E_dist := IVComp.compEncode_dist W1 W2
    completeness := IVComp.accepts_canonical W1 W2
    augmented_soundness := hsound }

end

end
end PCP.GoldreichSudan
