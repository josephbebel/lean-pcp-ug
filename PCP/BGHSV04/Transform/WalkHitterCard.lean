import PCP.BGHSV04.Transform.BoundedWalkLength

/-!
# Lemma 2.11's sample space, with an explicit cardinality

Lemma 2.11 reduces the soundness error of a robust verifier by running it on the vertices of a
walk on an expander (Goldreich's powered-walk hitter).  `PCP.AdditiveRandomBitsBound Rand Sample t`
says `log₂|Sample| ≤ log₂|Rand| + C·t` with `C` existentially quantified for each instance, so it
gives no uniform information, and a randomness bound for Theorem 3.1 cannot be read off
`goldreichPoweredWalkHitterRepeat_of_parameters_le` through it.

This file replaces the existential `C` by the construction's own constant.  The sample space of
the powered walk is `PoweredSample Rand D r t = Rand × (Fin (t-1) → Fin (D^r))`, so

`|Sample| = |Rand| · (D^r)^{t-1} ≤ |Rand| · (D^r)^t`,

where `D` is the degree of the Reingold–Vadhan–Wigderson (RVW) zig-zag expander over `ZMod 2503`
and `r` is the walk power that brings its spectral ratio below `(1-s)/2`.  Two facts make this
quantitative:

* `exists_uniformSignedSpectralWitness` fixes `D` and `λ` once, before the vertex count: the
  vertex count only selects which `supplyGraph` is taken, and the zig-zag degree does not depend
  on it.  (`exists_signedSpectralWitness` returns `D` and `λ` inside the existential, so the
  constant appears to depend on the instance.)
* the walk power is `r = r₀·k` with `(λ/D)^{r₀} ≤ 1/4` fixed and `k = 1 + ⌈log₂⌈2/(1-s)⌉⌉`, so the
  branching factor is `D^r = B₀^k` with `B₀ = D^{r₀}` an absolute constant, and all the dependence
  on `s` is in the explicit exponent `k`.

The result, `exists_uniformWalkHitterBranching`, is that one constant `B₀` works for every base
soundness `s`, every target error, every `γ`, every walk length and every random-string type, with

`|Sample| ≤ |Rand| · (B₀ ^ (1 + ⌈log₂⌈2/(1-s)⌉⌉)) ^ t`.

`exists_uniformWalkHitterRepeat_card` applies it to the repeated verifier of Lemma 2.11.
-/

namespace PCP.BGHSV04
section

open PCP

noncomputable section

/-! ### 1. A signed spectral witness whose degree is fixed before the vertex count -/

open PCP.Dinur.ConstraintGraph in
/-- **The RVW spectral witness, uniformly in the vertex count.**  There are a degree `D > 0` and an
eigenvalue bound `0 ≤ λ < D` such that for every `N ≥ 2` some `D`-regular graph on `Fin N` (with
loops) has a signed spectral gap witness with these parameters.

`exists_signedSpectralWitness N hN` returns `D` and `λ` inside the existential.  They do not depend
on `N`: both are read off `Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503))`, and `N` only
selects the supply graph. -/
theorem exists_uniformSignedSpectralWitness :
    ∃ (D : ℕ) (lam : ℝ), 0 < D ∧ 0 ≤ lam ∧ lam < (D : ℝ) ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ (G : PCP.Dinur.ConstraintGraph (Fin N) Unit) (_ : G.IsRegularWithLoops D),
          Nonempty (SignedSpectralGapWitness G D lam) := by
  have hc2503 : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503
  have hcard2500 : 2500 ≤ Fintype.card (ZMod 2503) := by omega
  have hD2 : 2 ≤ Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) := by
    have hqpos : 0 < Fintype.card (ZMod 2503) := by omega
    have hqq : 2 ≤ Fintype.card (ZMod 2503) * Fintype.card (ZMod 2503) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hqpos)
    exact le_trans hqq (Nat.le_mul_of_pos_left _ (by positivity))
  set Dc := Expanders.ZigZag.Dvalc (Fintype.card (ZMod 2503)) with hDcdef
  set R := Expanders.ZigZag.rvwSpectralResidual_of_field (ZMod 2503) hcard2500 with hRdef
  refine ⟨Expanders.ZigZag.RVWSpectralResidual.specDeg Dc, Expanders.ZigZag.RVWSpectralResidual.specLam Dc,
    Expanders.ZigZag.RVWSpectralResidual.specDeg_pos hD2,
    (Expanders.ZigZag.RVWSpectralResidual.specLam_pos hD2).le,
    Expanders.ZigZag.RVWSpectralResidual.specLam_lt hD2, ?_⟩
  intro N hN
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set G := PCP.Dinur.ConstraintGraph.addSelfLoopsCount
      (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N) (Expanders.ZigZag.spectralLoopCount Dc) with hGdef
  have hreg0 : (Expanders.ZigZag.supplyGraph hD2 R.Hgraph N).IsRegularWithLoops (Expanders.ZigZag.uniformDeg Dc) :=
    Expanders.ZigZag.supplyGraph_regular hD2 R.Hgraph N
  have hreg : G.IsRegularWithLoops (Expanders.ZigZag.RVWSpectralResidual.specDeg Dc) := by
    have h1 := isRegularWithLoops_addSelfLoopsCount hreg0 (Expanders.ZigZag.spectralLoopCount Dc)
    have h2 : Expanders.ZigZag.uniformDeg Dc + 2 * Expanders.ZigZag.spectralLoopCount Dc =
        Expanders.ZigZag.RVWSpectralResidual.specDeg Dc := by
      unfold Expanders.ZigZag.RVWSpectralResidual.specDeg
      rw [Expanders.ZigZag.two_mul_spectralLoopCount]
      ring
    rwa [← hGdef, h2] at h1
  exact ⟨G, hreg, ⟨R.signedWitnessAt hD2 N hN⟩⟩

/-! ### 2. The powered-walk hitter with the sample space's cardinality exposed -/

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- **`goldreichPoweredWalkHitter_of_walkLength`, with the cardinality of the sample space.**

The same conclusion, except that the degree `D` and power `r` of the walk are hypotheses rather
than chosen inside the proof, so the cardinality `|Rand|·(D^r)^{t-1}` of the sample space can be
stated. -/
theorem goldreichPoweredWalkHitter_of_walkLength_card
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    {D : ℕ} {lam : ℝ} (hDpos : 0 < D) (hlam0 : 0 ≤ lam)
    (hwit : ∀ N : ℕ, 2 ≤ N →
      ∃ (G : PCP.Dinur.ConstraintGraph (Fin N) Unit) (_ : G.IsRegularWithLoops D),
        Nonempty (SignedSpectralGapWitness G D lam))
    {r : ℕ} {s ε γ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hgap : (lam / (D : ℝ)) ^ r ≤ (1 - s) / 2)
    (hquarter : (lam / (D : ℝ)) ^ r ≤ 1 / 4)
    {t : ℕ} (ht : 0 < t)
    (hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε)
    (hreal : 2 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε)
    (hγ : 0 < γ) :
    ∃ (Sample : Type) (sampleFintype : Fintype Sample),
      0 < @Fintype.card Sample sampleFintype ∧
        @Fintype.card Sample sampleFintype ≤ Fintype.card Rand * (D ^ r) ^ t ∧
        ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
          ∀ f : EuclideanSpace ℝ Rand, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
            Probability.eventProb (fun ω : Sample =>
              γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε := by
  classical
  have hDrpos : 0 < D ^ r := pow_pos hDpos r
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    let e : Unit ≃ Rand := Fintype.equivOfCardEq (by simp [hcard1])
    refine ⟨Unit, inferInstance, by simp, ?_, ?_⟩
    · rw [Fintype.card_unit, hcard1, one_mul]
      exact Nat.one_le_iff_ne_zero.mpr (pow_pos hDrpos t).ne'
    refine ⟨{ queries := fun _ _ => e (), sound := ?_ }, ?_⟩
    · intro A hA
      have hAr : ¬ A (e ()) :=
        PCP.not_of_card_eq_one_eventProb_le_of_lt_one hcard1 hs1 A hA (e ())
      have hmono : Probability.eventProb (fun _ : Unit => ∀ _ : Fin t, A (e ())) ≤
          Probability.eventProb (fun _ : Unit => False) := by
        apply Probability.eventProb_mono
        intro _ h
        exact hAr (h ⟨0, ht⟩)
      have heta0 : 0 ≤ ε :=
        le_trans (pow_nonneg (by linarith : 0 ≤ (1 + s) / 2) _) hwalk
      exact le_trans (hmono.trans (by simp)) heta0
    · intro f hf
      have havg : Probability.avg (fun _ : Unit => f (e ())) = Probability.avg f := Probability.avg_equiv e f
      let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      have hfin : Probability.avg (fun _ : Fin t => f (e ())) = f (e ()) := Probability.avg_const _
      have hzero : Probability.eventProb (fun _ : Unit =>
          γ ≤ |Probability.avg (fun _ : Fin t => f (e ())) - Probability.avg f|) = 0 := by
        have hpoint : f (e ()) = Probability.avg f := by
          calc f (e ()) = Probability.avg (fun _ : Unit => f (e ())) := (Probability.avg_const _).symm
            _ = Probability.avg f := havg
        rw [hfin, hpoint]
        simp [not_le_of_gt hγ]
      exact hzero.le.trans (le_trans (by positivity) hwalk)
  · set N := Fintype.card Rand with hNdef
    have hNpos : 0 < N := by
      rw [hNdef]; omega
    obtain ⟨G, hreg, ⟨W⟩⟩ := hwit N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    have htheta0 : 0 ≤ (1 + s) / 2 := by linarith
    have hbound : ∀ A : Fin N → Prop, Probability.eventProb A ≤ s →
        Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ (1 + s) / 2 := by
      intro A hA
      calc Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ s + (1 - s) / 2 := add_le_add hA hgap
        _ = (1 + s) / 2 := by ring
    refine ⟨PoweredSample (Fin N) D r t, inferInstance, ?_, ?_, ?_⟩
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_pos hNpos (pow_pos hDrpos _)
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hDrpos (by omega))
    · refine ⟨{ queries := fun ω j => e (poweredQueries (nbrStep G hreg) ω j), sound := ?_ }, ?_⟩
      · intro A hA
        have hAe : Probability.eventProb (A ∘ e) ≤ s := by
          rwa [Probability.eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
        have hcore := expanderWalk_restrictedHit_le_of_bound G hreg W hDpos htheta0 r t
          hbound (A ∘ e) hAe
        exact le_trans hcore hwalk
      · intro f hf
        let g : EuclideanSpace ℝ (Fin N) := genVec (fun v => f (e v))
        have hg : ∀ v : Fin N, 0 ≤ g v ∧ g v ≤ 1 := by
          intro v
          simpa [g, genVec] using hf (e v)
        have htail := goldreich_poweredWalk_deviation_eventProb_le G hreg W hDpos ht
          hquarter g hg hγ
        have havg : Probability.avg (fun v : Fin N => f (e v)) = Probability.avg f := Probability.avg_equiv e f
        have hmean : Probability.avg g = Probability.avg f := by simpa [g, genVec] using havg
        have htail' := le_trans htail (by
          have hfactor : (1 + 2 * ((lam / (D : ℝ)) ^ r) / (1 - ((lam / (D : ℝ)) ^ r))) ≤ (2 : ℝ) := by
            have hα0 : 0 ≤ (lam / (D : ℝ)) ^ r :=
              pow_nonneg (div_nonneg hlam0 (by positivity)) r
            have hα1 : (lam / (D : ℝ)) ^ r < 1 := lt_of_le_of_lt hquarter (by norm_num)
            have hden : 0 < 1 - ((lam / (D : ℝ)) ^ r) := by linarith
            have hfrac : 2 * ((lam / (D : ℝ)) ^ r) / (1 - ((lam / (D : ℝ)) ^ r)) ≤ 1 := by
              apply (div_le_iff₀ hden).2
              nlinarith
            linarith
          exact div_le_div_of_nonneg_right hfactor (by positivity))
        rw [hmean] at htail'
        exact htail'.trans hreal

/-! ### 3. The explicit `s`-dependence of the walk power -/

/-- The walk-power multiplier: `1 + ⌈log₂⌈2/(1-s)⌉⌉`, the number of quarterings of the spectral
ratio needed to bring it below `min ((1-s)/2) (1/4)`. -/
def walkPowerMultiplier (s : ℝ) : ℕ := 1 + Nat.clog 2 ⌈2 / (1 - s)⌉₊

theorem walkPowerMultiplier_pos (s : ℝ) : 0 < walkPowerMultiplier s := by
  unfold walkPowerMultiplier; omega

/-- `(1/4)^{walkPowerMultiplier s} ≤ (1-s)/2` for `s < 1`. -/
theorem quarter_pow_walkPowerMultiplier_le {s : ℝ} (hs1 : s < 1) :
    ((1 : ℝ) / 4) ^ walkPowerMultiplier s ≤ (1 - s) / 2 := by
  have hs : (0 : ℝ) < 1 - s := by linarith
  set k := walkPowerMultiplier s with hk
  have hceil : (2 : ℝ) / (1 - s) ≤ (⌈2 / (1 - s)⌉₊ : ℝ) := Nat.le_ceil _
  have hclog : ⌈2 / (1 - s)⌉₊ ≤ 2 ^ Nat.clog 2 ⌈2 / (1 - s)⌉₊ :=
    Nat.le_pow_clog (by norm_num) _
  have hclogR : ((⌈2 / (1 - s)⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈2 / (1 - s)⌉₊ := by
    exact_mod_cast hclog
  have hstep : (2 : ℝ) / (1 - s) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈2 / (1 - s)⌉₊ := le_trans hceil hclogR
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ Nat.clog 2 ⌈2 / (1 - s)⌉₊ := by
    rw [hk, walkPowerMultiplier, pow_add, pow_one]
  have h4k : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h4kpos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hkey : (2 : ℝ) / (1 - s) ≤ (4 : ℝ) ^ k := by
    have : (2 : ℝ) / (1 - s) ≤ (2 : ℝ) ^ k := by rw [h2k]; linarith
    linarith
  have hmul : (2 : ℝ) ≤ (1 - s) * (4 : ℝ) ^ k := by
    rw [div_le_iff₀ hs] at hkey
    linarith
  rw [div_pow, one_pow, div_le_div_iff₀ h4kpos (by norm_num : (0:ℝ) < 2)]
  linarith

/-- `(1/4)^{walkPowerMultiplier s} ≤ 1/4`. -/
theorem quarter_pow_walkPowerMultiplier_le_quarter (s : ℝ) :
    ((1 : ℝ) / 4) ^ walkPowerMultiplier s ≤ 1 / 4 := by
  have h1 : ((1 : ℝ) / 4) ^ walkPowerMultiplier s ≤ ((1 : ℝ) / 4) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (walkPowerMultiplier_pos s)
  simpa using h1

/-! ### 4. The uniform branching constant -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 2.11's sample space, with a uniform branching constant.**

There is one constant `B₀ > 0`, a fixed power of the RVW zig-zag degree, such that for every base
soundness `0 ≤ s < 1`, target error `ε`, deviation `γ > 0`, walk length `t > 0` satisfying the
two walk-length conditions `((1+s)/2)^{t-1} ≤ ε` and `2/(tγ²) ≤ ε`, and every random-string type
`Rand`, there is a hitter `H` with deviation probability at most `ε` on a sample space of size

`|Sample| ≤ |Rand| · (B₀ ^ (1 + ⌈log₂⌈2/(1-s)⌉⌉)) ^ t`.

This is the quantitative form of `AdditiveRandomBitsBound`, whose additive constant is
existential for each instance. -/
theorem exists_uniformWalkHitterBranching :
    ∃ B₀ : ℕ, 0 < B₀ ∧
      ∀ {s ε γ : ℝ}, 0 ≤ s → s < 1 → 0 < γ →
        ∀ {t : ℕ}, 0 < t → ((1 + s) / 2) ^ (t - 1) ≤ ε →
          2 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε →
        ∀ (Rand : Type) [Fintype Rand] [Nonempty Rand],
          ∃ (Sample : Type) (sampleFintype : Fintype Sample),
            0 < @Fintype.card Sample sampleFintype ∧
              @Fintype.card Sample sampleFintype ≤
                Fintype.card Rand * (B₀ ^ walkPowerMultiplier s) ^ t ∧
              ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
                ∀ f : EuclideanSpace ℝ Rand, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
                  Probability.eventProb (fun ω : Sample =>
                    γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε := by
  classical
  obtain ⟨D, lam, hDpos, hlam0, hlamD, hwit⟩ := exists_uniformSignedSpectralWitness
  obtain ⟨r₀, hr₀⟩ := PCP.exists_pow_spectralGap_le_quarter hDpos hlamD
  refine ⟨D ^ r₀, pow_pos hDpos r₀, ?_⟩
  intro s ε γ hs0 hs1 hγ t ht hwalk hreal Rand _ _
  have hratio0 : 0 ≤ lam / (D : ℝ) := div_nonneg hlam0 (by positivity)
  have hpow : (lam / (D : ℝ)) ^ (r₀ * walkPowerMultiplier s) ≤
      ((1 : ℝ) / 4) ^ walkPowerMultiplier s := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hratio0 r₀) hr₀ _
  have hgap : (lam / (D : ℝ)) ^ (r₀ * walkPowerMultiplier s) ≤ (1 - s) / 2 :=
    le_trans hpow (quarter_pow_walkPowerMultiplier_le hs1)
  have hquarter : (lam / (D : ℝ)) ^ (r₀ * walkPowerMultiplier s) ≤ 1 / 4 :=
    le_trans hpow (quarter_pow_walkPowerMultiplier_le_quarter s)
  obtain ⟨Sample, sampleFintype, hpos, hcard, H, hdev⟩ :=
    goldreichPoweredWalkHitter_of_walkLength_card Rand hDpos hlam0 hwit
      hs0 hs1 hgap hquarter ht hwalk hreal hγ
  refine ⟨Sample, sampleFintype, hpos, ?_, H, hdev⟩
  rwa [pow_mul] at hcard

/-! ### 5. Lemma 2.11 with the cardinality of the sample space -/

open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 1000000 in
/-- **`goldreichPoweredWalkHitterRepeat_of_parameters_le`, with the randomness bound.**

The same conclusion, together with an explicit bound on the cardinality of the new random-string
type:

`|Sample| ≤ |Rand| · (B₀ ^ (1 + ⌈log₂⌈2/(1-s)⌉⌉)) ^ t`,

with `B₀` chosen once, before the verifier, the base soundness, the target error and the
deviation parameter.  With `t ≤ goldreichWalkLengthBound s ε γ` this bounds the randomness cost of
Lemma 2.11, which the per-instance constant of `AdditiveRandomBitsBound` does not. -/
theorem exists_uniformWalkHitterRepeat_card :
    ∃ B₀ : ℕ, 0 < B₀ ∧
      ∀ {X : Type*} {K proofLen answerBits queryCount : ℕ}
        (Rand : Type) [Fintype Rand] [Nonempty Rand]
        {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ},
        0 ≤ s → s < 1 → 0 < ε → 0 < γ → 0 < queryCount →
        ∀ Vver : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s,
          (∀ x R, Set.Nonempty
            {w : Fin queryCount → Fin (2 ^ answerBits) |
              Vver.toQueryVerifier.acceptLocal x R w}) →
          Vver.RobustSoundness ρ →
          ∃ (t : ℕ) (Sample : Type) (sampleFintype : Fintype Sample),
            0 < t ∧ t ≤ goldreichWalkLengthBound s ε γ ∧
              0 < @Fintype.card Sample sampleFintype ∧
                @Fintype.card Sample sampleFintype ≤
                  Fintype.card Rand * (B₀ ^ walkPowerMultiplier s) ^ t ∧
                ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
                  (PCPPVerifier.hitterRepeat Vver H).RobustSoundnessProb (ρ - γ) ε := by
  obtain ⟨B₀, hB₀, hmain⟩ := exists_uniformWalkHitterBranching
  refine ⟨B₀, hB₀, ?_⟩
  intro X K proofLen answerBits queryCount Rand _ _ L δ s ε γ ρ hs0 hs1 hε0 hγ hq Vver
    hlocal hrobust
  obtain ⟨t, ht, htle, hwalk, hreal⟩ := exists_goldreich_walkLength_le hs0 hs1 hε0 hγ
  obtain ⟨Sample, sampleFintype, hpos, hcard, H, hdev⟩ :=
    hmain hs0 hs1 hγ ht hwalk hreal Rand
  refine ⟨t, Sample, sampleFintype, ht, htle, hpos, hcard, H, ?_⟩
  apply PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hq Vver H hlocal hrobust (le_of_lt hγ)
  intro f hf
  have hgen : ∀ v : Rand, 0 ≤ genVec f v ∧ genVec f v ≤ 1 := by
    intro v
    simpa [genVec] using hf v
  simpa [genVec, Probability.avg] using hdev (genVec f) hgen

end

end
end PCP.BGHSV04
