import UniqueGames.DKKMS.Statements
import UniqueGames.KhotODonnell.Computable.OuterTableReader
import UniqueGames.DKKMS.TheoremB.FrontierReduction
import UniqueGames.DKKMS.TheoremB.FrontierFallback
import UniqueGames.DKKMS.Applications.MaxCutGainArithmetic
import UniqueGames.DKKMS.Applications.MaxCutGainPoly
import UniqueGames.KhotODonnell.Computable.RationalEps

namespace UniqueGames.DKKMS.TheoremB

/-- The weighted Unique Games reduction in the Frontier polynomial-time model. -/
def EncodedUGHalfPolyAt (ES : InstanceEncoding BundledThreeLin) (ε₀ s γ : ℝ) (K : ℕ) : Prop :=
  EncodedGapReducesPoly ES multWeightedGameEncoding (Gap3LinYes ε₀) (Gap3LinNo s)
    (fun Q : MultWeightedGame =>
      Q.sA ≤ K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2))
    (fun Q : MultWeightedGame =>
      Q.sA ≤ K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No γ)

/-- The Frontier reduction with one alphabet size on the entire promise. -/
def EncodedUGHalfPolyAtFixedAlphabet (ES : InstanceEncoding BundledThreeLin)
    (ε₀ s γ : ℝ) (K : ℕ) : Prop :=
  EncodedGapReducesPoly ES multWeightedGameEncoding (Gap3LinYes ε₀) (Gap3LinNo s)
    (fun Q : MultWeightedGame =>
      Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2))
    (fun Q : MultWeightedGame =>
      Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No γ)

theorem exists_encodedUGHalfPolyAt_fixedAlphabet (s : ℝ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℕ, 0 < K ∧
      EncodedUGHalfPolyAtFixedAlphabet bundledThreeLinEncoding ε₀ s γ K := by
  obtain ⟨d, hd⟩ := exists_nat_gt (6 / γ)
  have hdR : (0 : ℝ) < d := (div_pos (by norm_num) hγ).trans hd
  have hdN : 0 < d := by exact_mod_cast hdR
  let δ : ℝ := 1 / d
  have hδ : 0 < δ := one_div_pos.mpr hdR
  have hδγ : 6 * δ ≤ γ := by
    dsimp only [δ]
    rw [mul_one_div]
    apply (div_le_iff₀ hdR).2
    simpa only [mul_comm γ] using ((div_lt_iff₀ hγ).1 hd).le
  have hpad : (d : ℝ) * (2 * (δ + 1 / (d : ℝ))) ≤ (4 : ℕ) := by
    change (d : ℝ) * (2 * (1 / (d : ℝ) + 1 / (d : ℝ))) ≤ 4
    apply le_of_eq
    field_simp [hdR.ne']
    <;> ring
  obtain ⟨ε₀, hε, hgap, k, K, hk, hKpos, hcore⟩ :=
    exists_encodedFoldedUniqueGame_fixedAlphabet s hs δ hδ d 4 d hdN hdN hpad
  obtain ⟨r, hsr, hrε⟩ := exists_rat_btwn (show s < 1 - ε₀ by linarith)
  obtain ⟨num, den, hden, _, hr⟩ := exists_foldRestrictionNumeratorDenominator
    (ratCast_mem_ratReals r) (hs₀.trans hsr.le) (by linarith)
  have ha : (d : ℝ) / ((d : ℝ) + 4) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hb : (4 : ℝ) / ((d : ℝ) + 4) ≤ 4 * δ := by
    dsimp only [δ]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hdR (by linarith)
  have hbound : (d : ℝ) / ((d : ℝ) + (4 : ℕ)) * (δ / 2 + 1 / (d : ℝ)) +
      (4 : ℕ) / ((d : ℝ) + (4 : ℕ)) ≤ γ := by
    norm_num only [Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_right ha (show 0 ≤ δ / 2 + δ by positivity)
    change (d : ℝ) / ((d : ℝ) + 4) * (δ / 2 + δ) + 4 / ((d : ℝ) + 4) ≤ γ
    linarith
  obtain ⟨f, hf, hy, hn⟩ := hcore
  by_cases hno : ∃ I, Gap3LinNo s I ∧ NonDegenerate k I
  · obtain ⟨I, hI⟩ := hno
    obtain ⟨Q, _, hsize, hu, hq⟩ := hn I hI
    have hrecip : 1 / (K : ℝ) ≤ γ := by
      have hA : 0 < Q.toWeighted.sA := by change 0 < Q.sA; rwa [hsize]
      have h := uniqueGame_one_div_le_soundness hA hu (fun c => (hq c).trans hbound)
      change 1 / (Q.sA : ℝ) ≤ γ at h
      simpa only [hsize] using h
    let : NeZero K := ⟨hKpos.ne'⟩
    refine ⟨ε₀, hε, K, hKpos,
      encodedGapReducesPoly_addFixedAlphabetFallback hk hden (hr.symm ▸ hsr)
        (hr.symm ▸ hrε.le) hrecip ⟨f, hf, hy, ?_⟩⟩
    intro I hI
    obtain ⟨P, he, hsize, hu, hn⟩ := hn I hI
    exact ⟨P, he, hsize, hu, fun c => (hn c).trans hbound⟩
  · let : NeZero d := ⟨hdN.ne'⟩
    have hrecip : 1 / (d : ℝ) ≤ γ := by dsimp [δ] at hδγ; linarith [one_div_pos.mpr hdR]
    let P := identityUniqueFallback d
    refine ⟨ε₀, hε, d, hdN,
      encodedGapReducesPoly_addFixedAlphabetFallback hk hden (hr.symm ▸ hsr)
        (hr.symm ▸ hrε.le) hrecip ?_⟩
    exact ⟨fun _ => P.encode, Turing.MultiTapeTM.ComputableInPolyTime.const _, fun _ _ =>
        ⟨P, rfl, rfl, identityUniqueFallback_isUniqueGame d, identityUniqueFallback_yes d⟩,
      fun I hI => (hno ⟨I, hI⟩).elim⟩

theorem exists_encodedUGHalfPolyAt (s : ℝ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℕ, EncodedUGHalfPolyAt bundledThreeLinEncoding ε₀ s γ K := by
  obtain ⟨ε₀, hε, K, _, f, hf, hy, hn⟩ := exists_encodedUGHalfPolyAt_fixedAlphabet s hs₀ hs γ hγ
  refine ⟨ε₀, hε, K, f, hf, ?_, ?_⟩
  · intro I hI
    obtain ⟨P, hP, hK, hu, hyes⟩ := hy I hI
    exact ⟨P, hP, hK.le, hu, hyes⟩
  · intro I hI
    obtain ⟨P, hP, hK, hu, hno⟩ := hn I hI
    exact ⟨P, hP, hK.le, hu, hno⟩

theorem exists_encodedUGHalfPolyAt_fixedAlphabet_of_lt_one (s : ℝ) (hs : s < 1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℕ, 0 < K ∧
      EncodedUGHalfPolyAtFixedAlphabet bundledThreeLinEncoding ε₀ s γ K := by
  obtain ⟨ε₀, hε, K, hK, f, hf, hy, hn⟩ :=
    exists_encodedUGHalfPolyAt_fixedAlphabet (max s 0) (le_max_right _ _)
      (max_lt hs zero_lt_one) γ hγ
  refine ⟨ε₀, hε, K, hK, f, hf, hy, fun I hI => hn I ?_⟩
  exact fun x => (hI x).trans (le_max_left _ _)

/-- Theorem B at the concrete Gap3Lin encoding, in the CSLib Frontier polynomial-time model. -/
theorem weightedUGHalfPoly_frontier :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∀ γ : ℝ, 0 < γ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℕ,
        EncodedUGHalfPolyAt bundledThreeLinEncoding ε₀ s γ K := by
  refine ⟨1 / 2, le_rfl, by norm_num, fun γ hγ => ?_⟩
  exact exists_encodedUGHalfPolyAt (1 / 2) (by norm_num) (by norm_num) γ hγ

theorem gap3Lin_to_koGraph_encodedPoly {ES : InstanceEncoding BundledThreeLin} {ε₀ s : ℝ} {K : ℕ}
    (q δ etaq : ℚ) (c : ℕ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (etaq : ℝ))
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100) (hδ : (0 : ℝ) < (δ : ℝ))
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ KhotODonnell.koEta (q : ℝ))
    (hB : EncodedUGHalfPolyAt ES ε₀ s (KhotODonnell.koGamma (q : ℝ) / 2) K) :
    EncodedGapReducesPoly ES Hardness.bundledGraphEncoding (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun Γ : BundledGraph => ∃ t : Fin Γ.n → Bool,
        1 / 2 + (q : ℝ) / 9 - (δ : ℝ) - (etaq : ℝ) ≤ Γ.cutFraction t)
      (fun Γ : BundledGraph => ∀ t : Fin Γ.n → Bool,
        Γ.cutFraction t ≤ 1 / 2 + KhotODonnell.koGoodThreshold (q : ℝ) + (δ : ℝ) + (etaq : ℝ)) :=
  hB.trans (KhotODonnell.RamMiddle.encodedGapReducesPoly_koGraphBounded K q δ etaq c hq0 hq1 heta
    hq hq' hδ hc)

/-- The sharp Max-Cut-Gain reduction from a regular ThreeLin gap at soundness `s`. -/
theorem maxCutGainSharp_frontierAt (s : ℝ) (hs0 : 0 ≤ s) (hs : s < 1)
    (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ maxCutGainEpsMax) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      MaxCutGainHardnessPoly bundledThreeLinEncoding (Gap3LinYes ε₀) (Gap3LinNo s)
        maxCutGainC1Sharp ε := by
  have hC := KhotODonnell.koSoundnessConst_pos
  have hsmall : ε ≤ 1 / 1200 := hle.trans maxCutGainEpsMax_le_small
  have hL693 : 6.93 ≤ Real.log (1 / ε) :=
    le_trans log_1200_gt.le (le_log_one_div hε (by norm_num) (by linarith))
  have hLpos : (0 : ℝ) < Real.log (1 / ε) := by linarith
  obtain ⟨q, -, hq100, hqge, hqle⟩ :=
    KhotODonnell.exists_rat_eps_approx (show (0 : ℝ) < 12 * ε by linarith)
      (show (12 : ℝ) * ε ≤ 1 / 100 by linarith) hε
  have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) hqge
  have hq13 : (q : ℝ) ≤ 13 * ε := by linarith
  have hL'pos : 0 < Real.log (1 / (q : ℝ)) := KhotODonnell.log_inv_pos hqR hq100
  have hratio : Real.log (1 / ε) ≤ 1.7 * Real.log (1 / (q : ℝ)) := by
    have h1 : Real.log (1 / (13 * ε)) ≤ Real.log (1 / (q : ℝ)) :=
      KhotODonnell.log_inv_antitone hqR hq13
    have h2 := log_one_div_split13 hε
    have h3 := log_13_lt
    linarith
  obtain ⟨d, hd0, hd⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ε / Real.log (1 / ε) / 2 from
      div_pos (div_pos hε hLpos) two_pos)
  have hδη : (d : ℝ) + (d : ℝ) ≤ ε / Real.log (1 / ε) := by linarith
  have hetapos : 0 < KhotODonnell.koEta (q : ℝ) := KhotODonnell.koEta_pos hqR hq100
  have hceil : (1 : ℝ) / KhotODonnell.koEta (q : ℝ) ≤ (⌈1 / KhotODonnell.koEta (q : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hc : (1 : ℝ) / ((⌈1 / KhotODonnell.koEta (q : ℝ)⌉₊ : ℝ) + 1)
      ≤ KhotODonnell.koEta (q : ℝ) := by
    have hinvpos : (0 : ℝ) < 1 / KhotODonnell.koEta (q : ℝ) := one_div_pos.mpr hetapos
    have h1 : (1 : ℝ) / ((⌈1 / KhotODonnell.koEta (q : ℝ)⌉₊ : ℝ) + 1)
        ≤ 1 / (1 / KhotODonnell.koEta (q : ℝ)) :=
      one_div_le_one_div_of_le hinvpos (by linarith)
    rwa [one_div_one_div] at h1
  have hγ : 0 < KhotODonnell.koGamma (q : ℝ) / 2 := by
    linarith [KhotODonnell.koGamma_pos hqR hq100]
  obtain ⟨ε₀, hε₀, K, hB⟩ :=
    exists_encodedUGHalfPolyAt s hs0 hs (KhotODonnell.koGamma (q : ℝ) / 2) hγ
  obtain ⟨f, hf, hy, hn⟩ := gap3Lin_to_koGraph_encodedPoly q d d
    ⌈1 / KhotODonnell.koEta (q : ℝ)⌉₊ hqR.le (by linarith) hd0 hqR hq100 hd0 hc hB
  refine ⟨ε₀, hε₀, f, hf, ?_, ?_⟩
  · intro I h
    obtain ⟨G, hG, t, ht⟩ := hy I h
    exact ⟨G, hG, t, by linarith [yes_side_arith_poly hε hL693 hqge hδη]⟩
  · intro I h
    obtain ⟨G, hG, hv⟩ := hn I h
    refine ⟨G, hG, fun t => (hv t).trans ?_⟩
    unfold KhotODonnell.koGoodThreshold maxCutGainC1Sharp
    have ha := no_side_arith_poly hC hLpos hL'pos hratio hε hq13 hδη
    linarith

/-- The sharp Max-Cut-Gain corollary on the concrete Gap3Lin encoding. -/
theorem maxCutGainSharp_frontier :
    MaxCutGainSharpPolyObligation bundledThreeLinEncoding :=
  ⟨1 / 2, le_rfl, by norm_num, maxCutGainC1Sharp, maxCutGainC1Sharp_pos, maxCutGainEpsMax,
    maxCutGainEpsMax_pos, maxCutGainSharp_frontierAt (1 / 2) (by norm_num) (by norm_num)⟩

end UniqueGames.DKKMS.TheoremB

namespace UniqueGames.DKKMS

/-- The Max-Cut-Gain obligation at the concrete bundled ThreeLin encoding. -/
theorem maxCutGainSharpPolyObligation_bundled :
    MaxCutGainSharpPolyObligation bundledThreeLinEncoding :=
  TheoremB.maxCutGainSharp_frontier

end UniqueGames.DKKMS
