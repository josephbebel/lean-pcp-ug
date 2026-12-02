import Hardness.BhangaleKhot.Emitter.Bridge
import UniqueGames.DKKMS.MainResult.Section53
import UniqueGames.DKKMS.MainResult.Weighted
import UniqueGames.DKKMS.Completeness.TupleDegree
import UniqueGames.DKKMS.Completeness.EdgeLabels

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin UniqueGames.ConstantRegime

open scoped BigOperators

/-- **The folded-game emitter is a polynomial-time gap reduction.**  For `s < 1` and every `δ > 0`
there are `ε₀ > 0` and `ℓ` such that `3`-Lin with YES = `(1 - ε₀)`-satisfiable and NO = at most
`s`-satisfiable reduces in polynomial time to the problem with YES = `SplitSrcYes ℓ δ` and
NO = `SplitSrcNo ℓ δ`. -/
theorem foldedEmitterGap_mapsTo (s : ℝ) (hs1 : s < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ ell : ℕ,
      ∃ Pa : Params, Good Pa ∧ ∃ P : BundledThreeLin → MultWeightedGame,
        (∀ I, NonDegenerate Pa.k I → P I = foldedMult Pa I) ∧
        (∀ I, Gap3LinYes ε₀ I → SplitSrcYes ell δ (P I)) ∧
        (∀ I, Gap3LinNo s I → SplitSrcNo ell δ (P I)) := by
  classical
  intro δ hδ
  -- `ℓ`: past soundness's threshold, and with `2^{-(ℓ-1)} ≤ δ` for the fallback
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 / δ < (2 : ℝ) ^ t := pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨ℓ₀, hl⟩ := foldedGame_soundness_ratBeta s hs1 (δ / 2) (by linarith)
  set e : ℕ := max ℓ₀ t with he_def
  have hell₀ : ℓ₀ ≤ e + 1 := by omega
  obtain ⟨k₀, hk⟩ := hl (e + 1) hell₀
  -- `k`: past the soundness threshold `k₀`, past `ℓ + 3` and `13`, and with the discarded mass at
  -- most `δ/2`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) ^ (e + 1 + 2) * 2 / δ < 2 ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  set k : ℕ := max (max k₀ (e + 4)) (max n 13) with hk_def
  obtain ⟨β, ⟨q, hq⟩, hβ, hmain⟩ := hk k (by omega)
  obtain ⟨C, hCpos, hdeg⟩ := exists_tupleDeg_bound k
  have hqpos : 0 < q := by exact_mod_cast (hq ▸ hβ.1 : (0 : ℝ) < q)
  have hq1 : q ≤ 1 := by exact_mod_cast (hq ▸ hβ.2 : (q : ℝ) ≤ 1)
  -- the parameters
  set Pa : Params := ⟨k, e, q.num.toNat, q.den⟩ with hPa_def
  have hβeq : βof Pa = β := by
    rw [hq, βof]
    have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      have : (0 : ℤ) ≤ q.num := (Rat.num_nonneg.2 hqpos.le)
      exact_mod_cast Int.toNat_of_nonneg this
    simp only [hPa_def]
    rw [hnum]
    exact_mod_cast (Rat.num_div_den q)
  subst hβeq
  have hP : Good Pa := by
    refine ⟨show 13 ≤ k by omega, show e + 3 < k by omega, ?_, ?_⟩
    · show 0 < q.num.toNat
      have : 0 < q.num := Rat.num_pos.2 hqpos
      omega
    · show q.num.toNat ≤ q.den
      have h := Rat.num_le_denom_iff.2 hq1
      omega
  -- the discarded mass
  have htail : (2 : ℝ) ^ (e + 1 + 2) / 2 ^ k ≤ δ / 2 := by
    have hnk : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have : (2 : ℝ) ^ (e + 1 + 2) * 2 / δ < 2 ^ k := lt_of_lt_of_le hn hnk
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hgood_lb : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (e + 1 + 2) / 2 ^ k := by
    have : δ / 2 ≤ 1 / 2 ∨ 1 / 2 < δ / 2 := le_or_gt _ _
    -- the tail is at most `2^{ℓ+2}/2^k ≤ 1/2` since `ℓ + 3 ≤ k`
    have h2 : (2 : ℝ) ^ (e + 1 + 2) / 2 ^ k ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (e + 1 + 2) * 2 ≤ 2 ^ k := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  -- `ε₀`
  let ε₀ : ℝ := min (δ / (2 * (C * k))) ((1 - s) / 2)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by linarith)
  have hε₀gap : ε₀ < 1 - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε₀raw : ε₀ ≤ δ / (2 * (C * k)) := min_le_left _ _
  have hfb : ((2 : ℝ) ^ e)⁻¹ ≤ δ := by
    have hte : (2 : ℝ) ^ t ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 1 / δ < 2 ^ e := ht.trans_le hte
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  -- the map
  let P : BundledThreeLin → MultWeightedGame := fun I =>
    if NonDegenerate k I then foldedMult Pa I
    else if Gap3LinYes ε₀ I then fbYes Pa else fbNo Pa
  refine ⟨ε₀, hε₀, e + 1, Pa, hP, P, ?_, ?_, ?_⟩
  · intro I hnd
    exact if_pos hnd
  · -- YES
    intro I hy
    by_cases hnd : NonDegenerate k I
    · simp only [P, if_pos hnd]
      refine ⟨foldedMult_shape Pa I, ?_⟩
      obtain ⟨α, hsat⟩ := hy
      have hgood : 1 - (2 : ℝ) ^ (e + 1 + 2) / 2 ^ k ≤ goodMass I.inst (βof Pa) (e + 1) k :=
        one_sub_le_goodMass hP.h0 hP.h1 hnd.1 hP.hell
      have hgpos : 0 < goodMass I.inst (βof Pa) (e + 1) k := by linarith
      have hdegI : ∀ f : Fin I.m, (tupleDeg I.inst k f : ℝ) * (Fintype.card (Fin I.m) : ℝ)
          ≤ C * k * ((legitTuples I.inst k).card : ℝ) := by
        intro f
        rw [Fintype.card_fin]
        exact hdeg I f
      have hparam : ε₀ * C * k / goodMass I.inst (βof Pa) (e + 1) k ≤ δ := by
        rw [div_le_iff₀ hgpos]
        have hCk : 0 < C * k := by positivity
        have : ε₀ * C * k ≤ δ / 2 := by
          calc ε₀ * C * k = ε₀ * (C * k) := by ring
            _ ≤ δ / (2 * (C * k)) * (C * k) := by gcongr
            _ = δ / 2 := by field_simp
        nlinarith
      have hloss := (completeness_loss_le (β := βof Pa) (ell := e + 1) hnd.1 hsat hε₀.le
        hCpos.le hgpos hdegI).trans hparam
      have hrem := exists_removal (ell := e + 1) I.regular.thin hP.h0 hP.h1 hnd.1 hP.hell
        hP.hlk' α
      exact foldedMult_yes Pa hP I hnd.1 _ (ClassUnassignable I.inst α)
        (hrem.1.trans hloss) hrem.2
    · simp only [P, if_neg hnd, if_pos hy]
      exact ⟨fallbackCore_shape Pa, fbYes_strong Pa δ hδ.le⟩
  · -- NO
    intro I hno
    by_cases hnd : NonDegenerate k I
    · simp only [P, if_pos hnd]
      refine ⟨foldedMult_shape Pa I, ?_⟩
      refine foldedMult_no Pa hP I hnd.1 (γ := δ) fun c => ?_
      have hv := hmain I hno hnd.1 hnd.2 hP.hell hP.hlk' c
      linarith
    · have hnotYes : ¬ Gap3LinYes ε₀ I := by
        rintro ⟨x, hx⟩
        have := hno x
        linarith
      simp only [P, if_neg hnd, if_neg hnotYes]
      refine ⟨fbNo_shape Pa, fun c => ?_⟩
      rw [fbNo_value]
      exact hfb

end Hardness.BhangaleKhot.Poly.FE
