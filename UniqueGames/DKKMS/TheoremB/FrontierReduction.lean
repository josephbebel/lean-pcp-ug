import UniqueGames.DKKMS.TheoremB.FrontierPadding
import UniqueGames.DKKMS.TheoremB.FrontierValue
import UniqueGames.DKKMS.TheoremB.RationalWeights
import UniqueGames.DKKMS.EncodedGapReduction

namespace UniqueGames.DKKMS.TheoremB

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open ThreeLin ThreeLin.FoldedEnumerate

theorem exists_foldRestrictionNumeratorDenominator {β : ℝ} (hβ : β ∈ ratReals)
    (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∃ num den : ℕ, 0 < den ∧ num ≤ den ∧ (num : ℝ) / den = β := by
  obtain ⟨q, rfl⟩ := mem_ratReals.mp hβ
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast h0
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hrat : ((q.num.toNat : ℕ) : ℝ) / q.den = (q : ℝ) := by
    rw [hnum]
    exact (Rat.cast_def q).symm
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_, hrat⟩
  have he := (div_le_one hden).mp (hrat ▸ h1)
  exact_mod_cast he

/-- Fold the selected subspaces, square the resulting game, and pad its completeness. -/
def encodedFoldedUniqueGame (k ell num den precision padNum padDen : ℕ) (w : List Bool) :
    List Bool :=
  encodedPaddedSquare precision padNum padDen (encodedFoldedGame k ell num den w)

theorem encodedFoldedUniqueGame_computableInPolyTime
    (k ell num den precision padNum padDen : ℕ) :
    ComputableInPolyTime (encodedFoldedUniqueGame k ell num den precision padNum padDen)
      encBits encBits :=
  (encodedPaddedSquare_computableInPolyTime precision padNum padDen).comp
    (encodedFoldedGame_computableInPolyTime k ell num den)

theorem encodedFoldedUniqueGame_gap (I : BundledThreeLin)
    (k ell num den precision padNum padDen : ℕ)
    (hthin : I.inst.PairwiseThin) (hd : 0 < den) (hn : num ≤ den)
    (hne : (I.inst.legitTuples k).Nonempty) (hlk : ell + 2 < k) (hell : 1 ≤ ell)
    (hp : 0 < precision) (hpd : 0 < padDen)
    (h0 : 0 ≤ (num : ℝ) / den) (h1 : (num : ℝ) / den ≤ 1) (helk : ell ≤ k)
    (δ no : ℝ) (hpad : (padDen : ℝ) * (2 * (δ + 1 / (precision : ℝ))) ≤ padNum) :
    let G := foldedGame hthin ((num : ℝ) / den) h0 h1 hne helk hlk
    ∃ P : MultWeightedGame,
      encodedFoldedUniqueGame k ell num den precision padNum padDen I.encode = P.encode ∧
      P.toWeighted.IsUniqueGame ∧ P.sA = (supportMasks ell).length ∧
      ((∃ τ : G.Assignment, 1 - δ ≤ G.value τ) → P.toWeighted.Yes (1 / 2)) ∧
      ((∀ τ : G.Assignment, G.value τ ≤ no) → P.toWeighted.No
        ((padDen : ℝ) / (padDen + padNum : ℝ) * (no / 2 + 1 / (precision : ℝ)) +
          (padNum : ℝ) / (padDen + padNum : ℝ))) := by
  intro G
  let Q := foldedGameFromInstance I k ell num den hthin hd hn hne hlk
  have hQ := foldedGameFromInstance_isDTo1 I k ell num den hthin hd hn hne hlk hell
  obtain ⟨P, hwire, hunique, hsize, hyes, hno⟩ :=
    encodedPaddedSquare_gap precision padNum padDen hp hpd Q hQ δ no hpad
  have hencode : Q.encode = encodedFoldedGame k ell num den I.encode :=
    foldedGameFromInstance_encode I k ell num den hthin hd hn hne hlk
  refine ⟨P, ?_, hunique, hsize, ?_, ?_⟩
  · unfold encodedFoldedUniqueGame
    rw [← hencode]
    exact hwire
  · exact fun h => hyes ((foldedGameFromInstance_gap I k ell num den hthin hd hn
      hne hlk h0 h1 helk (1 - δ)).1.mpr h)
  · exact fun h => hno ((foldedGameFromInstance_gap I k ell num den hthin hd hn
      hne hlk h0 h1 helk no).2.mpr h)

/-- The nondegenerate reduction uses the same alphabet size on both promise sides. -/
theorem exists_encodedFoldedUniqueGame_fixedAlphabet (s : ℝ) (hs : s < 1) (δ : ℝ) (hδ : 0 < δ)
    (precision padNum padDen : ℕ) (hp : 0 < precision) (hpd : 0 < padDen)
    (hpad : (padDen : ℝ) * (2 * (δ + 1 / (precision : ℝ))) ≤ padNum) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧ ∃ k K : ℕ, 13 ≤ k ∧ 0 < K ∧
      EncodedGapReducesPoly bundledThreeLinEncoding multWeightedGameEncoding
        (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
        (fun I => Gap3LinNo s I ∧ NonDegenerate k I)
        (fun P : MultWeightedGame =>
          P.sA = K ∧ P.toWeighted.IsUniqueGame ∧ P.toWeighted.Yes (1 / 2))
        (fun P : MultWeightedGame => P.sA = K ∧ P.toWeighted.IsUniqueGame ∧ P.toWeighted.No
          ((padDen : ℝ) / (padDen + padNum : ℝ) * (δ / 2 + 1 / (precision : ℝ)) +
            (padNum : ℝ) / (padDen + padNum : ℝ))) := by
  obtain ⟨ε₀, hε₀, hgap, m, k, hm, hmδ, f, hshape, hrat, hyes, hno⟩ :=
    weightedMainResultOn_rationalFoldedShape s hs δ hδ
  obtain ⟨hk13, ell, β, h0, h1, hell, hlk, hratβ, hell2, hfold, _⟩ := hshape
  obtain ⟨num, den, hd, hn, hβ⟩ := exists_foldRestrictionNumeratorDenominator hratβ h0 h1
  subst β
  have hwire (I : BundledThreeLin) (h : NonDegenerate k I) :=
    encodedFoldedUniqueGame_gap I k ell num den precision padNum padDen
      I.regular.thin hd hn h.1 hlk (by omega) hp hpd h0 h1 hell δ δ hpad
  have hmem : List.replicate ell false ∈ supportMasks ell := (mem_supportMasks _ _).mpr (by simp)
  refine ⟨ε₀, hε₀, hgap, k, (supportMasks ell).length, hk13, List.length_pos_of_mem hmem,
    encodedFoldedUniqueGame k ell num den precision padNum padDen,
    encodedFoldedUniqueGame_computableInPolyTime k ell num den precision padNum padDen,
    ?_, ?_⟩
  · intro I ⟨hy, hnd⟩
    obtain ⟨P, henc, hu, hK, hyP, _⟩ := hwire I hnd
    have h := (hyes I ⟨hy, hnd⟩).2.2.2
    rw [hfold I hnd] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨P, henc, hK, hu, hyP ⟨ofBundledAssignment _ _ _ _ _ _ c, ?_⟩⟩
    rw [value_ofBundledAssignment]
    exact hc
  · intro I ⟨hn', hnd⟩
    obtain ⟨P, henc, hu, hK, _, hnP⟩ := hwire I hnd
    have h := (hno I ⟨hn', hnd⟩).2.2
    rw [hfold I hnd] at h
    refine ⟨P, henc, hK, hu, hnP fun c => ?_⟩
    have hc := h (toBundledAssignment _ _ _ _ _ _ c)
    rw [value_toBundledAssignment] at hc
    exact hc

theorem exists_encodedFoldedUniqueGame (s : ℝ) (hs : s < 1) (δ : ℝ) (hδ : 0 < δ)
    (precision padNum padDen : ℕ) (hp : 0 < precision) (hpd : 0 < padDen)
    (hpad : (padDen : ℝ) * (2 * (δ + 1 / (precision : ℝ))) ≤ padNum) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧ ∃ k K : ℕ, 13 ≤ k ∧
      EncodedGapReducesPoly bundledThreeLinEncoding multWeightedGameEncoding
        (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
        (fun I => Gap3LinNo s I ∧ NonDegenerate k I)
        (fun P : MultWeightedGame =>
          P.sA ≤ K ∧ P.toWeighted.IsUniqueGame ∧ P.toWeighted.Yes (1 / 2))
        (fun P : MultWeightedGame => P.sA ≤ K ∧ P.toWeighted.IsUniqueGame ∧ P.toWeighted.No
          ((padDen : ℝ) / (padDen + padNum : ℝ) * (δ / 2 + 1 / (precision : ℝ)) +
            (padNum : ℝ) / (padDen + padNum : ℝ))) := by
  obtain ⟨ε₀, hε₀, hgap, k, K, hk, _, f, hf, hy, hn⟩ :=
    exists_encodedFoldedUniqueGame_fixedAlphabet s hs δ hδ precision padNum padDen hp hpd hpad
  refine ⟨ε₀, hε₀, hgap, k, K, hk, f, hf, ?_, ?_⟩
  · intro I hI
    obtain ⟨P, hP, hK, hu, hyes⟩ := hy I hI
    exact ⟨P, hP, hK.le, hu, hyes⟩
  · intro I hI
    obtain ⟨P, hP, hK, hu, hno⟩ := hn I hI
    exact ⟨P, hP, hK.le, hu, hno⟩

end UniqueGames.DKKMS.TheoremB
