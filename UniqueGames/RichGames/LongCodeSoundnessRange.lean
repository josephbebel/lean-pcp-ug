import UniqueGames.RichGames.InfluentialEdges
import UniqueGames.RichGames.Section4.AnalyticRange

/-!
# Rich Games long-code soundness from two-to-one fourth moments

A positive mass of influential edges is available for every accepting assignment.
Where the two-to-one fourth-moment estimate applies, Lemma 3.1 and richness transfer
the uniform list-decoding failure bound to the source edge law. The surviving
mass gives a deterministic source strategy of value above a uniform positive threshold.
-/

namespace UniqueGames.RichGames

open Games Finset Slice.SymmetricGroup

noncomputable section

universe w

/-- From the two-to-one fourth-moment bound, the probability of failing to decode an influential
restriction coordinate with success probability at least `τ/d` is at most `ζ`. -/
theorem decode_of_mainAnalyticLemma_of_fourthMomentBound
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, 1 ≤ d → ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, TwoToOneFourthMomentBound (n - 1) (2 * d) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
              decodeProb d τ f π j < τ / (d : ℝ)).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  obtain ⟨γ, hγ, hmain⟩ := mainAnalyticLemma_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d hd => ?_⟩
  obtain ⟨τ, hτ, hbound⟩ := hmain d
  refine ⟨τ, hτ, fun n hn f hf hmass => ?_⟩
  exact (decodeFailFraction_le_influentialPreimageFraction hτ hd δ f hf).trans
    ((influentialPreimageFraction_le_badRestrictionFraction n d δ τ f).trans (hbound n hn f hf hmass))

/-- Soundness of the concrete folded weighted test from the two-to-one fourth-moment bound.
The degree cutoff is chosen with the noise and soundness parameters, before the source instance. -/
theorem ugTest_soundness_of_fourthMomentBound (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ρ : NNReal, ∃ hρ : ρ ≤ 1, ρ < 1 ∧ 1 - (ρ : ℝ) ≤ ε ∧
      ∃ d : ℕ, 1 ≤ d ∧ ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
        ∀ {L R Ω : Type w} [Fintype L] [Fintype R] [Fintype Ω]
          [DecidableEq L] [DecidableEq R] [DecidableEq Ω] {n : ℕ}
          (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω),
          0 < n → TwoToOneFourthMomentBound (n - 1) (2 * d) →
          (∀ ω, IsDToOne 2 (Pg.proj ω)) → IsRichE Pg →
          ∀ F : Strategy (L × LongCodePoint (k + 2) (2 * n))
              (L × LongCodePoint (k + 2) (2 * n)) (ZMod (k + 2)) (ZMod (k + 2)),
            ε ≤ (ugTest (m := k + 2) Pg ρ hρ).winProb F →
              ∃ σ : Strategy R L (Fin n) (Fin (2 * n)), η < Pg.winProb σ := by
  classical
  obtain ⟨k, ρ, hρ, hρlt, hρε, δ, hδ, hedges⟩ := exists_fiber_prob_influential_edges.{w} ε hε
  have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := ρ.coe_nonneg
  have hρ1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
  have hρ1' : (ρ : ℝ) < 1 := by exact_mod_cast hρlt
  let A : ℝ := δ / 2 * (ε / (4 * ((k + 2 : ℕ) : ℝ)))
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨γ, hγ, hdecode⟩ :=
    decode_of_mainAnalyticLemma_of_fourthMomentBound (k + 2) (by omega) (δ / 2) (A / 2)
      (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hγ hρ1'
  let d : ℕ := max 1 N
  have hd : 1 ≤ d := le_max_left _ _
  have hdγ : ((ρ : ℝ)) ^ (2 * (d + 1)) ≤ γ := by
    have hNd : N ≤ d := le_max_right _ _
    exact (pow_le_pow_of_le_one hρ0 hρ1 (show N ≤ 2 * (d + 1) by omega)).trans hN.le
  obtain ⟨τ, hτ, hfail⟩ := hdecode d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hτd : 0 < τ / (d : ℝ) := div_pos hτ hdR
  let η := min ε (τ / (d : ℝ) * (A / 2) / 2)
  refine ⟨k, ρ, hρ, hρlt, hρε, d, hd, η, lt_min hε (by positivity), min_le_left _ _, ?_⟩
  intro L R Ω _ _ _ _ _ _ n Pg hn hsize h2 hrich F hF
  obtain ⟨r, G, _, a, hagree⟩ := hedges Pg hn F hF
  let f (u : L) := longCodeNoise (q := k + 2) (ρ : ℝ) (fiberFun G u r)
  let Bad (u : L) (π : TwoToOne (Fin (2 * n)) (Fin n)) : Prop :=
    ∃ j : Fin n, δ / 2 ≤ longCodeInfluence (restrict (f u) π) j ∧ decodeProb d τ (f u) π j < τ / d
  let bad (e : Ω) : Prop := Bad (Pg.right e) ⟨Pg.proj e, h2 e⟩
  let good (e : Ω) : Prop :=
    δ ≤ longCodeInfluence (hFun Pg ρ G r (Pg.left e)) (a (Pg.left e)) ∧
      δ / 2 ≤ longCodeInfluence (gFun Pg ρ G r e) (a (Pg.left e))
  have hGood : A ≤ Pg.q.prob good := hagree
  have hBad : Pg.q.prob bad ≤ A / 2 := by
    apply prob_bad_le_of_isRichE Pg h2 hrich Bad
    intro u
    apply hfail n hsize (f u)
    · exact longCodeNoise_mem_Icc (m := k + 2) hρ0 hρ1 _
        (fun z => fiberFun_mem_Icc G u r z)
    · calc
        longCodeHighDegreeFourierMass d (f u) ≤
            (ρ : ℝ) ^ (2 * (d + 1)) * longCodeVariance (fiberFun G u r) :=
          longCodeHighDegreeFourierMass_noise_le (m := k + 2) hρ0 hρ1 d _
        _ ≤ (ρ : ℝ) ^ (2 * (d + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (longCodeVariance_le_one _ (fun z => fiberFun_mem_Icc G u r z))
            (by positivity)
        _ ≤ γ := by rw [mul_one]; exact hdγ
  have hJoint : A / 2 ≤ Pg.q.prob (fun e => good e ∧ ¬ bad e) := by
    apply le_trans _ (prob_sub_le_and_not Pg.q good bad)
    linarith
  let Lst (u : L) := influentialCoords d τ (f u)
  obtain ⟨b, hb⟩ := exists_strategy_ge_expect_decode Pg hn a Lst
  let success (e : Ω) : ℝ :=
    (((Lst (Pg.right e)).filter fun i => Pg.proj e i = a (Pg.left e)).card : ℝ) /
      ((Lst (Pg.right e)).card : ℝ)
  have hpt (e : Ω) (he : good e ∧ ¬ bad e) : τ / (d : ℝ) ≤ success e := by
    by_contra! hlt
    apply he.2
    refine ⟨a (Pg.left e), ?_, ?_⟩
    · rw [← gFun_eq_restrict Pg ρ G r (h2 e)]
      exact he.1.2
    · exact hlt
  have hexpect := expect_ge_mul_prob Pg.q success (fun e => good e ∧ ¬ bad e)
    (fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpt
  have hWin : τ / (d : ℝ) * (A / 2) ≤ Pg.winProb (a, b) :=
    ((mul_le_mul_of_nonneg_left hJoint hτd.le).trans hexpect).trans hb
  refine ⟨(a, b), lt_of_lt_of_le ?_ hWin⟩
  exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem decode_of_mainAnalyticLemma_of_small_degree_or_dimension
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d : ℕ, 1 ≤ d → ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
              decodeProb d τ f π j < τ / (d : ℝ)).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  obtain ⟨γ, hγ, h⟩ := decode_of_mainAnalyticLemma_of_fourthMomentBound m hm δ ζ hδ hζ
  refine ⟨γ, hγ, fun d hd => ?_⟩
  obtain ⟨τ, hτ, h⟩ := h d hd
  exact ⟨τ, hτ, fun n hsize => h n (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem ugTest_soundness_of_small_degree_or_dimension (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ρ : NNReal, ∃ hρ : ρ ≤ 1, ρ < 1 ∧ 1 - (ρ : ℝ) ≤ ε ∧
      ∃ d : ℕ, 1 ≤ d ∧ ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
        ∀ {L R Ω : Type w} [Fintype L] [Fintype R] [Fintype Ω]
          [DecidableEq L] [DecidableEq R] [DecidableEq Ω] {n : ℕ}
          (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω),
          0 < n → (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) →
          (∀ ω, IsDToOne 2 (Pg.proj ω)) → IsRichE Pg →
          ∀ F : Strategy (L × LongCodePoint (k + 2) (2 * n))
              (L × LongCodePoint (k + 2) (2 * n)) (ZMod (k + 2)) (ZMod (k + 2)),
            ε ≤ (ugTest (m := k + 2) Pg ρ hρ).winProb F →
              ∃ σ : Strategy R L (Fin n) (Fin (2 * n)), η < Pg.winProb σ := by
  obtain ⟨k, ρ, hρ, hρlt, hρε, d, hd, η, hη, hηε, hsound⟩ :=
    ugTest_soundness_of_fourthMomentBound.{w} ε hε
  refine ⟨k, ρ, hρ, hρlt, hρε, d, hd, η, hη, hηε, ?_⟩
  intro L R Ω _ _ _ _ _ _ n Pg hn hsize
  exact hsound Pg hn (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)

end

end UniqueGames.RichGames
