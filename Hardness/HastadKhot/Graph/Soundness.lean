import Hardness.HastadKhot.Graph.Decoding

/-!
# The last step of Håstad–Khot §3.2.2: from the Fourier bound to a strategy

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2, the closing sentence of the proof of Theorem 3.4: "Using
[the bound `E_U[|π(β)|⁻¹] ≤ |β|^{-c}` of Håstad's Lemma 6.9] these probabilities can be related
to expressions [the upper estimates for `|T_{2d}|`] in a way similar to the basic proof case.  We
omit the details."

Those details are here.  They are the last step of the proof of Lemma 3.2 (soundness of the basic
test) with two changes, both of which are made in `Hardness.HastadKhot.Graph.Decoding`:

* the weight attached to the left table is not `|Â_{π₂β}|` but the *resonant mass* `bipResWeight`,
  a sub-probability; the only properties the aggregation uses are `0 ≤ · ≤ 1`, so Håstad's
  Lemma 6.9 discharges the discarded tail through **exactly the same** edge hypothesis
  (`bipBigSum_le_of_edge` versus `outerBigBetaSum_le_of_edge`);
* the surviving part converts into the decoded success probability at the cost of `2 S_η`, not
  `2S/θ`: no `θ`-truncation is needed, since `bipEdgeSum` already carries the resonant mass rather
  than a linear Fourier coefficient.

The outcome is `η/(4 S_η)` where the basic test gets `η²/(64 S_η)` — better, because `η` here is
`|T_{2d}|` itself and not a square.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## The discarded tail for `2PP(u)` -/

/-- **The edge hypothesis of the aggregation, for `2PP(u)`.**  This is the body of
`twoPP_outerBigBetaSum_le`, isolated so that both that theorem's aggregation and the §3.2.2 one
(`bipBigSum_le_of_edge`) can use it.  It is the only place Håstad's Lemma 6.9 is used. -/
theorem twoPP_sum_x_geomFactor_le {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (y : Fin u → Fin φ.numClauses) (β : Finset (Fin u → Fin 3 → Bool))
    (hne0 : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ≠ 0) (hcard : hkTrunc δ ≤ β.card) :
    (∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ) * geomFactor (twoPP φ u) x y β)
      ≤ (δ / 2) * ∑ x : Fin u → Var, ((twoPP φ u).q.p (x, y) : ℝ) := by
  classical
  have hβne : β.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (hkTrunc_pos δ) hcard)
  have hk : ∀ x : Fin u → Var, 1 ≤ (projImage ((twoPP φ u).proj x y) β).card := by
    intro x
    refine Finset.card_pos.mpr ?_
    obtain ⟨b, hb⟩ := hβne
    exact ⟨_, Finset.mem_image_of_mem _ hb⟩
  have hsat : ∀ b ∈ β, ∀ j, (φ.clause (y j)).SatBy (b j) := by
    intro b hb
    have h := (hcond y).true_of_fhat_ne_zero hne0 b hb
    have h' : satAnswers φ y b = true := h
    simpa [satAnswers] using h'
  have hmom := hastad_lemma_6_9 (Var := Var) φ u y β hβne hsat
  have hcardR : ((hkTrunc δ : ℕ) : ℝ) ≤ (β.card : ℝ) := by exact_mod_cast hcard
  have h1 := markov_moment_const hδ0 hδ1 hcardR
  have h2 : 2 * (2 : ℝ) ^ (-(hkThreshold δ) / 2) ≤ (δ / 2) / 2 := by
    rw [two_rpow_neg_hkThreshold hδ0]
    linarith
  exact markov_geom_bound (fun x => ((twoPP φ u).q.p (x, y) : ℝ))
    (fun x => (projImage ((twoPP φ u).proj x y) β).card)
    (fun x => q_nonneg _ (x, y)) hk (hkThreshold_pos hδ0 hδ1) hmom h1 h2

/-- **The discarded tail of §3.2.2 is at most `η/2`.** -/
theorem twoPP_bipBigSum_le {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y)) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    bipBigSum (twoPP φ u) P n (hkTrunc δ) ≤ δ / 2 :=
  bipBigSum_le_of_edge _ _ _ _ (by linarith)
    (fun y β hne0 hcard => twoPP_sum_x_geomFactor_le φ u P hcond hδ0 hδ1 y β hne0 hcard)

/-! ## The strategy -/

/-- The arithmetic of the last step: from `η ≤ K + 2 S D` and `K ≤ η/2` we get `η/(4S) ≤ D`. -/
theorem bip_decoded_lower_bound_arith {η K D Sr : ℝ} (hS : 0 < Sr)
    (h1 : η ≤ K + 2 * Sr * D) (h2 : K ≤ η / 2) : η / (4 * Sr) ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The last step of Håstad–Khot §3.2.2.**

If the Fourier chain of §3.2.2 ends in `η ≤ bipTermSum` — the paper's upper estimate for `|T_{2d}|`
with the geometric factor of the distinguished column — for the (folded, `φ_W`-conditioned) tables
of a proof for `2PP(u)`, then there is a strategy for `2PP(u)` of value at least `η/(4 S_η)`. -/
theorem exists_strategy_of_bipTermSum {Var : Type*} [Fintype Var] [DecidableEq Var]
    (φ : CNF3 Var) [NeZero φ.numClauses] (u : ℕ)
    (P : PCP.Hastad.InnerProof (twoPP φ u))
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (hcond : ∀ y, Conditioned (P.right y) (satAnswers φ y)) (n : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hsum : η ≤ bipTermSum (twoPP φ u) P n) :
    ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
        (Fin u → Fin 3 → Bool),
      η / (4 * (hkTrunc η : ℝ)) ≤ (twoPP φ u).winProb σ := by
  classical
  have hSr : (0 : ℝ) < ((hkTrunc η : ℕ) : ℝ) := by exact_mod_cast hkTrunc_pos η
  have h1 : η ≤ bipBigSum (twoPP φ u) P n (hkTrunc η)
      + 2 * ((hkTrunc η : ℕ) : ℝ) * bipDecodedSum (twoPP φ u) P n :=
    le_trans hsum (bipTermSum_le (twoPP φ u) P hright n (hkTrunc η))
  have h2 : bipBigSum (twoPP φ u) P n (hkTrunc η) ≤ η / 2 :=
    twoPP_bipBigSum_le φ u P hcond n hη0 hη1
  have hD : η / (4 * ((hkTrunc η : ℕ) : ℝ)) ≤ bipDecodedSum (twoPP φ u) P n :=
    bip_decoded_lower_bound_arith hSr h1 h2
  obtain ⟨σ, hσ⟩ := exists_strategy_bipDecodedSum_le (twoPP φ u) P hleft hright n
  exact ⟨σ, le_trans hD hσ⟩

/-! ### `η/(4 S_η)` is `(η/2)^{O(1)}` -/

/-- `hkTrunc η ≤ 2 (80/η²)^35` gives `η/(4 S_η) ≥ η^71/(8·80^35)`. -/
theorem bip_hkTrunc_bound_pow {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η ^ 71 / (8 * 80 ^ 35) ≤ η / (4 * (hkTrunc η : ℝ)) := by
  have hSpos : (0 : ℝ) < ((hkTrunc η : ℕ) : ℝ) := by exact_mod_cast hkTrunc_pos η
  have hS := hkTrunc_le hη0 hη1
  have hMbase : (1 : ℝ) ≤ 80 / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hM1 : (1 : ℝ) ≤ (80 / η ^ 2) ^ 35 := one_le_pow₀ hMbase
  have hstep1 : η / (4 * (2 * (80 / η ^ 2) ^ 35)) ≤ η / (4 * ((hkTrunc η : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left (le_of_lt hη0) (by positivity)
    linarith
  have hstep2 : η / (4 * (2 * (80 / η ^ 2) ^ 35)) = η ^ 71 / (8 * 80 ^ 35) := by
    rw [div_pow]
    field_simp
    ring
  rw [hstep2] at hstep1
  exact hstep1

set_option maxHeartbeats 800000 in
/-- The absolute exponent of §3.2.2: `(η/2)^248 ≤ η/(4 S_η)` for `0 < η ≤ 1`. -/
theorem bip_exists_absolute_exponent :
    ∃ C : ℕ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      (η / 2) ^ C ≤ η / (4 * (hkTrunc η : ℝ)) := by
  refine ⟨248, by norm_num, ?_⟩
  intro η hη0 hη1
  have hmain := bip_hkTrunc_bound_pow hη0 hη1
  have hstep3 : (η / 2) ^ 248 ≤ η ^ 71 / (8 * 80 ^ 35) := by
    have hpow : η ^ 248 ≤ η ^ 71 :=
      pow_le_pow_of_le_one (le_of_lt hη0) hη1 (by norm_num)
    have hden : (8 : ℝ) * 80 ^ 35 ≤ 2 ^ 248 := by norm_num
    have hnum : (0 : ℝ) ≤ η ^ 71 := by positivity
    calc (η / 2) ^ 248 = η ^ 248 / 2 ^ 248 := by rw [div_pow]
      _ ≤ η ^ 71 / 2 ^ 248 := by
          apply div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ η ^ 71 / (8 * 80 ^ 35) := by
          apply div_le_div_of_nonneg_left hnum (by positivity) hden
  linarith

/-- **The last step of §3.2.2 in the paper's `|T_{2d}|^{O(1)}` form.**

There is an absolute exponent `C` — quantified before the variable type, the formula, the number of
repetitions, the tables, the number of columns and `η` — such that a Fourier chain ending in
`η ≤ bipTermSum` yields a strategy for `2PP(u)` of value at least `(η/2)^C`.

As everywhere in this module the bound is `(η/2)^C` and not `η^C`: at `η = 1` the latter would
demand a strategy winning with probability `1`. -/
theorem exists_strategy_of_bipTermSum_pow :
    ∃ C : ℕ, ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
      (_ : NeZero φ.numClauses) (u : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
      (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
      (∀ y, Conditioned (P.right y) (satAnswers φ y)) →
      ∀ (n : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1 → η ≤ bipTermSum (twoPP φ u) P n →
        ∃ σ : Strategy (Fin u → Var) (Fin u → Fin φ.numClauses) (Fin u → Bool)
            (Fin u → Fin 3 → Bool),
          (η / 2) ^ C ≤ (twoPP φ u).winProb σ := by
  obtain ⟨C, hC0, hC⟩ := bip_exists_absolute_exponent
  refine ⟨C, ?_⟩
  intro Var hFin hDec φ hNZ u P hleft hright hcond n η hη0 hη1 hsum
  rcases eq_or_lt_of_le hη0 with hη | hη
  · obtain ⟨σ, hσ⟩ := exists_strategy_bipDecodedSum_le (twoPP φ u) P hleft hright n
    refine ⟨σ, ?_⟩
    have hz : (η / 2) ^ C = 0 := by rw [← hη, zero_div, zero_pow hC0.ne']
    rw [hz]
    exact le_trans (bipDecodedSum_nonneg (twoPP φ u) P n) hσ
  · obtain ⟨σ, hσ⟩ := exists_strategy_of_bipTermSum φ u P hleft hright hcond n hη hη1 hsum
    exact ⟨σ, le_trans (hC η hη hη1) hσ⟩

end

end Hardness.HastadKhot
