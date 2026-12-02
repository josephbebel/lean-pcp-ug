import PCP.MRTwoQuery.Theorem5.Resources
import PCP.HarshaSudan.TapeSampler
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem 5: fair-bit sampling

Sampling for the polynomial-size form of Theorem 5 of Moshkovitz–Raz (MR), *Two Query PCP with
Sub-Constant Error*: sampling a finite set from a bit tape by reduction modulo its size, which at
most doubles the probability of any event (`theorem5Polynomial_tapeSampler`); a common tape length
`O(log n)` whose `2^R n` exceeds a fixed polynomial bound `K · n^p`
(`theorem5Polynomial_commonTape`); and the resulting projection tests on a common fair-bit tape in
the middle error band `1/n ≤ ε ≤ 1/(log n)^β` (`theorem5Polynomial_middleBand_fairBits`).
-/

namespace PCP.MRTwoQuery
section

/-- Any finite nonempty `Ω` with `|Ω| ≤ 2^R` has a sampler from `R` fair bits (reduction modulo
`|Ω|`) under which every event has probability at most twice its uniform probability. -/
theorem theorem5Polynomial_tapeSampler (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (R : ℕ) (hcard : Fintype.card Ω ≤ 2 ^ R) :
    ∃ sample : PCP.HarshaSudan.RandTape R → Ω, ∀ P : Ω → Prop,
      Probability.eventProb (fun tape => P (sample tape)) ≤ 2 * Probability.eventProb P := by
  classical
  let Q := Fintype.card Ω
  let H := 2 ^ R
  have hQ : 0 < Q := Fintype.card_pos
  have hH : 0 < H := Nat.two_pow_pos R
  let eTape : PCP.HarshaSudan.RandTape R ≃ Fin H :=
    Fintype.equivFinOfCardEq (PCP.HarshaSudan.card_randTape R)
  let enum : Fin Q ≃ Ω := (Fintype.equivFin Ω).symm
  refine ⟨fun tape => enum ⟨(eTape tape : ℕ) % Q, Nat.mod_lt _ hQ⟩, ?_⟩
  intro P
  have hL : Probability.eventProb (fun tape : PCP.HarshaSudan.RandTape R =>
        P (enum ⟨(eTape tape : ℕ) % Q, Nat.mod_lt _ hQ⟩)) =
      ((Finset.univ.filter
        (fun i : Fin H => P (enum ⟨(i : ℕ) % Q, Nat.mod_lt _ hQ⟩))).card : ℝ) / H := by
    rw [Probability.eventProb_equiv eTape _
      (fun i : Fin H => P (enum ⟨(i : ℕ) % Q, Nat.mod_lt _ hQ⟩)) (fun _ => Iff.rfl),
      PCP.HarshaSudan.AroraSudan.eventProb_eq_card_div']
    simp
  have hP : Probability.eventProb P =
      ((Finset.univ.filter (fun x : Fin Q => P (enum x))).card : ℝ) / Q := by
    rw [Probability.eventProb_equiv enum.symm P (fun x : Fin Q => P (enum x))
      (fun ω => by simp [enum]), PCP.HarshaSudan.AroraSudan.eventProb_eq_card_div']
    simp
  rw [hL, hP]
  let e := (Finset.univ.filter (fun x : Fin Q => P (enum x))).card
  have hcount := PCP.HarshaSudan.AroraSudan.card_preimage_mod_le H Q hQ
    (fun x : Fin Q => P (enum x))
  have hfactor : (H / Q + 1) * Q ≤ 2 * H := by
    have hdiv := Nat.div_mul_le_self H Q
    change Q ≤ H at hcard
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    ((Finset.univ.filter
        (fun i : Fin H => P (enum ⟨(i : ℕ) % Q, Nat.mod_lt _ hQ⟩))).card : ℝ) / H ≤
        ((e * (H / Q + 1) : ℕ) : ℝ) / H :=
      (div_le_div_iff_of_pos_right hHR).mpr (by exact_mod_cast hcount)
    _ ≤ 2 * ((e : ℝ) / Q) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hHR hQR]
      have hfactorR : ((H / Q + 1 : ℕ) : ℝ) * Q ≤ 2 * H := by
        exact_mod_cast hfactor
      have h := mul_le_mul_of_nonneg_left hfactorR (Nat.cast_nonneg e)
      push_cast at h ⊢
      nlinarith only [h]

/-- For fixed `K, p` there is a tape length `R n ≤ C · log n` (for `n ≥ 2`), chosen before the error
and the formula, with `K · n^p ≤ 2^(R n)`. -/
theorem theorem5Polynomial_commonTape (K p : ℝ) :
    ∃ (R : ℕ → ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (R n : ℝ) ≤ C * PCP.logInputSize n ∧
        K * (n : ℝ) ^ p ≤ ((2 ^ R n : ℕ) : ℝ) := by
  let a := Nat.clog 2 ⌈K⌉₊
  let d := ⌈p⌉₊
  let R := fun n => a + d * Nat.clog 2 n
  refine ⟨R, (a : ℝ) + 2 * d + 1, by positivity, ?_⟩
  intro n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  let ell := PCP.logInputSize n
  have hell1 : 1 ≤ ell := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    change 1 ≤ Real.log ((max n 2 : ℕ) : ℝ) / Real.log 2
    rw [max_eq_left hn, le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hn2
  have hclog : (Nat.clog 2 n : ℝ) ≤ ell + 1 := by
    have heq : Nat.clog 2 n = ⌈ell⌉₊ := by
      rw [← Real.natCeil_logb_natCast]
      congr 1
      simp [Real.logb, ell, PCP.logInputSize, max_eq_left hn]
    rw [heq]
    exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ ell)).le
  constructor
  · change ((a + d * Nat.clog 2 n : ℕ) : ℝ) ≤ ((a : ℝ) + 2 * d + 1) * ell
    push_cast
    have hd := mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg d)
    have ha := mul_le_mul_of_nonneg_left hell1 (Nat.cast_nonneg a)
    have hd1 := mul_le_mul_of_nonneg_left hell1 (Nat.cast_nonneg d)
    nlinarith only [hd, ha, hd1, hell1]
  · have hKpow : K ≤ (2 : ℝ) ^ a := by
      calc
        K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈K⌉₊
    have hnpow : (n : ℝ) ^ p ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ d := by
      calc
        (n : ℝ) ^ p ≤ (n : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil p)
        _ = (n : ℝ) ^ d := Real.rpow_natCast _ _
        _ ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ d := by
          gcongr
          exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
    calc
      K * (n : ℝ) ^ p ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ Nat.clog 2 n) ^ d :=
        mul_le_mul hKpow hnpow (by positivity) (by positivity)
      _ = ((2 ^ R n : ℕ) : ℝ) := by
        dsimp [R]
        push_cast
        rw [pow_add, mul_comm d (Nat.clog 2 n), pow_mul]

/-- Projection tests in the middle error band `1/n ≤ ε ≤ min 1 (1/(log n)^β)`, `n ≥ n0`, on a common
fair-bit tape of length `R n ≤ Cr · log n`: graph size at most `K · n^p`, left alphabet at most
`2^(D·(1/ε)^q)`, right alphabet at most `D·(1/ε)^q`, perfect completeness, and acceptance
probability at most `ε` on unsatisfiable formulas, with all constants independent of `n`, `ε` and
the formula. The test samples an edge from the tape and checks the projection on it; the
sampled edge distribution is not claimed to be uniform. -/
theorem theorem5Polynomial_middleBand_fairBits (β : ℝ) (hβ : 0 < β) :
    ∃ (R : ℕ → ℕ) (n0 : ℕ) (Cr K p D q : ℝ),
      0 < Cr ∧ 0 < K ∧ 0 < p ∧ 0 < D ∧ 0 < q ∧
      (∀ n ≥ n0, (R n : ℝ) ≤ Cr * PCP.logInputSize n) ∧
      ∀ (n : ℕ) (ε : ℝ), n0 ≤ n → 0 < ε → ε ≤ 1 →
        1 / (n : ℝ) ≤ ε → ε ≤ 1 / (PCP.logInputSize n) ^ β →
        ∀ φ : PCP.SizedThreeSAT n,
          ∃ (I : Theorem10LabelCoverInstanceData.{0} φ (ε / 2))
            (sample : PCP.HarshaSudan.RandTape (R n) → I.Edge),
            ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
                @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) ≤ K * (n : ℝ) ^ p ∧
            (@Fintype.card I.SigmaA I.fintypeSigmaA : ℝ) ≤
              (2 : ℝ) ^ (D * (1 / ε) ^ q) ∧
            (@Fintype.card I.SigmaB I.fintypeSigmaB : ℝ) ≤ D * (1 / ε) ^ q ∧
            (PCP.sizedThreeSATSatisfiable φ →
              ∃ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
                ∀ tape, I.graph.SatisfiesEdge L (sample tape)) ∧
            (¬ PCP.sizedThreeSATSatisfiable φ →
              ∀ L : (I.A → I.SigmaA) × (I.B → I.SigmaB),
                Probability.eventProb (fun tape => I.graph.SatisfiesEdge L (sample tape)) ≤ ε) := by
  classical
  obtain ⟨n0, K, p, D, q, hK, hp, hD, hq, hsource⟩ :=
    theorem5Polynomial_middleBand β hβ
  obtain ⟨R, Cr, hCr, htapes⟩ := theorem5Polynomial_commonTape K p
  refine ⟨R, max 2 n0, Cr, K, p, D, q, hCr, hK, hp, hD, hq, ?_, ?_⟩
  · intro n hn
    exact (htapes n (le_trans (le_max_left _ _) hn)).1
  · intro n ε hn hε hε1 hfloor hceiling φ
    obtain ⟨I, hgraph, hleft, hright⟩ := hsource n ε
      (le_trans (le_max_right _ _) hn) hε hε1 hfloor hceiling φ
    let : Fintype I.Edge := I.fintypeEdge
    let : Nonempty I.Edge := I.graph.edge_nonempty
    let : DecidableEq I.SigmaB := I.decEqSigmaB
    have hcard : Fintype.card I.Edge ≤ 2 ^ R n := by
      have hEdge : (Fintype.card I.Edge : ℝ) ≤
          ((@Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
            @Fintype.card I.Edge I.fintypeEdge : ℕ) : ℝ) := by
        exact_mod_cast (show @Fintype.card I.Edge I.fintypeEdge ≤
          @Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
            @Fintype.card I.Edge I.fintypeEdge by omega)
      exact_mod_cast hEdge.trans (hgraph.trans
        (htapes n (le_trans (le_max_left _ _) hn)).2)
    obtain ⟨sample, hsample⟩ := theorem5Polynomial_tapeSampler I.Edge (R n) hcard
    refine ⟨I, sample, hgraph, hleft, hright, ?_, ?_⟩
    · intro hsat
      obtain ⟨L, hL⟩ := I.completeness hsat
      exact ⟨L, fun tape => hL (sample tape)⟩
    · intro hno L
      have hvalue : Probability.eventProb (I.graph.SatisfiesEdge L) ≤ ε / 2 := by
        rw [PCP.HarshaSudan.AroraSudan.eventProb_eq_card_div']
        exact I.soundness hno L
      calc
        Probability.eventProb (fun tape => I.graph.SatisfiesEdge L (sample tape)) ≤
            2 * Probability.eventProb (I.graph.SatisfiesEdge L) := hsample _
        _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hvalue (by norm_num)
        _ = ε := by ring

end
end PCP.MRTwoQuery

