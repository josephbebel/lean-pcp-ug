import PCP.MRTwoQuery.Encoded.Repetition

/-!
# An explicit shrinking-error encoded source

The round count `sourceLoglogRounds q n = 8 (q+1) · ⌈log₂ (max ⌈log₂ (max n 2)⌉ 2)⌉` is
computable in polynomial time, and `2 ^ sourceLoglogRounds q n` is a polynomial-time unary function of the input
length.  Repeating the encoded 3SAT verifier that many times gives, for each fixed `q`, a
verifier with error at most `1 / sourceLoglogBase n ^ (q+1)` (inverse-polylogarithmic in `n`) on
every input, logarithmically many fair coins, and a polynomial-time computable full query table
(`exists_uniform_frontier_loglog_source`).
-/

namespace PCP.MRTwoQuery

/-- The base `max ⌈log₂ (max n 2)⌉ 2`, a version of `log₂ n` bounded below by `2`; the source
built in this file has error at most `1 / sourceLoglogBase n ^ (q+1)`. -/
def sourceLoglogBase (n : ℕ) : ℕ := max (Nat.clog 2 (max n 2)) 2

/-- The number of repetition rounds `8 (q+1) ⌈log₂ (sourceLoglogBase n)⌉`.  Each round has
soundness `7/8` and `(7/8)^8 ≤ 1/2`, so this many rounds bring the error below
`1 / sourceLoglogBase n ^ (q+1)` (`sourceLoglogRounds_soundness`). -/
def sourceLoglogRounds (q n : ℕ) : ℕ :=
  8*(q+1)*Nat.clog 2 (sourceLoglogBase n)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceLoglogBase_computableInPolyTime :
    ComputableInPolyTime sourceLoglogBase encUnary encUnary :=
  unary_max' ((unary_clog_const 2).comp (unary_max' id' (const 2))) (const 2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceLoglogRounds_computableInPolyTime (q : ℕ) :
    ComputableInPolyTime (sourceLoglogRounds q) encUnary encUnary :=
  unary_mul' (const (8*(q+1))) ((unary_clog_const 2).comp sourceLoglogBase_computableInPolyTime)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceLoglogRounds_tapes_computableInPolyTime (q : ℕ) :
    ComputableInPolyTime (fun n => 2^(sourceLoglogRounds q n)) encUnary encUnary := by
  have hbase := unary_pow_clog_const sourceLoglogBase_computableInPolyTime 2 2
  apply ((unary_pow (8*(q+1))).comp hbase).of_enc_eq
  intro n
  change Turing.MultiTapeTM.encUnary (2^(sourceLoglogRounds q n)) =
    Turing.MultiTapeTM.encUnary ((2^Nat.clog 2 (sourceLoglogBase n))^(8*(q+1)))
  rw [← pow_mul, Nat.mul_comm (Nat.clog 2 _), sourceLoglogRounds]


theorem sourceLoglogRounds_le (q n : ℕ) :
    sourceLoglogRounds q n ≤ 8*(q+1)*Nat.clog 2 (max n 2) := by
  have hlog : Nat.clog 2 (max n 2) ≤ max n 2 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hbase : sourceLoglogBase n≤ max n 2 := max_le hlog (Nat.le_max_right _ _)
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 hbase)

/-- `sourceLoglogRounds q n` rounds of soundness `7/8` give error at most
`1 / sourceLoglogBase n ^ (q+1)`. -/
theorem sourceLoglogRounds_soundness (q n : ℕ) :
    (7/8:ℚ)^(sourceLoglogRounds q n)≤1/(sourceLoglogBase n:ℚ)^(q+1) := by
  let H := sourceLoglogBase n
  let S := Nat.clog 2 H
  have hH : (0:ℚ)<H := by
    have hh : 0<H := lt_of_lt_of_le (by decide : 0<2) (Nat.le_max_right _ _)
    exact_mod_cast hh
  have hfloor : (H:ℚ)≤2^S := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) H
  calc
    (7/8:ℚ)^(sourceLoglogRounds q n)=((7/8:ℚ)^8)^(S*(q+1)) := by
      rw [← pow_mul]
      congr 1
      dsimp only [sourceLoglogRounds,S,H]
      ring
    _≤(1/2:ℚ)^(S*(q+1)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _=1/((2^S:ℕ):ℚ)^(q+1) := by
      simp only [pow_mul,one_div_pow,Nat.cast_pow,Nat.cast_ofNat]
    _≤1/(H:ℚ)^(q+1) := by
      apply one_div_le_one_div_of_le (pow_pos hH _)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using pow_le_pow_left₀ hH.le hfloor (q+1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Frontier 3SAT verifiers with an input-dependent inverse-polylogarithmic soundness bound. -/
theorem exists_uniform_frontier_loglog_source :
    ∃ (count : List Bool → ℕ), ComputableInPolyTime count encBits encUnary ∧
      ∀ q : ℕ, ∃ (R : ℕ → ℕ) (W : Cslib.Complexity.PCPVerifier (List Bool)),
        ComputableInPolyTime R encUnary encUnary ∧
        ComputableInPolyTime (fun source : List Bool => 2^(R source.length)) encBits encUnary ∧
        W.PolyTime encBits ∧ W.coins = (fun source => R source.length) ∧
        ∀ source : List Bool,
          (∀ tape, (W.queries (source,tape)).length = (sourceLoglogRounds q source.length+1)*16) ∧
          (∀ tape i, i ∈ W.queries (source,tape) → i < count source) ∧
          (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
            ∃ proof : List Bool, proof.length = count source ∧
              ∀ tape, W.accepts source proof tape = true) ∧
          (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage → ∀ proof : List Bool,
            Probability.eventProb (fun tape : Fin (R source.length) → Bool =>
              W.accepts source proof (List.ofFn tape) = true) ≤
                1/(sourceLoglogBase source.length:ℝ)^(q+1)) := by
  obtain ⟨r,count,C,N,_,hr,hcount,hlog,hfamily⟩ := exists_uniform_frontier_runtime_repetition
  have hbase := seedTapeCount_computableInPolyTime r hr ⟨N,hlog⟩
  refine ⟨count,hcount,?_⟩
  intro q
  obtain ⟨R,W,hR,hbudget,hW,hcoins,hsource⟩ :=
    hfamily (sourceLoglogRounds q) (sourceLoglogRounds_computableInPolyTime q)
  have hwalk := (unary_pow C).comp ((sourceLoglogRounds_tapes_computableInPolyTime q).comp length_bits)
  have hfull := binary_to_unary_bounded (binary_two_pow.comp (hR.comp length_bits))
    (unary_mul' hbase hwalk) (fun source => by
      change 2^(R source.length) ≤ 2^(r source.length)*(2^(sourceLoglogRounds q source.length))^C
      rw [← pow_mul, Nat.mul_comm (sourceLoglogRounds q source.length), ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (hbudget source.length))
  refine ⟨R,W,hR,hfull,hW,hcoins,?_⟩
  intro source
  obtain ⟨hlen,haddr,hyes,hno⟩ := hsource source
  refine ⟨hlen,haddr,hyes,fun h proof => (hno h proof).trans ?_⟩
  have hreal := Rat.cast_le (K := ℝ).mpr (sourceLoglogRounds_soundness q source.length)
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast] using hreal


end PCP.MRTwoQuery
