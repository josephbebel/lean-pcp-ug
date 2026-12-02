import PCP.HarshaSudan.AroraSudan.Feasibility
import PCP.HarshaSudan.Encoded.Cube.FrontierSchedule
import UniqueGames.DKKMS.WirePairReader

/-!
# Choosing the field of an answer compression

The answer compression (Arora–Sudan Lemma 31) needs a field `F` with `|F|` above the explicit
threshold `fieldThreshold` of its side conditions. `compressionFieldThreshold` bounds the ceiling
of that threshold by an integer polynomial `K · (p + a₂ + m + d + c₀ + E + 3)^(c₁+2)` whose
coefficient `K = compressionFieldCoefficient c₁ ρ` depends only on `c₁` and `ρ`.
`compressionFieldProgram` computes the least prime `q` above this polynomial from unary
`m`, `d` and `E`; then `q ≤ 2 · threshold` by Bertrand's postulate
(`compressionFieldProgram_prime_bounds`), so `log₂ q` is logarithmic in the parameters
(`compressionFieldProgram_clog`), and `ZMod q` satisfies every side condition
(`compressionFieldProgram_sideConditions`).
-/

namespace PCP.HarshaSudan
open Polynomial AroraSudan
open UniqueGames.DKKMS (wirePair wirePairPrefix wirePairSuffix wirePairPrefix_wirePair wirePairSuffix_wirePair)


theorem ceil_fieldThreshold_lt_compressionFieldThreshold (p a₂ m d c₀ c₁ E : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ < compressionFieldThreshold p a₂ m d c₀ c₁ E ρ := by
  let C := ⌈(42+16*Real.exp 2)/ρ^(c₁+4)⌉₊
  let X := p+a₂+m+d+c₀+E+2
  let K := c₁+2
  have hceil : ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤ C*X^K :=
    ceil_fieldThreshold_le_polynomial p a₂ m d c₀ c₁ E hρ hρ1
  have hpow : X^K ≤ (X+1)^K := Nat.pow_le_pow_left (by omega) K
  have hone : 1 ≤ (X+1)^K := Nat.one_le_pow K (X+1) (by omega)
  change ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ < (C+1)*(X+1)^K
  nlinarith [Nat.mul_le_mul_left C hpow]

/-- The threshold `compressionFieldThreshold p a₂ m d c₀ c₁ E ρ` in unary, on input
`wirePair m (wirePair d E)` with `m`, `d`, `E` in unary. -/
noncomputable def compressionFieldThresholdProgram (p a₂ c₀ c₁ : ℕ) (ρ : ℝ)
    (z : List Bool) : List Bool :=
  let rest := wirePairSuffix z
  List.replicate (compressionFieldThreshold p a₂ (wirePairPrefix z).length
    (wirePairPrefix rest).length c₀ c₁ (wirePairSuffix rest).length ρ) true

/-- The least prime above `compressionFieldThreshold`, in unary, on input `wirePair m (wirePair d E)`. -/
noncomputable def compressionFieldProgram (p a₂ c₀ c₁ : ℕ) (ρ : ℝ) :
    List Bool → List Bool :=
  compressionPrimeProgram ∘ compressionFieldThresholdProgram p a₂ c₀ c₁ ρ

theorem compressionFieldProgram_length (p a₂ c₀ c₁ : ℕ) (ρ : ℝ)
    (m d E : List Bool) :
    (compressionFieldProgram p a₂ c₀ c₁ ρ (wirePair m (wirePair d E))).length =
      compressionPrimeSearch (compressionFieldThreshold p a₂ m.length d.length c₀ c₁ E.length ρ) := by
  simp only [compressionFieldProgram, Function.comp_def, compressionPrimeProgram,
    compressionFieldThresholdProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]

theorem compressionFieldSearch_prime_bounds (p a₂ c₀ c₁ : ℕ) (ρ : ℝ)
    (m d E : ℕ) :
    let N := compressionFieldThreshold p a₂ m d c₀ c₁ E ρ
    let q := compressionPrimeSearch (compressionFieldThreshold p a₂ m d c₀ c₁ E ρ)
    q.Prime ∧ N < q ∧ q ≤ 2*N := by
  have hN : 0 < compressionFieldThreshold p a₂ m d c₀ c₁ E ρ := by
    dsimp only [compressionFieldThreshold, compressionFieldCoefficient]
    positivity
  dsimp only
  have h := compressionPrimeSearch_spec
    (compressionFieldThreshold p a₂ m d c₀ c₁ E ρ)
  rw [max_eq_right (by omega)] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem compressionFieldSearch_clog (p a₂ c₀ c₁ : ℕ) (ρ : ℝ) (m d E : ℕ) :
    Nat.clog 2 (compressionPrimeSearch (compressionFieldThreshold p a₂ m d c₀ c₁ E ρ)) ≤
      1 + Nat.clog 2 (compressionFieldCoefficient c₁ ρ) +
        (c₁+2)*Nat.clog 2 (p+a₂+m+d+c₀+E+3) := by
  let A := compressionFieldCoefficient c₁ ρ
  let B := p+a₂+m+d+c₀+E+3
  let K := c₁+2
  have hq := (compressionFieldSearch_prime_bounds p a₂ c₀ c₁ ρ m d E).2.2
  calc
    Nat.clog 2 (compressionPrimeSearch (compressionFieldThreshold p a₂ m d c₀ c₁ E ρ))
        ≤ Nat.clog 2 (2*(A*B^K)) := Nat.clog_mono_right 2 hq
    _ ≤ Nat.clog 2 2 + Nat.clog 2 (A*B^K) := clog_mul_le 2 _
    _ ≤ Nat.clog 2 2 + (Nat.clog 2 A + Nat.clog 2 (B^K)) :=
      Nat.add_le_add_left (clog_mul_le A (B^K)) _
    _ ≤ 1 + (Nat.clog 2 A + K*Nat.clog 2 B) := by
      norm_num
      exact clog_pow_le B K
    _ = _ := by dsimp only [A,B,K]; omega

/-- For `0 < ρ ≤ 1`, `0 < m` and `1/2^t ≤ ρ²/2`, the prime field `ZMod q` chosen by
the numeric prime search satisfies all the side conditions `SideConditions` of the answer
compression. -/
theorem compressionField_sideConditions_of_lt (p a₂ c₀ c₁ t : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m d E : ℕ) (hm : 0 < m)
    (ht : (1 : ℝ) / 2 ^ t ≤ ρ ^ 2 / 2) {q : ℕ} [Fact q.Prime]
    (hbound : compressionFieldThreshold p a₂ m d c₀ c₁ E ρ < q) :
    SideConditions (ZMod q) p a₂ m d c₀ c₁ E t ρ := by
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hthr : fieldThreshold p a₂ m d c₀ c₁ E ρ ≤
      (Fintype.card (ZMod q) : ℝ) := by
    rw [hcard]
    refine (Nat.le_ceil _).trans ?_
    have hn := ceil_fieldThreshold_lt_compressionFieldThreshold
      p a₂ m d c₀ c₁ E hρ hρ1
    have hle : ⌈fieldThreshold p a₂ m d c₀ c₁ E ρ⌉₊ ≤ q :=
      (hn.trans hbound).le
    exact_mod_cast hle
  have hqc : a₂+p < q := by
    have hh := (le_fieldThreshold_of_card_gt p a₂ m d c₀ c₁ E hρ).trans hthr
    rw [hcard] at hh
    have hlt : ((a₂+p : ℕ) : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast hlt
  exact sideConditions_of_threshold_le (ZMod q) hρ hρ1 hm q (ZMod.charP q) hqc ht hthr


theorem compressionFieldProgram_prime_bounds (p a₂ c₀ c₁ : ℕ) (ρ : ℝ)
    (m d E : List Bool) :
    let N := compressionFieldThreshold p a₂ m.length d.length c₀ c₁ E.length ρ
    let q := (compressionFieldProgram p a₂ c₀ c₁ ρ (wirePair m (wirePair d E))).length
    q.Prime ∧ N < q ∧ q ≤ 2 * N := by
  simpa only [compressionFieldProgram_length] using
    compressionFieldSearch_prime_bounds p a₂ c₀ c₁ ρ m.length d.length E.length

theorem compressionFieldProgram_clog (p a₂ c₀ c₁ : ℕ) (ρ : ℝ) (m d E : List Bool) :
    Nat.clog 2 (compressionFieldProgram p a₂ c₀ c₁ ρ (wirePair m (wirePair d E))).length ≤
      1 + Nat.clog 2 (compressionFieldCoefficient c₁ ρ) +
        (c₁ + 2) * Nat.clog 2 (p + a₂ + m.length + d.length + c₀ + E.length + 3) := by
  simpa only [compressionFieldProgram_length] using
    compressionFieldSearch_clog p a₂ c₀ c₁ ρ m.length d.length E.length

theorem compressionFieldProgram_sideConditions (p a₂ c₀ c₁ t : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (m d E : List Bool) (hm : 0 < m.length)
    (ht : (1 : ℝ) / 2 ^ t ≤ ρ ^ 2 / 2) :
    let q := (compressionFieldProgram p a₂ c₀ c₁ ρ (wirePair m (wirePair d E))).length
    letI : Fact q.Prime := ⟨(compressionFieldProgram_prime_bounds p a₂ c₀ c₁ ρ m d E).1⟩
    SideConditions (ZMod q) p a₂ m.length d.length c₀ c₁ E.length t ρ := by
  letI := Fact.mk (compressionFieldProgram_prime_bounds p a₂ c₀ c₁ ρ m d E).1
  exact compressionField_sideConditions_of_lt p a₂ c₀ c₁ t hρ hρ1 m.length d.length E.length hm ht
    (compressionFieldProgram_prime_bounds p a₂ c₀ c₁ ρ m d E).2.1

end PCP.HarshaSudan
