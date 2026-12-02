import PCP.BGHSV04.Common.Binary.WeightedPCPP
import PCP.BGHSV04.Claim85.AGHPBinary

/-!
# Field-size conditions for the characteristic-two verifier

For the field `F = GaloisField 2 f` with `answerBits = f`, this file derives the cardinality,
gate-alphabet and root-ratio conditions that the two-index verifier of Section 8.3 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*, takes as hypotheses, from numerical inequalities on `2 ^ f`.  Those
inequalities remain hypotheses here; they are established when the parameters are chosen.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04
open PCP.MRLowDegree

noncomputable section

/-- For `0 < f`, `F = GaloisField 2 f` has `|F| = 2 ^ f ≥ 2`.  If moreover
`10 (3n + 19) + 5 ≤ 2 ^ f` and `117 · 10 (3n + 19) ≤ ε 2 ^ f`, then `F` has at least
`10 (3n + 19) + 5` elements and `117 · 10 (3n + 19) / |F| ≤ ε`. -/
theorem commonTwoIndex_galoisField_card_and_root_premises
    {n f : ℕ} {ε : ℝ}
    (hf : 0 < f)
    (hgate : 10 * (3 * n + 19) + 5 ≤ 2 ^ f)
    (hroot : ((117 * (10 * (3 * n + 19)) : ℕ) : ℝ) ≤
      ε * (2 ^ f : ℝ)) :
    let F := GaloisField 2 f
    Fintype.card F ≤ 2 ^ f ∧
      Fintype.card F = 2 ^ f ∧
      2 ≤ 2 ^ f ∧
      0 < f ∧
      10 * (3 * n + 19) + 5 ≤ Fintype.card F ∧
      ((117 * (10 * (3 * n + 19)) : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ ε ∧
      ((117 * (10 * (3 * n + 19)) : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ ε := by
  dsimp
  have hcard : Fintype.card (GaloisField 2 f) = 2 ^ f :=
    galoisField_binary_card hf.ne'
  have hpow : 2 ≤ 2 ^ f := by
    have hpow' : 2 ^ 1 ≤ 2 ^ f :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using hpow'
  have hcard_pos : (0 : ℝ) < Fintype.card (GaloisField 2 f) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (GaloisField 2 f))
  have hroot' : ((117 * (10 * (3 * n + 19)) : ℕ) : ℝ) /
      (Fintype.card (GaloisField 2 f) : ℝ) ≤ ε := by
    rw [hcard]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ f : ℕ))).2
    simpa [mul_comm] using hroot
  refine ⟨?_, hcard, hpow, hf, ?_, hroot', hroot'⟩
  · exact hcard.le
  · simpa [hcard] using hgate

/-- For `0 < f`, `117 · 10 (3n + 19) ≤ ε 2 ^ f` and `8ε ≤ 1/4`, the degree bound
`d = 117 · 10 (3n + 19)` satisfies `d + 1 ≤ |F|` and `(d + 1) / |F| ≤ 1/6` for
`F = GaloisField 2 f`. -/
theorem commonTwoIndex_galoisField_repair_premises
    {n f : ℕ} {ε : ℝ}
    (hf : 0 < f)
    (hroot : ((117 * (10 * (3 * n + 19)) : ℕ) : ℝ) ≤
      ε * (2 ^ f : ℝ))
    (hε : 8 * ε ≤ (1 / 4 : ℝ)) :
    let F := GaloisField 2 f
    let degreeBound := 117 * (10 * (3 * n + 19))
    let repairDegree := degreeBound
    degreeBound ≤ repairDegree ∧
      repairDegree + 1 ≤ Fintype.card F ∧
      ((repairDegree + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6 := by
  dsimp
  let d : ℕ := 117 * (10 * (3 * n + 19))
  have hcard : Fintype.card (GaloisField 2 f) = 2 ^ f :=
    galoisField_binary_card hf.ne'
  have hpow : (0 : ℝ) < (2 ^ f : ℝ) := by positivity
  have hcardR : (0 : ℝ) < (Fintype.card (GaloisField 2 f) : ℝ) := by
    positivity
  have hcardEqR : (Fintype.card (GaloisField 2 f) : ℝ) = (2 ^ f : ℝ) := by
    rw [hcard]
    norm_num [Nat.cast_pow]
  have hd : 1 ≤ d := by
    dsimp [d]
    omega
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε' : ε ≤ (1 / 32 : ℝ) := by linarith
  have hdle : (d : ℝ) ≤ (2 ^ f : ℝ) / 32 := by
    calc
      (d : ℝ) ≤ ε * (2 ^ f : ℝ) := by simpa [d] using hroot
      _ ≤ (1 / 32 : ℝ) * (2 ^ f : ℝ) :=
        mul_le_mul_of_nonneg_right hε' (le_of_lt hpow)
      _ = (2 ^ f : ℝ) / 32 := by ring
  have hrepairR : ((d + 1 : ℕ) : ℝ) ≤ (2 ^ f : ℝ) := by
    norm_num [Nat.cast_add]
    nlinarith [hdle, hdR]
  have hrepair : d + 1 ≤ 2 ^ f := by
    exact_mod_cast hrepairR
  have hratio : ((d + 1 : ℕ) : ℝ) / (Fintype.card (GaloisField 2 f) : ℝ) ≤
      1 / 6 := by
    apply (div_le_iff₀ hcardR).2
    rw [hcardEqR]
    norm_num [Nat.cast_add]
    nlinarith [hdle, hdR]
  refine ⟨le_rfl, ?_, ?_⟩
  · simpa [d, hcard] using hrepair
  · simpa [d] using hratio

end
end
end PCP.BGHSV05
