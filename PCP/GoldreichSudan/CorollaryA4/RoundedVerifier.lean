import PCP.Verifier.AsymptoticScale
import PCP.Verifier.ThreeSAT
import Probability.Events.Basic
import PCP.GoldreichSudan.GapPCS

/-!
# Goldreich--Sudan Appendix A — natural Corollary-A.4 parameter assembly

This leaf converts the real-valued choices in `GapPCS.lean` to the natural parameters consumed by
the external Lemmas A.2 and A.3. The factor `2` in `roundedCorollaryB` pays for the repository's
base-2 `PCP.logInputSize` while `corollaryB` proves a natural-log bound. The q-parameter uses
one combined polynomial witness so that the same finite choice satisfies both external lemmas.
-/

namespace PCP.GoldreichSudan

noncomputable section

/-- A natural parameter large enough for the real `b(n)` choice and the base-2 input-size bound. -/
def roundedCorollaryB (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) * corollaryB m n⌉₊

/-- A natural q-parameter dominating both the A.2 and A.3 polynomial requirements. -/
def roundedCorollaryQ (m : ℕ → ℕ) (ε : ℝ) (c : ℕ) (p₁ p₃ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ⌈((roundedCorollaryB m n : ℝ) / ε) *
    (p₁ (m n) + p₃ (c * m n) + 1 : ℕ)⌉₊

/-- A natural length parameter with strict slack over the first-prover oracle size. -/
def roundedCorollaryEll (m : ℕ → ℕ) (ε : ℝ) (c : ℕ) (p₁ p₂ p₃ : ℕ → ℕ) (n : ℕ) : ℕ :=
  (p₂ (roundedCorollaryB m n) + 1) * roundedCorollaryQ m ε c p₁ p₃ n ^ (m n)

/-- The finite natural-number side conditions needed by Lemmas A.2 and A.3.

The chosen radius function for Lemma A.2 is `r(n) = c * m(n)`, so its radius lower bound is
the reflexive third conjunct below. -/
theorem roundedCorollary_sideConditions (m : ℕ → ℕ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) (c : ℕ)
    (p₁ p₂ p₃ : ℕ → ℕ) (hm1 : 1 ≤ m n) (hn2 : 2 ≤ n)
    (hlog : 1 ≤ Real.log n) (hll : 0 < Real.log (Real.log n))
    (hmn : (m n : ℝ) ≤ Real.log n / (3 * Real.log (Real.log n))) :
    PCP.logInputSize n ≤ roundedCorollaryB m n ∧
      (n : ℝ) ≤ (roundedCorollaryB m n / m n) ^ (m n) ∧
      (c * m n : ℝ) ≤ (c * m n : ℝ) ∧
      ((roundedCorollaryB m n : ℝ) / ε) * (p₁ (m n) : ℝ) ≤
        roundedCorollaryQ m ε c p₁ p₃ n ∧
      (p₃ (c * m n) : ℝ) * ((roundedCorollaryB m n : ℝ) / ε) ≤
        roundedCorollaryQ m ε c p₁ p₃ n ∧
      p₂ (roundedCorollaryB m n) * roundedCorollaryQ m ε c p₁ p₃ n ^ (m n) ≤
        roundedCorollaryEll m ε c p₁ p₂ p₃ n := by
  classical
  have hmR : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le one_pos hmR
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hln_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by linarith)
  have hB := b_ge_log (m := m) (n := n) hm1 hlog hll hmn
  have hB_nonneg : (0 : ℝ) ≤ corollaryB m n := by
    unfold corollaryB
    positivity
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hcoef : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
  have hBmul : corollaryB m n ≤ corollaryB m n * (2 * Real.log 2) :=
    by simpa using mul_le_mul_of_nonneg_left hcoef hB_nonneg
  have hlnmul : Real.log (n : ℝ) ≤ corollaryB m n * (2 * Real.log 2) :=
    hB.trans hBmul
  have hbase : PCP.logInputSize n ≤ 2 * corollaryB m n := by
    unfold PCP.logInputSize
    rw [show Nat.max n 2 = n from Nat.max_eq_left hn2]
    apply (div_le_iff₀ hlog2pos).2
    nlinarith [hlnmul]
  have hBceil : (2 * corollaryB m n : ℝ) ≤ (roundedCorollaryB m n : ℝ) := by
    unfold roundedCorollaryB
    exact Nat.le_ceil _
  have hlogNat : PCP.logInputSize n ≤ (roundedCorollaryB m n : ℝ) :=
    hbase.trans hBceil
  have hB_le_ceil : corollaryB m n ≤ (roundedCorollaryB m n : ℝ) := by
    have hB2 : corollaryB m n ≤ 2 * corollaryB m n := by nlinarith
    exact hB2.trans hBceil
  have hquot : corollaryB m n / (m n : ℝ) ≤
      (roundedCorollaryB m n : ℝ) / (m n : ℝ) := by
    exact (div_le_div_iff_of_pos_right hmpos).2 hB_le_ceil
  have hpow : (corollaryB m n / (m n : ℝ)) ^ (m n) ≤
      ((roundedCorollaryB m n : ℝ) / (m n : ℝ)) ^ (m n) := by
    exact pow_le_pow_left₀ (by positivity) hquot _
  have hBpow := b_div_m_pow_ge (m := m) (n := n) hm1
  have hfactor : (0 : ℝ) ≤ (roundedCorollaryB m n : ℝ) / ε := by positivity
  have hsum₁ : (p₁ (m n) : ℝ) ≤
      (p₁ (m n) + p₃ (c * m n) + 1 : ℕ) := by
    have h : p₁ (m n) ≤ p₁ (m n) + p₃ (c * m n) + 1 := by omega
    exact_mod_cast h
  have hsum₃ : (p₃ (c * m n) : ℝ) ≤
      (p₁ (m n) + p₃ (c * m n) + 1 : ℕ) := by
    have h : p₃ (c * m n) ≤ p₁ (m n) + p₃ (c * m n) + 1 := by omega
    exact_mod_cast h
  have hq₁ : ((roundedCorollaryB m n : ℝ) / ε) * (p₁ (m n) : ℝ) ≤
      (roundedCorollaryQ m ε c p₁ p₃ n : ℝ) := by
    unfold roundedCorollaryQ
    calc
      ((roundedCorollaryB m n : ℝ) / ε) * (p₁ (m n) : ℝ) ≤
          ((roundedCorollaryB m n : ℝ) / ε) *
            (p₁ (m n) + p₃ (c * m n) + 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hsum₁ hfactor
      _ ≤ (⌈((roundedCorollaryB m n : ℝ) / ε) *
          (p₁ (m n) + p₃ (c * m n) + 1 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
  have hq₃ : (p₃ (c * m n) : ℝ) * ((roundedCorollaryB m n : ℝ) / ε) ≤
      (roundedCorollaryQ m ε c p₁ p₃ n : ℝ) := by
    unfold roundedCorollaryQ
    calc
      (p₃ (c * m n) : ℝ) * ((roundedCorollaryB m n : ℝ) / ε) =
          ((roundedCorollaryB m n : ℝ) / ε) * (p₃ (c * m n) : ℝ) := by ring
      _ ≤ ((roundedCorollaryB m n : ℝ) / ε) *
          (p₁ (m n) + p₃ (c * m n) + 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hsum₃ hfactor
      _ ≤ (⌈((roundedCorollaryB m n : ℝ) / ε) *
          (p₁ (m n) + p₃ (c * m n) + 1 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨hlogNat, hBpow.trans hpow, le_rfl, hq₁, hq₃, ?_⟩
  unfold roundedCorollaryEll
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end
end PCP.GoldreichSudan
