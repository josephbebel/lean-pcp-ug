import PCP.BGHSV04.Robustness.Claim84
import PCP.ALMSS.Defs

/-!
# Claim 8.6: proximity robustness of the ALMSS line test

This file formalizes the position-direction product step in Claim 8.6 (§8.1) of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, for the line test of Arora, Lund,
Motwani, Sudan and Szegedy (ALMSS).  The line-closeness hypothesis is kept on the punctured line
`L \ {x}`, as in the paper, so the input symbol at the base point remains a separate repair
coordinate.  For a mismatching input position, every accepting degree-bounded line polynomial
either incurs half-line repair distance or forces the input symbol to change.  The final theorem,
`almss_claim86_expected_repair_ge`, averages the conditional good-direction bound over positions
and directions.

The λ-biased canonical-line sampler and the interpolation construction of the corrected table are
not part of this file.
-/

namespace PCP.BGHSV04
section


open PCP.ALMSS
open PCP.RobustLTC Probability

noncomputable section

/-- Hamming distance on a line with the base point `0` removed. -/
def puncturedLineHammingDistance {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F → F) : ℕ :=
  ((Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ u t ≠ v t)).card

/-- The punctured line distance, normalized by the full line length. -/
def puncturedLineDistance {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F → F) : ℝ :=
  (puncturedLineHammingDistance u v : ℝ) / (Fintype.card F : ℝ)

theorem puncturedLineHammingDistance_comm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F → F) : puncturedLineHammingDistance u v =
      puncturedLineHammingDistance v u := by
  unfold puncturedLineHammingDistance
  congr 1
  ext t
  simp [eq_comm]

/-- The punctured Hamming triangle inequality used before restoring the full line. -/
theorem punctured_hamming_sub_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v w : F → F) :
    puncturedLineHammingDistance u w ≤
      puncturedLineHammingDistance u v + puncturedLineHammingDistance v w := by
  unfold puncturedLineHammingDistance
  let A := (Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ u t ≠ v t)
  let B := (Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ v t ≠ w t)
  have hsubset : (Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ u t ≠ w t) ⊆ A ∪ B := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1
    have htw : u t ≠ w t := (Finset.mem_filter.mp ht).2.2
    by_cases huv : u t = v t
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ht0, by intro hvw; exact htw (huv.trans hvw)⟩
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ht0, huv⟩
  calc
    _ ≤ (A ∪ B).card := Finset.card_le_card hsubset
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ = _ := by rfl

/-- A distinct pair of degree-bounded line polynomials disagrees away from `0`
on all but the root-bound loss and the one removed base point. -/
theorem punctured_poly_mismatch_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {p q : Polynomial F} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hpq : p ≠ q) :
    Fintype.card F - d - 1 ≤
      puncturedLineHammingDistance (fun t => p.eval t) (fun t => q.eval t) := by
  have hpoly : p - q ≠ 0 := by
    intro hzero
    apply hpq
    exact sub_eq_zero.mp hzero
  have hroot : Probability.eventProb (fun t : F => p.eval t = q.eval t) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
    have h := PCP.polynomial_zero_eventProb_le_natDegree_div_card (p - q) hpoly
    have hdeg : (p - q).natDegree ≤ d := by
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp hq)
    have hdegR : ((p - q).natDegree : ℝ) ≤ d := by exact_mod_cast hdeg
    have heq : (fun t : F => (p - q).eval t = 0) =
        fun t => p.eval t = q.eval t := by
      funext t
      simp [sub_eq_zero]
    rw [heq] at h
    exact h.trans (div_le_div_of_nonneg_right hdegR (Nat.cast_nonneg _))
  let good : Finset F := Finset.univ.filter (fun t : F => p.eval t ≠ q.eval t)
  have hgood : (Fintype.card F : ℕ) - d ≤ good.card := by
    have hprob := Probability.eventProb_not_eq_one_sub (fun t : F => p.eval t = q.eval t)
    have hprob' : (good.card : ℝ) / (Fintype.card F : ℝ) ≥
        1 - (d : ℝ) / (Fintype.card F : ℝ) := by
      have heq : (fun t : F => p.eval t ≠ q.eval t) = fun t => t ∈ good := by
        funext t
        simp [good]
      have hne : Probability.eventProb (fun t : F => p.eval t ≠ q.eval t) =
          1 - Probability.eventProb (fun t : F => p.eval t = q.eval t) := hprob
      rw [heq, Probability.eventProb_mem_finset] at hne
      linarith
    have hcardF : (Fintype.card F : ℝ) > 0 := by exact_mod_cast Fintype.card_pos
    have hcard' : (Fintype.card F : ℝ) - d ≤ good.card := by
      have htmp := (le_div_iff₀ hcardF).mp hprob'
      have heq : (1 - (d : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) = (Fintype.card F : ℝ) - d := by
        field_simp [ne_of_gt hcardF]
      rw [heq] at htmp
      exact htmp
    by_cases hd : d ≤ Fintype.card F
    · rw [← Nat.cast_sub hd] at hcard'
      exact_mod_cast hcard'
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd)]
  have hminus : good.card - 1 ≤
      ((Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ p.eval t ≠ q.eval t)).card := by
    have hgoodoff : good \ {0} ⊆
        (Finset.univ : Finset F).filter (fun t => t ≠ 0 ∧ p.eval t ≠ q.eval t) := by
      intro t ht
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa using ht.2, by simpa [good] using ht.1⟩
    have hcardoff : good.card - 1 ≤ (good \ {0}).card := by
      rw [Finset.card_sdiff]
      apply Nat.sub_le_sub_left
      exact Finset.card_le_card (Finset.inter_subset_left)
    exact hcardoff.trans (Finset.card_le_card hgoodoff)
  exact (Nat.sub_le_sub_right hgood 1).trans hminus

/-- If `u` is `ε`-close off the base point to a polynomial `p` of degree `≤ d`, and `d + 1 ≤ |F|`,
then `u` is at relative distance at least `1 - (d + 1) / |F| - ε` from every other polynomial `q`
of degree `≤ d`. -/
theorem punctured_line_distance_ge_of_polynomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {u : F → F} {p q : Polynomial F} {ε : ℝ}
    (hclose : puncturedLineDistance u (fun t => p.eval t) ≤ ε)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hpq : p ≠ q)
    (hcard : d + 1 ≤ Fintype.card F) :
    1 - ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) - ε ≤
      relativeDistance u (fun t => q.eval t) := by
  have hroot := punctured_poly_mismatch_ge hp hq hpq
  have hsubset : (Finset.univ : Finset F).filter
      (fun t => t ≠ 0 ∧ u t ≠ q.eval t) ⊆
      (Finset.univ : Finset F).filter (fun t => u t ≠ q.eval t) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
  have hfull : Fintype.card F - d - 1 ≤
      puncturedLineHammingDistance (fun t => p.eval t) u +
        hammingDistance u (fun t => q.eval t) := by
    calc
      Fintype.card F - d - 1 ≤
          puncturedLineHammingDistance (fun t => p.eval t) (fun t => q.eval t) := hroot
      _ ≤ puncturedLineHammingDistance (fun t => p.eval t) u +
          puncturedLineHammingDistance u (fun t => q.eval t) :=
        punctured_hamming_sub_le _ _ _
      _ ≤ puncturedLineHammingDistance (fun t => p.eval t) u +
          hammingDistance u (fun t => q.eval t) :=
        Nat.add_le_add_left (Finset.card_le_card hsubset) _
  have hfullR : ((Fintype.card F - d - 1 : ℕ) : ℝ) ≤
      (puncturedLineHammingDistance (fun t => p.eval t) u : ℝ) +
        (hammingDistance u (fun t => q.eval t) : ℝ) := by
    exact_mod_cast hfull
  have hclose_comm : puncturedLineHammingDistance (fun t => p.eval t) u =
      puncturedLineHammingDistance u (fun t => p.eval t) :=
    puncturedLineHammingDistance_comm _ _
  have hclose' : (puncturedLineHammingDistance (fun t => p.eval t) u : ℝ) /
      (Fintype.card F : ℝ) ≤ ε := by
    rw [hclose_comm]
    exact hclose
  have htriR : ((puncturedLineHammingDistance (fun t => p.eval t) u : ℕ) : ℝ) /
      (Fintype.card F : ℝ) +
      (hammingDistance u (fun t => q.eval t) : ℝ) /
        (Fintype.card F : ℝ) ≥
      ((Fintype.card F - d - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    have hdiv := div_le_div_of_nonneg_right hfullR (le_of_lt hpos)
    simpa [add_div] using hdiv
  have hrootEq : ((Fintype.card F - d - 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) =
      1 - ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hsub : Fintype.card F - d - 1 = Fintype.card F - (d + 1) := by omega
    rw [hsub, Nat.cast_sub hcard]
    field_simp [ne_of_gt (show (0 : ℝ) < Fintype.card F by exact_mod_cast Fintype.card_pos)]
  unfold relativeDistance
  rw [← hrootEq]
  nlinarith [htriR, hclose']

/-- The local ALMSS repair event at position `i` and direction `y`: for every polynomial `q` of
degree `≤ d` and the symbol `c = q(0)` it predicts at the base point, either the line table is at
relative distance at least `1/2` from `q`, or the input symbol `W i` differs from `c`. -/
def almssLocalRepairEvent {I F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : I → F) (line : I → Y → F → F) (d : ℕ) (i : I) (y : Y) : Prop :=
  ∀ q : Polynomial F, ∀ c : F, q.natDegree ≤ d → c = q.eval 0 →
    (1 / 2 : ℝ) ≤ relativeDistance (line i y) (fun t => q.eval t) ∨ W i ≠ c

theorem almssLocalRepairEvent_of_mismatch_of_good
    {I F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {W : I → F} {line : I → Y → F → F}
    {p : I → Y → Polynomial F} {hat : I → F} {i : I} {y : Y}
    (hclose : puncturedLineDistance (line i y) (fun t => (p i y).eval t) ≤ 1 / 4)
    (hp : (p i y).natDegree ≤ d)
    (hbase : (p i y).eval 0 = hat i)
    (hmismatch : W i ≠ hat i)
    (hdegree : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 4)
    (hcard : d + 1 ≤ Fintype.card F) :
    almssLocalRepairEvent W line d i y := by
  intro q c hq hc
  by_cases hpq : p i y = q
  · right
    have hc' : c = hat i := by rw [hc, ← hpq, hbase]
    intro hW
    exact hmismatch (hW.trans hc')
  · left
    have hline := punctured_line_distance_ge_of_polynomial
      (ε := (1 / 4 : ℝ)) hclose hp hq hpq hcard
    linarith [hdegree]

/-- Product conditioning over a finite position/direction sample: if `Q i` has probability at least
`a` for every `i`, then `P i ∧ Q i y` has probability at least `a · Pr[P]`. -/
theorem eventProb_const_and_ge_mul
    {I Y : Type*} [Fintype I] [Fintype Y] [Nonempty Y]
    {P : I → Prop} {Q : I → Y → Prop} {a : ℝ}
    (hQ : ∀ i, a ≤ eventProb (Q i)) :
    a * eventProb P ≤ eventProb (fun p : I × Y => P p.1 ∧ Q p.1 p.2) := by
  rw [eventProb_prod_eq_avg_right]
  have hpoint : ∀ i : I,
      a * propIndicator (P i) ≤ eventProb (fun y : Y => P i ∧ Q i y) := by
    intro i
    by_cases hP : P i
    · have hPi : propIndicator (P i) = 1 := by simp [propIndicator, hP]
      rw [hPi, mul_one]
      simpa [hP] using hQ i
    · have hPi : propIndicator (P i) = 0 := by simp [propIndicator, hP]
      rw [hPi, mul_zero]
      exact eventProb_nonneg (fun y : Y => P i ∧ Q i y)
  have havg : eventProb P = Probability.avg (fun i : I => propIndicator (P i)) := by
    unfold eventProb
    rfl
  calc
    a * eventProb P = Probability.avg (fun i : I => a * propIndicator (P i)) := by
      rw [Probability.avg_mul_left, havg]
    _ ≤ Probability.avg (fun i : I => eventProb (fun y : Y => P i ∧ Q i y)) :=
      Probability.avg_le_avg hpoint

/-- **Claim 8.6**, position-direction form: if a `δ` fraction of input positions mismatch the
corrected table at their base point, and for each position a `1 - 16ε₀` fraction of directions give
a line that is `1/4`-close off the base point to its degree-`≤ d` polynomial, then the local repair
event `almssLocalRepairEvent` has probability at least `δ (1 - 16ε₀)` over positions and directions.
-/
theorem almss_claim86_expected_repair_ge
    {I F : Type*} [Fintype I] [Nonempty I]
    [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} {x : I → (Fin m → F)}
    {tildeA0 hatA0 : (Fin m → F) → F}
    {W : I → F} {p : I → (Fin m → F) → Polynomial F}
    {δ ε₀ : ℝ}
    (hbase : ∀ i y, (p i y).eval 0 = hatA0 (x i))
    (hp : ∀ i y, (p i y).natDegree ≤ d)
    (hclose : ∀ i, 1 - 16 * ε₀ ≤
      eventProb (fun y : Fin m → F =>
        puncturedLineDistance
          (fun t => tildeA0 (lineMap (x i) y t)) (fun t => (p i y).eval t) ≤ 1 / 4))
    (hmismatch : δ ≤ eventProb (fun i => W i ≠ hatA0 (x i)))
    (ha : 0 ≤ 1 - 16 * ε₀)
    (hdegree : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 4)
    (hcard : d + 1 ≤ Fintype.card F) :
    δ * (1 - 16 * ε₀) ≤
      eventProb (fun z : I × (Fin m → F) =>
        almssLocalRepairEvent W
          (fun i y t => tildeA0 (lineMap (x i) y t)) d z.1 z.2) := by
  let Good : I → (Fin m → F) → Prop := fun i y =>
    puncturedLineDistance
      (fun t => tildeA0 (lineMap (x i) y t)) (fun t => (p i y).eval t) ≤ 1 / 4
  have hprod : (1 - 16 * ε₀) * eventProb (fun i => W i ≠ hatA0 (x i)) ≤
      eventProb (fun z : I × (Fin m → F) =>
        (W z.1 ≠ hatA0 (x z.1)) ∧ Good z.1 z.2) := by
    apply eventProb_const_and_ge_mul
    intro i
    exact hclose i
  have hmprod : δ * (1 - 16 * ε₀) ≤
      (1 - 16 * ε₀) * eventProb (fun i => W i ≠ hatA0 (x i)) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hmismatch ha
  have hsubset :
      eventProb (fun z : I × (Fin m → F) =>
        (W z.1 ≠ hatA0 (x z.1)) ∧ Good z.1 z.2) ≤
      eventProb (fun z : I × (Fin m → F) =>
        almssLocalRepairEvent W
          (fun i y t => tildeA0 (lineMap (x i) y t)) d z.1 z.2) := by
    apply eventProb_mono
    intro z hz
    exact almssLocalRepairEvent_of_mismatch_of_good
      (W := W) (line := fun i y t => tildeA0 (lineMap (x i) y t))
      (p := p) (hat := fun i => hatA0 (x i))
      (hclose := hz.2) (hp := hp z.1 z.2) (hbase := hbase z.1 z.2)
      (hmismatch := hz.1) hdegree hcard
  exact hmprod.trans (hprod.trans hsubset)

end
end
end PCP.BGHSV04
