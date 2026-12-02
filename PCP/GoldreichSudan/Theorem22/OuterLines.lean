import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.Theorem22.Distance
import PCP.GoldreichSudan.Theorem22.WindowRate
import PCP.GoldreichSudan.Theorem22.WindowTail

/-!
# Goldreich–Sudan Theorem 2.2, Part 2: choosing the field and the outer lines

Parameter selection for Part 2 of Theorem 2.2 of Goldreich–Sudan (*Locally Testable Codes and PCPs
of Almost-Linear Length*). For each large `h`, with `m = h²` and degree `d = m^e - 1` (so that
`d + 1 = h^(2e)`, as the multilinear concatenation requires), the file picks a field
`GF(2^{k''})` of size in `[8192 m^e, 16384 m^e)` and a family of sampled lines on which the
truncated line tester satisfies the additive-slack rejection bound of Lemma 3.1. The family is
obtained from the probabilistic argument of Lemma 3.1: a union bound for the first-stage
estimate and three tail bounds in the number `n` of lines.

The file also proves the rate estimate: whenever `(e + 2)/(e - 1) < c`, the output length
`n q^(2eh+1)` is eventually below `choose(m + d, m)^c`, so the binary output length is below
`K₂^c`, where `K₂` is the binary message length.

## Main results

* `eventually_galoisField_parameter_two_good_truncTester`: a good line family for every
  sufficiently large line count `n`.
* `eventually_galoisField_parameter_two_paperScale_good_truncTester`: a good line family at the
  paper's line count `n ≈ (320/γ) |F|^m log |F|`, for every `m ≥ h²`, with few uncovered points and
  regular incidence.
* `eventually_binary_output_rate_corrected_window`: the rate inequality for the field window.
* `exists_parameter_two_paperScale_good_binary_rate`: all of the above together with constant
  distance of the binary code, for every `m ∈ [h², 2h²]`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators
open scoped Topology

noncomputable section

/-- For fixed `e > 1` and `0 < γ < 1`, eventually in `h` there is a field `GF(2^{k''})` with
`8192 (h²)^e ≤ |F| < 16384 (h²)^e`, `100000 (2e + 1)³ ≤ |F|` and `|F| < exp((h²)^(h²))`, and a
threshold `N` such that for every `n ≥ N` some family of `n` lines in `F^(h²)` makes the truncated
tester of degree `(h²)^e - 1` satisfy `RejectsFar` with constant `1/4096` and slack `γ`. This is
the additive-slack conclusion of Lemma 3.1; it says nothing about the tester of the concatenated
code. -/
theorem eventually_galoisField_parameter_two_good_truncTester
    (e : ℕ) (he : 1 < e) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ h : ℕ in Filter.atTop,
      ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
        letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
        letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
        8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
          Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
          100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
          (Fintype.card (GaloisField 2 k'') : ℝ) <
            Real.exp (((h ^ 2 : ℕ) : ℝ) ^ (h ^ 2)) ∧
          ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e) ∧
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∃ R : Fin n → Line (GaloisField 2 k'') (h ^ 2),
              (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ := by
  obtain ⟨Mfield, hfield⟩ := Filter.eventually_atTop.mp
    (eventually_galoisField_parameter_two_window e he)
  obtain ⟨Mfirst, hfirst⟩ := Filter.eventually_atTop.mp
    (eventually_firstStageBudget_parameter_two e he γ hγ)
  refine Filter.eventually_atTop.2 ⟨max (max Mfield Mfirst) 2, ?_⟩
  intro h hh
  have hMfield : Mfield ≤ h := by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hh)
  have hMfirst : Mfirst ≤ h := by
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  have htwo : 2 ≤ h := by
    exact (le_max_right _ _).trans hh
  have hone : 1 ≤ h := by omega
  have hpow : h ≤ h ^ 2 := by
    calc
      h = h * 1 := by simp
      _ ≤ h * h := Nat.mul_le_mul_left h hone
      _ = h ^ 2 := by simp [pow_two]
  have hsq (M : ℕ) (hM : M ≤ h) : M ≤ h ^ 2 := hM.trans hpow
  have hm2 : 2 ≤ h ^ 2 := htwo.trans hpow
  obtain ⟨k'', hk'', hlow, hupp, hinner, hsize⟩ := hfield (h ^ 2) (hsq Mfield hMfield)
  letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  have hlow' : 8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') := by
    simpa only [Nat.card_eq_fintype_card] using hlow
  have hupp' : Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e := by
    simpa only [Nat.card_eq_fintype_card] using hupp
  have hinner' : 100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') := by
    simpa only [Nat.card_eq_fintype_card] using hinner
  have hsize' : (Fintype.card (GaloisField 2 k'') : ℝ) <
      Real.exp (((h ^ 2 : ℕ) : ℝ) ^ (h ^ 2)) := by
    simpa only [Nat.card_eq_fintype_card] using hsize
  have hbase : 1 ≤ h ^ 2 := by
    exact hone.trans hpow
  have hdegreeOne : 1 ≤ (h ^ 2) ^ e := by
    exact one_le_pow₀ hbase
  have hdleNat : (h ^ 2) ^ e - 1 ≤ (h ^ 2) ^ e := Nat.sub_le _ _
  have hdleR : (((h ^ 2) ^ e - 1 : ℕ) : ℝ) ≤ ((h ^ 2) ^ e : ℝ) := by
    exact_mod_cast hdleNat
  have hlowR : (8192 : ℝ) * ((h ^ 2) ^ e : ℝ) ≤
      (Fintype.card (GaloisField 2 k'') : ℝ) := by
    exact_mod_cast hlow'
  have hfield' : (8192 : ℝ) * (((h ^ 2) ^ e - 1 : ℕ) : ℝ) ≤
      (Fintype.card (GaloisField 2 k'') : ℝ) := by
    calc
      (8192 : ℝ) * (((h ^ 2) ^ e - 1 : ℕ) : ℝ) ≤
          (8192 : ℝ) * ((h ^ 2) ^ e : ℝ) :=
        mul_le_mul_of_nonneg_left hdleR (by norm_num)
      _ ≤ (Fintype.card (GaloisField 2 k'') : ℝ) := hlowR
  have hfirst' :
      (Fintype.card (GaloisField 2 k'') : ℝ) ^
          Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) ((h ^ 2) ^ e - 1) *
        Real.exp (-((1 / 15 : ℝ) * γ *
          (Fintype.card (GaloisField 2 k'') : ℝ) ^ (h ^ 2))) ≤ 1 / 2 := by
    exact hfirst (h ^ 2) (hsq Mfirst hMfirst) (Fintype.card (GaloisField 2 k''))
      hm2 hlow' (Nat.le_of_lt hupp')
  obtain ⟨N, hN⟩ := lemma3_1_eventually_in_lineCount
    (GaloisField 2 k'') (h ^ 2) ((h ^ 2) ^ e - 1) γ hγ hfield' hsize' hfirst'
  have hdegree : (h ^ 2) ^ e - 1 + 1 = h ^ (2 * e) := by
    calc
      (h ^ 2) ^ e - 1 + 1 = (h ^ 2) ^ e := Nat.sub_add_cancel hdegreeOne
      _ = h ^ (2 * e) := by rw [pow_mul]
  refine ⟨k'', hk'', hlow', hupp', hinner', hsize', hdegree, N, ?_⟩
  intro n hnN
  have hbad := hN n hnN
  by_contra hnone
  push Not at hnone
  have hgoodZero : Probability.eventProb (fun R : Fin n → Line (GaloisField 2 k'') (h ^ 2) =>
      (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
        (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ) = 0 :=
    (Probability.eventProb_eq_zero_iff_forall_not _).2 hnone
  have hbadOne := Probability.eventProb_not_eq_one_sub
    (fun R : Fin n → Line (GaloisField 2 k'') (h ^ 2) =>
      (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
        (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ)
  rw [hgoodZero, sub_zero] at hbadOne
  rw [hbadOne] at hbad
  linarith

/-- Lemma 3.1 at the paper's line count. For fixed `e > 1` and `0 < γ < 1`, eventually in `h` there
is one field `GF(2^{k''})` (with the same size bounds as
`eventually_galoisField_parameter_two_good_truncTester`) such that for every `m ≥ h²` there are
`n` lines in `F^m`, with `n` within `1` above `truncLength (320/γ) |F| m = (320/γ) |F|^m log |F|`,
for which the truncated tester of degree `(h²)^e - 1` satisfies `RejectsFar` with constant
`1/4096` and slack `γ`, at most a `γ/10` fraction of points lies on no line, and points of
irregular incidence (outside `[1/2, 3/2]` times the mean) contribute at most `γ/10` of the mean. -/
theorem eventually_galoisField_parameter_two_paperScale_good_truncTester
    (e : ℕ) (he : 1 < e) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ h : ℕ in Filter.atTop,
      ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
        letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
        letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
        8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
          Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
          100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
          (Fintype.card (GaloisField 2 k'') : ℝ) <
            Real.exp (((h ^ 2 : ℕ) : ℝ) ^ (h ^ 2)) ∧
          ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e) ∧
          ∀ m : ℕ, h ^ 2 ≤ m →
            ∃ n : ℕ, 0 < n ∧
              1 ≤ truncLength (320 / γ) (Fintype.card (GaloisField 2 k'')) m ∧
              truncLength (320 / γ) (Fintype.card (GaloisField 2 k'')) m ≤ (n : ℝ) ∧
              (n : ℝ) ≤
                truncLength (320 / γ) (Fintype.card (GaloisField 2 k'')) m + 1 ∧
              ∃ R : Fin n → Line (GaloisField 2 k'') m,
                (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                    (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
                  Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                    if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
                  Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                    let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
                    if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
                        (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
                      then z else 0) ≤
                    (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m) := by
  let Q₁ : ℕ := ⌈(135 / γ ^ 2 : ℝ)⌉₊
  let Q₂ : ℕ := ⌈Real.exp (γ / 320)⌉₊
  let Q : ℕ := max Q₁ Q₂
  have hQ₁ : (135 / γ ^ 2 : ℝ) ≤ (Q₁ : ℝ) := by
    dsimp [Q₁]
    exact Nat.le_ceil _
  have hQ₂ : Real.exp (γ / 320) ≤ (Q₂ : ℝ) := by
    dsimp [Q₂]
    exact Nat.le_ceil _
  obtain ⟨Mfield, hfield⟩ := Filter.eventually_atTop.mp
    (eventually_galoisField_parameter_two_window e he)
  obtain ⟨Mfirst, hfirst⟩ := Filter.eventually_atTop.mp
    (eventually_firstStageBudget_parameter_two e he γ hγ)
  refine Filter.eventually_atTop.2 ⟨max (max (max Mfield Mfirst) Q) 2, ?_⟩
  intro h hh
  have hMfield : Mfield ≤ h := by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hh))
  have hMfirst : Mfirst ≤ h := by
    exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hh))
  have hQh : Q ≤ h := by
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hh)
  have htwo : 2 ≤ h := by
    exact (le_max_right _ _).trans hh
  have hone : 1 ≤ h := by omega
  have hpow : h ≤ h ^ 2 := by
    calc
      h = h * 1 := by simp
      _ ≤ h * h := Nat.mul_le_mul_left h hone
      _ = h ^ 2 := by simp [pow_two]
  let m₀ : ℕ := h ^ 2
  let d : ℕ := m₀ ^ e - 1
  have hmMfield : Mfield ≤ m₀ := by
    dsimp [m₀]
    exact hMfield.trans hpow
  have hmMfirst : Mfirst ≤ m₀ := by
    dsimp [m₀]
    exact hMfirst.trans hpow
  have hmQ : Q ≤ m₀ := by
    dsimp [m₀]
    exact hQh.trans hpow
  have hm2 : 2 ≤ m₀ := by
    dsimp [m₀]
    exact htwo.trans hpow
  obtain ⟨k'', hk'', hlow, hupp, hinner, hsize⟩ := hfield m₀ hmMfield
  letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  let q : ℕ := Fintype.card (GaloisField 2 k'')
  have hqLower : 8192 * m₀ ^ e ≤ q := by
    simpa [q, Nat.card_eq_fintype_card] using hlow
  have hqUpper : q < 16384 * m₀ ^ e := by
    simpa [q, Nat.card_eq_fintype_card] using hupp
  have hinner' : 100000 * (2 * e + 1) ^ 3 ≤ q := by
    simpa [q, Nat.card_eq_fintype_card] using hinner
  have hqSizeBase : (q : ℝ) < Real.exp ((m₀ : ℝ) ^ m₀) := by
    simpa [q, Nat.card_eq_fintype_card] using hsize
  have hsize' : (Fintype.card (GaloisField 2 k'') : ℝ) <
      Real.exp (((h ^ 2 : ℕ) : ℝ) ^ (h ^ 2)) := by
    simpa only [Nat.card_eq_fintype_card] using hsize
  have hm1R : (1 : ℝ) ≤ (m₀ : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt hm2)
  have hmlepow : (m₀ : ℝ) ≤ (m₀ : ℝ) ^ e := by
    simpa using (pow_le_pow_right₀ hm1R (show 1 ≤ e by omega))
  have hqLowerR : (8192 : ℝ) * (m₀ : ℝ) ^ e ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hQq : (Q : ℝ) ≤ (q : ℝ) := by
    have hQm : (Q : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hmQ
    have hscale : (m₀ : ℝ) ^ e ≤ (8192 : ℝ) * (m₀ : ℝ) ^ e := by
      calc
        (m₀ : ℝ) ^ e = 1 * (m₀ : ℝ) ^ e := by ring
        _ ≤ (8192 : ℝ) * (m₀ : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hQm.trans (hmlepow.trans (hscale.trans hqLowerR))
  have hQ₁q : (Q₁ : ℝ) ≤ (q : ℝ) := by
    have hQ₁Q : Q₁ ≤ Q := by
      dsimp [Q]
      exact le_max_left _ _
    have hQqNat : Q ≤ q := by exact_mod_cast hQq
    exact_mod_cast (hQ₁Q.trans hQqNat)
  have hQ₂q : (Q₂ : ℝ) ≤ (q : ℝ) := by
    have hQ₂Q : Q₂ ≤ Q := by
      dsimp [Q]
      exact le_max_right _ _
    have hQqNat : Q ≤ q := by exact_mod_cast hQq
    exact_mod_cast (hQ₂Q.trans hQqNat)
  have hqLarge : (135 / γ ^ 2 : ℝ) ≤ (q : ℝ) := hQ₁.trans hQ₁q
  have hqExp : Real.exp (γ / 320) ≤ (q : ℝ) := hQ₂.trans hQ₂q
  have hqTwo : (2 : ℝ) ≤ (q : ℝ) := by
    have htwo' : (2 : ℝ) ≤ 135 / γ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
      have hγsq : γ ^ 2 ≤ γ := by nlinarith [hγ, hγ1]
      nlinarith [hγsq]
    exact htwo'.trans hqLarge
  have hlogq : γ / 320 ≤ Real.log (q : ℝ) := by
    have hmono := Real.log_le_log (Real.exp_pos (γ / 320)) hqExp
    simpa using hmono
  have hdegree : d + 1 = h ^ (2 * e) := by
    calc
      d + 1 = m₀ ^ e := by
        dsimp [d]
        exact Nat.sub_add_cancel (one_le_pow₀ (show 1 ≤ m₀ by omega))
      _ = h ^ (2 * e) := by
        dsimp [m₀]
        rw [pow_mul]
  refine ⟨k'', hk'', hqLower, hqUpper, hinner', hsize', hdegree, ?_⟩
  intro m hm
  have hmR : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hqSize : (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    apply hqSizeBase.trans_le
    apply Real.exp_le_exp.mpr
    calc
      (m₀ : ℝ) ^ m₀ ≤ (m : ℝ) ^ m₀ :=
        pow_le_pow_left₀ (by positivity) hmR m₀
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ (hm1R.trans hmR) hm
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCten : (1 : ℝ) ≤ C / 10 := by
    dsimp [C]
    have h : (1 : ℝ) ≤ 32 / γ := by
      apply (le_div_iff₀ hγ).mpr
      nlinarith [hγ1]
    convert h using 1 <;> ring
  have hCLog : (1 : ℝ) ≤ C * Real.log (q : ℝ) := by
    calc
      (1 : ℝ) = C * (γ / 320) := by
        dsimp [C]
        field_simp
      _ ≤ C * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq hC.le
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hqTwo
  have hqMpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let n : ℕ := ⌈truncLength C q m⌉₊
  have htruncPos : 0 < truncLength C q m := by
    unfold truncLength
    exact mul_pos (mul_pos hC hqMpos) (by linarith [hlogq])
  have hqOneR : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
  have hqPowOne : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ hqOneR
  have htruncOne : (1 : ℝ) ≤ truncLength C q m := by
    unfold truncLength
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (C * Real.log (q : ℝ)) * (q : ℝ) ^ m :=
        mul_le_mul hCLog hqPowOne (by norm_num) (by linarith [hCLog])
      _ = C * (q : ℝ) ^ m * Real.log (q : ℝ) := by ring
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.ceil_pos.mpr htruncPos
  have hnLower : truncLength C q m ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ truncLength C q m + 1 := by
    dsimp [n]
    exact (Nat.ceil_lt_add_one htruncPos.le).le
  let x : ℝ := (n : ℝ) / (q : ℝ) ^ m
  have hxLower : C * Real.log (q : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hqMpos).mpr
    calc
      C * Real.log (q : ℝ) * (q : ℝ) ^ m = truncLength C q m := by
        unfold truncLength
        ring
      _ ≤ (n : ℝ) := hnLower
  have hxOne : (1 : ℝ) ≤ x := hCLog.trans hxLower
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxOne
  have hscaled : Real.log (q : ℝ) ≤ x / 10 := by
    have hCLogTen : Real.log (q : ℝ) ≤ (C / 10) * Real.log (q : ℝ) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hCten (le_of_lt (by linarith [hlogq])))
    have hxscaled : (C / 10) * Real.log (q : ℝ) ≤ x / 10 := by
      nlinarith [hxLower]
    exact hCLogTen.trans hxscaled
  have hexpNeg : Real.exp (-x / 10) ≤ (q : ℝ)⁻¹ := by
    have harg : -x / 10 ≤ -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-x / 10) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr harg
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
  have hinvQ : (q : ℝ)⁻¹ ≤ γ ^ 2 / 135 := by
    calc
      (q : ℝ)⁻¹ = 1 / (q : ℝ) := by simp [one_div]
      _ ≤ 1 / (135 / γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 135 / γ ^ 2) hqLarge
      _ = γ ^ 2 / 135 := by field_simp
  have hincidence :
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
          ((γ / 10) * x) ≤ γ / 3 := by
    have hratio : (2 * x + 5 / 2) / x ≤ (9 / 2 : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      nlinarith [hxOne]
    have hrewrite :
        ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := by
      field_simp [hγ.ne', hxpos.ne'] <;> ring
    calc
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := hrewrite
      _ ≤ (10 / γ) * (9 / 2) * Real.exp (-x / 10) := by gcongr
      _ = (45 / γ) * Real.exp (-x / 10) := by ring
      _ ≤ (45 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (45 / γ) * (q : ℝ)⁻¹ ≤ (45 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ = γ / 3 := by field_simp; ring
  have huncovered :
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
          (γ / 10) ≤ γ / 3 := by
    have hrewrite :
        (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := by
      dsimp [x]
      field_simp [hγ.ne', hqMpos.ne'] <;> ring
    calc
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := hrewrite
      _ ≤ (20 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (20 / γ) * (q : ℝ)⁻¹ ≤ (20 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ ≤ γ / 3 := by
            have hcoef : (20 : ℝ) / 135 ≤ 1 / 3 := by norm_num
            calc
              (20 / γ) * (γ ^ 2 / 135) = (20 / 135) * γ := by
                field_simp [hγ.ne']
              _ ≤ (1 / 3) * γ := mul_le_mul_of_nonneg_right hcoef hγ.le
              _ = γ / 3 := by ring
  have hsampled :
      (q : ℝ) ^ (q ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3 := by
    have hqpowExp : (q : ℝ) ^ (q ^ m) =
        Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
      congr 1
      ring
    have hnSample : (q ^ m : ℕ) * Real.log (q : ℝ) ≤
        (1 / 160 : ℝ) * γ * (n : ℝ) - Real.log (q : ℝ) := by
      have hqmOne : (1 : ℝ) ≤ (q : ℝ) ^ m := by
        have hqOne : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
        exact (one_le_pow₀ hqOne : (1 : ℝ) ≤ (q : ℝ) ^ m)
      have hqmlog : Real.log (q : ℝ) ≤ (q ^ m : ℕ) * Real.log (q : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := by linarith [hlogq, hγ]
        have hqlog := mul_le_mul_of_nonneg_right hqmOne hlogqNonneg
        simpa only [one_mul, hcast] using hqlog
      have hnC : C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤ (n : ℝ) := by
        simpa [truncLength] using hnLower
      have hgammaC : (2 : ℝ) = (1 / 160 : ℝ) * γ * C := by
        dsimp [C]
        field_simp
        norm_num
      have hmain : (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        calc
          (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) =
              (1 / 160 : ℝ) * γ * (C * (q : ℝ) ^ m * Real.log (q : ℝ)) := by
                rw [hgammaC]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
      have hmain' : (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        calc
          (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) =
              (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) := by
                rw [hcast]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) := hmain
      have hsum : (q ^ m : ℕ) * Real.log (q : ℝ) + Real.log (q : ℝ) ≤
          2 * ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
        linarith only [hqmlog]
      have hsum' := hsum.trans hmain'
      linarith only [hsum']
    rw [hqpowExp, ← Real.exp_add]
    have hwhole :
        (q ^ m : ℕ) * Real.log (q : ℝ) -
            (1 / 160 : ℝ) * γ * (n : ℝ) ≤ -Real.log (q : ℝ) := by
      linarith only [hnSample]
    calc
      Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ) -
          (1 / 160 : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr hwhole
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
      _ ≤ γ ^ 2 / 135 := hinvQ
      _ ≤ γ / 3 := by
        have hγsq : γ ^ 2 ≤ γ := by
          nlinarith only [hγ, hγ1]
        nlinarith only [hγsq]
  have hfield' : (8192 : ℝ) * (d : ℝ) ≤ (q : ℝ) := by
    have hdleNat : d ≤ m₀ ^ e := by
      dsimp [d]
      exact Nat.sub_le _ _
    have hdleR : (d : ℝ) ≤ (m₀ : ℝ) ^ e := by exact_mod_cast hdleNat
    calc
      (8192 : ℝ) * (d : ℝ) ≤ (8192 : ℝ) * (m₀ : ℝ) ^ e :=
        mul_le_mul_of_nonneg_left hdleR (by norm_num)
      _ ≤ (q : ℝ) := hqLowerR
  have hfirst' :
      (q : ℝ) ^ Nat.choose (m + d) d *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) ≤ 1 / 2 := by
    refine firstStageBudget_mono_dimension γ (m₀ := m₀) (m := m) ?_ hm ?_
    · have hd : d + 1 = m₀ ^ e := by
        dsimp [d]
        exact Nat.sub_add_cancel (one_le_pow₀ (show 1 ≤ m₀ by omega))
      rw [hd]
      omega
    · exact hfirst m₀ hmMfirst q hm2 hqLower (Nat.le_of_lt hqUpper)
  have hbad := lemma3_1_of_tail_budget (F := GaloisField 2 k'') (m := m) (d := d) (n := n)
    γ hγ hnpos hfield' hqSize hfirst'
      hincidence huncovered hsampled
  have hgood : ∃ R : Fin n → Line (GaloisField 2 k'') m,
      (truncTester (d := d) R).RejectsFar
          (truncCodewords (d := d) R) (1 / 4096) γ ∧
        Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
        Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
          let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
          if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
            then z else 0) ≤
          (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m) := by
    by_contra hnone
    have hbadSure : ∀ R : Fin n → Line (GaloisField 2 k'') m,
        ¬ (truncTester (d := d) R).RejectsFar
            (truncCodewords (d := d) R) (1 / 4096) γ ∨
          γ / 10 ≤ Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
                then z else 0) := by
      intro R
      by_cases hR : (truncTester (d := d) R).RejectsFar
          (truncCodewords (d := d) R) (1 / 4096) γ
      · right
        by_cases hcoverage : Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10
        · right
          by_contra hmass
          apply hnone
          exact ⟨R, hR, hcoverage, le_of_not_ge hmass⟩
        · exact Or.inl (le_of_not_ge hcoverage)
      · exact Or.inl hR
    have hbadOne : Probability.eventProb (fun R : Fin n → Line (GaloisField 2 k'') m =>
        ¬ (truncTester (d := d) R).RejectsFar
            (truncCodewords (d := d) R) (1 / 4096) γ ∨
          γ / 10 ≤ Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
                then z else 0)) = 1 := by
      calc
        Probability.eventProb (fun R : Fin n → Line (GaloisField 2 k'') m =>
            ¬ (truncTester (d := d) R).RejectsFar
                (truncCodewords (d := d) R) (1 / 4096) γ ∨
              γ / 10 ≤ Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1) ∨
              (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m) ≤
                Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                  let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
                  if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
                      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
                    then z else 0)) =
            Probability.eventProb (fun _R : Fin n → Line (GaloisField 2 k'') m => True) := by
              apply congrArg Probability.eventProb
              funext R
              apply propext
              simp only [iff_true]
              exact hbadSure R
        _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
    rw [hbadOne] at hbad
    linarith only [hbad, hγ1]
  refine ⟨n, hnpos, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ truncLength C q m
    exact htruncOne
  · change truncLength C q m ≤ (n : ℝ)
    exact hnLower
  · change (n : ℝ) ≤ truncLength C q m + 1
    exact hnUpper
  · change ∃ R : Fin n → Line (GaloisField 2 k'') m,
      (truncTester (d := d) R).RejectsFar
          (truncCodewords (d := d) R) (1 / 4096) γ ∧
        Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
        Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
          let z := ((markedAt R r).card : ℝ) / Fintype.card (GaloisField 2 k'')
          if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m < z
            then z else 0) ≤
          (γ / 10) * ((n : ℝ) / (Fintype.card (GaloisField 2 k'') : ℝ) ^ m)
    exact hgood

/-- Rate estimate for Goldreich–Sudan §§3.3–3.4. Let `(e + 2)/(e - 1) < c` and `C > 0`. Eventually
in `h`, for `m = h²`, `d = m^e - 1`, every field size `q` with `8192 m^e ≤ q < 16384 m^e`, and every
line count `n ≤ C q^m log q + 1`, the output length satisfies
`n q^(2eh+1) < choose(m+d, m)^c`. The proof bounds the binomial coefficient below by
`m^((e-1)m)` (descending factorials and `m! ≤ m^m`); the three units of exponent slack absorb the
ceiling in `n`, the inner and Hadamard blow-up, and the field window. -/
theorem eventually_binary_output_rate_corrected_window
    (c C : ℝ) (hC : 0 < C)
    (e : ℕ) (he : 1 < e)
    (hmargin : ((e : ℝ) + 2) / ((e : ℝ) - 1) < c) :
    ∀ᶠ h : ℕ in Filter.atTop,
      ∀ q n : ℕ,
        2 ≤ h ^ 2 →
        8192 * (h ^ 2) ^ e ≤ q →
        q < 16384 * (h ^ 2) ^ e →
        1 ≤ truncLength C q (h ^ 2) →
        (n : ℝ) ≤ truncLength C q (h ^ 2) + 1 →
        (n : ℝ) * (q : ℝ) ^ (2 * e * h + 1) <
          (Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) : ℝ) ^ c := by
  let a : ℕ := e - 1
  let b : ℕ := e + 2
  have ha : 1 ≤ a := by
    dsimp [a]
    omega
  have hb : 0 < b := by
    dsimp [b]
    omega
  let B : ℝ := 16384
  let A : ℝ := (2 * C) ^ a
  let D : ℝ := (2 : ℝ) ^ b * B ^ (3 * a)
  obtain ⟨MA, hMA⟩ : ∃ MA : ℕ, A < MA := exists_nat_gt A
  obtain ⟨MD, hMD⟩ : ∃ MD : ℕ, D < MD := exists_nat_gt D
  let H : ℕ := max (max MA MD)
    (max (4 * e ^ 2 + 2 * e + 2) (2 * (a * e + e + 3) + 4))
  filter_upwards [Filter.eventually_ge_atTop H] with h hh
  intro q n hmh hqLower hqUpper hL hn
  let m : ℕ := h ^ 2
  let d : ℕ := m ^ e - 1
  let t : ℕ := 2 * e * h + 1
  have hH : H ≤ h := hh
  have hMAh : MA ≤ h := (le_max_left _ _).trans ((le_max_left _ _).trans hH)
  have hMDh : MD ≤ h := (le_max_right _ _).trans ((le_max_left _ _).trans hH)
  have hlarge : 4 * e ^ 2 + 2 * e + 2 ≤ h := by
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hgap : 2 * (a * e + e + 3) + 4 ≤ h := by
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hhOne : 1 ≤ h := by
    have : 1 ≤ H := by
      dsimp [H]
      omega
    exact this.trans hH
  have hhm : h ≤ m := by
    dsimp [m]
    calc
      h = h * 1 := by simp
      _ ≤ h * h := Nat.mul_le_mul_left h hhOne
      _ = h ^ 2 := by simp [pow_two]
  have hm2 : 2 ≤ m := by
    simpa [m] using hmh
  have hmOne : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmOne
  have hMAm : MA ≤ m := hMAh.trans hhm
  have hMDm : MD ≤ m := hMDh.trans hhm
  have hAm : A ≤ (m : ℝ) := by
    have hMAreal : A < (MA : ℝ) := by exact_mod_cast hMA
    have hMAle : (MA : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMAm
    exact hMAreal.le.trans hMAle
  have hDm_strict : D < (m : ℝ) := by
    have hMDreal : D < (MD : ℝ) := by exact_mod_cast hMD
    have hMDle : (MD : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMDm
    exact hMDreal.trans_le hMDle
  have hqLower' : 8192 * m ^ e ≤ q := by
    simpa [m] using hqLower
  have hqUpper' : q ≤ 16384 * m ^ e := by
    exact Nat.le_of_lt (by simpa [m] using hqUpper)
  have hqPosN : 0 < q := by
    have : 0 < 8192 * m ^ e := by positivity
    exact lt_of_lt_of_le this hqLower'
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqPosN
  have hqR : (q : ℝ) ≤ B * (m : ℝ) ^ e := by
    dsimp [B]
    exact_mod_cast hqUpper'
  have hqLog : Real.log (q : ℝ) ≤ (q : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hqPos
    linarith
  have hn2 : (n : ℝ) ≤ 2 * truncLength C q m := by
    have hL' : (1 : ℝ) ≤ truncLength C q m := by simpa [m] using hL
    have hn' : (n : ℝ) ≤ truncLength C q m + 1 := by simpa [m] using hn
    nlinarith
  have htrunc : truncLength C q m ≤ C * (q : ℝ) ^ (m + 1) := by
    unfold truncLength
    have hpowNonneg : 0 ≤ (q : ℝ) ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left hqLog hpowNonneg
    calc
      C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          C * ((q : ℝ) ^ m * (q : ℝ)) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul hC.le
      _ = C * (q : ℝ) ^ (m + 1) := by
        rw [← pow_succ]
  have hnBound : (n : ℝ) ≤ (2 * C) * (q : ℝ) ^ (m + 1) := by
    calc
      (n : ℝ) ≤ 2 * truncLength C q m := hn2
      _ ≤ (2 : ℝ) * (C * (q : ℝ) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left htrunc (by norm_num)
      _ = (2 * C) * (q : ℝ) ^ (m + 1) := by ring
  have hqPowOuter :
      (q : ℝ) ^ (m + 1) ≤
        B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1)) := by
    calc
      (q : ℝ) ^ (m + 1) ≤ (B * (m : ℝ) ^ e) ^ (m + 1) :=
        pow_le_pow_left₀ hqPos.le hqR _
      _ = B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1)) := by
        rw [mul_pow, ← pow_mul]
  have hnBound' :
      (n : ℝ) ≤ (2 * C) * B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1)) := by
    calc
      (n : ℝ) ≤ (2 * C) * (q : ℝ) ^ (m + 1) := hnBound
      _ ≤ (2 * C) * (B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1))) :=
        mul_le_mul_of_nonneg_left hqPowOuter (by positivity)
      _ = (2 * C) * B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1)) := by ring
  have hqPowInner :
      (q : ℝ) ^ t ≤ B ^ t * (m : ℝ) ^ (e * t) := by
    calc
      (q : ℝ) ^ t ≤ (B * (m : ℝ) ^ e) ^ t :=
        pow_le_pow_left₀ hqPos.le hqR _
      _ = B ^ t * (m : ℝ) ^ (e * t) := by
        rw [mul_pow, ← pow_mul]
  have hNBound :
      (n : ℝ) * (q : ℝ) ^ t ≤
        (2 * C) * B ^ (m + 1 + t) * (m : ℝ) ^ (e * (m + 1 + t)) := by
    calc
      (n : ℝ) * (q : ℝ) ^ t ≤
          ((2 * C) * B ^ (m + 1) * (m : ℝ) ^ (e * (m + 1))) *
            (B ^ t * (m : ℝ) ^ (e * t)) :=
        mul_le_mul hnBound' hqPowInner (by positivity) (by positivity)
      _ = (2 * C) * (B ^ (m + 1) * B ^ t) *
            ((m : ℝ) ^ (e * (m + 1)) * (m : ℝ) ^ (e * t)) := by ring
      _ = (2 * C) * B ^ (m + 1 + t) *
            (m : ℝ) ^ (e * (m + 1 + t)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
  have hEt : 2 * e * t ≤ m := by
    dsimp [t, m]
    nlinarith [hlarge]
  have hGapNat : 2 * (a * e + e + 3) + 4 ≤ m := by
    exact (hgap.trans hhm)
  have hExpGap :
      e * a * (m + 1 + t) + (m + 1) ≤ (a * m - 1) * b := by
    have hEtR : (2 : ℝ) * (e : ℝ) * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hEt
    have hGapR : (2 : ℝ) * ((a : ℝ) * e + e + 3) + 4 ≤ (m : ℝ) := by
      exact_mod_cast hGapNat
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have heR : (1 : ℝ) < (e : ℝ) := by exact_mod_cast he
    have hbR : (b : ℝ) = (e : ℝ) + 2 := by
      dsimp [b]
      norm_num
    have ham : 1 ≤ a * m := by
      have hpos : 0 < a * m := Nat.mul_pos (by omega) (by omega)
      omega
    have hsubR : ((a * m - 1 : ℕ) : ℝ) = (a : ℝ) * (m : ℝ) - 1 := by
      rw [Nat.cast_sub ham]
      push_cast
      ring
    have haEtR : (a : ℝ) * (e : ℝ) * (t : ℝ) ≤ (a : ℝ) * (m : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hEtR (by positivity : (0 : ℝ) ≤ (a : ℝ))
      nlinarith
    have hExpGapR :
        (e : ℝ) * (a : ℝ) * ((m : ℝ) + 1 + t) + (m : ℝ) + 1 ≤
          ((a * m - 1 : ℕ) : ℝ) * (b : ℝ) := by
      rw [hsubR]
      rw [hbR]
      nlinarith only [haEtR, hGapR, haR, heR]
    exact_mod_cast hExpGapR
  have hExpBase :
      (m : ℝ) ^ (e * a * (m + 1 + t)) * (m : ℝ) ^ (m + 1) ≤
        (m : ℝ) ^ ((a * m - 1) * b) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hmR hExpGap
  have hBExp : m + 1 + t ≤ 3 * m := by
    have htM : t ≤ m := by
      have htwoe : 1 ≤ 2 * e := by omega
      calc
        t = 1 * t := by simp
        _ ≤ (2 * e) * t := Nat.mul_le_mul_right t htwoe
        _ = 2 * e * t := by ring
        _ ≤ m := hEt
    omega
  have hBExp' : a * (m + 1 + t) ≤ 3 * a * m := by
    calc
      a * (m + 1 + t) ≤ a * (3 * m) := Nat.mul_le_mul_left a hBExp
      _ = 3 * a * m := by ring
  have hBpow :
      B ^ (a * (m + 1 + t)) ≤ (B ^ (3 * a)) ^ m := by
    calc
      B ^ (a * (m + 1 + t)) ≤ B ^ (3 * a * m) :=
        pow_le_pow_right₀ (by dsimp [B]; norm_num) hBExp'
      _ = (B ^ (3 * a)) ^ m := by rw [pow_mul]
  have h2pow : (2 : ℝ) ^ (m * b) = ((2 : ℝ) ^ b) ^ m := by
    calc
      (2 : ℝ) ^ (m * b) = (2 : ℝ) ^ (b * m) := by rw [Nat.mul_comm]
      _ = ((2 : ℝ) ^ b) ^ m := by rw [pow_mul]
  have hDmPowStrict : D ^ m < (m : ℝ) ^ m :=
    pow_lt_pow_left₀ hDm_strict (by positivity) (by omega)
  have hGap :
      A * B ^ (a * (m + 1 + t)) * (m : ℝ) ^ (e * a * (m + 1 + t)) *
          (2 : ℝ) ^ (m * b) < (m : ℝ) ^ ((a * m - 1) * b) := by
    calc
      A * B ^ (a * (m + 1 + t)) * (m : ℝ) ^ (e * a * (m + 1 + t)) *
            (2 : ℝ) ^ (m * b)
          ≤ (m : ℝ) * B ^ (a * (m + 1 + t)) *
              (m : ℝ) ^ (e * a * (m + 1 + t)) * (2 : ℝ) ^ (m * b) := by
        gcongr
      _ ≤ (m : ℝ) * ((B ^ (3 * a)) ^ m) *
              (m : ℝ) ^ (e * a * (m + 1 + t)) * (2 : ℝ) ^ (m * b) := by
        gcongr
      _ = (m : ℝ) * (D ^ m) *
              (m : ℝ) ^ (e * a * (m + 1 + t)) := by
        dsimp [D]
        rw [mul_pow, h2pow]
        ring
      _ < (m : ℝ) * (m : ℝ) ^ m *
              (m : ℝ) ^ (e * a * (m + 1 + t)) := by
        gcongr
      _ = (m : ℝ) ^ (e * a * (m + 1 + t)) * (m : ℝ) ^ (m + 1) := by
        rw [← pow_add]
        ring
      _ ≤ (m : ℝ) ^ (e * a * (m + 1 + t)) *
              (m : ℝ) ^ (m + 1) := by rfl
      _ ≤ (m : ℝ) ^ ((a * m - 1) * b) := hExpBase
  have hNpow :
      ((n : ℝ) * (q : ℝ) ^ t) ^ a ≤
        A * B ^ (a * (m + 1 + t)) *
          (m : ℝ) ^ (e * a * (m + 1 + t)) := by
    calc
      ((n : ℝ) * (q : ℝ) ^ t) ^ a ≤
          ((2 * C) * B ^ (m + 1 + t) *
            (m : ℝ) ^ (e * (m + 1 + t))) ^ a :=
        pow_le_pow_left₀ (by positivity) hNBound a
      _ = (2 * C) ^ a * (B ^ (m + 1 + t)) ^ a *
            ((m : ℝ) ^ (e * (m + 1 + t))) ^ a := by
        rw [mul_pow, mul_pow]
      _ = A * B ^ (a * (m + 1 + t)) *
          (m : ℝ) ^ (e * a * (m + 1 + t)) := by
        dsimp [A]
        rw [← pow_mul, ← pow_mul]
        ring
  have hNpow' :
      ((n : ℝ) * (q : ℝ) ^ t) ^ a * (2 : ℝ) ^ (m * b) <
        (m : ℝ) ^ ((a * m - 1) * b) := by
    calc
      ((n : ℝ) * (q : ℝ) ^ t) ^ a * (2 : ℝ) ^ (m * b) ≤
          (A * B ^ (a * (m + 1 + t)) *
            (m : ℝ) ^ (e * a * (m + 1 + t))) * (2 : ℝ) ^ (m * b) :=
        mul_le_mul_of_nonneg_right hNpow (by positivity)
      _ < (m : ℝ) ^ ((a * m - 1) * b) := hGap
  let K : ℝ := (Nat.choose (m + d) m : ℝ)
  have hdSucc : d + 1 = m ^ e := by
    dsimp [d]
    have hpowPos : 0 < m ^ e := pow_pos (by omega) _
    omega
  have hchooseNat :
      m ^ (e * m) ≤ Nat.factorial m * Nat.choose (m + d) m := by
    have hdesc := Nat.pow_sub_le_descFactorial (m + d) m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hsub : m + d + 1 - m = d + 1 := by omega
    calc
      m ^ (e * m) = (m ^ e) ^ m := by rw [pow_mul]
      _ = (d + 1) ^ m := by rw [hdSucc]
      _ = (m + d + 1 - m) ^ m := by rw [hsub]
      _ ≤ Nat.factorial m * Nat.choose (m + d) m := hdesc
  have hchooseUpper :
      Nat.factorial m * Nat.choose (m + d) m ≤
        m ^ m * Nat.choose (m + d) m :=
    Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
  have hKlowerNat : m ^ (a * m) ≤ Nat.choose (m + d) m := by
    have hprod := hchooseNat.trans hchooseUpper
    have hea : e = a + 1 := by
      dsimp [a]
      omega
    have hexp : e * m = m + a * m := by
      rw [hea]
      ring
    have hprod' :
        m ^ m * m ^ (a * m) ≤ m ^ m * Nat.choose (m + d) m := by
      rwa [hexp, pow_add] at hprod
    exact Nat.le_of_mul_le_mul_left hprod' (pow_pos (by omega) _)
  have hKlower : (m : ℝ) ^ (a * m) ≤ K := by
    dsimp [K]
    exact_mod_cast hKlowerNat
  have hKone : (1 : ℝ) ≤ K := by
    have hpos : 0 < Nat.choose (m + d) m := Nat.choose_pos (Nat.le_add_right m d)
    have hone : 1 ≤ Nat.choose (m + d) m := hpos
    dsimp [K]
    exact_mod_cast hone
  have hExpK : (a * m - 1) * b ≤ a * m * b :=
    Nat.mul_le_mul_right b (Nat.sub_le (a * m) 1)
  have hToK : (m : ℝ) ^ ((a * m - 1) * b) ≤ K ^ b := by
    calc
      (m : ℝ) ^ ((a * m - 1) * b) ≤ (m : ℝ) ^ (a * m * b) :=
        pow_le_pow_right₀ hmR hExpK
      _ = ((m : ℝ) ^ (a * m)) ^ b := by rw [pow_mul]
      _ ≤ K ^ b := pow_le_pow_left₀ (by positivity) hKlower b
  have hTwoOne : (1 : ℝ) ≤ (2 : ℝ) ^ (m * b) := one_le_pow₀ (by norm_num)
  let N : ℝ := (n : ℝ) * (q : ℝ) ^ t
  have hNaK : N ^ a < K ^ b := by
    calc
      N ^ a ≤ N ^ a * (2 : ℝ) ^ (m * b) := by
        exact le_mul_of_one_le_right (by positivity) hTwoOne
      _ < (m : ℝ) ^ ((a * m - 1) * b) := by simpa [N] using hNpow'
      _ ≤ K ^ b := hToK
  have haPosR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hNeq : N = (N ^ a) ^ ((a : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNnonneg,
      mul_inv_cancel₀ haPosR.ne', Real.rpow_one]
  have hKeq :
      (K ^ b) ^ ((a : ℝ)⁻¹) = K ^ ((b : ℝ) / (a : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans (by norm_num) hKone)]
    congr 1
  have hRoot :
      N < K ^ ((b : ℝ) / (a : ℝ)) := by
    calc
      N = (N ^ a) ^ ((a : ℝ)⁻¹) := hNeq
      _ < (K ^ b) ^ ((a : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by positivity) hNaK (inv_pos.mpr haPosR)
      _ = K ^ ((b : ℝ) / (a : ℝ)) := hKeq
  have hExponent : (b : ℝ) / (a : ℝ) < c := by
    have haCast : (a : ℝ) = (e : ℝ) - 1 := by
      dsimp [a]
      rw [Nat.cast_sub (by omega : 1 ≤ e)]
      norm_num
    have hbCast : (b : ℝ) = (e : ℝ) + 2 := by
      dsimp [b]
      norm_num
    rwa [haCast, hbCast]
  have hRate : N < K ^ c :=
    hRoot.trans_le (Real.rpow_le_rpow_of_exponent_le hKone hExponent.le)
  simpa [N, m, d, t, K] using hRate


/-- **Goldreich–Sudan §§3.3–3.4, Part 2 parameters.** For every `c > 1` there is `e > 1` such that
for every `0 < γ < 1`, eventually in `h`, one field `GF(2^{k''})` with
`8192 (h²)^e ≤ |F| < 16384 (h²)^e` works for every `m ∈ [h², 2h²]`: there are `n > 0` lines in
`F^m` for which the truncated tester satisfies `RejectsFar` with constant `1/4096` and slack `γ`,
at most a `γ/10` fraction of points is uncovered, distinct messages have binary encodings at
relative distance at least `1/4`, and the binary output length is below `K₂^c`, where
`K₂ = choose(m+d, m) * k''` is the binary message length. Local testability of the binary code
is not part of this statement. -/
theorem exists_parameter_two_paperScale_good_binary_rate
    (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ᶠ h : ℕ in Filter.atTop,
        ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
          letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
          8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
            Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
            100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
            ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
              ∀ m : ℕ, h ^ 2 ≤ m → m ≤ 2 * h ^ 2 →
                ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') m,
                  (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                      (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
                    Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1))) → GaloisField 2 k'',
                      x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => x (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => y (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))) ∧
                    (Fintype.card
                      ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                        (Fin k'' → ZMod 2)) : ℝ) <
                    ((Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k'' : ℕ) : ℝ) ^ c := by
  have hdelta : 0 < c - 1 := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 / (c - 1) < N := exists_nat_gt (3 / (c - 1))
  let e : ℕ := N + 2
  have he : 1 < e := by dsimp [e]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfrac : 3 / ((N : ℝ) + 1) < c - 1 := by
    apply (div_lt_iff₀ hNpos).2
    have hmul := (div_lt_iff₀ hdelta).1 hN
    nlinarith
  have hmargin : ((e : ℝ) + 2) / ((e : ℝ) - 1) < c := by
    have heCast : (e : ℝ) = (N : ℝ) + 2 := by dsimp [e]; norm_num
    rw [heCast]
    have hden : (N : ℝ) + 2 - 1 = (N : ℝ) + 1 := by ring
    rw [hden]
    have hsplit : ((N : ℝ) + 2 + 2) / ((N : ℝ) + 1) =
        1 + 3 / ((N : ℝ) + 1) := by
      field_simp
      ring
    rw [hsplit]
    linarith
  refine ⟨e, he, ?_⟩
  intro γ hγ hγ1
  have hC : 0 < 320 / γ := by positivity
  filter_upwards
      [eventually_binary_output_rate_dimension_window c (320 / γ) hC e he hmargin,
        eventually_galoisField_parameter_two_paperScale_good_truncTester
          e he γ hγ hγ1,
        Filter.eventually_ge_atTop 2] with h hrate hselector hhTwo
  obtain ⟨k'', hk'', hqLower, hqUpper, _hinner, _hsize, _hdegree, hdimensions⟩ := hselector
  letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  have hinner : 100000 * (2 * e + 1) ^ 3 ≤
      Fintype.card (GaloisField 2 k'') := _hinner
  have hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e) := _hdegree
  refine ⟨k'', hk'', hqLower, hqUpper, hinner, hdegree, ?_⟩
  intro m hmLower hmUpper
  obtain ⟨n, hnpos, htruncOne, _hnLower, hnUpper, R, hR, huncovered, hregular⟩ :=
    hdimensions m hmLower
  refine ⟨n, hnpos, R, hR, huncovered, ?_, ?_⟩
  · intro x y hxy
    have hfield : (8192 : ℝ) * ((h ^ 2) ^ e - 1 : ℕ) ≤
        Fintype.card (GaloisField 2 k'') := by
      have hnat := (Nat.mul_le_mul_left 8192 (Nat.sub_le ((h ^ 2) ^ e) 1)).trans hqLower
      exact_mod_cast hnat
    have hsmall : 4 * (2 * e) ≤ Fintype.card (GaloisField 2 k'') := by
      have hscale : 4 * (2 * e) ≤ 100000 * (2 * e + 1) ^ 3 := by
        nlinarith only [Nat.zero_le e, Nat.zero_le (e ^ 2), Nat.zero_le (e ^ 3)]
      exact hscale.trans hinner
    exact binaryMessage_relativeDistance_ge_of_exceptionalIncidence
      (gfBasis k'' hk'') hdegree R (γ / 10) (by linarith) hnpos hfield hsmall hregular x y hxy
  have hm2 : 2 ≤ m := by
    calc
      2 ≤ h := hhTwo
      _ ≤ h ^ 2 := by nlinarith
      _ ≤ m := hmLower
  have hcore := hrate m (Fintype.card (GaloisField 2 k'')) n hmLower hmUpper hm2
    hqLower hqUpper htruncOne hnUpper
  have hcard :
      (Fintype.card
          ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
            (Fin k'' → ZMod 2)) : ℝ) =
        (n : ℝ) * (Fintype.card (GaloisField 2 k'') : ℝ) ^ (2 * e * h + 1) := by
    rw [card_binaryIndex_eq_field_power (gfBasis k'' hk'')]
    push_cast
    rfl
  have hkOne : 1 ≤ k'' := Nat.one_le_iff_ne_zero.mpr hk''
  have hmsgBase :
      (Nat.choose (m + ((h ^ 2) ^ e - 1)) m : ℝ) ≤
        ((Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k'' : ℕ) : ℝ) := by
    have hnat := Nat.mul_le_mul_left
      (Nat.choose (m + ((h ^ 2) ^ e - 1)) m) hkOne
    have hnat' :
        Nat.choose (m + ((h ^ 2) ^ e - 1)) m ≤
          Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k'' := by
      simpa using hnat
    exact_mod_cast hnat'
  rw [hcard]
  exact hcore.trans_le (Real.rpow_le_rpow (by positivity) hmsgBase (by linarith))


end

end
end PCP.GoldreichSudan
