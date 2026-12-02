import Slice.Harmonic.MeasureComparison
import Invariance.FKMW.Applications.Defs

/-!
# Lemma 3.4 (measures close) for arbitrary patterns

Lemma 3.4 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*: for
`coords ⊆ [n]` with `|coords| = J`, `J² ≤ n` and `B ⊆ coords`, the slice probability of the
pattern `S ∩ coords = B` differs from the product probability `p^{|B|}(1-p)^{J-|B|}` by at most
`J²/(2p(1-p)n)` times the latter (`measures_close_pattern`); summing over patterns gives the same
bound for every event depending only on `S ∩ coords` (`measures_close_events`).

**Constant.** The paper states the constant with denominator `4`; this is false
(take `n → ∞`, `r = J = 3`: the ratio tends to `2/9`, so the relative error tends to `7/9 > 3/4`;
`ERRATA.md` E126). The proof below gives the denominator `2`, the same correction as
`Slice.measures_close`, which treats only the all-ones pattern.
-/

open _root_.Finset

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators

noncomputable section

lemma prod_one_sub_bounds (m : ℕ) (x : ℕ → ℝ) (h : ∀ i, i < m → 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ ∏ i ∈ range m, (1 - x i) ∧ ∏ i ∈ range m, (1 - x i) ≤ 1 ∧
      1 - ∑ i ∈ range m, x i ≤ ∏ i ∈ range m, (1 - x i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h' : ∀ i, i < m → 0 ≤ x i ∧ x i ≤ 1 := fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨h0, h1, h2⟩ := ih h'
    obtain ⟨hx0, hx1⟩ := h m (Nat.lt_succ_self m)
    rw [prod_range_succ, sum_range_succ]
    refine ⟨mul_nonneg h0 (by linarith), ?_, ?_⟩
    · nlinarith
    · nlinarith

lemma sum_range_cast_le (m : ℕ) : ∑ i ∈ range m, (i : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ]; push_cast; nlinarith

lemma prod_frac_bounds (m N : ℕ) (hN : 0 < N) (hm : m ≤ N) :
    0 ≤ ∏ i ∈ range m, (1 - (i : ℝ) / N) ∧ ∏ i ∈ range m, (1 - (i : ℝ) / N) ≤ 1 ∧
      1 - (m : ℝ) ^ 2 / (2 * N) ≤ ∏ i ∈ range m, (1 - (i : ℝ) / N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h0, h1, h2⟩ := prod_one_sub_bounds m (fun i => (i : ℝ) / N) (by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNp]; exact_mod_cast (hi.le.trans hm))
  refine ⟨h0, h1, le_trans ?_ h2⟩
  rw [← sum_div]
  have := sum_range_cast_le m
  have h3 : (∑ i ∈ range m, (i : ℝ)) / N ≤ (m : ℝ) ^ 2 / 2 / N := by gcongr
  have : (m : ℝ) ^ 2 / 2 / N = (m : ℝ) ^ 2 / (2 * N) := by field_simp
  linarith

lemma lower_aux (b c u v : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) :
    b ^ 2 / (2 * u) + c ^ 2 / (2 * v) ≤ (b + c) ^ 2 * (u + v) / (2 * u * v) := by
  have : (b + c) ^ 2 * (u + v) / (2 * u * v) - (b ^ 2 / (2 * u) + c ^ 2 / (2 * v)) =
      ((b + c) ^ 2 * (u + v) - b ^ 2 * v - c ^ 2 * u) / (2 * u * v) := by
    field_simp; ring
  have h2 : 0 ≤ ((b + c) ^ 2 * (u + v) - b ^ 2 * v - c ^ 2 * u) / (2 * u * v) := by
    apply div_nonneg _ (by positivity)
    have : (b + c) ^ 2 * (u + v) - b ^ 2 * v - c ^ 2 * u =
        b ^ 2 * u + c ^ 2 * v + 2 * b * c * (u + v) := by ring
    rw [this]; positivity
  linarith

lemma upper_aux (J u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    J ^ 2 / (u + v) ≤ J ^ 2 * (u + v) / (2 * u * v) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * u * v ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg (u - v), mul_pos hu hv]
  nlinarith [sq_nonneg J, mul_le_mul_of_nonneg_left this (sq_nonneg J)]

lemma ratio_core (b c r n : ℕ) (hr : 0 < r) (hrn : r < n) (hb : b ≤ r) (hc : c ≤ n - r)
    (hJ : (b + c) ^ 2 ≤ n) :
    |(∏ i ∈ range b, (1 - (i : ℝ) / r)) * (∏ i ∈ range c, (1 - (i : ℝ) / ((n - r : ℕ) : ℝ))) /
        (∏ i ∈ range (b + c), (1 - (i : ℝ) / n)) - 1| ≤
      ((b + c : ℕ) : ℝ) ^ 2 * n / (2 * r * (n - r : ℕ)) := by
  have hn : 0 < n := by omega
  have hnr : 0 < n - r := by omega
  have hJn : b + c ≤ n := le_trans (Nat.le_self_pow two_ne_zero _) hJ
  obtain ⟨a0, a1, a2⟩ := prod_frac_bounds b r hr hb
  obtain ⟨b0, b1, b2⟩ := prod_frac_bounds c (n - r) hnr hc
  obtain ⟨d0, d1, d2⟩ := prod_frac_bounds (b + c) n hn hJn
  set A := ∏ i ∈ range b, (1 - (i : ℝ) / r)
  set B := ∏ i ∈ range c, (1 - (i : ℝ) / ((n - r : ℕ) : ℝ))
  set D := ∏ i ∈ range (b + c), (1 - (i : ℝ) / n)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnrR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast hnr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hJR : ((b + c : ℕ) : ℝ) ^ 2 ≤ n := by exact_mod_cast hJ
  have hnv : (n : ℝ) = r + ((n - r : ℕ) : ℝ) := by rw [Nat.cast_sub hrn.le]; ring
  have hD : 1 / 2 ≤ D := by
    have : ((b + c : ℕ) : ℝ) ^ 2 / (2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hDpos : 0 < D := by linarith
  have hAB0 : 0 ≤ A * B := mul_nonneg a0 b0
  have hAB1 : A * B ≤ 1 := by nlinarith
  rw [abs_le]
  constructor
  · have h1 : A * B / D - 1 ≥ A * B - 1 := by
      have : A * B ≤ A * B / D := by
        rw [le_div_iff₀ hDpos]; nlinarith
      linarith
    have h2 : A * B ≥ 1 - (b : ℝ) ^ 2 / (2 * r) - (c : ℝ) ^ 2 / (2 * ((n - r : ℕ) : ℝ)) := by
      nlinarith
    have h3 := lower_aux b c r ((n - r : ℕ) : ℝ) (by positivity) (by positivity) hrR hnrR
    rw [← hnv] at h3
    push_cast at h3 ⊢
    linarith
  · have h1 : A * B / D - 1 ≤ 2 * (1 - D) := by
      rw [div_sub_one hDpos.ne', div_le_iff₀ hDpos]
      nlinarith
    have h2 : 1 - D ≤ ((b + c : ℕ) : ℝ) ^ 2 / (2 * n) := by linarith
    have h3 := upper_aux ((b + c : ℕ) : ℝ) r ((n - r : ℕ) : ℝ) hrR hnrR
    rw [← hnv] at h3
    have : 2 * (1 - D) ≤ ((b + c : ℕ) : ℝ) ^ 2 / n := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)
      calc 2 * (1 - D) ≤ 2 * (((b + c : ℕ) : ℝ) ^ 2 / (2 * n)) := this
        _ = _ := by field_simp
    linarith

lemma choose_descFactorial_identity {n r b c : ℕ} (hb : b ≤ r) (hc : c ≤ n - r) (hrn : r ≤ n) :
    n.choose r * r.descFactorial b * (n - r).descFactorial c =
      (n - (b + c)).choose (r - b) * n.descFactorial (b + c) := by
  set s := r - b with hs
  set t := n - r - c with ht
  have hJn : b + c ≤ n := by omega
  have hm : n - (b + c) = s + t := by omega
  have h1 : s.factorial * r.descFactorial b = r.factorial := by
    have := Nat.factorial_mul_descFactorial hb; simpa [hs] using this
  have h2 : t.factorial * (n - r).descFactorial c = (n - r).factorial := by
    have := Nat.factorial_mul_descFactorial hc; simpa [ht] using this
  have h3 : (n - (b + c)).factorial * n.descFactorial (b + c) = n.factorial :=
    Nat.factorial_mul_descFactorial hJn
  have h4 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrn
  have h5 : (s + t).choose s * s.factorial * t.factorial = (s + t).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show s ≤ s + t by omega)
    simpa using this
  have hpos : 0 < s.factorial * t.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc n.choose r * r.descFactorial b * (n - r).descFactorial c * (s.factorial * t.factorial)
      = n.choose r * (s.factorial * r.descFactorial b) *
          (t.factorial * (n - r).descFactorial c) := by ring
    _ = n.factorial := by rw [h1, h2, ← h4]
    _ = (n - (b + c)).factorial * n.descFactorial (b + c) := h3.symm
    _ = (s + t).choose s * s.factorial * t.factorial * n.descFactorial (b + c) := by
        rw [hm, h5]
    _ = (n - (b + c)).choose (r - b) * n.descFactorial (b + c) *
          (s.factorial * t.factorial) := by rw [hm]; ring

lemma descFactorial_cast_eq (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    (N.descFactorial k : ℝ) = (N : ℝ) ^ k * ∏ i ∈ range k, (1 - (i : ℝ) / N) := by
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have : ∀ i ∈ range k, (((N - i : ℕ)) : ℝ) = (N : ℝ) * (1 - (i : ℝ) / N) := by
    intro i hi
    have : i ≤ N := (mem_range.1 hi).le.trans hk
    rw [Nat.cast_sub this]; field_simp
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]

/-- The slice probability `C(n-(b+c), r-b)/C(n,r)` of a pattern with `b` ones and `c` zeros, written
as `(r/n)^b ((n-r)/n)^c` times a ratio of falling-factorial correction products. -/
lemma pattern_ratio_eq (b c r n : ℕ) (hr : 0 < r) (hrn : r < n) (hb : b ≤ r) (hc : c ≤ n - r)
    (hJn : b + c ≤ n) :
    (Nat.choose (n - (b + c)) (r - b) : ℝ) / (Nat.choose n r : ℝ) =
      (((r : ℝ) / n) ^ b * ((((n - r : ℕ) : ℝ)) / n) ^ c) *
        ((∏ i ∈ range b, (1 - (i : ℝ) / r)) *
            (∏ i ∈ range c, (1 - (i : ℝ) / ((n - r : ℕ) : ℝ))) /
          (∏ i ∈ range (b + c), (1 - (i : ℝ) / n))) := by
  have hn : 0 < n := by omega
  have hnr : 0 < n - r := by omega
  have hid := choose_descFactorial_identity hb hc hrn.le
  have hidR : (n.choose r : ℝ) * (r.descFactorial b : ℝ) * ((n - r).descFactorial c : ℝ) =
      ((n - (b + c)).choose (r - b) : ℝ) * (n.descFactorial (b + c) : ℝ) := by exact_mod_cast hid
  rw [descFactorial_cast_eq r b hr hb, descFactorial_cast_eq (n - r) c hnr hc,
    descFactorial_cast_eq n (b + c) hn hJn] at hidR
  have hCn : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD : (∏ i ∈ range (b + c), (1 - (i : ℝ) / n)) ≠ 0 := by
    intro h0
    have := descFactorial_cast_eq n (b + c) hn hJn
    have hpos : 0 < n.descFactorial (b + c) := by
      rw [Nat.descFactorial_eq_prod_range]
      exact Finset.prod_pos (fun i hi => by have := mem_range.1 hi; omega)
    rw [h0, mul_zero] at this
    have : (0 : ℝ) < (n.descFactorial (b + c) : ℝ) := by exact_mod_cast hpos
    linarith
  rw [div_eq_iff hCn.ne']
  set A := ∏ i ∈ range b, (1 - (i : ℝ) / r)
  set B := ∏ i ∈ range c, (1 - (i : ℝ) / ((n - r : ℕ) : ℝ))
  set D := ∏ i ∈ range (b + c), (1 - (i : ℝ) / n)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnrR : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hnr.ne'
  have hpow : (n : ℝ) ^ (b + c) = (n : ℝ) ^ b * (n : ℝ) ^ c := pow_add _ _ _
  rw [hpow] at hidR
  have hX : (n : ℝ) ^ b * (n : ℝ) ^ c ≠ 0 := by positivity
  have hmain : (Nat.choose (n - (b + c)) (r - b) : ℝ) * D =
      (((r : ℝ) / n) ^ b * (((n - r : ℕ) : ℝ) / n) ^ c) * (A * B) * (n.choose r : ℝ) := by
    calc (Nat.choose (n - (b + c)) (r - b) : ℝ) * D
        = ((Nat.choose (n - (b + c)) (r - b) : ℝ) * (n : ℝ) ^ b * (n : ℝ) ^ c * D) /
            ((n : ℝ) ^ b * (n : ℝ) ^ c) := by field_simp
      _ = ((n.choose r : ℝ) * (r : ℝ) ^ b * A * ((n - r : ℕ) : ℝ) ^ c * B) /
            ((n : ℝ) ^ b * (n : ℝ) ^ c) := by
          rw [div_left_inj' hX]; linarith [hidR]
      _ = _ := by rw [div_pow, div_pow]; field_simp
  field_simp
  linarith [hmain]

/-- Lemma 3.4 for one pattern: if `|coords|² ≤ n` and `B ⊆ coords`, the slice probability of
`S ∩ coords = B` differs from `p^{|B|}(1-p)^{|coords|-|B|}` by at most `|coords|²/(2p(1-p)n)`
times the latter. -/
theorem measures_close_pattern {n r : ℕ} (hn : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) {coords B : Finset (Fin n)} (hB : B ⊆ coords)
    (hJ : coords.card ^ 2 ≤ n) :
    |avg (fun S : Slice n r => if S.1 ∩ coords = B then (1 : ℝ) else 0) -
        p ^ B.card * (1 - p) ^ (coords.card - B.card)| ≤
      ((coords.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) *
        (p ^ B.card * (1 - p) ^ (coords.card - B.card)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_pos : 0 < r := by
    have : 0 < (r : ℝ) / n := hp ▸ hp0
    have : (0 : ℝ) < r := by
      by_contra h
      have h' : (r : ℝ) ≤ 0 := not_lt.1 h
      have : (r : ℝ) = 0 := le_antisymm h' (Nat.cast_nonneg r)
      simp [this] at *
    exact_mod_cast this
  have hrn : r < n := by
    have : (r : ℝ) / n < 1 := hp ▸ hp1
    rw [div_lt_one hnR] at this
    exact_mod_cast this
  set J := coords.card with hJdef
  set b := B.card with hbdef
  have hbJ : b ≤ J := Finset.card_le_card hB
  obtain ⟨c, hc⟩ : ∃ c, J = b + c := ⟨J - b, by omega⟩
  have hcJ : J - b = c := by omega
  have hJn : J ≤ n := le_trans (Nat.le_self_pow two_ne_zero _) hJ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hnrR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - r by omega)
  have hnv : (n : ℝ) = r + ((n - r : ℕ) : ℝ) := by rw [Nat.cast_sub hrn.le]; ring
  have hp' : p = (r : ℝ) / n := hp
  have h1p : 1 - p = ((n - r : ℕ) : ℝ) / n := by
    rw [hp']; field_simp; linarith
  have hT : (J : ℝ) ^ 2 / (2 * p * (1 - p) * n) = (J : ℝ) ^ 2 * n / (2 * r * ((n - r : ℕ) : ℝ)) := by
    rw [h1p, hp']; field_simp
  have hμ : p ^ b * (1 - p) ^ (J - b) = ((r : ℝ) / n) ^ b * (((n - r : ℕ) : ℝ) / n) ^ c := by
    rw [hcJ, h1p, hp']
  have hμnn : 0 ≤ p ^ b * (1 - p) ^ (J - b) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  rw [hT, hμ]
  set M : ℝ := ((r : ℝ) / n) ^ b * (((n - r : ℕ) : ℝ) / n) ^ c with hM
  have hMnn : 0 ≤ M := by positivity
  set T' : ℝ := (J : ℝ) ^ 2 * n / (2 * r * ((n - r : ℕ) : ℝ)) with hT'
  have hTpos : 0 < 2 * (r : ℝ) * ((n - r : ℕ) : ℝ) := by positivity
  -- when the slice probability vanishes the claim is `T' ≥ 1`
  have hzero : ∀ ν : ℝ, ν = 0 → 1 ≤ T' → |ν - M| ≤ T' * M := by
    intro ν hν hT1
    rw [hν, zero_sub, abs_neg, abs_of_nonneg hMnn]
    nlinarith
  rcases lt_or_ge r b with hbr | hbr
  · have h0 : avg (fun S : Slice n r => if S.1 ∩ coords = B then (1 : ℝ) else 0) = 0 := by
      have : (fun S : Slice n r => if S.1 ∩ coords = B then (1 : ℝ) else 0) = fun _ => 0 := by
        funext S
        rw [ite_eq_right_iff]
        intro h
        exfalso
        have hsub : B ⊆ S.1 := by rw [← h]; exact Finset.inter_subset_left
        have := Finset.card_le_card hsub
        rw [S.2] at this
        omega
      rw [this]; simp only [avg, Finset.sum_const_zero, zero_div]
    refine hzero _ h0 ?_
    have hJr : (r : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ J)
    have hnr_le : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    rw [hT', le_div_iff₀ hTpos]
    have : 2 * (r : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul this hnr_le hnrR.le (sq_nonneg (J : ℝ))
    linarith [h2]
  · have hind : (fun S : Slice n r => if S.1 ∩ coords = B then (1 : ℝ) else 0) =
        fun S : Slice n r => if B ⊆ S.1 ∧ Disjoint S.1 (coords \ B) then (1 : ℝ) else 0 := by
      funext S
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        refine ⟨by rw [← h]; exact Finset.inter_subset_left, ?_⟩
        rw [Finset.disjoint_left]
        intro x hxS hx
        rw [Finset.mem_sdiff] at hx
        apply hx.2
        rw [← h]; exact Finset.mem_inter.2 ⟨hxS, hx.1⟩
      · rintro ⟨hBS, hdis⟩
        ext x
        rw [Finset.mem_inter]
        constructor
        · rintro ⟨hxS, hxc⟩
          by_contra hxB
          exact (Finset.disjoint_left.1 hdis hxS) (Finset.mem_sdiff.2 ⟨hxc, hxB⟩)
        · intro hxB
          exact ⟨hBS hxB, hB hxB⟩
    have hν : avg (fun S : Slice n r => if S.1 ∩ coords = B then (1 : ℝ) else 0) =
        (Nat.choose (n - (b + c)) (r - b) : ℝ) / (Nat.choose n r : ℝ) := by
      have hcs : (coords \ B).card = c := by
        rw [Finset.card_sdiff_of_subset hB]; omega
      rw [hind, avg_indicator_subset_disjoint B (coords \ B) Finset.disjoint_sdiff hbr, hcs]
    rw [hν]
    rcases lt_or_ge (n - r) c with hcn | hcn
    · have hch : Nat.choose (n - (b + c)) (r - b) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hch]
      refine hzero _ (by simp) ?_
      have hJr : ((n - r : ℕ) : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast (by omega : n - r + 1 ≤ J)
      have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
      rw [hT', le_div_iff₀ hTpos]
      have : 2 * ((n - r : ℕ) : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
      have h2 := mul_le_mul this hr_le hrR.le (sq_nonneg (J : ℝ))
      linarith [h2]
    · rw [pattern_ratio_eq b c r n hr_pos hrn hbr hcn (by omega)]
      have hcore := ratio_core b c r n hr_pos hrn hbr hcn (by rw [← hc]; exact hJ)
      have : ∀ x : ℝ, |M * x - M| = M * |x - 1| := by
        intro x
        rw [show M * x - M = M * (x - 1) by ring, abs_mul, abs_of_nonneg hMnn]
      rw [this]
      have hJc : ((b + c : ℕ) : ℝ) = (J : ℝ) := by rw [← hc]
      rw [hJc] at hcore
      calc M * _ ≤ M * T' := mul_le_mul_of_nonneg_left hcore hMnn
        _ = T' * M := by ring


lemma avg_sum_finset_apps {α : Type*} [Fintype α] (s : Finset ι) (g : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  classical
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm]

/-- **Lemma 3.4** (events depending on the coordinates in `coords`). `A` is the set of
admissible patterns `S ∩ coords`; with `μ_p(A) = ∑_{B ∈ A} p^{|B|} (1-p)^{J-|B|}`, the slice
probability of the event is within `J²/(2p(1-p)n) · μ_p(A)` of `μ_p(A)`. -/
theorem measures_close_events {n r : ℕ} (hn : 0 < n) {p : ℝ} (hp : p = (r : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) {coords : Finset (Fin n)} (hJ : coords.card ^ 2 ≤ n)
    (A : Finset (Finset (Fin n))) (hA : ∀ B ∈ A, B ⊆ coords) :
    |avg (fun S : Slice n r => if S.1 ∩ coords ∈ A then (1 : ℝ) else 0) -
        ∑ B ∈ A, p ^ B.card * (1 - p) ^ (coords.card - B.card)| ≤
      ((coords.card : ℝ) ^ 2 / (2 * p * (1 - p) * n)) *
        ∑ B ∈ A, p ^ B.card * (1 - p) ^ (coords.card - B.card) := by
  classical
  have hind : (fun S : Slice n r => if S.1 ∩ coords ∈ A then (1 : ℝ) else 0) =
      fun S : Slice n r => ∑ B ∈ A, (if S.1 ∩ coords = B then (1 : ℝ) else 0) := by
    funext S
    rw [Finset.sum_ite_eq]
  rw [hind, avg_sum_finset_apps, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B hB => ?_)
  exact measures_close_pattern hn hp hp0 hp1 (hA B hB) hJ

end

end Applications

end

end Invariance.FKMW
