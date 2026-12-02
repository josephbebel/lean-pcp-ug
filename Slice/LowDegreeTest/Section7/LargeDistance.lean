import Slice.LowDegreeTest.Lemma61.Assembly

/-!
# Section 7: equation (20), the large distance step

Equation (20) of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing
Over Boolean Slices* (ECCC TR26-152). The contrapositive of Lemma 6.1, in its corrected form
(`ERRATA.md` E221), says that a function far from degree `d` has few good edge restrictions;
hence a uniformly random edge restriction is far from degree `d` with probability at least
`1 - 2t² / C(2n₀, 2)` (`equation20_badEdgeProbability_ge`). At the paper's parameters
`t = 20d`, `ε₀ = 2^(-20d)` the hypothesis of the corrected lemma follows from distance more than
`ε₁ = 2^(-(4d+8))` (`equation20_badEdgeProbability_ge_paperParameters`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- A uniformly sampled unordered pair of coordinates of `Fin (2 * n)`, the edge of a Section 7
edge restriction. Mathlib's `Equiv.Perm.finPairsLT` stores the larger endpoint first, so the
restrictions below read the endpoints in the opposite order. -/
abbrev Section7EdgeSample (n : ℕ) :=
  ↥(Equiv.Perm.finPairsLT (2 * n))

lemma section7EdgeSample_order {n : ℕ} (e : Section7EdgeSample n) :
    e.1.2 < e.1.1 :=
  Equiv.Perm.mem_finPairsLT.mp e.2

/-- There are `C(2n, 2)` edge samples, the denominator of the paper's edge probabilities. -/
@[simp]
lemma card_section7EdgeSample (n : ℕ) :
    Fintype.card (Section7EdgeSample n) = (2 * n).choose 2 := by
  rw [Fintype.card_coe]
  simp only [Equiv.Perm.finPairsLT, Finset.card_sigma,
    Finset.card_attachFin, Finset.card_range]
  calc
    (∑ x : Fin (2 * n), x.val) =
        ∑ x ∈ Finset.range (2 * n), x :=
      Fin.sum_univ_eq_sum_range (fun x : ℕ => x) (2 * n)
    _ = (2 * n) * (2 * n - 1) / 2 :=
      Finset.sum_range_id (2 * n)
    _ = (2 * n).choose 2 :=
      (Nat.choose_two_right (2 * n)).symm

/-- The good-edge density used by Lemma 6.1 is exactly the probability that a
uniform Section 7 edge restriction has degree distance at most `delta`. -/
lemma section7_goodEdgeProbability_eq
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n₀) (delta : ℝ)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    Probability.eventProb (fun e : Section7EdgeSample n₀ =>
      lemma61EdgeDegreeDistance (d := d) hn (fun z => f z.1 z.2)
          e.1.2 e.1.1 (ne_of_lt (section7EdgeSample_order e)) ≤ delta) =
      ((lemma61GoodOrderedEdges (d := d) hn delta
          (fun z => f z.1 z.2)).card : ℝ) /
        (((2 * n₀).choose 2 : ℕ) : ℝ) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div, card_section7EdgeSample]
  let source : Finset (Section7EdgeSample n₀) :=
    Finset.univ.filter (fun e =>
      lemma61EdgeDegreeDistance (d := d) hn (fun z => f z.1 z.2)
          e.1.2 e.1.1 (ne_of_lt (section7EdgeSample_order e)) ≤ delta)
  let target :=
    lemma61GoodOrderedEdges (d := d) hn delta (fun z => f z.1 z.2)
  have hcard : source.card = target.card := by
    exact Finset.card_bij'
      (fun (e : Section7EdgeSample n₀) _ => (e.1.2, e.1.1))
      (fun (e : Fin (2 * n₀) × Fin (2 * n₀)) he => by
        have horder : e.1 < e.2 := by
          change e ∈ lemma61GoodOrderedEdges (d := d) hn delta
            (fun z => f z.1 z.2) at he
          rcases (Finset.mem_filter.mp he).2 with ⟨horder, _⟩
          exact horder
        exact ⟨⟨e.2, e.1⟩, Equiv.Perm.mem_finPairsLT.mpr horder⟩)
      (by
        intro e he
        change (e.1.2, e.1.1) ∈
          lemma61GoodOrderedEdges (d := d) hn delta
            (fun z => f z.1 z.2)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change e ∈ Finset.univ.filter (fun e =>
          lemma61EdgeDegreeDistance (d := d) hn (fun z => f z.1 z.2)
              e.1.2 e.1.1
                (ne_of_lt (section7EdgeSample_order e)) ≤ delta) at he
        exact ⟨section7EdgeSample_order e, (Finset.mem_filter.mp he).2⟩)
      (by
        intro e he
        change (⟨⟨e.2, e.1⟩, _⟩ : Section7EdgeSample n₀) ∈
          Finset.univ.filter (fun e =>
            lemma61EdgeDegreeDistance (d := d) hn (fun z => f z.1 z.2)
                e.1.2 e.1.1
                  (ne_of_lt (section7EdgeSample_order e)) ≤ delta)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change e ∈ lemma61GoodOrderedEdges (d := d) hn delta
          (fun z => f z.1 z.2) at he
        rcases (Finset.mem_filter.mp he).2 with ⟨_, hgood⟩
        simpa using hgood)
      (by
        intro e _
        apply Subtype.ext
        cases e.1
        rfl)
      (by
        intro e _
        rfl)
  have hcast : (source.card : ℝ) = (target.card : ℝ) := by
    exact_mod_cast hcard
  simpa [source, target] using congrArg
    (fun x : ℝ => x / (((2 * n₀).choose 2 : ℕ) : ℝ)) hcast

/-- The contrapositive of the corrected Lemma 6.1 (`ERRATA.md` E221), as used in equation (20):
for `4(d + 2) ≤ n₀`, `d + 2 ≤ t ≤ n₀ / 4` and `0 ≤ delta ≤ (1 / 2)^(2d + 6)`, if
`1 / 2^(t-1) + delta · t · n₀ / (2n₀ - 1)` is less than the distance of `f` to degree `d`, then
the good edge restrictions make up a fraction less than `2t² / C(2n₀, 2)`. -/
theorem equation20_goodOrderedEdges_density_lt
    {n₁ n₀ d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 4 * (d + 2) ≤ n₀)
    (hdt : d + 2 ≤ t) (htn : t ≤ n₀ / 4)
    (delta : ℝ) (hdelta_nonneg : 0 ≤ delta)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (hfar :
      1 / (2 : ℝ) ^ (t - 1) +
          delta * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) <
        (mixedFunctionDistance (d := d) f : ℝ)) :
    ((lemma61GoodOrderedEdges (d := d) (by omega : 1 ≤ n₀) delta
          (fun z => f z.1 z.2)).card : ℝ) /
          (((2 * n₀).choose 2 : ℕ) : ℝ) <
      ((2 * t * t : ℕ) : ℝ) /
        (((2 * n₀).choose 2 : ℕ) : ℝ) := by
  by_contra hnot
  have hprob :
      ((2 * t * t : ℕ) : ℝ) /
          (((2 * n₀).choose 2 : ℕ) : ℝ) ≤
        ((lemma61GoodOrderedEdges (d := d) (by omega : 1 ≤ n₀) delta
            (fun z => f z.1 z.2)).card : ℝ) /
          (((2 * n₀).choose 2 : ℕ) : ℝ) :=
    le_of_not_gt hnot
  have hclose :=
    lemma61_corrected_distance_le
      hn hdt htn delta hdelta_nonneg hdelta
      (fun z => f z.1 z.2) hprob
  exact (not_lt_of_ge hclose) hfar

/-- Equation (20), with the corrected Lemma 6.1: under the hypotheses of
`equation20_goodOrderedEdges_density_lt`, a uniformly sampled edge restriction has distance
greater than `delta` from degree `d` with probability at least `1 - 2t² / C(2n₀, 2)`. -/
theorem equation20_badEdgeProbability_ge
    {n₁ n₀ d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 4 * (d + 2) ≤ n₀)
    (hdt : d + 2 ≤ t) (htn : t ≤ n₀ / 4)
    (delta : ℝ) (hdelta_nonneg : 0 ≤ delta)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (hfar :
      1 / (2 : ℝ) ^ (t - 1) +
          delta * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) <
        (mixedFunctionDistance (d := d) f : ℝ)) :
    1 - ((2 * t * t : ℕ) : ℝ) /
          (((2 * n₀).choose 2 : ℕ) : ℝ) ≤
      Probability.eventProb (fun e : Section7EdgeSample n₀ =>
        delta < lemma61EdgeDegreeDistance (d := d) (by omega : 1 ≤ n₀)
          (fun z => f z.1 z.2) e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))) := by
  have hgood := equation20_goodOrderedEdges_density_lt
    hn hdt htn delta hdelta_nonneg hdelta f hfar
  have hcardpos : 0 < Fintype.card (Section7EdgeSample n₀) := by
    rw [card_section7EdgeSample]
    exact Nat.choose_pos (by omega)
  let hnonempty : Nonempty (Section7EdgeSample n₀) :=
    Fintype.card_pos_iff.mp hcardpos
  let Good := fun e : Section7EdgeSample n₀ =>
    lemma61EdgeDegreeDistance (d := d) (by omega : 1 ≤ n₀)
        (fun z => f z.1 z.2) e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)) ≤ delta
  have hcomplement :
      Probability.eventProb (fun e : Section7EdgeSample n₀ =>
          delta < lemma61EdgeDegreeDistance (d := d)
            (by omega : 1 ≤ n₀) (fun z => f z.1 z.2)
            e.1.2 e.1.1 (ne_of_lt (section7EdgeSample_order e))) =
        1 - Probability.eventProb Good := by
    simpa only [Good, not_le] using
      (@Probability.eventProb_not_eq_one_sub
        (Section7EdgeSample n₀) inferInstance hnonempty Good)
  rw [hcomplement, section7_goodEdgeProbability_eq]
  linarith

/-- `2 + 20d ≤ 2^(16d - 8)` for `d ≥ 1`; this absorbs the extra factor of the corrected Lemma 6.1
at the Section 7 parameters. -/
lemma section7_twentyDegree_numerator_le_pow
    (d : ℕ) (hd : 1 ≤ d) :
    2 + 20 * d ≤ 2 ^ (16 * d - 8) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  subst d
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        2 + 20 * (1 + k.succ) =
            (2 + 20 * (1 + k)) + 20 := by omega
        _ ≤ 2 ^ (16 * (1 + k) - 8) + 20 :=
          Nat.add_le_add_right ih 20
        _ ≤ 2 ^ (16 * (1 + k) - 8) * 2 ^ 16 := by
          have hpos : 1 ≤ 2 ^ (16 * (1 + k) - 8) :=
            Nat.one_le_two_pow
          norm_num only [Nat.reducePow]
          omega
        _ = 2 ^ (16 * (1 + k.succ) - 8) := by
          rw [← pow_add]
          congr 1
          omega

/-- The extra factor `n / (2n - 1)` of the corrected Lemma 6.1 is at most `1` for `n ≥ 1`. -/
lemma section7_halfSliceRatio_le_one (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (2 * n - 1) ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * n - 1 := by
    linarith
  exact (div_le_one hden).2 (by linarith)

/-- At the paper's choices `t = 20d` and `ε₀ = 2^(-20d)`, the bound of the corrected Lemma 6.1,
`1 / 2^(t-1) + ε₀ · t · n / (2n - 1)`, is at most `ε₁ = 2^(-(4d+8))`. -/
lemma section7_correctedEndpoint_le_epsilonOne
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ (20 * d - 1) +
        (1 / (2 : ℝ) ^ (20 * d)) * (20 * d : ℕ) *
          ((n : ℝ) / (2 * n - 1)) ≤
      1 / (2 : ℝ) ^ (4 * d + 8) := by
  have hratio := section7_halfSliceRatio_le_one n hn
  have hfactor : 0 ≤
      (1 / (2 : ℝ) ^ (20 * d)) * ((20 * d : ℕ) : ℝ) := by
    positivity
  have hnat := section7_twentyDegree_numerator_le_pow d hd
  have hnatR :
      (((2 + 20 * d : ℕ) : ℝ)) ≤
        (((2 ^ (16 * d - 8) : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  have hfirst :
      1 / (2 : ℝ) ^ (20 * d - 1) =
        2 / (2 : ℝ) ^ (20 * d) := by
    have hpow :
        (2 : ℝ) ^ (20 * d) =
          (2 : ℝ) ^ (20 * d - 1) * 2 := by
      calc
        (2 : ℝ) ^ (20 * d) =
            (2 : ℝ) ^ ((20 * d - 1) + 1) := by
          congr 1
          omega
        _ = (2 : ℝ) ^ (20 * d - 1) * 2 := by
          rw [pow_succ]
    calc
      1 / (2 : ℝ) ^ (20 * d - 1) =
          2 / ((2 : ℝ) ^ (20 * d - 1) * 2) := by
        field_simp
      _ = 2 / (2 : ℝ) ^ (20 * d) := by rw [hpow]
  have hlast :
      (2 : ℝ) ^ (16 * d - 8) / (2 : ℝ) ^ (20 * d) =
        1 / (2 : ℝ) ^ (4 * d + 8) := by
    have hpow :
        (2 : ℝ) ^ (20 * d) =
          (2 : ℝ) ^ (16 * d - 8) *
            (2 : ℝ) ^ (4 * d + 8) := by
      calc
        (2 : ℝ) ^ (20 * d) =
            (2 : ℝ) ^ ((16 * d - 8) + (4 * d + 8)) := by
          congr 1
          omega
        _ = _ := pow_add _ _ _
    rw [hpow]
    field_simp
  calc
    1 / (2 : ℝ) ^ (20 * d - 1) +
          (1 / (2 : ℝ) ^ (20 * d)) * (20 * d : ℕ) *
            ((n : ℝ) / (2 * n - 1)) ≤
        1 / (2 : ℝ) ^ (20 * d - 1) +
          (1 / (2 : ℝ) ^ (20 * d)) * (20 * d : ℕ) := by
      exact add_le_add_right
        (mul_le_of_le_one_right hfactor hratio) _
    _ = (((2 + 20 * d : ℕ) : ℝ)) /
          (2 : ℝ) ^ (20 * d) := by
      rw [hfirst]
      push_cast
      ring
    _ ≤ (2 : ℝ) ^ (16 * d - 8) /
          (2 : ℝ) ^ (20 * d) := by
      exact div_le_div_of_nonneg_right
        (by simpa [Nat.cast_pow] using hnatR) (by positivity)
    _ = 1 / (2 : ℝ) ^ (4 * d + 8) := hlast

/-- Equation (20) at the paper's parameters: for `d ≥ 1`, `80d ≤ n₀` and `f` at distance more
than `2^(-(4d+8))` from degree `d`, a uniformly sampled edge restriction has distance more than
`2^(-20d)` with probability at least `1 - 2(20d)² / C(2n₀, 2)`. -/
theorem equation20_badEdgeProbability_ge_paperParameters
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hsize : 80 * d ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (hfar :
      1 / (2 : ℝ) ^ (4 * d + 8) <
        (mixedFunctionDistance (d := d) f : ℝ)) :
    1 - ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) /
          (((2 * n₀).choose 2 : ℕ) : ℝ) ≤
      Probability.eventProb (fun e : Section7EdgeSample n₀ =>
        1 / (2 : ℝ) ^ (20 * d) <
          lemma61EdgeDegreeDistance (d := d) (by omega : 1 ≤ n₀)
            (fun z => f z.1 z.2) e.1.2 e.1.1
              (ne_of_lt (section7EdgeSample_order e))) := by
  have hn : 1 ≤ n₀ := by omega
  have hlemmaSize : 4 * (d + 2) ≤ n₀ := by omega
  have hdt : d + 2 ≤ 20 * d := by omega
  have htn : 20 * d ≤ n₀ / 4 := by omega
  have hdelta_nonneg : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (20 * d) := by
    positivity
  have hdelta :
      1 / (2 : ℝ) ^ (20 * d) ≤
        (1 / 2 : ℝ) ^ (2 * d + 6) := by
    rw [div_pow]
    simp only [one_pow]
    apply one_div_le_one_div_of_le
    · positivity
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hendpoint := section7_correctedEndpoint_le_epsilonOne d n₀ hd hn
  have hfarCorrected :
      1 / (2 : ℝ) ^ (20 * d - 1) +
          (1 / (2 : ℝ) ^ (20 * d)) * (20 * d : ℕ) *
            ((n₀ : ℝ) / (2 * n₀ - 1)) <
        (mixedFunctionDistance (d := d) f : ℝ) :=
    hendpoint.trans_lt hfar
  exact equation20_badEdgeProbability_ge
    hlemmaSize hdt htn (1 / (2 : ℝ) ^ (20 * d))
      hdelta_nonneg hdelta f hfarCorrected

end

end Slice.LowDegreeTest
