import Games.FeigeKilian.McKayWormald.Lemma35.VertexFiberPositivity
import Games.FeigeKilian.McKayWormald.FixedD.Moment

/-!
# McKay--Wormald: factorial-moment support

The degree fibre in Lemma 3.5 is supported on the residual-capacity range
`2 * r ≤ d`.  This file records that fact at the configuration-class level,
so the `Q_v(r)` summation can apply the quotient estimate exactly on
the nonempty fibres and discard no factorial-moment mass.

It then bounds the class-average double-link factorial moment `∑_v deg_D(v) (deg_D(v) - 1)`
from above and below: through the `Q_v(r)` main term of McKay--Wormald Lemma 3.5 with its
selector error, and, in the regime `4 ≤ d = o(√n)`, through the adjacent selected-degree fibre
ratios, which give the explicit bound used in the reverse `Y₄` correction.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- A nonempty double-link degree fibre has the paper's residual-capacity bound. -/
lemma mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_mem_implies_capacity
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (v : Fin n) (r : ℕ) (p : mckayWormaldConfigurationClass i)
    (hp : p ∈ mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r) :
    2 * r ≤ d := by
  have hloop' := mckayWormaldConfigurationClass_loopCount_eq i p
  have hloop : mckayWormaldLoopPairCount p.1.1 = 0 := by
    simpa [hiell] using hloop'
  have htriple' := mckayWormaldConfigurationClass_tripleLinkCount_eq i p
  have htriple : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    simpa [hit] using htriple'
  have hprofile :=
    mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      p.1.2 hloop htriple v
  have hdeg := (Finset.mem_filter.mp hp).2
  rw [hdeg] at hprofile
  omega

/-- The factorial weight has the expected real cast and is nonnegative. -/
lemma mckayWormald_nat_factorial_moment_cast (r : ℕ) :
    ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    rw [Nat.cast_mul, Nat.cast_sub hr1]
    norm_num

lemma mckayWormald_nat_factorial_moment_nonneg (r : ℕ) :
    0 ≤ (r * (r - 1) : ℝ) := by
  rw [← mckayWormald_nat_factorial_moment_cast r]
  exact_mod_cast (Nat.zero_le (r * (r - 1)))

/-- The exact finite fibre decomposition, after casting the paper's natural-valued
factorial moment to the reals used by the quotient estimate. -/
theorem mckayWormaldConfigurationClass_real_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ)) =
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
          (r * (r - 1) : ℝ) := by
  have hsumNat :
      (∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) =
        ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card *
            (r * (r - 1)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    exact mckayWormaldConfigurationClass_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum i v
  have hsumR := congrArg (fun x : ℕ => (x : ℝ)) hsumNat
  rw [hsumR]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.cast_mul, mckayWormald_nat_factorial_moment_cast]

/-- One nonempty fibre contributes at most the quotient estimate times its zero
fibre mass.  The residual-capacity lemma ensures that the estimate is only used
on its supported range. -/
lemma mckayWormaldConfigurationClass_vertexDegreeFactorial_term_le_of_Q
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (v : Fin n) (r : ℕ)
    (h0 : 0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (q E : ℝ) (hq0 : 0 ≤ q) (hE : 0 ≤ E)
    (hq : 2 * r ≤ d →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q * (1 + z) ∧ |z| ≤ E) :
    let nr : ℝ := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
    let n0 : ℝ := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    nr / C * (r * (r - 1) : ℝ) ≤
      n0 / C * q * (1 + E) * (r * (r - 1) : ℝ) := by
  dsimp only
  have hdenCpos :
      0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hweight : 0 ≤ (r * (r - 1) : ℝ) :=
    mckayWormald_nat_factorial_moment_nonneg r
  by_cases hrzero :
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card = 0
  · have hc :
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) = 0 := by
      have hc' := congrArg (fun x : ℕ => (x : ℝ)) hrzero
      exact hc'.trans Nat.cast_zero
    have hqE : 0 ≤ q * (1 + E) := mul_nonneg hq0 (by linarith)
    have hC : 0 ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
      hdenCpos.le
    have h0r :
        0 ≤ ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) :=
      Nat.cast_nonneg _
    have hright :
        0 ≤
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) * q * (1 + E) *
            (r * (r - 1) : ℝ) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (div_nonneg h0r hC) hq0)
          (by linarith))
        hweight
    calc
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (r * (r - 1) : ℝ) = 0 := by rw [hc]; ring
      _ ≤ _ := hright
  · have hrpos :
        0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card :=
      Nat.pos_of_ne_zero hrzero
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hrpos
    have hcap :=
      mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_mem_implies_capacity
        i hiell hit v r p hp
    obtain ⟨z, hratio, hz⟩ := hq hcap
    have h0real :
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt h0)
    have hratio' := (div_eq_iff h0real).mp hratio
    have hzupper : z ≤ E := le_trans (le_abs_self z) hz
    have hratio'' :
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
            (r * (r - 1) : ℝ) ≤
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
            q * (1 + E) * (r * (r - 1) : ℝ) := by
      calc
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
              (r * (r - 1) : ℝ) =
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
              (q * (1 + z)) * (r * (r - 1) : ℝ) := by
          rw [hratio']
          ring
        _ ≤
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
              (q * (1 + E)) * (r * (r - 1) : ℝ) := by
          have hinner : q * (1 + z) ≤ q * (1 + E) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hq0
          have hinner' := mul_le_mul_of_nonneg_right hinner hweight
          calc
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
                  (q * (1 + z)) * (r * (r - 1) : ℝ) =
                ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
                  (q * (1 + z) * (r * (r - 1) : ℝ)) := by ring
            _ ≤
                ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
                  (q * (1 + E) * (r * (r - 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hinner' (Nat.cast_nonneg _)
            _ =
                ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
                  (q * (1 + E)) * (r * (r - 1) : ℝ) := by ring
        _ =
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
              q * (1 + E) * (r * (r - 1) : ℝ) := by ring
    calc
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (r * (r - 1) : ℝ) =
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
            (r * (r - 1) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by ring
      _ ≤
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) *
              q * (1 + E) * (r * (r - 1) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
        div_le_div_of_nonneg_right hratio'' (le_of_lt hdenCpos)
      _ =
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            q * (1 + E) * (r * (r - 1) : ℝ) := by ring

/-- The class factorial moment is bounded by the aggregate `Q_v(r)` estimate. -/
theorem mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_le_of_Q
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (q E : ℕ → ℝ) (hq0 : ∀ r ≤ i.2.1.1, 0 ≤ q r)
    (hE : ∀ r ≤ i.2.1.1, 0 ≤ E r)
    (hq : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q r * (1 + z) ∧ |z| ≤ E r) :
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) ≤
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
          q r * (1 + E r) * (r * (r - 1) : ℝ) := by
  dsimp only
  rw [mckayWormaldConfigurationClass_real_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro v hv
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  have hrlt : r < i.2.1.1 + 1 := Finset.mem_range.mp hr
  have hrd : r ≤ i.2.1.1 := by
    omega
  have hterm :=
    mckayWormaldConfigurationClass_vertexDegreeFactorial_term_le_of_Q
      i hiell hit hcard v r (h0 v) (q r) (E r) (hq0 r hrd) (hE r hrd) (hq v r hrd)
  calc
    ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
          (r * (r - 1) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) =
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (r * (r - 1) : ℝ) := by ring
    _ ≤ _ := hterm

/-- The same fibre estimate has a lower half.  This is the signed direction needed by the forward
`X₂` correction, whose factorial moment occurs with a negative coefficient in the switching
count. -/
lemma mckayWormaldConfigurationClass_vertexDegreeFactorial_term_ge_of_Q
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (v : Fin n) (r : ℕ)
    (h0 : 0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (q E : ℝ) (hq0 : 0 ≤ q)
    (hq : 2 * r ≤ d →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q * (1 + z) ∧ |z| ≤ E)
    (hqzero : ¬ 2 * r ≤ d → q = 0) :
    let nr : ℝ := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
    let n0 : ℝ := (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    nr / C * (r * (r - 1) : ℝ) ≥
      n0 / C * q * (1 - E) * (r * (r - 1) : ℝ) := by
  dsimp only
  have hdenCpos :
      0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hweight : 0 ≤ (r * (r - 1) : ℝ) :=
    mckayWormald_nat_factorial_moment_nonneg r
  have h0real :
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt h0)
  by_cases hcap : 2 * r ≤ d
  · obtain ⟨z, hratio, hz⟩ := hq hcap
    have hratio' := (div_eq_iff h0real).mp hratio
    have hbounds := abs_le.mp hz
    have hinner : q * (1 - E) ≤ q * (1 + z) := by
      apply mul_le_mul_of_nonneg_left
      · linarith [hbounds.1]
      · exact hq0
    have hbase0 :
        0 ≤ ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
      exact div_nonneg (Nat.cast_nonneg _) hdenCpos.le
    have hmiddle :
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (q * (1 - E)) *
            (r * (r - 1) : ℝ) ≤
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (q * (1 + z)) *
            (r * (r - 1) : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner hbase0) hweight
    calc
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (r * (r - 1) : ℝ) =
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (q * (1 + z)) *
            (r * (r - 1) : ℝ) := by
          rw [hratio']
          ring
      _ ≥
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (q * (1 - E)) *
            (r * (r - 1) : ℝ) := hmiddle
      _ = ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            q * (1 - E) * (r * (r - 1) : ℝ) := by ring
  · have hq' := hqzero hcap
    have hleft0 :
        0 ≤ ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (r * (r - 1) : ℝ) := by
      exact mul_nonneg
        (div_nonneg (Nat.cast_nonneg _) hdenCpos.le) hweight
    calc
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (r * (r - 1) : ℝ) ≥ 0 := hleft0
      _ = ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
              (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            q * (1 - E) * (r * (r - 1) : ℝ) := by
        rw [hq']
        ring

/-- Summing the lower fibre estimates preserves the class and vertex
aggregation of the paper's factorial moment. -/
theorem mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_ge_of_Q
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card)
    (q E : ℕ → ℝ) (hq0 : ∀ r ≤ i.2.1.1, 0 ≤ q r)
    (hqzero : ∀ r ≤ i.2.1.1, ¬ 2 * r ≤ d → q r = 0)
    (hq : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q r * (1 + z) ∧ |z| ≤ E r) :
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) ≥
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
          q r * (1 - E r) * (r * (r - 1) : ℝ) := by
  dsimp only
  rw [mckayWormaldConfigurationClass_real_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro v hv
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  have hrlt : r < i.2.1.1 + 1 := Finset.mem_range.mp hr
  have hrd : r ≤ i.2.1.1 := by
    omega
  have hterm :=
    mckayWormaldConfigurationClass_vertexDegreeFactorial_term_ge_of_Q
      i hcard v r (h0 v) (q r) (E r) (hq0 r hrd)
      (hq v r hrd) (hqzero r hrd)
  calc
    ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        q r * (1 - E r) * (r * (r - 1) : ℝ) ≤
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (r * (r - 1) : ℝ) := hterm
    _ = ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
          (r * (r - 1) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
      ring

/-- The explicit main term of Lemma 3.5,
`Q_v(r) = 2^r δ^{(r)} d^{(2r)} / (r! (n d (d - 1))^r)`, where `x^{(m)}` is the falling factorial
(`Nat.descFactorial`) and `δ` is the number of double links. -/
noncomputable def mckayWormaldLemma35Q (n d δ r : ℕ) : ℝ :=
  (2 : ℝ) ^ r * ((δ.descFactorial r : ℕ) : ℝ) *
      (((d).descFactorial (2 * r) : ℕ) : ℝ) /
    ((r.factorial : ℝ) * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ r)

lemma mckayWormaldLemma35Q_eq_zero_of_not_capacity
    {n d δ r : ℕ} (h : ¬ 2 * r ≤ d) :
    mckayWormaldLemma35Q n d δ r = 0 := by
  have hlt : d < 2 * r := Nat.lt_of_not_ge h
  simp [mckayWormaldLemma35Q, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

/-- The base relative error `ε = 3A + (B + B²) + 3A(B + B²)` of the selector estimates, where
`S = N₂ + d + 2`, `A = 1280 S / n` and `B = 128 (d + S) / n`. -/
noncomputable def mckayWormaldLemma35SelectorBaseError (n d : ℕ) : ℝ :=
  let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  ε

/-- The selector-level error envelope `(1 + ε')^r - (1 - ε')^r` for `Q_v(r)`, where
`ε' = ε / (1 - ε)` and `ε` is `mckayWormaldLemma35SelectorBaseError`. -/
noncomputable def mckayWormaldLemma35SelectorError (n d r : ℕ) : ℝ :=
  let ε : ℝ := mckayWormaldLemma35SelectorBaseError n d
  let ε' : ℝ := ε / (1 - ε)
  (1 + ε') ^ r - (1 - ε') ^ r

lemma mckayWormaldLemma35SelectorError_nonneg_of_base
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < (1 / 2 : ℝ)) (r : ℕ) :
    0 ≤ (1 + ε / (1 - ε)) ^ r - (1 - ε / (1 - ε)) ^ r := by
  have hden : 0 < 1 - ε := by linarith
  have hε'0 : 0 ≤ ε / (1 - ε) := div_nonneg hε0 hden.le
  have hε'1 : ε / (1 - ε) < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hbase : 0 ≤ 1 - ε / (1 - ε) := by linarith
  have horder : 1 - ε / (1 - ε) ≤ 1 + ε / (1 - ε) := by linarith
  have hpow :
      (1 - ε / (1 - ε)) ^ r ≤ (1 + ε / (1 - ε)) ^ r :=
    pow_le_pow_left₀ hbase horder r
  linarith

/-- In the regime `4 ≤ d = o(√n)`, eventually every class with at most `N₂` double links has its
normalized factorial moment bounded by the aggregate `Q_v(r)` estimate with the selector error
`mckayWormaldLemma35SelectorError`; this combines the eventual quotient theorem with the finite
factorial-moment aggregation. -/
theorem mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_le_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        (((∑ p : mckayWormaldConfigurationClass i,
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v *
              (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) ≤
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 + E r) * (r * (r - 1) : ℝ) := by
  have hQ :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
       let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
       let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
       3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hQ, hrect, hbudget, hsmall, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hQ hrect hbudget hsmall hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card := by
    intro v
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass 0 (by omega) (by omega)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hdnreal : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hM2 : 0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have hdn0 : (0 : ℝ) < d n := by linarith
    have hdnm1 : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
    positivity
  have hq0 : ∀ r ≤ i.2.1.1, 0 ≤ q r := by
    intro r hr
    dsimp [q, mckayWormaldLemma35Q]
    have hnum' : 0 ≤
        (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
          (((d n).descFactorial (2 * r) : ℕ) : ℝ) := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hden' : 0 ≤
        (r.factorial : ℝ) *
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ r := by
      exact le_of_lt
        (mul_pos (by exact_mod_cast Nat.factorial_pos r) (pow_pos hM2 _))
    exact div_nonneg hnum' hden'
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  let ε' : ℝ := ε / (1 - ε)
  have hεhalf : ε < (1 / 2 : ℝ) := by
    simpa [ε, A, B, S] using hsmall
  have hε0 : 0 ≤ ε := by
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n (d n) + d n + 2))
    have hdn0 : (0 : ℝ) ≤ d n := by exact_mod_cast (Nat.zero_le (d n))
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnreal.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      exact div_nonneg
        (mul_nonneg (by norm_num) (add_nonneg hdn0 hS0)) hnreal.le
    dsimp [ε]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
      (mul_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
  have hE : ∀ r ≤ i.2.1.1, 0 ≤ E r := by
    intro r hr
    have herror :=
      mckayWormaldLemma35SelectorError_nonneg_of_base hε0 hεhalf r
    simpa [E, mckayWormaldLemma35SelectorError,
      mckayWormaldLemma35SelectorBaseError, ε', ε, S, A, B] using herror
  have hq : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d n →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q r * (1 + z) ∧ |z| ≤ E r := by
    intro v r hrd hcap
    have hresult := hQ i hi v r hrd hiell hit hcap
    change ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + z) ∧
            |z| ≤ mckayWormaldLemma35SelectorError n (d n) r
    exact hresult
  have haggregate :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_le_of_Q
      i hiell hit hclass h0 q E hq0 hE hq
  change
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          q r * (1 + E r) * (r * (r - 1) : ℝ)
  exact haggregate

/-- A finite geometric prefix is bounded by its infinite-scale constant when the base is at most
`1/2`.  This is the tail estimate used after the adjacent selected-degree ratios have been
bounded. -/
lemma mckayWormald_finite_geometric_sum_le_two
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ (1 / 2 : ℝ)) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), a ^ j) ≤ 2 := by
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), a ^ j := by
    positivity
  have hpow0 : 0 ≤ a ^ (m + 1) := pow_nonneg ha0 _
  have hid := geom_sum_mul a (m + 1)
  have hbound :
      (∑ j ∈ Finset.range (m + 1), a ^ j) * (1 - a) ≤ 1 := by
    nlinarith
  nlinarith

/-- The factorial weight is supported on the second-order part of the finite geometric prefix. -/
lemma mckayWormald_finite_geometric_second_tail_le_two_mul_sq
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ (1 / 2 : ℝ)) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      if 2 ≤ r then a ^ r else 0) ≤ 2 * a ^ 2 := by
  by_cases hm : m < 2
  · have hsum :
        (∑ r ∈ Finset.range (m + 1),
          if 2 ≤ r then a ^ r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      simp only [Finset.mem_range] at hr
      simp [show ¬ 2 ≤ r by omega]
    rw [hsum]
    positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    have hsplit :
        (∑ r ∈ Finset.range (2 + k + 1),
          if 2 ≤ r then a ^ r else 0) =
          (∑ r ∈ Finset.range 2,
            if 2 ≤ r then a ^ r else 0) +
          (∑ s ∈ Finset.range (k + 1),
            if 2 ≤ 2 + s then a ^ (2 + s) else 0) := by
      rw [show 2 + k + 1 = 2 + (k + 1) by omega, Finset.sum_range_add]
    have hfirst :
        (∑ r ∈ Finset.range 2,
          if 2 ≤ r then a ^ r else 0) = 0 := by
      norm_num [Finset.sum_range_succ]
    have htail0 :
        (∑ s ∈ Finset.range (k + 1),
            if 2 ≤ 2 + s then a ^ (2 + s) else 0) =
          ∑ s ∈ Finset.range (k + 1), a ^ (2 + s) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [show 2 ≤ 2 + s by omega]
    have hsplit' :
        (∑ r ∈ Finset.range (2 + k + 1),
          if 2 ≤ r then a ^ r else 0) =
          a ^ 2 * (∑ s ∈ Finset.range (k + 1), a ^ s) := by
      rw [hsplit, hfirst, zero_add, htail0, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← pow_add]
    rw [hsplit']
    have hsum := mckayWormald_finite_geometric_sum_le_two ha0 ha1 k
    nlinarith [sq_nonneg a]

/-- One adjacent `n_(j+1)/n_j` main factor, including a per-step relative error bounded by one,
is at most the geometric factor used in the factorial moment. -/
lemma mckayWormald_selectedRatio_step_le
    {n d D j : ℕ} {η : ℝ}
    (hn : 0 < n) (hd : 4 ≤ d) (hcap : 2 * (j + 1) ≤ d)
    (hη : |η| ≤ (1 : ℝ)) :
    (((D - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        (2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        (1 + η) ≤
      (4 * (D : ℝ) / (n : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hj1R : (0 < (j + 1 : ℕ)) := by positivity
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj1R
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hM2 : 0 <
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by positivity
  have hDsub : ((D - j : ℕ) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (Nat.sub_le D j)
  have hfirst :
      ((D - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
        (D : ℝ) / ((j + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hDsub hj1.le
  have hj2 : 2 * j ≤ d := by omega
  have hres1 :
      ((d - 2 * j : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.sub_le d (2 * j))
  have hres2 :
      (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
    have hnat : (d - 2 * j : ℕ) - 1 ≤ d - 1 := by omega
    have hdsub : 1 ≤ d := by omega
    calc
      (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      _ = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hdsub]
        norm_num
  have hres20 : 0 ≤ (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ) := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hprod :
      ((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ) ≤
        (d : ℝ) * ((d : ℝ) - 1) :=
    mul_le_mul hres1 hres2 hres20 hd0
  have hsecond :
      2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤
        (2 : ℝ) / (n : ℝ) := by
    have hnum :
        2 * (((d - 2 * j : ℕ) : ℝ) *
            (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) ≤
          2 * ((d : ℝ) * ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    calc
      2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ≤
          (2 * ((d : ℝ) * ((d : ℝ) - 1))) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hnum hM2.le
      _ = (2 : ℝ) / (n : ℝ) := by
        field_simp [ne_of_gt hnR, ne_of_gt (show (0 : ℝ) < d by linarith),
          ne_of_gt hdm1]
  have hηupper : 1 + η ≤ (2 : ℝ) := by
    have := (abs_le.mp hη).2
    linarith
  have hηlower : (0 : ℝ) ≤ 1 + η := by
    have := (abs_le.mp hη).1
    linarith
  have hDquot0 : 0 ≤ (D : ℝ) / ((j + 1 : ℕ) : ℝ) := by positivity
  have hsecond0 :
      0 ≤ 2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by positivity
  have htwoOverN0 : 0 ≤ (2 : ℝ) / (n : ℝ) := by positivity
  calc
    (((D - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        (2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) *
        (1 + η) ≤
      ((D : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        ((2 : ℝ) / (n : ℝ)) * (1 + η) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfirst hsecond hsecond0 hDquot0) hηlower
    _ ≤ ((D : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hηupper
            (mul_nonneg hDquot0 htwoOverN0)
    _ = (4 * (D : ℝ) / (n : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hnR, ne_of_gt hj1]
      ring

/-- Telescoping positive adjacent selected-degree fibres gives the factorial main-term bound. -/
lemma mckayWormald_selectedRatio_le_factorial
    {n d D r : ℕ} {f : ℕ → ℝ}
    (hn : 0 < n) (hd : 4 ≤ d) (hcap : 2 * r ≤ d)
    (hpos : ∀ j ≤ r, 0 < f j)
    (hstep : ∀ j ∈ Finset.range r, ∃ η : ℝ,
      f (j + 1) / f j =
        ((D - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) *
          (2 * (((d - 2 * j : ℕ) : ℝ) *
            (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * (1 + η) ∧
      |η| ≤ (1 : ℝ)) :
    f r / f 0 ≤
      ((4 * (D : ℝ) / (n : ℝ)) ^ r) / (r.factorial : ℝ) := by
  have htel := mckayWormald_div_prod_succ_div r hpos
  have hprod :
      (∏ j ∈ Finset.range r, f (j + 1) / f j) ≤
        ∏ j ∈ Finset.range r,
          ((4 * (D : ℝ) / (n : ℝ)) / ((j + 1 : ℕ) : ℝ)) := by
    apply Finset.prod_le_prod₀
    · intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      exact le_of_lt (div_pos (hpos (j + 1) (by omega)) (hpos j (by omega)))
    · intro j hj
      obtain ⟨η, hηeq, hη⟩ := hstep j hj
      rw [hηeq]
      have hjr : j < r := Finset.mem_range.mp hj
      have hjcap : 2 * (j + 1) ≤ d := by omega
      simpa only [mul_assoc] using
        (mckayWormald_selectedRatio_step_le (D := D) hn hd hjcap hη)
  calc
    f r / f 0 = ∏ j ∈ Finset.range r, f (j + 1) / f j := htel
    _ ≤ ∏ j ∈ Finset.range r,
        ((4 * (D : ℝ) / (n : ℝ)) / ((j + 1 : ℕ) : ℝ)) := hprod
    _ = ((4 * (D : ℝ) / (n : ℝ)) ^ r) / (r.factorial : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [Nat.factorial_eq_prod_range_add_one, ← Nat.cast_prod]

/-- The second factorial weight is no larger than the ordinary factorial. -/
lemma mckayWormald_factorial_weight_le (r : ℕ) (hr : 2 ≤ r) :
    r * (r - 1) ≤ r.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hk : k + 1 ≤ (k + 1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.le_mul_of_pos_right (k + 1) (Nat.factorial_pos k)
  rw [show 2 + k = (k + 1) + 1 by omega, Nat.factorial_succ]
  have hsub : k + 1 + 1 - 1 = k + 1 := by omega
  rw [hsub]
  have hmul : k + 1 + 1 = k + 2 := by omega
  rw [hmul]
  exact Nat.mul_le_mul_left (k + 2) hk

/-- The finite class-average factorial moment is bounded using the adjacent fibre ratios.  The
fixed-`D` conditioning enters through the exact fibre decomposition; this theorem carries out the
selected-degree moment estimate of the paper before any regular asymptotic substitution. -/
theorem mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_le_of_adjacentRatio
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hn : 0 < n) (hd : 4 ≤ d)
    (ha : 4 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ))
    (hpos : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card)
    (hstep : ∀ (v : Fin n) (r : ℕ), 1 ≤ r → r ≤ i.2.1.1 →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card →
      ∃ η : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card =
          ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
            (2 * (((d - 2 * (r - 1) : ℕ) : ℝ) *
              (((d - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)) /
              ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * (1 + η) ∧
        |η| ≤ (1 : ℝ)) :
    let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) ≤
      32 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
  dsimp only
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let F : Fin n → ℕ → ℝ := fun v r =>
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  let a : ℝ := 4 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ)
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have hδ0 : (0 : ℝ) ≤ ((i.2.1.1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le i.2.1.1)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.zero_le n)
    exact div_nonneg (mul_nonneg (by norm_num) hδ0) hn0
  have ha1 : a ≤ (1 / 2 : ℝ) := by
    dsimp [a]
    exact ha
  have hdecomp :=
    mckayWormaldConfigurationClass_real_doubleLinkDegreeFactorial_sum_eq_vertex_degree_fiber_sum i
  have hterm : ∀ (v : Fin n) (r : ℕ), r ∈ Finset.range (i.2.1.1 + 1) →
      F v r / C * (r * (r - 1) : ℝ) ≤
        if 2 ≤ r then a ^ r else 0 := by
    intro v r hr
    have hrl : r < i.2.1.1 + 1 := Finset.mem_range.mp hr
    have hrd : r ≤ i.2.1.1 := by
      omega
    by_cases hrsmall : r < 2
    · have hr_cases : r = 0 ∨ r = 1 := by omega
      rcases hr_cases with rfl | rfl <;> norm_num
    · have hr2 : 2 ≤ r := by omega
      by_cases hrzero :
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card = 0
      · have hFrzero : F v r = 0 := by
          dsimp [F]
          exact_mod_cast hrzero
        rw [hFrzero]
        simp only [zero_div, zero_mul]
        rw [show (if 2 ≤ r then a ^ r else 0) = a ^ r by simp [hr2]]
        exact pow_nonneg ha0 _
      · have hrpos :
            0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card :=
          Nat.pos_of_ne_zero hrzero
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hrpos
        have hcap : 2 * r ≤ d :=
          mckayWormaldConfigurationClass_vertexDoubleDegreeFiber_mem_implies_capacity
            i hiell hit v r p hp
        have hposF : ∀ j ≤ r, 0 < F v j := by
          intro j hj
          have hjd : j ≤ i.2.1.1 := hj.trans hrd
          have hjcap : 2 * j ≤ d := by omega
          dsimp [F]
          exact_mod_cast hpos v j hjd hjcap
        have hratio :
            F v r / F v 0 ≤
              ((4 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ)) ^ r) /
                (r.factorial : ℝ) := by
          apply mckayWormald_selectedRatio_le_factorial hn hd hcap hposF
          intro j hj
          have hjlt : j < r := Finset.mem_range.mp hj
          have hjnext : 1 ≤ j + 1 := by omega
          have hjnextle : j + 1 ≤ r := by omega
          have hjle : j ≤ r := Nat.le_of_lt hjlt
          have hposNext' := hposF (j + 1) hjnextle
          have hposPrev' := hposF j hjle
          have hposNext :
              0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (j + 1)).card := by
            dsimp [F] at hposNext'
            exact_mod_cast hposNext'
          have hposPrev :
              0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v j).card := by
            dsimp [F] at hposPrev'
            exact_mod_cast hposPrev'
          obtain ⟨η, hηeq, hηbound⟩ :=
            hstep v (j + 1) hjnext (hjnextle.trans hrd) hposNext hposPrev
          refine ⟨η, ?_, ?_⟩
          · have hDsub : i.2.1.1 - (j + 1) + 1 = i.2.1.1 - j := by omega
            have hηeq' := hηeq
            simp only [Nat.add_sub_cancel] at hηeq'
            rw [hDsub] at hηeq'
            change F v (j + 1) / F v j =
              ((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) *
                (2 * (((d - 2 * j : ℕ) : ℝ) *
                  (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) /
                  ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * (1 + η) at hηeq'
            exact hηeq'
          · exact hηbound
        have hF0pos : 0 < F v 0 := hposF 0 (Nat.zero_le r)
        have hF0leNat :
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card ≤
              Fintype.card (mckayWormaldConfigurationClass i) := by
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have hF0le : F v 0 / C ≤ (1 : ℝ) := by
          have hF0le' : F v 0 ≤ C := by
            dsimp [F, C]
            exact_mod_cast hF0leNat
          apply (div_le_iff₀ hCpos).2
          simpa using hF0le'
        have hFrpos : 0 < F v r := hposF r (Nat.le_refl r)
        have hratio0 : 0 ≤ F v r / F v 0 :=
          div_nonneg (le_of_lt hFrpos) (le_of_lt hF0pos)
        have hrreal : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hweight0 : 0 ≤ (r * (r - 1) : ℝ) := by
          apply mul_nonneg
          · positivity
          · linarith
        have hsubcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        have hweightle : (r * (r - 1) : ℝ) ≤ (r.factorial : ℝ) := by
          rw [← hsubcast]
          exact_mod_cast mckayWormald_factorial_weight_le r hr2
        have hfacpos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
        have hpow0 : 0 ≤ a ^ r := pow_nonneg ha0 _
        calc
          F v r / C * (r * (r - 1) : ℝ) =
              (F v 0 / C) * (F v r / F v 0) * (r * (r - 1) : ℝ) := by
                field_simp [ne_of_gt hCpos, ne_of_gt hF0pos]
          _ ≤ (1 * (a ^ r / (r.factorial : ℝ))) *
                (r * (r - 1) : ℝ) := by
            have hfirst := mul_le_mul hF0le hratio hratio0 (by norm_num : (0 : ℝ) ≤ 1)
            exact mul_le_mul_of_nonneg_right hfirst hweight0
          _ ≤ a ^ r := by
            have hsecond :=
              mul_le_mul_of_nonneg_left hweightle
                (div_nonneg hpow0 hfacpos.le)
            calc
              (1 * (a ^ r / (r.factorial : ℝ))) *
                    (r * (r - 1) : ℝ) =
                  (a ^ r / (r.factorial : ℝ)) * (r * (r - 1) : ℝ) := by ring
              _ ≤ (a ^ r / (r.factorial : ℝ)) * (r.factorial : ℝ) := hsecond
              _ = a ^ r := by field_simp [ne_of_gt hfacpos]
          _ = if 2 ≤ r then a ^ r else 0 := by simp [hr2]
  have hsumv : ∀ v : Fin n,
      (∑ r ∈ Finset.range (i.2.1.1 + 1),
        F v r / C * (r * (r - 1) : ℝ)) ≤ 2 * a ^ 2 := by
    intro v
    calc
      (∑ r ∈ Finset.range (i.2.1.1 + 1),
          F v r / C * (r * (r - 1) : ℝ)) ≤
          ∑ r ∈ Finset.range (i.2.1.1 + 1),
            if 2 ≤ r then a ^ r else 0 := by
        apply Finset.sum_le_sum
        intro r hr
        exact hterm v r hr
      _ ≤ 2 * a ^ 2 :=
        mckayWormald_finite_geometric_second_tail_le_two_mul_sq ha0 ha1 _
  calc
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) =
        (∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
          ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) *
            (r * (r - 1) : ℝ)) / C := by rw [hdecomp]
    _ = ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
          F v r / C * (r * (r - 1) : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r hr
      dsimp [F]
      ring
    _ ≤ ∑ v : Fin n, 2 * a ^ 2 := by
      apply Finset.sum_le_sum
      intro v hv
      exact hsumv v
    _ = (n : ℝ) * (2 * a ^ 2) := by simp
    _ = 32 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
      dsimp [a]
      field_simp [ne_of_gt (show (0 : ℝ) < n by exact_mod_cast hn)]
      ring

/-- The regular-degree form of the Lemma 3.5 factorial-moment bound, obtained from the adjacent
fibre ratios: in the regime `4 ≤ d = o(√n)`, eventually, for every class with `δ ≤ N₂` double
links, the class average of `∑_v deg_D(v) (deg_D(v) - 1)` is at most
`192 δ² · n d (d - 1) (d - 2) (d - 3) / (n d (d - 1))²`. -/
theorem mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_le_of_adjacentRatio
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        (∑ D : SimpleGraph (Fin n),
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) / C) *
            ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ)) ≤
          192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
              ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
  have hratio :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_ratio_relativeError
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
       let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
       let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
       3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  have hN2small : ∀ᶠ n : ℕ in atTop,
      ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) < (1 / 8 : ℝ) :=
    (tendsto_order.1 hN2).2 (1 / 8 : ℝ) (by norm_num)
  filter_upwards [hratio, hrect, hbudget, hsmall, hN2small, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hratio hrect hbudget hsmall hN2small hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hN2num :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.le_succ (mckayWormaldN2 n (d n))
    · norm_num
  have hN2quot :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) := by
    exact div_le_div_of_nonneg_right hN2num hnreal.le
  have hN2upper :
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) <
        (1 / 2 : ℝ) := by
    calc
      4 * ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) =
          4 * (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
      _ < (1 / 2 : ℝ) := by nlinarith [hN2small]
  have hN2ha :
      (4 : ℝ) * (mckayWormaldN2 n (d n) : ℝ) / (n : ℝ) ≤
        (1 / 2 : ℝ) := hN2quot.trans_lt hN2upper |>.le
  have hδnum :
      (4 : ℝ) * ((i.2.1.1 : ℕ) : ℝ) ≤
        4 * (mckayWormaldN2 n (d n) : ℝ) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by norm_num)
  have ha :
      4 * ((i.2.1.1 : ℕ) : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) := by
    exact (div_le_div_of_nonneg_right hδnum hnreal.le).trans hN2ha
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hpos : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d n →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card := by
    intro v r hrd hcap
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass r hrd hcap
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  have hεhalf : ε < (1 / 2 : ℝ) := by
    simpa [ε, A, B, S] using hsmall
  have hεratio : ε / (1 - ε) < (1 : ℝ) := by
    have hden : 0 < 1 - ε := by linarith
    apply (div_lt_iff₀ hden).2
    linarith
  have hstep : ∀ (v : Fin n) (r : ℕ), 1 ≤ r → r ≤ i.2.1.1 →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card →
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card →
      ∃ η : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card =
          ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
            (2 * (((d n - 2 * (r - 1) : ℕ) : ℝ) *
              (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)) /
              ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) * (1 + η) ∧
        |η| ≤ (1 : ℝ) := by
    intro v r hr hrd hnr hnprev
    have hresult := hratio i hi v r hr hrd hiell hit hnr hnprev
    dsimp only at hresult
    change ∃ η : ℝ,
      ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
          (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card =
        ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
          (2 * (((d n - 2 * (r - 1) : ℕ) : ℝ) *
            (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)) /
            ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1))) * (1 + η) ∧
        |η| ≤ ε / (1 - ε) at hresult
    obtain ⟨η, hηeq, hηbound⟩ := hresult
    exact ⟨η, hηeq, hηbound.trans hεratio.le⟩
  have hfinite :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_le_of_adjacentRatio
      i hiell hit hclass hn hdn ha hpos hstep
  dsimp only at hfinite
  have hdreal : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) < d n := by linarith
  have hdm1 : (0 : ℝ) < (d n : ℝ) - 1 := by linarith
  have hdm2 : (0 : ℝ) < (d n : ℝ) - 2 := by linarith
  have hdm3 : (0 : ℝ) < (d n : ℝ) - 3 := by linarith
  have hpoly :
      32 * (d n : ℝ) * ((d n : ℝ) - 1) ≤
        192 * ((d n : ℝ) - 2) * ((d n : ℝ) - 3) := by
    have hfactor :
        0 ≤ ((d n : ℝ) - 4) * (5 * (d n : ℝ) - 9) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith only [hfactor]
  have hM2pos :
      0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    exact mul_pos (mul_pos hnreal hd0) hdm1
  have hregularScale :
      (32 : ℝ) / (n : ℝ) ≤
        192 * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
    apply (div_le_div_iff₀ hnreal (sq_pos_of_pos hM2pos)).2
    have hfactor :
        0 ≤ (n : ℝ) ^ 2 * (d n : ℝ) * ((d n : ℝ) - 1) := by positivity
    calc
      32 * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 =
          ((n : ℝ) ^ 2 * (d n : ℝ) * ((d n : ℝ) - 1)) *
            (32 * (d n : ℝ) * ((d n : ℝ) - 1)) := by ring
      _ ≤ ((n : ℝ) ^ 2 * (d n : ℝ) * ((d n : ℝ) - 1)) *
          (192 * ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) :=
        mul_le_mul_of_nonneg_left hpoly hfactor
      _ = 192 * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) * (n : ℝ) := by ring
  have hscaled :=
    mul_le_mul_of_nonneg_left hregularScale
      (sq_nonneg ((i.2.1.1 : ℕ) : ℝ))
  calc
    (∑ D : SimpleGraph (Fin n),
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) *
          ((∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) : ℝ)) =
      (((∑ p : mckayWormaldConfigurationClass i,
        ∑ v : Fin n,
          mckayWormaldDoubleLinkCellDegree p.1.1 v *
            (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :=
      (mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_eq_fiber_weighted
        i hclass).symm
    _ ≤ 32 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 / (n : ℝ) := hfinite
    _ = ((i.2.1.1 : ℕ) : ℝ) ^ 2 * ((32 : ℝ) / (n : ℝ)) := by ring
    _ ≤ ((i.2.1.1 : ℕ) : ℝ) ^ 2 *
        (192 * ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2) := hscaled
    _ = 192 * ((i.2.1.1 : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
        ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by ring

/-- The normalized factorial-moment bound cancels the ordered same-cell-pair factor in the reverse
`Y₄` correction: `8 n d (d - 1) M₄ / C ≤ 1536 δ² (d - 2)(d - 3)`. -/
lemma mckayWormaldLemma35_factorial_correction_le_of_normalized_endpoint
    {n d δ C M₄ : ℕ}
    (hn : 0 < n) (hd : 4 ≤ d)
    (hM₄ :
      (M₄ : ℝ) / (C : ℝ) ≤
        192 * (δ : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    8 * ((n * d * (d - 1) : ℕ) : ℝ) / (C : ℝ) * (M₄ : ℝ) ≤
      1536 * (δ : ℝ) ^ 2 * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hM2 : (0 : ℝ) < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    positivity
  have hAcast :
      ((n * d * (d - 1) : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  calc
    8 * ((n * d * (d - 1) : ℕ) : ℝ) / (C : ℝ) * (M₄ : ℝ) =
        8 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) *
          ((M₄ : ℝ) / (C : ℝ)) := by rw [hAcast]; ring
    _ ≤ 8 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) *
        (192 * (δ : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hM₄ (by positivity)
    _ = 1536 * (δ : ℝ) ^ 2 * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
      field_simp [ne_of_gt hM2]
      ring

/-- The selector-level lower factorial-moment estimate supplies the signed
direction required by the averaged forward switching count. -/
theorem mckayWormaldSelectors_eventually_normalizedDoubleLinkDegreeFactorial_sum_ge_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
        let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
        let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
        (((∑ p : mckayWormaldConfigurationClass i,
          ∑ v : Fin n,
            mckayWormaldDoubleLinkCellDegree p.1.1 v *
              (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) / C) ≥
          ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
            ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) / C *
              q r * (1 - E r) * (r * (r - 1) : ℝ) := by
  have hQ :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError_of_simpleRegularGraph
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hQ, hrect, hbudget, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hQ hrect hbudget hdn hpar' hn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  dsimp only
  let q : ℕ → ℝ := fun r => mckayWormaldLemma35Q n (d n) i.2.1.1 r
  let E : ℕ → ℝ := fun r => mckayWormaldLemma35SelectorError n (d n) r
  have hclassFixed : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have h0 : ∀ v : Fin n,
      0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card := by
    intro v
    exact mckayWormaldLemma35_vertexFiber_card_pos_of_class_card_pos
      i v hn hdn hpar' hi hbudget hiell hit hclass 0 (by omega) (by omega)
  have hnreal : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hM2 : 0 < (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have hdn0 : (0 : ℝ) < d n := by
      have hdn4 : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
      linarith
    have hdnm1 : (0 : ℝ) < (d n : ℝ) - 1 := by
      have hdn4 : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
      linarith
    positivity
  have hq0 : ∀ r ≤ i.2.1.1, 0 ≤ q r := by
    intro r hr
    dsimp [q, mckayWormaldLemma35Q]
    have hnum' : 0 ≤
        (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
          (((d n).descFactorial (2 * r) : ℕ) : ℝ) := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hden' : 0 ≤
        (r.factorial : ℝ) *
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ r := by
      exact le_of_lt
        (mul_pos (by exact_mod_cast Nat.factorial_pos r) (pow_pos hM2 _))
    exact div_nonneg hnum' hden'
  have hqzero : ∀ r ≤ i.2.1.1, ¬ 2 * r ≤ d n → q r = 0 := by
    intro r hr hcap
    dsimp [q]
    exact mckayWormaldLemma35Q_eq_zero_of_not_capacity hcap
  have hq : ∀ (v : Fin n) (r : ℕ), r ≤ i.2.1.1 → 2 * r ≤ d n →
      ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          q r * (1 + z) ∧ |z| ≤ E r := by
    intro v r hrd hcap
    have hresult := hQ i hi v r hrd hiell hit hcap
    change ∃ z : ℝ,
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card : ℝ) /
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card =
          mckayWormaldLemma35Q n (d n) i.2.1.1 r * (1 + z) ∧
            |z| ≤ mckayWormaldLemma35SelectorError n (d n) r
    exact hresult
  have haggregate :=
    mckayWormaldConfigurationClass_normalizedDoubleLinkDegreeFactorial_sum_ge_of_Q
      i hclass h0 q E hq0 hqzero hq
  change
    (((∑ p : mckayWormaldConfigurationClass i,
      ∑ v : Fin n,
        mckayWormaldDoubleLinkCellDegree p.1.1 v *
          (mckayWormaldDoubleLinkCellDegree p.1.1 v - 1) : ℕ) : ℝ) /
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≥
      ∑ v : Fin n, ∑ r ∈ Finset.range (i.2.1.1 + 1),
        ((mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          q r * (1 - E r) * (r * (r - 1) : ℝ)
  exact haggregate

end
end
end Games.FeigeKilian
