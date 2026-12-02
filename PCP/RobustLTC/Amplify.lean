import PCP.RobustLTC.Proximity
import Probability.Events.Basic
import Probability.Events.FiniteField
import PCP.Composition.PaperSoundness
import PCP.Repetition.Independent

/-!
# Amplification of a robust tester by repetition

This file proves Proposition 2.3 (amplification) of Ben-Sasson–Sudan, *Robust Locally Testable
Codes and Products of Codes*, for a Tanner tester. If `(G, C)` is `α`-robust, a word at distance
`δ` from the Tanner product code has a local view outside `C` at a `≥ αδ` fraction of right
vertices; repeating the test `c ≥ 1/α` times independently and rejecting when some view is not a
codeword rejects with probability at least `δ/2`, while codewords are always accepted. The
repeated test is also given by an explicit query map into `Fin (c * t)`
(`repeatedTannerQuery`), and the repetition count can be taken to be `⌈1/α⌉`.
-/

namespace PCP.RobustLTC
section
namespace Amplify

noncomputable section

open OrderedBipartiteGraph

/-- If `(G, C)` is `α`-robust and `C` is nonempty, the fraction of right vertices whose local
view of `r` is not in `C` is at least `α · δ(r, tannerProduct G C)`. -/
theorem positiveLocalDistance_eventProb_ge
    {Left Right Alphabet : Type*} {t : ℕ}
    [Fintype Left] [Fintype Right] [Nonempty Right]
    [Fintype Alphabet] [DecidableEq Left] [DecidableEq Alphabet]
    [Nonempty (Fin t)]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (hC : C.Nonempty) (α : ℝ)
    (hrob : IsRobust G C α)
    (r : Word Left Alphabet) :
    α * distanceToCode (tannerProduct G C) r ≤
      Probability.eventProb (fun j : Right =>
        0 < distanceToCode C (OrderedBipartiteGraph.view G r j)) := by
  rcases hC with ⟨c, hc⟩
  have hpoint :
      ∀ j : Right,
        distanceToCode C (OrderedBipartiteGraph.view G r j) ≤
          if 0 < distanceToCode C (OrderedBipartiteGraph.view G r j)
          then (1 : ℝ) else 0 := by
    intro j
    by_cases hj : 0 < distanceToCode C (OrderedBipartiteGraph.view G r j)
    · have hle := distanceToCode_le
        (r := OrderedBipartiteGraph.view G r j) (c := c) hc
      have hone := Proximity.relativeDistance_le_one_of_nonempty
        (OrderedBipartiteGraph.view G r j) c
      simpa [hj] using hle.trans hone
    · have hnonneg := distanceToCode_nonneg C
        (OrderedBipartiteGraph.view G r j)
      have hzero :
          distanceToCode C (OrderedBipartiteGraph.view G r j) = 0 :=
        le_antisymm (le_of_not_gt hj) hnonneg
      simp [hzero]
  calc
    α * distanceToCode (tannerProduct G C) r ≤
        expectedRobustness G C r := hrob.2 r
    _ = Probability.avg (fun j : Right =>
          distanceToCode C (OrderedBipartiteGraph.view G r j)) := rfl
    _ ≤ Probability.avg (fun j : Right =>
          if 0 < distanceToCode C (OrderedBipartiteGraph.view G r j)
          then (1 : ℝ) else 0) := Probability.avg_le_avg hpoint
    _ = Probability.eventProb (fun j : Right =>
          0 < distanceToCode C (OrderedBipartiteGraph.view G r j)) := rfl

/-- The one-test bound with `α` replaced by `1/c` for a repetition count `c` with `1/c ≤ α`: the
rejecting fraction of right vertices is at least `δ(r, tannerProduct G C) / c`. -/
theorem positiveLocalDistance_eventProb_ge_div
    {Left Right Alphabet : Type*} {t : ℕ}
    [Fintype Left] [Fintype Right] [Nonempty Right]
    [Fintype Alphabet] [DecidableEq Left] [DecidableEq Alphabet]
    [Nonempty (Fin t)]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (hC : C.Nonempty) (α : ℝ)
    (hrob : IsRobust G C α)
    {c : ℕ} (_hc : 0 < c) (hαc : (1 : ℝ) / (c : ℝ) ≤ α)
    (r : Word Left Alphabet) :
    distanceToCode (tannerProduct G C) r / (c : ℝ) ≤
      Probability.eventProb (fun j : Right =>
        0 < distanceToCode C (OrderedBipartiteGraph.view G r j)) := by
  have hδ : 0 ≤ distanceToCode (tannerProduct G C) r :=
    distanceToCode_nonneg _ _
  have hscale :
      distanceToCode (tannerProduct G C) r / (c : ℝ) ≤
        α * distanceToCode (tannerProduct G C) r := by
    calc
      distanceToCode (tannerProduct G C) r / (c : ℝ) =
          ((1 : ℝ) / (c : ℝ)) * distanceToCode (tannerProduct G C) r := by
            ring
      _ ≤ α * distanceToCode (tannerProduct G C) r :=
        mul_le_mul_of_nonneg_right hαc hδ
  exact hscale.trans (positiveLocalDistance_eventProb_ge G C hC α hrob r)

/-- For `c > 0` and `0 ≤ δ ≤ 1`, `δ/2 ≤ 1 - (1 - δ/c)^c`: the probability that at least one of
`c` independent tests with rejection probability `δ/c` rejects. The proof uses the second-order
bound `(1 - x)^n ≤ 1 - n x + n² x² / 2`. -/
theorem one_sub_pow_le_one_sub_half_mul
    {δ : ℝ} {c : ℕ} (hc : 0 < c)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ 1 - (1 - δ / (c : ℝ)) ^ c := by
  have hpow_aux :
      ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ,
        (1 - x) ^ n ≤
          1 - (n : ℝ) * x + (n : ℝ) ^ 2 / 2 * x ^ 2 := by
    intro x hx0 hx1 n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hbase : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        have hmul := mul_le_mul_of_nonneg_right ih hbase
        have hnonneg : 0 ≤ (n : ℝ) ^ 2 * x ^ 3 := by positivity
        calc
          (1 - x) ^ (Nat.succ n) =
              (1 - x) ^ n * (1 - x) := by rw [pow_succ]
          _ ≤ (1 - (n : ℝ) * x + (n : ℝ) ^ 2 / 2 * x ^ 2) *
                (1 - x) := hmul
          _ ≤ 1 - (Nat.succ n : ℕ) * x +
                (Nat.succ n : ℕ) ^ 2 / 2 * x ^ 2 := by
            norm_num [Nat.cast_add, Nat.cast_one, pow_succ]
            nlinarith [sq_nonneg x, hnonneg]
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hδc : δ / (c : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hcR).2
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hc))
    nlinarith
  have hpow := hpow_aux (div_nonneg hδ0 (le_of_lt hcR)) hδc c
  have hsq : δ ^ 2 ≤ δ := by
    nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hδ1)]
  have hbound : (1 - δ / (c : ℝ)) ^ c ≤ 1 - δ / 2 := by
    calc
      (1 - δ / (c : ℝ)) ^ c ≤
          1 - (c : ℝ) * (δ / (c : ℝ)) +
            (c : ℝ) ^ 2 / 2 * (δ / (c : ℝ)) ^ 2 := hpow
      _ = 1 - δ + δ ^ 2 / 2 := by
        field_simp [ne_of_gt hcR]
      _ ≤ 1 - δ / 2 := by nlinarith
  linarith

/-- Proposition 2.3 (soundness): if `(G, C)` is `α`-robust and `1/c ≤ α`, then for `c`
independent uniform right vertices, the probability that some local view of `r` is not in `C` is
at least half the distance of `r` from the Tanner product code. -/
theorem repeatedPositiveLocalDistance_eventProb_ge_half
    {Left Right Alphabet : Type*} {t : ℕ}
    [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right]
    [Fintype Alphabet] [DecidableEq Left] [DecidableEq Alphabet]
    [Nonempty (Fin t)]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (hC : C.Nonempty)
    (hGlobal : (tannerProduct G C).Nonempty)
    (α : ℝ) (hrob : IsRobust G C α)
    {c : ℕ} (hc : 0 < c) (hαc : (1 : ℝ) / (c : ℝ) ≤ α)
    (r : Word Left Alphabet) :
    distanceToCode (tannerProduct G C) r / 2 ≤
      Probability.eventProb (fun s : Fin c → Right =>
        ∃ i : Fin c,
          0 < distanceToCode C
            (OrderedBipartiteGraph.view G r (s i))) := by
  let δ : ℝ := distanceToCode (tannerProduct G C) r
  let Reject : Right → Prop := fun j =>
    0 < distanceToCode C (OrderedBipartiteGraph.view G r j)
  let AllGood : (Fin c → Right) → Prop :=
    fun s => ∀ i : Fin c, ¬ Reject (s i)
  have hbase : δ / (c : ℝ) ≤ Probability.eventProb Reject := by
    dsimp [δ, Reject]
    exact positiveLocalDistance_eventProb_ge_div G C hC α hrob hc hαc r
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact distanceToCode_nonneg _ _
  rcases hGlobal with ⟨w, hw⟩
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact (distanceToCode_le hw).trans
      (Proximity.relativeDistance_le_one_of_nonempty r w)
  have hcompReject : Probability.eventProb (fun j : Right => ¬ Reject j) =
      1 - Probability.eventProb Reject :=
    Probability.eventProb_not_eq_one_sub Reject
  have hAll : Probability.eventProb AllGood =
      (1 - Probability.eventProb Reject) ^ c := by
    calc
      Probability.eventProb AllGood =
          (Probability.eventProb (fun j : Right => ¬ Reject j)) ^ c := by
            simpa [AllGood] using
              (PCP.HitterSampler.independent_all_eventProb_eq_pow
                (Rand := Right) (A := fun j : Right => ¬ Reject j) c)
      _ = (1 - Probability.eventProb Reject) ^ c := by rw [hcompReject]
  have hcompAll :
      Probability.eventProb (fun s : Fin c → Right => ¬ AllGood s) =
        1 - Probability.eventProb AllGood :=
    Probability.eventProb_not_eq_one_sub AllGood
  have hevent :
      Probability.eventProb (fun s : Fin c → Right => ∃ i : Fin c, Reject (s i)) =
        Probability.eventProb (fun s : Fin c → Right => ¬ AllGood s) := by
    apply congrArg Probability.eventProb
    funext s
    simp [AllGood]
  have hprob_le_one : Probability.eventProb Reject ≤ 1 :=
    Probability.eventProb_le_one Reject
  have hbase' : 1 - Probability.eventProb Reject ≤ 1 - δ / (c : ℝ) := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - Probability.eventProb Reject :=
    sub_nonneg.mpr hprob_le_one
  have hpow :
      (1 - Probability.eventProb Reject) ^ c ≤
        (1 - δ / (c : ℝ)) ^ c :=
    pow_le_pow_left₀ hbase_nonneg hbase' c
  calc
    distanceToCode (tannerProduct G C) r / 2 = δ / 2 := by rfl
    _ ≤ 1 - (1 - δ / (c : ℝ)) ^ c :=
      one_sub_pow_le_one_sub_half_mul hc hδ hδ1
    _ ≤ 1 - (1 - Probability.eventProb Reject) ^ c := by linarith
    _ = 1 - Probability.eventProb AllGood := by rw [hAll]
    _ = Probability.eventProb (fun s : Fin c → Right => ¬ AllGood s) :=
      hcompAll.symm
    _ = Probability.eventProb (fun s : Fin c → Right => ∃ i : Fin c, Reject (s i)) :=
      hevent.symm
    _ = Probability.eventProb (fun s : Fin c → Right =>
          ∃ i : Fin c,
            0 < distanceToCode C
              (OrderedBipartiteGraph.view G r (s i))) := by
      rfl

/-! ### Explicit query map for repeated Tanner tests -/

/-- The left vertex read by query `q : Fin (c * t)` of the repeated Tanner test on the right
vertices `s`: `q` encodes a pair `(i, q')` and is the `q'`-th neighbour of `s i`. -/
def repeatedTannerQuery
    {Left Right : Type*} {t c : ℕ}
    (G : OrderedBipartiteGraph Left Right t)
    (s : Fin c → Right) (q : Fin (c * t)) : Left :=
  let iq := (finProdFinEquiv (m := c) (n := t)).symm q
  G.neighborhood (s iq.1) iq.2

/-- The `c * t` symbols of `r` read by the repeated Tanner test on the right vertices `s`. -/
def repeatedTannerQueryWord
    {Left Right Alphabet : Type*} {t c : ℕ}
    (G : OrderedBipartiteGraph Left Right t)
    (r : Word Left Alphabet) (s : Fin c → Right) :
    Fin (c * t) → Alphabet :=
  fun q => r (repeatedTannerQuery G s q)

/-- The `i`-th block of `t` symbols read by the repeated test is the local view of `r` at
`s i`. -/
theorem repeatedTannerQueryWord_slice_eq_view
    {Left Right Alphabet : Type*} {t c : ℕ}
    (G : OrderedBipartiteGraph Left Right t)
    (r : Word Left Alphabet) (s : Fin c → Right) (i : Fin c) :
    (fun q : Fin t =>
      repeatedTannerQueryWord G r s
        (finProdFinEquiv (m := c) (n := t) (i, q))) =
      OrderedBipartiteGraph.view G r (s i) := by
  funext q
  simp [repeatedTannerQueryWord, repeatedTannerQuery,
    OrderedBipartiteGraph.view]

/-- Completeness of the repeated test: for a Tanner product codeword, every block of the repeated
query word lies in the local code `C`. -/
theorem repeatedTannerQueryWord_mem_of_tannerProduct
    {Left Right Alphabet : Type*} {t c : ℕ}
    [Fintype Right]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (r : Word Left Alphabet)
    (hr : r ∈ tannerProduct G C)
    (s : Fin c → Right) (i : Fin c) :
    (fun q : Fin t =>
      repeatedTannerQueryWord G r s
        (finProdFinEquiv (m := c) (n := t) (i, q))) ∈ C := by
  simpa only [repeatedTannerQueryWord_slice_eq_view] using hr (s i)

/-- A Tanner product codeword is rejected by the repeated test with probability `0`. -/
theorem repeatedPositiveLocalDistance_eventProb_eq_zero_of_mem_tannerProduct
    {Left Right Alphabet : Type*} {t c : ℕ}
    [Fintype Right] [Fintype Alphabet] [DecidableEq Alphabet]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (r : Word Left Alphabet)
    (hr : r ∈ tannerProduct G C) :
    Probability.eventProb
      (fun s : Fin c → Right =>
        ∃ i : Fin c,
          0 < distanceToCode C
            (fun q : Fin t =>
              repeatedTannerQueryWord G r s
                (finProdFinEquiv (m := c) (n := t) (i, q)))) = 0 := by
  have hzero :
      ∀ s : Fin c → Right,
        ¬ ∃ i : Fin c,
          0 < distanceToCode C
            (fun q : Fin t =>
              repeatedTannerQueryWord G r s
                (finProdFinEquiv (m := c) (n := t) (i, q))) := by
    intro s h
    rcases h with ⟨i, hi⟩
    have hmem :=
      repeatedTannerQueryWord_mem_of_tannerProduct G C r hr s i
    have hle := distanceToCode_le
      (r := fun q : Fin t =>
        repeatedTannerQueryWord G r s
          (finProdFinEquiv (m := c) (n := t) (i, q))) hmem
    have hle0 :
        distanceToCode C
            (fun q : Fin t =>
              repeatedTannerQueryWord G r s
                (finProdFinEquiv (m := c) (n := t) (i, q))) ≤ 0 := by
      simpa [relativeDistance] using hle
    have hnonneg := distanceToCode_nonneg C
      (fun q : Fin t =>
        repeatedTannerQueryWord G r s
          (finProdFinEquiv (m := c) (n := t) (i, q)))
    have hz : distanceToCode C
        (fun q : Fin t =>
          repeatedTannerQueryWord G r s
            (finProdFinEquiv (m := c) (n := t) (i, q))) = 0 :=
      le_antisymm hle0 hnonneg
    simp [hz] at hi
  have hevent :
      (fun s : Fin c → Right =>
        ∃ i : Fin c,
          0 < distanceToCode C
            (fun q : Fin t =>
              repeatedTannerQueryWord G r s
                (finProdFinEquiv (m := c) (n := t) (i, q)))) =
      (fun _ : Fin c → Right => False) := by
    funext s
    apply propext
    constructor
    · exact hzero s
    · intro hfalse
      exact hfalse.elim
  rw [hevent]
  exact Probability.eventProb_false

/-- Proposition 2.3 (soundness) for the repeated test stated through its explicit query word on
`Fin (c * t)`: if `(G, C)` is `α`-robust and `1/c ≤ α`, the probability that some block of the
query word is not in `C` is at least `δ(r, tannerProduct G C) / 2`. -/
theorem repeatedPositiveLocalDistance_eventProb_ge_half_of_explicit_queries
    {Left Right Alphabet : Type*} {t : ℕ}
    [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right]
    [Fintype Alphabet] [DecidableEq Left] [DecidableEq Alphabet]
    [Nonempty (Fin t)]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (hC : C.Nonempty)
    (hGlobal : (tannerProduct G C).Nonempty)
    {α : ℝ} (_hα : 0 < α) (hrob : IsRobust G C α)
    {c : ℕ} (hc : 0 < c) (hαc : (1 : ℝ) / (c : ℝ) ≤ α)
    (r : Word Left Alphabet) :
    distanceToCode (tannerProduct G C) r / 2 ≤
      Probability.eventProb (fun s : Fin c → Right =>
        ∃ i : Fin c,
          0 < distanceToCode C
            (fun q : Fin t =>
              repeatedTannerQueryWord G r s
                (finProdFinEquiv (m := c) (n := t) (i, q)))) := by
  simpa only [repeatedTannerQueryWord_slice_eq_view] using
    (repeatedPositiveLocalDistance_eventProb_ge_half
      G C hC hGlobal α hrob hc hαc r)

/-- Proposition 2.3 (soundness) with the repetition count `c = ⌈1/α⌉`, for `α > 0`. -/
theorem repeatedPositiveLocalDistance_eventProb_ge_half_of_ceil
    {Left Right Alphabet : Type*} {t : ℕ}
    [Fintype Left] [Nonempty Left] [Fintype Right] [Nonempty Right]
    [Fintype Alphabet] [DecidableEq Left] [DecidableEq Alphabet]
    [Nonempty (Fin t)]
    (G : OrderedBipartiteGraph Left Right t)
    (C : Set (Word (Fin t) Alphabet))
    (hC : C.Nonempty)
    (hGlobal : (tannerProduct G C).Nonempty)
    {α : ℝ} (hα : 0 < α) (hrob : IsRobust G C α)
    (r : Word Left Alphabet) :
    distanceToCode (tannerProduct G C) r / 2 ≤
      Probability.eventProb (fun s : Fin (Nat.ceil (1 / α)) → Right =>
        ∃ i : Fin (Nat.ceil (1 / α)),
          0 < distanceToCode C
            (OrderedBipartiteGraph.view G r (s i))) := by
  have hc : 0 < Nat.ceil (1 / α) := Nat.ceil_pos.mpr (by positivity)
  have hceil : (1 / α : ℝ) ≤ (Nat.ceil (1 / α) : ℝ) :=
    Nat.le_ceil _
  have hαc : (1 : ℝ) / (Nat.ceil (1 / α) : ℝ) ≤ α := by
    have hpos : (0 : ℝ) < 1 / α := by positivity
    calc
      (1 : ℝ) / (Nat.ceil (1 / α) : ℝ) ≤ 1 / (1 / α : ℝ) :=
        one_div_le_one_div_of_le hpos hceil
      _ = α := by field_simp
  exact repeatedPositiveLocalDistance_eventProb_ge_half G C hC hGlobal α hrob
    hc hαc r

end
end Amplify
end
end PCP.RobustLTC
