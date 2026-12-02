import PCP.LinearAlgebra.SpanProbability
import PCP.MRLowDegree.ManifoldLDT.Sampler

/-!
# Degenerate-span probabilities for the manifold sampler

The analysis of the manifold low-degree test of Figure 8 of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*, discards samples whose base point and two subfield
directions are degenerate.  This file bounds the probability of the event
`manifoldDegenerateSpanSurrogate`: the two directions in `K^m` are dependent (the first is zero or
the second lies in the `K`-span of the first), or the base point in `F^m` lies in the `F`-span of
the embedded directions.  Its probability is at most
`1/|K|^m + |K|/|K|^m + |F|²/|F|^m`, and at most `2/|K|^(m-1) + |F|²/|F|^m` for `m > 0`.  The
general span estimates are in `PCP.LinearAlgebra.SpanProbability`.  This file does not relate
this event to the bad event of the paper's sampler.
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Probability PCP.ReedMuller

open scoped BigOperators

noncomputable section

section ManifoldSpan

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype F]
variable {m : ℕ}

/--
For fixed subfield directions, a random large-field base point lies in their
embedded `F`-span with probability at most `|F|^2 / |F|^m`.
-/
theorem eventProb_mem_embeddedDirection_span_pair_le
    (y₁ y₂ : ManifoldDirection K m) :
    eventProb (fun z : ManifoldAmbient F m =>
        z ∈ Submodule.span F
          ({embeddedDirection (F := F) y₁, embeddedDirection (F := F) y₂} :
            Set (ManifoldAmbient F m))) ≤
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
  exact eventProb_mem_span_pair_le (K := F) m
    (embeddedDirection (F := F) y₁) (embeddedDirection (F := F) y₂)

/-- The randomness of the degeneracy calculation: a base point in `F^m` and two directions in
`K^m`. -/
abbrev ManifoldDegenerateSpanSample (K F : Type*) (m : ℕ) :=
  ManifoldAmbient F m × (ManifoldDirection K m × ManifoldDirection K m)

/--
The two subfield directions are dependent: the first is zero or the second lies in the `K`-span of
the first.
-/
def manifoldDirectionPairBad (sample : ManifoldDegenerateSpanSample K F m) : Prop :=
  sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1)

/--
The base point lies in the `F`-span of the two embedded subfield directions.
-/
def manifoldBasePointInDirectionSpan (sample : ManifoldDegenerateSpanSample K F m) : Prop :=
  sample.1 ∈ Submodule.span F
    ({embeddedDirection (F := F) sample.2.1, embeddedDirection (F := F) sample.2.2} :
      Set (ManifoldAmbient F m))

/-- The degenerate event: the directions are dependent (`manifoldDirectionPairBad`) or the base
point lies in their span (`manifoldBasePointInDirectionSpan`). -/
def manifoldDegenerateSpanSurrogate
    (sample : ManifoldDegenerateSpanSample K F m) : Prop :=
  manifoldDirectionPairBad (K := K) (F := F) sample ∨
    manifoldBasePointInDirectionSpan (K := K) (F := F) sample

/--
The degenerate event has probability at most `1/|K|^m + |K|/|K|^m` (dependent directions) plus
`|F|²/|F|^m` (base point in the span of the directions), by a union bound.
-/
theorem eventProb_manifoldDegenerateSpanSurrogate_le
    [Fintype K] [DecidableEq K] :
    eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
      (1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
  classical
  have hor := eventProb_or_le
    (Ω := ManifoldDegenerateSpanSample K F m)
    (A := manifoldDirectionPairBad (K := K) (F := F) (m := m))
    (B := manifoldBasePointInDirectionSpan (K := K) (F := F) (m := m))
  have hdir : eventProb (manifoldDirectionPairBad (K := K) (F := F) (m := m)) ≤
      1 / (Fintype.card K : ℝ) ^ m +
        (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
    apply eventProb_prod_le_of_right_fiber_bound
      (A := ManifoldAmbient F m)
      (B := ManifoldDirection K m × ManifoldDirection K m)
      (E := manifoldDirectionPairBad (K := K) (F := F) (m := m))
    intro z
    simpa [manifoldDirectionPairBad, ManifoldDegenerateSpanSample] using
      eventProb_pair_first_zero_or_second_mem_span_first_le (K := K) m
  have hbase : eventProb (manifoldBasePointInDirectionSpan (K := K) (F := F) (m := m)) ≤
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
    apply eventProb_prod_le_of_left_fiber_bound
      (A := ManifoldAmbient F m)
      (B := ManifoldDirection K m × ManifoldDirection K m)
      (E := manifoldBasePointInDirectionSpan (K := K) (F := F) (m := m))
    intro yy
    simpa [manifoldBasePointInDirectionSpan, ManifoldDegenerateSpanSample] using
      eventProb_mem_embeddedDirection_span_pair_le (K := K) (F := F)
        (m := m) yy.1 yy.2
  have hmono :
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
        eventProb (fun sample : ManifoldDegenerateSpanSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) sample ∨
            manifoldBasePointInDirectionSpan (K := K) (F := F) sample) := by
    apply eventProb_mono
    intro sample hsample
    simpa [manifoldDegenerateSpanSurrogate] using hsample
  nlinarith

/--
The degenerate event has probability at most `2|K|/|K|^m + |F|²/|F|^m`.
-/
theorem eventProb_manifoldDegenerateSpanSurrogate_le_two_mul
    [Fintype K] [DecidableEq K] :
    eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
      2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
  have hraw := eventProb_manifoldDegenerateSpanSurrogate_le
    (K := K) (F := F) (m := m)
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hden_pos : 0 < (Fintype.card K : ℝ) ^ m := by
    positivity
  have hdir :
      1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m ≤
        2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
    have hnum : (1 : ℝ) + (Fintype.card K : ℝ) ≤
        2 * (Fintype.card K : ℝ) := by
      nlinarith
    calc
      1 / (Fintype.card K : ℝ) ^ m +
          (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m
          = (1 + (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m := by
            ring
      _ ≤ (2 * (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m := by
            exact div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
            ring
  nlinarith

/--
For `m > 0`, the degenerate event has probability at most `2/|K|^(m-1) + |F|²/|F|^m`.
-/
theorem eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
    [Fintype K] [DecidableEq K] (hm : 0 < m) :
    eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
      2 / (Fintype.card K : ℝ) ^ (m - 1) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
  have h := eventProb_manifoldDegenerateSpanSurrogate_le_two_mul
    (K := K) (F := F) (m := m)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  calc
    eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m' + 1))
        ≤ 2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ (m' + 1) +
          (Fintype.card F : ℝ) ^ (2 : ℕ) /
            (Fintype.card F : ℝ) ^ (m' + 1) := h
    _ = 2 / (Fintype.card K : ℝ) ^ m' +
          (Fintype.card F : ℝ) ^ (2 : ℕ) /
            (Fintype.card F : ℝ) ^ (m' + 1) := by
        rw [pow_succ (Fintype.card K : ℝ) m']
        field_simp [hcard_ne]

end ManifoldSpan

end

end ReedMuller
end PCP.MRLowDegree
