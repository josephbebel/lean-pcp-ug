import PCP.Dinur.LongCode.AppendixB

/-!
# Lemma 7.2: soundness of the nearest-dictator decoder (Dinur §7)

This module proves the main step of Lemma 7.2 of Dinur, *The PCP theorem by gap
amplification* (soundness of the long-code assignment tester), from the Appendix-B soundness
theorem `ConcreteAppendixBTest_strongSoundness`.

The decoder is the nearest-dictator map `nearestDictator A` (the codeword `Acode a`
closest to `A` in `wordDist`).  The list-decoding fact `decode_far_of_not_sat`: if
the decoded value is not `ψ`-satisfying, then `A` is at least `¼`-far from every
`ψ`-satisfying dictator.  This uses that distinct dictators are exactly `½`-far
(`Acode_half_far`) together with the triangle inequality for `wordDist`: two dictators
within `<¼` of `A` would be `<½` apart, which is impossible.

Combined with Appendix-B strong soundness at `δ = ¼`, the modified test `T′` then rejects
any folded `A` whose decoded value fails `ψ` with probability `≥ c/8`
(`concrete_decode_modifiedReject_lb`).  This is the per-block rejection bound required by a
`ListDecoderTester`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-! ### `wordDist` is a metric (symmetry + triangle inequality) -/

/-- `wordDist` is symmetric: disagreement is a symmetric relation. -/
theorem wordDist_comm {s : ℕ} (A B : LongCodeWord s) : wordDist A B = wordDist B A := by
  classical
  unfold wordDist
  have hset : (Finset.univ.filter (fun f : LongCodeInput s => A f ≠ B f))
      = (Finset.univ.filter (fun f : LongCodeInput s => B f ≠ A f)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_comm
  rw [hset]

/-- The triangle inequality for `wordDist`: the disagreement set of `(A,C)` is contained
in the union of the `(A,B)` and `(B,C)` disagreement sets. -/
theorem wordDist_triangle {s : ℕ} (A B C : LongCodeWord s) :
    wordDist A C ≤ wordDist A B + wordDist B C := by
  classical
  unfold wordDist
  set N : ℝ := (Fintype.card (LongCodeInput s) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set DAC := Finset.univ.filter (fun f : LongCodeInput s => A f ≠ C f) with hDAC
  set DAB := Finset.univ.filter (fun f : LongCodeInput s => A f ≠ B f) with hDAB
  set DBC := Finset.univ.filter (fun f : LongCodeInput s => B f ≠ C f) with hDBC
  have hsub : DAC ⊆ DAB ∪ DBC := by
    intro f hf
    rw [hDAC, Finset.mem_filter] at hf
    rw [Finset.mem_union, hDAB, hDBC, Finset.mem_filter, Finset.mem_filter]
    by_cases hAB : A f = B f
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hAB]; exact hf.2
    · left; exact ⟨Finset.mem_univ _, hAB⟩
  have hcard : DAC.card ≤ DAB.card + DBC.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  rw [← add_div]
  gcongr
  exact_mod_cast hcard

theorem wordDist_nonneg' {s : ℕ} (A B : LongCodeWord s) : 0 ≤ wordDist A B :=
  wordDist_nonneg A B

/-! ### The nearest-dictator decoder -/

/-- The **nearest-dictator decoder**: the codeword `Acode a` closest to `A` in `wordDist`
(an arbitrary argmin; the finite dictator set `Fin s → Bool` is nonempty). -/
noncomputable def nearestDictator {s : ℕ} (A : LongCodeWord s) : Fin s → Bool :=
  (Finset.exists_min_image Finset.univ (fun a => wordDist A (Acode a))
    Finset.univ_nonempty).choose

/-- `nearestDictator A` achieves the minimum `wordDist` over all dictators. -/
theorem nearestDictator_min {s : ℕ} (A : LongCodeWord s) (a : Fin s → Bool) :
    wordDist A (Acode (nearestDictator A)) ≤ wordDist A (Acode a) :=
  (Finset.exists_min_image Finset.univ (fun a => wordDist A (Acode a))
    Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- **The list-decoding fact** (Dinur §7): if the decoded value `nearestDictator A` is not
`ψ`-satisfying, then `A` is `≥ ¼`-far from every `ψ`-satisfying dictator.  Two dictators
both within `<¼` of `A` would be `<½` apart, contradicting `Acode_half_far`. -/
theorem decode_far_of_not_sat {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hψ : ψ (nearestDictator A) = false) :
    ∀ a : Fin s → Bool, ψ a = true → (1 / 4 : ℝ) ≤ wordDist A (Acode a) := by
  intro a ha
  by_contra hlt
  push Not at hlt
  have hmin := nearestDictator_min A a
  have h0 : wordDist A (Acode (nearestDictator A)) < 1 / 4 := lt_of_le_of_lt hmin hlt
  by_cases hne : nearestDictator A = a
  · rw [hne, ha] at hψ; exact absurd hψ (by decide)
  · have htri := wordDist_triangle (Acode (nearestDictator A)) A (Acode a)
    rw [wordDist_comm (Acode (nearestDictator A)) A, Acode_half_far hne] at htri
    linarith

/-! ### Per-block soundness of the modified test `T′` -/

/-- **Lemma 7.2 (single-block soundness)** (Dinur §7).  Assuming the Friedgut–Kalai–Naor
theorem in the form `FKN_FirstTwoLevels`, there is `β > 0` such that the modified test `T′`
rejects every folded `A` whose decoded value `nearestDictator A` fails `ψ` with probability
at least `β`, for every source word `σ`.  The proof takes `β = c/8`, where `c` is the
Appendix-B soundness constant: `ConcreteAppendixBTest_strongSoundness` at `δ = ¼`
(justified by `decode_far_of_not_sat`) bounds the test-branch rejection by `c/4`, and the
parity-branch rejection is nonnegative. -/
theorem concrete_decode_modifiedReject_lb {s : ℕ} (hFKN : FKN_FirstTwoLevels) :
    ∃ β : ℝ, 0 < β ∧ ∀ (ψ : LongCodeInput s) (σ : Fin s → Bool) (A : LongCodeWord s),
      Folded ψ A → ψ (nearestDictator A) = false →
        β ≤ modifiedRejectProb (ConcreteAppendixBTest s) σ A := by
  obtain ⟨c, hcpos, hsound⟩ := ConcreteAppendixBTest_strongSoundness (s := s) hFKN
  refine ⟨c / 8, by positivity, ?_⟩
  intro ψ σ A hF hψ
  have hfar := decode_far_of_not_sat hψ
  have hrej : c * (1 / 4) ≤ (ConcreteAppendixBTest s).rejectProb A :=
    hsound ψ A hF (1 / 4) (by norm_num) (by norm_num) hfar
  have hpar : 0 ≤ parityReject σ A := parityReject_nonneg σ A
  unfold modifiedRejectProb
  nlinarith [hrej, hpar]

end LongCode
end
end PCP.Dinur
