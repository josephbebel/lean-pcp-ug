import Slice.Harmonic.PairChoice.Core

import Slice.CondCard
import Slice.Harmonic.MeasureComparison

/-!
# Pair-difference moments on the slice

On `Slice n r` with `2d ≤ n` and `d ≤ r`, the number of slice sets containing exactly one
element of each of the first `d` pairs `{2t, 2t+1}` is `2^d · choose (n-2d) (r-d)`
(`card_goodPairs`), so `E[∏_{t<d} (x_{2t} - x_{2t+1})²] = 2^d · choose (n-2d) (r-d) / choose n r`
(`avg_pairDiffSq_prod`).
-/

open Finset

namespace Slice
open Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r d : ℕ} [DecidableEq (Fin n)]

section PairChoice

/-- For `2d ≤ n` and `d ≤ r`, the number of `S ∈ Slice n r` containing exactly one element of each
pair `{2t, 2t+1}`, `t < d`, is `2^d · choose (n-2d) (r-d)`. -/
lemma card_goodPairs (hd : 2 * d ≤ n) (hr : d ≤ r) :
    ((Finset.univ : Finset (Slice n r)).filter (goodPairs (n := n) (r := r) (d := d) hd)).card =
      2 ^ d * Nat.choose (n - (d + d)) (r - d) := by
  classical
  -- Count by first choosing the `d` forced elements (one from each pair), then filling the rest.
  -- For each pattern `b : Fin d → Bool`, set `A = chooseSet b` and `B = avoidSet b`.
  let ι := (Fin d → Bool)
  have hfiber :
      ∀ b : ι,
        Fintype.card {S : Slice n r // chooseSet (n := n) (d := d) hd b ⊆ S.1 ∧
            Disjoint S.1 (avoidSet (n := n) (d := d) hd b)} =
          Nat.choose (n - (d + d)) (r - d) := by
    intro b
    have hA := chooseSet_card (n := n) (d := d) hd b
    have hB := avoidSet_card (n := n) (d := d) hd b
    have hdisj := chooseSet_disjoint_avoidSet (n := n) (d := d) hd b
    simpa [hA, hB, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (slice_cond_card_disjoint (n := n) (r := r) (J := d) (K := d)
        (A := chooseSet (n := n) (d := d) hd b) (B := avoidSet (n := n) (d := d) hd b)
        (hA := hA) (hB := hB) (hAB := hdisj) (hJr := hr))
  let goodType := {S : Slice n r // goodPairs (n := n) (r := r) (d := d) hd S}
  let sigmaType := Σ b : ι, {S : Slice n r // chooseSet (n := n) (d := d) hd b ⊆ S.1 ∧
    Disjoint S.1 (avoidSet (n := n) (d := d) hd b)}
  -- Build an equivalence `goodType ≃ sigmaType` by reading off the membership pattern.
  have equiv_good : goodType ≃ sigmaType := by
    classical
    refine
      { toFun := fun S =>
          let b : ι := fun t => decide (pairLeft (n := n) (d := d) hd t ∈ S.1.1)
          ⟨b, ⟨S.1,
            (by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
              by_cases hb : b t = true
              · have hleft : pairLeft (n := n) (d := d) hd t ∈ S.1.1 := by
                  simpa [b] using hb
                simpa [chooseSet, hb] using hleft
              · have hb' : b t = false := by
                  cases hbt : b t <;> simp [hbt] at hb; simp
                have hleft : pairLeft (n := n) (d := d) hd t ∉ S.1.1 := by
                  simpa [b] using hb'
                have hright : pairRight (n := n) (d := d) hd t ∈ S.1.1 := by
                  have hgood := S.2 t
                  rcases hgood with ⟨hL, hnotR⟩ | ⟨hR, hnotL⟩
                  · exact (hleft hL).elim
                  · exact hR
                simpa [chooseSet, hb'] using hright),
            (by
              refine Finset.disjoint_left.2 ?_
              intro x hxS hxB
              rcases Finset.mem_image.mp hxB with ⟨t, -, rfl⟩
              by_cases hb : b t = true
              · have hleft : pairLeft (n := n) (d := d) hd t ∈ S.1.1 := by
                  simpa [b] using hb
                have hright_not : pairRight (n := n) (d := d) hd t ∉ S.1.1 := by
                  intro hright
                  have hgood := S.2 t
                  rcases hgood with ⟨hL, hnotR⟩ | ⟨hR, hnotL⟩
                  · exact hnotR hright
                  · exact (hnotL hleft).elim
                have hxS' : pairRight (n := n) (d := d) hd t ∈ S.1.1 := by
                  simpa [hb] using hxS
                exact hright_not hxS'
              · have hb' : b t = false := by
                  cases hbt : b t <;> simp [hbt] at hb; simp
                have hleft_not : pairLeft (n := n) (d := d) hd t ∉ S.1.1 := by
                  simpa [b] using hb'
                have hxS' : pairLeft (n := n) (d := d) hd t ∈ S.1.1 := by
                  simpa [hb'] using hxS
                exact hleft_not hxS')⟩⟩
        invFun := fun x =>
          ⟨x.2.1, by
            rcases x with ⟨b, S, hAS, hSB⟩
            intro t
            by_cases hb : b t = true
            · have hleft : pairLeft (n := n) (d := d) hd t ∈ S.1 := by
                have : pairLeft (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
                  refine Finset.mem_image.mpr ?_
                  refine ⟨t, Finset.mem_univ t, by simp [hb]⟩
                exact hAS this
              have hright : pairRight (n := n) (d := d) hd t ∉ S.1 := by
                have : pairRight (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
                  refine Finset.mem_image.mpr ?_
                  refine ⟨t, Finset.mem_univ t, by simp [hb]⟩
                intro hmem
                exact (Finset.disjoint_left.mp hSB hmem this).elim
              exact Or.inl ⟨hleft, hright⟩
            · have hb' : b t = false := by
                cases hbt : b t <;> simp [hbt] at hb; simp
              have hright : pairRight (n := n) (d := d) hd t ∈ S.1 := by
                have : pairRight (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
                  refine Finset.mem_image.mpr ?_
                  refine ⟨t, Finset.mem_univ t, by simp [hb']⟩
                exact hAS this
              have hleft : pairLeft (n := n) (d := d) hd t ∉ S.1 := by
                have : pairLeft (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
                  refine Finset.mem_image.mpr ?_
                  refine ⟨t, Finset.mem_univ t, by simp [hb']⟩
                intro hmem
                exact (Finset.disjoint_left.mp hSB hmem this).elim
              exact Or.inr ⟨hright, hleft⟩⟩
        left_inv := by
          intro S
          apply Subtype.ext
          rfl
        right_inv := by
          intro x
          rcases x with ⟨b, S, hAS, hSB⟩
          have hb_eq :
              (fun t => decide (pairLeft (n := n) (d := d) hd t ∈ S.1)) = b := by
            funext t
            by_cases hb : b t = true
            · have hleft_mem : pairLeft (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
                refine Finset.mem_image.mpr ?_
                refine ⟨t, Finset.mem_univ t, by simp [hb]⟩
              have hleft : pairLeft (n := n) (d := d) hd t ∈ S.1 := hAS hleft_mem
              simp [hb, hleft]
            · have hb' : b t = false := by
                cases hbt : b t <;> simp [hbt] at hb; simp
              have hleft_mem : pairLeft (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
                refine Finset.mem_image.mpr ?_
                refine ⟨t, Finset.mem_univ t, by simp [hb']⟩
              have hleft : pairLeft (n := n) (d := d) hd t ∉ S.1 := by
                intro hmem
                exact (Finset.disjoint_left.mp hSB hmem hleft_mem).elim
              simp [hb', hleft]
          refine Sigma.ext hb_eq ?_
          cases hb_eq
          exact heq_of_eq (by
            apply Subtype.ext
            rfl) }
  have hcard_good : Fintype.card goodType = Fintype.card sigmaType := Fintype.card_congr equiv_good
  have hcard_sigma : Fintype.card sigmaType =
      ∑ b : ι, Nat.choose (n - (d + d)) (r - d) := by
    classical
    simp [sigmaType, hfiber]
  have hgood_finset :
      ((Finset.univ : Finset (Slice n r)).filter (goodPairs (n := n) (r := r) (d := d) hd)).card =
        Fintype.card goodType := by
    classical
    simpa [goodType] using
      (Fintype.card_subtype (p := fun S : Slice n r => goodPairs (n := n) (r := r) (d := d) hd S)).symm
  rw [hgood_finset, hcard_good, hcard_sigma]
  -- `∑_{b} const = card(ι) * const = 2^d * const`.
  have hcardι : Fintype.card ι = 2 ^ d := by
    classical
    simp [ι]
  simp [hcardι]

/-- For `2d ≤ n` and `d ≤ r`, the slice average of the indicator of `goodPairs` is
`2^d · choose (n-2d) (r-d) / choose n r`. -/
lemma avg_indicator_goodPairs (hd : 2 * d ≤ n) (hr : d ≤ r) :
    avg (fun S : Slice n r =>
        if goodPairs (n := n) (r := r) (d := d) hd S then (1 : ℝ) else 0)
      =
      (2 ^ d * Nat.choose (n - (d + d)) (r - d) : ℝ) / (Nat.choose n r : ℝ) := by
  classical
  simp [Probability.avg, card_goodPairs (n := n) (r := r) (d := d) hd hr, div_eq_mul_inv]

/-- `(x_{2t} - x_{2t+1})²` on a slice point is the indicator that exactly one of the two
coordinates is `1`. -/
lemma pairDiffSq_eq_indicator (hd : 2 * d ≤ n) (S : Slice n r) (t : Fin d) :
    (((if pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0) -
            (if pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0)) ^ 2)
      =
      (if Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
            (pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n))) then (1 : ℝ) else 0) := by
  classical
  by_cases hL : pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) <;>
    by_cases hR : pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) <;>
    simp [hL, hR, Xor, pow_two]

/-- `∏_{t<d} (x_{2t} - x_{2t+1})²` on a slice point is the indicator of `goodPairs`. -/
lemma prod_pairDiffSq_eq_indicator (hd : 2 * d ≤ n) (S : Slice n r) :
    (∏ t : Fin d,
          ((if pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0) -
                (if pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0)) ^ 2)
      =
      (if goodPairs (n := n) (r := r) (d := d) hd S then (1 : ℝ) else 0) := by
  classical
  have hrewrite :
      (∏ t : Fin d,
            ((if pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0) -
                  (if pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0)) ^ 2)
        =
        (∏ t : Fin d,
          if Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
                (pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n))) then (1 : ℝ) else 0) := by
    refine Finset.prod_congr rfl ?_
    intro t ht
    simpa using pairDiffSq_eq_indicator (n := n) (r := r) (d := d) hd S t
  rw [hrewrite]
  by_cases hgood : goodPairs (n := n) (r := r) (d := d) hd S
  · have hall :
        ∀ t : Fin d,
          Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
            (pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n))) := hgood
    simp [hgood, hall]
  · have hex :
        ∃ t : Fin d,
          ¬Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
              (pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n))) := by
      simp only [goodPairs, not_forall] at hgood
      exact hgood
    rcases hex with ⟨t0, ht0⟩
    have hprod0 :
        (∏ t : Fin d,
            if Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
                  (pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n))) then (1 : ℝ) else 0) = 0 := by
      -- the factor at `t0` is `0`
      have : ∃ a ∈ (Finset.univ : Finset (Fin d)),
          (if Xor (pairLeft (n := n) (d := d) hd a ∈ (S : Finset (Fin n)))
                (pairRight (n := n) (d := d) hd a ∈ (S : Finset (Fin n))) then (1 : ℝ) else 0) = 0 := by
        refine ⟨t0, by simp, by simp [ht0]⟩
      exact (Finset.prod_eq_zero_iff).2 this
    simp [hgood, hprod0]

/-- For `2d ≤ n` and `d ≤ r`, under the uniform measure on `Slice n r`,
`E[∏_{t<d} (x_{2t} - x_{2t+1})²] = 2^d · choose (n-2d) (r-d) / choose n r`. -/
lemma avg_pairDiffSq_prod (hd : 2 * d ≤ n) (hr : d ≤ r) :
    avg (fun S : Slice n r =>
        (∏ t : Fin d,
          ((if pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0) -
                (if pairRight (n := n) (d := d) hd t ∈ (S : Finset (Fin n)) then (1 : ℝ) else 0)) ^ 2))
      =
      (2 ^ d * Nat.choose (n - (d + d)) (r - d) : ℝ) / (Nat.choose n r : ℝ) := by
  classical
  simp [prod_pairDiffSq_eq_indicator (n := n) (r := r) (d := d) hd, avg_indicator_goodPairs (n := n) (r := r) (d := d) hd hr]


end PairChoice

end Slice
