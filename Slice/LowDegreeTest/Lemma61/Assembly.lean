import Slice.LowDegreeTest.Lemma61.GlobalPermutation

/-!
# Lemma 6.1 of TR26-152 (global from local)

This file proves the corrected form of Lemma 6.1 of Amireddy, Behera, Srinivasan, Sudan and
Willumsgaard, *Low-Degree Testing Over Boolean Slices* (ECCC TR26-152). From many good edges it
selects a star or a matching (`lemma61_exists_structuredGoodLocalPolynomials`), permutes
coordinates so that the selected edges are in canonical position, glues the local polynomials
into a global one, bounds its error density in each case, and transports the global polynomial
back through the coordinate permutation (`lemma61_exists_unpermutedGlobalPolynomial`).

The bound carries the extra factor `t·n₀/(2n₀-1)` on `δ` recorded in `ERRATA.md` (E221): the
local error sets of different selected edges overlap.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Corrected form of TR26-152 Lemma 6.1. Let `n₀ ≥ 4(d+2)`, `d+2 ≤ t ≤ n₀/4` and
`0 ≤ δ ≤ 2^(-(2d+6))`, and let `f` be a function on `{0,1}^{n₁} × {0,1}^{2n₀}_{n₀}`. If the edges
`i < j` with `δ_d(f^{(i,j)}) ≤ δ` make up at least a `2t²/C(2n₀, 2)` fraction of all pairs, then
`δ_d(f) ≤ 1/2^(t-1) + δ·t·n₀/(2n₀-1)`.

The paper states the bound `1/2^(t-1) + δ`; its last union bound treats the local error sets of
the selected edges as disjoint, and they are not (`ERRATA.md` E221). -/
theorem lemma61_corrected_distance_le
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 4 * (d + 2) ≤ n)
    (hdt : d + 2 ≤ t) (htn : t ≤ n / 4)
    (delta : ℝ) (hdelta_nonneg : 0 ≤ delta)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (hprob :
      ((2 * t * t : ℕ) : ℝ) / (((2 * n).choose 2 : ℕ) : ℝ) ≤
        ((lemma61GoodOrderedEdges (d := d) (by omega : 1 ≤ n)
          delta f).card : ℝ) / (((2 * n).choose 2 : ℕ) : ℝ)) :
    (mixedFunctionDistance (d := d) (fun x S => f (x, S)) : ℝ) ≤
      1 / (2 : ℝ) ^ (t - 1) +
        delta * (t : ℝ) * ((n : ℝ) / (2 * n - 1)) := by
  classical
  have hnpos : 1 ≤ n := by omega
  have htpos : 1 ≤ t := by omega
  have htn' : t ≤ n := by omega
  let endpoint : ℝ :=
    1 / (2 : ℝ) ^ (t - 1) +
      delta * (t : ℝ) * ((n : ℝ) / (2 * n - 1))
  have finish : ∀ q : GroupPolynomial (SourceVariable n₁ n) G,
      q.HasDegreeAtMost d →
      ((globalErrorSet (fun x S => f (x, S))
        (fun z => GroupPolynomial.eval q sourceCoordinate z)).card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n) n) : ℝ) ≤ endpoint →
      (mixedFunctionDistance (d := d) (fun x S => f (x, S)) : ℝ) ≤
        endpoint := by
    intro q hq hbound
    let F : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
      GroupPolynomial.eval q sourceCoordinate z
    have hF :
        GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d F :=
      ⟨q, hq, fun _ => rfl⟩
    have hmin :
        mixedFunctionErrorCard (d := d) (fun x S => f (x, S)) ≤
          (globalErrorSet (fun x S => f (x, S)) F).card :=
      mixedFunctionErrorCard_min (fun x S => f (x, S)) hF
    have hden : (0 : ℝ) <
        (Fintype.card (BooleanCube n₁ × Slice (2 * n) n) : ℝ) := by
      exact_mod_cast mixedDomain_card_pos (n₁ := n₁) (n₀ := n)
    calc
      (mixedFunctionDistance (d := d) (fun x S => f (x, S)) : ℝ) =
          (mixedFunctionErrorCard (d := d)
              (fun x S => f (x, S)) : ℝ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n) n) : ℝ) := by
              simp [mixedFunctionDistance]
      _ ≤ ((globalErrorSet (fun x S => f (x, S)) F).card : ℝ) /
            (Fintype.card
              (BooleanCube n₁ × Slice (2 * n) n) : ℝ) := by
              exact (div_le_div_iff_of_pos_right hden).2
                (by exact_mod_cast hmin)
      _ ≤ endpoint := by simpa [F] using hbound
  obtain hmatching | hstar :=
    lemma61_exists_structuredGoodLocalPolynomials
      (d := d) hnpos htpos delta f hprob
  · rcases hmatching with ⟨a, b, hdisjoint, hlocal⟩
    choose horder hgood p hp hbad using hlocal
    obtain ⟨sigma, p', hsigmaA, hsigmaB, hp'⟩ :=
      lemma61_exists_normalizedMatchingLocalPolynomials
        hnpos htn' a b horder hdisjoint delta f p hp hbad
    have hpNorm : ∀ i, (p' i).HasDegreeAtMost d :=
      fun i => (hp' i).1
    have hbadNorm : ∀ i,
        (lemma61EdgeMismatchCount hnpos
            (lemma61PermutedFunction sigma f)
            (claim64_pairCoordinate htn' i 0)
            (claim64_pairCoordinate htn' i 1)
            (by simp [claim64_pairCoordinate]) (p' i) : ℝ) /
            (Fintype.card
              (BooleanCube n₁ ×
                (Bool × EdgeSlice (2 * n) (n - 1)
                  (claim64_pairCoordinate htn' i 0)
                  (claim64_pairCoordinate htn' i 1))) : ℝ) ≤
          delta := by
      intro i
      simpa [hsigmaA i, hsigmaB i] using (hp' i).2.2
    obtain ⟨globalPoly, hglobalDegree, hglobalError⟩ :=
      lemma61_matching_globalPolynomial_errorDensity_le
        hn hdt htn delta hdelta_nonneg hdelta
        (lemma61PermutedFunction sigma f) p' hpNorm hbadNorm
    obtain ⟨q, hq, hcard⟩ :=
      lemma61_exists_unpermutedGlobalPolynomial
        sigma f globalPoly hglobalDegree
    apply finish q hq
    rw [hcard]
    exact hglobalError
  · rcases hstar with
      ⟨center, leaves, hcenter, hcard, hlocal⟩
    have hlocal' : ∀ leaf : {leaf // leaf ∈ leaves},
        ∃ a b : Fin (2 * n), ∃ horder : a < b,
          (a, b) ∈ lemma61GoodOrderedEdges (d := d) hnpos delta f ∧
          ({a, b} : Finset (Fin (2 * n))) = {center, leaf.1} ∧
          ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
            p.HasDegreeAtMost d ∧
            (lemma61EdgeMismatchCount hnpos f a b
                (ne_of_lt horder) p : ℝ) /
                (Fintype.card
                  (BooleanCube n₁ ×
                    (Bool × EdgeSlice (2 * n) (n - 1) a b)) : ℝ) ≤
              delta := by
      intro leaf
      exact hlocal leaf.1 leaf.2
    choose a b horder hgood hpair p hp hbad using hlocal'
    obtain ⟨e, sigma, p', hsigmaCenter, hsigmaLeaf, hp'⟩ :=
      lemma61_exists_normalizedStarLocalPolynomials
        hnpos htpos htn' center leaves hcenter hcard
        a b horder hpair delta f p hp hbad
    have hpNorm : ∀ i, (p' i).HasDegreeAtMost d :=
      fun i => (hp' i).1
    have hbadNorm : ∀ i,
        (lemma61EdgeMismatchCount hnpos
            (lemma61PermutedFunction sigma f)
            (claim61_starCoordinate htn' ⟨0, htpos⟩ 0)
            (claim61_starCoordinate htn' i 1)
            (by simp [claim61_starCoordinate]) (p' i) : ℝ) /
            (Fintype.card
              (BooleanCube n₁ ×
                (Bool × EdgeSlice (2 * n) (n - 1)
                  (claim61_starCoordinate htn' ⟨0, htpos⟩ 0)
                  (claim61_starCoordinate htn' i 1))) : ℝ) ≤
          delta := by
      intro i
      simpa [hsigmaCenter, hsigmaLeaf i] using (hp' i).2.2
    obtain ⟨globalPoly, hglobalDegree, hglobalError⟩ :=
      lemma61_star_globalPolynomial_errorDensity_le
        hn hdt htn delta hdelta_nonneg hdelta
        (lemma61PermutedFunction sigma f) p' hpNorm hbadNorm
    obtain ⟨q, hq, hcardError⟩ :=
      lemma61_exists_unpermutedGlobalPolynomial
        sigma f globalPoly hglobalDegree
    apply finish q hq
    rw [hcardError]
    calc
      _ ≤ 1 / (2 : ℝ) ^ t +
          delta * (t : ℝ) * ((n : ℝ) / (2 * n - 1)) :=
        hglobalError
      _ ≤ endpoint := by
        dsimp [endpoint]
        apply add_le_add_left
        apply one_div_le_one_div_of_le
        · positivity
        · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1)

end

end Slice.LowDegreeTest
