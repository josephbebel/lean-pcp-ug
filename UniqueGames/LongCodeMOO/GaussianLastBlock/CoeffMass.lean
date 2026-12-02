import UniqueGames.LongCodeMOO.GaussianLastBlock.Core

/-!
# Coefficient mass of the Gaussian last-support block

The last-support block at `i` collects the frequencies `α` of degree at most `d` whose last
nonzero coordinate is `i` (`longCodeLastCoordBlockPred`). This file identifies the
`ρ`-weighted sum of squared canonical Gaussian coefficients over that block with the
corresponding `ρ`-weighted sum of squared Fourier coefficients of `h`, and at `ρ = 1` with the
sum of `Complex.normSq` of the Fourier coefficients. These are coefficient-level identities
only; no integration is involved.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- The `ρ`-weighted squared canonical Gaussian coefficients over the last-support block at `i`
sum to `∑ ρ^|α| (Re ĥ(α)² + Im ĥ(α)²)` over the frequencies `α` in that block. -/
lemma sum_weighted_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun v =>
        ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2 +
            (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2)) := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        longCodeLastCoordBlockPred (q := q) d i v.1.1)
  let t : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α)
  let u : Finset ((longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach) :=
    Finset.univ.filter
      (fun β : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach =>
        longCodeLastCoordBlockPred (q := q) d i (β.1 : LongCodePoint q R))
  have hs : s = u.product (Finset.univ : Finset (Fin 2)) := by
    ext v
    cases v with
    | mk β b =>
        constructor
        · intro hv
          exact Finset.mem_product.mpr ⟨by simpa [s, u] using (Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
        · intro hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [s, u] using (Finset.mem_product.mp hv).1⟩
  let F : LongCodePoint q R → ℝ :=
    fun α =>
      ρ ^ longCodeDegree (q := q) (R := R) α *
        ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2 +
          (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2)
  let e : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach ↪ LongCodePoint q R :=
    ⟨fun β => (β.1 : LongCodePoint q R), by
      intro a b hEq
      cases a with
      | mk a ha =>
          cases b with
          | mk b hb =>
              simp at hEq
              subst hEq
              rfl⟩
  have hmap : u.map e = t := by
    ext α
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e, t, u]
    constructor
    · intro hα
      rcases hα with ⟨β, hβ, rfl⟩
      exact hβ
    · intro hα
      let β : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach :=
        ⟨⟨α, by
            have hne : α ≠ 0 := by
              intro hzero
              exact hα.1 (by simp [hzero])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hne, hα.2.1⟩⟩⟩, by
          simp⟩
      refine ⟨β, ?_, ?_⟩
      · simpa [β, u] using hα
      · rfl
  calc
    Finset.sum s
      (fun v =>
        ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    Finset.sum
      (u.product (Finset.univ : Finset (Fin 2)))
      (fun p =>
        ρ ^ longCodeDegree (q := q) (R := R) (p.1.1 : LongCodePoint q R) *
          (if p.2 = 0 then
            (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h p.1.1)) ^ 2
          else
            (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h p.1.1)) ^ 2)) := by
        rw [hs]
        refine Finset.sum_congr rfl ?_
        intro v hv
        simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianCoeff,
          longCodeCanonicalGaussianMultiIndex, multiDegree_mooSingleCoordMultiIndex]
    _ = Finset.sum u
          (fun β =>
            Finset.sum (Finset.univ : Finset (Fin 2))
              (fun b =>
                if b = 0 then
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2
                else
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2)) := by
          simpa using
            (Finset.sum_product'
              u
              (Finset.univ : Finset (Fin 2))
              (fun β b =>
                if b = 0 then
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2
                else
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2))
    _ = Finset.sum u (fun β => F (β.1 : LongCodePoint q R)) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          simpa using sum_fin_two_weighted_re_im_sq (q := q) (R := R) ρ h (β.1 : LongCodePoint q R)
    _ = Finset.sum (u.map e) F := by
          symm
          exact u.sum_map e F
    _ = Finset.sum t F := by rw [hmap]
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α =>
          ρ ^ longCodeDegree (q := q) α *
            ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2 +
              (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2)) := by
          simp [t, F]

/-- The squared canonical Gaussian coefficients over the last-support block at `i` sum to
`∑ |ĥ(α)|²` over the frequencies `α` in that block. -/
lemma sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun v =>
        (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  calc
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          longCodeLastCoordBlockPred (q := q) d i v.1.1))
      (fun v =>
        (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2 +
          (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h α)) ^ 2)) := by
          simpa using
            sum_weighted_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
              (q := q) (R := R) (ρ := 1) d i h
    _ =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        refine Finset.sum_congr rfl ?_
        intro α hα
        simp [Complex.normSq]
        ring

end

end
end UniqueGames
