import UniqueGames.KhotODonnell.Analytic.CubeSoundness

/-!
# Long Code tests, and the Long Code test for `A_ε`

Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*, §3.2, defines a Long Code test as
a linear operator `A` on functions `{±1}ⁿ → [-1,1]` with

  `⟨χᵢ, A χᵢ⟩ ≥ c` for every `i`   (completeness: dictators pass),
  `⟨f, A f⟩ ≤ s + δ(ε)` whenever `|f̂(i)| ≤ ε` for all `i`   (soundness: non-dictators fail),

with `δ(ε) → 0` as `ε → 0`.  We record the shape in which the paper uses it, and in which its
cube Long Code theorem (the second theorem of §4) is stated: with a fixed dictator-distance
threshold `θ` rather than an asymptotic error function.  That theorem takes `θ = c/log(1/ε)`, so
the "far from a dictator" condition is `|f̂(i)| ≤ c/log(1/ε)` for every `i`.

A Long Code test with completeness `c` and soundness `s` is the gadget from which the
Khot–Kindler–Mossel–O'Donnell template produces UGC-hardness of distinguishing value `c - δ`
from value `s + δ`.  The `log(1/ε)` gap between `c = ε` and `s = O(ε/log(1/ε))` here matches the
Max-Cut-Gain approximation ratio of the Charikar–Wirth algorithm, which is why the paper's
UGC-hardness theorem for Max-Cut-Gain is tight.

The file proves `exists_isLongCodeTest_koGain`: the operator `A_ε` is such a test.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Long Code test with completeness `c`, soundness `s`, and dictator-distance threshold `θ`
(Khot–O'Donnell §3.2, in the form used in their §4).

`Q` is the quadratic form `f ↦ ⟨f, A f⟩` of the test operator. -/
structure IsLongCodeTest (Q : (Ω ι → ℝ) → ℝ) (c s θ : ℝ) : Prop where
  /-- Every dictator passes with value at least `c`. -/
  completeness : ∀ i : ι, c ≤ Q (χ ({i} : Finset ι))
  /-- Every `[-1,1]`-valued function far from every dictator scores at most `s`. -/
  soundness : ∀ f : Ω ι → ℝ, (∀ x, |f x| ≤ 1) →
    (∀ i, |fhat f ({i} : Finset ι)| ≤ θ) → Q f ≤ s

/-- The cube Long Code theorem of Khot–O'Donnell §4, for the operator `A_ε`.

There is a universal constant `C > 0` such that for every `0 < ε ≤ 1/100` and every `n`, the
negative probability operator `A_ε = -(p·T_1 + (1-p)·T_{-1/2})` is a Long Code test on `{±1}ⁿ` with

* completeness `ε`, attained exactly by every dictator (`koGain_dictator`); and
* soundness `C·ε/log(1/ε)` against every `[-1,1]`-valued `f` with all `|f̂(i)| ≤ 4/log(1/ε)`.

The paper's statement assumes `n ≥ C log(1/ε)`; this one holds for every `n`, because on the cube
dictators are exactly optimal (`koGain_le_eps`) rather than near-optimal as on Gaussian space. -/
theorem exists_isLongCodeTest_koGain :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (eps : ℝ), 0 < eps → eps ≤ 1 / 100 →
      IsLongCodeTest (ι := Fin n) (koGain eps) eps
        (C * eps / Real.log (1 / eps)) (4 / Real.log (1 / eps)) := by
  obtain ⟨C, hC, hsound⟩ := exists_koGain_le_of_fhat_small
  refine ⟨C, hC, fun n eps heps heps' => ⟨fun i => ?_, ?_⟩⟩
  · exact le_of_eq (koGain_dictator eps i).symm
  · exact fun f hf hsmall => hsound n eps heps heps' f hf hsmall

end

end UniqueGames.KhotODonnell
