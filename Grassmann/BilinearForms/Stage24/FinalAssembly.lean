import Grassmann.BilinearForms.Stage24.UniqueActiveBasisAssembly
import Grassmann.BilinearForms.Stage24.FinalConstants

/-!
# Row width two: the explicit-constant stability theorem

This file proves `exists_cross_hammingDistance_le_stage24`: a sign function `g` on `F₂^{2×q}`
whose high-rank Fourier tail is at most `ε ≤ 10⁻¹²` is within Hamming distance `1000 ε^{1/4}` of a
generalized cross. This is the stability theorem of "Dimension-Free Stability of Boolean Degree One
on Binary Bilinear Forms Graphs" in row width two, with an explicit rate.

The proof writes `g` as `E g + A(T 0) + B(T 1) + C(T 0 + T 1)` up to the tail, where `A`, `B`,
`C` are the three ruling components, and obtains a phase character `v ∈ F₂^q` such that either all
three components are inactive on the kernel of `t ↦ v ⬝ t` or exactly one is active
(`exists_stage24SingleActiveDichotomy`). There are four cases: `v = 0`, where a row-sketch cross
is close (`exists_rowSketch_hammingDistance_le_of_zeroPhase`); `v ≠ 0` with all components
inactive, where a column-sketch cross is close
(`exists_columnSketch_hammingDistance_le_of_allInactive`); and `v ≠ 0` with one active component,
where cross rounding gives a mixed cross (`exists_cross_hammingDistance_le_of_firstActive` and its
two analogues). The parameters are functions of `r = ε^{1/4}` (`stage24_decoderParameters`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The inactivity threshold `kappa = 50 * eta` of the single-active dichotomy. -/
def stage24Kappa (r : ℝ) : ℝ := 50 * stage24Eta r

/-- With `r = ε^{1/4}` and `0 ≤ ε ≤ 10⁻¹²`: `0 ≤ r ≤ 10⁻³`, `0 ≤ eta ≤ 1/20`, `0 ≤ kappa`,
`4ε ≤ eta²`, `ε ≤ delta²`, `√(2 kappa) = 40 r`, and the column-sketch and row-sketch errors
`(delta + 3 · 40 r)²` and `(delta + 2 · 40 r)²` are at most `1000 r`. These are the parameter
inequalities of the four cases of `exists_cross_hammingDistance_le_stage24`. -/
theorem stage24_decoderParameters (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hsmall : epsilon ≤ 1 / 1000000000000) :
    let r := Real.sqrt (Real.sqrt epsilon)
    0 ≤ r ∧ r ≤ 1 / 1000 ∧
      0 ≤ stage24Eta r ∧ stage24Eta r ≤ 1 / 20 ∧
      0 ≤ stage24Kappa r ∧
      4 * epsilon ≤ stage24Eta r ^ 2 ∧
      epsilon ≤ stage24Delta r ^ 2 ∧
      Real.sqrt (2 * stage24Kappa r) = stage24InactiveError r ∧
      (stage24Delta r + 3 * stage24InactiveError r) ^ 2 ≤ 1000 * r ∧
      (stage24Delta r + 2 * stage24InactiveError r) ^ 2 ≤ 1000 * r := by
  let s := Real.sqrt epsilon
  let r := Real.sqrt s
  have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hrNonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = epsilon := Real.sq_sqrt hepsilon
  have hrSq : r ^ 2 = s := Real.sq_sqrt hsNonneg
  have hrFourth : r ^ 4 = epsilon := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hrSq]
      _ = epsilon := hsSq
  have hrSmall : r ≤ 1 / 1000 := by
    by_contra hnot
    have hrLarge : 1 / 1000 < r := lt_of_not_ge hnot
    have hrSqLarge : (1 : ℝ) / 1000000 < r ^ 2 := by
      nlinarith [sq_nonneg (r - 1 / 1000)]
    have hsLarge : (1 : ℝ) / 1000000 < s := by linarith
    have hsSqLarge : (1 : ℝ) / 1000000000000 < s ^ 2 := by
      nlinarith [sq_nonneg (s - 1 / 1000000)]
    linarith
  have hetaNonneg : 0 ≤ stage24Eta r := by
    unfold stage24Eta
    positivity
  have hetaSmall : stage24Eta r ≤ 1 / 20 := by
    unfold stage24Eta
    have hrSqSmall : r ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (r - 1 / 1000)]
    nlinarith
  have hkappaNonneg : 0 ≤ stage24Kappa r := by
    unfold stage24Kappa
    positivity
  have hphase : 4 * epsilon ≤ stage24Eta r ^ 2 := by
    unfold stage24Eta
    rw [← hrFourth]
    nlinarith [sq_nonneg (r ^ 2)]
  have htail : epsilon ≤ stage24Delta r ^ 2 := by
    unfold stage24Delta
    rw [← hrFourth]
    nlinarith [sq_nonneg (r ^ 2)]
  have hscale : Real.sqrt (2 * stage24Kappa r) = stage24InactiveError r := by
    have hforty : 0 ≤ 40 * r := mul_nonneg (by norm_num) hrNonneg
    rw [show 2 * stage24Kappa r = (40 * r) ^ 2 by
      unfold stage24Kappa stage24Eta
      ring]
    rw [Real.sqrt_sq hforty]
    rfl
  have hcolumn : (stage24Delta r + 3 * stage24InactiveError r) ^ 2 ≤ 1000 * r := by
    unfold stage24Delta stage24InactiveError
    have hrSqSmall : r ^ 2 ≤ r / 1000 := by
      have hproduct : 0 ≤ r * (1 / 1000 - r) :=
        mul_nonneg hrNonneg (sub_nonneg.mpr hrSmall)
      nlinarith
    nlinarith [sq_nonneg (8 * r ^ 2 + 120 * r)]
  have hrow : (stage24Delta r + 2 * stage24InactiveError r) ^ 2 ≤ 1000 * r := by
    unfold stage24Delta stage24InactiveError
    have hrSqSmall : r ^ 2 ≤ r / 1000 := by
      have hproduct : 0 ≤ r * (1 / 1000 - r) :=
        mul_nonneg hrNonneg (sub_nonneg.mpr hrSmall)
      nlinarith
    nlinarith [sq_nonneg (8 * r ^ 2 + 80 * r)]
  exact ⟨hrNonneg, hrSmall, hetaNonneg, hetaSmall, hkappaNonneg,
    hphase, htail, hscale, hcolumn, hrow⟩

/-- Explicit-constant stability in row width two: if `g : F₂^{2×q} → {±1}` has high-rank Fourier
tail at most `ε` with `0 ≤ ε ≤ 10⁻¹²`, then some generalized cross is within Hamming distance
`1000 ε^{1/4}` of `g`. `exists_cross_hammingDistance_le_stage24_improved` improves the rate. -/
theorem exists_cross_hammingDistance_le_stage24
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hsmall : epsilon ≤ 1 / 1000000000000)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        1000 * Real.sqrt (Real.sqrt epsilon) := by
  let r := Real.sqrt (Real.sqrt epsilon)
  let eta := stage24Eta r
  let kappa := stage24Kappa r
  let tau := stage24Delta r
  obtain ⟨hrNonneg, _, heta, hetaSmall, hkappa, hphase,
      htailDelta, hscale, hcolumn, hrow⟩ :=
    stage24_decoderParameters epsilon hepsilon hsmall
  obtain ⟨_, hrho, _, hEOne, hfinal⟩ :=
    stage24_finalConstants_sqrt_sqrt epsilon hepsilon hsmall
  have htau : 0 ≤ tau := by
    unfold tau stage24Delta
    positivity
  have hkappaEq : kappa = 50 * eta := by
    rfl
  have hscaleLocal : Real.sqrt (2 * kappa) = stage24InactiveError r := by
    exact hscale
  have htailTau : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2 :=
    htail.trans htailDelta
  have hmaster : 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ eta ^ 2 := by
    calc
      4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ 4 * epsilon := by linarith
      _ ≤ eta ^ 2 := hphase
  obtain ⟨v, hdichotomy, hodd⟩ :=
    exists_stage24SingleActiveDichotomy g eta heta hetaSmall hmaster
  by_cases hv : v = 0
  · let kernelElement (t : Fin q → F2) : DotKernel v := ⟨t, by
      change dotProduct v t = 0
      rw [hv]
      simp [dotProduct]⟩
    rcases hdichotomy with hall | hone
    · obtain ⟨G, hG⟩ := exists_rowSketch_hammingDistance_le_of_zeroPhase
        g twoRowFirst kappa tau hkappa htau
        htailTau (by
          intro ruling _hne t
          rw [hkappaEq]
          have hbound := hall ruling (kernelElement t)
          simpa only [kernelElement] using hbound)
      refine ⟨G, hG.trans ?_⟩
      rw [hscaleLocal]
      exact hrow
    · obtain ⟨active, _hactive, hinactive⟩ := hone
      obtain ⟨G, hG⟩ := exists_rowSketch_hammingDistance_le_of_zeroPhase
        g active kappa tau hkappa htau
        htailTau (by
          intro ruling hne t
          rw [hkappaEq]
          have hbound := hinactive ruling hne (kernelElement t)
          simpa only [kernelElement] using hbound)
      refine ⟨G, hG.trans ?_⟩
      rw [hscaleLocal]
      exact hrow
  · let vNonzero : NonzeroVector q := ⟨v, hv⟩
    rcases hdichotomy with hall | hone
    · obtain ⟨G, hG⟩ := exists_columnSketch_hammingDistance_le_of_allInactive
        g vNonzero kappa tau hkappa htau htailTau (by
          intro ruling t
          rw [hkappaEq]
          exact hall ruling t)
      refine ⟨G, hG.trans ?_⟩
      rw [hscaleLocal]
      exact hcolumn
    · obtain ⟨active, _hactive, hinactive⟩ := hone
      have hEOne' : tau + 2 * Real.sqrt (2 * kappa) ≤ 1 := by
        rw [hscaleLocal]
        change stage24OneActiveError r ≤ 1
        exact hEOne
      have hrho' : Real.sqrt 110 * eta + 2 * Real.sqrt (2 * kappa) ≤ 1 / 4 := by
        rw [hscaleLocal]
        change stage24Rho r ≤ 1 / 4
        exact hrho
      have hfinal' :
          8 * (tau + 2 * Real.sqrt (2 * kappa)) +
              (Real.sqrt 110 * eta + 2 * Real.sqrt (2 * kappa)) ≤
            1000 * r := by
        rw [hscaleLocal]
        change 8 * stage24OneActiveError r + stage24Rho r ≤ 1000 * r
        exact hfinal
      rcases twoRow_nonzeroVector_classification active with
        hactiveFirst | hactiveSecond | hactiveDiagonal
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_firstActive
          g vNonzero kappa eta tau hkappa heta
          htau htailTau
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowSecond (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowDiagonal (by decide) t)
          hodd hEOne' hrho'
        exact ⟨G, hG.trans hfinal'⟩
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_secondActive
          g vNonzero kappa eta tau hkappa heta
          htau htailTau
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowFirst (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowDiagonal (by decide) t)
          hodd hEOne' hrho'
        exact ⟨G, hG.trans hfinal'⟩
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_diagonalActive
          g vNonzero kappa eta tau hkappa heta
          htau htailTau
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowFirst (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowSecond (by decide) t)
          hodd hEOne' hrho'
        exact ⟨G, hG.trans hfinal'⟩

end
end Grassmann.BilinearForms
