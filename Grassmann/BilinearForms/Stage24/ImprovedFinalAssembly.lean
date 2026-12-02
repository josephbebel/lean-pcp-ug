import Grassmann.BilinearForms.Stage24.FinalAssembly

/-!
# Row width two: stability with constant `300`

This file proves `exists_cross_hammingDistance_le_stage24_improved`: a sign function on `F₂^{2×q}`
whose high-rank Fourier tail is at most `ε` is within Hamming distance `300 ε^{1/4}` of a
generalized cross, for every `ε ≥ 0`. The squared `L²` distance from `g` to its additive model
`E g + A + B + C` equals the high-rank tail exactly, so the four-case argument of
`exists_cross_hammingDistance_le_stage24` can be run with `tau = √ε` and `eta = 2 √ε` in place of
`8 √ε` and `16 √ε`, which improves the constant `1000` to `300`. For `ε > 300⁻⁴` the bound exceeds
one and holds trivially.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The bound `tau = r² = √ε` on the `L²` distance from `g` to its additive model. -/
def stage24ImprovedTau (r : ℝ) : ℝ := r ^ 2

/-- The phase-type parameter `eta = 2 r² = 2 √ε`. -/
def stage24ImprovedEta (r : ℝ) : ℝ := 2 * r ^ 2

/-- The inactivity threshold `kappa = 50 * eta`. -/
def stage24ImprovedKappa (r : ℝ) : ℝ := 50 * stage24ImprovedEta r

/-- With `r = ε^{1/4}` and `0 ≤ ε ≤ 300⁻⁴`: the parameter inequalities of the four cases of the
row-width-two argument for `tau = r²`, `eta = 2 r²`, `kappa = 50 eta`, with every case error at
most `300 r`. -/
theorem stage24_improvedDecoderParameters (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hsmall : epsilon ≤ (1 / 300 : ℝ) ^ 4) :
    let r := Real.sqrt (Real.sqrt epsilon)
    0 ≤ r ∧ r ≤ 1 / 300 ∧
      0 ≤ stage24ImprovedEta r ∧ stage24ImprovedEta r ≤ 1 / 20 ∧
      0 ≤ stage24ImprovedKappa r ∧
      4 * epsilon ≤ stage24ImprovedEta r ^ 2 ∧
      epsilon ≤ stage24ImprovedTau r ^ 2 ∧
      Real.sqrt (2 * stage24ImprovedKappa r) ≤ 15 * r ∧
      Real.sqrt 110 * stage24ImprovedEta r +
          2 * Real.sqrt (2 * stage24ImprovedKappa r) ≤ 1 / 4 ∧
      stage24ImprovedTau r + 2 * Real.sqrt (2 * stage24ImprovedKappa r) ≤ 1 ∧
      8 * (stage24ImprovedTau r +
            2 * Real.sqrt (2 * stage24ImprovedKappa r)) +
          (Real.sqrt 110 * stage24ImprovedEta r +
            2 * Real.sqrt (2 * stage24ImprovedKappa r)) ≤ 300 * r ∧
      (stage24ImprovedTau r +
          3 * Real.sqrt (2 * stage24ImprovedKappa r)) ^ 2 ≤ 300 * r ∧
      (stage24ImprovedTau r +
          2 * Real.sqrt (2 * stage24ImprovedKappa r)) ^ 2 ≤ 300 * r := by
  let s := Real.sqrt epsilon
  let r := Real.sqrt s
  let e := Real.sqrt (2 * stage24ImprovedKappa r)
  have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hrNonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = epsilon := Real.sq_sqrt hepsilon
  have hrSq : r ^ 2 = s := Real.sq_sqrt hsNonneg
  have hrFourth : r ^ 4 = epsilon := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hrSq]
      _ = epsilon := hsSq
  have hrSmall : r ≤ 1 / 300 := by
    by_contra hnot
    have hrLarge : (1 : ℝ) / 300 < r := lt_of_not_ge hnot
    have hrSqLarge : ((1 : ℝ) / 300) ^ 2 < r ^ 2 := by
      nlinarith [sq_nonneg (r - 1 / 300)]
    have hsLarge : ((1 : ℝ) / 300) ^ 2 < s := by
      rw [hrSq] at hrSqLarge
      exact hrSqLarge
    have hsSqLarge : (((1 : ℝ) / 300) ^ 2) ^ 2 < s ^ 2 := by
      nlinarith [sq_nonneg (s - ((1 : ℝ) / 300) ^ 2)]
    rw [hsSq] at hsSqLarge
    nlinarith
  have hrLeOne : r ≤ 1 := hrSmall.trans (by norm_num)
  have hrSqLe : r ^ 2 ≤ r / 300 := by
    have hproduct : 0 ≤ r * (1 / 300 - r) :=
      mul_nonneg hrNonneg (sub_nonneg.mpr hrSmall)
    nlinarith
  have hetaNonneg : 0 ≤ stage24ImprovedEta r := by
    unfold stage24ImprovedEta
    positivity
  have hetaSmall : stage24ImprovedEta r ≤ 1 / 20 := by
    unfold stage24ImprovedEta
    nlinarith
  have hkappaNonneg : 0 ≤ stage24ImprovedKappa r := by
    unfold stage24ImprovedKappa
    positivity
  have hphase : 4 * epsilon ≤ stage24ImprovedEta r ^ 2 := by
    unfold stage24ImprovedEta
    rw [← hrFourth]
    ring_nf
    exact le_rfl
  have htail : epsilon ≤ stage24ImprovedTau r ^ 2 := by
    unfold stage24ImprovedTau
    rw [← hrFourth]
    ring_nf
    exact le_rfl
  have heNonneg : 0 ≤ e := Real.sqrt_nonneg _
  have heSq : e ^ 2 = 2 * stage24ImprovedKappa r := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hkappaNonneg)
  have heLe : e ≤ 15 * r := by
    unfold stage24ImprovedKappa stage24ImprovedEta at heSq
    nlinarith [sq_nonneg (e - 15 * r)]
  have hsqrt110Nonneg : 0 ≤ Real.sqrt 110 := Real.sqrt_nonneg _
  have hsqrt110Sq : Real.sqrt 110 ^ 2 = 110 := Real.sq_sqrt (by norm_num)
  have hsqrt110Le : Real.sqrt 110 ≤ 11 := by
    nlinarith [sq_nonneg (Real.sqrt 110 - 11)]
  have hsqrtEta : Real.sqrt 110 * stage24ImprovedEta r ≤ 22 * r ^ 2 := by
    unfold stage24ImprovedEta
    have hmul := mul_le_mul_of_nonneg_right hsqrt110Le (sq_nonneg r)
    nlinarith
  have hrho : Real.sqrt 110 * stage24ImprovedEta r + 2 * e ≤ 1 / 4 := by
    nlinarith
  have hE : stage24ImprovedTau r + 2 * e ≤ 1 := by
    unfold stage24ImprovedTau
    nlinarith
  have hfinal :
      8 * (stage24ImprovedTau r + 2 * e) +
          (Real.sqrt 110 * stage24ImprovedEta r + 2 * e) ≤ 300 * r := by
    unfold stage24ImprovedTau
    nlinarith
  have hcolumnNonneg : 0 ≤ stage24ImprovedTau r + 3 * e := by
    unfold stage24ImprovedTau
    positivity
  have hcolumnLe : stage24ImprovedTau r + 3 * e ≤ 46 * r := by
    unfold stage24ImprovedTau
    nlinarith
  have hcolumnSqLe : (stage24ImprovedTau r + 3 * e) ^ 2 ≤ (46 * r) ^ 2 := by
    have hproduct :
        0 ≤ (46 * r - (stage24ImprovedTau r + 3 * e)) *
          (46 * r + (stage24ImprovedTau r + 3 * e)) :=
      mul_nonneg (sub_nonneg.mpr hcolumnLe)
        (add_nonneg (mul_nonneg (by norm_num) hrNonneg) hcolumnNonneg)
    nlinarith
  have hcolumn : (stage24ImprovedTau r + 3 * e) ^ 2 ≤ 300 * r := by
    nlinarith
  have hrowLeColumn :
      stage24ImprovedTau r + 2 * e ≤ stage24ImprovedTau r + 3 * e := by
    linarith
  have hrowNonneg : 0 ≤ stage24ImprovedTau r + 2 * e := by
    unfold stage24ImprovedTau
    positivity
  have hrowSqLe :
      (stage24ImprovedTau r + 2 * e) ^ 2 ≤
        (stage24ImprovedTau r + 3 * e) ^ 2 := by
    have hproduct :
        0 ≤ ((stage24ImprovedTau r + 3 * e) -
              (stage24ImprovedTau r + 2 * e)) *
            ((stage24ImprovedTau r + 3 * e) +
              (stage24ImprovedTau r + 2 * e)) :=
      mul_nonneg (sub_nonneg.mpr hrowLeColumn)
        (add_nonneg hcolumnNonneg hrowNonneg)
    nlinarith
  have hrow : (stage24ImprovedTau r + 2 * e) ^ 2 ≤ 300 * r :=
    hrowSqLe.trans hcolumn
  exact ⟨hrNonneg, hrSmall, hetaNonneg, hetaSmall, hkappaNonneg,
    hphase, htail, heLe, hrho, hE, hfinal, hcolumn, hrow⟩

/-- Stability with constant `300` in row width two, for `0 ≤ ε ≤ 300⁻⁴`: if the high-rank tail of
`g` is at most `ε`, some generalized cross is within Hamming distance `300 ε^{1/4}` of `g`. -/
theorem exists_cross_hammingDistance_le_stage24_improved_of_small
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hsmall : epsilon ≤ (1 / 300 : ℝ) ^ 4)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        300 * Real.sqrt (Real.sqrt epsilon) := by
  let r := Real.sqrt (Real.sqrt epsilon)
  let eta := stage24ImprovedEta r
  let kappa := stage24ImprovedKappa r
  let tau := stage24ImprovedTau r
  obtain ⟨_, _, heta, hetaSmall, hkappa, hphase, htailTau, _, hrho,
      hEOne, hfinal, hcolumn, hrow⟩ :=
    stage24_improvedDecoderParameters epsilon hepsilon hsmall
  have htau : 0 ≤ tau := by
    unfold tau stage24ImprovedTau
    positivity
  have hkappaEq : kappa = 50 * eta := by
    rfl
  have htail' : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2 :=
    htail.trans htailTau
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
        g twoRowFirst kappa tau hkappa htau htail' (by
          intro ruling _hne t
          rw [hkappaEq]
          have hbound := hall ruling (kernelElement t)
          simpa only [kernelElement] using hbound)
      exact ⟨G, hG.trans hrow⟩
    · obtain ⟨active, _hactive, hinactive⟩ := hone
      obtain ⟨G, hG⟩ := exists_rowSketch_hammingDistance_le_of_zeroPhase
        g active kappa tau hkappa htau htail' (by
          intro ruling hne t
          rw [hkappaEq]
          have hbound := hinactive ruling hne (kernelElement t)
          simpa only [kernelElement] using hbound)
      exact ⟨G, hG.trans hrow⟩
  · let vNonzero : NonzeroVector q := ⟨v, hv⟩
    rcases hdichotomy with hall | hone
    · obtain ⟨G, hG⟩ := exists_columnSketch_hammingDistance_le_of_allInactive
        g vNonzero kappa tau hkappa htau htail' (by
          intro ruling t
          rw [hkappaEq]
          exact hall ruling t)
      exact ⟨G, hG.trans hcolumn⟩
    · obtain ⟨active, _hactive, hinactive⟩ := hone
      rcases twoRow_nonzeroVector_classification active with
        hactiveFirst | hactiveSecond | hactiveDiagonal
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_firstActive
          g vNonzero kappa eta tau hkappa heta htau htail'
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowSecond (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowDiagonal (by decide) t)
          hodd hEOne hrho
        exact ⟨G, hG.trans hfinal⟩
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_secondActive
          g vNonzero kappa eta tau hkappa heta htau htail'
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowFirst (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowDiagonal (by decide) t)
          hodd hEOne hrho
        exact ⟨G, hG.trans hfinal⟩
      · subst active
        obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_diagonalActive
          g vNonzero kappa eta tau hkappa heta htau htail'
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowFirst (by decide) t)
          (by
            intro t
            rw [hkappaEq]
            exact hinactive twoRowSecond (by decide) t)
          hodd hEOne hrho
        exact ⟨G, hG.trans hfinal⟩

/-- Explicit-constant stability in row width two: if `g : F₂^{2×q} → {±1}` has high-rank Fourier
tail at most `ε` (any `ε ≥ 0`), then some generalized cross is within Hamming distance
`300 ε^{1/4}` of `g`, uniformly in `q`. -/
theorem exists_cross_hammingDistance_le_stage24_improved
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ epsilon) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        300 * Real.sqrt (Real.sqrt epsilon) := by
  by_cases hsmall : epsilon ≤ (1 / 300 : ℝ) ^ 4
  · exact exists_cross_hammingDistance_le_stage24_improved_of_small
      g epsilon hepsilon hsmall htail
  · let s := Real.sqrt epsilon
    let r := Real.sqrt s
    have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hrNonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hsSq : s ^ 2 = epsilon := Real.sq_sqrt hepsilon
    have hrSq : r ^ 2 = s := Real.sq_sqrt hsNonneg
    have hrLarge : (1 : ℝ) / 300 < r := by
      by_contra hnot
      have hrSmall : r ≤ 1 / 300 := le_of_not_gt hnot
      have hrSqSmall : r ^ 2 ≤ ((1 : ℝ) / 300) ^ 2 := by
        nlinarith [sq_nonneg (r - 1 / 300)]
      have hsSmall : s ≤ ((1 : ℝ) / 300) ^ 2 := by
        rw [hrSq] at hrSqSmall
        exact hrSqSmall
      have hsSqSmall : s ^ 2 ≤ (((1 : ℝ) / 300) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (s - ((1 : ℝ) / 300) ^ 2)]
      have hepsilonSmall : epsilon ≤ ((1 : ℝ) / 300) ^ 4 := by
        rw [hsSq] at hsSqSmall
        nlinarith
      exact hsmall hepsilonSmall
    let G : Cross 2 q := Cross.rowSketch 0 (fun _ ↦ ⟨1, by right; rfl⟩)
    refine ⟨G, (hammingDistance_le_one g (fun T ↦ G T)).trans ?_⟩
    change 1 ≤ 300 * r
    linarith

end
end Grassmann.BilinearForms
