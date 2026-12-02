import Grassmann.Pseudorandom.FourWise.Bounds
import Grassmann.Pseudorandom.FourWise.FourierExpansion
import Grassmann.Pseudorandom.FourWise.TermEstimate
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Section 6 of TR18-006: the final bound in the simplified case

Section 6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), proves the simplified case of Theorem 2.15. This file states the dimension counts
of Lemmas 6.1 and 6.2 in the `Fourier.Section6` namespace, the bounds for Terms 1 and 2 of the
Cauchy–Schwarz expansion (given the shared-product form of Lemma A.5 and a Lemma 3.20 bound), and
the final correlation bound `2^{7r³} η ε / 2^{dℓ}`. The final bound is stated for several forms of
the local correlation: bounded pointwise by a four-square-root sum, an additive-pair block
`c₁(p) c₂(q) c₃(p + q) c₄(q)` with weights of absolute value at most `1`, and a weighted sum of
four Fourier coefficients. The Fourier expansion and the two term estimates are hypotheses.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

/--
TR18-006 Lemma 6.1: in the simplified four-wise case, the dimension `d` of the
generated ambient row space is the sum of the independent variable blocks shown
in the paper.
-/
theorem Fourier.Section6.ambientDim_eq
    {g r v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7 : ℕ} :
    FourWiseSimplified.ambientDim g r v d0 d1 d2 gamma gammaBar w sigma1 sigma2
        sigma3 sigma4 phi5 phi6 psi7 =
      g + r + v + (2 * d0 + 2 * d1 + 2 * d2) + (gamma + gammaBar) + w +
        (3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 + phi6 +
          psi7) := by
  rfl

/--
TR18-006 Lemma 6.2: in the simplified four-wise case, the two term dimensions
plus the two input row counts add to twice the ambient dimension.
-/
theorem Fourier.Section6.term_dims_add_rows_eq_two_ambient
    {g rRows v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7 r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24) :
    FourWiseSimplified.termOneDim v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 +
        FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1 d2 gammaBar w
          sigma1 sigma2 sigma3 d0 +
        FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1 d2 r24 gamma sigma1 sigma3
          phi5 sigma2 +
        FourWiseSimplified.secondInputRows g r2 v d1 d2 w psi7 d0 sigma1 sigma3 phi5 =
      2 *
        FourWiseSimplified.ambientDim g rRows v d0 d1 d2 gamma gammaBar w sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7 := by
  exact FourWiseSimplified.term_dims_add_rows_eq_two_ambient hr13 hr24

/--
Lemma 6.2 of TR18-006 in the paper's displayed form: if both input row counts equal the level
`i`, the two Cauchy–Schwarz dimensions satisfy `d₁ + i + d₂ + i = 2d`.
-/
theorem Fourier.Section6.term_dims_add_level_eq_two_ambient
    {i g rRows v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7 r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1 d2 gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1 d2 w psi7 d0 sigma1 sigma3
        phi5 =
        i) :
    FourWiseSimplified.termOneDim v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 +
        i +
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1 d2 r24 gamma sigma1
          sigma3 phi5 sigma2 +
          i) =
      2 *
        FourWiseSimplified.ambientDim g rRows v d0 d1 d2 gamma gammaBar w sigma1
          sigma2 sigma3 sigma4 phi5 phi6 psi7 := by
  have hrows :=
    Fourier.Section6.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0 := d0) (d1 := d1) (d2 := d2)
      (gamma := gamma) (gammaBar := gammaBar) (w := w) (sigma1 := sigma1)
      (sigma2 := sigma2) (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5)
      (phi6 := phi6) (psi7 := psi7) (r13 := r13) (r24 := r24) (r3 := r3)
      (r2 := r2) hr13 hr24
  omega

/--
The bound for Term 1 in Section 6 of TR18-006. If `term1` is at most the shared-product average
`E lam(l, s) psi(s, r)` of Lemma A.5 (with `lam, psi ≥ 0`), the maximal left-fiber average
`max_s E_l lam(l, s)` is at most the Lemma 3.20 bound with denominator `d₁ ℓ`, and
`E psi ≤ l2Mass ≤ 2^{i²} η / 2^{iℓ}`, then `term1 ≤ termBound (7 i³) d₁ i ℓ η ε`, where
`d₁ = FourWiseSimplified.termOneDim …`.
-/
theorem Fourier.Section6.termOneBound_of_sharedProductReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 l2Mass eta eps : ℝ}
    {i ell v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) ≤
        lemma320FinalBound i
          (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
            sigma1 sigma2 d0 phi5 * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
        i ell eta eps := by
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320_l2
    (lam := lam) (psi := psi)
    (d := FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
      sigma1 sigma2 d0 phi5)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 1 bound of `termOneBound_of_sharedProductReduction`, with the Lemma 3.20 bound in its
prefix-denominator form: the prefix parameters are the blocks of the simplified-case
decomposition of `d₁` (`FourWiseSimplified.termOneDim_eq_lemma320_parts`), with
`i = s + (v + d1Block + d2Block + γ̄ + φ₆ + r₁₃) + (σ₁ + σ₂ + d₀) + φ₅` and `ℓ = i + n`.
-/
theorem Fourier.Section6.termOneBound_of_sharedProductPrefixReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 l2Mass eta eps : ℝ}
    {s n i ell v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
    (hi : i = s +
      ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
        ((sigma1 + sigma2 + d0) + phi5)))
    (hell : ell = i + n)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s0, 0 ≤ lam l s0)
    (hpsi_nonneg : ∀ s0 r, 0 ≤ psi s0 r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l : Left => lam l s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s0), by simp⟩) ≤
        lemma320FinalBound
          (s +
            ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
              ((sigma1 + sigma2 + d0) + phi5)))
          (lemma320PrefixDenom s
            (v + d1Block + d2Block + gammaBar + phi6 + r13)
            (sigma1 + sigma2 + d0) phi5 n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
        i ell eta eps := by
  have hd :=
    FourWiseSimplified.termOneDim_eq_lemma320_parts v d1Block d2Block
      gammaBar phi6 r13 sigma1 sigma2 d0 phi5
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320Prefix_l2
    (lam := lam) (psi := psi)
    (s := s)
    (t := v + d1Block + d2Block + gammaBar + phi6 + r13)
    (p := sigma1 + sigma2 + d0)
    (q := phi5)
    (n := n)
    (i := i)
    (d := FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
      sigma1 sigma2 d0 phi5)
    hi hd hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The bound for Term 2 in Section 6 of TR18-006, from the shared-product form of Lemma A.5 and the
Lemma 3.20 bound with denominator `d₂ ℓ`: `term2 ≤ termBound (7 i³) d₂ i ℓ η ε`, where
`d₂ = FourWiseSimplified.termTwoDim …`.
-/
theorem Fourier.Section6.termTwoBound_of_sharedProductReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 l2Mass eta eps : ℝ}
    {i ell sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5
      sigma2 : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term2 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) ≤
        lemma320FinalBound i
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2 * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps := by
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320_l2
    (lam := lam) (psi := psi)
    (d := FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
      sigma1 sigma3 phi5 sigma2)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 2 bound of `termTwoBound_of_sharedProductReduction`, with the Lemma 3.20 bound in its
prefix-denominator form, using the simplified-case decomposition of `d₂`.
-/
theorem Fourier.Section6.termTwoBound_of_sharedProductPrefixReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 l2Mass eta eps : ℝ}
    {s n i ell sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5
      sigma2 : ℕ}
    (hi : i = s +
      ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
        ((sigma1 + sigma3 + phi5) + sigma2)))
    (hell : ell = i + n)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s0, 0 ≤ lam l s0)
    (hpsi_nonneg : ∀ s0 r, 0 ≤ psi s0 r)
    (hterm : term2 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l : Left => lam l s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s0), by simp⟩) ≤
        lemma320FinalBound
          (s +
            ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
              ((sigma1 + sigma3 + phi5) + sigma2)))
          (lemma320PrefixDenom s
            (sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
            (sigma1 + sigma3 + phi5) sigma2 n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps := by
  have hd :=
    FourWiseSimplified.termTwoDim_eq_lemma320_parts sigma4 phi6 psi7
      d1Block d2Block r24 gamma sigma1 sigma3 phi5 sigma2
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320Prefix_l2
    (lam := lam) (psi := psi)
    (s := s)
    (t := sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
    (p := sigma1 + sigma3 + phi5)
    (q := sigma2)
    (n := n)
    (i := i)
    (d := FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
      sigma1 sigma3 phi5 sigma2)
    hi hd hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The additive-pair block mass
`E_ω ∑_s E_q E_p |c₁(ω, p, s)| |c₂(ω, q, s)| |c₃(ω, p + q, s)| |c₄(ω, q, s)|`, which bounds the
local correlation in the simplified Section 6 proof after the characters are collapsed and
before the Cauchy–Schwarz steps.
-/
def Fourier.Section6.addPairBlockMass
    {Omega Pair Freq : Type*}
    [Fintype Omega] [AddCommGroup Pair] [Fintype Pair] [Fintype Freq]
    (c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
      |c₁ omega p s| *
        |c₂ omega q s| *
        |c₃ omega (p + q) s| *
        |c₄ omega q s|)))

/-- The term `E_ω ∑_s E_p c₁(ω, p, s)² · E_p c₃(ω, p, s)²` obtained from the additive-pair block
by Cauchy–Schwarz. -/
def Fourier.Section6.addPairTerm13
    {Omega Pair Freq : Type*} [Fintype Omega] [Fintype Pair] [Fintype Freq]
    (c₁ c₃ : Omega → Pair → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun p : Pair => c₁ omega p s ^ 2) *
      Probability.avg (fun p : Pair => c₃ omega p s ^ 2))

/-- The term `E_ω ∑_s E_q c₄(ω, q, s)² · E_q c₂(ω, q, s)²` obtained from the additive-pair block
by Cauchy–Schwarz. -/
def Fourier.Section6.addPairTerm42
    {Omega Pair Freq : Type*} [Fintype Omega] [Fintype Pair] [Fintype Freq]
    (c₄ c₂ : Omega → Pair → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun q : Pair => c₄ omega q s ^ 2) *
      Probability.avg (fun q : Pair => c₂ omega q s ^ 2))

/--
If the local correlation is the weighted additive-pair sum
`∑_s E_q E_p c₁(p) c₂(q) c₃(p + q) c₄(q) · weight(p, q)` with `|weight| ≤ 1`, then
`|E corr| ≤ addPairBlockMass c₁ c₂ c₃ c₄`.
-/
theorem Fourier.Section6.abs_avg_le_addPairBlockMass_of_weightedBlock
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {weight : Omega → Pair → Pair → Freq → ℝ}
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
        (c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
          weight omega p q s)))
    (hweight : ∀ omega p q s, |weight omega p q s| ≤ 1) :
    |Probability.avg corr| ≤ Fourier.Section6.addPairBlockMass c₁ c₂ c₃ c₄ := by
  have hpoint : ∀ omega p q s,
      |(c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
          weight omega p q s| ≤
        |c₁ omega p s| * |c₂ omega q s| * |c₃ omega (p + q) s| *
          |c₄ omega q s| := by
    intro omega p q s
    calc
      |(c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
          weight omega p q s| =
          |c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s| *
            |weight omega p q s| := by
            rw [abs_mul]
      _ ≤ |c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s| *
          1 := by
            exact mul_le_mul_of_nonneg_left (hweight omega p q s) (abs_nonneg _)
      _ = |c₁ omega p s| * |c₂ omega q s| * |c₃ omega (p + q) s| *
          |c₄ omega q s| := by
            rw [abs_mul, abs_mul, abs_mul]
            ring
  have homega : ∀ omega,
      |corr omega| ≤ ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |c₁ omega p s| * |c₂ omega q s| * |c₃ omega (p + q) s| *
            |c₄ omega q s|)) := by
    intro omega
    calc
      |corr omega| =
          |∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            (c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
              weight omega p q s))| := by
            rw [hcorr omega]
      _ ≤ ∑ s : Freq, |Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            (c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
              weight omega p q s))| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Freq, Probability.avg (fun q : Pair => |Probability.avg (fun p : Pair =>
            (c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
              weight omega p q s)|) := by
            apply Finset.sum_le_sum
            intro s hs
            exact Probability.abs_avg_le_avg_abs _
      _ ≤ ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            |(c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
              weight omega p q s|)) := by
            apply Finset.sum_le_sum
            intro s hs
            apply Probability.avg_le_avg
            intro q
            exact Probability.abs_avg_le_avg_abs _
      _ ≤ ∑ s : Freq,
          Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            |c₁ omega p s| * |c₂ omega q s| * |c₃ omega (p + q) s| *
              |c₄ omega q s|)) := by
            apply Finset.sum_le_sum
            intro s hs
            apply Probability.avg_le_avg
            intro q
            apply Probability.avg_le_avg
            intro p
            exact hpoint omega p q s
  calc
    |Probability.avg corr| ≤ Probability.avg (fun omega : Omega => |corr omega|) :=
      Probability.abs_avg_le_avg_abs corr
    _ ≤ Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |c₁ omega p s| * |c₂ omega q s| * |c₃ omega (p + q) s| *
            |c₄ omega q s|))) := by
          exact Probability.avg_le_avg homega

/--
The final bound of Section 6 from an additive-pair block. If `|E corr|` is at most
`addPairBlockMass c₁ c₂ c₃ c₄`, the terms `addPairTerm13 c₁ c₃` and `addPairTerm42 c₄ c₂` are
bounded by `term1` and `term2`, and these satisfy the Section 6 term estimates, then
`|E corr| ≤ finalBound (7 rankBound³)` at the ambient dimension. The proof bounds the block mass by
the geometric mean of the two terms (Cauchy–Schwarz in the pattern `(p, q, p + q, q)`) and
applies Lemma 6.2.
-/
theorem Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_addPairBlockReduction
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hcorr : |Probability.avg corr| ≤ Fourier.Section6.addPairBlockMass c₁ c₂ c₃ c₄)
    (hterm1 : Fourier.Section6.addPairTerm13 c₁ c₃ ≤ term1)
    (hterm2 : Fourier.Section6.addPairTerm42 c₄ c₂ ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hpair :
      Fourier.Section6.addPairBlockMass c₁ c₂ c₃ c₄ ≤
        Real.sqrt (Fourier.Section6.addPairTerm13 c₁ c₃) *
          Real.sqrt (Fourier.Section6.addPairTerm42 c₄ c₂) := by
    exact avg_sum_avg_add_pair_abs_mul_le_sqrt_pair_terms c₁ c₂ c₃ c₄
  have hmono :
      Real.sqrt (Fourier.Section6.addPairTerm13 c₁ c₃) *
          Real.sqrt (Fourier.Section6.addPairTerm42 c₄ c₂) ≤
        Real.sqrt term1 * Real.sqrt term2 := by
    exact mul_le_mul (Real.sqrt_le_sqrt hterm1) (Real.sqrt_le_sqrt hterm2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfinal :
      Real.sqrt term1 * Real.sqrt term2 ≤
        FourWiseScalar.finalBound (7 * rankBound ^ 3)
          (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
          ell eta eps :=
    FourWiseScalar.sqrt_term_product_le_simplified_paper_finalBound
      heta heps hr13 hr24 hthird hsecond hir hterm1_bound hterm2_bound
  exact hcorr.trans (hpair.trans (hmono.trans hfinal))

/--
The final bound of Section 6 when the local correlation is a weighted additive-pair sum with
weights of absolute value at most `1`: the combination of
`abs_avg_le_addPairBlockMass_of_weightedBlock` and
`abs_avg_le_simplified_paper_finalBound_of_addPairBlockReduction`.
-/
theorem Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weightedAddPairBlock
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {weight : Omega → Pair → Pair → Freq → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
        (c₁ omega p s * c₂ omega q s * c₃ omega (p + q) s * c₄ omega q s) *
          weight omega p q s)))
    (hweight : ∀ omega p q s, |weight omega p q s| ≤ 1)
    (hterm1 : Fourier.Section6.addPairTerm13 c₁ c₃ ≤ term1)
    (hterm2 : Fourier.Section6.addPairTerm42 c₄ c₂ ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hmass :
      |Probability.avg corr| ≤ Fourier.Section6.addPairBlockMass c₁ c₂ c₃ c₄ :=
    Fourier.Section6.abs_avg_le_addPairBlockMass_of_weightedBlock hcorr hweight
  exact Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_addPairBlockReduction
    heta heps hr13 hr24 hthird hsecond hir hmass hterm1 hterm2 hterm1_bound
    hterm2_bound

/--
The final bound of Section 6 for Theorem 2.15 in the simplified case: if each `|corr g|` is at
most the four-square-root sum `∑_t √A √B √C √D` and the two Section 6 term estimates hold, then
`|E corr| ≤ finalBound (7 rankBound³)` at the ambient dimension.
-/
theorem Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_pointwise_sqrt_bound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hcorr : ∀ g0 : G,
      |corr g0| ≤ ∑ t : T,
        √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t))
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  exact FourWiseScalar.abs_avg_le_simplified_paper_finalBound_of_pointwise_sqrt_bound
    heta heps hr13 hr24 hthird hsecond hir hA hB hC hD hcorr hterm1 hterm2
    hterm1_bound hterm2_bound

/--
The final bound of Section 6 when each local correlation is a weighted frequency sum
`corr g = ∑_t coeff(g, t) weight(g, t)` with `|weight| ≤ 1` and
`|coeff| ≤ √A √B √C √D`, under the two Section 6 term estimates.
-/
theorem Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weighted_sum
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {coeff weight A B C D : G → T → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hcorr : ∀ g0, corr g0 = ∑ t : T, coeff g0 t * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hcoeff : ∀ g0 t,
      |coeff g0 t| ≤ √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t))
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hcorr_sqrt :
      ∀ g0 : G,
        |corr g0| ≤ ∑ t : T,
          √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t) :=
    pointwise_abs_corr_le_sum_four_sqrt_of_weighted_sum corr coeff weight A B C D
      hcorr hweight hcoeff
  exact Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_pointwise_sqrt_bound
    heta heps hr13 hr24 hthird hsecond hir hA hB hC hD hcorr_sqrt hterm1 hterm2
    hterm1_bound hterm2_bound

/--
The final bound of Section 6 when each local correlation is a weighted sum of products of four
Fourier coefficients, `corr g = ∑_t c₁ c₂ c₃ c₄ · weight` with `|weight| ≤ 1`, and the term
estimates bound `E ∑_t c₁² c₃²` and `E ∑_t c₄² c₂²`.
-/
theorem Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weighted_coeff_product
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  exact Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weighted_sum
    (corr := corr)
    (coeff := fun g0 t => c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t)
    (weight := weight)
    (A := fun g0 t => (c₁ g0 t) ^ 2)
    (B := fun g0 t => (c₂ g0 t) ^ 2)
    (C := fun g0 t => (c₃ g0 t) ^ 2)
    (D := fun g0 t => (c₄ g0 t) ^ 2)
    heta heps hr13 hr24 hthird hsecond hir
    (fun g0 t => sq_nonneg (c₁ g0 t))
    (fun g0 t => sq_nonneg (c₂ g0 t))
    (fun g0 t => sq_nonneg (c₃ g0 t))
    (fun g0 t => sq_nonneg (c₄ g0 t))
    hcorr hweight
    (by
      intro g0 t
      exact abs_four_coeff_mul_le_sqrt_sq_mul_sqrt_sq
        (fun t : T => c₁ g0 t) (fun t : T => c₂ g0 t)
        (fun t : T => c₃ g0 t) (fun t : T => c₄ g0 t) t)
    hterm1 hterm2 hterm1_bound hterm2_bound

end Grassmann.Pseudorandom
