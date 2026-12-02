import Grassmann.Pseudorandom.Theorem215.GeneralCaseEndpoint

/-!
# The Section 7 correlation bound for the Theorem 2.13 zoom table

Section 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), bounds the average of a weighted sum of four-fold products of
coefficients. This file states that bound with the right-hand factor of each shared product
specialized to the Theorem 2.13 zoom-level table `theorem213ZoomLevelTable`. The hypotheses are
the coefficient-product bounds by `term1` and `term2`, the two Lemma 3.20 fiber bounds, and the
two shared-product reductions (Lemmas 7.2 and 7.3) for the Section 7 terms. Two of the four
theorems derive `|Ψ₇a| = |Δ₀'|` from two bases of the same range (Section 5.5).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
Section 7 correlation bound of TR18-006 with the right marginals bounded by the squared
Theorem 2.13 zoom-level table. If `corr g0 = ∑_t c₁ c₂ c₃ c₄ · weight` with `|weight| ≤ 1`, the
averages of `∑_t c₁² c₃²` and `∑_t c₄² c₂²` are at most `term1` and `term2`, and each `termᵢ` is
dominated by a shared product whose fiber averages satisfy Lemma 3.20 and whose right marginal is
at most the squared average of `theorem213ZoomLevelTable F idx`, then
`|E[corr]| ≤ finalBound (7 rankBound³) d l η ε`, where `d` is the ambient dimension.

The prefix-form Lemma 7.2 and 7.3 bounds
(`Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213` and its Term 2
analogue) replace the abstract `termBound` hypotheses.
-/
theorem Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds
    {Left1 Shared1 Right1 Left2 Shared2 Right2 : Type*}
    [Fintype Left1] [Fintype Shared1] [Fintype Right1]
    [Nonempty Left1] [Nonempty Shared1] [Nonempty Right1]
    [Fintype Left2] [Fintype Shared2] [Fintype Right2]
    [Nonempty Left2] [Nonempty Shared2] [Nonempty Right2]
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    (lam1 : Left1 → Shared1 → ℝ) (psi1 : Shared1 → Right1 → ℝ)
    (lam2 : Left2 → Shared2 → ℝ) (psi2 : Shared2 → Right2 → ℝ)
    {term1 term2 eta eps : ℝ}
    {rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      s1 n1 s2 n2 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        idx.1)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell2 : l = idx.1 + n2)
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hcoeffTerm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hcoeffTerm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
    (hlam1_nonneg : ∀ l0 s0, 0 ≤ lam1 l0 s0)
    (hpsi1_nonneg : ∀ s0 r, 0 ≤ psi1 s0 r)
    (hterm1_shared : term1 ≤
      Probability.avg (fun x : Shared1 × Left1 × Right1 => lam1 x.2.1 x.1 * psi1 x.1 x.2.2))
    (hbase1 :
      ((Finset.univ : Finset Shared1).image
          (fun s0 => Probability.avg (fun l0 : Left1 => lam1 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared1›
          exact ⟨Probability.avg (fun l0 : Left1 => lam1 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s1 +
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s1
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n1) eps)
    (hpsi1_avg :
      Probability.avg (fun x : Shared1 × Right1 => psi1 x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2))
    (hlam2_nonneg : ∀ l0 s0, 0 ≤ lam2 l0 s0)
    (hpsi2_nonneg : ∀ s0 r, 0 ≤ psi2 s0 r)
    (hterm2_shared : term2 ≤
      Probability.avg (fun x : Shared2 × Left2 × Right2 => lam2 x.2.1 x.1 * psi2 x.1 x.2.2))
    (hbase2 :
      ((Finset.univ : Finset Shared2).image
          (fun s0 => Probability.avg (fun l0 : Left2 => lam2 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared2›
          exact ⟨Probability.avg (fun l0 : Left2 => lam2 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s2 +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s2
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n2) eps)
    (hpsi2_avg :
      Probability.avg (fun x : Shared2 × Right2 => psi2 x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hterm1_bound :
      term1 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6)
          idx.1 l eta eps := by
    exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213
      (B := B) (F := F) hB hBasis idx lam1 psi1 hi1 hell1 heps hFourierEta
      hlam1_nonneg hpsi1_nonneg hterm1_shared hbase1 hpsi1_avg
  have hterm2_bound :
      term2 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
          idx.1 l eta eps := by
    exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213
      (B := B) (F := F) hB hBasis idx lam2 psi2 hi2 hell2 heps hFourierEta
      hlam2_nonneg hpsi2_nonneg hterm2_shared hbase2 hpsi2_avg
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_coeff_product
    (i := idx.1) (ell := l) heta heps hr13 hr24 hpsi hthird hsecond hir hcorr
    hweight hcoeffTerm1 hcoeffTerm2 hterm1_bound hterm2_bound

/--
The Section 7 correlation bound of TR18-006 with the right factor of each shared product equal to
the squared zoom-level table `(theorem213ZoomLevelTable F idx z)²`.

Compared with `Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds`, the
two right-marginal hypotheses are dropped; the remaining shared-product inputs are the two
left-block reductions and their Lemma 3.20 fiber bounds.
-/
theorem Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds_rightZoomSq
    {Left1 Shared1 Left2 Shared2 : Type*}
    [Fintype Left1] [Fintype Shared1] [Nonempty Left1] [Nonempty Shared1]
    [Fintype Left2] [Fintype Shared2] [Nonempty Left2] [Nonempty Shared2]
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    (lam1 : Left1 → Shared1 → ℝ) (lam2 : Left2 → Shared2 → ℝ)
    {term1 term2 eta eps : ℝ}
    {rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      s1 n1 s2 n2 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        idx.1)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell2 : l = idx.1 + n2)
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hcoeffTerm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hcoeffTerm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
    (hlam1_nonneg : ∀ l0 s0, 0 ≤ lam1 l0 s0)
    (hterm1_shared : term1 ≤
      Probability.avg (fun x : Shared1 × Left1 × HVertex (Fin idx.1) V =>
        lam1 x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase1 :
      ((Finset.univ : Finset Shared1).image
          (fun s0 => Probability.avg (fun l0 : Left1 => lam1 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared1›
          exact ⟨Probability.avg (fun l0 : Left1 => lam1 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s1 +
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s1
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n1) eps)
    (hlam2_nonneg : ∀ l0 s0, 0 ≤ lam2 l0 s0)
    (hterm2_shared : term2 ≤
      Probability.avg (fun x : Shared2 × Left2 × HVertex (Fin idx.1) V =>
        lam2 x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase2 :
      ((Finset.univ : Finset Shared2).image
          (fun s0 => Probability.avg (fun l0 : Left2 => lam2 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared2›
          exact ⟨Probability.avg (fun l0 : Left2 => lam2 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s2 +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s2
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n2) eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hterm1_bound :
      term1 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6)
          idx.1 l eta eps := by
    exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx lam1 hi1 hell1 heps hFourierEta
      hlam1_nonneg hterm1_shared hbase1
  have hterm2_bound :
      term2 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
          idx.1 l eta eps := by
    exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx lam2 hi2 hell2 heps hFourierEta
      hlam2_nonneg hterm2_shared hbase2
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_coeff_product
    (i := idx.1) (ell := l) heta heps hr13 hr24 hpsi hthird hsecond hir hcorr
    hweight hcoeffTerm1 hcoeffTerm2 hterm1_bound hterm2_bound

/--
The Section 7 correlation bound of TR18-006 for the Theorem 2.13 zoom-level table, with
`|Ψ₇a| = |Δ₀'|` derived from two bases of the same range (Section 5.5).
-/
theorem Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds_A7GraphSplit
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {Left1 Shared1 Right1 Left2 Shared2 Right2 : Type*}
    [Fintype Left1] [Fintype Shared1] [Fintype Right1]
    [Nonempty Left1] [Nonempty Shared1] [Nonempty Right1]
    [Fintype Left2] [Fintype Shared2] [Fintype Right2]
    [Nonempty Left2] [Nonempty Shared2] [Nonempty Right2]
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      s1 n1 s2 n2 : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    (lam1 : Left1 → Shared1 → ℝ) (psi1 : Shared1 → Right1 → ℝ)
    (lam2 : Left2 → Shared2 → ℝ) (psi2 : Shared2 → Right2 → ℝ)
    {term1 term2 eta eps : ℝ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        idx.1)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell2 : l = idx.1 + n2)
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hcoeffTerm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hcoeffTerm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
    (hlam1_nonneg : ∀ l0 s0, 0 ≤ lam1 l0 s0)
    (hpsi1_nonneg : ∀ s0 r, 0 ≤ psi1 s0 r)
    (hterm1_shared : term1 ≤
      Probability.avg (fun x : Shared1 × Left1 × Right1 => lam1 x.2.1 x.1 * psi1 x.1 x.2.2))
    (hbase1 :
      ((Finset.univ : Finset Shared1).image
          (fun s0 => Probability.avg (fun l0 : Left1 => lam1 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared1›
          exact ⟨Probability.avg (fun l0 : Left1 => lam1 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s1 +
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s1
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n1) eps)
    (hpsi1_avg :
      Probability.avg (fun x : Shared1 × Right1 => psi1 x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2))
    (hlam2_nonneg : ∀ l0 s0, 0 ≤ lam2 l0 s0)
    (hpsi2_nonneg : ∀ s0 r, 0 ≤ psi2 s0 r)
    (hterm2_shared : term2 ≤
      Probability.avg (fun x : Shared2 × Left2 × Right2 => lam2 x.2.1 x.1 * psi2 x.1 x.2.2))
    (hbase2 :
      ((Finset.univ : Finset Shared2).image
          (fun s0 => Probability.avg (fun l0 : Left2 => lam2 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared2›
          exact ⟨Probability.avg (fun l0 : Left2 => lam2 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s2 +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s2
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n2) eps)
    (hpsi2_avg :
      Probability.avg (fun x : Shared2 × Right2 => psi2 x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        l eta eps := by
  exact Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds
    (B := B) (F := F) hB hBasis idx lam1 psi1 lam2 psi2 heps hFourierEta hr13 hr24
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis pivotBasis)
    hthird hsecond hir hi1 hell1 hi2 hell2 hcorr hweight hcoeffTerm1 hcoeffTerm2
    hlam1_nonneg hpsi1_nonneg hterm1_shared hbase1 hpsi1_avg
    hlam2_nonneg hpsi2_nonneg hterm2_shared hbase2 hpsi2_avg

/--
The Section 7 correlation bound of TR18-006 with the squared zoom-level table as right factor,
with `|Ψ₇a| = |Δ₀'|` derived from two bases of the same range (Section 5.5).
-/
theorem
    Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds_rightZoomSq_A7GraphSplit
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {Left1 Shared1 Left2 Shared2 : Type*}
    [Fintype Left1] [Fintype Shared1] [Nonempty Left1] [Nonempty Shared1]
    [Fintype Left2] [Fintype Shared2] [Nonempty Left2] [Nonempty Shared2]
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      s1 n1 s2 n2 : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    (lam1 : Left1 → Shared1 → ℝ) (lam2 : Left2 → Shared2 → ℝ)
    {term1 term2 eta eps : ℝ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        idx.1)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell2 : l = idx.1 + n2)
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hcoeffTerm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hcoeffTerm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
    (hlam1_nonneg : ∀ l0 s0, 0 ≤ lam1 l0 s0)
    (hterm1_shared : term1 ≤
      Probability.avg (fun x : Shared1 × Left1 × HVertex (Fin idx.1) V =>
        lam1 x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase1 :
      ((Finset.univ : Finset Shared1).image
          (fun s0 => Probability.avg (fun l0 : Left1 => lam1 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared1›
          exact ⟨Probability.avg (fun l0 : Left1 => lam1 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s1 +
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s1
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n1) eps)
    (hlam2_nonneg : ∀ l0 s0, 0 ≤ lam2 l0 s0)
    (hterm2_shared : term2 ≤
      Probability.avg (fun x : Shared2 × Left2 × HVertex (Fin idx.1) V =>
        lam2 x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase2 :
      ((Finset.univ : Finset Shared2).image
          (fun s0 => Probability.avg (fun l0 : Left2 => lam2 l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared2›
          exact ⟨Probability.avg (fun l0 : Left2 => lam2 l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s2 +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s2
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n2) eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        l eta eps := by
  exact Fourier.Section7ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam1 lam2 heps hFourierEta hr13 hr24
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis pivotBasis)
    hthird hsecond hir hi1 hell1 hi2 hell2 hcorr hweight hcoeffTerm1 hcoeffTerm2
    hlam1_nonneg hterm1_shared hbase1 hlam2_nonneg hterm2_shared hbase2

end Grassmann.Pseudorandom
