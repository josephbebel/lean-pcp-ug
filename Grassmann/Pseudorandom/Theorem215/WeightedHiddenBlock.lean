import Grassmann.Pseudorandom.Lemma73.FrequencyFiberForm

/-!
# Section 7 bounds from weighted hidden-block and shifted-pair expressions

Final Section 7 bounds for Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). If the correlation `corr` is a weighted
hidden-block or shifted additive-pair expression, as produced by the general character collapse,
with weights bounded by `1` in absolute value, and the two Section 7 terms satisfy the Lemma 7.2
and Lemma 7.3 bounds, then `|E corr|` is at most the Theorem 2.15 bound. The file also defines
the shifted additive-pair block mass `Fourier.Section7.shiftedPairBlockMass` and the
first/third and fourth/second terms `Fourier.Section7.shiftedPairTerm13`,
`Fourier.Section7.shiftedPairTerm42` derived from it.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators


/--
Section 7 bound from a weighted hidden-block expression: if each `corr omega` is the sum over `s`
of the hidden-block average of `left · f · right · gFun` times a weight with `|weight| ≤ 1`, and
the hidden terms `hiddenTerm13 left right` and `hiddenTerm42 gFun f` are bounded by `term1`,
`term2`, which satisfy the Lemma 7.2 and Lemma 7.3 bounds, then `|E corr|` is at most the
Theorem 2.15 bound `FourWiseScalar.finalBound`.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weightedHiddenBlock
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden] [Fintype Freq]
    {corr : Omega → ℝ} {left right : Omega → Freq → ℝ}
    {f gFun : Omega → Hidden → Freq → ℝ}
    {weight : Omega → Hidden → Freq → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun h : Hidden =>
        (left omega s * f omega h s * right omega s * gFun omega h s) *
          weight omega h s))
    (hweight : ∀ omega h s, |weight omega h s| ≤ 1)
    (hterm1 : Fourier.Section7.hiddenTerm13 left right ≤ term1)
    (hterm2 : Fourier.Section7.hiddenTerm42 gFun f ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hmass :
      |Probability.avg corr| ≤ Fourier.Section7.hiddenBlockMass left right f gFun :=
    Fourier.Section7.abs_avg_le_hiddenBlockMass_of_weightedBlock hcorr hweight
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_hiddenBlockReduction
    heta heps hr13 hr24 hpsi hthird hsecond hir hmass hterm1 hterm2 hterm1_bound
    hterm2_bound

/--
The shifted additive-pair block mass
`E_ω ∑_s E_q E_p |c₁(p + s₁)| |c₂(q + s₂)| |c₃(p + q + s₃)| |c₄(q + s₄)|`,
the quantity in the Section 7 proof after the character collapse and before the Cauchy–Schwarz
reductions.
-/
def Fourier.Section7.shiftedPairBlockMass
    {Omega Pair Freq : Type*}
    [Fintype Omega] [AddCommGroup Pair] [Fintype Pair] [Fintype Freq]
    (c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ)
    (s₁ s₂ s₃ s₄ : Omega → Freq → Pair) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
      |c₁ omega (p + s₁ omega s) s| *
        |c₂ omega (q + s₂ omega s) s| *
        |c₃ omega (p + q + s₃ omega s) s| *
        |c₄ omega (q + s₄ omega s) s|)))

/-- Section 7 shifted additive-pair block masses are nonnegative. -/
theorem Fourier.Section7.shiftedPairBlockMass_nonneg
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ)
    (s₁ s₂ s₃ s₄ : Omega → Freq → Pair) :
    0 ≤ Fourier.Section7.shiftedPairBlockMass c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ := by
  unfold Fourier.Section7.shiftedPairBlockMass
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  apply Probability.avg_nonneg
  intro q
  apply Probability.avg_nonneg
  intro p
  positivity

/-- The first/third term `E_ω ∑_s E_p c₁(p)² · E_p c₃(p)²` of a shifted Section 7 additive-pair
block. -/
def Fourier.Section7.shiftedPairTerm13
    {Omega Pair Freq : Type*} [Fintype Omega] [Fintype Pair] [Fintype Freq]
    (c₁ c₃ : Omega → Pair → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun p : Pair => c₁ omega p s ^ 2) *
      Probability.avg (fun p : Pair => c₃ omega p s ^ 2))

/-- Section 7 shifted additive-pair first/third terms are nonnegative. -/
theorem Fourier.Section7.shiftedPairTerm13_nonneg
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (c₁ c₃ : Omega → Pair → Freq → ℝ) :
    0 ≤ Fourier.Section7.shiftedPairTerm13 c₁ c₃ := by
  unfold Fourier.Section7.shiftedPairTerm13
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  apply mul_nonneg
  · apply Probability.avg_nonneg
    intro p
    exact sq_nonneg _
  · apply Probability.avg_nonneg
    intro p
    exact sq_nonneg _

/--
Shared-product form of the shifted Section 7 first/third term: it is the average over
`((ω, s), p, p')` of `|Freq| · c₁(p)² · c₃(p')²`. This is the normalization to which the
Lemma 7.2 shared-product bound applies.
-/
theorem Fourier.Section7.shiftedPairTerm13_eq_sharedProduct_avg_scaledLeft
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Pair] [Nonempty Pair]
    [Fintype Freq] [Nonempty Freq]
    (c₁ c₃ : Omega → Pair → Freq → ℝ) :
    Fourier.Section7.shiftedPairTerm13 c₁ c₃ =
      Probability.avg (fun x : (Omega × Freq) × Pair × Pair =>
        ((Fintype.card Freq : ℝ) * (c₁ x.1.1 x.2.1 x.1.2) ^ 2) *
          (c₃ x.1.1 x.2.2 x.1.2) ^ 2) := by
  simpa [Fourier.Section7.shiftedPairTerm13] using
    Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft
      (Omega := Omega) (Freq := Freq) (Left := Pair) (Right := Pair)
      (lam := fun omega p freq => (c₁ omega p freq) ^ 2)
      (psi := fun omega p freq => (c₃ omega p freq) ^ 2)

/-- The fourth/second term `E_ω ∑_s E_q c₄(q)² · E_q c₂(q)²` of a shifted Section 7
additive-pair block. -/
def Fourier.Section7.shiftedPairTerm42
    {Omega Pair Freq : Type*} [Fintype Omega] [Fintype Pair] [Fintype Freq]
    (c₄ c₂ : Omega → Pair → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun q : Pair => c₄ omega q s ^ 2) *
      Probability.avg (fun q : Pair => c₂ omega q s ^ 2))

/-- Section 7 shifted additive-pair fourth/second terms are nonnegative. -/
theorem Fourier.Section7.shiftedPairTerm42_nonneg
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (c₄ c₂ : Omega → Pair → Freq → ℝ) :
    0 ≤ Fourier.Section7.shiftedPairTerm42 c₄ c₂ := by
  unfold Fourier.Section7.shiftedPairTerm42
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  apply mul_nonneg
  · apply Probability.avg_nonneg
    intro q
    exact sq_nonneg _
  · apply Probability.avg_nonneg
    intro q
    exact sq_nonneg _

/--
Shared-product form of the shifted Section 7 fourth/second term: it is the average over
`((ω, s), q, q')` of `|Freq| · c₄(q)² · c₂(q')²`. This is the normalization to which the
Lemma 7.3 shared-product bound applies.
-/
theorem Fourier.Section7.shiftedPairTerm42_eq_sharedProduct_avg_scaledLeft
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Pair] [Nonempty Pair]
    [Fintype Freq] [Nonempty Freq]
    (c₄ c₂ : Omega → Pair → Freq → ℝ) :
    Fourier.Section7.shiftedPairTerm42 c₄ c₂ =
      Probability.avg (fun x : (Omega × Freq) × Pair × Pair =>
        ((Fintype.card Freq : ℝ) * (c₄ x.1.1 x.2.1 x.1.2) ^ 2) *
          (c₂ x.1.1 x.2.2 x.1.2) ^ 2) := by
  simpa [Fourier.Section7.shiftedPairTerm42] using
    Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft
      (Omega := Omega) (Freq := Freq) (Left := Pair) (Right := Pair)
      (lam := fun omega q freq => (c₄ omega q freq) ^ 2)
      (psi := fun omega q freq => (c₂ omega q freq) ^ 2)

/--
If each `corr omega` is a weighted shifted additive-pair sum with weights bounded by `1` in
absolute value, then `|E corr|` is at most the shifted additive-pair block mass.
-/
theorem Fourier.Section7.abs_avg_le_shiftedPairBlockMass_of_weightedBlock
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {s₁ s₂ s₃ s₄ : Omega → Freq → Pair}
    {weight : Omega → Pair → Pair → Freq → ℝ}
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
        (c₁ omega (p + s₁ omega s) s *
            c₂ omega (q + s₂ omega s) s *
            c₃ omega (p + q + s₃ omega s) s *
            c₄ omega (q + s₄ omega s) s) *
          weight omega p q s)))
    (hweight : ∀ omega p q s, |weight omega p q s| ≤ 1) :
    |Probability.avg corr| ≤
      Fourier.Section7.shiftedPairBlockMass c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ := by
  have hpoint : ∀ omega p q s,
      |(c₁ omega (p + s₁ omega s) s *
          c₂ omega (q + s₂ omega s) s *
          c₃ omega (p + q + s₃ omega s) s *
          c₄ omega (q + s₄ omega s) s) *
          weight omega p q s| ≤
        |c₁ omega (p + s₁ omega s) s| *
          |c₂ omega (q + s₂ omega s) s| *
          |c₃ omega (p + q + s₃ omega s) s| *
          |c₄ omega (q + s₄ omega s) s| := by
    intro omega p q s
    calc
      |(c₁ omega (p + s₁ omega s) s *
          c₂ omega (q + s₂ omega s) s *
          c₃ omega (p + q + s₃ omega s) s *
          c₄ omega (q + s₄ omega s) s) *
          weight omega p q s| =
          |c₁ omega (p + s₁ omega s) s *
            c₂ omega (q + s₂ omega s) s *
            c₃ omega (p + q + s₃ omega s) s *
            c₄ omega (q + s₄ omega s) s| *
            |weight omega p q s| := by
            rw [abs_mul]
      _ ≤ |c₁ omega (p + s₁ omega s) s *
            c₂ omega (q + s₂ omega s) s *
            c₃ omega (p + q + s₃ omega s) s *
            c₄ omega (q + s₄ omega s) s| * 1 := by
            exact mul_le_mul_of_nonneg_left (hweight omega p q s) (abs_nonneg _)
      _ = |c₁ omega (p + s₁ omega s) s| *
          |c₂ omega (q + s₂ omega s) s| *
          |c₃ omega (p + q + s₃ omega s) s| *
          |c₄ omega (q + s₄ omega s) s| := by
            rw [abs_mul, abs_mul, abs_mul]
            ring
  have homega : ∀ omega,
      |corr omega| ≤ ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |c₁ omega (p + s₁ omega s) s| *
            |c₂ omega (q + s₂ omega s) s| *
            |c₃ omega (p + q + s₃ omega s) s| *
            |c₄ omega (q + s₄ omega s) s|)) := by
    intro omega
    calc
      |corr omega| =
          |∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            (c₁ omega (p + s₁ omega s) s *
                c₂ omega (q + s₂ omega s) s *
                c₃ omega (p + q + s₃ omega s) s *
                c₄ omega (q + s₄ omega s) s) *
              weight omega p q s))| := by
            rw [hcorr omega]
      _ ≤ ∑ s : Freq, |Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            (c₁ omega (p + s₁ omega s) s *
                c₂ omega (q + s₂ omega s) s *
                c₃ omega (p + q + s₃ omega s) s *
                c₄ omega (q + s₄ omega s) s) *
              weight omega p q s))| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Freq, Probability.avg (fun q : Pair => |Probability.avg (fun p : Pair =>
            (c₁ omega (p + s₁ omega s) s *
                c₂ omega (q + s₂ omega s) s *
                c₃ omega (p + q + s₃ omega s) s *
                c₄ omega (q + s₄ omega s) s) *
              weight omega p q s)|) := by
            apply Finset.sum_le_sum
            intro s hs
            exact Probability.abs_avg_le_avg_abs _
      _ ≤ ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            |(c₁ omega (p + s₁ omega s) s *
                c₂ omega (q + s₂ omega s) s *
                c₃ omega (p + q + s₃ omega s) s *
                c₄ omega (q + s₄ omega s) s) *
              weight omega p q s|)) := by
            apply Finset.sum_le_sum
            intro s hs
            apply Probability.avg_le_avg
            intro q
            exact Probability.abs_avg_le_avg_abs _
      _ ≤ ∑ s : Freq,
          Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
            |c₁ omega (p + s₁ omega s) s| *
              |c₂ omega (q + s₂ omega s) s| *
              |c₃ omega (p + q + s₃ omega s) s| *
              |c₄ omega (q + s₄ omega s) s|)) := by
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
          |c₁ omega (p + s₁ omega s) s| *
            |c₂ omega (q + s₂ omega s) s| *
            |c₃ omega (p + q + s₃ omega s) s| *
            |c₄ omega (q + s₄ omega s) s|))) := by
          exact Probability.avg_le_avg homega

/--
Section 7 bound from a shifted additive-pair block: if `|E corr|` is at most the shifted block
mass and the terms `shiftedPairTerm13 c₁ c₃`, `shiftedPairTerm42 c₄ c₂` are bounded by `term1`,
`term2`, which satisfy the Lemma 7.2 and Lemma 7.3 bounds, then `|E corr|` is at most the
Theorem 2.15 bound.

This follows the paper's `(p, q, p+q, q)` reduction: Cauchy–Schwarz bounds the block mass by
`√term13 · √term42` (`avg_sum_avg_shifted_add_pair_abs_mul_le_sqrt_pair_terms`), and the Lemma
7.4 dimension identity turns the product of the two term bounds into the final bound
(`FourWiseScalar.sqrt_term_product_le_general_paper_finalBound`).
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_shiftedPairBlockReduction
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {s₁ s₂ s₃ s₄ : Omega → Freq → Pair}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hcorr :
      |Probability.avg corr| ≤
        Fourier.Section7.shiftedPairBlockMass c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄)
    (hterm1 : Fourier.Section7.shiftedPairTerm13 c₁ c₃ ≤ term1)
    (hterm2 : Fourier.Section7.shiftedPairTerm42 c₄ c₂ ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hpair :
      Fourier.Section7.shiftedPairBlockMass c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ ≤
        Real.sqrt (Fourier.Section7.shiftedPairTerm13 c₁ c₃) *
          Real.sqrt (Fourier.Section7.shiftedPairTerm42 c₄ c₂) := by
    exact avg_sum_avg_shifted_add_pair_abs_mul_le_sqrt_pair_terms
      c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄
  have hmono :
      Real.sqrt (Fourier.Section7.shiftedPairTerm13 c₁ c₃) *
          Real.sqrt (Fourier.Section7.shiftedPairTerm42 c₄ c₂) ≤
        Real.sqrt term1 * Real.sqrt term2 := by
    exact mul_le_mul (Real.sqrt_le_sqrt hterm1) (Real.sqrt_le_sqrt hterm2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfinal :
      Real.sqrt term1 * Real.sqrt term2 ≤
        FourWiseScalar.finalBound (7 * rankBound ^ 3)
          (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
            omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            psi7b)
          ell eta eps :=
    FourWiseScalar.sqrt_term_product_le_general_paper_finalBound
      heta heps hr13 hr24 hpsi hthird hsecond hir hterm1_bound hterm2_bound
  exact hcorr.trans (hpair.trans (hmono.trans hfinal))

/--
Section 7 bound from a weighted shifted additive-pair expression: the combination of
`Fourier.Section7.abs_avg_le_shiftedPairBlockMass_of_weightedBlock` and
`Fourier.Section7.abs_avg_le_general_paper_finalBound_of_shiftedPairBlockReduction`.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weightedShiftedPairBlock
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    {corr : Omega → ℝ} {c₁ c₂ c₃ c₄ : Omega → Pair → Freq → ℝ}
    {s₁ s₂ s₃ s₄ : Omega → Freq → Pair}
    {weight : Omega → Pair → Pair → Freq → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
        (c₁ omega (p + s₁ omega s) s *
            c₂ omega (q + s₂ omega s) s *
            c₃ omega (p + q + s₃ omega s) s *
            c₄ omega (q + s₄ omega s) s) *
          weight omega p q s)))
    (hweight : ∀ omega p q s, |weight omega p q s| ≤ 1)
    (hterm1 : Fourier.Section7.shiftedPairTerm13 c₁ c₃ ≤ term1)
    (hterm2 : Fourier.Section7.shiftedPairTerm42 c₄ c₂ ≤ term2)
    (hterm1_bound : term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hmass :
      |Probability.avg corr| ≤
        Fourier.Section7.shiftedPairBlockMass c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ :=
    Fourier.Section7.abs_avg_le_shiftedPairBlockMass_of_weightedBlock hcorr hweight
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_shiftedPairBlockReduction
    heta heps hr13 hr24 hpsi hthird hsecond hir hmass hterm1 hterm2 hterm1_bound
    hterm2_bound


end Grassmann.Pseudorandom
