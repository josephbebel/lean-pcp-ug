import Grassmann.Pseudorandom.Theorem215.WeightedHiddenBlock

/-!
# The final bound of Theorem 2.15 in the general case

The last step of the proof of Theorem 2.15 in Section 7 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): if the local correlation
is dominated by a sum of products of four square roots (or of four Fourier coefficients times
weights bounded by `1`), and the two Cauchy–Schwarz terms `Term₁`, `Term₂` satisfy the bounds
of Lemmas 7.2 and 7.3, then the four-wise correlation is at most `2^{7r³} η ε / 2^{dℓ}`. The
three forms differ in the shape of the domination hypothesis; a fourth derives the identity
`|Ψ₇ₐ| = |Δ₀'|` from two bases of the same space.

The second part contains the scalar lemmas used for the two terms: Parseval for the zoom-level
table (`‖f_{=i}‖₂² = ∑_T f̂(T)²`), and the Cauchy–Schwarz bound
`∑ |a b c d| ≤ √(∑ (a c)²) √(∑ (b d)²)` pairing the first factor with the third and the second
with the fourth.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
The final bound of Theorem 2.15 of TR18-006 in the general case of Section 7. Suppose that
`|corr g₀| ≤ ∑_t √A √B √C √D` for nonnegative `A, B, C, D`, that the averages of `∑_t A C` and
`∑_t D B` are at most `term1` and `term2`, and that these satisfy the bounds of Lemmas 7.2
and 7.3 (`termBound` with dimensions `termOneDim`, `termTwoDim`). Under the row-count identities
(`hr13`, `hr24`, `|Ψ₇ₐ| = |Δ₀'|`, and `M₂`, `M₃` having `i` rows) and `i ≤ rankBound`, the
average of `corr` has absolute value at most `2^{7 rankBound³} η ε / 2^{d ℓ}`, with `d` the
ambient dimension `ambientDim` of Lemma 7.1.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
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
  exact FourWiseScalar.abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound
    heta heps hr13 hr24 hpsi hthird hsecond hir hA hB hC hD hcorr hterm1 hterm2
    hterm1_bound hterm2_bound

/--
The bound of `abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound` when the local
correlation is a weighted sum `corr g₀ = ∑_t coeff g₀ t * weight g₀ t` with `|weight| ≤ 1` and
`|coeff g₀ t| ≤ √A √B √C √D`.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_sum
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {coeff weight A B C D : G → T → ℝ}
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
  have hcorr_sqrt :
      ∀ g0 : G,
        |corr g0| ≤ ∑ t : T,
          √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t) :=
    pointwise_abs_corr_le_sum_four_sqrt_of_weighted_sum corr coeff weight A B C D
      hcorr hweight hcoeff
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound
    heta heps hr13 hr24 hpsi hthird hsecond hir hA hB hC hD hcorr_sqrt hterm1 hterm2
    hterm1_bound hterm2_bound

/--
The bound of `abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound` when the local
correlation is a weighted sum of products of four Fourier coefficients,
`corr g₀ = ∑_t c₁ c₂ c₃ c₄ * weight` with `|weight| ≤ 1`, and the two terms are the averages of
`∑_t c₁² c₃²` and `∑_t c₄² c₂²`.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_coeff_product
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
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
    (hcorr : ∀ g0, corr g0 =
      ∑ t : T, (c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t) * weight g0 t)
    (hweight : ∀ g0 t, |weight g0 t| ≤ 1)
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₁ g0 t) ^ 2 * (c₃ g0 t) ^ 2) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, (c₄ g0 t) ^ 2 * (c₂ g0 t) ^ 2) ≤ term2)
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
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_sum
    (corr := corr)
    (coeff := fun g0 t => c₁ g0 t * c₂ g0 t * c₃ g0 t * c₄ g0 t)
    (weight := weight)
    (A := fun g0 t => (c₁ g0 t) ^ 2)
    (B := fun g0 t => (c₂ g0 t) ^ 2)
    (C := fun g0 t => (c₃ g0 t) ^ 2)
    (D := fun g0 t => (c₄ g0 t) ^ 2)
    heta heps hr13 hr24 hpsi hthird hsecond hir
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

/--
The bound of `abs_avg_le_general_paper_finalBound_of_weighted_coeff_product` in which the
identity `|Ψ₇ₐ| = |Δ₀'|` (`psi7a = d0Left`) is not assumed but derived from two bases, of sizes
`psi7a` and `d0Left`, of the range of one linear map `f`, as in the splitting of `A₇` in
Section 5.5.
-/
theorem
    Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_coeff_product_A7GraphSplit
    {K Z P : Type*} [DivisionRing K] [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P]
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {c₁ c₂ c₃ c₄ weight : G → T → ℝ}
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (f : Z →ₗ[K] P)
    (imageBasis : Module.Basis (Fin psi7a) K (LinearMap.range f))
    (pivotBasis : Module.Basis (Fin d0Left) K (LinearMap.range f))
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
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
  exact Fourier.Section7.abs_avg_le_general_paper_finalBound_of_weighted_coeff_product
    heta heps hr13 hr24
    (FinePartition.GraphSplits.a7GraphSplit_card_eq_of_imagePivotBases f imageBasis
      pivotBasis)
    hthird hsecond hir hcorr hweight hterm1 hterm2 hterm1_bound hterm2_bound

/-!
### Parseval and Cauchy–Schwarz for the two terms

Parseval rewrites the mean square of the zoom-level table (the paper's `‖f_{=i}‖₂²`) as the
Fourier mass `∑_T f̂(T)²`; the Cauchy–Schwarz lemmas bound an absolute four-factor sum by the
product of the first-third and second-fourth square masses.
-/

/--
Parseval for the zoom-level table of Theorem 2.13: its mean square over `HVertex (Fin idx) V`
equals the sum of the squares of its Fourier coefficients. This is `‖f_{=i}‖₂²` in Fourier form.
-/
theorem theorem213ZoomLevelTable_sq_avg_eq_sum_fourierCoeff_sq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1)) :
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) =
      ∑ T : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T) ^ 2 :=
  (sum_fourierCoeff_sq_eq_avg_sq B hB (theorem213ZoomLevelTable F idx)).symm

/--
Cauchy–Schwarz for an absolute four-factor sum: for real families `a, b, c, d` on a finite
type, `∑ |a b c d| ≤ √(∑ (a c)²) · √(∑ (b d)²)`, pairing the first factor with the third and the
second with the fourth as in equation (30).
-/
theorem sum_abs_four_factor_le_sqrt_pair_product
    {T : Type*} [Fintype T] (a b c d : T → ℝ) :
    (∑ t : T, |a t * b t * c t * d t|) ≤
      Real.sqrt (∑ t : T, (a t * c t) ^ 2) *
        Real.sqrt (∑ t : T, (b t * d t) ^ 2) := by
  have hregroup : ∀ t : T,
      |a t * b t * c t * d t| = |a t * c t| * |b t * d t| := by
    intro t
    rw [show a t * b t * c t * d t = (a t * c t) * (b t * d t) by ring, abs_mul]
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset T)
      (fun t => |a t * c t|) (fun t => |b t * d t|)
  have hsum_eq :
      (∑ t : T, |a t * b t * c t * d t|) =
        ∑ t : T, |a t * c t| * |b t * d t| := by
    apply Finset.sum_congr rfl
    intro t _
    exact hregroup t
  have hsq1 : ∀ t : T, |a t * c t| ^ 2 = (a t * c t) ^ 2 := fun t => sq_abs _
  have hsq2 : ∀ t : T, |b t * d t| ^ 2 = (b t * d t) ^ 2 := fun t => sq_abs _
  have hcs' :
      (∑ t : T, |a t * c t| * |b t * d t|) ^ 2 ≤
        (∑ t : T, (a t * c t) ^ 2) * ∑ t : T, (b t * d t) ^ 2 := by
    calc
      (∑ t : T, |a t * c t| * |b t * d t|) ^ 2
          ≤ (∑ t : T, |a t * c t| ^ 2) * ∑ t : T, |b t * d t| ^ 2 := hcs
      _ = (∑ t : T, (a t * c t) ^ 2) * ∑ t : T, (b t * d t) ^ 2 := by
            rw [Finset.sum_congr rfl (fun t _ => hsq1 t),
              Finset.sum_congr rfl (fun t _ => hsq2 t)]
  have hnonneg1 : 0 ≤ ∑ t : T, (a t * c t) ^ 2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  rw [hsum_eq, ← Real.sqrt_mul hnonneg1]
  exact Real.le_sqrt_of_sq_le hcs'

/--
The bound of `sum_abs_four_factor_le_sqrt_pair_product` for sums over a finset `S`:
`∑_{S} |a b c d| ≤ √(∑_{S} (a c)²) · √(∑_{S} (b d)²)`.
-/
theorem sum_abs_four_factor_le_sqrt_pair_product_finset
    {T : Type*} [Fintype T] [DecidableEq T] (S : Finset T) (a b c d : T → ℝ) :
    (∑ t ∈ S, |a t * b t * c t * d t|) ≤
      Real.sqrt (∑ t ∈ S, (a t * c t) ^ 2) *
        Real.sqrt (∑ t ∈ S, (b t * d t) ^ 2) := by
  have hker := sum_abs_four_factor_le_sqrt_pair_product (T := {t // t ∈ S})
    (fun t => a t) (fun t => b t) (fun t => c t) (fun t => d t)
  rw [← Finset.sum_attach S (fun t => |a t * b t * c t * d t|),
    ← Finset.sum_attach S (fun t => (a t * c t) ^ 2),
    ← Finset.sum_attach S (fun t => (b t * d t) ^ 2),
    Finset.attach_eq_univ]
  exact hker

/--
A constant factor `M` multiplying each summand of
`E_shared[∑_freq E_left[coeff²] * M]` factors out of the average and the sum. It is used with
`M` the mean square of the zoom-level table, `‖f_{=i}‖₂²`.
-/
theorem avg_sum_avg_sq_mul_const_eq_const_mul_avg_sum_avg_sq
    {Shared Freq Left : Type*}
    [Fintype Shared] [Fintype Freq] [Fintype Left]
    (coeff : Shared → Left → Freq → ℝ) (M : ℝ) :
    Probability.avg (fun shared : Shared =>
        ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff shared left freq) ^ 2) * M) =
      M * Probability.avg (fun shared : Shared =>
        ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff shared left freq) ^ 2)) := by
  rw [mul_comm M _]
  rw [show (fun shared : Shared =>
        ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff shared left freq) ^ 2) * M) =
      (fun shared : Shared =>
        (∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff shared left freq) ^ 2)) * M) from by
    funext shared
    rw [Finset.sum_mul]]
  rw [avg_mul_right]

/--
The identity of `avg_sum_avg_sq_mul_const_eq_const_mul_avg_sum_avg_sq` with `M` the mean square
of the zoom-level table, rewritten by Parseval
(`theorem213ZoomLevelTable_sq_avg_eq_sum_fourierCoeff_sq`) as the Fourier mass
`∑_T f̂(T)²`. This is the second-factor identity `E[∑ λ̂₃²] = ‖f_{=i}‖₂²` of Lemmas 7.2
and 7.3.
-/
theorem avg_sum_avg_sq_mul_zoomSqAvg_eq_fourierMass_mul_avg_sum_avg_sq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    {Shared Freq Left : Type*}
    [Fintype Shared] [Fintype Freq] [Fintype Left]
    (coeff : Shared → Left → Freq → ℝ) :
    Probability.avg (fun shared : Shared =>
        ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff shared left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)) =
      (∑ T : Fin idx.1 → V,
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T) ^ 2) *
        Probability.avg (fun shared : Shared =>
          ∑ freq : Freq,
            Probability.avg (fun left : Left => (coeff shared left freq) ^ 2)) := by
  rw [avg_sum_avg_sq_mul_const_eq_const_mul_avg_sum_avg_sq,
    theorem213ZoomLevelTable_sq_avg_eq_sum_fourierCoeff_sq B hB F idx]


end Grassmann.Pseudorandom
