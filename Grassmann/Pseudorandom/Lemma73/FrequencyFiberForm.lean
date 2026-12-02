import Grassmann.Pseudorandom.Lemma72.ZoomSquareSpecialized

/-!
# Lemmas 7.2 and 7.3 with the `d * l` denominator, and hidden-variable blocks

For Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC
TR18-006): Lemma 7.3 in frequency-fiber form, and Lemmas 7.2 and 7.3 in shared-product form, with
the squared zoom-level table of Theorem 2.13 as right factor and the Lemma 3.20 bound taken with
denominator `d₁ * l` or `d₂ * l` (`termOneDim … * l`, `termTwoDim … * l`) rather than the prefix
denominator. The second part defines the hidden-variable block masses of Section 7 (a variable
block occurring only in the second and fourth coefficient factors) and proves the Cauchy–Schwarz
bound over such a block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
Lemma 7.3 of Khot–Minzer–Safra in frequency-fiber form, with the Theorem 2.13 zoom-level square as
right factor and the Lemma 3.20 bound taken with denominator `termTwoDim … * l`. If the maximum
over fibers `(omega, freq)` of `|Freq|` times the left average of `coeff omega left freq ^ 2` is at
most that bound, then the average over `omega` of
`∑ freq, avg_left (coeff omega left freq)² * avg_z (theorem213ZoomLevelTable F idx z)²` is at most
`FourWiseScalar.termBound (7 * idx.1 ^ 3) (termTwoDim …) idx.1 l eta eps`.
-/
theorem Fourier.Section7.termTwoBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hbase :
      ((Finset.univ : Finset (Omega × Freq)).image
          (fun shared => Probability.avg (fun left : Left =>
            (Fintype.card Freq : ℝ) * (coeff shared.1 left shared.2) ^ 2))).max'
        (by
          obtain ⟨omega⟩ := ‹Nonempty Omega›
          obtain ⟨freq⟩ := ‹Nonempty Freq›
          exact ⟨Probability.avg (fun left : Left =>
            (Fintype.card Freq : ℝ) * (coeff omega left freq) ^ 2), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
          Probability.avg (fun z : HVertex (Fin idx.1) V =>
            (theorem213ZoomLevelTable F idx z) ^ 2)) ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        idx.1 l eta eps := by
  let lam : Left → Omega × Freq → ℝ :=
    fun left shared => (Fintype.card Freq : ℝ) * (coeff shared.1 left shared.2) ^ 2
  have hlam_nonneg : ∀ left shared, 0 ≤ lam left shared := by
    intro left shared
    dsimp [lam]
    positivity
  have hterm :
      Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)) ≤
        Probability.avg (fun x : (Omega × Freq) × Left × HVertex (Fin idx.1) V =>
          lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2) := by
    apply le_of_eq
    simpa [lam] using
      Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft
        (Omega := Omega) (Freq := Freq) (Left := Left)
        (Right := HVertex (Fin idx.1) V)
        (lam := fun omega left freq => (coeff omega left freq) ^ 2)
        (psi := fun _ z _ => (theorem213ZoomLevelTable F idx z) ^ 2)
  let psi : Omega × Freq → HVertex (Fin idx.1) V → ℝ :=
    fun _ z => (theorem213ZoomLevelTable F idx z) ^ 2
  have hpsi_nonneg : ∀ shared z, 0 ≤ psi shared z := by
    intro shared z
    exact sq_nonneg _
  have hpsi_avg :
      Probability.avg (fun x : (Omega × Freq) × HVertex (Fin idx.1) V => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
    simpa [psi] using
      le_of_eq (avg_product_left_const
        (A := Omega × Freq) (B := HVertex (Fin idx.1) V)
        (f := fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2))
  exact Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (eta := eta) (eps := eps)
    (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)
    (sigma1 := sigma1) (sigma3 := sigma3) (phi5 := phi5)
    (psi7a := psi7a) (sigma2 := sigma2) (sigma4 := sigma4)
    (phi6 := phi6) (delta1 := delta1)
    heps hFourierEta hlam_nonneg hpsi_nonneg (by simpa [psi] using hterm)
    (by simpa [lam] using hbase) hpsi_avg

/--
Lemma 7.2 of Khot–Minzer–Safra in shared-product form, with the Theorem 2.13 zoom-level square as
right factor and the Lemma 3.20 bound taken with denominator `termOneDim … * l`. If `lam ≥ 0`,
`term1` is at most the average of `lam left shared * (theorem213ZoomLevelTable F idx z)²`, and the
maximum over `shared` of the left average of `lam` is at most that bound, then
`term1 ≤ FourWiseScalar.termBound (7 * idx.1 ^ 3) (termOneDim …) idx.1 l eta eps`.
-/
theorem Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term1 eta eps : ℝ}
    {r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
        lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        idx.1 l eta eps := by
  let psi : Shared → HVertex (Fin idx.1) V → ℝ :=
    fun _ z => (theorem213ZoomLevelTable F idx z) ^ 2
  have hpsi_nonneg : ∀ s0 z, 0 ≤ psi s0 z := by
    intro s0 z
    exact sq_nonneg _
  have hpsi_avg :
      Probability.avg (fun x : Shared × HVertex (Fin idx.1) V => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
    simpa [psi] using
      le_of_eq (avg_product_left_const
        (A := Shared) (B := HVertex (Fin idx.1) V)
        (f := fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2))
  exact Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term1 := term1) (eta := eta) (eps := eps)
    (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (v := v) (gammaBar := gammaBar) (sigma1 := sigma1)
    (sigma2 := sigma2) (d0Right := d0Right) (psi7a := psi7a)
    (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
Lemma 7.3 of Khot–Minzer–Safra in shared-product form, with the Theorem 2.13 zoom-level square as
right factor and the Lemma 3.20 bound taken with denominator `termTwoDim … * l`; the `(4,2)`
analogue of `Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213_rightZoomSq`.
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term2 eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm : term2 ≤
      Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
        lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        idx.1 l eta eps := by
  let psi : Shared → HVertex (Fin idx.1) V → ℝ :=
    fun _ z => (theorem213ZoomLevelTable F idx z) ^ 2
  have hpsi_nonneg : ∀ s0 z, 0 ≤ psi s0 z := by
    intro s0 z
    exact sq_nonneg _
  have hpsi_avg :
      Probability.avg (fun x : Shared × HVertex (Fin idx.1) V => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
    simpa [psi] using
      le_of_eq (avg_product_left_const
        (A := Shared) (B := HVertex (Fin idx.1) V)
        (f := fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2))
  exact Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term2 := term2) (eta := eta) (eps := eps)
    (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)
    (sigma1 := sigma1) (sigma3 := sigma3) (phi5 := phi5)
    (psi7a := psi7a) (sigma2 := sigma2) (sigma4 := sigma4)
    (phi6 := phi6) (delta1 := delta1)
    heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
The hidden-variable block mass of Section 7, for a variable block `Hidden` occurring only in the
second and fourth coefficient factors: the average over `omega` of
`∑ s, avg_h |left omega s| * |f omega h s| * |right omega s| * |g omega h s|`.
-/
def Fourier.Section7.hiddenBlockMass
    {Omega Hidden Freq : Type*} [Fintype Omega] [Fintype Hidden] [Fintype Freq]
    (left right : Omega → Freq → ℝ)
    (f g : Omega → Hidden → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun h : Hidden =>
      |left omega s| * |f omega h s| * |right omega s| * |g omega h s|))

/-- Section 7 hidden-variable block masses are nonnegative. -/
theorem Fourier.Section7.hiddenBlockMass_nonneg
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden]
    [Fintype Freq]
    (left right : Omega → Freq → ℝ)
    (f g : Omega → Hidden → Freq → ℝ) :
    0 ≤ Fourier.Section7.hiddenBlockMass left right f g := by
  unfold Fourier.Section7.hiddenBlockMass
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  apply Probability.avg_nonneg
  intro h
  positivity

/-- The first/third term of a Section 7 hidden-variable block:
the average over `omega` of `∑ s, left omega s ^ 2 * right omega s ^ 2`. -/
def Fourier.Section7.hiddenTerm13
    {Omega Freq : Type*} [Fintype Omega] [Fintype Freq]
    (left right : Omega → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq, left omega s ^ 2 * right omega s ^ 2)

/-- Section 7 hidden-variable first/third terms are nonnegative. -/
theorem Fourier.Section7.hiddenTerm13_nonneg
    {Omega Freq : Type*} [Fintype Omega] [Nonempty Omega] [Fintype Freq]
    (left right : Omega → Freq → ℝ) :
    0 ≤ Fourier.Section7.hiddenTerm13 left right := by
  unfold Fourier.Section7.hiddenTerm13
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/--
The first/third hidden-variable term as a product average: the frequency sum is absorbed into the
average over `Omega × Freq` by scaling the first square factor by `|Freq|`.

This is the one-fiber analogue of the Lemma A.5 shared-product normalizations.
-/
theorem Fourier.Section7.hiddenTerm13_eq_product_avg_scaledLeft
    {Omega Freq : Type*} [Fintype Omega] [Nonempty Omega]
    [Fintype Freq] [Nonempty Freq]
    (left right : Omega → Freq → ℝ) :
    Fourier.Section7.hiddenTerm13 left right =
      Probability.avg (fun x : Omega × Freq =>
        ((Fintype.card Freq : ℝ) * (left x.1 x.2) ^ 2) *
          (right x.1 x.2) ^ 2) := by
  calc
    Fourier.Section7.hiddenTerm13 left right
        = Probability.avg (fun omega : Omega => ∑ freq : Freq,
            (left omega freq) ^ 2 * (right omega freq) ^ 2) := rfl
    _ = Probability.avg (fun x : Omega × Freq =>
          (Fintype.card Freq : ℝ) *
            ((left x.1 x.2) ^ 2 * (right x.1 x.2) ^ 2)) := by
          exact Appendix.avg_sum_eq_product_avg_scaled
            (Omega := Omega) (Freq := Freq)
            (f := fun omega freq => (left omega freq) ^ 2 * (right omega freq) ^ 2)
    _ = Probability.avg (fun x : Omega × Freq =>
          ((Fintype.card Freq : ℝ) * (left x.1 x.2) ^ 2) *
            (right x.1 x.2) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro x
          ring

/-- The fourth/second term of a Section 7 hidden-variable block: the average over `omega` of
`∑ s, avg_h (g omega h s)² * avg_h (f omega h s)²`. -/
def Fourier.Section7.hiddenTerm42
    {Omega Hidden Freq : Type*} [Fintype Omega] [Fintype Hidden] [Fintype Freq]
    (g f : Omega → Hidden → Freq → ℝ) : ℝ :=
  Probability.avg (fun omega : Omega => ∑ s : Freq,
    Probability.avg (fun h : Hidden => g omega h s ^ 2) *
      Probability.avg (fun h : Hidden => f omega h s ^ 2))

/-- Section 7 hidden-variable fourth/second terms are nonnegative. -/
theorem Fourier.Section7.hiddenTerm42_nonneg
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden]
    [Fintype Freq]
    (g f : Omega → Hidden → Freq → ℝ) :
    0 ≤ Fourier.Section7.hiddenTerm42 g f := by
  unfold Fourier.Section7.hiddenTerm42
  apply Probability.avg_nonneg
  intro omega
  apply Finset.sum_nonneg
  intro s hs
  apply mul_nonneg
  · apply Probability.avg_nonneg
    intro h
    exact sq_nonneg _
  · apply Probability.avg_nonneg
    intro h
    exact sq_nonneg _

/--
Shared-product form of the Section 7 hidden-variable fourth/second term.

The paper writes this term as an average over `omega` of a frequency sum of two independent
hidden-fiber averages. Absorbing the frequency into the shared coordinate scales one fiber by
`|Freq|`, as in Lemma A.5.
-/
theorem Fourier.Section7.hiddenTerm42_eq_sharedProduct_avg_scaledLeft
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden]
    [Fintype Freq] [Nonempty Freq]
    (g f : Omega → Hidden → Freq → ℝ) :
    Fourier.Section7.hiddenTerm42 g f =
      Probability.avg (fun x : (Omega × Freq) × Hidden × Hidden =>
        ((Fintype.card Freq : ℝ) * (g x.1.1 x.2.1 x.1.2) ^ 2) *
          (f x.1.1 x.2.2 x.1.2) ^ 2) := by
  simpa [Fourier.Section7.hiddenTerm42] using
    Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft
      (Omega := Omega) (Freq := Freq) (Left := Hidden) (Right := Hidden)
      (lam := fun omega h freq => (g omega h freq) ^ 2)
      (psi := fun omega h freq => (f omega h freq) ^ 2)

/--
If `corr omega` is the frequency sum of the hidden average of `left * f * right * gFun` times a
weight with `|weight| ≤ 1` (such as the collapsed characters), then
`|avg corr| ≤ hiddenBlockMass left right f gFun`. This prepares the Section 7 Cauchy–Schwarz
bound over the hidden block.
-/
theorem Fourier.Section7.abs_avg_le_hiddenBlockMass_of_weightedBlock
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden] [Fintype Freq]
    {corr : Omega → ℝ} {left right : Omega → Freq → ℝ}
    {f gFun : Omega → Hidden → Freq → ℝ}
    {weight : Omega → Hidden → Freq → ℝ}
    (hcorr : ∀ omega, corr omega =
      ∑ s : Freq, Probability.avg (fun h : Hidden =>
        (left omega s * f omega h s * right omega s * gFun omega h s) *
          weight omega h s))
    (hweight : ∀ omega h s, |weight omega h s| ≤ 1) :
    |Probability.avg corr| ≤ Fourier.Section7.hiddenBlockMass left right f gFun := by
  have hpoint : ∀ omega h s,
      |(left omega s * f omega h s * right omega s * gFun omega h s) *
          weight omega h s| ≤
        |left omega s| * |f omega h s| * |right omega s| * |gFun omega h s| := by
    intro omega h s
    calc
      |(left omega s * f omega h s * right omega s * gFun omega h s) *
          weight omega h s| =
          |left omega s * f omega h s * right omega s * gFun omega h s| *
            |weight omega h s| := by
            rw [abs_mul]
      _ ≤ |left omega s * f omega h s * right omega s * gFun omega h s| * 1 := by
            exact mul_le_mul_of_nonneg_left (hweight omega h s) (abs_nonneg _)
      _ = |left omega s| * |f omega h s| * |right omega s| * |gFun omega h s| := by
            rw [abs_mul, abs_mul, abs_mul]
            ring
  have homega : ∀ omega,
      |corr omega| ≤ ∑ s : Freq, Probability.avg (fun h : Hidden =>
        |left omega s| * |f omega h s| * |right omega s| * |gFun omega h s|) := by
    intro omega
    calc
      |corr omega| =
          |∑ s : Freq, Probability.avg (fun h : Hidden =>
            (left omega s * f omega h s * right omega s * gFun omega h s) *
              weight omega h s)| := by
            rw [hcorr omega]
      _ ≤ ∑ s : Freq, |Probability.avg (fun h : Hidden =>
            (left omega s * f omega h s * right omega s * gFun omega h s) *
              weight omega h s)| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Freq, Probability.avg (fun h : Hidden =>
            |(left omega s * f omega h s * right omega s * gFun omega h s) *
              weight omega h s|) := by
            apply Finset.sum_le_sum
            intro s hs
            exact Probability.abs_avg_le_avg_abs _
      _ ≤ ∑ s : Freq, Probability.avg (fun h : Hidden =>
            |left omega s| * |f omega h s| * |right omega s| *
              |gFun omega h s|) := by
            apply Finset.sum_le_sum
            intro s hs
            apply Probability.avg_le_avg
            intro h
            exact hpoint omega h s
  calc
    |Probability.avg corr| ≤ Probability.avg (fun omega : Omega => |corr omega|) :=
      Probability.abs_avg_le_avg_abs corr
    _ ≤ Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun h : Hidden =>
          |left omega s| * |f omega h s| * |right omega s| * |gFun omega h s|)) := by
          exact Probability.avg_le_avg homega

/--
The Section 7 bound of Khot–Minzer–Safra from a hidden-variable block. Assume
`|avg corr| ≤ hiddenBlockMass left right f gFun`, `hiddenTerm13 left right ≤ term1`,
`hiddenTerm42 gFun f ≤ term2`, that `term1` and `term2` satisfy the Term1 and Term2 bounds
`FourWiseScalar.termBound`, and the row-count identities `hr13`, `hr24`, `hpsi`, `hthird`,
`hsecond`, `i ≤ rankBound`. Then `|avg corr|` is at most
`FourWiseScalar.finalBound (7 * rankBound ^ 3) (ambientDim …) ell eta eps`.

The proof is Cauchy–Schwarz over the hidden block, which appears only in the second and fourth
factors, followed by `FourWiseScalar.sqrt_term_product_le_general_paper_finalBound`.
-/
theorem Fourier.Section7.abs_avg_le_general_paper_finalBound_of_hiddenBlockReduction
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden] [Fintype Freq]
    {corr : Omega → ℝ} {left right : Omega → Freq → ℝ}
    {f gFun : Omega → Hidden → Freq → ℝ}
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
      |Probability.avg corr| ≤ Fourier.Section7.hiddenBlockMass left right f gFun)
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
  have hhidden :
      Fourier.Section7.hiddenBlockMass left right f gFun ≤
        Real.sqrt (Fourier.Section7.hiddenTerm13 left right) *
          Real.sqrt (Fourier.Section7.hiddenTerm42 gFun f) := by
    exact avg_sum_avg_const_abs_mul_abs_mul_le_sqrt_pair_terms left right f gFun
  have hmono :
      Real.sqrt (Fourier.Section7.hiddenTerm13 left right) *
          Real.sqrt (Fourier.Section7.hiddenTerm42 gFun f) ≤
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
  exact hcorr.trans (hhidden.trans (hmono.trans hfinal))


end Grassmann.Pseudorandom
