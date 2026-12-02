import Grassmann.Pseudorandom.Paper.Section4
import Grassmann.Pseudorandom.FourWise.Endpoints

/-!
# Section 6 bounds for the zoom-level table of Theorem 2.13

This file specializes the Section 6 bounds of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), from `Grassmann.Pseudorandom.FourWise.Endpoints`
to the case where the second Cauchy–Schwarz factor is the zoom-level table
`theorem213ZoomLevelTable F idx` of Theorem 2.13. Lemma 4.3
(`Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div`) bounds its `L²`
mass by `2^{i²} η / 2^{il}` when the level-`i` Fourier mass of `F` is at most `η`, so the
separate `L²` hypothesis disappears. The results bound Terms 1 and 2 and then give the final
weighted-coefficient bound; the remaining hypotheses are the coefficient-product bounds, the two
shared-product reductions identifying the Section 6 terms, and their Lemma 3.20 fiber bounds.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
The Term 1 bound of Section 6 with the second factor bounded by the zoom-level table of
Theorem 2.13. If the level-`idx` Fourier mass of the basis-invariant `F` is at most `η`, and the
right marginal `E psi` is at most `E[(theorem213ZoomLevelTable F idx)²]`, then
`Fourier.Section6.termOneBound_of_sharedProductReduction` applies with `ℓ = l`, the `L²` factor
being bounded by Lemma 4.3.
-/
theorem Fourier.Section6ZoomTable.termOneBound_of_sharedProductReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 eta eps : ℝ}
    {v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s, 0 ≤ lam l0 s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l0 : Left => lam l0 s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
            sigma1 sigma2 d0 phi5 * l) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
        idx.1 l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hl2 :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) ≤
        ((2 : ℝ) ^ (idx.1 ^ 2) * eta) / (2 : ℝ) ^ (idx.1 * l) := by
    have hraw :=
      Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
        B hB hBasis idx hFourierEta
    simpa [pow_two] using hraw
  exact Fourier.Section6.termOneBound_of_sharedProductReduction
    (lam := lam) (psi := psi)
    (term1 := term1)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (i := idx.1) (ell := l)
    (v := v) (d1Block := d1Block) (d2Block := d2Block)
    (gammaBar := gammaBar) (phi6 := phi6) (r13 := r13)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0 := d0) (phi5 := phi5)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 1 bound of `termOneBound_of_sharedProductReduction_theorem213`, with the Lemma 3.20
bound in its prefix-denominator form.
-/
theorem Fourier.Section6ZoomTable.termOneBound_of_sharedProductPrefixReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 eta eps : ℝ}
    {s n v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
    (hi : idx.1 = s +
      ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
        ((sigma1 + sigma2 + d0) + phi5)))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hpsi_nonneg : ∀ s0 r, 0 ≤ psi s0 r)
    (hterm : term1 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s +
            ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
              ((sigma1 + sigma2 + d0) + phi5)))
          (lemma320PrefixDenom s
            (v + d1Block + d2Block + gammaBar + phi6 + r13)
            (sigma1 + sigma2 + d0) phi5 n) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
        idx.1 l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hl2 :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) ≤
        ((2 : ℝ) ^ (idx.1 ^ 2) * eta) / (2 : ℝ) ^ (idx.1 * l) := by
    have hraw :=
      Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
        B hB hBasis idx hFourierEta
    simpa [pow_two] using hraw
  exact Fourier.Section6.termOneBound_of_sharedProductPrefixReduction
    (lam := lam) (psi := psi)
    (term1 := term1)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (s := s) (n := n) (i := idx.1) (ell := l)
    (v := v) (d1Block := d1Block) (d2Block := d2Block)
    (gammaBar := gammaBar) (phi6 := phi6) (r13 := r13)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0 := d0) (phi5 := phi5)
    hi hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 2 bound of Section 6 with the second factor bounded by the zoom-level table of
Theorem 2.13 via Lemma 4.3, using the denominator `d₂ l`.
-/
theorem Fourier.Section6ZoomTable.termTwoBound_of_sharedProductReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 eta eps : ℝ}
    {sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5 sigma2 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s, 0 ≤ lam l0 s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term2 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l0 : Left => lam l0 s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s), by simp⟩) ≤
        lemma320FinalBound idx.1
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2 * l) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        idx.1 l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hl2 :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) ≤
        ((2 : ℝ) ^ (idx.1 ^ 2) * eta) / (2 : ℝ) ^ (idx.1 * l) := by
    have hraw :=
      Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
        B hB hBasis idx hFourierEta
    simpa [pow_two] using hraw
  exact Fourier.Section6.termTwoBound_of_sharedProductReduction
    (lam := lam) (psi := psi)
    (term2 := term2)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (i := idx.1) (ell := l)
    (sigma4 := sigma4) (phi6 := phi6) (psi7 := psi7)
    (d1Block := d1Block) (d2Block := d2Block) (r24 := r24)
    (gamma := gamma) (sigma1 := sigma1) (sigma3 := sigma3)
    (phi5 := phi5) (sigma2 := sigma2)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 2 bound of `termTwoBound_of_sharedProductReduction_theorem213`, with the Lemma 3.20
bound in its prefix-denominator form.
-/
theorem Fourier.Section6ZoomTable.termTwoBound_of_sharedProductPrefixReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 eta eps : ℝ}
    {s n sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5
      sigma2 : ℕ}
    (hi : idx.1 = s +
      ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
        ((sigma1 + sigma3 + phi5) + sigma2)))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hpsi_nonneg : ∀ s0 r, 0 ≤ psi s0 r)
    (hterm : term2 ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (s +
            ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
              ((sigma1 + sigma3 + phi5) + sigma2)))
          (lemma320PrefixDenom s
            (sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
            (sigma1 + sigma3 + phi5) sigma2 n) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        idx.1 l eta eps := by
  have heta : 0 ≤ eta := by
    have hmass_nonneg :
        0 ≤ Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) := by
      apply Probability.avg_nonneg
      intro x
      exact sq_nonneg _
    exact hmass_nonneg.trans hFourierEta
  have hl2 :
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) ≤
        ((2 : ℝ) ^ (idx.1 ^ 2) * eta) / (2 : ℝ) ^ (idx.1 * l) := by
    have hraw :=
      Paper.Section4.lemma43_theorem213ZoomLevelTable_sq_avg_le_pow_mul_eta_div
        B hB hBasis idx hFourierEta
    simpa [pow_two] using hraw
  exact Fourier.Section6.termTwoBound_of_sharedProductPrefixReduction
    (lam := lam) (psi := psi)
    (term2 := term2)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (s := s) (n := n) (i := idx.1) (ell := l)
    (sigma4 := sigma4) (phi6 := phi6) (psi7 := psi7)
    (d1Block := d1Block) (d2Block := d2Block) (r24 := r24)
    (gamma := gamma) (sigma1 := sigma1) (sigma3 := sigma3)
    (phi5 := phi5) (sigma2 := sigma2)
    hi hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
The Term 1 bound of Section 6 when the right factor of the shared product is the square of the
zoom-level table itself: `term1 ≤ E lam(l, s) · (theorem213ZoomLevelTable F idx z)²`, with the
Lemma 3.20 bound at denominator `d₁ l`.
-/
theorem Fourier.Section6ZoomTable.termOneBound_of_sharedProductReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term1 eta eps : ℝ}
    {v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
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
          (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
            sigma1 sigma2 d0 phi5 * l) eps) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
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
  exact Fourier.Section6ZoomTable.termOneBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term1 := term1) (eta := eta) (eps := eps)
    (v := v) (d1Block := d1Block) (d2Block := d2Block)
    (gammaBar := gammaBar) (phi6 := phi6) (r13 := r13)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0 := d0) (phi5 := phi5)
    heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
The Term 1 bound of `termOneBound_of_sharedProductReduction_theorem213_rightZoomSq`, with the
Lemma 3.20 bound in its prefix-denominator form.
-/
theorem Fourier.Section6ZoomTable.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term1 eta eps : ℝ}
    {s n v d1Block d2Block gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ}
    (hi : idx.1 = s +
      ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
        ((sigma1 + sigma2 + d0) + phi5)))
    (hell : l = idx.1 + n)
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
        lemma320FinalBound
          (s +
            ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
              ((sigma1 + sigma2 + d0) + phi5)))
          (lemma320PrefixDenom s
            (v + d1Block + d2Block + gammaBar + phi6 + r13)
            (sigma1 + sigma2 + d0) phi5 n) eps) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
          sigma1 sigma2 d0 phi5)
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
  exact Fourier.Section6ZoomTable.termOneBound_of_sharedProductPrefixReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term1 := term1) (eta := eta) (eps := eps)
    (s := s) (n := n) (v := v) (d1Block := d1Block) (d2Block := d2Block)
    (gammaBar := gammaBar) (phi6 := phi6) (r13 := r13)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0 := d0) (phi5 := phi5)
    hi hell heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
The Term 2 bound of Section 6 when the right factor of the shared product is the square of the
zoom-level table, with the Lemma 3.20 bound at denominator `d₂ l`.
-/
theorem Fourier.Section6ZoomTable.termTwoBound_of_sharedProductReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term2 eta eps : ℝ}
    {sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5 sigma2 : ℕ}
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
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2 * l) eps) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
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
  exact Fourier.Section6ZoomTable.termTwoBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term2 := term2) (eta := eta) (eps := eps)
    (sigma4 := sigma4) (phi6 := phi6) (psi7 := psi7)
    (d1Block := d1Block) (d2Block := d2Block) (r24 := r24)
    (gamma := gamma) (sigma1 := sigma1) (sigma3 := sigma3)
    (phi5 := phi5) (sigma2 := sigma2)
    heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
The Term 2 bound of `termTwoBound_of_sharedProductReduction_theorem213_rightZoomSq`, with the
Lemma 3.20 bound in its prefix-denominator form.
-/
theorem Fourier.Section6ZoomTable.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
    {term2 eta eps : ℝ}
    {s n sigma4 phi6 psi7 d1Block d2Block r24 gamma sigma1 sigma3 phi5
      sigma2 : ℕ}
    (hi : idx.1 = s +
      ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
        ((sigma1 + sigma3 + phi5) + sigma2)))
    (hell : l = idx.1 + n)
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
        lemma320FinalBound
          (s +
            ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
              ((sigma1 + sigma3 + phi5) + sigma2)))
          (lemma320PrefixDenom s
            (sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
            (sigma1 + sigma3 + phi5) sigma2 n) eps) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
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
  exact Fourier.Section6ZoomTable.termTwoBound_of_sharedProductPrefixReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term2 := term2) (eta := eta) (eps := eps)
    (s := s) (n := n) (sigma4 := sigma4) (phi6 := phi6) (psi7 := psi7)
    (d1Block := d1Block) (d2Block := d2Block) (r24 := r24)
    (gamma := gamma) (sigma1 := sigma1) (sigma3 := sigma3)
    (phi5 := phi5) (sigma2 := sigma2)
    hi hell heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
The final weighted-coefficient bound of Section 6 for the zoom-level table of Theorem 2.13. The
local correlation is `∑_t c₁ c₂ c₃ c₄ · weight` with `|weight| ≤ 1`; `E ∑ c₁² c₃² ≤ term1` and
`E ∑ c₄² c₂² ≤ term2`; each term is bounded by a shared product whose right marginal is at most
the `L²` mass of the zoom-level table, with prefix-form Lemma 3.20 fiber bounds; and the
level-`idx` Fourier mass of `F` is at most `η`. Then `|E corr|` is at most
`finalBound (7 rankBound³)` at the ambient dimension, with `ℓ = l`.
-/
theorem Fourier.Section6ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds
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
    {rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 s1 n1 s2 n2 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        idx.1)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
        ((sigma1 + sigma2 + d0) + phi5)))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
        ((sigma1 + sigma3 + phi5) + sigma2)))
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
            ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
              ((sigma1 + sigma2 + d0) + phi5)))
          (lemma320PrefixDenom s1
            (v + d1Block + d2Block + gammaBar + phi6 + r13)
            (sigma1 + sigma2 + d0) phi5 n1) eps)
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
            ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
              ((sigma1 + sigma3 + phi5) + sigma2)))
          (lemma320PrefixDenom s2
            (sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
            (sigma1 + sigma3 + phi5) sigma2 n2) eps)
    (hpsi2_avg :
      Probability.avg (fun x : Shared2 × Right2 => psi2 x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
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
          (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
            sigma1 sigma2 d0 phi5)
          idx.1 l eta eps := by
    exact Fourier.Section6ZoomTable.termOneBound_of_sharedProductPrefixReduction_theorem213
      (B := B) (F := F) hB hBasis idx lam1 psi1 hi1 hell1 heps hFourierEta
      hlam1_nonneg hpsi1_nonneg hterm1_shared hbase1 hpsi1_avg
  have hterm2_bound :
      term2 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2)
          idx.1 l eta eps := by
    exact Fourier.Section6ZoomTable.termTwoBound_of_sharedProductPrefixReduction_theorem213
      (B := B) (F := F) hB hBasis idx lam2 psi2 hi2 hell2 heps hFourierEta
      hlam2_nonneg hpsi2_nonneg hterm2_shared hbase2 hpsi2_avg
  exact Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weighted_coeff_product
    (i := idx.1) (ell := l) heta heps hr13 hr24 hthird hsecond hir hcorr hweight
    hcoeffTerm1 hcoeffTerm2 hterm1_bound hterm2_bound

/--
The form of `weightedCoeffProduct_theorem213_prefixTermBounds` in which the right factors of both
shared products are the square of the zoom-level table. The remaining hypotheses on the terms are
the two left-block shared-product reductions and their prefix-form Lemma 3.20 fiber bounds.
-/
theorem Fourier.Section6ZoomTable.weightedCoeffProduct_theorem213_prefixTermBounds_rightZoomSq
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
    {rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 s1 n1 s2 n2 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        idx.1)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        idx.1)
    (hir : idx.1 ≤ rankBound)
    (hi1 : idx.1 = s1 +
      ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
        ((sigma1 + sigma2 + d0) + phi5)))
    (hell1 : l = idx.1 + n1)
    (hi2 : idx.1 = s2 +
      ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
        ((sigma1 + sigma3 + phi5) + sigma2)))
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
            ((v + d1Block + d2Block + gammaBar + phi6 + r13) +
              ((sigma1 + sigma2 + d0) + phi5)))
          (lemma320PrefixDenom s1
            (v + d1Block + d2Block + gammaBar + phi6 + r13)
            (sigma1 + sigma2 + d0) phi5 n1) eps)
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
            ((sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma) +
              ((sigma1 + sigma3 + phi5) + sigma2)))
          (lemma320PrefixDenom s2
            (sigma4 + phi6 + psi7 + d1Block + d2Block + r24 + gamma)
            (sigma1 + sigma3 + phi5) sigma2 n2) eps) :
    |Probability.avg corr| ≤
      FourWiseScalar.finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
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
          (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13
            sigma1 sigma2 d0 phi5)
          idx.1 l eta eps := by
    exact Fourier.Section6ZoomTable.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx lam1 hi1 hell1 heps hFourierEta
      hlam1_nonneg hterm1_shared hbase1
  have hterm2_bound :
      term2 ≤
        FourWiseScalar.termBound (7 * idx.1 ^ 3)
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2)
          idx.1 l eta eps := by
    exact Fourier.Section6ZoomTable.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx lam2 hi2 hell2 heps hFourierEta
      hlam2_nonneg hterm2_shared hbase2
  exact Fourier.Section6.abs_avg_le_simplified_paper_finalBound_of_weighted_coeff_product
    (i := idx.1) (ell := l) heta heps hr13 hr24 hthird hsecond hir hcorr hweight
    hcoeffTerm1 hcoeffTerm2 hterm1_bound hterm2_bound

end Grassmann.Pseudorandom
