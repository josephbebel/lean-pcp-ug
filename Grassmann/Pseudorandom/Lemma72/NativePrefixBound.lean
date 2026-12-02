import Grassmann.Pseudorandom.Section7.Lemma71

/-!
# Lemmas 7.2 and 7.3 from the prefix form of the Lemma 3.20 bound

The analytic last step of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). Suppose a term (`term1` or
`term2`) is bounded by a shared-product average `E[lam · psi]`, every fiber average of `lam` is
bounded by the Lemma 3.20 bound `lemma320FinalBound`, and the mass of `psi` is at most
`2^{i²} η / 2^{iℓ}`. Then the term is at most `FourWiseScalar.termBound (7 i³) d i ℓ η ε` with
`d = d₁` (`termOneDim`) or `d = d₂` (`termTwoDim`). In the prefix versions the Lemma 3.20 bound
is stated with the denominator `lemma320PrefixDenom`, and the paper's decomposition of `d₁`
(resp. `d₂`) as `t + 2p + q` converts it to the dimension `d`. The `_theorem213` versions take
the second factor to be the Theorem 2.13 zoom-level table and derive the mass bound from Lemma 4.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
Lemma 7.2, final step, with the Lemma 3.20 bound in prefix form: if `term1 ≤ E[lam · psi]`
(`hterm`), the maximal fiber average of `lam` is at most
`lemma320FinalBound i (lemma320PrefixDenom s t p q n) ε` (`hbase`), the `psi` mass is at most
`l2Mass ≤ 2^{i²} η / 2^{iℓ}`, and `i`, `ℓ` decompose as in `hi`, `hell`, then
`term1 ≤ termBound (7 i³) d₁ i ℓ η ε`. The proof uses the decomposition
`d₁ = t + 2p + q` (`termOneDim_eq_lemma320_parts`).
-/
theorem Fourier.Section7.termOneBound_of_sharedProductPrefixReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 l2Mass eta eps : ℝ}
    {s n i ell r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (hi : i = s +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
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
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term1 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps := by
  have hd :=
    FourWiseGeneral.termOneDim_eq_lemma320_parts r13 deltaTail omega1 omega2
      v gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5 phi6
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320Prefix_l2
    (lam := lam) (psi := psi)
    (s := s)
    (t := r13 + deltaTail + omega1 + omega2 + v + gammaBar)
    (p := sigma1 + sigma2 + d0Right)
    (q := psi7a + delta1 + phi5 + phi6)
    (n := n)
    (i := i)
    (d := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)
    hi hd hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Lemma 7.2, final step, with the Lemma 3.20 bound in prefix form and the second factor bounded
by the Theorem 2.13 zoom-level table: `hpsi_avg` compares the `psi` mass with the mean square of
`theorem213ZoomLevelTable F idx`, and the mass bound `2^{i²} η / 2^{iℓ}` follows from the level-`i`
Fourier mass bound `hFourierEta` by Lemma 4.3.
-/
theorem Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term1 eta eps : ℝ}
    {s n r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (hi : idx.1 = s +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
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
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term1 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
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
  exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction
    (lam := lam) (psi := psi)
    (term1 := term1)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (s := s) (n := n) (i := idx.1) (ell := l)
    (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (v := v) (gammaBar := gammaBar)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0Right := d0Right)
    (psi7a := psi7a) (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    hi hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Lemma 7.3, final step: once the second term has been reduced to the shared-product form of
Lemma A.5, the hypotheses `hterm`, `hbase` (with the Lemma 3.20 bound at dimension `d₂ · ℓ`),
`hpsi_avg` and `hl2` give `term2 ≤ termBound (7 i³) d₂ i ℓ η ε`.
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 l2Mass eta eps : ℝ}
    {i ell r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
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
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps := by
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320_l2
    (lam := lam) (psi := psi)
    (d := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Lemma 7.3, final step, with the second factor bounded by the Theorem 2.13 zoom-level table; the
mass bound follows from `hFourierEta` by Lemma 4.3, as in
`termOneBound_of_sharedProductPrefixReduction_theorem213`.
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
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
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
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
  exact Fourier.Section7.termTwoBound_of_sharedProductReduction
    (lam := lam) (psi := psi)
    (term2 := term2)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (i := idx.1) (ell := l)
    (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)
    (sigma1 := sigma1) (sigma3 := sigma3) (phi5 := phi5)
    (psi7a := psi7a) (sigma2 := sigma2) (sigma4 := sigma4)
    (phi6 := phi6) (delta1 := delta1)
    heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Lemma 7.3, final step, with the Lemma 3.20 bound in prefix form; the proof uses the
decomposition `d₂ = t + 2p + q` (`termTwoDim_eq_lemma320_parts`).
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 l2Mass eta eps : ℝ}
    {s n i ell r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ}
    (hi : i = s +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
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
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term2 ≤
      FourWiseScalar.termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps := by
  have hd :=
    FourWiseGeneral.termTwoDim_eq_lemma320_parts r24 deltaTail omega1 omega2
      gamma psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1
  exact FourWiseScalar.term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320Prefix_l2
    (lam := lam) (psi := psi)
    (s := s)
    (t := r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
    (p := sigma1 + sigma3 + phi5 + psi7a)
    (q := sigma2 + sigma4 + phi6 + delta1)
    (n := n)
    (i := i)
    (d := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    hi hd hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2

/--
Lemma 7.3, final step, with the Lemma 3.20 bound in prefix form and the second factor bounded
by the Theorem 2.13 zoom-level table.
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term2 eta eps : ℝ}
    {s n r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (hi : idx.1 = s +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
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
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps)
    (hpsi_avg :
      Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2)) :
    term2 ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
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
  exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction
    (lam := lam) (psi := psi)
    (term2 := term2)
    (l2Mass := Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2))
    (eta := eta) (eps := eps)
    (s := s) (n := n) (i := idx.1) (ell := l)
    (r24 := r24) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)
    (sigma1 := sigma1) (sigma3 := sigma3) (phi5 := phi5)
    (psi7a := psi7a) (sigma2 := sigma2) (sigma4 := sigma4)
    (phi6 := phi6) (delta1 := delta1)
    hi hell heta heps hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg hl2


end Grassmann.Pseudorandom
