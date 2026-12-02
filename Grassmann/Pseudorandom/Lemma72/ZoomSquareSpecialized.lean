import Grassmann.Pseudorandom.Lemma72.NativePrefixBound

/-!
# Lemmas 7.2 and 7.3 with the zoom-level square as right factor

Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), derived from a Lemma 3.20 bound with the prefix denominator
`lemma320PrefixDenom`, in the case where the right factor of the shared product is the squared
zoom-level table of Theorem 2.13 (`theorem213ZoomLevelTable`). Each lemma is stated in
shared-product form and in frequency-fiber form; a last variant of Lemma 7.2 uses the denominator
`termOneDim … * l` instead of the prefix denominator.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

/--
Lemma 7.2 of Khot–Minzer–Safra with the Theorem 2.13 zoom-level square as right factor. Assume the
dimension decomposition `hi`, `l = idx.1 + n`, `0 ≤ eps`, that the squared Fourier level mass of
`F` at level `idx.1` is at most `eta`, that `lam ≥ 0`, that `term1` is at most the average over
`(shared, left, z)` of `lam left shared * (theorem213ZoomLevelTable F idx z)²`, and that the
maximum over `shared` of the left average of `lam` is at most `lemma320FinalBound` with the prefix
denominator `lemma320PrefixDenom`. Then
`term1 ≤ FourWiseScalar.termBound (7 * idx.1 ^ 3) (termOneDim …) idx.1 l eta eps`.

In the paper this is the use of Lemma 7.2 after the Section 6 decomposition has produced the left
coefficient block, the right factor being the Theorem 2.13 table; the average over the shared
coordinate of the right factor is computed here.
-/
theorem Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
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
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps) :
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
  exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term1 := term1) (eta := eta) (eps := eps)
    (s := s) (n := n) (r13 := r13) (deltaTail := deltaTail)
    (omega1 := omega1) (omega2 := omega2) (v := v) (gammaBar := gammaBar)
    (sigma1 := sigma1) (sigma2 := sigma2) (d0Right := d0Right)
    (psi7a := psi7a) (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    hi hell heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
Lemma 7.3 of Khot–Minzer–Safra with the Theorem 2.13 zoom-level square as right factor, from a
Lemma 3.20 bound with the prefix denominator.

This is the `(4,2)` analogue of
`Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq`.
-/
theorem Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (lam : Left → Shared → ℝ)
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
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps) :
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
  exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (term2 := term2) (eta := eta) (eps := eps)
    (s := s) (n := n) (r24 := r24) (deltaTail := deltaTail)
    (omega1 := omega1) (omega2 := omega2) (gamma := gamma) (psi7b := psi7b)
    (sigma1 := sigma1) (sigma3 := sigma3) (phi5 := phi5) (psi7a := psi7a)
    (sigma2 := sigma2) (sigma4 := sigma4) (phi6 := phi6) (delta1 := delta1)
    hi hell heps hFourierEta hlam_nonneg hpsi_nonneg hterm hbase hpsi_avg

/--
Lemma 7.2 of Khot–Minzer–Safra in the paper's frequency-fiber form, with the Theorem 2.13
zoom-level square as right factor. Under the dimension and Fourier-mass hypotheses of
`termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq`, if the maximum over fibers
`(omega, freq)` of `|Freq|` times the left average of `coeff omega left freq ^ 2` is at most the
Lemma 3.20 bound with the prefix denominator, then the average over `omega` of
`∑ freq, avg_left (coeff omega left freq)² * avg_z (theorem213ZoomLevelTable F idx z)²` is at most
`FourWiseScalar.termBound (7 * idx.1 ^ 3) (termOneDim …) idx.1 l eta eps`.

Lemma A.5 (`Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft`) turns the
unnormalized frequency sum into an average over the shared coordinate `Omega × Freq`.
-/
theorem Fourier.Section7.termOneBound_of_frequencyFiberProduct_theorem213_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {s n r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (hi : idx.1 = s +
      ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell : l = idx.1 + n)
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
        lemma320FinalBound
          (s +
            ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom s
            (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps) :
    Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
          Probability.avg (fun z : HVertex (Fin idx.1) V =>
            (theorem213ZoomLevelTable F idx z) ^ 2)) ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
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
  exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam hi hell heps hFourierEta hlam_nonneg hterm
    (by
      simpa [lam] using hbase)

/--
Lemma 7.3 of Khot–Minzer–Safra in the paper's frequency-fiber form, with the Theorem 2.13
zoom-level square as right factor.

This is the `(4,2)` analogue of
`Fourier.Section7.termOneBound_of_frequencyFiberProduct_theorem213_rightZoomSq`.
-/
theorem Fourier.Section7.termTwoBound_of_frequencyFiberProduct_theorem213_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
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
    (hbase :
      ((Finset.univ : Finset (Omega × Freq)).image
          (fun shared => Probability.avg (fun left : Left =>
            (Fintype.card Freq : ℝ) * (coeff shared.1 left shared.2) ^ 2))).max'
        (by
          obtain ⟨omega⟩ := ‹Nonempty Omega›
          obtain ⟨freq⟩ := ‹Nonempty Freq›
          exact ⟨Probability.avg (fun left : Left =>
            (Fintype.card Freq : ℝ) * (coeff omega left freq) ^ 2), by simp⟩) ≤
        lemma320FinalBound
          (s +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom s
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps) :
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
  exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam hi hell heps hFourierEta hlam_nonneg hterm
    (by
      simpa [lam] using hbase)

/--
If `g a ≤ bound` for every `a`, then the maximum of the image of `g` is at most `bound`.

This reduces the `max'` hypothesis `hbase` of the frequency-fiber forms of Lemmas 7.2 and 7.3 to
a bound on each fiber `(omega, freq)`.
-/
theorem max'_univ_image_le_of_forall_le
    {α β : Type*} [Fintype α] [LinearOrder β] [DecidableEq β]
    (g : α → β) (bound : β)
    (hne : ((Finset.univ : Finset α).image g).Nonempty)
    (h : ∀ a, g a ≤ bound) :
    ((Finset.univ : Finset α).image g).max' hne ≤ bound := by
  apply Finset.max'_le
  intro y hy
  rw [Finset.mem_image] at hy
  obtain ⟨a, -, rfl⟩ := hy
  exact h a

/--
Lemma 7.2 of Khot–Minzer–Safra in frequency-fiber form, with the Theorem 2.13 zoom-level square as
right factor and the Lemma 3.20 bound taken with denominator `termOneDim … * l` instead of the
prefix denominator. No dimension decomposition of `idx.1` is assumed. The conclusion is the same
as in `termOneBound_of_frequencyFiberProduct_theorem213_rightZoomSq`.
-/
theorem Fourier.Section7.termOneBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F) (idx : Fin (l + 1))
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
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
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
            sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
          Probability.avg (fun z : HVertex (Fin idx.1) V =>
            (theorem213ZoomLevelTable F idx z) ^ 2)) ≤
      FourWiseScalar.termBound (7 * idx.1 ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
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
  exact Fourier.Section7.termOneBound_of_sharedProductReduction_theorem213
    (B := B) (hB := hB) (hBasis := hBasis) (idx := idx)
    (lam := lam) (psi := psi) (eta := eta) (eps := eps)
    (r13 := r13) (deltaTail := deltaTail) (omega1 := omega1)
    (omega2 := omega2) (v := v) (gammaBar := gammaBar) (sigma1 := sigma1)
    (sigma2 := sigma2) (d0Right := d0Right) (psi7a := psi7a)
    (delta1 := delta1) (phi5 := phi5) (phi6 := phi6)
    heps hFourierEta hlam_nonneg hpsi_nonneg (by simpa [psi] using hterm)
    (by simpa [lam] using hbase) hpsi_avg


end Grassmann.Pseudorandom
