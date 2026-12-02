import Grassmann.Pseudorandom.Theorem215.Boundary.CommonAmbientConvolutionMass

/-!
# Pair-square bounds from the frequency-fiber form

Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), is proved by bounding the square masses
`MainTheorem.Boundary.commonAmbientPairSqMass` of the factor pairs `(1,3)` and `(4,2)` by
`MainTheorem.Boundary.pairTermBound`, as in Lemmas 7.2 and 7.3. This file derives those bounds
from a frequency-fiber upper bound on the pair mass (a sum over Fourier frequencies of squared
coefficients times the squared zoom-level table) together with a Lemma 3.20 bound on the fibers.
Each bound comes with the Lemma 3.20 denominator `d₁ * l` (or `d₂ * l`), in a per-fiber version,
and with the prefix denominator `lemma320PrefixDenom`. The theorem
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_prefixTailFiberProduct`
specializes the `(1,3)` bound to the normal form of Section 5.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
Bound on the `(s,t)` pair-square mass from the frequency-fiber form, with the Lemma 3.20
denominator `d₁ * l`: if the pair mass is at most
`E_ω ∑_freq E_left[coeff²] · E[(zoom table)²]` and `card Freq · E_left[coeff²]` is at most the
Lemma 3.20 bound on every fiber `(ω, freq)`, then the pair mass is at most
`pairTermBound i d₁ l η ε`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiber_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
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
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
            sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        l eta eps := by
  exact hterm.trans
    (Fourier.Section7.termOneBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx coeff heps hFourierEta hbase)

/--
The `termTwo` version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiber_rightZoomSq`, with
the Lemma 3.20 denominator `d₂ * l`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_frequencyFiber_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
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
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
            sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        l eta eps := by
  exact hterm.trans
    (Fourier.Section7.termTwoBound_of_frequencyFiberProductReduction_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx coeff heps hFourierEta hbase)

/--
The version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiber_rightZoomSq`
whose Lemma 3.20 hypothesis bounds each fiber separately instead of their maximum.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiberPerFiber_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
    (hbase :
      ∀ shared : Omega × Freq,
        Probability.avg (fun left : Left =>
          (Fintype.card Freq : ℝ) * (coeff shared.1 left shared.2) ^ 2) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
            sigma1 sigma2 d0Right psi7a delta1 phi5 phi6 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        l eta eps :=
  MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiber_rightZoomSq
    B hB hBasis idx C s t coeff heps hFourierEta hterm
    (max'_univ_image_le_of_forall_le _ _ _ hbase)

/--
The `termTwo` version (Lemma 3.20 denominator `d₂ * l`) of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiberPerFiber_rightZoomSq`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_frequencyFiberPerFiber_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ}
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
    (hbase :
      ∀ shared : Omega × Freq,
        Probability.avg (fun left : Left =>
          (Fintype.card Freq : ℝ) * (coeff shared.1 left shared.2) ^ 2) ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
            sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 * l) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        l eta eps :=
  MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_frequencyFiber_rightZoomSq
    B hB hBasis idx C s t coeff heps hFourierEta hterm
    (max'_univ_image_le_of_forall_le _ _ _ hbase)

/--
Prefix-denominator version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProduct_rightZoomSq`, the
form in which the paper uses Lemma 7.2: the Lemma 3.20 hypothesis uses the prefix denominator
`lemma320PrefixDenom`, and the conclusion is the Theorem 2.15 pair bound `pairTermBound`.
-/
theorem
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProductPrefix_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (lam : Left → Shared → ℝ)
    {eta eps : ℝ}
    {pref n r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ}
    (hi : idx.1 = pref +
      ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
          lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (pref +
            ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom pref
            (r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        l eta eps := by
  exact Fourier.Section7.termOneBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam hi hell heps hFourierEta
    hlam_nonneg hterm hbase

/--
The `(1,3)` pair-square bound of Lemma 7.2 of TR18-006 for the normal form `data` of Section 5.
For a `0/1`-valued, basis-invariant, `(idx, ε)`-pseudorandom `F` with level-`idx` Fourier mass at
most `η`, suppose the pair mass is at most the average of
`termOneD1PrefixTailFiberMass · (zoom table)²`, where the shared Lemma A.5 key is the prefix
together with the common `(W,Y,D)` frequency and the left variable is the tail value `Qt`. Then
the pair mass is at most `pairTermBound`. The Lemma 3.20 fiber bound is supplied by
`termOneD1PrefixTailFiberMass_max_le_final`.
-/
theorem
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_prefixTailFiberProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eta eps : ℝ}
    (heps : 0 ≤ eps)
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx (termOneCreprFin data) 0 2 ≤
        Probability.avg
          (fun x :
              (HVertex (Fin (termOneD1PrefixLength data)) V ×
                  Eq29.ClearedFrequency.TermOneShared V
                    data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.d0Right) ×
                HVertex
                    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar)) V ×
                HVertex (Fin idx.1) V =>
            termOneD1PrefixTailFiberMass data B F x.1.1 x.1.2 x.2.1 *
              (theorem213ZoomLevelTable F idx x.2.2) ^ 2)) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx (termOneCreprFin data) 0 2 ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
        l eta eps := by
  let Shared :=
    HVertex (Fin (termOneD1PrefixLength data)) V ×
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Left := HVertex
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)) V
  let lam : Left → Shared → ℝ := fun Qt key =>
    termOneD1PrefixTailFiberMass data B F key.1 key.2 Qt
  have hi : idx.1 = termOneD1PrefixLength data +
      ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6))) :=
    (termOnePrefixRankLayout_data data).symm
  have hell : l = idx.1 + (l - idx.1) := by omega
  apply
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProductPrefix_rightZoomSq
      B hB hBasis idx (termOneCreprFin data) 0 2 lam hi hell heps hFourierEta
  · intro Qt key
    unfold lam termOneD1PrefixTailFiberMass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact hterm
  · have hmax := termOneD1PrefixTailFiberMass_max_le_final data B hB F hBasis
      h01 hpr hidx
    change
      ((Finset.univ : Finset Shared).image
          (fun key => Probability.avg (fun Qt : Left => lam Qt key))).max' _ ≤ _
    calc
      ((Finset.univ : Finset Shared).image
          (fun key => Probability.avg (fun Qt : Left => lam Qt key))).max' _ ≤
          lemma320FinalBound idx.1
            (FourWiseGeneral.termOneDim data.HN.carriers.r13
              data.HN.carriers.deltaTail data.HN.carriers.omega1
              data.HN.carriers.omega2 data.HN.carriers.v
              data.HN.carriers.gammaBar data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps := by
            exact hmax
      _ = _ := by
        rw [termOne_lemma320PrefixDenom_eq]
        congr 2
        omega

/--
Prefix-denominator version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_sharedProduct_rightZoomSq`.
-/
theorem
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_sharedProductPrefix_rightZoomSq
    {Left Shared : Type*}
    [Fintype Left] [Fintype Shared] [Nonempty Left] [Nonempty Shared]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (lam : Left → Shared → ℝ)
    {eta eps : ℝ}
    {pref n r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ}
    (hi : idx.1 = pref +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hlam_nonneg : ∀ l0 s0, 0 ≤ lam l0 s0)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun x : Shared × Left × HVertex (Fin idx.1) V =>
          lam x.2.1 x.1 * (theorem213ZoomLevelTable F idx x.2.2) ^ 2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l0 : Left => lam l0 s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l0 : Left => lam l0 s0), by simp⟩) ≤
        lemma320FinalBound
          (pref +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom pref
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        l eta eps := by
  exact Fourier.Section7.termTwoBound_of_sharedProductPrefixReduction_theorem213_rightZoomSq
    (B := B) (F := F) hB hBasis idx lam hi hell heps hFourierEta
    hlam_nonneg hterm hbase

/--
Prefix-denominator version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiber_rightZoomSq`.
Compared with
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_sharedProductPrefix_rightZoomSq`,
the unnormalized sum over Fourier frequencies is absorbed into the shared coordinate, so the
hypotheses are the frequency-fiber bound on the pair mass and the Lemma 3.20 bound on the fibers
scaled by `card Freq`.
-/
theorem
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiberPrefix_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {pref n r13 deltaTail omega1 omega2 vBlock gammaBar sigma1 sigma2 d0Right
      psi7a delta1 phi5 phi6 : ℕ}
    (hi : idx.1 = pref +
      ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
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
          (pref +
            ((r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar) +
              ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6))))
          (lemma320PrefixDenom pref
            (r13 + deltaTail + omega1 + omega2 + vBlock + gammaBar)
            (sigma1 + sigma2 + d0Right)
            (psi7a + delta1 + phi5 + phi6) n) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 vBlock gammaBar
          sigma1 sigma2 d0Right psi7a delta1 phi5 phi6)
        l eta eps := by
  exact hterm.trans
    (Fourier.Section7.termOneBound_of_frequencyFiberProduct_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx coeff hi hell heps hFourierEta hbase)

/--
The `termTwo` version of
`MainTheorem.Boundary.commonAmbientPairSqMass_le_termOneBound_of_frequencyFiberPrefix_rightZoomSq`.
-/
theorem
    MainTheorem.Boundary.commonAmbientPairSqMass_le_termTwoBound_of_frequencyFiberPrefix_rightZoomSq
    {Omega Left Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Left] [Nonempty Left]
    [Fintype Freq] [Nonempty Freq]
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (coeff : Omega → Left → Freq → ℝ)
    {eta eps : ℝ}
    {pref n r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
      sigma2 sigma4 phi6 delta1 : ℕ}
    (hi : idx.1 = pref +
      ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1))))
    (hell : l = idx.1 + n)
    (heps : 0 ≤ eps)
    (hFourierEta :
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤ eta)
    (hterm :
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          Probability.avg (fun left : Left => (coeff omega left freq) ^ 2) *
            Probability.avg (fun z : HVertex (Fin idx.1) V =>
              (theorem213ZoomLevelTable F idx z) ^ 2)))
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
          (pref +
            ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
              ((sigma1 + sigma3 + phi5 + psi7a) +
                (sigma2 + sigma4 + phi6 + delta1))))
          (lemma320PrefixDenom pref
            (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
            (sigma1 + sigma3 + phi5 + psi7a)
            (sigma2 + sigma4 + phi6 + delta1) n) eps) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b
          sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        l eta eps := by
  exact hterm.trans
    (Fourier.Section7.termTwoBound_of_frequencyFiberProduct_theorem213_rightZoomSq
      (B := B) (F := F) hB hBasis idx coeff hi hell heps hFourierEta hbase)


end Grassmann.Pseudorandom
