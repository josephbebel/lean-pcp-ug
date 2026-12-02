import Grassmann.Pseudorandom.Eq29.CoefficientMaps.ClearedK3MapSourceFrequency

/-!
# The fourth equation-(29) coefficient map and the ambient frequencies

For equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), with the `σ(·)` shifts removed ("cleared"): the
fourth-factor coefficient map `eq29ClearedK4Map` is injective on its eight source blocks
(`dualFrequencyAction_eq29ClearedK4Map_injective`), and the cleared frequency `T4 freq` is its dual
action (the transpose action on frequencies) on an explicit source tuple
(`T4_eq_dualFrequencyAction_eq29ClearedK4Map`).  The second half of the file writes each ambient
frequency `ambientT1`, …, `ambientT4` as the dual action of a single composite coefficient map
`liveEmbed ∘ KjMap`, where `liveEmbed` is `section7CleanKAmbientLiveEmbedMap`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm

open Boolean

/--
The fourth-factor equation (29) coefficient map is injective on its eight
source blocks.  Each source coordinate is recovered by reading the dual action
at one of the clean coordinates where the corresponding `T4` block appears.
-/
theorem dualFrequencyAction_eq29ClearedK4Map_injective
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (dualFrequencyAction
        (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) (V := V)) := by
  intro T U h
  funext k
  rcases k with (((((k | k) | k) | k) | k) | k) | (k | k)
  · have hk := congrFun h (Sum.inl (cleanKAYZ_A1Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A1Index, eq29ClearedK4_W1] using hk
  · have hk := congrFun h (Sum.inl (cleanKAYZ_A2Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A2Index, eq29ClearedK4_Y2] using hk
  · have hk := congrFun h (Sum.inl (cleanKAYZ_A3Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A3Index, eq29ClearedK4_Z3] using hk
  · have hk := congrFun h (Sum.inl (cleanKAYZ_A4Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_A4Index, eq29ClearedK4_B4] using hk
  · have hk := congrFun h (Sum.inl (cleanKAYZ_Y5Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y5Index, eq29ClearedK4_P5] using hk
  · have hk := congrFun h (Sum.inl (cleanKAYZ_Y6Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKAYZAssignmentEquiv, cleanKAYZ_Y6Index, eq29ClearedK4_T6] using hk
  · have hk := congrFun h (Sum.inr (cleanKPQ_P0Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_P0Index, eq29ClearedK4_Q0] using hk
  · have hk := congrFun h (Sum.inr (cleanKPQ_P1Index k))
    simpa [dualFrequencyAction_eq29ClearedK4Map,
      eq29ClearedT4, cleanKVariableAssignmentEquiv,
      cleanKPQAssignmentEquiv, cleanKPQ_P1Index, eq29ClearedK4_N1] using hk

/--
Source frequency tuple realizing the `lambda_4` cleared frequency `T4 freq` as
the dual action of `eq29ClearedK4Map`.

`W1 -> (a+y+z)_1, Y2 -> (a+y)_2, Z3 -> (a+z)_3, B4 -> a_4, P5 -> (y+z)_5,
T6 -> y_6, Q0 -> z_Ψ7a+p_Δ0', N1 -> p_Δ1`.
-/
def eq29ClearedK4SourceOf
    {V : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        delta1 → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))) => freq.W1 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) => freq.Y2 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) => freq.Z3 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => freq.B4 i
  | Sum.inl (Sum.inl (Sum.inr i)) => freq.P5 i
  | Sum.inl (Sum.inr i) => freq.T6 i
  | Sum.inr (Sum.inl i) => freq.Q0 i
  | Sum.inr (Sum.inr i) => freq.N1 i

/--
The `lambda_4` cleared frequency `T4 freq` is the dual action of the fourth
equation (29) coefficient map on the realizing source tuple.
-/
theorem T4_eq_dualFrequencyAction_eq29ClearedK4Map
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.T4 freq =
      dualFrequencyAction
        (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1)
        (eq29ClearedK4SourceOf freq) := by
  rw [dualFrequencyAction_eq29ClearedK4Map]
  rfl

/--
The coefficient map sending each live coordinate of the clean index `CleanKVariableIndex` to
the unit vector at its image under the split `cleanKAmbientSplitEquivAmbient` of the scalar
ambient index `AmbientIndex`.
-/
def section7CleanKAmbientLiveEmbedMap
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left) :
    (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 → F2) →ₗ[F2]
      (AmbientIndex g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b →
        F2) :=
  frequencyCombination
    (fun live =>
      Pi.single
        (cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi (Sum.inr live))
        1)

/--
The ambient frequency embedding `Eq29.ClearedFrequency.ambientFrequency` is the dual action of
the live-embedding coefficient map `section7CleanKAmbientLiveEmbedMap`.  Together with
`dualFrequencyAction_comp` this reduces each intertwining law to a factorization of the
coefficient map `C s`.
-/
theorem ambientFrequency_eq_dualFrequencyAction_liveEmbed
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (T :
      CleanKFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) :
    Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right
        delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a psi7b hpsi T =
      dualFrequencyAction
        (section7CleanKAmbientLiveEmbedMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi) T := by
  classical
  set e :=
    cleanKAmbientSplitEquivAmbient g rRows v d0Left d0Right delta1 deltaTail
      omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a psi7b hpsi with he
  rw [section7CleanKAmbientLiveEmbedMap]
  rw [← he]
  ext i
  rw [dualFrequencyAction_frequencyCombination_eq_option_source
      (rows := fun live => Pi.single (e (Sum.inr live)) 1)
      (source := fun coord =>
        match e.symm coord with
        | Sum.inl _ => none
        | Sum.inr live => some live)
      (by
        intro live coord
        simp only [Pi.single_apply]
        congr 1
        apply propext
        constructor
        · intro hcoord
          subst hcoord
          simp [e.symm_apply_apply]
        · intro hsource
          have hcoord : e.symm coord = Sum.inr live := by
            revert hsource
            cases hc : e.symm coord with
            | inl s => intro h; exact absurd h (by simp)
            | inr l => intro h; simpa using h
          have : e (e.symm coord) = e (Sum.inr live) := by rw [hcoord]
          rw [Equiv.apply_symm_apply] at this
          exact this)
      T i]
  show (match e.symm i with | Sum.inl _ => (0 : V) | Sum.inr live => T live) = _
  rcases hi : e.symm i with s | l <;> simp

/--
The ambient frequency `ambientT1 freq` is the ambient embedding of the
dual action of the first equation (29) coefficient map on its source tuple
`eq29ClearedK1SourceOf freq`.

With the analogous statements for `ambientT2`, `ambientT3`, `ambientT4`, this reduces the
intertwining laws to one statement: the coefficient map `C s`, read in the basis-(26) ambient
coordinates, equals `eq29ClearedKjMap` precomposed with the source-frequency grouping.
-/
theorem ambientT1_eq_ambientFrequency_dualFrequencyAction
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
        (dualFrequencyAction
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1)
          (eq29ClearedK1SourceOf freq)) := by
  rw [Eq29.ClearedFrequency.ambientT1,
    T1_eq_dualFrequencyAction_eq29ClearedK1Map]

/-- Ambient embedding form of `ambientT2`; see
`ambientT1_eq_ambientFrequency_dualFrequencyAction`. -/
theorem ambientT2_eq_ambientFrequency_dualFrequencyAction
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
        (dualFrequencyAction
          (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1)
          (eq29ClearedK2SourceOf freq)) := by
  rw [Eq29.ClearedFrequency.ambientT2,
    T2_eq_dualFrequencyAction_eq29ClearedK2Map]

/-- Ambient embedding form of `ambientT3`; see
`ambientT1_eq_ambientFrequency_dualFrequencyAction`. -/
theorem ambientT3_eq_ambientFrequency_dualFrequencyAction
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
        (dualFrequencyAction
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1)
          (eq29ClearedK3SourceOf freq)) := by
  rw [Eq29.ClearedFrequency.ambientT3,
    T3_eq_dualFrequencyAction_eq29ClearedK3Map]

/-- Ambient embedding form of `ambientT4`; see
`ambientT1_eq_ambientFrequency_dualFrequencyAction`. -/
theorem ambientT4_eq_ambientFrequency_dualFrequencyAction
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      Eq29.ClearedFrequency.ambientFrequency g rRows v d0Left d0Right delta1 deltaTail omega1 omega2
        gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b hpsi
        (dualFrequencyAction
          (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1)
          (eq29ClearedK4SourceOf freq)) := by
  rw [Eq29.ClearedFrequency.ambientT4,
    T4_eq_dualFrequencyAction_eq29ClearedK4Map]

/--
Single-coefficient-map form of the first intertwining target: `ambientT1`
is the dual action of the composite coefficient map `liveEmbed ∘ K1Map` on the
source tuple `eq29ClearedK1SourceOf freq`.  It then suffices to identify the coefficient map
`C 0` (in basis-(26) coordinates, precomposed with the source grouping) with this composite;
the intertwining law follows by functoriality of `dualFrequencyAction`.
-/
theorem ambientT1_eq_dualFrequencyAction_comp
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT1 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      dualFrequencyAction
        ((section7CleanKAmbientLiveEmbedMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi).comp
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1))
        (eq29ClearedK1SourceOf freq) := by
  rw [ambientT1_eq_ambientFrequency_dualFrequencyAction,
    ambientFrequency_eq_dualFrequencyAction_liveEmbed,
    dualFrequencyAction_comp]

/-- Composite-map form of the second intertwining target; see
`ambientT1_eq_dualFrequencyAction_comp`. -/
theorem ambientT2_eq_dualFrequencyAction_comp
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT2 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      dualFrequencyAction
        ((section7CleanKAmbientLiveEmbedMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi).comp
          (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1))
        (eq29ClearedK2SourceOf freq) := by
  rw [ambientT2_eq_ambientFrequency_dualFrequencyAction,
    ambientFrequency_eq_dualFrequencyAction_liveEmbed,
    dualFrequencyAction_comp]

/-- Composite-map form of the third intertwining target; see
`ambientT1_eq_dualFrequencyAction_comp`. -/
theorem ambientT3_eq_dualFrequencyAction_comp
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT3 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      dualFrequencyAction
        ((section7CleanKAmbientLiveEmbedMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi).comp
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1))
        (eq29ClearedK3SourceOf freq) := by
  rw [ambientT3_eq_ambientFrequency_dualFrequencyAction,
    ambientFrequency_eq_dualFrequencyAction_liveEmbed,
    dualFrequencyAction_comp]

/-- Composite-map form of the fourth intertwining target; see
`ambientT1_eq_dualFrequencyAction_comp`. -/
theorem ambientT4_eq_dualFrequencyAction_comp
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hpsi : psi7a = d0Left)
    (freq :
      Eq29.ClearedFrequency V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1) :
    Eq29.ClearedFrequency.ambientT4 g rRows v d0Left d0Right delta1
        deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a psi7b hpsi freq =
      dualFrequencyAction
        ((section7CleanKAmbientLiveEmbedMap g rRows v d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a psi7b hpsi).comp
          (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            d0Right delta1))
        (eq29ClearedK4SourceOf freq) := by
  rw [ambientT4_eq_ambientFrequency_dualFrequencyAction,
    ambientFrequency_eq_dualFrequencyAction_liveEmbed,
    dualFrequencyAction_comp]


end Fourier.NormalForm
end Grassmann.Pseudorandom
