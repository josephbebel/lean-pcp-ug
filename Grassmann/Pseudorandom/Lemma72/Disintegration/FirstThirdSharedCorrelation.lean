import Grassmann.Pseudorandom.Lemma72.RoleSupport.RoleThirdFrequencyBatch

/-!
# The first/third shared correlation

Steps of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the pairing of
the first and third factors `λ₁`, `λ₃` (rows of `M₁`, `M₃`). Everything is at a fixed shared
frequency `(W,Y,D)`: the eq. (29) frequency blocks `W, Y, D` that both factors read (on `Σ₁`,
`Σ₂`, `Δ₀''`).

* the chain from the product of `M₁` and `M₃` shared square masses
  (`firstThirdFixedSharedProduct`) to its role-correlation form, its Fourier form, and its form
  with the private and residual roles reindexed to the equation-(29) coordinates;
* expansions of a squared Fourier coefficient in anchor/difference coordinates and as an average
  over two independent assignments;
* the `M₃` complement orthogonality step. Here `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` are the §7 variables of
  `λ₃`, and the `K₃`-complement is the set of live (Fourier-expanded) coordinates outside the
  image of `K₃`. Summing the character over the `K₃`-complement frequency gives the zero mass
  `characterZeroMass` of the complementary readout, which then identifies the complement
  coordinates of two assignments.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The first finite-Fubini step of TR18-006 Lemma 7.2 at a fixed shared frequency `(W,Y,D)`:
`firstThirdFixedSharedProduct` equals `firstThirdFixedSharedRoleCorrelation`. -/
theorem MainTheorem.Eq30.firstThirdFixedSharedProduct_eq_roleCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.firstThirdFixedSharedProduct
        data hnormal B F shared =
      MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation
        data hnormal B F shared := by
  classical
  unfold MainTheorem.Eq30.firstThirdFixedSharedProduct
    MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation
    MainTheorem.Eq30.firstSharedSquareMass
    MainTheorem.Eq30.thirdSharedSquareMass
  rw [avg_sum_mul_sum_eq_sum_sum_avg_mul]

/-- The fixed-shared role correlation equals its Fourier form
`firstThirdFixedSharedFourierCorrelation`, by rewriting each row factor as a Fourier coefficient
over its delta fiber. -/
theorem MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation_eq_fourier
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation
        data hnormal B F shared =
      MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation
        data hnormal B F shared := by
  classical
  unfold MainTheorem.Eq30.firstThirdFixedSharedRoleCorrelation
    MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation
  simp_rw [←
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F]

/-- The static-pair Fourier square product at one fixed common `(W,Y,D)` frequency: the
average over shared-prefix static pairs of `termOneStaticPairSharedWeight`. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedStaticCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  Probability.avg (fun pair :
      TermOneD1SharedPrefixStaticPair (V := V) data hb =>
    MainTheorem.Eq30.termOneStaticPairSharedWeight
      data B F pair.1.1 pair.1.2 shared)

/-- The fixed-shared Fourier correlation after reindexing the private and
residual role counts to the equation-(29) target coordinates. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedReindexedCorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  ∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6,
    ∑ residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1,
      MainTheorem.Eq30.paperFixedRolesPhysicalCorrelation
        data hnormal B F shared left residual

/-- The sum over target roles of the common-prefix side of the fixed-shared correlation. -/
noncomputable def MainTheorem.Eq30.firstThirdFixedSharedStaticRoleSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  ∑ left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6,
    ∑ residual : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1,
      MainTheorem.Eq30.paperFixedRolesStaticCorrelation data hb B F shared left residual

/-- The fixed-shared Fourier correlation equals its reindexed form
`firstThirdFixedSharedReindexedCorrelation`, in which the source role counts are replaced by the
equation-(29) target role counts. -/
theorem MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation_eq_reindexed
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) :
    MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation
        data hnormal B F shared =
      MainTheorem.Eq30.firstThirdFixedSharedReindexedCorrelation
        data hnormal B F shared := by
  classical
  unfold MainTheorem.Eq30.firstThirdFixedSharedFourierCorrelation
    MainTheorem.Eq30.firstThirdFixedSharedReindexedCorrelation
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.leftCountEquiv data V).symm]
  apply Finset.sum_congr rfl
  intro left _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.residualCountEquiv data V).symm]
  apply Finset.sum_congr rfl
  intro residual _
  unfold MainTheorem.Eq30.paperFixedRolesPhysicalCorrelation
  rfl

/-- A squared Fourier coefficient in anchor/difference coordinates:
`Ĝ(T)² = 𝔼_a 𝔼_s G(a) G(a + s) χ_T(s)`. This is the square expansion used
before the joint assignment reindexing in TR18-006 Lemma 7.2. -/
theorem fourierCoeff_sq_eq_anchorDifferenceAverage
    {I : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex I V → ℝ) (frequency : I → V) :
    fourierCoeff B G frequency ^ 2 =
      Probability.avg (fun anchor : HVertex I V =>
        Probability.avg (fun difference : HVertex I V =>
          G anchor * G (anchor + difference) *
            hCharacter B frequency difference)) := by
  unfold fourierCoeff
  rw [pow_two, ← avg_avg_mul_separable]
  let shear :
      (HVertex I V × HVertex I V) ≃
        (HVertex I V × HVertex I V) :=
    { toFun := fun pair => (pair.1, pair.1 + pair.2)
      invFun := fun pair => (pair.1, pair.1 + pair.2)
      left_inv := by
        intro pair
        apply Prod.ext
        · rfl
        · change pair.1 + (pair.1 + pair.2) = pair.2
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      right_inv := by
        intro pair
        apply Prod.ext
        · rfl
        · change pair.1 + (pair.1 + pair.2) = pair.2
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }
  let pairWeight : HVertex I V × HVertex I V → ℝ :=
    fun pair =>
      G pair.1 * hCharacter B frequency pair.1 *
        (G pair.2 * hCharacter B frequency pair.2)
  calc
    _ = Probability.avg pairWeight := by
      exact (Probability.avg_prod_eq_avg_avg
        (fun first second =>
          G first * hCharacter B frequency first *
            (G second * hCharacter B frequency second))).symm
    _ = Probability.avg (fun pair => pairWeight (shear pair)) :=
      (avg_comp_equiv shear pairWeight).symm
    _ = Probability.avg (fun pair : HVertex I V × HVertex I V =>
        G pair.1 * G (pair.1 + pair.2) *
          hCharacter B frequency pair.2) := by
      apply Probability.avg_eq_of_const
      intro pair
      unfold pairWeight shear
      change
        G pair.1 * hCharacter B frequency pair.1 *
            (G (fun i => pair.1 i + pair.2 i) *
              hCharacter B frequency
                (fun i => pair.1 i + pair.2 i)) =
          G pair.1 * G (pair.1 + pair.2) *
            hCharacter B frequency pair.2
      rw [hCharacter_add_right B frequency pair.1 pair.2]
      change
        G pair.1 * hCharacter B frequency pair.1 *
            (G (pair.1 + pair.2) *
              (hCharacter B frequency pair.1 *
                hCharacter B frequency pair.2)) =
          G pair.1 * G (pair.1 + pair.2) *
            hCharacter B frequency pair.2
      calc
        _ = G pair.1 * G (pair.1 + pair.2) *
              hCharacter B frequency pair.1 ^ 2 *
            hCharacter B frequency pair.2 := by
          ring
        _ = _ := by
          rw [hCharacter_sq]
          ring
    _ = _ := Probability.avg_prod_eq_avg_avg
      (fun anchor difference =>
        G anchor * G (anchor + difference) *
          hCharacter B frequency difference)

/-- A squared Fourier coefficient as an average over two independent assignments:
`Ĝ(T)² = 𝔼_x 𝔼_y G(x) G(y) χ_T(x + y)`. -/
theorem fourierCoeff_sq_eq_assignmentPairAverage
    {I : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex I V → ℝ) (frequency : I → V) :
    fourierCoeff B G frequency ^ 2 =
      Probability.avg (fun first : HVertex I V =>
        Probability.avg (fun second : HVertex I V =>
          G first * G second *
            hCharacter B frequency (first + second))) := by
  unfold fourierCoeff
  rw [pow_two, ← avg_avg_mul_separable]
  apply Probability.avg_eq_of_const
  intro first
  apply Probability.avg_eq_of_const
  intro second
  change
    G first * hCharacter B frequency first *
          (G second * hCharacter B frequency second) =
      G first * G second *
        hCharacter B frequency (fun i => first i + second i)
  rw [hCharacter_add_right B frequency first second]
  ring

/-- `fourierCoeff_sq_eq_anchorDifferenceAverage` with the coefficient written as an explicit
character average. -/
theorem avg_mul_hCharacter_sq_eq_anchorDifference
    {I : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex I V → ℝ) (frequency : I → V) :
    Probability.avg (fun live => G live * hCharacter B frequency live) ^ 2 =
      Probability.avg (fun anchor =>
        Probability.avg (fun difference =>
          G anchor * G (anchor + difference) *
            hCharacter B frequency difference)) := by
  change fourierCoeff B G frequency ^ 2 = _
  exact fourierCoeff_sq_eq_anchorDifferenceAverage B G frequency

/-- `fourierCoeff_sq_eq_assignmentPairAverage` with the coefficient written as an explicit
character average; this is the form used in TR18-006 Lemma 7.2. -/
theorem avg_mul_hCharacter_sq_eq_assignmentPair
    {I : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex I V → ℝ) (frequency : I → V) :
    Probability.avg (fun live => G live * hCharacter B frequency live) ^ 2 =
      Probability.avg (fun first : HVertex I V =>
        Probability.avg (fun second : HVertex I V =>
          G first * G second *
            hCharacter B frequency (first + second))) := by
  rw [pow_two, ← avg_avg_mul_separable]
  apply Probability.avg_eq_of_const
  intro first
  apply Probability.avg_eq_of_const
  intro second
  change
    G first * hCharacter B frequency first *
          (G second * hCharacter B frequency second) =
      G first * G second *
        hCharacter B frequency (fun i => first i + second i)
  rw [hCharacter_add_right B frequency first second]
  ring

/-- Summing over the `K₃`-complement frequency leaves the character of the selected
equation-(29) coordinates times the zero mass of the complementary readout. This is the
`M₃` complement orthogonality step in Lemma 7.2; the selected `K₃` roles keep their signs. -/
theorem sum_K3Complement_hCharacter_eq_selected_mul_zeroMass
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (assignment :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    (∑ complement :
        eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 → V,
      hCharacter B
        (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected complement)
        assignment) =
      hCharacter B selected
          (eq29ClearedK3TargetPReadout sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 assignment) *
        characterZeroMass
          (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1 assignment) := by
  simp_rw [hCharacter_eq29ClearedK3TargetPAssemble]
  rw [← Finset.mul_sum]
  rw [sum_hCharacter_eq_card_mul_if_zero B hB]

/-- Reading the selected `K₃` coordinates after target/complement assembly
recovers the selected assignment. -/
theorem eq29ClearedK3TargetPReadout_assemble
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (complement :
      eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 → V) :
    eq29ClearedK3TargetPReadout sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1
        (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected complement) =
      selected := by
  funext coordinate
  exact eq29ClearedK3TargetPAssemble_apply_target sigma1 sigma2 sigma3
    sigma4 phi5 phi6 psi7a d0Right delta1 selected complement coordinate

/-- The zero masses `characterZeroMass` multiply under disjoint union of index types. In the
fixed-shared Lemma 7.2 reindexing this combines the private and residual supports into one. -/
theorem characterZeroMass_sum
    {I J : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] [Zero V]
    (x : HVertex I V) (y : HVertex J V) :
    characterZeroMass (Sum.elim x y) =
      characterZeroMass x * characterZeroMass y := by
  have hcard :
      Fintype.card (HVertex (Sum I J) V) =
        Fintype.card (HVertex I V) * Fintype.card (HVertex J V) := by
    simpa using
      Fintype.card_congr (Equiv.sumPiEquivProdPi (fun _ : Sum I J => V))
  have hzero : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      constructor
      · funext i
        exact congrFun h (Sum.inl i)
      · funext j
        exact congrFun h (Sum.inr j)
    · rintro ⟨hx, hy⟩
      subst x
      subst y
      funext coordinate
      cases coordinate <;> rfl
  unfold characterZeroMass
  rw [hcard]
  rw [if_congr hzero rfl rfl]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- Averaging against the zero mass of `x + y` evaluates at `x`:
`𝔼_y G(y) · characterZeroMass(x + y) = G(x)`. It is used for the `K₃` complement coordinate in
the fixed-shared Lemma 7.2 reindexing. -/
theorem avg_mul_characterZeroMass_add
    {I : Type*} {V : Type v}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (G : HVertex I V → ℝ) (x : HVertex I V) :
    Probability.avg (fun y : HVertex I V =>
      G y * characterZeroMass (x + y)) =
      G x := by
  classical
  have add_self_zero (z : HVertex I V) : z + z = 0 := by
    rw [← two_smul F2 z]
    have htwo : (2 : F2) = 0 := by decide
    rw [htwo, zero_smul]
  unfold Probability.avg characterZeroMass
  rw [Finset.sum_eq_single x]
  · simp [add_self_zero]
  · intro y _ hy
    have hxy : x + y ≠ 0 := by
      intro h
      apply hy
      apply add_left_cancel (a := x)
      change x + y = x + x
      rw [h, add_self_zero]
    simp [hxy]
  · intro hx
    simp at hx

/-- The `K₃`-complement zero mass restricts a cleaned live assignment (an assignment of the
live coordinates `CleanKVariableIndex`) to the selected equation-(29) target image. This is the
primal form of the complement orthogonality step
`sum_K3Complement_hCharacter_eq_selected_mul_zeroMass`. -/
theorem avg_mul_K3ComplementReadout_zeroMass_eq_selected
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (G :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1) V → ℝ) :
    Probability.avg (fun assignment =>
      G assignment *
        characterZeroMass
          (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1 assignment)) =
      Probability.avg (fun selected :
          HVertex
            (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
              d0Right delta1) V =>
        G (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected 0)) := by
  classical
  let : Fintype
      ((Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
          d0Right delta1 → V) ×
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 → V)) :=
    instFintypeProd _ _
  let split :=
    eq29ClearedK3TargetPFrequencySplitEquiv (V := V)
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
  have split_apply
      (pair :
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 → V) ×
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 → V)) :
      split pair =
        eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 pair.1 pair.2 := by
    rcases pair with ⟨selected, complement⟩
    exact eq29ClearedK3TargetPFrequencySplitEquiv_apply
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
      selected complement
  rw [← avg_comp_equiv split]
  simp only [split_apply]
  rw [Probability.avg_prod_eq_avg_avg
    (f := fun selected complement =>
      G (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected complement) *
        characterZeroMass
          (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1
            (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 selected complement)))]
  apply Probability.avg_eq_of_const
  intro selected
  have complementReadout_eq
      (complement :
        HVertex
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V) :
      eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1
          (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 selected complement) =
        complement := by
    funext coordinate
    unfold eq29ClearedK3TargetPComplementReadout
      eq29ClearedK3TargetPAssemble
    simp [Equiv.sumCompl_symm_apply_of_neg coordinate.2]
  simp only [complementReadout_eq]
  have h :=
    avg_mul_characterZeroMass_add
      (fun complement =>
        G (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 selected complement))
      (0 : HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V)
  simp at h
  exact h

/-- Split two `M₃` live assignments into their `K₃` target and complement
coordinates and use the complement zero mass to identify the two complement
assignments. This is a finite Fubini step in the fixed-shared Lemma 7.2 reindexing. -/
theorem avg_avg_mul_K3ComplementZeroMass
    {M : Type*} {V : Type v}
    [Fintype M] [Nonempty M]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (G :
      HVertex
          (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) V →
        M →
        HVertex
          (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) V → ℝ) :
    Probability.avg (fun first =>
      Probability.avg (fun middle : M =>
        Probability.avg (fun second =>
          G first middle second *
            characterZeroMass
              (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1 (first + second))))) =
      Probability.avg (fun middle : M =>
        Probability.avg (fun selected₁ :
            HVertex
              (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
                d0Right delta1) V =>
          Probability.avg (fun complement :
              HVertex
                (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3
                  sigma4 phi5 phi6 psi7a d0Right delta1) V =>
            Probability.avg (fun selected₂ :
                HVertex
                  (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
                    d0Right delta1) V =>
              G
                (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
                  phi5 phi6 psi7a d0Right delta1 selected₁ complement)
                middle
                (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
                  phi5 phi6 psi7a d0Right delta1 selected₂ complement))))) := by
  classical
  rw [Probability.avg_avg_comm]
  apply Probability.avg_eq_of_const
  intro middle
  let : Fintype
      ((Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
          d0Right delta1 → V) ×
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 → V)) :=
    instFintypeProd _ _
  let split :=
    eq29ClearedK3TargetPFrequencySplitEquiv (V := V)
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
  have split_apply
      (pair :
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 → V) ×
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 → V)) :
      split pair =
        eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 pair.1 pair.2 := by
    rcases pair with ⟨selected, complement⟩
    exact eq29ClearedK3TargetPFrequencySplitEquiv_apply
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
      selected complement
  rw [← avg_comp_equiv split]
  conv_rhs =>
    rw [← Probability.avg_prod_eq_avg_avg]
  apply Probability.avg_eq_of_const
  intro first
  simp only [split_apply]
  rw [← avg_comp_equiv split]
  simp only [split_apply]
  let H :=
    fun selected₂ :
        HVertex
          (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1) V =>
      fun complement₂ :
          HVertex
            (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1) V =>
        G
            (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 first.1 first.2)
            middle
            (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 selected₂ complement₂) *
          characterZeroMass
            (eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3
              sigma4 phi5 phi6 psi7a d0Right delta1
              (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
                    phi5 phi6 psi7a d0Right delta1 first.1 first.2 +
                eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
                  phi5 phi6 psi7a d0Right delta1 selected₂ complement₂))
  change Probability.avg (fun pair :
      (HVertex
          (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1) V) ×
        HVertex
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V =>
      H pair.1 pair.2) = _
  rw [Probability.avg_prod_eq_avg_avg]
  apply Probability.avg_eq_of_const
  intro selected₂
  have complementReadout_eq
      (complement₂ :
        HVertex
          (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V) :
      eq29ClearedK3TargetPComplementReadout sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1
          (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
                phi5 phi6 psi7a d0Right delta1 first.1 first.2 +
            eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 selected₂ complement₂) =
        first.2 + complement₂ := by
    funext coordinate
    unfold eq29ClearedK3TargetPComplementReadout
      eq29ClearedK3TargetPAssemble
    simp [Equiv.sumCompl_symm_apply_of_neg coordinate.2]
  unfold H
  simp_rw [complementReadout_eq]
  rw [avg_mul_characterZeroMass_add]


end Grassmann.Pseudorandom
