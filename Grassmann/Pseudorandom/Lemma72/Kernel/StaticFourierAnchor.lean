import Grassmann.Pseudorandom.Lemma72.RoleSupport.PQBatchShear

/-!
# Static Fourier expansion and the anchor/difference shear in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The common-prefix static correlation of the first term
`Term₁` of equation (30) is expanded into a sum over four static frequencies
(`paperFixedRolesStaticCorrelation_eq_fourierKernel`), and each ordered pair of frequencies
`(x, y)` is then replaced by the anchor `x` and the characteristic-two difference `x + y`
(`paperFixedRolesStaticFourierKernel_eq_anchorDifference`). Static frequencies are those on the
basis-(26) coordinates held fixed while the live variables `K₁, …, K₄` are Fourier-expanded;
"semantic" refers to basis-(26) and "raw" to form-(18) coordinates, and `(W,Y,D)` is the shared
role block of equation (29). The file also contains the finite reindexing and reversal
identities for fourfold frequency sums that these steps use.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Reindexing a fourfold sum by equivalences `A × A ≃ B` and `C × C ≃ D` on the two ordered
pairs. This is the four-frequency Fubini step used when Lemma 7.2 changes each fixed-live pair
to an anchor and its characteristic-two static difference. -/
theorem sum_four_reindex_pair_equiv
    {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (firstEquiv : A × A ≃ B) (thirdEquiv : C × C ≃ D)
    (weight : A → A → C → C → ℝ) :
    (∑ first₁, ∑ first₂, ∑ third₁, ∑ third₂,
      weight first₁ first₂ third₁ third₂) =
      ∑ firstPair : B, ∑ thirdPair : D,
        weight
          (firstEquiv.symm firstPair).1
          (firstEquiv.symm firstPair).2
          (thirdEquiv.symm thirdPair).1
          (thirdEquiv.symm thirdPair).2 := by
  calc
    _ = ∑ firstPair : A × A, ∑ thirdPair : C × C,
          weight firstPair.1 firstPair.2 thirdPair.1 thirdPair.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ firstPair : B, ∑ thirdPair : C × C,
          weight
            (firstEquiv.symm firstPair).1
            (firstEquiv.symm firstPair).2
            thirdPair.1 thirdPair.2 := by
        exact (Equiv.sum_comp firstEquiv.symm
          (fun firstPair : A × A =>
            ∑ thirdPair : C × C,
              weight firstPair.1 firstPair.2
                thirdPair.1 thirdPair.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro firstPair _
      exact (Equiv.sum_comp thirdEquiv.symm
        (fun thirdPair : C × C =>
          weight
            (firstEquiv.symm firstPair).1
            (firstEquiv.symm firstPair).2
            thirdPair.1 thirdPair.2)).symm

/-- Reindex two frequency pairs while retaining the outer private and
residual role sums. This is the dependent finite-Fubini form used in Lemma 7.2 for the sum
with the shared `(W,Y,D)` frequency fixed. -/
theorem sum_sum_four_reindex_pair_equiv
    {L R : Type*} [Fintype L] [Fintype R]
    (A : L → Type*) (B : R → Type*)
    (C : L → Type*) (D : R → Type*)
    [∀ left, Fintype (A left)] [∀ residual, Fintype (B residual)]
    [∀ left, Fintype (C left)] [∀ residual, Fintype (D residual)]
    (firstEquiv : ∀ left, A left × A left ≃ C left)
    (thirdEquiv : ∀ residual, B residual × B residual ≃ D residual)
    (weight : ∀ left residual,
      A left → A left → B residual → B residual → ℝ) :
    (∑ left, ∑ residual,
      ∑ first₁, ∑ first₂, ∑ third₁, ∑ third₂,
        weight left residual first₁ first₂ third₁ third₂) =
      ∑ left, ∑ residual, ∑ firstPair, ∑ thirdPair,
        weight left residual
          ((firstEquiv left).symm firstPair).1
          ((firstEquiv left).symm firstPair).2
          ((thirdEquiv residual).symm thirdPair).1
          ((thirdEquiv residual).symm thirdPair).2 := by
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro residual _
  exact sum_four_reindex_pair_equiv
    (firstEquiv left) (thirdEquiv residual) (weight left residual)

/-- Reverse four nested frequency sums and shear each ordered pair to an
anchor and its characteristic-two difference. -/
theorem sum_four_reverse_f2_pair_shear
    {W : Type*} [Fintype W] [AddCommGroup W] [Module F2 W]
    (weight : W → W → W → W → ℝ) :
    (∑ fourth, ∑ third, ∑ second, ∑ first,
      weight first second third fourth) =
      ∑ firstAnchor, ∑ firstDifference, ∑ thirdAnchor, ∑ thirdDifference,
        weight firstAnchor (firstAnchor + firstDifference)
          thirdAnchor (thirdAnchor + thirdDifference) := by
  let reverse : ((((W × W) × W) × W)) ≃ ((((W × W) × W) × W)) :=
    { toFun := fun p => (((p.2, p.1.2), p.1.1.2), p.1.1.1)
      invFun := fun p => (((p.2, p.1.2), p.1.1.2), p.1.1.1)
      left_inv := by
        rintro ⟨⟨⟨fourth, third⟩, second⟩, first⟩
        rfl
      right_inv := by
        rintro ⟨⟨⟨first, second⟩, third⟩, fourth⟩
        rfl }
  let shear : (W × W) ≃ (W × W) :=
    { toFun := fun pair => (pair.1, pair.1 + pair.2)
      invFun := fun pair => (pair.1, pair.1 + pair.2)
      left_inv := by
        rintro ⟨first, second⟩
        apply Prod.ext
        · rfl
        · change first + (first + second) = second
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      right_inv := by
        rintro ⟨first, second⟩
        apply Prod.ext
        · rfl
        · change first + (first + second) = second
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }
  calc
    _ = ∑ p : ((((W × W) × W) × W)),
          weight p.2 p.1.2 p.1.1.2 p.1.1.1 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ p : ((((W × W) × W) × W)),
          weight p.1.1.1 p.1.1.2 p.1.2 p.2 := by
        simpa [reverse] using
          (Equiv.sum_comp reverse
            (fun p : ((((W × W) × W) × W)) =>
              weight p.1.1.1 p.1.1.2 p.1.2 p.2))
    _ = ∑ first, ∑ second, ∑ third, ∑ fourth,
          weight first second third fourth := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ firstPair : W × W, ∑ thirdPair : W × W,
          weight
            (shear.symm firstPair).1 (shear.symm firstPair).2
            (shear.symm thirdPair).1 (shear.symm thirdPair).2 :=
      sum_four_reindex_pair_equiv shear shear weight
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl

/-- The four-frequency coefficient-and-character summand obtained by
expanding the common-prefix static correlation in Lemma 7.2. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesStaticFourierWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V)
    (first second third fourth :
      HVertex (termOneD1StaticIndex data) V) : ℝ :=
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  let firstLive := termOneD1RoleLiveShift data (shared, left)
  let selectedThird :=
    Eq29.PaperFrequency.termOneK3SourceOfRoles shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      residual
  let thirdLive :=
    eq29ClearedK3TargetPAssemble
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 selectedThird complement
  fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx
        (termOneCreprFin data) 0)
      (MainTheorem.Eq30.rawSplitFrequency data first firstLive) *
    fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx
        (termOneCreprFin data) 0)
      (MainTheorem.Eq30.rawSplitFrequency data second firstLive) *
    fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx
        (termOneCreprFin data) 2)
      (MainTheorem.Eq30.rawSplitFrequency data third thirdLive) *
    fourierCoeff B
      (CommonAmbient.Factor.commonAmbientFactor F idx
        (termOneCreprFin data) 2)
      (MainTheorem.Eq30.rawSplitFrequency data fourth thirdLive) *
    Probability.avg (fun pair : FullSharedPrefixPair e =>
      hCharacter B (fun i => first i + second i) pair.1.1 *
        hCharacter B (fun i => third i + fourth i) pair.1.2)

/-- The common-prefix static correlation in Lemma 7.2 after expanding both
fixed-live squares into four static frequencies. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesStaticFourierKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  ∑ complement : TermOneD1K3ComplementAssignment data V,
    ∑ fourth, ∑ third, ∑ second, ∑ first,
      MainTheorem.Eq30.paperFixedRolesStaticFourierWeight data hb B F shared left residual complement
          first second third fourth

/-- The four-static-frequency kernel in Lemma 7.2 after shearing each pair to
an anchor and its characteristic-two difference. -/
noncomputable def MainTheorem.Eq30.paperFixedRolesStaticAnchorDifferenceKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  ∑ complement : TermOneD1K3ComplementAssignment data V,
    ∑ firstAnchor, ∑ firstDifference, ∑ thirdAnchor, ∑ thirdDifference,
      MainTheorem.Eq30.paperFixedRolesStaticFourierWeight data hb B F shared left residual complement
          firstAnchor (firstAnchor + firstDifference)
          thirdAnchor (thirdAnchor + thirdDifference)

/-- The common-prefix static correlation of Lemma 7.2 equals its four-frequency Fourier kernel
`paperFixedRolesStaticFourierKernel`. -/
theorem MainTheorem.Eq30.paperFixedRolesStaticCorrelation_eq_fourierKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
      MainTheorem.Eq30.paperFixedRolesStaticCorrelation data hb B F shared left residual =
      MainTheorem.Eq30.paperFixedRolesStaticFourierKernel
        data hb B F shared left residual := by
  classical
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  let firstAssignment : FullSharedPrefixPair e →
      HVertex (termOneD1StaticIndex data) V := fun pair => pair.1.1
  let thirdAssignment : FullSharedPrefixPair e →
      HVertex (termOneD1StaticIndex data) V := fun pair => pair.1.2
  let staticFirstCoefficient :
      HVertex (termOneD1StaticIndex data) V → ℝ :=
    fun static =>
      termOneD1FixedStaticRolePrefixCoeff
        data B F static (shared, left)
  let staticThirdLive :
      TermOneD1K3ComplementAssignment data V →
        HVertex (termOneD1LiveIndex data) V :=
    fun complement =>
      eq29ClearedK3TargetPAssemble
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1
        (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6)
          residual)
        complement
  let staticThirdCoefficient
      (complement : TermOneD1K3ComplementAssignment data V) :
      HVertex (termOneD1StaticIndex data) V → ℝ :=
    fun static =>
      fourierCoeff B
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 2 static live)
        (staticThirdLive complement)
  have hexpand
      (complement : TermOneD1K3ComplementAssignment data V) :=
    avg_pair_sq_mul_sq_eq_fourierKernel B hB
      firstAssignment thirdAssignment
      staticFirstCoefficient (staticThirdCoefficient complement)
  unfold MainTheorem.Eq30.paperFixedRolesStaticCorrelation
  change
    (∑ complement : TermOneD1K3ComplementAssignment data V,
      Probability.avg (fun pair : FullSharedPrefixPair e =>
        staticFirstCoefficient (firstAssignment pair) ^ 2 *
          staticThirdCoefficient complement (thirdAssignment pair) ^ 2)) = _
  simp_rw [hexpand]
  dsimp only [staticFirstCoefficient, staticThirdCoefficient]
  simp_rw [fourierCoeff_fixedStaticFirstCoefficient data hb B F shared left]
  simp_rw [fourierCoeff_fixedStaticSplitRowCoeff data B F 2]
  unfold MainTheorem.Eq30.paperFixedRolesStaticFourierKernel
    MainTheorem.Eq30.paperFixedRolesStaticFourierWeight
  rfl

/-- The static four-frequency kernel of Lemma 7.2 equals its anchor/difference form
`paperFixedRolesStaticAnchorDifferenceKernel`, obtained by the characteristic-two pair shear. -/
theorem MainTheorem.Eq30.paperFixedRolesStaticFourierKernel_eq_anchorDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    MainTheorem.Eq30.paperFixedRolesStaticFourierKernel
        data hb B F shared left residual =
      MainTheorem.Eq30.paperFixedRolesStaticAnchorDifferenceKernel
        data hb B F shared left residual := by
  classical
  unfold MainTheorem.Eq30.paperFixedRolesStaticFourierKernel
    MainTheorem.Eq30.paperFixedRolesStaticAnchorDifferenceKernel
  apply Finset.sum_congr rfl
  intro complement _
  rw [sum_four_reverse_f2_pair_shear]

/-- After the characteristic-two pair shear, reindexing the anchor fiber by
its semantic static coordinate makes the second raw frequency the fiber over
the summed anchor and difference. -/
theorem MainTheorem.Eq30.semanticFrequencyPairShear_symm_second_fiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor difference : data.source.simultaneousStaticIndex A → V) :
    ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal live).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live anchor, difference)).2 =
      MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal live (anchor + difference) := by
  unfold MainTheorem.Eq30.semanticFrequencyPairShearEquiv
  dsimp only
  apply congrArg
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal live)
  simp

/-- Reindex both semantic anchor/difference pairs back to the two ordered
raw-frequency pairs in their fixed semantic-live fibers. This is the
four-frequency change of variables used in Lemma 7.2. -/
theorem MainTheorem.Eq30.sum_four_semanticAnchorDifference_eq_frequencyPairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstLive thirdLive : HVertex data.source.simultaneousLiveIndex V)
    (weight :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive →
        MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive →
          MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive →
            MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive → ℝ) :
    (∑ firstAnchor, ∑ firstDifference, ∑ thirdAnchor, ∑ thirdDifference,
      weight
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive firstAnchor)
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive (firstAnchor + firstDifference))
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive thirdAnchor)
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive (thirdAnchor + thirdDifference))) =
      ∑ first₁, ∑ first₂, ∑ third₁, ∑ third₂,
        weight first₁ first₂ third₁ third₂ := by
  let firstEquiv :=
    (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal firstLive).trans
      (Equiv.prodCongr
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive).symm
        (Equiv.refl _))
  let thirdEquiv :=
    (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal thirdLive).trans
      (Equiv.prodCongr
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive).symm
        (Equiv.refl _))
  have hfirstFirst (anchor difference :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      (firstEquiv.symm (anchor, difference)).1 =
        MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive anchor := by
    change
      ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal firstLive).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive anchor, difference)).1 = _
    rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]
  have hfirstSecond (anchor difference :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      (firstEquiv.symm (anchor, difference)).2 =
        MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive (anchor + difference) := by
    change
      ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal firstLive).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal firstLive anchor, difference)).2 = _
    exact MainTheorem.Eq30.semanticFrequencyPairShear_symm_second_fiber
      data hnormal firstLive anchor difference
  have hthirdFirst (anchor difference :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      (thirdEquiv.symm (anchor, difference)).1 =
        MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive anchor := by
    change
      ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal thirdLive).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive anchor, difference)).1 = _
    rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]
  have hthirdSecond (anchor difference :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      (thirdEquiv.symm (anchor, difference)).2 =
        MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive (anchor + difference) := by
    change
      ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal thirdLive).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal thirdLive anchor, difference)).2 = _
    exact MainTheorem.Eq30.semanticFrequencyPairShear_symm_second_fiber
      data hnormal thirdLive anchor difference
  rw [sum_four_reindex_pair_equiv firstEquiv thirdEquiv]
  simp only [Fintype.sum_prod_type]
  simp_rw [hfirstFirst, hfirstSecond, hthirdFirst, hthirdSecond]

/-- After reindexing the anchor by its semantic static coordinate, the first
inverse-sheared complete raw frequency is the transported anchor. -/
theorem MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_first
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor difference : data.source.simultaneousStaticIndex A → V) :
    let pair :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live anchor, difference)
    MainTheorem.Eq30.rawSplitFrequency
        data pair.1.1.1 pair.1.1.2 =
      MainTheorem.Eq30.rawSplitFrequency data
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live anchor).1.1
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live anchor).1.2 := by
  dsimp only
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]

/-- After reindexing the anchor by its semantic static coordinate, the second
inverse-sheared complete raw frequency is the transported anchor plus
difference. -/
theorem MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_second
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor difference : data.source.simultaneousStaticIndex A → V) :
    let pair :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live anchor, difference)
    MainTheorem.Eq30.rawSplitFrequency
        data pair.2.1.1 pair.2.1.2 =
      MainTheorem.Eq30.rawSplitFrequency data
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live (anchor + difference)).1.1
        (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
          data hnormal live (anchor + difference)).1.2 := by
  dsimp only
  rw [MainTheorem.Eq30.semanticFrequencyPairShear_symm_second_fiber]

/-- Reindex both anchor/difference coefficient pairs, with an arbitrary joint kernel. This is
the four-frequency coefficient part of the support reindexing in Lemma 7.2 with the shared
`(W,Y,D)` frequency fixed. -/
theorem MainTheorem.Eq30.sum_four_semanticAnchorDifference_coefficients
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V)
    (firstCoefficient thirdCoefficient :
      HVertex (Fin (Fintype.card data.form18BasisIndex)) V → ℝ)
    (kernel :
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) →
      (data.source.simultaneousStaticIndex A → V) → ℝ) :
    (∑ firstAnchor, ∑ firstDifference, ∑ thirdAnchor, ∑ thirdDifference,
      let firstPair :=
        (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
          data hnormal firstLive).symm
          (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal firstLive firstAnchor, firstDifference)
      let thirdPair :=
        (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
          data hnormal thirdLive).symm
          (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal thirdLive thirdAnchor, thirdDifference)
      firstCoefficient
            (MainTheorem.Eq30.rawSplitFrequency
              data firstPair.1.1.1 firstPair.1.1.2) *
          firstCoefficient
            (MainTheorem.Eq30.rawSplitFrequency
              data firstPair.2.1.1 firstPair.2.1.2) *
        thirdCoefficient
          (MainTheorem.Eq30.rawSplitFrequency
            data thirdPair.1.1.1 thirdPair.1.1.2) *
      thirdCoefficient
          (MainTheorem.Eq30.rawSplitFrequency
            data thirdPair.2.1.1 thirdPair.2.1.2) *
        kernel firstAnchor firstDifference thirdAnchor thirdDifference) =
      ∑ firstAnchor, ∑ firstDifference, ∑ thirdAnchor, ∑ thirdDifference,
        firstCoefficient
              (MainTheorem.Eq30.rawSplitFrequency data
                (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                  data hnormal firstLive firstAnchor).1.1
                (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                  data hnormal firstLive firstAnchor).1.2) *
            firstCoefficient
              (MainTheorem.Eq30.rawSplitFrequency data
                (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                  data hnormal firstLive
                    (firstAnchor + firstDifference)).1.1
                (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                  data hnormal firstLive
                    (firstAnchor + firstDifference)).1.2) *
          thirdCoefficient
            (MainTheorem.Eq30.rawSplitFrequency data
              (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                data hnormal thirdLive thirdAnchor).1.1
              (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                data hnormal thirdLive thirdAnchor).1.2) *
        thirdCoefficient
            (MainTheorem.Eq30.rawSplitFrequency data
              (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                data hnormal thirdLive
                  (thirdAnchor + thirdDifference)).1.1
              (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
                data hnormal thirdLive
                  (thirdAnchor + thirdDifference)).1.2) *
          kernel firstAnchor firstDifference thirdAnchor thirdDifference := by
  apply Finset.sum_congr rfl
  intro firstAnchor _
  apply Finset.sum_congr rfl
  intro firstDifference _
  apply Finset.sum_congr rfl
  intro thirdAnchor _
  apply Finset.sum_congr rfl
  intro thirdDifference _
  dsimp only
  rw [MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_first
    data hnormal firstLive firstAnchor firstDifference]
  rw [MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_second
    data hnormal firstLive firstAnchor firstDifference]
  rw [MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_first
    data hnormal thirdLive thirdAnchor thirdDifference]
  rw [MainTheorem.Eq30.rawSplitFrequency_pairShear_symm_second
    data hnormal thirdLive thirdAnchor thirdDifference]


end Grassmann.Pseudorandom
