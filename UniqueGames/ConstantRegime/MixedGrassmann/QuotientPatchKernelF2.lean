import UniqueGames.ConstantRegime.MixedGrassmann.AffineMapKernelF2

/-!
# Surjective F2 quotient-patch kernel collisions

This file finishes the F2 quotient-patch collision input.  The counting
argument is deliberately linear-algebraic rather than formula-based: for a fixed
nonzero displacement `d`, choose a binary linear functional `f` with `f d = 1`.  If a surjective
linear map `L` kills `d`, then

`(L, y) ↦ L + f ⊗ y`

injects the bad maps times the target space into all surjective maps.  Hence the bad density
among surjective maps is at most `1 / |F_2^r|`, which is stronger than the public
`2 / 2^r` collision budget.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

/-- The linear map represented by binary matrix rows. -/
def binaryMatrixEvalLinear {m r : ℕ} (rows : BinaryMatrixRows m r) :
    AffineLabelSpace 2 m →ₗ[ZMod 2] SmallLabelSpace 2 r where
  toFun x := fun j => ∑ i : Fin m, rows j i * x i
  map_add' x y := by
    ext j
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp]
theorem binaryMatrixEvalLinear_apply
    {m r : ℕ} (rows : BinaryMatrixRows m r)
    (x : AffineLabelSpace 2 m) (j : Fin r) :
    binaryMatrixEvalLinear rows x j = ∑ i : Fin m, rows j i * x i := rfl

@[simp]
theorem binaryMatrixLinearEval_eq_evalLinear
    {m r : ℕ} (d : AffineLabelSpace 2 m) (rows : BinaryMatrixRows m r) :
    binaryMatrixLinearEval d rows = binaryMatrixEvalLinear rows d := by
  rfl

/-- A binary row as a linear functional on the large label space. -/
def binaryProbeLinear {m : ℕ} (probe : AffineLabelSpace 2 m) :
    AffineLabelSpace 2 m →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i : Fin m, probe i * x i
  map_add' x y := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp]
theorem binaryProbeLinear_apply
    {m : ℕ} (probe x : AffineLabelSpace 2 m) :
    binaryProbeLinear probe x = ∑ i : Fin m, probe i * x i := rfl

theorem exists_binaryProbeLinear_eq_one
    {m : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    ∃ probe : AffineLabelSpace 2 m, binaryProbeLinear probe d = 1 := by
  rcases binaryRowDotLinear_surjective_of_ne_zero hd 1 with ⟨probe, hprobe⟩
  refine ⟨probe, ?_⟩
  simpa [binaryProbeLinear_apply, binaryRowDotLinear_apply, mul_comm] using hprobe

/-- Add the rank-one matrix `y ⊗ probe` to a row matrix. -/
def binaryMatrixRankOneUpdate
    {m r : ℕ} (probe : AffineLabelSpace 2 m)
    (rows : BinaryMatrixRows m r) (y : SmallLabelSpace 2 r) :
    BinaryMatrixRows m r :=
  fun j i => rows j i + y j * probe i

@[simp]
theorem binaryMatrixRankOneUpdate_apply
    {m r : ℕ} (probe : AffineLabelSpace 2 m)
    (rows : BinaryMatrixRows m r) (y : SmallLabelSpace 2 r)
    (j : Fin r) (i : Fin m) :
    binaryMatrixRankOneUpdate probe rows y j i = rows j i + y j * probe i := rfl

theorem binaryMatrixEvalLinear_rankOneUpdate
    {m r : ℕ} (probe : AffineLabelSpace 2 m)
    (rows : BinaryMatrixRows m r) (y : SmallLabelSpace 2 r)
    (x : AffineLabelSpace 2 m) :
    binaryMatrixEvalLinear (binaryMatrixRankOneUpdate probe rows y) x =
      binaryMatrixEvalLinear rows x + (binaryProbeLinear probe x) • y := by
  ext j
  simp only [binaryMatrixEvalLinear_apply, binaryMatrixRankOneUpdate_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, binaryProbeLinear_apply]
  calc
    (∑ x_1 : Fin m, (rows j x_1 + y j * probe x_1) * x x_1)
        = ∑ x_1 : Fin m,
            (rows j x_1 * x x_1 + (y j * probe x_1) * x x_1) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ x_1 : Fin m, rows j x_1 * x x_1) +
          ∑ x_1 : Fin m, (y j * probe x_1) * x x_1 := by
          rw [Finset.sum_add_distrib]
    _ = (∑ x_1 : Fin m, rows j x_1 * x x_1) +
          ∑ x_1 : Fin m, y j * (probe x_1 * x x_1) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ x_1 : Fin m, rows j x_1 * x x_1) +
          y j * ∑ x_1 : Fin m, probe x_1 * x x_1 := by
          rw [Finset.mul_sum]
    _ = (∑ x_1 : Fin m, rows j x_1 * x x_1) +
          (∑ x_1 : Fin m, probe x_1 * x x_1) * y j := by
          ring
    _ = (∑ i : Fin m, rows j i * x i) +
          (∑ i : Fin m, probe i * x i) * y j := by
          rfl

theorem binaryMatrixLinearEval_rankOneUpdate_of_zero
    {m r : ℕ} {d probe : AffineLabelSpace 2 m}
    {rows : BinaryMatrixRows m r} {y : SmallLabelSpace 2 r}
    (hrows : binaryMatrixLinearEval d rows = 0)
    (hprobe : binaryProbeLinear probe d = 1) :
    binaryMatrixLinearEval d (binaryMatrixRankOneUpdate probe rows y) = y := by
  have hrows' : binaryMatrixEvalLinear rows d = 0 := by
    simpa using hrows
  calc
    binaryMatrixLinearEval d (binaryMatrixRankOneUpdate probe rows y)
        = binaryMatrixEvalLinear (binaryMatrixRankOneUpdate probe rows y) d := by
          rfl
    _ = binaryMatrixEvalLinear rows d + (binaryProbeLinear probe d) • y := by
          rw [binaryMatrixEvalLinear_rankOneUpdate]
    _ = y := by
          simp [hrows', hprobe]

theorem binaryMatrixRankOneUpdate_surjective_of_surjective_of_zero
    {m r : ℕ} {d probe : AffineLabelSpace 2 m}
    {rows : BinaryMatrixRows m r} {y : SmallLabelSpace 2 r}
    (hrows_surj : Function.Surjective (binaryMatrixEvalLinear rows))
    (hrows_zero : binaryMatrixLinearEval d rows = 0)
    (hprobe : binaryProbeLinear probe d = 1) :
    Function.Surjective
      (binaryMatrixEvalLinear (binaryMatrixRankOneUpdate probe rows y)) := by
  intro z
  rcases hrows_surj z with ⟨x, hx⟩
  let c : ZMod 2 := binaryProbeLinear probe x
  let x' : AffineLabelSpace 2 m := x - c • d
  have hrows_d : binaryMatrixEvalLinear rows d = 0 := by
    simpa using hrows_zero
  have hprobe_x' : binaryProbeLinear probe x' = 0 := by
    change binaryProbeLinear probe (x - c • d) = 0
    rw [map_sub, map_smul, hprobe]
    rw [smul_eq_mul, mul_one]
    dsimp [c]
    exact sub_self _
  have hrows_x' : binaryMatrixEvalLinear rows x' = z := by
    change binaryMatrixEvalLinear rows (x - c • d) = z
    rw [map_sub, map_smul, hrows_d]
    rw [hx]
    exact sub_zero _
  refine ⟨x', ?_⟩
  rw [binaryMatrixEvalLinear_rankOneUpdate, hrows_x', hprobe_x']
  simp

/-- Surjective binary matrices, as rows. -/
abbrev SurjectiveBinaryMatrixRows (m r : ℕ) :=
  {rows : BinaryMatrixRows m r // Function.Surjective (binaryMatrixEvalLinear rows)}

/-- Surjective binary matrices that kill a fixed displacement. -/
abbrev BadSurjectiveBinaryMatrixRows
    (m r : ℕ) (d : AffineLabelSpace 2 m) :=
  {rows : SurjectiveBinaryMatrixRows m r // binaryMatrixLinearEval d rows.1 = 0}

/-- The rank-one injection used to count bad surjective matrices. -/
def badSurjectiveBinaryMatrixRowsRankOne
    {m r : ℕ} {d probe : AffineLabelSpace 2 m}
    (hprobe : binaryProbeLinear probe d = 1)
    (p : BadSurjectiveBinaryMatrixRows m r d × SmallLabelSpace 2 r) :
    SurjectiveBinaryMatrixRows m r where
  val := binaryMatrixRankOneUpdate probe p.1.1.1 p.2
  property :=
    binaryMatrixRankOneUpdate_surjective_of_surjective_of_zero
      p.1.1.2 p.1.2 hprobe

theorem badSurjectiveBinaryMatrixRowsRankOne_injective
    {m r : ℕ} {d probe : AffineLabelSpace 2 m}
    (hprobe : binaryProbeLinear probe d = 1) :
    Function.Injective
      (badSurjectiveBinaryMatrixRowsRankOne
        (m := m) (r := r) (d := d) (probe := probe) hprobe) := by
  intro p q hpq
  rcases p with ⟨bp, yp⟩
  rcases q with ⟨bq, yq⟩
  rcases bp with ⟨sp, hsp_zero⟩
  rcases bq with ⟨sq, hsq_zero⟩
  rcases sp with ⟨rowsp, hsp_surj⟩
  rcases sq with ⟨rowsq, hsq_surj⟩
  have hrows_update :
      binaryMatrixRankOneUpdate probe rowsp yp =
        binaryMatrixRankOneUpdate probe rowsq yq := by
    exact congrArg Subtype.val hpq
  have hy : yp = yq := by
    have heval :
        binaryMatrixLinearEval d (binaryMatrixRankOneUpdate probe rowsp yp) =
          binaryMatrixLinearEval d (binaryMatrixRankOneUpdate probe rowsq yq) := by
      rw [hrows_update]
    rw [binaryMatrixLinearEval_rankOneUpdate_of_zero hsp_zero hprobe,
      binaryMatrixLinearEval_rankOneUpdate_of_zero hsq_zero hprobe] at heval
    exact heval
  have hrows : rowsp = rowsq := by
    ext j i
    have hcoord := congrFun (congrFun hrows_update j) i
    rw [hy] at hcoord
    exact add_right_cancel hcoord
  subst hy
  subst hrows
  rfl

theorem surjectiveBinaryMatrixRows_bad_card_mul_target_le
    {m r : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Fintype.card (BadSurjectiveBinaryMatrixRows m r d) *
        Fintype.card (SmallLabelSpace 2 r) ≤
      Fintype.card (SurjectiveBinaryMatrixRows m r) := by
  classical
  rcases exists_binaryProbeLinear_eq_one hd with ⟨probe, hprobe⟩
  have hcard :=
    Fintype.card_le_of_injective
      (badSurjectiveBinaryMatrixRowsRankOne
        (m := m) (r := r) (d := d) (probe := probe) hprobe)
      (badSurjectiveBinaryMatrixRowsRankOne_injective
        (m := m) (r := r) (d := d) (probe := probe) hprobe)
  simpa [Fintype.card_prod] using hcard

theorem surjectiveBinaryMatrixRows_kernel_avg_le_inv_card
    {m r : ℕ} [Nonempty (SurjectiveBinaryMatrixRows m r)]
    {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if binaryMatrixLinearEval d rows.1 = 0 then (1 : ℝ) else 0) ≤
      1 / (Fintype.card (SmallLabelSpace 2 r) : ℝ) := by
  classical
  let Bad := BadSurjectiveBinaryMatrixRows m r d
  let Surj := SurjectiveBinaryMatrixRows m r
  let Target := SmallLabelSpace 2 r
  have hfilter :
      ((Finset.univ : Finset Surj).filter
          (fun rows : Surj => binaryMatrixLinearEval d rows.1 = 0)).card =
        Fintype.card Bad := by
    rw [Fintype.card_subtype]
  have hcard_nat :
      Fintype.card Bad * Fintype.card Target ≤ Fintype.card Surj := by
    simpa [Bad, Surj, Target] using
      surjectiveBinaryMatrixRows_bad_card_mul_target_le (m := m) (r := r) hd
  have hcard_real :
      (Fintype.card Bad : ℝ) * (Fintype.card Target : ℝ) ≤
        (Fintype.card Surj : ℝ) := by
    exact_mod_cast hcard_nat
  have hSurj_pos : 0 < (Fintype.card Surj : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Surj))
  have hTarget_pos : 0 < (Fintype.card Target : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Target))
  rw [Probability.avg_dite_indicator, hfilter]
  rw [div_le_iff₀ hSurj_pos]
  have hrewrite :
      1 / (Fintype.card (SmallLabelSpace 2 r) : ℝ) *
          (Fintype.card Surj : ℝ) =
        (Fintype.card Surj : ℝ) / (Fintype.card Target : ℝ) := by
    ring
  rw [hrewrite]
  rw [le_div_iff₀ hTarget_pos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hcard_real

theorem surjectiveBinaryMatrixRows_kernel_avg_le_inv_pow
    {m r : ℕ} [Nonempty (SurjectiveBinaryMatrixRows m r)]
    {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if binaryMatrixLinearEval d rows.1 = 0 then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ r := by
  simpa using
    surjectiveBinaryMatrixRows_kernel_avg_le_inv_card
      (m := m) (r := r) hd

theorem affineMapData_eval_surjective_iff_rows_surjective
    {m r : ℕ} (A : AffineMapData 2 m r) :
    Function.Surjective A.eval ↔
      Function.Surjective (binaryMatrixEvalLinear A.lin) := by
  constructor
  · intro h y
    rcases h (y + A.shift) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    ext j
    have hj := congrFun hx j
    have hj' :
        (∑ i : Fin m, A.lin j i * x i) + A.shift j = y j + A.shift j := by
      simpa [AffineMapData.eval, Pi.add_apply] using hj
    exact add_right_cancel hj'
  · intro h y
    rcases h (y - A.shift) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    ext j
    have hj := congrFun hx j
    have hj' : (∑ i : Fin m, A.lin j i * x i) = y j - A.shift j := by
      simpa [Pi.sub_apply] using hj
    rw [AffineMapData.eval, hj']
    simp

/-- Quotient patches are surjective binary row matrices together with a shift. -/
def quotientPatchEquivSurjectiveRowsProd (m r : ℕ) :
    QuotientPatch 2 m r ≃
      SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r :=
  { toFun := fun (patch : QuotientPatch 2 m r) =>
      (⟨patch.data.lin,
        (affineMapData_eval_surjective_iff_rows_surjective patch.data).mp patch.surj⟩,
        patch.data.shift),
    invFun := fun (p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r) =>
      { data := ⟨p.1.1, p.2⟩
        surj :=
          (affineMapData_eval_surjective_iff_rows_surjective ⟨p.1.1, p.2⟩).mpr
            p.1.2 },
    left_inv := by
      intro (patch : QuotientPatch 2 m r)
      cases patch
      rfl,
    right_inv := by
      intro (p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r)
      rcases p with ⟨rows, shift⟩
      rcases rows with ⟨rows, hrows⟩
      rfl }

@[simp]
theorem affineMapData_linearEval_eq_binaryMatrixLinearEval
    {m r : ℕ} (A : AffineMapData 2 m r) (d : AffineLabelSpace 2 m) :
    A.linearEval d = binaryMatrixLinearEval d A.lin := by
  rfl

theorem quotientPatchKernelCollisionMass_eq_surjectiveRows_avg
    (m r : ℕ) (d : AffineLabelSpace 2 m) :
    quotientPatchKernelCollisionMass 2 m r d =
      Probability.avg (fun rows : SurjectiveBinaryMatrixRows m r =>
        if binaryMatrixLinearEval d rows.1 = 0 then (1 : ℝ) else 0) := by
  classical
  let e := quotientPatchEquivSurjectiveRowsProd m r
  have hequiv :
      quotientPatchKernelCollisionMass 2 m r d =
        Probability.avg (fun p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r =>
          if binaryMatrixLinearEval d p.1.1 = 0 then (1 : ℝ) else 0) := by
    unfold quotientPatchKernelCollisionMass
    refine avg_equiv e
      (fun patch : QuotientPatch 2 m r =>
        if patch.data.linearEval d = 0 then (1 : ℝ) else 0)
      (fun p : SurjectiveBinaryMatrixRows m r × SmallLabelSpace 2 r =>
        if binaryMatrixLinearEval d p.1.1 = 0 then (1 : ℝ) else 0)
      ?_
    intro patch
    change (if (binaryMatrixEvalLinear patch.data.lin) d = 0 then (1 : ℝ) else 0) =
      if (binaryMatrixEvalLinear patch.data.lin) d = 0 then (1 : ℝ) else 0
    rfl
  rw [hequiv]
  exact mixedGrassmann_avg_prod_ignore_right
    (fun rows : SurjectiveBinaryMatrixRows m r =>
      if binaryMatrixLinearEval d rows.1 = 0 then (1 : ℝ) else 0)

theorem quotientPatchKernelCollisionMassF2_le_inv_pow
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    quotientPatchKernelCollisionMass 2 m r d ≤ 1 / (2 : ℝ) ^ r := by
  classical
  have : Nonempty (SurjectiveBinaryMatrixRows m r) := by
    rcases (inferInstance : Nonempty (QuotientPatch 2 m r)) with ⟨patch⟩
    exact ⟨(quotientPatchEquivSurjectiveRowsProd m r patch).1⟩
  rw [quotientPatchKernelCollisionMass_eq_surjectiveRows_avg]
  exact surjectiveBinaryMatrixRows_kernel_avg_le_inv_pow (m := m) (r := r) hd

theorem quotientPatchKernelCollisionMassF2_le_binaryBudget
    {m r : ℕ} [Nonempty (QuotientPatch 2 m r)]
    {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    quotientPatchKernelCollisionMass 2 m r d ≤
      binaryQuotientCollisionBudgetF2 r := by
  have h := quotientPatchKernelCollisionMassF2_le_inv_pow (m := m) (r := r) hd
  have hden_pos : 0 < (2 : ℝ) ^ r := by
    positivity
  calc
    quotientPatchKernelCollisionMass 2 m r d ≤ 1 / (2 : ℝ) ^ r := h
    _ ≤ binaryQuotientCollisionBudgetF2 r := by
          unfold binaryQuotientCollisionBudgetF2
          rw [div_le_div_iff₀ hden_pos hden_pos]
          norm_num

/-- Binary quotient-patch kernel collision budget, with the public `2 / 2^r` constant. -/
theorem quotientPatchKernelCollisionBoundF2
    (r : ℕ) :
    QuotientPatchKernelCollisionBound 2 r (binaryQuotientCollisionBudgetF2 r) := by
  refine ⟨binaryQuotientCollisionBudgetF2_nonneg r, ?_⟩
  intro m hQ d hd
  exact quotientPatchKernelCollisionMassF2_le_binaryBudget (m := m) (r := r) hd

/-- Sampler-facing binary quotient-patch collision bound. -/
theorem quotientPatchCollisionBoundF2
    (r : ℕ) :
    QuotientPatchCollisionBound.{u, v} 2 r (binaryQuotientCollisionBudgetF2 r) :=
  quotientPatchCollisionBoundF2_of_kernelCollisionBudget
    (quotientPatchKernelCollisionBoundF2 r)

namespace MixedGrassmannUG

variable {Labeling : Type*} (M : MixedGrassmannUG Labeling)

/--
Object-level singleton soundness with the concrete binary quotient-patch sampler.

This removes the remaining quotient-collision hypothesis from the binary singleton route: the
collision budget is supplied by the rank-one counting theorem above.
-/
theorem value_le_constantGap_of_singletonProjection_binaryQuotientPatch
    {D r : ℕ} {G : AffineProjectionOuter.{u, v} 2 D}
    [Nonempty (QuotientPatch 2 G.b r)]
    {s τP K γ : ℝ}
    (hr : 4 ≤ r)
    (hs : s ≤ 1 / 8)
    (hwP : M.wP = 1 / (4 * (1 + K)))
    (hwL : M.wL = (1 - 1 / (4 * (1 + K))) / 2)
    (hwR : M.wR = (1 - 1 / (4 * (1 + K))) / 2)
    (hK0 : 0 ≤ K)
    (hτP0 : 0 ≤ τP) (hτP1 : τP ≤ 1)
    (hτgap : τP ≤ 1 / 2 + γ)
    (hγ : γ ≤ 1 / 4)
    (hleftOne : ∀ ℓ : Labeling, M.leftConsistencyValue ℓ ≤ 1)
    (hrightOne : ∀ ℓ : Labeling, M.rightConsistencyValue ℓ ≤ 1)
    (houterSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hdecoded :
      ∀ ℓ : Labeling,
        ∃ leftDecoded rightDecoded : AffineProjectionQuotientEdge G r → SmallLabelSpace 2 r,
        ∃ labU : G.LeftLabeling,
        ∃ labV : G.RightLabeling,
          M.projectionValue ℓ ≤
              τP + (1 - τP) *
                CompatibleEdgeMass.weightedMass
                  (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
                  (AffineProjectionQuotientEdge.singletonProjectionCompatible
                    leftDecoded rightDecoded)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonLeftMiss leftDecoded labU)
            ≤ K * (1 - M.leftConsistencyValue ℓ)
            ∧
          CompatibleEdgeMass.weightedMass
              (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
              (AffineProjectionQuotientEdge.singletonRightMiss rightDecoded labV)
            ≤ K * (1 - M.rightConsistencyValue ℓ)) :
    ∀ ℓ : Labeling, M.value ℓ ≤ 1 - 3 * M.wP / 16 := by
  exact M.value_le_constantGap_of_singletonProjection_binaryCollisionBudget
    (G := G) (r := r)
    (quotientPatchCollisionBoundF2 r)
    hr hs hwP hwL hwR hK0 hτP0 hτP1 hτgap hγ
    hleftOne hrightOne houterSound hdecoded

end MixedGrassmannUG

end

end UniqueGames.ConstantRegime
