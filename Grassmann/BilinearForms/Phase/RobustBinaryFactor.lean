import Grassmann.BilinearForms.Phase.TopDerivative
import Grassmann.BilinearForms.Phase.CompatibleRounding
import Grassmann.BilinearForms.Phase.SystemTopTensor

/-!
# Robust binary-factor top tensors

This file classifies top tensors in Phase H of the robust generalized-cross theorem (the phase
letters are explained in `Grassmann.BilinearForms.MainTheorem`) without assuming that the ruling
phases of the nearby cross have the same bounded degree as the rounded global phase; that
assumption fails in general. The comparison phase may be arbitrary: only its invariance along
the kernel of one binary functional is used. The file treats row sketches, column sketches and
mixed crosses in turn, and ends with the classification for an arbitrary generalized cross and
the transfer of a hyperplane from the cross's phase kernel to the model's (Phase I).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Multiplicative differentiation increases the squared distance between two phases by at
most four. -/
theorem phaseL2DistanceSq_derivative_le_four
    {G : Type*} [Fintype G] [Nonempty G] [AddCommGroup G]
    (f ψ : G → Circle) (h : G) :
    phaseL2DistanceSq (multiplicativeDerivative h f) (multiplicativeDerivative h ψ) ≤
      4 * phaseL2DistanceSq f ψ := by
  rw [← phaseL2DistanceSq_mul_inv_one]
  rw [show
    (fun x => multiplicativeDerivative h f x * (multiplicativeDerivative h ψ x)⁻¹) =
      multiplicativeDerivative h (fun x => f x * (ψ x)⁻¹) by
    funext x
    simp [multiplicativeDerivative, mul_comm, mul_left_comm, mul_assoc]]
  calc
    phaseL2DistanceSq
        (multiplicativeDerivative h (fun x => f x * (ψ x)⁻¹)) (fun _ => 1) ≤
        4 * phaseL2DistanceSq (fun x => f x * (ψ x)⁻¹) (fun _ => 1) :=
      phaseL2DistanceSq_derivative_one_le (fun x => f x * (ψ x)⁻¹) h
    _ = 4 * phaseL2DistanceSq f ψ := by
      rw [phaseL2DistanceSq_mul_inv_one]

/-- A degree-`k` phase sufficiently close to an `h`-invariant comparison phase has trivial
derivative in direction `h`. No degree assumption is made on the comparison phase. -/
theorem multiplicativeDerivative_eq_one_of_close_to_invariant
    {V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ target : V → Circle)
    (hdegree : PhaseDegreeAtMost k ψ) (h : V)
    (hinvariant : ∀ x, target (x + h) = target x)
    (hseparate : 4 * phaseL2DistanceSq ψ target <
      phaseSeparationThresholdSq (k - 1))
    (htwo : 4 * phaseL2DistanceSq ψ target < 2) :
    multiplicativeDerivative h ψ = fun _ => 1 := by
  have htargetDerivative : multiplicativeDerivative h target = fun _ => 1 := by
    funext x
    simp [multiplicativeDerivative, hinvariant x]
  have hderivativeBound := phaseL2DistanceSq_derivative_le_four ψ target h
  rw [htargetDerivative] at hderivativeBound
  have hderivativeSeparate :
      phaseL2DistanceSq (multiplicativeDerivative h ψ) (fun _ => 1) <
        phaseSeparationThresholdSq (k - 1) :=
    hderivativeBound.trans_lt hseparate
  have hderivativeTwo :
      phaseL2DistanceSq (multiplicativeDerivative h ψ) (fun _ => 1) < 2 :=
    hderivativeBound.trans_lt htwo
  have hdegreeDerivative :
      PhaseDegreeAtMost (k - 1) (multiplicativeDerivative h ψ) := by
    have hkEq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [← hkEq] at hdegree
    exact hdegree.derivative h
  obtain ⟨c, hc⟩ := phaseDegreeAtMost_constant_of_close
    (k - 1) (multiplicativeDerivative h ψ) hdegreeDerivative hderivativeSeparate
  have hself : h + h = 0 := by
    calc
      h + h = (2 : F2) • h := (two_smul F2 h).symm
      _ = (0 : F2) • h := by rw [show (2 : F2) = 0 by decide]
      _ = 0 := zero_smul F2 h
  have hcSquare : c * c = 1 := by
    have hproduct :
        multiplicativeDerivative h ψ (0 + h) * multiplicativeDerivative h ψ 0 = 1 := by
      unfold multiplicativeDerivative
      rw [add_assoc, hself, add_zero]
      simp
    rw [congrFun hc (0 + h), congrFun hc 0] at hproduct
    exact hproduct
  have hcSquareComplex : (c : ℂ) * (c : ℂ) = 1 :=
    congrArg Subtype.val hcSquare
  rcases mul_self_eq_one_iff.mp hcSquareComplex with hcOne | hcNeg
  · have hcEqOne : c = 1 := by
      apply Circle.coe_injective
      exact hcOne
    rw [hc, hcEqOne]
  · have hcEqNeg : c = -1 := by
      apply Circle.coe_injective
      exact hcNeg
    rw [hc, hcEqNeg] at hderivativeTwo
    unfold phaseL2DistanceSq at hderivativeTwo
    rw [Probability.avg_const] at hderivativeTwo
    norm_num at hderivativeTwo

/-- A multilinear form that vanishes whenever one input lies in the kernel of a nonzero
binary functional is a scalar multiple of that functional's pure power. -/
theorem MultilinearMap.eq_smul_linearPurePower_of_vanish_on_ker
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ}
    (T : ((Fin k → V) →ₘₗ[F2] F2))
    (v : V →ₗ[F2] F2) (hv : v ≠ 0)
    (hvanish : ∀ directions i, v (directions i) = 0 → T directions = 0) :
    ∃ c : F2, T = c • linearPurePower k v := by
  have hex : ∃ x : V, v x ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext x
    exact h x
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀One : v x₀ = 1 := (f2_eq_zero_or_one (v x₀)).resolve_left hx₀
  refine ⟨T (fun _ => x₀), ?_⟩
  ext directions
  rw [smul_apply, linearPurePower_apply]
  by_cases hzero : ∃ i, v (directions i) = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [hvanish directions i hi]
    have hproduct : ∏ j, v (directions j) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hproduct]
    simp
  · push Not at hzero
    have hdir : ∀ i, v (directions i) = 1 := by
      intro i
      exact (f2_eq_zero_or_one (v (directions i))).resolve_left (hzero i)
    let replace (s : Finset (Fin k)) : Fin k → V :=
      fun i => if i ∈ s then x₀ else directions i
    have hreplace (s : Finset (Fin k)) : T (replace s) = T directions := by
      induction s using Finset.induction_on with
      | empty =>
          simp [replace]
      | @insert i s hi ih =>
          have hkernel : v (directions i + x₀) = 0 := by
            rw [map_add, hdir i, hx₀One]
            decide
          have hzeroTerm :
              T (Function.update (replace s) i (directions i + x₀)) = 0 := by
            apply hvanish _ i
            simp [hkernel]
          have hold : Function.update (replace s) i (directions i) = replace s := by
            funext j
            by_cases hji : j = i
            · subst j
              simp [replace, hi]
            · simp [replace, hji]
          have hnew : Function.update (replace s) i x₀ = replace (insert i s) := by
            funext j
            by_cases hji : j = i
            · subst j
              simp [replace]
            · simp [replace, hji]
          have hadd := T.map_update_add (replace s) i (directions i) x₀
          rw [hzeroTerm, hold, hnew] at hadd
          have heq : T (replace s) = T (replace (insert i s)) :=
            eq_of_add_eq_zero_f2 hadd.symm
          exact heq.symm.trans ih
    have huniv : replace Finset.univ = fun _ => x₀ := by
      funext i
      simp [replace]
    have hvalue := hreplace Finset.univ
    rw [huniv] at hvalue
    rw [← hvalue]
    simp [hdir]

/-- Robust Phase H binary-factor classification. A bounded-degree phase close enough to an
arbitrary phase factoring through one nonzero binary functional has highest tensor zero or
the pure power of that functional. The comparison factor itself need not have bounded degree. -/
theorem topDerivativeMultilinear_eq_zero_or_purePower_of_close_to_binaryFactor
    {V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hdegree : PhaseDegreeAtMost k ψ)
    (η : F2 → Circle) (v : V →ₗ[F2] F2) (hv : v ≠ 0)
    (hseparate : 4 * phaseL2DistanceSq ψ (pullbackPhase v.toAddMonoidHom η) <
      phaseSeparationThresholdSq (k - 1))
    (htwo : 4 * phaseL2DistanceSq ψ (pullbackPhase v.toAddMonoidHom η) < 2) :
    topDerivativeMultilinear hk ψ hdegree = 0 ∨
      topDerivativeMultilinear hk ψ hdegree = linearPurePower k v := by
  classical
  let T := topDerivativeMultilinear hk ψ hdegree
  obtain ⟨c, hc⟩ := MultilinearMap.eq_smul_linearPurePower_of_vanish_on_ker T v hv
    (by
      intro directions i hi
      have hinvariant : ∀ x,
          pullbackPhase v.toAddMonoidHom η (x + directions i) =
            pullbackPhase v.toAddMonoidHom η x := by
        intro x
        simp [pullbackPhase, map_add, hi]
      have hderivative := multiplicativeDerivative_eq_one_of_close_to_invariant
        hk ψ (pullbackPhase v.toAddMonoidHom η) hdegree (directions i)
          hinvariant hseparate htwo
      change binaryCircleBit (topDerivativeTensor k ψ directions) = 0
      have hmem : directions i ∈ List.ofFn directions := by
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩
      have hperm := List.perm_cons_erase hmem
      unfold topDerivativeTensor
      rw [topDerivativeAt_eq_of_perm hperm ψ 0]
      unfold topDerivativeAt
      simp only [iteratedMultiplicativeDerivative]
      rw [hderivative, iteratedMultiplicativeDerivative_one]
      exact binaryCircleBit_one)
  change T = 0 ∨ T = linearPurePower k v
  rcases f2_eq_zero_or_one c with hzero | hone
  · left
    rw [hc, hzero, zero_smul]
  · right
    rw [hc, hone, one_smul]

/-- A bounded-degree phase sufficiently close to a constant phase has zero highest tensor.
The constant need not come from a bounded-degree model. -/
theorem topDerivativeMultilinear_eq_zero_of_close_to_constant
    {V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hdegree : PhaseDegreeAtMost k ψ)
    (c : Circle)
    (hseparate : 4 * phaseL2DistanceSq ψ (fun _ ↦ c) <
      phaseSeparationThresholdSq (k - 1))
    (htwo : 4 * phaseL2DistanceSq ψ (fun _ ↦ c) < 2) :
    topDerivativeMultilinear hk ψ hdegree = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  ext directions
  have hderivative : multiplicativeDerivative (directions 0) ψ = fun _ ↦ 1 := by
    apply multiplicativeDerivative_eq_one_of_close_to_invariant
      hk ψ (fun _ ↦ c) hdegree (directions 0)
    · intro x
      rfl
    · exact hseparate
    · exact htwo
  change binaryCircleBit (topDerivativeTensor (n + 1) ψ directions) = 0
  unfold topDerivativeTensor topDerivativeAt
  rw [List.ofFn_succ]
  simp only [iteratedMultiplicativeDerivative]
  rw [hderivative, iteratedMultiplicativeDerivative_one]
  exact binaryCircleBit_one

/-- Robust Phase H row-sketch classification. Every ruling phase of a row sketch is trivial, so
every bounded-degree phase close enough to one has zero highest tensor. -/
theorem topDerivativeMultilinear_close_to_rowSketch_eq_zero
    {p q k : ℕ} (hk : 0 < k) (u : Fin p → F2)
    (φ : (Fin q → F2) → Sign) (t : Fin q → F2)
    (Φ : NonzeroVector p → (Fin q → F2) → Circle)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r))
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.rowSketch u φ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.rowSketch u φ).rowRulingPhase r t) < 2) :
    ∀ r, topDerivativeMultilinear hk (Φ r) (hdegree r) = 0 := by
  intro r
  apply topDerivativeMultilinear_eq_zero_of_close_to_constant
    hk (Φ r) (hdegree r) 1
  · rw [← Cross.rowRulingPhase_rowSketch_eq_one u φ r t]
    exact hseparate r
  · rw [← Cross.rowRulingPhase_rowSketch_eq_one u φ r t]
    exact htwo r

/-- Every ruling phase of a column sketch with nonzero column direction factors through the
same binary functional. -/
theorem Cross.rowRulingPhase_columnSketch_eq_binaryFactor
    {p q : ℕ} (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign) (r : NonzeroVector p) (t : Fin q → F2) :
    (Cross.columnSketch v ψ).rowRulingPhase r t =
      pullbackPhase (dotFunctional v).toAddMonoidHom
        (binaryWalshDerivativeUnitPhase
          (matrixFourierCoeff
            (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ))
            (outerProduct r.1 v))
          (dotProduct v t)) := by
  let G : Cross p q := Cross.columnSketch v ψ
  let a : (Fin q → F2) → ℝ :=
    rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  have hmargin : a = fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_columnSketch_eq_singleFrequency v hv ψ r z
  unfold Cross.rowRulingPhase
  change derivativeUnitPhase a t = _
  rw [hmargin]
  exact derivativeUnitPhase_singleWalsh_eq_pullback c v t

/-- Robust common-root classification for a column sketch with column direction `v ≠ 0`: every
bounded-degree phase `Φ r` close enough to the ruling phase at `r` has highest tensor zero or
`linearPurePower k (dotFunctional v)`. -/
theorem topDerivativeMultilinear_close_to_columnSketch_eq_zero_or_purePower_of_ne_zero
    {p q k : ℕ} (hk : 0 < k) (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign) (t : Fin q → F2)
    (Φ : NonzeroVector p → (Fin q → F2) → Circle)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r))
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.columnSketch v ψ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.columnSketch v ψ).rowRulingPhase r t) < 2) :
    ∀ r, topDerivativeMultilinear hk (Φ r) (hdegree r) = 0 ∨
      topDerivativeMultilinear hk (Φ r) (hdegree r) =
        linearPurePower k (dotFunctional v) := by
  intro r
  let η : F2 → Circle := binaryWalshDerivativeUnitPhase
    (matrixFourierCoeff
      (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ))
      (outerProduct r.1 v))
    (dotProduct v t)
  apply topDerivativeMultilinear_eq_zero_or_purePower_of_close_to_binaryFactor
    hk (Φ r) (hdegree r) η (dotFunctional v) (dotFunctional_ne_zero hv)
  · rw [← Cross.rowRulingPhase_columnSketch_eq_binaryFactor v hv ψ r t]
    exact hseparate r
  · rw [← Cross.rowRulingPhase_columnSketch_eq_binaryFactor v hv ψ r t]
    exact htwo r

/-- Robust common-root classification for every column sketch, including the zero-frequency
case where every model tensor vanishes. -/
theorem topDerivativeMultilinear_close_to_columnSketch_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k) (v : Fin q → F2)
    (ψ : (Fin p → F2) → Sign) (t : Fin q → F2)
    (Φ : NonzeroVector p → (Fin q → F2) → Circle)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r))
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.columnSketch v ψ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.columnSketch v ψ).rowRulingPhase r t) < 2) :
    ∀ r, topDerivativeMultilinear hk (Φ r) (hdegree r) = 0 ∨
      topDerivativeMultilinear hk (Φ r) (hdegree r) =
        linearPurePower k (dotFunctional v) := by
  by_cases hv : v = 0
  · subst v
    intro r
    left
    apply topDerivativeMultilinear_eq_zero_of_close_to_constant
      hk (Φ r) (hdegree r) 1
    · rw [← Cross.rowRulingPhase_columnSketch_zero_eq_one ψ t r]
      exact hseparate r
    · rw [← Cross.rowRulingPhase_columnSketch_zero_eq_one ψ t r]
      exact htwo r
  · exact topDerivativeMultilinear_close_to_columnSketch_eq_zero_or_purePower_of_ne_zero
      hk v hv ψ t Φ hdegree hseparate htwo

/-- For a mixed cross with nonzero row and column directions `u` and `v`, every ruling phase
other than the distinguished one factors through the column functional of `v`. -/
theorem Cross.rowRulingPhase_mixedCross_offDistinguished_eq_binaryFactor
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (t : Fin q → F2) :
    (Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t =
      pullbackPhase (dotFunctional v).toAddMonoidHom
        (binaryWalshDerivativeUnitPhase
          (matrixFourierCoeff
            (fun T => ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ))
            (outerProduct r.1 v))
          (dotProduct v t)) := by
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let a : (Fin q → F2) → ℝ :=
    rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  have hmargin : a = fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_mixedCross_eq_singleFrequency
      u v hu hv σ φ ψ r hru z
  unfold Cross.rowRulingPhase
  change derivativeUnitPhase a t = _
  rw [hmargin]
  exact derivativeUnitPhase_singleWalsh_eq_pullback c v t

/-- Robust common-root classification away from the distinguished ruling `u` of a mixed cross:
for `r ≠ u`, every bounded-degree phase `Φ r` close enough to the ruling phase at `r` has
highest tensor zero or `linearPurePower k (dotFunctional v)`. -/
theorem topDerivativeMultilinear_close_to_mixedCross_offDistinguished
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2) (Φ : NonzeroVector p → (Fin q → F2) → Circle)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r))
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) < 2) :
    ∀ r, r.1 ≠ u →
      topDerivativeMultilinear hk (Φ r) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk (Φ r) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  intro r hru
  let η : F2 → Circle := binaryWalshDerivativeUnitPhase
    (matrixFourierCoeff
      (fun T => ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ))
      (outerProduct r.1 v))
    (dotProduct v t)
  apply topDerivativeMultilinear_eq_zero_or_purePower_of_close_to_binaryFactor
    hk (Φ r) (hdegree r) η (dotFunctional v) (dotFunctional_ne_zero hv)
  · rw [← Cross.rowRulingPhase_mixedCross_offDistinguished_eq_binaryFactor
      u v hu hv σ φ ψ r hru t]
    exact hseparate r
  · rw [← Cross.rowRulingPhase_mixedCross_offDistinguished_eq_binaryFactor
      u v hu hv σ φ ψ r hru t]
    exact htwo r

/-- Robust Phase H classification at the distinguished ruling of a mixed cross. Exact
flatness of the bounded-degree model phases isolates the distinguished tensor after all
other ruling tensors have been put on the selected pure-power line. -/
theorem topDerivativeMultilinear_close_to_mixedCross_distinguished
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2) (Φ : PhaseSystem p q)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r t))
    (hflat : ∀ a : NonzeroVector p, ∀ T,
      phaseSystemFlatProduct Φ a t T = 1)
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r t)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r t)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) < 2) :
    topDerivativeMultilinear hk (Φ ⟨u, hu⟩ t) (hdegree ⟨u, hu⟩) = 0 ∨
      topDerivativeMultilinear hk (Φ ⟨u, hu⟩ t) (hdegree ⟨u, hu⟩) =
        linearPurePower k (dotFunctional v) := by
  let u₀ : NonzeroVector p := ⟨u, hu⟩
  let tensor : NonzeroVector p →
      ((Fin k → Fin q → F2) →ₘₗ[F2] F2) := fun r ↦
    topDerivativeMultilinear hk (Φ r t) (hdegree r)
  have hoff : ∀ r, r ≠ u₀ →
      tensor r = 0 ∨ tensor r = linearPurePower k (dotFunctional v) := by
    intro r hru
    apply topDerivativeMultilinear_close_to_mixedCross_offDistinguished
      hk u v hu hv σ φ ψ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r')
        hseparate htwo r
    intro hrow
    apply hru
    apply Subtype.ext
    exact hrow
  have hflatTensor : ∀ a : Fin p → F2,
      ∑ r ∈ activeRowRulings a, rowPullbackMultilinear r.1 (tensor r) = 0 := by
    intro a
    by_cases ha : a = 0
    · subst a
      simp [activeRowRulings]
    · let hmatrixDegree : ∀ r : NonzeroVector p,
          PhaseDegreeAtMost k
            (pullbackPhase (rowReadoutLinear r.1).toAddMonoidHom (Φ r t)) := fun r ↦
        (hdegree r).pullback (rowReadoutLinear r.1).toAddMonoidHom
      have hsum :
          ∑ r ∈ activeRowRulings a,
              topDerivativeMultilinear hk
                (pullbackPhase (rowReadoutLinear r.1).toAddMonoidHom (Φ r t))
                (hmatrixDegree r) = 0 := by
        apply sum_topDerivativeMultilinear_eq_zero_of_finset_prod_eq_one
        intro T
        exact hflat ⟨a, ha⟩ T
      calc
        (∑ r ∈ activeRowRulings a, rowPullbackMultilinear r.1 (tensor r)) =
            ∑ r ∈ activeRowRulings a,
              topDerivativeMultilinear hk
                (pullbackPhase (rowReadoutLinear r.1).toAddMonoidHom (Φ r t))
                (hmatrixDegree r) := by
          apply Finset.sum_congr rfl
          intro r hr
          unfold tensor rowPullbackMultilinear
          exact (topDerivativeMultilinear_pullback hk (rowReadoutLinear r.1)
            (Φ r t) (hdegree r)).symm
        _ = 0 := hsum
  have hisolation := eq_zero_or_purePower_of_active_rowPullback_sum
    hk u₀ (dotFunctional v) tensor hoff hflatTensor
  change tensor u₀ = 0 ∨ tensor u₀ = linearPurePower k (dotFunctional v)
  exact hisolation

/-- Robust Phase H common-root theorem for a mixed cross. Every bounded-degree model tensor
is zero or the pure power of the cross's selected column functional. -/
theorem topDerivativeMultilinear_close_to_mixedCross_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2) (Φ : PhaseSystem p q)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r t))
    (hflat : ∀ a : NonzeroVector p, ∀ T,
      phaseSystemFlatProduct Φ a t T = 1)
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r t)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r t)
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) < 2) :
    ∀ r, topDerivativeMultilinear hk (Φ r t) (hdegree r) = 0 ∨
      topDerivativeMultilinear hk (Φ r t) (hdegree r) =
        linearPurePower k (dotFunctional v) := by
  intro r
  by_cases hru : r.1 = u
  · have hr : r = (⟨u, hu⟩ : NonzeroVector p) := Subtype.ext hru
    subst r
    exact topDerivativeMultilinear_close_to_mixedCross_distinguished
      hk u v hu hv σ φ ψ t Φ hdegree hflat hseparate htwo
  · exact topDerivativeMultilinear_close_to_mixedCross_offDistinguished
      hk u v hu hv σ φ ψ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r')
        hseparate htwo r hru

/-- Robust Phase H classification. If an exactly flat bounded-degree phase
system is sufficiently close to the ruling phases of any generalized cross, then at each
fixed derivative direction all highest tensors lie on one common binary pure-power line. -/
theorem Cross.topDerivativeMultilinear_modelClassification_of_close
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q) (t : Fin q → F2)
    (Φ : PhaseSystem p q)
    (hdegree : ∀ r, PhaseDegreeAtMost k (Φ r t))
    (hflat : ∀ a : NonzeroVector p, ∀ T,
      phaseSystemFlatProduct Φ a t T = 1)
    (hseparate : ∀ r, 4 * phaseL2DistanceSq (Φ r t) (G.rowRulingPhase r t) <
      phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r, 4 * phaseL2DistanceSq (Φ r t) (G.rowRulingPhase r t) < 2) :
    ∃ v : Fin q → F2, ∀ r,
      topDerivativeMultilinear hk (Φ r t) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk (Φ r t) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  cases G with
  | rowSketch u φ =>
      refine ⟨0, ?_⟩
      intro r
      left
      exact topDerivativeMultilinear_close_to_rowSketch_eq_zero
        hk u φ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r') hseparate htwo r
  | columnSketch v ψ =>
      refine ⟨v, ?_⟩
      exact topDerivativeMultilinear_close_to_columnSketch_eq_zero_or_purePower
        hk v ψ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r') hseparate htwo
  | mixedCross u v hu hv σ φ ψ =>
      refine ⟨v, ?_⟩
      exact topDerivativeMultilinear_close_to_mixedCross_eq_zero_or_purePower
        hk u v hu hv σ φ ψ t Φ hdegree hflat hseparate htwo

/-- Robust Phase I local kernel transfer. If a hyperplane lies in the complete phase kernel
of a nearby cross, phase separation puts the same hyperplane in the complete kernel of
the normalized bounded-degree model cocycle. -/
theorem Cross.ker_le_completePhaseKernel_of_close
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q) (Φ : PhaseSystem p q)
    (hzero : ∀ r z, Φ r 0 z = 1)
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (v : Fin q → F2)
    (hkernel : LinearMap.ker (dotFunctional v) ≤ G.completeRowRulingPhaseKernel)
    (hseparate : ∀ r t,
      4 * phaseL2DistanceSq (Φ r t) (G.rowRulingPhase r t) <
        phaseSeparationThresholdSq (k - 1)) :
    LinearMap.ker (dotFunctional v) ≤ completePhaseKernel Φ hzero hcocycle := by
  intro t ht
  apply mem_completePhaseKernel_of_phaseSeparation k Φ hzero hcocycle t
    (fun r ↦ hdegree r t)
  intro r
  have hcrossKernel := hkernel ht
  rw [Cross.mem_completeRowRulingPhaseKernel_iff] at hcrossKernel
  have hcrossPhase : G.rowRulingPhase r t = fun _ ↦ 1 := by
    funext z
    exact hcrossKernel r z
  have hclose := hseparate r t
  rw [hcrossPhase] at hclose
  have hkEq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hthreshold :
      4 * phaseSeparationThresholdSq k = phaseSeparationThresholdSq (k - 1) := by
    rw [← hkEq]
    exact four_mul_phaseSeparationThresholdSq_succ (k - 1)
  rw [← hthreshold] at hclose
  nlinarith [phaseSeparationThresholdSq_pos k]

/-- Local classification of the `(k+1)`-linear top tensors `phaseCocycleTopTensor`, which
include the translation direction as an argument (Phase H). If an exactly flat bounded-degree
cocycle system is close to the ruling phases of a cross `G`, there is one `v`, with
`ker (dotFunctional v)` inside the complete ruling-phase kernel of `G`, such that every top
tensor is zero or `linearPurePower (k + 1) (dotFunctional v)`. The root `v` is common to all
translation directions, which is the form needed for pure-power gluing across restriction
subspaces. -/
theorem Cross.phaseCocycleTopTensor_modelClassification_of_close
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q) (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Φ a t T = 1)
    (hseparate : ∀ r t, 4 * phaseL2DistanceSq (Φ r t) (G.rowRulingPhase r t) <
      phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r t, 4 * phaseL2DistanceSq (Φ r t) (G.rowRulingPhase r t) < 2) :
    ∃ v : Fin q → F2,
      LinearMap.ker (dotFunctional v) ≤ G.completeRowRulingPhaseKernel ∧ ∀ r,
        phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r) = 0 ∨
          phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r) =
            linearPurePower (k + 1) (dotFunctional v) := by
  cases G with
  | rowSketch u φ =>
      refine ⟨0, ?_, ?_⟩
      rw [Cross.completeRowRulingPhaseKernel_rowSketch_eq_top]
      exact le_top
      intro r
      apply phaseCocycleTopTensor_eq_zero_or_purePower
      intro t
      left
      exact topDerivativeMultilinear_close_to_rowSketch_eq_zero
        hk u φ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r' t)
          (fun r' ↦ hseparate r' t) (fun r' ↦ htwo r' t) r
  | columnSketch v ψ =>
      refine ⟨v, Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_columnSketch
        v ψ, ?_⟩
      intro r
      apply phaseCocycleTopTensor_eq_zero_or_purePower
      intro t
      exact topDerivativeMultilinear_close_to_columnSketch_eq_zero_or_purePower
        hk v ψ t (fun r' ↦ Φ r' t) (fun r' ↦ hdegree r' t)
          (fun r' ↦ hseparate r' t) (fun r' ↦ htwo r' t) r
  | mixedCross u v hu hv σ φ ψ =>
      refine ⟨v, Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_mixedCross
        u v hu hv σ φ ψ, ?_⟩
      intro r
      apply phaseCocycleTopTensor_eq_zero_or_purePower
      intro t
      exact topDerivativeMultilinear_close_to_mixedCross_eq_zero_or_purePower
        hk u v hu hv σ φ ψ t Φ (fun r' ↦ hdegree r' t)
          (fun a T ↦ hflat a t T) (fun r' ↦ hseparate r' t)
            (fun r' ↦ htwo r' t) r

end
end Grassmann.BilinearForms
