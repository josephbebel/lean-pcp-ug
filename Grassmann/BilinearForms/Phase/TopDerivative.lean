import Grassmann.BilinearForms.Phase.AffineCube
import Grassmann.BilinearForms.Cross.FourierExpansion
import Grassmann.BilinearForms.Phase.FlatIdentity
import Grassmann.BilinearForms.PhaseKernel.LinearAlgebra
import Grassmann.BilinearForms.Phase.PurePowerGluing
import Grassmann.BilinearForms.RulingMarginals

/-!
# Highest multiplicative derivatives

This file develops the exact algebra of Phases H and I of the robust generalized-cross theorem
(the phase letters are explained in `Grassmann.BilinearForms.MainTheorem`).

* The highest derivative of a degree-`k` phase on an `F₂`-module is independent of its
  basepoint, symmetric and multiplicative in each direction, and takes values `±1`; encoded in
  `F₂` it becomes a `k`-linear form `topDerivativeMultilinear`, compatible with products,
  translation, scalars and linear pullback. Two phases close enough to each other, or to a
  common target, have the same highest tensor.
* Constant normalized phase cocycles are encoded as a binary linear map
  (`constantPhaseCocycleLinearMap`), giving the constant-layer case of Phase I.
* For each constructor of a generalized cross (row sketch, column sketch, mixed cross) the file
  computes the row-ruling marginals and derivative phases, shows that the complete ruling-phase
  kernel `Cross.completeRowRulingPhaseKernel` has codimension at most one, and classifies the
  ruling top tensors: all are zero or one common pure power
  (`Cross.topDerivativeMultilinear_localClassification`).
* `phaseTopDerivativeGluing` glues such local pure-power classifications on all small
  subspaces into one global pure power.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Insert a binary vector as one selected row of a matrix, as a linear map. -/
def singleRowLinear {p q : ℕ} (i : Fin p) :
    (Fin q → F2) →ₗ[F2] MatrixSpace p q where
  toFun := singleRowMatrix i
  map_add' z w := by
    ext i' j
    by_cases h : i' = i <;> simp [singleRowMatrix, h]
  map_smul' c z := by
    ext i' j
    by_cases h : i' = i <;> simp [singleRowMatrix, h]

@[simp]
theorem singleRowLinear_apply {p q : ℕ} (i : Fin p) (z : Fin q → F2) :
    singleRowLinear i z = singleRowMatrix i z := by
  rfl

/-- Reading a matrix supported on one row scales its inserted vector by the corresponding
row coefficient. -/
theorem rowReadout_singleRowMatrix_eq_smul {p q : ℕ}
    (u : Fin p → F2) (i : Fin p) (z : Fin q → F2) :
    rowReadout u (singleRowMatrix i z) = u i • z := by
  ext j
  simp only [rowReadout_apply, singleRowMatrix, mul_ite, mul_zero, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

/-- A selected row insertion is a right inverse to every row readout whose selected
coefficient is one. -/
theorem rowReadoutLinear_comp_singleRowLinear_of_apply_eq_one
    {p q : ℕ} (u : Fin p → F2) (i : Fin p) (hi : u i = 1) :
    (rowReadoutLinear (q := q) u).comp (singleRowLinear i) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact rowReadout_singleRowMatrix u i hi z

/-- The iterated multiplicative derivative of `ψ` in the directions `hs`, evaluated at `x`. -/
def topDerivativeAt {G : Type*} [Add G]
    (hs : List G) (ψ : G → Circle) (x : G) : Circle :=
  iteratedMultiplicativeDerivative hs ψ x

/-- Differentiating in every direction in `hs` lowers the phase degree by `hs.length`. -/
theorem PhaseDegreeAtMost.iteratedDerivative
    {G : Type*} [Add G] {d : ℕ} {ψ : G → Circle}
    (hs : List G) (hψ : PhaseDegreeAtMost (d + hs.length) ψ) :
    PhaseDegreeAtMost d (iteratedMultiplicativeDerivative hs ψ) := by
  induction hs generalizing ψ with
  | nil =>
      exact hψ
  | cons h hs ih =>
      apply ih
      apply PhaseDegreeAtMost.derivative
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hψ

/-- The highest derivative of a degree-`k` phase does not depend on its evaluation basepoint. -/
theorem topDerivative_basepoint_independent
    {G : Type*} [AddCommGroup G] (hs : List G) (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost hs.length ψ) (x y : G) :
    topDerivativeAt hs ψ x = topDerivativeAt hs ψ y := by
  obtain ⟨c, hc⟩ := iteratedMultiplicativeDerivative_eq_const_of_degree_length hs ψ hψ
  change iteratedMultiplicativeDerivative hs ψ x =
    iteratedMultiplicativeDerivative hs ψ y
  rw [congrFun hc x, congrFun hc y]

/-- The derivative directions of a degree-one phase form a multiplicative character. -/
theorem multiplicativeDerivative_add_of_degree_one
    {G : Type*} [AddCommGroup G] (φ : G → Circle) (hφ : PhaseDegreeAtMost 1 φ)
    (h k x : G) :
    multiplicativeDerivative (h + k) φ x =
      multiplicativeDerivative h φ x * multiplicativeDerivative k φ x := by
  rw [multiplicativeDerivative_add]
  have hbase : multiplicativeDerivative h φ (x + k) =
      multiplicativeDerivative h φ x :=
    topDerivative_basepoint_independent [h] φ hφ (x + k) x
  exact congrArg (fun z : Circle ↦ z * multiplicativeDerivative k φ x) hbase

/-- Iterated multiplicative derivatives depend only on the multiset of directions. -/
theorem iteratedMultiplicativeDerivative_eq_of_perm
    {G : Type*} [AddCommSemigroup G] {hs ks : List G} (hperm : hs.Perm ks)
    (ψ : G → Circle) :
    iteratedMultiplicativeDerivative hs ψ = iteratedMultiplicativeDerivative ks ψ := by
  induction hperm using List.Perm.recOnSwap' generalizing ψ with
  | nil => rfl
  | cons h hperm ih =>
      simp only [iteratedMultiplicativeDerivative]
      exact ih (multiplicativeDerivative h ψ)
  | swap' h k hperm ih =>
      simp only [iteratedMultiplicativeDerivative]
      rw [multiplicativeDerivative_comm k h]
      exact ih (multiplicativeDerivative h (multiplicativeDerivative k ψ))
  | trans hperm₁ hperm₂ ih₁ ih₂ =>
      exact (ih₁ ψ).trans (ih₂ ψ)

/-- Symmetry of an iterated derivative under an arbitrary permutation of its directions. -/
theorem topDerivativeAt_eq_of_perm
    {G : Type*} [AddCommSemigroup G] {hs ks : List G} (hperm : hs.Perm ks)
    (ψ : G → Circle) (x : G) :
    topDerivativeAt hs ψ x = topDerivativeAt ks ψ x := by
  exact congrFun (iteratedMultiplicativeDerivative_eq_of_perm hperm ψ) x

/-- At top degree, replacing the first direction by a sum multiplies the two derivatives. -/
theorem topDerivative_cons_add
    {G : Type*} [AddCommGroup G] (hs : List G) (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost (hs.length + 1) ψ) (h k x : G) :
    topDerivativeAt ((h + k) :: hs) ψ x =
      topDerivativeAt (h :: hs) ψ x * topDerivativeAt (k :: hs) ψ x := by
  let φ := iteratedMultiplicativeDerivative hs ψ
  have hφ : PhaseDegreeAtMost 1 φ := by
    apply PhaseDegreeAtMost.iteratedDerivative hs
    simpa [Nat.add_comm] using hψ
  change iteratedMultiplicativeDerivative ((h + k) :: hs) ψ x =
    iteratedMultiplicativeDerivative (h :: hs) ψ x *
      iteratedMultiplicativeDerivative (k :: hs) ψ x
  rw [iteratedMultiplicativeDerivative_cons, iteratedMultiplicativeDerivative_cons,
    iteratedMultiplicativeDerivative_cons]
  change multiplicativeDerivative (h + k) φ x =
    multiplicativeDerivative h φ x * multiplicativeDerivative k φ x
  exact multiplicativeDerivative_add_of_degree_one φ hφ h k x

/-- The highest derivative is multiplicative-additive in a direction at any list position. -/
theorem topDerivative_append_cons_add
    {G : Type*} [AddCommGroup G] (before after : List G) (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost ((before ++ after).length + 1) ψ) (h k x : G) :
    topDerivativeAt (before ++ (h + k) :: after) ψ x =
      topDerivativeAt (before ++ h :: after) ψ x *
        topDerivativeAt (before ++ k :: after) ψ x := by
  calc
    topDerivativeAt (before ++ (h + k) :: after) ψ x =
        topDerivativeAt ((h + k) :: (before ++ after)) ψ x :=
      topDerivativeAt_eq_of_perm List.perm_middle ψ x
    _ = topDerivativeAt (h :: (before ++ after)) ψ x *
        topDerivativeAt (k :: (before ++ after)) ψ x :=
      topDerivative_cons_add (before ++ after) ψ hψ h k x
    _ = topDerivativeAt (before ++ h :: after) ψ x *
        topDerivativeAt (before ++ k :: after) ψ x := by
      exact congrArg₂ (· * ·)
        (topDerivativeAt_eq_of_perm List.perm_middle ψ x).symm
        (topDerivativeAt_eq_of_perm List.perm_middle ψ x).symm

/-- The highest derivative evaluated on an indexed tuple of directions. -/
def topDerivativeTensor
    {G : Type*} [AddMonoid G] (k : ℕ) (ψ : G → Circle)
    (directions : Fin k → G) : Circle :=
  topDerivativeAt (List.ofFn directions) ψ 0

/-- The highest derivative tensor is multiplicative-additive in every tuple coordinate. -/
theorem topDerivativeTensor_update_add
    {G : Type*} [AddCommGroup G] {k : ℕ} (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (directions : Fin k → G) (i : Fin k) (a b : G) :
    topDerivativeTensor k ψ (Function.update directions i (a + b)) =
      topDerivativeTensor k ψ (Function.update directions i a) *
        topDerivativeTensor k ψ (Function.update directions i b) := by
  induction k generalizing ψ with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [topDerivativeTensor, List.ofFn_succ, Fin.tail_update_zero] using
          topDerivative_cons_add (List.ofFn (fun j ↦ directions j.succ)) ψ
            (by simpa using hψ) a b 0
      · let φ := multiplicativeDerivative (directions 0) ψ
        have hφ : PhaseDegreeAtMost n φ := by
          apply PhaseDegreeAtMost.derivative
          simpa using hψ
        have hhead (c : G) : Function.update directions j.succ c 0 = directions 0 := by
          simp [Function.update, (Fin.succ_ne_zero j).symm]
        have htail (c : G) :
            (fun i ↦ Function.update directions j.succ c i.succ) =
              Function.update (Fin.tail directions) j c := by
          funext i
          simp [Function.update, Fin.tail]
        simp only [topDerivativeTensor, List.ofFn_succ]
        rw [hhead, hhead, hhead, htail, htail, htail]
        change topDerivativeTensor n φ (Function.update (Fin.tail directions) j (a + b)) =
          topDerivativeTensor n φ (Function.update (Fin.tail directions) j a) *
            topDerivativeTensor n φ (Function.update (Fin.tail directions) j b)
        exact ih φ hφ (Fin.tail directions) j

/-- A positive-order highest derivative is one whenever one direction is zero. -/
theorem topDerivativeTensor_update_zero_eq_one
    {G : Type*} [AddCommGroup G] {k : ℕ} (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (directions : Fin k → G) (i : Fin k) :
    topDerivativeTensor k ψ (Function.update directions i 0) = 1 := by
  have hadd := topDerivativeTensor_update_add ψ hψ directions i 0 0
  simp only [zero_add] at hadd
  have hcancel :
      topDerivativeTensor k ψ (Function.update directions i 0) * 1 =
        topDerivativeTensor k ψ (Function.update directions i 0) *
          topDerivativeTensor k ψ (Function.update directions i 0) := by
    simpa using hadd
  exact (mul_left_cancel hcancel).symm

/-- Highest derivatives of positive order on an `F2`-module take only the values `1` and `-1`. -/
theorem topDerivativeTensor_eq_one_or_neg_one
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions : Fin k → V) :
    topDerivativeTensor k ψ directions = 1 ∨ topDerivativeTensor k ψ directions = -1 := by
  let i : Fin k := ⟨0, hk⟩
  have hselfAdd : directions i + directions i = 0 := by
    calc
      directions i + directions i = (2 : F2) • directions i := (two_smul F2 _).symm
      _ = (0 : F2) • directions i := by rw [show (2 : F2) = 0 by decide]
      _ = 0 := zero_smul F2 _
  have hadd := topDerivativeTensor_update_add ψ hψ directions i (directions i) (directions i)
  rw [hselfAdd] at hadd
  have hupdate : Function.update directions i (directions i) = directions :=
    Function.update_eq_self i directions
  rw [hupdate] at hadd
  have hzero := topDerivativeTensor_update_zero_eq_one ψ hψ directions i
  rw [hzero] at hadd
  have hsquareCircle : topDerivativeTensor k ψ directions ^ 2 = 1 := by
    rw [pow_two]
    exact hadd.symm
  have hsquareComplex : ((topDerivativeTensor k ψ directions : Circle) : ℂ) ^ 2 = 1 := by
    exact congrArg (fun z : Circle ↦ ((z : Circle) : ℂ)) hsquareCircle
  rcases sq_eq_one_iff.mp hsquareComplex with hone | hneg
  · left
    exact Circle.coe_injective hone
  · right
    apply Circle.coe_injective
    exact hneg

/-- Encode the binary circle subgroup `{1, -1}` as `F2`. -/
noncomputable def binaryCircleBit (z : Circle) : F2 := by
  classical
  exact if z = 1 then 0 else 1

theorem circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := by
  intro heq
  have hcoe := congrArg (fun z : Circle ↦ ((z : Circle) : ℂ)) heq
  norm_num at hcoe

@[simp] theorem binaryCircleBit_one : binaryCircleBit 1 = 0 := by
  simp [binaryCircleBit]

@[simp] theorem binaryCircleBit_neg_one : binaryCircleBit (-1) = 1 := by
  simp [binaryCircleBit, circle_neg_one_ne_one]

/-- Decode an `F2` bit as a binary circle value. -/
def binaryCircleValue (b : F2) : Circle :=
  if b = 0 then 1 else -1

@[simp] theorem binaryCircleValue_zero : binaryCircleValue 0 = 1 := by
  simp [binaryCircleValue]

@[simp] theorem binaryCircleValue_one : binaryCircleValue 1 = -1 := by
  simp [binaryCircleValue]

/-- Encoding and then decoding recovers every binary circle value. -/
theorem binaryCircleValue_bit
    (z : Circle) (hz : z = 1 ∨ z = -1) :
    binaryCircleValue (binaryCircleBit z) = z := by
  rcases hz with rfl | rfl <;> simp

/-- On binary circle values, multiplication becomes addition of their `F2` encodings. -/
theorem binaryCircleBit_mul
    (z w : Circle) (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1) :
    binaryCircleBit (z * w) = binaryCircleBit z + binaryCircleBit w := by
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 by decide]

/-- Every value of a constant normalized phase cocycle is a binary circle value. -/
theorem constantPhaseCocycle_value_eq_one_or_neg_one
    {ι V : Type*} [AddCommGroup V] [Module F2 V]
    (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (hconstant : ∀ u t z, Ψ u t z = Ψ u t 0)
    (u : ι) (t z : V) :
    Ψ u t z = 1 ∨ Ψ u t z = -1 := by
  have htt : t + t = 0 := by
    rw [← two_nsmul t, ← Nat.cast_smul_eq_nsmul F2]
    rw [show ((2 : ℕ) : F2) = 0 by decide, zero_smul]
  have hsquare : Ψ u t 0 * Ψ u t 0 = 1 := by
    have h := hcocycle u t t 0
    rw [htt, hzero, zero_add, hconstant u t t] at h
    exact h.symm
  have hsquareComplex : ((Ψ u t 0 : Circle) : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg (fun w : Circle ↦ ((w : Circle) : ℂ)) hsquare
  rw [hconstant u t z]
  rcases sq_eq_one_iff.mp hsquareComplex with hone | hneg
  · left
    exact Circle.coe_injective hone
  · right
    exact Circle.coe_injective hneg

/-- The binary linear map encoding a family of constant normalized phase cocycles: direction
`t` goes to the `F₂` encodings of the constant values of all `Ψ i t`. Used in the constant-layer
case of Phase I. -/
noncomputable def constantPhaseCocycleLinearMap
    {ι V : Type*} [AddCommGroup V] [Module F2 V]
    (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (hconstant : ∀ u t z, Ψ u t z = Ψ u t 0) :
    V →ₗ[F2] (ι → F2) where
  toFun t u := binaryCircleBit (Ψ u t 0)
  map_add' s t := by
    funext u
    change binaryCircleBit (Ψ u (s + t) 0) =
      binaryCircleBit (Ψ u s 0) + binaryCircleBit (Ψ u t 0)
    rw [hcocycle, zero_add, hconstant u s t]
    exact binaryCircleBit_mul (Ψ u s 0) (Ψ u t 0)
      (constantPhaseCocycle_value_eq_one_or_neg_one
        Ψ hzero hcocycle hconstant u s 0)
      (constantPhaseCocycle_value_eq_one_or_neg_one
        Ψ hzero hcocycle hconstant u t 0)
  map_smul' := by
    intro c t
    rcases f2_eq_zero_or_one c with hc | hc
    · subst c
      funext u
      simp [hzero]
    · subst c
      simp

/-- Membership in the kernel of the constant-phase encoding is exactly simultaneous
triviality of every phase. -/
theorem mem_ker_constantPhaseCocycleLinearMap_iff
    {ι V : Type*} [AddCommGroup V] [Module F2 V]
    (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (hconstant : ∀ u t z, Ψ u t z = Ψ u t 0) (t : V) :
    t ∈ LinearMap.ker (constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstant) ↔
      ∀ u z, Ψ u t z = 1 := by
  rw [LinearMap.mem_ker]
  change (fun u ↦ binaryCircleBit (Ψ u t 0)) = 0 ↔ ∀ u z, Ψ u t z = 1
  constructor
  · intro ht u z
    have hbit : binaryCircleBit (Ψ u t 0) = 0 := congrFun ht u
    rcases constantPhaseCocycle_value_eq_one_or_neg_one
        Ψ hzero hcocycle hconstant u t 0 with hone | hneg
    · rw [hconstant u t z, hone]
    · rw [hneg, binaryCircleBit_neg_one] at hbit
      exact False.elim (one_ne_zero hbit)
  · intro ht
    funext u
    simp [ht u 0]

/-- Constant-layer case of Phase I: if every binary plane contains a nonzero direction on which
all constant ruling phases are trivial, then the complete phase kernel has codimension at most
one. -/
theorem finrank_quotient_ker_constantPhaseCocycleLinearMap_le_one
    {ι V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (Ψ : ι → V → V → Circle)
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (hconstant : ∀ u t z, Ψ u t z = Ψ u t 0)
    (hplane : ∀ x y : V, ∃ a b : F2,
      (a ≠ 0 ∨ b ≠ 0) ∧ ∀ u z, Ψ u (a • x + b • y) z = 1) :
    Module.finrank F2
        (V ⧸ LinearMap.ker
          (constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstant)) ≤ 1 := by
  let E := constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstant
  change Module.finrank F2 (V ⧸ LinearMap.ker E) ≤ 1
  rw [E.quotKerEquivRange.finrank_eq]
  apply finrank_le_one_iff.mpr
  by_cases hex : ∃ x, E x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hex
    let v₀ : LinearMap.range E := ⟨E x₀, LinearMap.mem_range_self E x₀⟩
    refine ⟨v₀, ?_⟩
    intro w
    obtain ⟨y, hy⟩ := w.2
    obtain ⟨a, b, hab, htrivial⟩ := hplane x₀ y
    have hkernel : E (a • x₀ + b • y) = 0 := by
      apply (LinearMap.mem_ker).mp
      exact (mem_ker_constantPhaseCocycleLinearMap_iff
        Ψ hzero hcocycle hconstant (a • x₀ + b • y)).2 htrivial
    rcases f2_eq_zero_or_one a with ha | ha <;>
      rcases f2_eq_zero_or_one b with hb | hb
    · exact False.elim (hab.elim (fun h ↦ h ha) (fun h ↦ h hb))
    · have hyzero : E y = 0 := by
        simpa [ha, hb] using hkernel
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp [hy.symm, hyzero]
    · exfalso
      apply hx₀
      simpa [ha, hb] using hkernel
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      simp only [one_smul]
      change E x₀ = w.1
      rw [← hy]
      apply eq_of_add_eq_zero_f2
      rw [← map_add]
      simpa [ha, hb] using hkernel
  · push Not at hex
    refine ⟨0, ?_⟩
    intro w
    obtain ⟨y, hy⟩ := w.2
    refine ⟨0, ?_⟩
    apply Subtype.ext
    simp [hy.symm, hex y]

/-- The `F2` tensor encoded by the highest multiplicative derivative. -/
def topDerivativeF2
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (k : ℕ) (ψ : V → Circle) (directions : Fin k → V) : F2 :=
  binaryCircleBit (topDerivativeTensor k ψ directions)

/-- Coordinate additivity of the `F2`-encoded highest derivative. -/
theorem topDerivativeF2_update_add
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions : Fin k → V) (i : Fin k) (a b : V) :
    topDerivativeF2 k ψ (Function.update directions i (a + b)) =
      topDerivativeF2 k ψ (Function.update directions i a) +
        topDerivativeF2 k ψ (Function.update directions i b) := by
  rw [topDerivativeF2, topDerivativeTensor_update_add ψ hψ]
  apply binaryCircleBit_mul
  · exact topDerivativeTensor_eq_one_or_neg_one hk ψ hψ _
  · exact topDerivativeTensor_eq_one_or_neg_one hk ψ hψ _

@[simp]
theorem topDerivativeF2_update_zero
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions : Fin k → V) (i : Fin k) :
    topDerivativeF2 k ψ (Function.update directions i 0) = 0 := by
  rw [topDerivativeF2, topDerivativeTensor_update_zero_eq_one ψ hψ directions i]
  exact binaryCircleBit_one

/-- The highest derivative of a phase of degree at most `k > 0`, as an `F₂`-valued `k`-linear
form. -/
def topDerivativeMultilinear
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ) :
    ((Fin k → V) →ₘₗ[F2] F2) where
  toFun := topDerivativeF2 k ψ
  map_update_add' := by
    intro inst directions i a b
    cases Subsingleton.elim inst (instDecidableEqFin k)
    exact topDerivativeF2_update_add hk ψ hψ directions i a b
  map_update_smul' := by
    intro inst directions i c x
    cases Subsingleton.elim inst (instDecidableEqFin k)
    rcases f2_eq_zero_or_one c with hzero | hone
    · rw [hzero, RingHom.id_apply, zero_smul, zero_smul]
      exact topDerivativeF2_update_zero ψ hψ directions i
    · rw [hone, RingHom.id_apply, one_smul, one_smul]

/-- The top tensor of the constant-one phase vanishes. -/
@[simp]
theorem topDerivativeMultilinear_one
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) :
    topDerivativeMultilinear hk (fun _ : V => 1) (phaseDegreeAtMost_const k 1) = 0 := by
  ext directions
  change binaryCircleBit (topDerivativeTensor k (fun _ : V => 1) directions) = 0
  unfold topDerivativeTensor topDerivativeAt
  rw [iteratedMultiplicativeDerivative_one]
  exact binaryCircleBit_one

/-- Top differentiation converts pointwise multiplication of phases into addition of their
binary multilinear tensors. -/
theorem topDerivativeMultilinear_mul
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ φ : V → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (hφ : PhaseDegreeAtMost k φ) :
    topDerivativeMultilinear hk (fun x => ψ x * φ x) (hψ.mul hφ) =
      topDerivativeMultilinear hk ψ hψ + topDerivativeMultilinear hk φ hφ := by
  ext directions
  change binaryCircleBit (topDerivativeTensor k (fun x => ψ x * φ x) directions) =
    binaryCircleBit (topDerivativeTensor k ψ directions) +
      binaryCircleBit (topDerivativeTensor k φ directions)
  have htop :
      topDerivativeTensor k (fun x => ψ x * φ x) directions =
        topDerivativeTensor k ψ directions * topDerivativeTensor k φ directions := by
    unfold topDerivativeTensor topDerivativeAt
    exact congrFun (iteratedMultiplicativeDerivative_mul (List.ofFn directions) ψ φ) 0
  rw [htop]
  apply binaryCircleBit_mul
  · exact topDerivativeTensor_eq_one_or_neg_one hk ψ hψ directions
  · exact topDerivativeTensor_eq_one_or_neg_one hk φ hφ directions

/-- Translating the basepoint of a bounded-degree phase does not change its highest
multilinear derivative. -/
theorem topDerivativeMultilinear_translate
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ) (a : V) :
    topDerivativeMultilinear hk (translatePhase a ψ) (hψ.translate a) =
      topDerivativeMultilinear hk ψ hψ := by
  ext directions
  change binaryCircleBit
      (topDerivativeAt (List.ofFn directions) (translatePhase a ψ) 0) =
    binaryCircleBit (topDerivativeAt (List.ofFn directions) ψ 0)
  congr 1
  unfold topDerivativeAt
  rw [iteratedMultiplicativeDerivative_translate]
  change iteratedMultiplicativeDerivative (List.ofFn directions) ψ (0 + a) =
    iteratedMultiplicativeDerivative (List.ofFn directions) ψ 0
  rw [zero_add]
  apply topDerivative_basepoint_independent
  simpa using hψ

/-- Multiplying a positive-degree phase by a scalar does not change its highest
multilinear derivative. -/
theorem topDerivativeMultilinear_const_mul
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (c : Circle) :
    topDerivativeMultilinear hk (fun x => c * ψ x)
        (phaseDegreeAtMost_const_mul hψ c) =
      topDerivativeMultilinear hk ψ hψ := by
  ext directions
  change binaryCircleBit
      (topDerivativeTensor k (fun x => c * ψ x) directions) =
    binaryCircleBit (topDerivativeTensor k ψ directions)
  congr 1
  unfold topDerivativeTensor topDerivativeAt
  rw [iteratedMultiplicativeDerivative_mul]
  have hne : List.ofFn directions ≠ [] := by
    intro hempty
    have hlength := congrArg List.length hempty
    simp only [List.length_ofFn, List.length_nil] at hlength
    omega
  obtain ⟨h, hs, hlist⟩ := List.exists_cons_of_ne_nil hne
  rw [hlist]
  simp only [iteratedMultiplicativeDerivative, multiplicativeDerivative_const,
    iteratedMultiplicativeDerivative_one, one_mul]

/-- Phase separation identifies the highest tensors of two sufficiently close
bounded-degree phases. The scalar ambiguity from phase separation disappears after taking
the positive-order highest derivative. -/
theorem topDerivativeMultilinear_eq_of_close
    {V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ φ : V → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (hφ : PhaseDegreeAtMost k φ)
    (hclose : phaseL2DistanceSq φ ψ < phaseSeparationThresholdSq k) :
    topDerivativeMultilinear hk φ hφ =
      topDerivativeMultilinear hk ψ hψ := by
  obtain ⟨c, hc⟩ :=
    phaseDegreeAtMost_eq_const_mul_of_close k ψ φ hψ hφ hclose
  subst φ
  exact topDerivativeMultilinear_const_mul hk ψ hψ c

/-- Two degree-`k` phases approximating the same target below a quarter of the separation
threshold have identical positive-order highest tensors. -/
theorem topDerivativeMultilinear_eq_of_common_approx
    {V : Type*} [Fintype V] [Nonempty V] [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (target ψ φ : V → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (hφ : PhaseDegreeAtMost k φ)
    (hψclose : phaseL2DistanceSq target ψ < phaseSeparationThresholdSq k / 4)
    (hφclose : phaseL2DistanceSq target φ < phaseSeparationThresholdSq k / 4) :
    topDerivativeMultilinear hk φ hφ =
      topDerivativeMultilinear hk ψ hψ := by
  obtain ⟨c, hc⟩ := phaseDegreeAtMost_eq_const_mul_of_common_approx
    k target ψ φ hψ hφ hψclose hφclose
  subst φ
  exact topDerivativeMultilinear_const_mul hk ψ hψ c

/-- The top tensor of a finite pointwise product is the sum of the factor top tensors. -/
theorem topDerivativeMultilinear_finset_prod
    {V ι : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (s : Finset ι) (phases : ι → V → Circle)
    (hdegree : ∀ i, PhaseDegreeAtMost k (phases i)) :
    topDerivativeMultilinear hk (fun x => ∏ i ∈ s, phases i x)
        (phaseDegreeAtMost_finset_prod s phases (fun i _ => hdegree i)) =
      ∑ i ∈ s, topDerivativeMultilinear hk (phases i) (hdegree i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have hfun : (fun x => ∏ j ∈ insert i s, phases j x) =
          fun x => phases i x * ∏ j ∈ s, phases j x := by
        funext x
        simp [hi]
      have hsplit :
          topDerivativeMultilinear hk (fun x => ∏ j ∈ insert i s, phases j x)
              (phaseDegreeAtMost_finset_prod (insert i s) phases
                (fun j _ => hdegree j)) =
            topDerivativeMultilinear hk (fun x => phases i x * ∏ j ∈ s, phases j x)
              ((hdegree i).mul
                (phaseDegreeAtMost_finset_prod s phases (fun j _ => hdegree j))) := by
        ext directions
        change topDerivativeF2 k (fun x => ∏ j ∈ insert i s, phases j x) directions =
          topDerivativeF2 k (fun x => phases i x * ∏ j ∈ s, phases j x) directions
        rw [hfun]
      calc
        topDerivativeMultilinear hk (fun x => ∏ j ∈ insert i s, phases j x) _ =
            topDerivativeMultilinear hk (fun x => phases i x * ∏ j ∈ s, phases j x)
              ((hdegree i).mul
                (phaseDegreeAtMost_finset_prod s phases (fun j _ => hdegree j))) := hsplit
        _ =
            topDerivativeMultilinear hk (phases i) (hdegree i) +
              topDerivativeMultilinear hk (fun x => ∏ j ∈ s, phases j x)
                (phaseDegreeAtMost_finset_prod s phases (fun j _ => hdegree j)) := by
          exact topDerivativeMultilinear_mul hk _ _ _ _
        _ = ∑ j ∈ insert i s,
            topDerivativeMultilinear hk (phases j) (hdegree j) := by
          rw [ih]
          simp [hi]

/-- Differentiating an exact finite phase-product identity gives a vanishing sum of top
tensors. -/
theorem sum_topDerivativeMultilinear_eq_zero_of_finset_prod_eq_one
    {V ι : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (s : Finset ι) (phases : ι → V → Circle)
    (hdegree : ∀ i, PhaseDegreeAtMost k (phases i))
    (hproduct : ∀ x, ∏ i ∈ s, phases i x = 1) :
    ∑ i ∈ s, topDerivativeMultilinear hk (phases i) (hdegree i) = 0 := by
  have hfun : (fun x => ∏ i ∈ s, phases i x) = fun _ : V => 1 := by
    funext x
    exact hproduct x
  have htop := topDerivativeMultilinear_finset_prod hk s phases hdegree
  have hzero :
      topDerivativeMultilinear hk (fun x => ∏ i ∈ s, phases i x)
          (phaseDegreeAtMost_finset_prod s phases (fun i _ => hdegree i)) = 0 := by
    ext directions
    change topDerivativeF2 k (fun x => ∏ i ∈ s, phases i x) directions = 0
    rw [hfun]
    exact MultilinearMap.congr_fun (topDerivativeMultilinear_one hk) directions
  rw [hzero] at htop
  exact htop.symm

/-- Symmetry of `topDerivativeMultilinear`, expressed by permutation of its direction lists. -/
theorem topDerivativeMultilinear_eq_of_list_perm
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions directions' : Fin k → V)
    (hperm : (List.ofFn directions).Perm (List.ofFn directions')) :
    topDerivativeMultilinear hk ψ hψ directions =
      topDerivativeMultilinear hk ψ hψ directions' := by
  apply congrArg binaryCircleBit
  exact topDerivativeAt_eq_of_perm hperm ψ 0

/-- Highest derivative tensors commute exactly with linear pullback. -/
theorem topDerivativeTensor_pullback
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    (k : ℕ) (L : W →ₗ[F2] V) (ψ : V → Circle) (directions : Fin k → W) :
    topDerivativeTensor k (pullbackPhase L.toAddMonoidHom ψ) directions =
      topDerivativeTensor k ψ (fun i ↦ L (directions i)) := by
  unfold topDerivativeTensor topDerivativeAt
  rw [iteratedMultiplicativeDerivative_pullback]
  simp only [pullbackPhase, map_zero, List.ofFn_comp']
  apply congrArg (fun hs : List V ↦ iteratedMultiplicativeDerivative hs ψ 0)
  apply List.map_congr_left
  intro x hx
  rfl

/-- Binary highest derivative tensors commute exactly with linear pullback. -/
theorem topDerivativeF2_pullback
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    (k : ℕ) (L : W →ₗ[F2] V) (ψ : V → Circle) (directions : Fin k → W) :
    topDerivativeF2 k (pullbackPhase L.toAddMonoidHom ψ) directions =
      topDerivativeF2 k ψ (fun i ↦ L (directions i)) := by
  exact congrArg binaryCircleBit (topDerivativeTensor_pullback k L ψ directions)

/-- `topDerivativeMultilinear` commutes with arbitrary linear pullback. -/
theorem topDerivativeMultilinear_pullback
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    {k : ℕ} (hk : 0 < k) (L : W →ₗ[F2] V) (ψ : V → Circle)
    (hψ : PhaseDegreeAtMost k ψ) :
    topDerivativeMultilinear hk (pullbackPhase L.toAddMonoidHom ψ)
        (hψ.pullback L.toAddMonoidHom) =
      (topDerivativeMultilinear hk ψ hψ).compLinearMap (fun _ ↦ L) := by
  ext directions
  exact topDerivativeF2_pullback k L ψ directions

/-- Affine-restriction identification (Phase H). If a local degree-`k` phase is within the
separation threshold of an affine pullback of a global degree-`k` phase, then its highest
tensor is exactly the linear pullback of the global highest tensor: the translation of the
basepoint and the scalar ambiguity from phase separation both disappear. -/
theorem topDerivativeMultilinear_eq_compLinearMap_of_close_affinePullback
    {V W : Type*} [Fintype W] [Nonempty W]
    [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (φ : W → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (hφ : PhaseDegreeAtMost k φ)
    (L : W →ₗ[F2] V) (a : V)
    (hclose : phaseL2DistanceSq φ
        (pullbackPhase L.toAddMonoidHom (translatePhase a ψ)) <
      phaseSeparationThresholdSq k) :
    topDerivativeMultilinear hk φ hφ =
      (topDerivativeMultilinear hk ψ hψ).compLinearMap (fun _ => L) := by
  calc
    topDerivativeMultilinear hk φ hφ =
        topDerivativeMultilinear hk
          (pullbackPhase L.toAddMonoidHom (translatePhase a ψ))
          ((hψ.translate a).pullback L.toAddMonoidHom) :=
      topDerivativeMultilinear_eq_of_close hk
        (pullbackPhase L.toAddMonoidHom (translatePhase a ψ)) φ
        ((hψ.translate a).pullback L.toAddMonoidHom) hφ hclose
    _ = (topDerivativeMultilinear hk (translatePhase a ψ) (hψ.translate a)).compLinearMap
          (fun _ => L) :=
      topDerivativeMultilinear_pullback hk L (translatePhase a ψ) (hψ.translate a)
    _ = (topDerivativeMultilinear hk ψ hψ).compLinearMap (fun _ => L) := by
      rw [topDerivativeMultilinear_translate]

/-- Common-target affine identification (Phase H). A local cross phase and a restricted
rounded global phase need not be compared directly: it suffices that both approximate the same
restricted derivative phase within one quarter of the separation threshold. -/
theorem topDerivativeMultilinear_eq_compLinearMap_of_common_affineApprox
    {V W : Type*} [Fintype W] [Nonempty W]
    [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    {k : ℕ} (hk : 0 < k) (target : W → Circle)
    (ψ : V → Circle) (φ : W → Circle)
    (hψ : PhaseDegreeAtMost k ψ) (hφ : PhaseDegreeAtMost k φ)
    (L : W →ₗ[F2] V) (a : V)
    (hglobalClose : phaseL2DistanceSq target
        (pullbackPhase L.toAddMonoidHom (translatePhase a ψ)) <
      phaseSeparationThresholdSq k / 4)
    (hlocalClose : phaseL2DistanceSq target φ <
      phaseSeparationThresholdSq k / 4) :
    topDerivativeMultilinear hk φ hφ =
      (topDerivativeMultilinear hk ψ hψ).compLinearMap (fun _ => L) := by
  calc
    topDerivativeMultilinear hk φ hφ =
        topDerivativeMultilinear hk
          (pullbackPhase L.toAddMonoidHom (translatePhase a ψ))
          ((hψ.translate a).pullback L.toAddMonoidHom) :=
      topDerivativeMultilinear_eq_of_common_approx hk target
        (pullbackPhase L.toAddMonoidHom (translatePhase a ψ)) φ
        ((hψ.translate a).pullback L.toAddMonoidHom) hφ
        hglobalClose hlocalClose
    _ = (topDerivativeMultilinear hk (translatePhase a ψ) (hψ.translate a)).compLinearMap
          (fun _ => L) :=
      topDerivativeMultilinear_pullback hk L (translatePhase a ψ) (hψ.translate a)
    _ = (topDerivativeMultilinear hk ψ hψ).compLinearMap (fun _ => L) := by
      rw [topDerivativeMultilinear_translate]

/-- Pulling back a pure power pulls back its binary linear root. -/
theorem linearPurePower_compLinearMap
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V] [Module F2 W]
    {k : ℕ} (v : V →ₗ[F2] F2) (L : W →ₗ[F2] V) :
    (linearPurePower k v).compLinearMap (fun _ ↦ L) = linearPurePower k (v.comp L) := by
  ext directions
  simp [linearPurePower_apply]

/-- A finite sum of vectors, each either zero or one fixed vector over `F2`, remains in the
binary line spanned by that vector. -/
theorem exists_finset_sum_eq_smul_of_eq_zero_or_eq
    {ι M : Type*} [AddCommMonoid M] [Module F2 M]
    (s : Finset ι) (f : ι → M) (x : M)
    (h : ∀ i ∈ s, f i = 0 ∨ f i = x) :
    ∃ c : F2, ∑ i ∈ s, f i = c • x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert i s hi ih =>
      have hrest : ∀ j ∈ s, f j = 0 ∨ f j = x := by
        intro j hj
        exact h j (Finset.mem_insert_of_mem hj)
      rcases ih hrest with ⟨c, hc⟩
      rcases h i (Finset.mem_insert_self i s) with hzero | heq
      · refine ⟨c, ?_⟩
        rw [Finset.sum_insert hi, hzero, zero_add, hc]
      · refine ⟨c + 1, ?_⟩
        rw [Finset.sum_insert hi, heq, hc, add_smul, one_smul]
        abel

/-- Pull a multilinear form on a row-readout space back to matrix space along one row
functional. -/
def rowPullbackMultilinear {p q k : ℕ} (u : Fin p → F2)
    (T : ((Fin k → Fin q → F2) →ₘₗ[F2] F2)) :
    ((Fin k → MatrixSpace p q) →ₘₗ[F2] F2) :=
  T.compLinearMap (fun _ ↦ rowReadoutLinear u)

@[simp]
theorem rowPullbackMultilinear_apply {p q k : ℕ} (u : Fin p → F2)
    (T : ((Fin k → Fin q → F2) →ₘₗ[F2] F2))
    (directions : Fin k → MatrixSpace p q) :
    rowPullbackMultilinear u T directions =
      T (fun j ↦ rowReadout u (directions j)) := by
  rfl

/-- Distinguished-ruling isolation from the top-order flat equations. If every other ruling
tensor is zero or one common pure power and every active-halfspace sum vanishes after row
pullback, then the distinguished tensor lies in the same binary pure-power line. -/
theorem eq_zero_or_purePower_of_active_rowPullback_sum
    {p q k : ℕ} (hk : 0 < k) (u : NonzeroVector p)
    (v : (Fin q → F2) →ₗ[F2] F2)
    (T : NonzeroVector p → ((Fin k → Fin q → F2) →ₘₗ[F2] F2))
    (hoff : ∀ w, w ≠ u → T w = 0 ∨ T w = linearPurePower k v)
    (hflat : ∀ a : Fin p → F2,
      ∑ w ∈ activeRowRulings a, rowPullbackMultilinear w.1 (T w) = 0) :
    T u = 0 ∨ T u = linearPurePower k v := by
  classical
  rcases exists_apply_eq_one_of_ne_zero u.2 with ⟨i, hui⟩
  let a : Fin p → F2 := Pi.single i 1
  let s : Finset (NonzeroVector p) := activeRowRulings a
  have huS : u ∈ s := by
    simp [s, a, activeRowRulings, dotProduct, Pi.single_apply, hui]
  let pulled : NonzeroVector p →
      ((Fin k → Fin q → F2) →ₘₗ[F2] F2) := fun w ↦
    (rowPullbackMultilinear w.1 (T w)).compLinearMap (fun _ ↦ singleRowLinear i)
  have hpulledSum : ∑ w ∈ s, pulled w = 0 := by
    ext directions
    have hflatApp := MultilinearMap.congr_fun (hflat a)
      (fun j ↦ singleRowLinear i (directions j))
    simpa [s, pulled, rowPullbackMultilinear] using hflatApp
  have hpulledU : pulled u = T u := by
    ext directions
    simp [pulled, rowPullbackMultilinear, rowReadout_singleRowMatrix_eq_smul, hui]
  have hoffPulled :
      ∀ w ∈ s.erase u, pulled w = 0 ∨ pulled w = linearPurePower k v := by
    intro w hw
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    rcases hoff w hwu with hzero | hpure
    · left
      ext directions
      simp [pulled, rowPullbackMultilinear, hzero]
    · rcases f2_eq_zero_or_one (w.1 i) with hwi | hwi
      · left
        ext directions
        simp [pulled, rowPullbackMultilinear, hpure,
          rowReadout_singleRowMatrix_eq_smul, hwi, linearPurePower_apply,
          Nat.ne_of_gt hk]
      · right
        ext directions
        simp [pulled, rowPullbackMultilinear, hpure,
          rowReadout_singleRowMatrix_eq_smul, hwi, linearPurePower_apply]
  rcases exists_finset_sum_eq_smul_of_eq_zero_or_eq
      (s.erase u) pulled (linearPurePower k v) hoffPulled with ⟨c, hc⟩
  have hsplit : (∑ w ∈ s.erase u, pulled w) + pulled u = 0 := by
    exact (s.sum_erase_add (fun w ↦ pulled w) huS).trans hpulledSum
  rw [hc, hpulledU] at hsplit
  have hTu : T u = c • linearPurePower k v :=
    (eq_of_add_eq_zero_f2 hsplit).symm
  rcases f2_eq_zero_or_one c with hzero | hone
  · left
    rw [hTu, hzero, zero_smul]
  · right
    rw [hTu, hone, one_smul]

/-- The top tensor of a phase factoring through one binary functional is a scalar multiple
of the corresponding pure power. The scalar is the top tensor of the one-dimensional phase
evaluated in the all-one directions. -/
theorem topDerivativeMultilinear_binaryFactor
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (η : F2 → Circle) (hη : PhaseDegreeAtMost k η)
    (v : V →ₗ[F2] F2) :
    topDerivativeMultilinear hk (pullbackPhase v.toAddMonoidHom η)
        (hη.pullback v.toAddMonoidHom) =
      (topDerivativeMultilinear hk η hη (fun _ ↦ 1)) • linearPurePower k v := by
  ext directions
  rw [smul_apply, linearPurePower_apply]
  change topDerivativeF2 k (pullbackPhase v.toAddMonoidHom η) directions =
    topDerivativeF2 k η (fun _ ↦ 1) * ∏ i, v (directions i)
  rw [topDerivativeF2_pullback]
  change topDerivativeMultilinear hk η hη (fun i ↦ v (directions i)) =
    topDerivativeMultilinear hk η hη (fun _ ↦ 1) * ∏ i, v (directions i)
  calc
    topDerivativeMultilinear hk η hη (fun i ↦ v (directions i)) =
        topDerivativeMultilinear hk η hη
          (fun i ↦ v (directions i) • (1 : F2)) := by
      simp
    _ = (∏ i, v (directions i)) •
        topDerivativeMultilinear hk η hη (fun _ ↦ 1) := by
      exact MultilinearMap.map_smul_univ _ _ _
    _ = topDerivativeMultilinear hk η hη (fun _ ↦ 1) *
        ∏ i, v (directions i) := by
      simp [smul_eq_mul, mul_comm]

/-- A binary-factor phase has either zero top tensor or the pure power of its factor.
Thus ruling phases of one generalized cross that factor through the same functional share the
same possible nonzero root. -/
theorem topDerivativeMultilinear_binaryFactor_eq_zero_or_purePower
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (η : F2 → Circle) (hη : PhaseDegreeAtMost k η)
    (v : V →ₗ[F2] F2) :
    topDerivativeMultilinear hk (pullbackPhase v.toAddMonoidHom η)
        (hη.pullback v.toAddMonoidHom) = 0 ∨
      topDerivativeMultilinear hk (pullbackPhase v.toAddMonoidHom η)
          (hη.pullback v.toAddMonoidHom) = linearPurePower k v := by
  rw [topDerivativeMultilinear_binaryFactor hk η hη v]
  rcases f2_eq_zero_or_one (topDerivativeMultilinear hk η hη (fun _ ↦ 1)) with
    hzero | hone
  · left
    rw [hzero, zero_smul]
  · right
    rw [hone, one_smul]

/-- A bounded-degree phase which factors through a nonzero binary functional has top tensor
equal to a scalar multiple of that functional's pure power. No separate degree hypothesis on
the one-dimensional factor is needed. -/
theorem topDerivativeMultilinear_eq_smul_purePower_of_eq_pullback
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (η : F2 → Circle) (v : V →ₗ[F2] F2) (hv : v ≠ 0)
    (hfactor : ψ = pullbackPhase v.toAddMonoidHom η) :
    ∃ c : F2, topDerivativeMultilinear hk ψ hψ = c • linearPurePower k v := by
  have hex : ∃ x : V, v x ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext x
    exact h x
  rcases hex with ⟨x₀, hx₀⟩
  have hx₀one : v x₀ = 1 := (f2_eq_zero_or_one (v x₀)).resolve_left hx₀
  let c : F2 := topDerivativeMultilinear hk ψ hψ (fun _ ↦ x₀)
  refine ⟨c, ?_⟩
  ext directions
  rw [smul_apply, linearPurePower_apply]
  have hdepends :
      topDerivativeMultilinear hk ψ hψ directions =
        topDerivativeMultilinear hk ψ hψ
          (fun i ↦ v (directions i) • x₀) := by
    change topDerivativeF2 k ψ directions =
      topDerivativeF2 k ψ (fun i ↦ v (directions i) • x₀)
    rw [hfactor, topDerivativeF2_pullback, topDerivativeF2_pullback]
    congr 1
    funext i
    simp [hx₀one]
  rw [hdepends]
  calc
    topDerivativeMultilinear hk ψ hψ (fun i ↦ v (directions i) • x₀) =
        (∏ i, v (directions i)) •
          topDerivativeMultilinear hk ψ hψ (fun _ ↦ x₀) := by
      exact MultilinearMap.map_smul_univ _ _ _
    _ = c * ∏ i, v (directions i) := by
      simp [c, smul_eq_mul, mul_comm]

/-- Fiber factorization through a nonzero binary functional forces the top tensor to be
either zero or the corresponding pure power. -/
theorem topDerivativeMultilinear_eq_zero_or_purePower_of_eq_pullback
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (η : F2 → Circle) (v : V →ₗ[F2] F2) (hv : v ≠ 0)
    (hfactor : ψ = pullbackPhase v.toAddMonoidHom η) :
    topDerivativeMultilinear hk ψ hψ = 0 ∨
      topDerivativeMultilinear hk ψ hψ = linearPurePower k v := by
  rcases topDerivativeMultilinear_eq_smul_purePower_of_eq_pullback
      hk ψ hψ η v hv hfactor with ⟨c, hc⟩
  rcases f2_eq_zero_or_one c with hzero | hone
  · left
    rw [hc, hzero, zero_smul]
  · right
    rw [hc, hone, one_smul]

/-- In a two-ruling Fourier expansion, every row ruling other than the distinguished one
contains at most the single column frequency `v`. This is the exact local generalized-cross
calculation that makes its off-distinguished phase depend on only one binary functional. -/
theorem rowRulingMarginal_eq_singleFrequency_of_twoRuling_expansion
    {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (rowCoeff : (Fin q → F2) → ℝ) (columnCoeff : (Fin p → F2) → ℝ)
    (hexp : ∀ T : MatrixSpace p q,
      f T =
        (∑ w : Fin q → F2,
          rowCoeff w * matrixCharacter (outerProduct u w) T) +
        ∑ x : Fin p → F2,
          columnCoeff x * matrixCharacter (outerProduct x v) T)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (z : Fin q → F2) :
    rowRulingMarginal f r z =
      matrixFourierCoeff f (outerProduct r.1 v) *
        Grassmann.f2Sign (dotProduct v z) := by
  unfold rowRulingMarginal
  let v₀ : NonzeroVector q := ⟨v, hv⟩
  rw [Finset.sum_eq_single v₀]
  · intro w _ hwne
    have hcoeff : matrixFourierCoeff f (outerProduct r.1 w.1) = 0 := by
      apply matrixFourierCoeff_eq_zero_of_twoRuling_expansion
        f u v rowCoeff columnCoeff hexp
      · intro a heq
        by_cases ha : a = 0
        · subst a
          have houterZero : outerProduct u (0 : Fin q → F2) = 0 := by
            ext i j
            simp [outerProduct]
          rw [houterZero] at heq
          apply outerProduct_ne_zero r.2 w.2
          exact heq
        · have hfactors :=
            (outerProduct_eq_outerProduct_iff r.2 hu w.2 ha).mp heq
          exact hru hfactors.1
      · intro x heq
        by_cases hx : x = 0
        · subst x
          have houterZero : outerProduct (0 : Fin p → F2) v = 0 := by
            ext i j
            simp [outerProduct]
          rw [houterZero] at heq
          apply outerProduct_ne_zero r.2 w.2
          exact heq
        · have hfactors :=
            (outerProduct_eq_outerProduct_iff r.2 hx w.2 hv).mp heq
          apply hwne
          apply Subtype.ext
          exact hfactors.2
    rw [hcoeff, zero_mul]
  · simp

/-- In a Fourier expansion supported on one column ruling, every row marginal contains
exactly the single frequency selected by that column. -/
theorem rowRulingMarginal_eq_singleFrequency_of_columnRuling_expansion
    {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (v : Fin q → F2) (hv : v ≠ 0)
    (columnCoeff : (Fin p → F2) → ℝ)
    (hexp : ∀ T : MatrixSpace p q,
      f T = ∑ x : Fin p → F2,
        columnCoeff x * matrixCharacter (outerProduct x v) T)
    (r : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal f r z =
      matrixFourierCoeff f (outerProduct r.1 v) *
        Grassmann.f2Sign (dotProduct v z) := by
  unfold rowRulingMarginal
  let v₀ : NonzeroVector q := ⟨v, hv⟩
  rw [Finset.sum_eq_single v₀]
  · intro w _ hwne
    have hcoeff : matrixFourierCoeff f (outerProduct r.1 w.1) = 0 := by
      apply matrixFourierCoeff_eq_zero_of_twoRuling_expansion
        f (0 : Fin p → F2) v (0 : (Fin q → F2) → ℝ) columnCoeff
      · intro T
        simp [hexp T]
      · intro a heq
        have houterZero : outerProduct (0 : Fin p → F2) a = 0 := by
          ext i j
          simp [outerProduct]
        rw [houterZero] at heq
        apply outerProduct_ne_zero r.2 w.2
        exact heq
      · intro x heq
        by_cases hx : x = 0
        · subst x
          have houterZero : outerProduct (0 : Fin p → F2) v = 0 := by
            ext i j
            simp [outerProduct]
          rw [houterZero] at heq
          apply outerProduct_ne_zero r.2 w.2
          exact heq
        · have hfactors :=
            (outerProduct_eq_outerProduct_iff r.2 hx w.2 hv).mp heq
          apply hwne
          apply Subtype.ext
          exact hfactors.2
    rw [hcoeff, zero_mul]
  · simp

/-- Every row marginal of a nonconstant-direction column sketch is its selected Walsh
frequency, with amplitude given by the corresponding matrix Fourier coefficient. -/
theorem rowRulingMarginal_columnSketch_eq_singleFrequency
    {p q : ℕ} (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign) (r : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal
        (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ)) r z =
      matrixFourierCoeff
          (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ))
          (outerProduct r.1 v) *
        Grassmann.f2Sign (dotProduct v z) := by
  apply rowRulingMarginal_eq_singleFrequency_of_columnRuling_expansion
    (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ)) v hv
    (vectorFourierCoeff (fun x => ((ψ x : Sign) : ℝ)))
  intro T
  rw [Cross.columnSketch_apply]
  exact columnReadout_fourierExpansion v (fun x => ((ψ x : Sign) : ℝ)) T

/-- A column sketch in the zero direction is constant on matrix space, so every nonzero
row ruling has zero marginal. -/
theorem rowRulingMarginal_columnSketch_zero_eq_zero
    {p q : ℕ} (ψ : (Fin p → F2) → Sign)
    (r : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal
        (fun T => ((Cross.columnSketch (0 : Fin q → F2) ψ T : Sign) : ℝ)) r z = 0 := by
  unfold rowRulingMarginal
  apply Finset.sum_eq_zero
  intro w _
  have hcoeff : matrixFourierCoeff
      (fun T => ((Cross.columnSketch (0 : Fin q → F2) ψ T : Sign) : ℝ))
      (outerProduct r.1 w.1) = 0 := by
    apply matrixFourierCoeff_eq_zero_of_twoRuling_expansion
      (fun T => ((Cross.columnSketch (0 : Fin q → F2) ψ T : Sign) : ℝ))
      (0 : Fin p → F2) (0 : Fin q → F2)
      (0 : (Fin q → F2) → ℝ)
      (vectorFourierCoeff (fun x => ((ψ x : Sign) : ℝ)))
    · intro T
      rw [Cross.columnSketch_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      exact columnReadout_fourierExpansion 0 (fun x => ((ψ x : Sign) : ℝ)) T
    · intro a heq
      have houterZero : outerProduct (0 : Fin p → F2) a = 0 := by
        ext i j
        simp [outerProduct]
      rw [houterZero] at heq
      apply outerProduct_ne_zero r.2 w.2
      exact heq
    · intro x heq
      have houterZero : outerProduct x (0 : Fin q → F2) = 0 := by
        ext i j
        simp [outerProduct]
      rw [houterZero] at heq
      apply outerProduct_ne_zero r.2 w.2
      exact heq
  rw [hcoeff, zero_mul]

/-- A pure row sketch has zero marginal on every row ruling other than its selected one. -/
theorem rowRulingMarginal_rowSketch_eq_zero_of_ne
    {p q : ℕ} (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (z : Fin q → F2) :
    rowRulingMarginal
        (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)) r z = 0 := by
  unfold rowRulingMarginal
  apply Finset.sum_eq_zero
  intro w _
  have hcoeff : matrixFourierCoeff
      (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ))
      (outerProduct r.1 w.1) = 0 := by
    apply matrixFourierCoeff_eq_zero_of_twoRuling_expansion
      (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ))
      u (0 : Fin q → F2)
      (vectorFourierCoeff (fun z => ((φ z : Sign) : ℝ)))
      (0 : (Fin p → F2) → ℝ)
    · intro T
      rw [Cross.rowSketch_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact rowReadout_fourierExpansion u (fun z => ((φ z : Sign) : ℝ)) T
    · intro a heq
      by_cases ha : a = 0
      · subst a
        have houterZero : outerProduct u (0 : Fin q → F2) = 0 := by
          ext i j
          simp [outerProduct]
        rw [houterZero] at heq
        apply outerProduct_ne_zero r.2 w.2
        exact heq
      · by_cases hu : u = 0
        · subst u
          have houterZero : outerProduct (0 : Fin p → F2) a = 0 := by
            ext i j
            simp [outerProduct]
          rw [houterZero] at heq
          apply outerProduct_ne_zero r.2 w.2
          exact heq
        · have hfactors :=
            (outerProduct_eq_outerProduct_iff r.2 hu w.2 ha).mp heq
          exact hru hfactors.1
    · intro x heq
      have houterZero : outerProduct x (0 : Fin q → F2) = 0 := by
        ext i j
        simp [outerProduct]
      rw [houterZero] at heq
      apply outerProduct_ne_zero r.2 w.2
      exact heq
  rw [hcoeff, zero_mul]

/-- Every off-distinguished row marginal of a mixed generalized cross is a single Walsh
frequency in its selected column direction. -/
theorem rowRulingMarginal_mixedCross_eq_singleFrequency
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (z : Fin q → F2) :
    rowRulingMarginal
        (fun T => ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ)) r z =
      matrixFourierCoeff
          (fun T => ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ))
          (outerProduct r.1 v) *
        Grassmann.f2Sign (dotProduct v z) := by
  apply rowRulingMarginal_eq_singleFrequency_of_twoRuling_expansion
    (fun T => ((Cross.mixedCross u v hu hv σ φ ψ T : Sign) : ℝ))
    u v hu hv
    (vectorFourierCoeff (rowBranchGate v σ (fun y => ((φ y : Sign) : ℝ))))
    (vectorFourierCoeff (columnBranchGate u σ (fun y => ((ψ y : Sign) : ℝ))))
    (fun T => mixedCross_fourierExpansion u v hu hv σ φ ψ T) r hru z

/-- The circle-valued exponential phase associated to a real function. -/
def realExponentialUnitPhase {q : ℕ} (a : (Fin q → F2) → ℝ) :
    (Fin q → F2) → Circle :=
  fun z => ⟨Complex.exp (Real.pi * (a z : ℂ) * Complex.I), by
    change dist (Complex.exp _) 0 = 1
    rw [dist_zero_right, Complex.norm_exp]
    simp⟩

/-- The exact derivative unit phase is the multiplicative derivative of the underlying
real exponential phase. -/
theorem multiplicativeDerivative_realExponentialUnitPhase
    {q : ℕ} (a : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    multiplicativeDerivative t (realExponentialUnitPhase a) =
      derivativeUnitPhase a t := by
  funext z
  apply Subtype.ext
  change Complex.exp (Real.pi * (a (z + t) : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (a z : ℂ) * Complex.I))⁻¹ =
    Complex.exp (Real.pi * ((a (z + t) - a z : ℝ) : ℂ) * Complex.I)
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Swapping the translation direction with the first tensor direction preserves the full
iterated derivative. -/
theorem topDerivativeAt_derivativeUnitPhase_swap
    {q : ℕ} (a : (Fin q → F2) → ℝ) (t h : Fin q → F2)
    (hs : List (Fin q → F2)) :
    topDerivativeAt (h :: hs) (derivativeUnitPhase a t) 0 =
      topDerivativeAt (t :: hs) (derivativeUnitPhase a h) 0 := by
  rw [← multiplicativeDerivative_realExponentialUnitPhase a t,
    ← multiplicativeDerivative_realExponentialUnitPhase a h]
  unfold topDerivativeAt
  simp only [iteratedMultiplicativeDerivative]
  rw [multiplicativeDerivative_comm h t]

/-- Encoded highest tensors are symmetric between the translation direction and their
first multilinear input. -/
theorem topDerivativeF2_derivativeUnitPhase_cons_swap
    {q k : ℕ} (a : (Fin q → F2) → ℝ) (t h : Fin q → F2)
    (directions : Fin k → Fin q → F2) :
    topDerivativeF2 (k + 1) (derivativeUnitPhase a t) (Fin.cons h directions) =
      topDerivativeF2 (k + 1) (derivativeUnitPhase a h) (Fin.cons t directions) := by
  unfold topDerivativeF2 topDerivativeTensor
  apply congrArg binaryCircleBit
  simpa using topDerivativeAt_derivativeUnitPhase_swap a t h (List.ofFn directions)

/-- The one-dimensional derivative phase associated to a scalar multiple of the binary
Walsh character. -/
def binaryWalshDerivativeUnitPhase (c : ℝ) (s b : F2) : Circle :=
  ⟨Complex.exp
      (Real.pi *
        ((c * Grassmann.f2Sign (b + s) -
          c * Grassmann.f2Sign b : ℝ) : ℂ) * Complex.I), by
    change dist (Complex.exp _) 0 = 1
    rw [dist_zero_right, Complex.norm_exp]
    simp⟩

/-- The derivative phase of a single Walsh frequency factors exactly through its binary
linear frequency functional. -/
theorem derivativeUnitPhase_singleWalsh_eq_pullback
    {q : ℕ} (c : ℝ) (v t : Fin q → F2) :
    derivativeUnitPhase
        (fun z => c * Grassmann.f2Sign (dotProduct v z)) t =
      pullbackPhase (dotFunctional v).toAddMonoidHom
        (binaryWalshDerivativeUnitPhase c (dotProduct v t)) := by
  funext z
  apply Subtype.ext
  have hdot : dotProduct v (z + t) = dotProduct v z + dotProduct v t := by
    change dotFunctional v (z + t) = dotFunctional v z + dotFunctional v t
    rw [map_add]
  change derivativePhase
      (fun y => c * Grassmann.f2Sign (dotProduct v y)) t z =
    Complex.exp
      (Real.pi *
        ((c * Grassmann.f2Sign (dotProduct v z + dotProduct v t) -
          c * Grassmann.f2Sign (dotProduct v z) : ℝ) : ℂ) * Complex.I)
  unfold derivativePhase additiveDerivative
  simp only
  rw [hdot]

/-- A translation orthogonal to a Walsh frequency has identically trivial derivative
phase. -/
theorem derivativeUnitPhase_singleWalsh_eq_one_of_dotProduct_eq_zero
    {q : ℕ} (c : ℝ) (v t : Fin q → F2) (ht : dotProduct v t = 0) :
    derivativeUnitPhase
        (fun z => c * Grassmann.f2Sign (dotProduct v z)) t =
      fun _ => 1 := by
  rw [derivativeUnitPhase_singleWalsh_eq_pullback, ht]
  funext z
  apply Subtype.ext
  simp [pullbackPhase, binaryWalshDerivativeUnitPhase]

/-- The exact derivative-phase family is normalized at the zero direction. -/
@[simp]
theorem derivativeUnitPhase_zero {q : ℕ} (a : (Fin q → F2) → ℝ) :
    derivativeUnitPhase a 0 = fun _ => 1 := by
  funext z
  apply Subtype.ext
  simp [derivativeUnitPhase, derivativePhase, additiveDerivative]

/-- The exact derivative-phase family obeys the translated multiplicative cocycle law. -/
theorem derivativeUnitPhase_add {q : ℕ} (a : (Fin q → F2) → ℝ)
    (s t z : Fin q → F2) :
    derivativeUnitPhase a (s + t) z =
      derivativeUnitPhase a s (z + t) * derivativeUnitPhase a t z := by
  apply Subtype.ext
  exact derivativePhase_add a s t z

/-- The highest tensor of an exact derivative-phase family is additive in the translation
direction; this is the linearity used in the nonconstant-layer case of Phase I. -/
theorem topDerivativeMultilinear_derivativeUnitPhase_add
    {q k : ℕ} (hk : 0 < k) (a : (Fin q → F2) → ℝ)
    (hdegree : ∀ t : Fin q → F2, PhaseDegreeAtMost k (derivativeUnitPhase a t))
    (s t : Fin q → F2) :
    topDerivativeMultilinear hk (derivativeUnitPhase a (s + t)) (hdegree (s + t)) =
      topDerivativeMultilinear hk (derivativeUnitPhase a s) (hdegree s) +
        topDerivativeMultilinear hk (derivativeUnitPhase a t) (hdegree t) := by
  have hcocycle : derivativeUnitPhase a (s + t) =
      fun z => translatePhase t (derivativeUnitPhase a s) z *
        derivativeUnitPhase a t z := by
    funext z
    exact derivativeUnitPhase_add a s t z
  ext directions
  change topDerivativeF2 k (derivativeUnitPhase a (s + t)) directions =
    topDerivativeF2 k (derivativeUnitPhase a s) directions +
      topDerivativeF2 k (derivativeUnitPhase a t) directions
  rw [hcocycle]
  have hmul := MultilinearMap.congr_fun
    (topDerivativeMultilinear_mul hk
      (translatePhase t (derivativeUnitPhase a s)) (derivativeUnitPhase a t)
      ((hdegree s).translate t) (hdegree t)) directions
  change topDerivativeF2 k
      (fun z => translatePhase t (derivativeUnitPhase a s) z *
        derivativeUnitPhase a t z) directions =
    topDerivativeF2 k (translatePhase t (derivativeUnitPhase a s)) directions +
      topDerivativeF2 k (derivativeUnitPhase a t) directions at hmul
  have htranslate := MultilinearMap.congr_fun
    (topDerivativeMultilinear_translate hk (derivativeUnitPhase a s) (hdegree s) t)
    directions
  change topDerivativeF2 k (translatePhase t (derivativeUnitPhase a s)) directions =
    topDerivativeF2 k (derivativeUnitPhase a s) directions at htranslate
  rw [htranslate] at hmul
  exact hmul

/-- The highest tensor of the zero translation direction vanishes. -/
theorem topDerivativeMultilinear_derivativeUnitPhase_zero
    {q k : ℕ} (hk : 0 < k) (a : (Fin q → F2) → ℝ)
    (hdegree : ∀ t : Fin q → F2, PhaseDegreeAtMost k (derivativeUnitPhase a t)) :
    topDerivativeMultilinear hk (derivativeUnitPhase a 0) (hdegree 0) = 0 := by
  let T := topDerivativeMultilinear hk (derivativeUnitPhase a 0) (hdegree 0)
  have hadd : T = T + T := by
    have h := topDerivativeMultilinear_derivativeUnitPhase_add hk a hdegree 0 0
    change T = T + T at h
    exact h
  calc
    T = T + T := hadd
    _ = (2 : F2) • T := (two_smul F2 T).symm
    _ = (0 : F2) • T := by rw [show (2 : F2) = 0 by decide]
    _ = 0 := zero_smul F2 T

/-- The highest tensors of a bounded-degree derivative-phase family as a binary linear map in
the translation direction, used in the nonconstant-layer case of Phase I. -/
def derivativeTopTensorLinearMap
    {q k : ℕ} (hk : 0 < k) (a : (Fin q → F2) → ℝ)
    (hdegree : ∀ t : Fin q → F2, PhaseDegreeAtMost k (derivativeUnitPhase a t)) :
    (Fin q → F2) →ₗ[F2]
      ((Fin k → Fin q → F2) →ₘₗ[F2] F2) where
  toFun t := topDerivativeMultilinear hk (derivativeUnitPhase a t) (hdegree t)
  map_add' := topDerivativeMultilinear_derivativeUnitPhase_add hk a hdegree
  map_smul' := by
    intro c t
    rcases f2_eq_zero_or_one c with hc | hc
    · subst c
      simp
    · subst c
      simp

/-- If the nonzero highest tensors of an exact derivative-phase family are one fixed
pure power, then the translation directions with zero highest tensor are exactly the
kernel of the underlying frequency functional. This identifies the nonconstant Phase I
kernel rather than merely bounding its codimension. -/
theorem ker_derivativeTopTensorLinearMap_eq_ker_dotFunctional_of_purePower
    {q k : ℕ} (a : (Fin q → F2) → ℝ)
    (hdegree : ∀ t : Fin q → F2,
      PhaseDegreeAtMost (k + 1) (derivativeUnitPhase a t))
    (v : Fin q → F2) (hv : v ≠ 0)
    (hclass : ∀ t : Fin q → F2,
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegree t = 0 ∨
        derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegree t =
          linearPurePower (k + 1) (dotFunctional v))
    (hnonzero : ∃ s : Fin q → F2,
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegree s =
        linearPurePower (k + 1) (dotFunctional v)) :
    LinearMap.ker
        (derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegree) =
      LinearMap.ker (dotFunctional v) := by
  classical
  let E := derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegree
  let P := linearPurePower (k + 1) (dotFunctional v)
  rcases hnonzero with ⟨s, hs⟩
  rcases exists_apply_eq_one_of_ne_zero hv with ⟨i, hvi⟩
  let x : Fin q → F2 := Pi.single i 1
  have hx : dotProduct v x = 1 := by
    simp [x, dotProduct, Pi.single_apply, hvi]
  have hEx : E x = P := by
    rcases hclass x with hxzero | hxpure
    · have hswap := topDerivativeF2_derivativeUnitPhase_cons_swap
          a s x (fun _ : Fin k ↦ x)
      change E s (Fin.cons x (fun _ : Fin k ↦ x)) =
        E x (Fin.cons s (fun _ : Fin k ↦ x)) at hswap
      change E s = P at hs
      change E x = 0 at hxzero
      rw [hs, hxzero] at hswap
      simp [P, linearPurePower_apply, Fin.prod_univ_succ, hx] at hswap
    · exact hxpure
  have heval (t : Fin q → F2) :
      E t (Fin.cons x (fun _ : Fin k ↦ x)) = dotProduct v t := by
    have hswap := topDerivativeF2_derivativeUnitPhase_cons_swap
      a t x (fun _ : Fin k ↦ x)
    change E t (Fin.cons x (fun _ : Fin k ↦ x)) =
      E x (Fin.cons t (fun _ : Fin k ↦ x)) at hswap
    rw [hEx] at hswap
    simpa [P, linearPurePower_apply, Fin.prod_univ_succ, hx] using hswap
  ext t
  change E t = 0 ↔ dotProduct v t = 0
  constructor
  · intro ht
    have htEval := heval t
    rw [ht] at htEval
    exact htEval.symm
  · intro hvt
    rcases hclass t with htzero | htpure
    · exact htzero
    · have htEval := heval t
      change E t = P at htpure
      rw [htpure] at htEval
      simp [P, linearPurePower_apply, Fin.prod_univ_succ, hx, hvt] at htEval

/-- The derivative phase (Phase E) of the row-ruling marginal of a generalized cross at ruling
`r` and direction `t`. -/
def Cross.rowRulingPhase {p q : ℕ} (G : Cross p q) (r : NonzeroVector p)
    (t : Fin q → F2) : (Fin q → F2) → Circle :=
  derivativeUnitPhase
    (rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r) t

/-- The complete ruling-phase kernel of a generalized cross (Phase I): the directions `t` on
which every row-ruling derivative phase is identically one. -/
def Cross.completeRowRulingPhaseKernel {p q : ℕ} (G : Cross p q) :
    Submodule F2 (Fin q → F2) where
  carrier := {t | ∀ r z, G.rowRulingPhase r t z = 1}
  zero_mem' := by
    intro r z
    unfold Cross.rowRulingPhase
    rw [derivativeUnitPhase_zero]
  add_mem' := by
    intro s t hs ht r z
    unfold Cross.rowRulingPhase at hs ht ⊢
    rw [derivativeUnitPhase_add, hs, ht, one_mul]
  smul_mem' := by
    intro c t ht
    rcases f2_eq_zero_or_one c with hc | hc
    · rw [hc, zero_smul]
      intro r z
      unfold Cross.rowRulingPhase
      rw [derivativeUnitPhase_zero]
    · rw [hc, one_smul]
      exact ht

theorem Cross.mem_completeRowRulingPhaseKernel_iff {p q : ℕ}
    (G : Cross p q) (t : Fin q → F2) :
    t ∈ G.completeRowRulingPhaseKernel ↔ ∀ r z, G.rowRulingPhase r t z = 1 := by
  rfl

/-- Phase I constant-layer theorem for a generalized cross. If all ruling
phases are constant and every binary plane contains a nonzero complete-kernel direction,
then the complete row-ruling phase kernel has codimension at most one. -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_le_one_of_constant
    {p q : ℕ} (G : Cross p q)
    (hconstant : ∀ (r : NonzeroVector p) (t z : Fin q → F2),
      G.rowRulingPhase r t z = G.rowRulingPhase r t 0)
    (hplane : ∀ x y : Fin q → F2, ∃ a b : F2,
      (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ G.completeRowRulingPhaseKernel) :
    Module.finrank F2
        ((Fin q → F2) ⧸ G.completeRowRulingPhaseKernel) ≤ 1 := by
  let Ψ : NonzeroVector p → (Fin q → F2) → (Fin q → F2) → Circle :=
    fun r t z ↦ G.rowRulingPhase r t z
  have hzero : ∀ r z, Ψ r 0 z = 1 := by
    intro r z
    unfold Ψ Cross.rowRulingPhase
    rw [derivativeUnitPhase_zero]
  have hcocycle : ∀ r s t z, Ψ r (s + t) z = Ψ r s (z + t) * Ψ r t z := by
    intro r s t z
    unfold Ψ Cross.rowRulingPhase
    exact derivativeUnitPhase_add
      (rowRulingMarginal (fun T ↦ ((G T : Sign) : ℝ)) r) s t z
  have hconstantΨ : ∀ r t z, Ψ r t z = Ψ r t 0 := by
    exact hconstant
  have hplaneΨ : ∀ x y : Fin q → F2, ∃ a b : F2,
      (a ≠ 0 ∨ b ≠ 0) ∧ ∀ r z, Ψ r (a • x + b • y) z = 1 := by
    intro x y
    obtain ⟨a, b, hab, hmem⟩ := hplane x y
    refine ⟨a, b, hab, ?_⟩
    rw [Cross.mem_completeRowRulingPhaseKernel_iff] at hmem
    exact hmem
  have hcodim := finrank_quotient_ker_constantPhaseCocycleLinearMap_le_one
    Ψ hzero hcocycle hconstantΨ hplaneΨ
  have hkernel :
      LinearMap.ker
          (constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstantΨ) =
        G.completeRowRulingPhaseKernel := by
    ext t
    rw [mem_ker_constantPhaseCocycleLinearMap_iff]
    exact G.mem_completeRowRulingPhaseKernel_iff t |>.symm
  rw [← hkernel]
  exact hcodim

/-- The complete phase kernel is contained in the kernel of every row ruling's linear
highest-tensor map. -/
theorem Cross.completeRowRulingPhaseKernel_le_ker_derivativeTopTensorLinearMap
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q) (r : NonzeroVector p)
    (hdegree : ∀ t : Fin q → F2, PhaseDegreeAtMost k (G.rowRulingPhase r t)) :
    G.completeRowRulingPhaseKernel ≤
      LinearMap.ker (derivativeTopTensorLinearMap hk
        (rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r) hdegree) := by
  intro t ht
  rw [Cross.mem_completeRowRulingPhaseKernel_iff] at ht
  have hphase : G.rowRulingPhase r t = fun _ => 1 := by
    funext z
    exact ht r z
  change derivativeTopTensorLinearMap hk
      (rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r) hdegree t = 0
  ext directions
  change topDerivativeF2 k (G.rowRulingPhase r t) directions = 0
  rw [hphase]
  change binaryCircleBit
    (topDerivativeTensor k (fun _ : Fin q → F2 => 1) directions) = 0
  unfold topDerivativeTensor topDerivativeAt
  rw [iteratedMultiplicativeDerivative_one]
  exact binaryCircleBit_one

/-- Pull a generalized cross's ruling phase back to matrix space along its row readout. -/
def Cross.matrixRowRulingPhase {p q : ℕ} (G : Cross p q) (r : NonzeroVector p)
    (t : Fin q → F2) : MatrixSpace p q → Circle :=
  pullbackPhase (rowReadoutLinear r.1).toAddMonoidHom (G.rowRulingPhase r t)

/-- The exact Phase E flat identity expressed as a product of circle-valued matrix phases. -/
theorem Cross.prod_matrixRowRulingPhase_active_eq_one
    {p q : ℕ} (G : Cross p q) (r : Fin p → F2) (t : Fin q → F2)
    (T : MatrixSpace p q) :
    ∏ u ∈ activeRowRulings r, G.matrixRowRulingPhase u t T = 1 := by
  let inclusion : Circle →* ℂ := {
    toFun z := z
    map_one' := rfl
    map_mul' _ _ := rfl }
  apply Subtype.ext
  change inclusion (∏ u ∈ activeRowRulings r, G.matrixRowRulingPhase u t T) = inclusion 1
  rw [map_prod, map_one]
  change (∏ u ∈ activeRowRulings r,
    derivativePhase (rowRulingMarginal (fun S => ((G S : Sign) : ℝ)) u)
      t (rowReadout u.1 T)) = 1
  exact prod_derivativePhase_rowRulingMarginal_eq_one_of_highRankTail_eq_zero
    (fun S => G S) G.highRankTail_eq_zero r t T

/-- Every ruling phase of a nonzero column sketch is trivial along a direction orthogonal
to its selected column frequency. -/
theorem Cross.rowRulingPhase_columnSketch_eq_one_of_dotProduct_eq_zero
    {p q : ℕ} (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign) (t : Fin q → F2) (ht : dotProduct v t = 0)
    (r : NonzeroVector p) :
    (Cross.columnSketch v ψ).rowRulingPhase r t = fun _ => 1 := by
  let G : Cross p q := Cross.columnSketch v ψ
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  have hmargin : rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r =
      fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_columnSketch_eq_singleFrequency v hv ψ r z
  unfold Cross.rowRulingPhase
  rw [hmargin]
  exact derivativeUnitPhase_singleWalsh_eq_one_of_dotProduct_eq_zero c v t ht

/-- A column sketch with zero selected frequency has identically trivial ruling phases in
every translation direction. -/
theorem Cross.rowRulingPhase_columnSketch_zero_eq_one
    {p q : ℕ} (ψ : (Fin p → F2) → Sign) (t : Fin q → F2)
    (r : NonzeroVector p) :
    (Cross.columnSketch (0 : Fin q → F2) ψ).rowRulingPhase r t = fun _ => 1 := by
  have hmargin : rowRulingMarginal
      (fun T => ((Cross.columnSketch (0 : Fin q → F2) ψ T : Sign) : ℝ)) r = 0 := by
    funext z
    exact rowRulingMarginal_columnSketch_zero_eq_zero ψ r z
  unfold Cross.rowRulingPhase
  rw [hmargin]
  funext z
  apply Subtype.ext
  simp [derivativeUnitPhase, derivativePhase, additiveDerivative]

/-- For every column sketch, including the zero-frequency constructor, the kernel of its
selected Walsh functional lies in the complete Phase I kernel. -/
theorem Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_columnSketch
    {p q : ℕ} (v : Fin q → F2) (ψ : (Fin p → F2) → Sign) :
    LinearMap.ker (dotFunctional v) ≤
      (Cross.columnSketch v ψ).completeRowRulingPhaseKernel := by
  intro t ht
  rw [Cross.mem_completeRowRulingPhaseKernel_iff]
  intro r z
  by_cases hv : v = 0
  · subst v
    rw [Cross.rowRulingPhase_columnSketch_zero_eq_one]
  · have hdot : dotProduct v t = 0 := by
      exact ht
    rw [Cross.rowRulingPhase_columnSketch_eq_one_of_dotProduct_eq_zero
      v hv ψ t hdot r]

/-- The complete row-ruling phase kernel of every column sketch has codimension at most
one (Phase I). -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_columnSketch_le_one
    {p q : ℕ} (v : Fin q → F2) (ψ : (Fin p → F2) → Sign) :
    Module.finrank F2
        ((Fin q → F2) ⧸ (Cross.columnSketch v ψ).completeRowRulingPhaseKernel) ≤ 1 := by
  let K := (Cross.columnSketch v ψ).completeRowRulingPhaseKernel
  change Module.finrank F2 ((Fin q → F2) ⧸ K) ≤ 1
  have hker : LinearMap.ker (dotFunctional v) ≤ K :=
    Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_columnSketch v ψ
  have hkerFinrank :
      Module.finrank F2 (LinearMap.ker (dotFunctional v)) ≤ Module.finrank F2 K :=
    Submodule.finrank_mono hker
  have hKDimension := Submodule.finrank_quotient_add_finrank K
  have hkerDimension :=
    Submodule.finrank_quotient_add_finrank (LinearMap.ker (dotFunctional v))
  have hkerCodimension :
      Module.finrank F2
          ((Fin q → F2) ⧸ LinearMap.ker (dotFunctional v)) ≤ 1 := by
    rw [(dotFunctional v).quotKerEquivRange.finrank_eq]
    calc
      Module.finrank F2 (LinearMap.range (dotFunctional v)) ≤ Module.finrank F2 F2 :=
        (LinearMap.range (dotFunctional v)).finrank_le
      _ = 1 := by simp
  omega

/-- Every nonselected ruling phase of a row sketch is identically trivial. -/
theorem Cross.rowRulingPhase_rowSketch_eq_one_of_ne
    {p q : ℕ} (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (t : Fin q → F2) :
    (Cross.rowSketch u φ).rowRulingPhase r t = fun _ => 1 := by
  have hmargin : rowRulingMarginal
      (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)) r = 0 := by
    funext z
    exact rowRulingMarginal_rowSketch_eq_zero_of_ne u φ r hru z
  unfold Cross.rowRulingPhase
  rw [hmargin]
  funext z
  apply Subtype.ext
  simp [derivativeUnitPhase, derivativePhase, additiveDerivative]

/-- On the selected ruling of a nonzero row sketch, the ruling marginal is the centered
row function. -/
theorem rowRulingMarginal_rowSketch_selected_eq_centered
    {p q : ℕ} (u : Fin p → F2) (hu : u ≠ 0)
    (φ : (Fin q → F2) → Sign) (z : Fin q → F2) :
    rowRulingMarginal
        (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)) ⟨u, hu⟩ z =
      ((φ z : Sign) : ℝ) -
        Probability.avg (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)) := by
  classical
  let G : Cross p q := Cross.rowSketch u φ
  let f : MatrixSpace p q → ℝ := fun T => ((G T : Sign) : ℝ)
  let u₀ : NonzeroVector p := ⟨u, hu⟩
  rcases rowReadoutLinear_surjective (q := q) hu z with ⟨T, hT⟩
  change rowReadout u T = z at hT
  have hprojection :=
    eq_rankAtMostOneProjection_of_highRankTail_eq_zero f G.highRankTail_eq_zero T
  rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal] at hprojection
  have hsum :
      (∑ r : NonzeroVector p, rowRulingMarginal f r (rowReadout r.1 T)) =
        rowRulingMarginal f u₀ (rowReadout u T) := by
    apply Fintype.sum_eq_single u₀
    intro r hru₀
    have hru : r.1 ≠ u := by
      intro h
      apply hru₀
      apply Subtype.ext
      exact h
    exact rowRulingMarginal_rowSketch_eq_zero_of_ne u φ r hru (rowReadout r.1 T)
  have hprojectionSelected :
      f T = Probability.avg f + rowRulingMarginal f u₀ (rowReadout u T) :=
    hprojection.trans (congrArg (fun x : ℝ => Probability.avg f + x) hsum)
  change rowRulingMarginal f u₀ z = ((φ z : Sign) : ℝ) - Probability.avg f
  rw [← hT]
  have hfT : f T = ((φ (rowReadout u T) : Sign) : ℝ) := by
    rfl
  rw [← hfT]
  linarith [hprojectionSelected]

/-- Centering does not affect derivatives, so the selected ruling phase of a nonzero row
sketch is exactly the derivative phase of its defining row function. -/
theorem Cross.rowRulingPhase_rowSketch_selected_eq_derivativeUnitPhase
    {p q : ℕ} (u : Fin p → F2) (hu : u ≠ 0)
    (φ : (Fin q → F2) → Sign) (t : Fin q → F2) :
    (Cross.rowSketch u φ).rowRulingPhase ⟨u, hu⟩ t =
      derivativeUnitPhase (fun z => ((φ z : Sign) : ℝ)) t := by
  let f : MatrixSpace p q → ℝ :=
    fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)
  have hmargin : rowRulingMarginal f ⟨u, hu⟩ =
      fun z => ((φ z : Sign) : ℝ) - Probability.avg f := by
    funext z
    exact rowRulingMarginal_rowSketch_selected_eq_centered u hu φ z
  unfold Cross.rowRulingPhase
  change derivativeUnitPhase (rowRulingMarginal f ⟨u, hu⟩) t = _
  rw [hmargin]
  funext z
  apply Subtype.ext
  unfold derivativeUnitPhase derivativePhase additiveDerivative
  simp only
  congr 1
  push_cast
  ring

/-- The complete kernel of a nonzero row sketch is exactly the translation kernel of the
derivative phases of its defining row function; all other rulings impose no conditions. -/
theorem Cross.mem_completeRowRulingPhaseKernel_rowSketch_iff
    {p q : ℕ} (u : Fin p → F2) (hu : u ≠ 0)
    (φ : (Fin q → F2) → Sign) (t : Fin q → F2) :
    t ∈ (Cross.rowSketch u φ).completeRowRulingPhaseKernel ↔
      derivativeUnitPhase (fun z => ((φ z : Sign) : ℝ)) t = fun _ => 1 := by
  rw [Cross.mem_completeRowRulingPhaseKernel_iff]
  constructor
  · intro h
    funext z
    have hz := h ⟨u, hu⟩ z
    rw [Cross.rowRulingPhase_rowSketch_selected_eq_derivativeUnitPhase] at hz
    exact hz
  · intro ht r z
    by_cases hru : r.1 = u
    · have hr : r = (⟨u, hu⟩ : NonzeroVector p) := by
        apply Subtype.ext
        exact hru
      subst r
      rw [Cross.rowRulingPhase_rowSketch_selected_eq_derivativeUnitPhase]
      exact congrFun ht z
    · rw [Cross.rowRulingPhase_rowSketch_eq_one_of_ne u φ r hru t]

/-- The derivative unit phase of a sign-valued function is identically one: any two sign
values differ by `0` or `±2`, whose exponential at frequency `π` is trivial. -/
theorem derivativeUnitPhase_sign_eq_one
    {q : ℕ} (φ : (Fin q → F2) → Sign) (t : Fin q → F2) :
    derivativeUnitPhase (fun z ↦ ((φ z : Sign) : ℝ)) t = fun _ ↦ 1 := by
  funext z
  apply Subtype.ext
  unfold derivativeUnitPhase derivativePhase additiveDerivative
  simp only
  change Complex.exp
    (Real.pi *
      ((((φ (z + t) : Sign) : ℝ) - ((φ z : Sign) : ℝ) : ℝ) : ℂ) * Complex.I) =
    (1 : ℂ)
  rcases (φ (z + t)).2 with hzt | hzt
  · rcases (φ z).2 with hz | hz
    · simp [hzt, hz]
    · rw [hzt, hz]
      rw [show (((-1 : ℝ) - 1 : ℝ) : ℂ) = -2 by norm_num]
      rw [show (Real.pi : ℂ) * (-2) * Complex.I =
        -(2 * (Real.pi : ℂ) * Complex.I) by ring]
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · rcases (φ z).2 with hz | hz
    · rw [hzt, hz]
      rw [show (((1 : ℝ) - -1 : ℝ) : ℂ) = 2 by norm_num]
      rw [show (Real.pi : ℂ) * 2 * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I by ring]
      exact Complex.exp_two_pi_mul_I
    · simp [hzt, hz]

/-- Every row-ruling phase of a row sketch is trivial. On the selected ruling this is
because the derivative phase of the defining sign function is one; all other rulings have
zero marginal. -/
theorem Cross.rowRulingPhase_rowSketch_eq_one
    {p q : ℕ} (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
    (r : NonzeroVector p) (t : Fin q → F2) :
    (Cross.rowSketch u φ).rowRulingPhase r t = fun _ => 1 := by
  by_cases hru : r.1 = u
  · have hu : u ≠ 0 := by
      intro huzero
      apply r.2
      rw [hru, huzero]
    have hr : r = (⟨u, hu⟩ : NonzeroVector p) := Subtype.ext hru
    subst r
    rw [Cross.rowRulingPhase_rowSketch_selected_eq_derivativeUnitPhase]
    exact derivativeUnitPhase_sign_eq_one φ t
  · exact Cross.rowRulingPhase_rowSketch_eq_one_of_ne u φ r hru t

/-- A row sketch selected by the zero row is constant on matrix space, hence its complete
row-ruling phase kernel is the whole column-direction space. -/
theorem Cross.completeRowRulingPhaseKernel_rowSketch_zero_eq_top
    {p q : ℕ} (φ : (Fin q → F2) → Sign) :
    (Cross.rowSketch (0 : Fin p → F2) φ).completeRowRulingPhaseKernel = ⊤ := by
  ext t
  simp only [Submodule.mem_top, iff_true]
  rw [Cross.mem_completeRowRulingPhaseKernel_iff]
  intro r z
  rw [Cross.rowRulingPhase_rowSketch_eq_one_of_ne 0 φ r r.2 t]

/-- Every row sketch has trivial exact ruling phases in every column direction, so its
complete Phase I kernel is the whole column-direction space. -/
theorem Cross.completeRowRulingPhaseKernel_rowSketch_eq_top
    {p q : ℕ} (u : Fin p → F2) (φ : (Fin q → F2) → Sign) :
    (Cross.rowSketch u φ).completeRowRulingPhaseKernel = ⊤ := by
  by_cases hu : u = 0
  · subst u
    exact Cross.completeRowRulingPhaseKernel_rowSketch_zero_eq_top φ
  · ext t
    simp only [Submodule.mem_top, iff_true]
    rw [Cross.mem_completeRowRulingPhaseKernel_rowSketch_iff u hu φ t]
    exact derivativeUnitPhase_sign_eq_one φ t

/-- Constant-layer case of Phase I for a row sketch. Since every ruling except the selected
one is trivial, constant selected phases define a single binary functional, so the complete
phase kernel has codimension at most one. -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_rowSketch_le_one_of_constant
    {p q : ℕ} (u : Fin p → F2) (φ : (Fin q → F2) → Sign)
    (hconstant : ∀ (r : NonzeroVector p) (t z : Fin q → F2),
      (Cross.rowSketch u φ).rowRulingPhase r t z =
        (Cross.rowSketch u φ).rowRulingPhase r t 0) :
    Module.finrank F2
        ((Fin q → F2) ⧸
          (Cross.rowSketch u φ).completeRowRulingPhaseKernel) ≤ 1 := by
  by_cases hu : u = 0
  · subst u
    rw [Cross.completeRowRulingPhaseKernel_rowSketch_zero_eq_top]
    have hdim := Submodule.finrank_quotient_add_finrank
      (⊤ : Submodule F2 (Fin q → F2))
    simp only [finrank_top] at hdim
    omega
  · let a : (Fin q → F2) → ℝ := fun z ↦ ((φ z : Sign) : ℝ)
    let Ψ : Unit → (Fin q → F2) → (Fin q → F2) → Circle :=
      fun _ t z ↦ derivativeUnitPhase a t z
    have hzero : ∀ c z, Ψ c 0 z = 1 := by
      intro c z
      unfold Ψ
      rw [derivativeUnitPhase_zero]
    have hcocycle : ∀ c s t z, Ψ c (s + t) z = Ψ c s (z + t) * Ψ c t z := by
      intro c s t z
      unfold Ψ
      exact derivativeUnitPhase_add a s t z
    have hconstantΨ : ∀ c t z, Ψ c t z = Ψ c t 0 := by
      intro c t z
      have hselected := hconstant (⟨u, hu⟩ : NonzeroVector p) t z
      rw [Cross.rowRulingPhase_rowSketch_selected_eq_derivativeUnitPhase] at hselected
      exact hselected
    let E := constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstantΨ
    have hkernel :
        LinearMap.ker E =
          (Cross.rowSketch u φ).completeRowRulingPhaseKernel := by
      ext t
      change t ∈ LinearMap.ker
          (constantPhaseCocycleLinearMap Ψ hzero hcocycle hconstantΨ) ↔ _
      rw [mem_ker_constantPhaseCocycleLinearMap_iff,
        Cross.mem_completeRowRulingPhaseKernel_rowSketch_iff u hu φ t]
      constructor
      · intro ht
        funext z
        exact ht Unit.unit z
      · intro ht c z
        exact congrFun ht z
    rw [← hkernel]
    change Module.finrank F2 ((Fin q → F2) ⧸ LinearMap.ker E) ≤ 1
    rw [E.quotKerEquivRange.finrank_eq]
    calc
      Module.finrank F2 (LinearMap.range E) ≤ Module.finrank F2 (Unit → F2) :=
        (LinearMap.range E).finrank_le
      _ = 1 := by simp

/-- Away from its distinguished row, a mixed cross has trivial ruling phase along every
direction orthogonal to the selected column frequency. -/
theorem Cross.rowRulingPhase_mixedCross_offDistinguished_eq_one_of_dotProduct_eq_zero
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (t : Fin q → F2)
    (ht : dotProduct v t = 0) :
    (Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t = fun _ => 1 := by
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  have hmargin : rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r =
      fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_mixedCross_eq_singleFrequency
      u v hu hv σ φ ψ r hru z
  unfold Cross.rowRulingPhase
  rw [hmargin]
  exact derivativeUnitPhase_singleWalsh_eq_one_of_dotProduct_eq_zero c v t ht

/-- The complete phase kernel of a mixed cross contains the kernel of its selected column
functional. The off-distinguished factors are single Walsh phases, while the exact flat
product identity forces the remaining distinguished factor to be trivial. -/
theorem Cross.rowRulingPhase_mixedCross_eq_one_of_dotProduct_eq_zero
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2) (ht : dotProduct v t = 0) :
    ∀ r : NonzeroVector p,
      (Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t = fun _ => 1 := by
  classical
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let u₀ : NonzeroVector p := ⟨u, hu⟩
  intro r
  by_cases hru : r.1 = u
  · have hr : r = u₀ := by
      apply Subtype.ext
      exact hru
    subst r
    funext z
    rcases exists_apply_eq_one_of_ne_zero hu with ⟨i, hui⟩
    let a : Fin p → F2 := Pi.single i 1
    have huActive : u₀ ∈ activeRowRulings a := by
      simp [u₀, a, activeRowRulings, dotProduct, Pi.single_apply, hui]
    rcases rowReadoutLinear_surjective (q := q) hu z with ⟨T, hT⟩
    have hprod := G.prod_matrixRowRulingPhase_active_eq_one a t T
    have hcollapse :
        (∏ w ∈ activeRowRulings a, G.matrixRowRulingPhase w t T) =
          G.matrixRowRulingPhase u₀ t T := by
      apply Finset.prod_eq_single u₀
      · intro w hw hwu₀
        have hwu : w.1 ≠ u := by
          intro h
          apply hwu₀
          apply Subtype.ext
          exact h
        have hphase :=
          Cross.rowRulingPhase_mixedCross_offDistinguished_eq_one_of_dotProduct_eq_zero
            u v hu hv σ φ ψ w hwu t ht
        change G.rowRulingPhase w t (rowReadout w.1 T) = 1
        rw [hphase]
      · intro hnot
        exact (hnot huActive).elim
    rw [hcollapse] at hprod
    change G.rowRulingPhase u₀ t z = 1
    change rowReadout u T = z at hT
    change G.rowRulingPhase u₀ t (rowReadout u T) = 1 at hprod
    rw [hT] at hprod
    exact hprod
  · exact
      Cross.rowRulingPhase_mixedCross_offDistinguished_eq_one_of_dotProduct_eq_zero
        u v hu hv σ φ ψ r hru t ht

/-- The controlling Walsh hyperplane is contained in the complete Phase I kernel of a
mixed generalized cross. -/
theorem Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_mixedCross
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign) :
    LinearMap.ker (dotFunctional v) ≤
      (Cross.mixedCross u v hu hv σ φ ψ).completeRowRulingPhaseKernel := by
  intro t ht
  rw [Cross.mem_completeRowRulingPhaseKernel_iff]
  intro r z
  have hdot : dotProduct v t = 0 := by
    exact ht
  rw [Cross.rowRulingPhase_mixedCross_eq_one_of_dotProduct_eq_zero
    u v hu hv σ φ ψ t hdot r]

/-- The complete row-ruling phase kernel of a mixed cross has codimension at most one
(Phase I). -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_mixedCross_le_one
    {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign) :
    Module.finrank F2
        ((Fin q → F2) ⧸
          (Cross.mixedCross u v hu hv σ φ ψ).completeRowRulingPhaseKernel) ≤ 1 := by
  let K := (Cross.mixedCross u v hu hv σ φ ψ).completeRowRulingPhaseKernel
  change Module.finrank F2 ((Fin q → F2) ⧸ K) ≤ 1
  have hker : LinearMap.ker (dotFunctional v) ≤ K :=
    Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_mixedCross
    u v hu hv σ φ ψ
  have hkerFinrank :
      Module.finrank F2 (LinearMap.ker (dotFunctional v)) ≤ Module.finrank F2 K :=
    Submodule.finrank_mono hker
  have hKDimension := Submodule.finrank_quotient_add_finrank K
  have hkerDimension :=
    Submodule.finrank_quotient_add_finrank (LinearMap.ker (dotFunctional v))
  have hkerCodimension :
      Module.finrank F2
          ((Fin q → F2) ⧸ LinearMap.ker (dotFunctional v)) ≤ 1 := by
    rw [(dotFunctional v).quotKerEquivRange.finrank_eq]
    calc
      Module.finrank F2 (LinearMap.range (dotFunctional v)) ≤ Module.finrank F2 F2 :=
        (LinearMap.range (dotFunctional v)).finrank_le
      _ = 1 := by simp
  omega

/-- Constant-layer case of Phase I for every generalized cross: if all ruling phases are
constant, the complete phase kernel has codimension at most one. Row sketches reduce to one
binary phase functional, while column sketches and mixed crosses already contain their selected
column hyperplane in the complete phase kernel. -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_le_one_of_constantPhases
    {p q : ℕ} (G : Cross p q)
    (hconstant : ∀ (r : NonzeroVector p) (t z : Fin q → F2),
      G.rowRulingPhase r t z = G.rowRulingPhase r t 0) :
    Module.finrank F2
        ((Fin q → F2) ⧸ G.completeRowRulingPhaseKernel) ≤ 1 := by
  cases G with
  | rowSketch u φ =>
      exact
        Cross.finrank_quotient_completeRowRulingPhaseKernel_rowSketch_le_one_of_constant
          u φ hconstant
  | columnSketch v ψ =>
      exact Cross.finrank_quotient_completeRowRulingPhaseKernel_columnSketch_le_one v ψ
  | mixedCross u v hu hv σ φ ψ =>
      exact Cross.finrank_quotient_completeRowRulingPhaseKernel_mixedCross_le_one
        u v hu hv σ φ ψ

/-- Phase-kernel theorem for every generalized cross (Phase I): the space of column
directions modulo the complete ruling-phase kernel has dimension at most one. -/
theorem Cross.finrank_quotient_completeRowRulingPhaseKernel_le_one
    {p q : ℕ} (G : Cross p q) :
    Module.finrank F2
        ((Fin q → F2) ⧸ G.completeRowRulingPhaseKernel) ≤ 1 := by
  cases G with
  | rowSketch u φ =>
      rw [Cross.completeRowRulingPhaseKernel_rowSketch_eq_top]
      have hdim := Submodule.finrank_quotient_add_finrank
        (⊤ : Submodule F2 (Fin q → F2))
      simp only [finrank_top] at hdim
      omega
  | columnSketch v ψ =>
      exact Cross.finrank_quotient_completeRowRulingPhaseKernel_columnSketch_le_one v ψ
  | mixedCross u v hu hv σ φ ψ =>
      exact Cross.finrank_quotient_completeRowRulingPhaseKernel_mixedCross_le_one
        u v hu hv σ φ ψ

/-- Top-order differentiation of the exact flat identity: the active pulled-back ruling
tensors sum to zero on matrix space. -/
theorem Cross.sum_topDerivativeMultilinear_matrixRowRulingPhase_active_eq_zero
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q)
    (r : Fin p → F2) (t : Fin q → F2)
    (hdegree : ∀ u : NonzeroVector p,
      PhaseDegreeAtMost k (G.matrixRowRulingPhase u t)) :
    ∑ u ∈ activeRowRulings r,
      topDerivativeMultilinear hk (G.matrixRowRulingPhase u t) (hdegree u) = 0 := by
  apply sum_topDerivativeMultilinear_eq_zero_of_finset_prod_eq_one
  intro T
  exact G.prod_matrixRowRulingPhase_active_eq_one r t T

/-- Local common-root theorem (Phase H) for a column sketch with nonzero selected direction:
every row-ruling top tensor is zero or the pure power of the same column functional. -/
theorem topDerivativeMultilinear_columnSketch_eq_zero_or_purePower_of_ne_zero
    {p q k : ℕ} (hk : 0 < k) (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign) (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k ((Cross.columnSketch v ψ).rowRulingPhase r t)) :
    ∀ r : NonzeroVector p,
      topDerivativeMultilinear hk
          ((Cross.columnSketch v ψ).rowRulingPhase r t) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk
            ((Cross.columnSketch v ψ).rowRulingPhase r t) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  intro r
  let G : Cross p q := Cross.columnSketch v ψ
  let a : (Fin q → F2) → ℝ :=
    rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  let η : F2 → Circle := binaryWalshDerivativeUnitPhase c (dotProduct v t)
  have hmargin : a = fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_columnSketch_eq_singleFrequency v hv ψ r z
  have hfactor : G.rowRulingPhase r t =
      pullbackPhase (dotFunctional v).toAddMonoidHom η := by
    unfold Cross.rowRulingPhase
    change derivativeUnitPhase a t = _
    rw [hmargin]
    exact derivativeUnitPhase_singleWalsh_eq_pullback c v t
  change topDerivativeMultilinear hk (G.rowRulingPhase r t) (hdegree r) = 0 ∨
    topDerivativeMultilinear hk (G.rowRulingPhase r t) (hdegree r) =
      linearPurePower k (dotFunctional v)
  exact topDerivativeMultilinear_eq_zero_or_purePower_of_eq_pullback
    hk (G.rowRulingPhase r t) (hdegree r) η (dotFunctional v)
      (dotFunctional_ne_zero hv) hfactor

/-- Local common-root theorem (Phase H) for every column sketch, including the zero selected
direction, where all row-ruling top tensors vanish. -/
theorem topDerivativeMultilinear_columnSketch_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k) (v : Fin q → F2)
    (ψ : (Fin p → F2) → Sign) (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k ((Cross.columnSketch v ψ).rowRulingPhase r t)) :
    ∀ r : NonzeroVector p,
      topDerivativeMultilinear hk
          ((Cross.columnSketch v ψ).rowRulingPhase r t) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk
            ((Cross.columnSketch v ψ).rowRulingPhase r t) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  by_cases hv : v = 0
  · subst v
    intro r
    left
    have hmargin : rowRulingMarginal
        (fun T => ((Cross.columnSketch (0 : Fin q → F2) ψ T : Sign) : ℝ)) r = 0 := by
      funext z
      exact rowRulingMarginal_columnSketch_zero_eq_zero ψ r z
    have hphase : (Cross.columnSketch (0 : Fin q → F2) ψ).rowRulingPhase r t =
        fun _ => 1 := by
      unfold Cross.rowRulingPhase
      rw [hmargin]
      funext z
      apply Subtype.ext
      simp [derivativeUnitPhase, derivativePhase, additiveDerivative]
    ext directions
    change topDerivativeF2 k
      ((Cross.columnSketch (0 : Fin q → F2) ψ).rowRulingPhase r t) directions = 0
    rw [hphase]
    change binaryCircleBit
      (topDerivativeTensor k (fun _ : Fin q → F2 => 1) directions) = 0
    unfold topDerivativeTensor topDerivativeAt
    rw [iteratedMultiplicativeDerivative_one]
    exact binaryCircleBit_one
  · exact topDerivativeMultilinear_columnSketch_eq_zero_or_purePower_of_ne_zero
      hk v hv ψ t hdegree

/-- Nonconstant-layer case of Phase I for a column sketch: if one row ruling has a nonzero
highest tensor, then the complete phase kernel is exactly the hyperplane selected by the column
frequency. -/
theorem Cross.completeRowRulingPhaseKernel_columnSketch_eq_ker_dotFunctional
    {p q k : ℕ} (v : Fin q → F2) (hv : v ≠ 0)
    (ψ : (Fin p → F2) → Sign)
    (hdegree : ∀ (t : Fin q → F2) (r : NonzeroVector p),
      PhaseDegreeAtMost (k + 1) ((Cross.columnSketch v ψ).rowRulingPhase r t))
    (r₀ : NonzeroVector p)
    (hnonzero : ∃ s : Fin q → F2,
      topDerivativeMultilinear (Nat.zero_lt_succ k)
          ((Cross.columnSketch v ψ).rowRulingPhase r₀ s) (hdegree s r₀) =
        linearPurePower (k + 1) (dotFunctional v)) :
    (Cross.columnSketch v ψ).completeRowRulingPhaseKernel =
      LinearMap.ker (dotFunctional v) := by
  let a := rowRulingMarginal
    (fun T => ((Cross.columnSketch v ψ T : Sign) : ℝ)) r₀
  let hdegreeR : ∀ t : Fin q → F2,
      PhaseDegreeAtMost (k + 1) (derivativeUnitPhase a t) := by
    intro t
    exact hdegree t r₀
  have hclass (t : Fin q → F2) :
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR t = 0 ∨
        derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR t =
          linearPurePower (k + 1) (dotFunctional v) := by
    have htensor := topDerivativeMultilinear_columnSketch_eq_zero_or_purePower
      (Nat.zero_lt_succ k) v ψ t (hdegree t) r₀
    exact htensor
  have hnonzeroMap : ∃ s : Fin q → F2,
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR s =
        linearPurePower (k + 1) (dotFunctional v) := by
    exact hnonzero
  have htopKernel :
      LinearMap.ker
          (derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR) =
        LinearMap.ker (dotFunctional v) :=
    ker_derivativeTopTensorLinearMap_eq_ker_dotFunctional_of_purePower
      a hdegreeR v hv hclass hnonzeroMap
  apply le_antisymm
  · calc
      (Cross.columnSketch v ψ).completeRowRulingPhaseKernel ≤
          LinearMap.ker
            (derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR) :=
        Cross.completeRowRulingPhaseKernel_le_ker_derivativeTopTensorLinearMap
          (Nat.zero_lt_succ k) (Cross.columnSketch v ψ) r₀ hdegreeR
      _ = LinearMap.ker (dotFunctional v) := htopKernel
  · exact Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_columnSketch v ψ

/-- Local theorem (Phase H) for a row sketch: the tensor on its selected ruling may be
arbitrary, but every other row-ruling tensor vanishes. -/
theorem topDerivativeMultilinear_rowSketch_eq_selected_or_zero
    {p q k : ℕ} (hk : 0 < k) (u : Fin p → F2)
    (φ : (Fin q → F2) → Sign) (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k ((Cross.rowSketch u φ).rowRulingPhase r t)) :
    ∀ r : NonzeroVector p,
      r.1 = u ∨
        topDerivativeMultilinear hk
          ((Cross.rowSketch u φ).rowRulingPhase r t) (hdegree r) = 0 := by
  intro r
  by_cases hru : r.1 = u
  · exact Or.inl hru
  · right
    have hmargin : rowRulingMarginal
        (fun T => ((Cross.rowSketch u φ T : Sign) : ℝ)) r = 0 := by
      funext z
      exact rowRulingMarginal_rowSketch_eq_zero_of_ne u φ r hru z
    have hphase : (Cross.rowSketch u φ).rowRulingPhase r t = fun _ => 1 := by
      unfold Cross.rowRulingPhase
      rw [hmargin]
      funext z
      apply Subtype.ext
      simp [derivativeUnitPhase, derivativePhase, additiveDerivative]
    ext directions
    change topDerivativeF2 k ((Cross.rowSketch u φ).rowRulingPhase r t) directions = 0
    rw [hphase]
    change binaryCircleBit
      (topDerivativeTensor k (fun _ : Fin q → F2 => 1) directions) = 0
    unfold topDerivativeTensor topDerivativeAt
    rw [iteratedMultiplicativeDerivative_one]
    exact binaryCircleBit_one

/-- All positive-order top tensors of a row sketch vanish. This strengthens
`topDerivativeMultilinear_rowSketch_eq_selected_or_zero`, using that the derivative phase of
the selected sign function is identically one. -/
theorem topDerivativeMultilinear_rowSketch_eq_zero
    {p q k : ℕ} (hk : 0 < k) (u : Fin p → F2)
    (φ : (Fin q → F2) → Sign) (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k ((Cross.rowSketch u φ).rowRulingPhase r t)) :
    ∀ r : NonzeroVector p,
      topDerivativeMultilinear hk
        ((Cross.rowSketch u φ).rowRulingPhase r t) (hdegree r) = 0 := by
  intro r
  ext directions
  change topDerivativeF2 k ((Cross.rowSketch u φ).rowRulingPhase r t) directions = 0
  rw [Cross.rowRulingPhase_rowSketch_eq_one]
  change binaryCircleBit
    (topDerivativeTensor k (fun _ : Fin q → F2 => 1) directions) = 0
  unfold topDerivativeTensor topDerivativeAt
  rw [iteratedMultiplicativeDerivative_one]
  exact binaryCircleBit_one

/-- Local classification (Phase H) away from the distinguished row of a mixed cross: every
bounded-degree top tensor is zero or the pure power of the selected column functional. -/
theorem topDerivativeMultilinear_mixedCross_offDistinguished_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (r : NonzeroVector p) (hru : r.1 ≠ u) (t : Fin q → F2)
    (hdegree : PhaseDegreeAtMost k
      ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t)) :
    topDerivativeMultilinear hk
        ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) hdegree = 0 ∨
      topDerivativeMultilinear hk
          ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) hdegree =
        linearPurePower k (dotFunctional v) := by
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let a : (Fin q → F2) → ℝ :=
    rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r
  let c : ℝ := matrixFourierCoeff (fun T => ((G T : Sign) : ℝ))
    (outerProduct r.1 v)
  let η : F2 → Circle := binaryWalshDerivativeUnitPhase c (dotProduct v t)
  have hmargin : a = fun z => c * Grassmann.f2Sign (dotProduct v z) := by
    funext z
    exact rowRulingMarginal_mixedCross_eq_singleFrequency
      u v hu hv σ φ ψ r hru z
  have hfactor : G.rowRulingPhase r t =
      pullbackPhase (dotFunctional v).toAddMonoidHom η := by
    unfold Cross.rowRulingPhase
    change derivativeUnitPhase a t = _
    rw [hmargin]
    exact derivativeUnitPhase_singleWalsh_eq_pullback c v t
  change topDerivativeMultilinear hk (G.rowRulingPhase r t) hdegree = 0 ∨
    topDerivativeMultilinear hk (G.rowRulingPhase r t) hdegree =
      linearPurePower k (dotFunctional v)
  exact topDerivativeMultilinear_eq_zero_or_purePower_of_eq_pullback
    hk (G.rowRulingPhase r t) hdegree η (dotFunctional v)
      (dotFunctional_ne_zero hv) hfactor

/-- Classification at the distinguished ruling of a mixed cross (Phase H). The flat identities
and the off-distinguished classification force the remaining tensor into the same pure-power
line. -/
theorem topDerivativeMultilinear_mixedCross_distinguished_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k
        ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t)) :
    topDerivativeMultilinear hk
        ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase ⟨u, hu⟩ t)
        (hdegree ⟨u, hu⟩) = 0 ∨
      topDerivativeMultilinear hk
          ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase ⟨u, hu⟩ t)
          (hdegree ⟨u, hu⟩) = linearPurePower k (dotFunctional v) := by
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let u₀ : NonzeroVector p := ⟨u, hu⟩
  let tensor : NonzeroVector p →
      ((Fin k → Fin q → F2) →ₘₗ[F2] F2) := fun r ↦
    topDerivativeMultilinear hk (G.rowRulingPhase r t) (hdegree r)
  have hoff : ∀ r, r ≠ u₀ →
      tensor r = 0 ∨ tensor r = linearPurePower k (dotFunctional v) := by
    intro r hru
    apply topDerivativeMultilinear_mixedCross_offDistinguished_eq_zero_or_purePower
      hk u v hu hv σ φ ψ r
    · intro hrow
      apply hru
      apply Subtype.ext
      exact hrow
  have hflat : ∀ a : Fin p → F2,
      ∑ r ∈ activeRowRulings a, rowPullbackMultilinear r.1 (tensor r) = 0 := by
    intro a
    let hmatrixDegree : ∀ r : NonzeroVector p,
        PhaseDegreeAtMost k (G.matrixRowRulingPhase r t) := fun r ↦
      (hdegree r).pullback (rowReadoutLinear r.1).toAddMonoidHom
    have hsum := G.sum_topDerivativeMultilinear_matrixRowRulingPhase_active_eq_zero
      hk a t hmatrixDegree
    calc
      (∑ r ∈ activeRowRulings a, rowPullbackMultilinear r.1 (tensor r)) =
          ∑ r ∈ activeRowRulings a,
            topDerivativeMultilinear hk (G.matrixRowRulingPhase r t)
              (hmatrixDegree r) := by
        apply Finset.sum_congr rfl
        intro r hr
        unfold tensor Cross.matrixRowRulingPhase rowPullbackMultilinear
        exact (topDerivativeMultilinear_pullback hk (rowReadoutLinear r.1)
          (G.rowRulingPhase r t) (hdegree r)).symm
      _ = 0 := hsum
  have hisolation := eq_zero_or_purePower_of_active_rowPullback_sum
    hk u₀ (dotFunctional v) tensor hoff hflat
  change tensor u₀ = 0 ∨ tensor u₀ = linearPurePower k (dotFunctional v)
  exact hisolation

/-- Local common-root theorem (Phase H) for a mixed cross at a fixed derivative direction:
every row-ruling top tensor is zero or the pure power of the same selected column
functional. -/
theorem topDerivativeMultilinear_mixedCross_eq_zero_or_purePower
    {p q k : ℕ} (hk : 0 < k)
    (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k
        ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t)) :
    ∀ r : NonzeroVector p,
      topDerivativeMultilinear hk
          ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk
            ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  intro r
  by_cases hru : r.1 = u
  · have hr : r = ⟨u, hu⟩ := Subtype.ext hru
    subst r
    exact topDerivativeMultilinear_mixedCross_distinguished_eq_zero_or_purePower
      hk u v hu hv σ φ ψ t hdegree
  · exact topDerivativeMultilinear_mixedCross_offDistinguished_eq_zero_or_purePower
      hk u v hu hv σ φ ψ r hru t (hdegree r)

/-- Nonconstant-layer case of Phase I for a mixed cross: if one row ruling has a nonzero
highest tensor, then the complete phase kernel is exactly the hyperplane selected by the mixed
cross's column frequency. -/
theorem Cross.completeRowRulingPhaseKernel_mixedCross_eq_ker_dotFunctional
    {p q k : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (hdegree : ∀ (t : Fin q → F2) (r : NonzeroVector p),
      PhaseDegreeAtMost (k + 1)
        ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r t))
    (r₀ : NonzeroVector p)
    (hnonzero : ∃ s : Fin q → F2,
      topDerivativeMultilinear (Nat.zero_lt_succ k)
          ((Cross.mixedCross u v hu hv σ φ ψ).rowRulingPhase r₀ s)
          (hdegree s r₀) = linearPurePower (k + 1) (dotFunctional v)) :
    (Cross.mixedCross u v hu hv σ φ ψ).completeRowRulingPhaseKernel =
      LinearMap.ker (dotFunctional v) := by
  let G : Cross p q := Cross.mixedCross u v hu hv σ φ ψ
  let a := rowRulingMarginal (fun T => ((G T : Sign) : ℝ)) r₀
  let hdegreeR : ∀ t : Fin q → F2,
      PhaseDegreeAtMost (k + 1) (derivativeUnitPhase a t) := by
    intro t
    exact hdegree t r₀
  have hclass (t : Fin q → F2) :
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR t = 0 ∨
        derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR t =
          linearPurePower (k + 1) (dotFunctional v) := by
    have htensor := topDerivativeMultilinear_mixedCross_eq_zero_or_purePower
      (Nat.zero_lt_succ k) u v hu hv σ φ ψ t (hdegree t) r₀
    exact htensor
  have hnonzeroMap : ∃ s : Fin q → F2,
      derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR s =
        linearPurePower (k + 1) (dotFunctional v) := by
    exact hnonzero
  have htopKernel :
      LinearMap.ker
          (derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR) =
        LinearMap.ker (dotFunctional v) :=
    ker_derivativeTopTensorLinearMap_eq_ker_dotFunctional_of_purePower
      a hdegreeR v hv hclass hnonzeroMap
  apply le_antisymm
  · calc
      G.completeRowRulingPhaseKernel ≤
          LinearMap.ker
            (derivativeTopTensorLinearMap (Nat.zero_lt_succ k) a hdegreeR) :=
        Cross.completeRowRulingPhaseKernel_le_ker_derivativeTopTensorLinearMap
          (Nat.zero_lt_succ k) G r₀ hdegreeR
      _ = LinearMap.ker (dotFunctional v) := htopKernel
  · exact Cross.ker_dotFunctional_le_completeRowRulingPhaseKernel_mixedCross
      u v hu hv σ φ ψ

/-- Local classification (Phase H) for every generalized cross: at a fixed direction `t` there
is one functional `v` such that every bounded-degree row-ruling top tensor is zero or
the pure power of `v`. (Row-sketch tensors all vanish; column sketches and mixed crosses use
their selected column functional.) -/
theorem Cross.topDerivativeMultilinear_localClassification
    {p q k : ℕ} (hk : 0 < k) (G : Cross p q) (t : Fin q → F2)
    (hdegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k (G.rowRulingPhase r t)) :
    ∃ v : Fin q → F2, ∀ r : NonzeroVector p,
      topDerivativeMultilinear hk (G.rowRulingPhase r t) (hdegree r) = 0 ∨
        topDerivativeMultilinear hk (G.rowRulingPhase r t) (hdegree r) =
          linearPurePower k (dotFunctional v) := by
  cases G with
  | rowSketch u φ =>
      refine ⟨0, ?_⟩
      intro r
      left
      exact topDerivativeMultilinear_rowSketch_eq_zero hk u φ t hdegree r
  | columnSketch v ψ =>
      refine ⟨v, ?_⟩
      exact topDerivativeMultilinear_columnSketch_eq_zero_or_purePower
        hk v ψ t hdegree
  | mixedCross u v hu hv σ φ ψ =>
      refine ⟨v, ?_⟩
      exact topDerivativeMultilinear_mixedCross_eq_zero_or_purePower
        hk u v hu hv σ φ ψ t hdegree

/-- Restriction classification (Phase H). If the ruling phases of a local generalized cross and
the affine restrictions of the global rounded phases both approximate the same restricted
phases, then the restricted global top tensors are zero or powers of one common local
functional. -/
theorem Cross.restrictedTopDerivative_localClassification_of_common_approx
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (t : Fin d → F2)
    (globalPhase : NonzeroVector p → (Fin q → F2) → Circle)
    (hglobalDegree : ∀ r, PhaseDegreeAtMost k (globalPhase r))
    (hlocalDegree : ∀ r, PhaseDegreeAtMost k (G.rowRulingPhase r t))
    (L : (Fin d → F2) →ₗ[F2] (Fin q → F2)) (a : Fin q → F2)
    (target : NonzeroVector p → (Fin d → F2) → Circle)
    (hglobalClose : ∀ r, phaseL2DistanceSq (target r)
        (pullbackPhase L.toAddMonoidHom (translatePhase a (globalPhase r))) <
      phaseSeparationThresholdSq k / 4)
    (hlocalClose : ∀ r, phaseL2DistanceSq (target r) (G.rowRulingPhase r t) <
      phaseSeparationThresholdSq k / 4) :
    ∃ v : Fin d → F2, ∀ r : NonzeroVector p,
      (topDerivativeMultilinear hk (globalPhase r) (hglobalDegree r)).compLinearMap
          (fun _ => L) = 0 ∨
        (topDerivativeMultilinear hk (globalPhase r) (hglobalDegree r)).compLinearMap
            (fun _ => L) = linearPurePower k (dotFunctional v) := by
  have hid (r : NonzeroVector p) :
      topDerivativeMultilinear hk (G.rowRulingPhase r t) (hlocalDegree r) =
        (topDerivativeMultilinear hk (globalPhase r) (hglobalDegree r)).compLinearMap
          (fun _ => L) := by
    exact topDerivativeMultilinear_eq_compLinearMap_of_common_affineApprox
      hk (target r) (globalPhase r) (G.rowRulingPhase r t)
      (hglobalDegree r) (hlocalDegree r) L a (hglobalClose r) (hlocalClose r)
  obtain ⟨v, hv⟩ := G.topDerivativeMultilinear_localClassification hk t hlocalDegree
  refine ⟨v, ?_⟩
  intro r
  rw [← hid r]
  exact hv r

/-- Restriction law: the top tensor of a restricted phase is the restriction of
the global top tensor. -/
theorem topDerivativeMultilinear_restrict
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (W : Submodule F2 V) :
    topDerivativeMultilinear hk (pullbackPhase W.subtype.toAddMonoidHom ψ)
        (hψ.pullback W.subtype.toAddMonoidHom) =
      restrictMultilinear (topDerivativeMultilinear hk ψ hψ) W := by
  ext directions
  exact topDerivativeF2_pullback k W.subtype ψ directions

/-- Decoding `topDerivativeMultilinear` recovers the circle-valued top derivative. -/
theorem binaryCircleValue_topDerivativeMultilinear
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions : Fin k → V) :
    binaryCircleValue (topDerivativeMultilinear hk ψ hψ directions) =
      topDerivativeTensor k ψ directions := by
  apply binaryCircleValue_bit
  exact topDerivativeTensor_eq_one_or_neg_one hk ψ hψ directions

/-- Pointwise vanishing of the `F2` top tensor is equivalent to a trivial circle top derivative. -/
theorem topDerivativeMultilinear_apply_eq_zero_iff
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ)
    (directions : Fin k → V) :
    topDerivativeMultilinear hk ψ hψ directions = 0 ↔
      topDerivativeTensor k ψ directions = 1 := by
  constructor
  · intro hzero
    have hrecover := binaryCircleValue_topDerivativeMultilinear hk ψ hψ directions
    rw [hzero] at hrecover
    exact hrecover.symm
  · intro hone
    change binaryCircleBit (topDerivativeTensor k ψ directions) = 0
    rw [hone]
    exact binaryCircleBit_one

/-- `topDerivativeMultilinear` vanishes exactly when every circle-valued top derivative is
trivial. -/
theorem topDerivativeMultilinear_eq_zero_iff
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ) :
    topDerivativeMultilinear hk ψ hψ = 0 ↔
      ∀ directions : Fin k → V, topDerivativeTensor k ψ directions = 1 := by
  constructor
  · intro hzero directions
    apply (topDerivativeMultilinear_apply_eq_zero_iff hk ψ hψ directions).mp
    have happ := MultilinearMap.congr_fun hzero directions
    simpa using happ
  · intro htrivial
    ext directions
    apply (topDerivativeMultilinear_apply_eq_zero_iff hk ψ hψ directions).mpr
    exact htrivial directions

/-- Vanishing of the order-`k` top tensor is exactly a drop of phase degree to `k - 1`. -/
theorem topDerivativeMultilinear_eq_zero_iff_degree_pred
    {V : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k) (ψ : V → Circle) (hψ : PhaseDegreeAtMost k ψ) :
    topDerivativeMultilinear hk ψ hψ = 0 ↔ PhaseDegreeAtMost (k - 1) ψ := by
  rw [topDerivativeMultilinear_eq_zero_iff]
  constructor
  · intro htrivial hs hlen x
    have hlenk : hs.length = k := by omega
    let directions : Fin k → V := fun i ↦ hs.get (Fin.cast hlenk.symm i)
    have hofFn : List.ofFn directions = hs := by
      subst k
      simp [directions]
    have hzero := htrivial directions
    change iteratedMultiplicativeDerivative (List.ofFn directions) ψ 0 = 1 at hzero
    rw [hofFn] at hzero
    have hψlength : PhaseDegreeAtMost hs.length ψ := by
      rw [hlenk]
      exact hψ
    calc
      iteratedMultiplicativeDerivative hs ψ x =
          iteratedMultiplicativeDerivative hs ψ 0 :=
        topDerivative_basepoint_independent hs ψ hψlength x 0
      _ = 1 := hzero
  · intro hdegree directions
    change iteratedMultiplicativeDerivative (List.ofFn directions) ψ 0 = 1
    apply hdegree (List.ofFn directions)
    simp
    omega

/-- Top-derivative gluing (Phase H): if on every subspace `W` of dimension at most `max k 2`
the restricted top tensors of all phases are zero or the pure power of one common root on
`W`, then either all phases have degree at most `k - 1`, or there is a nonzero functional `v`
with every top tensor equal to `c j • linearPurePower k v`, where `c j = 0` exactly for the
phases whose degree drops. -/
theorem phaseTopDerivativeGluing
    {V J : Type*} [AddCommGroup V] [Module F2 V]
    {k : ℕ} (hk : 0 < k)
    (phases : J → V → Circle)
    (hdegree : ∀ j, PhaseDegreeAtMost k (phases j))
    (hlocal : ∀ W : Submodule F2 V, Module.finrank F2 W ≤ max k 2 →
      ∃ localRoot : W →ₗ[F2] F2, ∀ j,
        topDerivativeMultilinear hk
            (pullbackPhase W.subtype.toAddMonoidHom (phases j))
            ((hdegree j).pullback W.subtype.toAddMonoidHom) = 0 ∨
          topDerivativeMultilinear hk
              (pullbackPhase W.subtype.toAddMonoidHom (phases j))
              ((hdegree j).pullback W.subtype.toAddMonoidHom) =
            linearPurePower k localRoot) :
    (∀ j, PhaseDegreeAtMost (k - 1) (phases j)) ∨
      ∃ v : V →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
        (∀ j, topDerivativeMultilinear hk (phases j) (hdegree j) =
          c j • linearPurePower k v) ∧
        ∀ j, PhaseDegreeAtMost (k - 1) (phases j) ↔ c j = 0 := by
  classical
  have hlocalTensor :
      ∀ W : Submodule F2 V, Module.finrank F2 W ≤ max k 2 →
        ∃ localRoot : W →ₗ[F2] F2, ∀ j,
          restrictMultilinear
              (topDerivativeMultilinear hk (phases j) (hdegree j)) W = 0 ∨
            restrictMultilinear
                (topDerivativeMultilinear hk (phases j) (hdegree j)) W =
              linearPurePower k localRoot := by
    intro W hW
    rcases hlocal W hW with ⟨localRoot, hclasses⟩
    refine ⟨localRoot, fun j ↦ ?_⟩
    have hrestrict :=
      topDerivativeMultilinear_restrict hk (phases j) (hdegree j) W
    rcases hclasses j with hzero | hpure
    · left
      rw [← hrestrict]
      exact hzero
    · right
      rw [← hrestrict]
      exact hpure
  rcases purePowerGluing hk
      (fun j ↦ topDerivativeMultilinear hk (phases j) (hdegree j))
      hlocalTensor with hall | ⟨v, hv, c, hc, _hactive⟩
  · left
    intro j
    apply (topDerivativeMultilinear_eq_zero_iff_degree_pred
      hk (phases j) (hdegree j)).mp
    exact hall j
  · right
    refine ⟨v, hv, c, hc, ?_⟩
    intro j
    constructor
    · intro hdrop
      have htopZero := (topDerivativeMultilinear_eq_zero_iff_degree_pred
        hk (phases j) (hdegree j)).mpr hdrop
      rcases f2_eq_zero_or_one (c j) with hzero | hone
      · exact hzero
      · exfalso
        have hj := hc j
        rw [hone, one_smul] at hj
        have hpureZero : linearPurePower k v = 0 := hj.symm.trans htopZero
        exact (linearPurePower_ne_zero hk v).2 hv hpureZero
    · intro hzero
      apply (topDerivativeMultilinear_eq_zero_iff_degree_pred
        hk (phases j) (hdegree j)).mp
      rw [hc j, hzero, zero_smul]

end
end Grassmann.BilinearForms
