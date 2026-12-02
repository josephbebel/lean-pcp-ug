import Grassmann.HGraph.PseudorandomRestriction
import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.Fourier.FrequencyRepresentation

/-!
# Zoom-out Fourier coefficients

The Fourier calculation at the start of Lemma 3.4 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). For a basis-invariant function `F`
of `r + n` vectors and a nonzero `A`, the Fourier coefficient of the restriction of `F` to the
hyperplane `W_A = A^⊥` (`orthogonalSubmodule B A`) at a tuple `(T, 0)` with zero tail is the sum
of the ambient coefficients at the coordinatewise toggles `T_i` or `T_i + A`. Basis invariance
collapses the toggles with nonzero tail to `2^(r+n) - 2^r` copies of one coefficient with a
single tail entry `A`; solving for that coefficient gives
`fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_prefix`.

The last part of the file shows that, when `(A, T)` is independent, the zero-tail toggles are in
bijection with the `2^r` subspaces of dimension `r` of `Span(A, T)` that avoid `A`
(`prefixToggleAvoidingSubspaceEquiv`), and restates the identity as a sum over these subspaces
(`fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_avoidingSubspace_sum`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/--
Fourier coefficient of a function on tuples from a submodule `W`, tested against ambient
frequencies: the average over `x ∈ W^ι` of `F x · χ_T(x)`.

This is the coefficient of `F_{W_A}` in Lemma 3.4 of TR18-006: frequencies live in the ambient
dual space, while points are sampled from `W_A`.
-/
def submoduleFourierCoeff {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W]
    (F : HVertex ι W → ℝ) (T : ι → V) : ℝ :=
  Probability.avg (fun x : HVertex ι W =>
    F x * hCharacter B T (fun i => ((x i : W) : V)))

/-- In an `F₂`-module, `x + y = z` is equivalent to `x = y + z`. -/
theorem add_eq_iff_eq_add_of_f2 {V : Type v} [AddCommGroup V] [Module F2 V]
    (x y z : V) :
    x + y = z ↔ x = y + z := by
  constructor
  · intro h
    calc
      x = x + 0 := by rw [add_zero]
      _ = x + (y + y) := by rw [add_self_eq_zero_of_f2 y]
      _ = (x + y) + y := by abel
      _ = z + y := by rw [h]
      _ = y + z := by abel
  · intro h
    calc
      x + y = (y + z) + y := by rw [h]
      _ = z + (y + y) := by abel
      _ = z := by rw [add_self_eq_zero_of_f2 y, add_zero]

/-- Toggle each coordinate frequency by either `0` or `A`. -/
def orthogonalToggleFrequency {ι : Type u} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : ι → V) (c : ι → F2) : ι → V :=
  fun i => T i + c i • A

/-- Toggling by `c_i A` makes the tested coordinate sum equal to `c_i A`. -/
theorem orthogonalToggleFrequency_add_test {ι : Type u} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : ι → V) (c : ι → F2) (i : ι) :
    orthogonalToggleFrequency A T c i + T i = c i • A := by
  unfold orthogonalToggleFrequency
  calc
    (T i + c i • A) + T i = c i • A + (T i + T i) := by abel
    _ = c i • A := by rw [add_self_eq_zero_of_f2 (T i), add_zero]

/-- Every explicit toggle satisfies the `{0, A}` survival condition. -/
theorem orthogonalToggleFrequency_good {ι : Type u} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : ι → V) (c : ι → F2) :
    ∀ i, orthogonalToggleFrequency A T c i + T i = 0 ∨
      orthogonalToggleFrequency A T c i + T i = A := by
  intro i
  rw [orthogonalToggleFrequency_add_test]
  rcases f2_eq_zero_or_one (c i) with hzero | hone
  · left
    simp [hzero]
  · right
    simp [hone]

/--
The surviving frequencies in the `W_A` restriction are exactly the coordinatewise
toggles `T_i` or `T_i + A`.
-/
def orthogonalToggleFrequencySubtypeEquiv {ι : Type u} {V : Type v}
    [DecidableEq V] [AddCommGroup V] [Module F2 V] {A : V} (hA : A ≠ 0) (T : ι → V) :
    (ι → F2) ≃
      {Q : ι → V // ∀ i, Q i + T i = 0 ∨ Q i + T i = A} where
  toFun c := ⟨orthogonalToggleFrequency A T c, orthogonalToggleFrequency_good A T c⟩
  invFun Q := fun i => if Q.1 i + T i = A then 1 else 0
  left_inv c := by
    ext i
    change (if orthogonalToggleFrequency A T c i + T i = A then (1 : F2) else 0) = c i
    rw [orthogonalToggleFrequency_add_test]
    rcases f2_eq_zero_or_one (c i) with hzero | hone
    · rw [hzero]
      simp [hA.symm]
    · rw [hone]
      simp
  right_inv Q := by
    apply Subtype.ext
    funext i
    rcases Q.2 i with hzero | hself
    · have hnot : ¬Q.1 i + T i = A := by
        intro h
        rw [hzero] at h
        exact hA h.symm
      have hQi : Q.1 i = T i := (add_eq_zero_iff_eq_of_f2 (Q.1 i) (T i)).mp hzero
      change T i + (if Q.1 i + T i = A then (1 : F2) else 0) • A = Q.1 i
      rw [ite_eq_right hnot, hQi]
      simp
    · have hQi : Q.1 i = T i + A :=
        (add_eq_iff_eq_add_of_f2 (Q.1 i) (T i) A).mp hself
      change T i + (if Q.1 i + T i = A then (1 : F2) else 0) • A = Q.1 i
      rw [ite_eq_left hself, hQi]
      simp

/-- Split coefficient choices into prefix and tail blocks. -/
def coefficientSplitEquiv (r n : ℕ) :
    (Fin (r + n) → F2) ≃ (Fin r → F2) × (Fin n → F2) where
  toFun c := (prefixPart r n c, tailPart r n c)
  invFun p := Fin.append p.1 p.2
  left_inv c := by
    exact append_prefixPart_tailPart r n c
  right_inv p := by
    apply Prod.ext
    · exact prefixPart_append r n p.1 p.2
    · exact tailPart_append r n p.1 p.2

/-- Tail-nonzero coefficient choices split as arbitrary prefix and nonzero tail. -/
def coefficientSplitTailNonzeroEquiv (r n : ℕ) :
    {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} ≃
      (Fin r → F2) × {t : Fin n → F2 // t ≠ 0} where
  toFun c :=
    (prefixPart r n c.1,
      ⟨tailPart r n c.1, by
        intro htail
        rcases c.2 with ⟨j, hj⟩
        exact hj (congr_fun htail j)⟩)
  invFun p :=
    ⟨Fin.append p.1 p.2.1, by
      by_contra h
      apply p.2.2
      funext j
      by_contra hj
      exact h ⟨j, by
        simpa using hj⟩⟩
  left_inv c := by
    apply Subtype.ext
    exact append_prefixPart_tailPart r n c.1
  right_inv p := by
    apply Prod.ext
    · exact prefixPart_append r n p.1 p.2.1
    · apply Subtype.ext
      exact tailPart_append r n p.1 p.2.1

/-- Tail-zero coefficient choices are exactly arbitrary prefix choices. -/
def coefficientSplitTailZeroEquiv (r n : ℕ) :
    {c : Fin (r + n) → F2 // ∀ j : Fin n, tailPart r n c j = 0} ≃
      (Fin r → F2) where
  toFun c := prefixPart r n c.1
  invFun a :=
    ⟨Fin.append a (fun _ : Fin n => 0), by
      intro j
      simp⟩
  left_inv c := by
    apply Subtype.ext
    have htail : (fun _ : Fin n => 0) = tailPart r n c.1 := by
      funext j
      exact (c.2 j).symm
    rw [← append_prefixPart_tailPart r n c.1, ← htail]
  right_inv a := by
    exact prefixPart_append r n a (fun _ : Fin n => 0)

/-- Cardinality of `F₂^r`. -/
theorem card_fin_fun_f2 (r : ℕ) :
    Fintype.card (Fin r → F2) = 2 ^ r := by
  have hcard : Fintype.card F2 = 2 := by
    decide
  rw [Fintype.card_fun]
  simp [hcard]

/-- Cardinality of the nonzero vectors in `F₂^n`. -/
theorem card_nonzero_fin_fun_f2 (n : ℕ) :
    Fintype.card {t : Fin n → F2 // t ≠ 0} = 2 ^ n - 1 := by
  have hcompl := Fintype.card_subtype_compl (fun t : Fin n → F2 => t = 0)
  have hzero : Fintype.card {t : Fin n → F2 // t = 0} = 1 := by
    simp only [Fintype.card_subtype_eq]
  have htotal := card_fin_fun_f2 n
  rw [hzero, htotal] at hcompl
  omega

/-- There are `2^(r+n) - 2^r` coefficient choices with a nonzero tail block. -/
theorem card_coefficients_tail_nonzero (r n : ℕ) :
    Fintype.card {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} =
      2 ^ (r + n) - 2 ^ r := by
  have hsplit :
      Fintype.card {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} =
        Fintype.card ((Fin r → F2) × {t : Fin n → F2 // t ≠ 0}) :=
    Fintype.card_congr (coefficientSplitTailNonzeroEquiv r n)
  rw [hsplit, Fintype.card_prod, card_fin_fun_f2, card_nonzero_fin_fun_f2]
  rw [pow_add]
  rw [Nat.mul_sub_left_distrib]
  simp

/--
For a test tuple with zero tail, toggling by a coefficient vector splits into a
prefix toggle and tail multiples of `A`.
-/
theorem orthogonalToggleFrequency_append_zero {r n : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (c : Fin (r + n) → F2) :
    orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c =
      Fin.append
        (orthogonalToggleFrequency A T (prefixPart r n c))
        (fun j : Fin n => tailPart r n c j • A) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [orthogonalToggleFrequency, prefixPart]
  · simp [orthogonalToggleFrequency, tailPart]

/--
If the coefficient toggle has zero tail, toggling a zero-tail test tuple only
changes the prefix frequencies.
-/
theorem orthogonalToggleFrequency_append_zero_tail_zero {r n : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) {c : Fin (r + n) → F2}
    (htail : ∀ j : Fin n, tailPart r n c j = 0) :
    orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c =
      Fin.append (orthogonalToggleFrequency A T (prefixPart r n c)) (fun _ : Fin n => 0) := by
  rw [orthogonalToggleFrequency_append_zero]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp [htail j]

/--
Coefficient-space shear from a pivot coordinate: every non-pivot coordinate may
add a fixed multiple of the pivot coordinate, while the pivot is unchanged.
-/
def pivotShearMap {ι : Type u} [DecidableEq ι] (q : ι) (d : ι → F2) :
    (ι → F2) →ₗ[F2] (ι → F2) where
  toFun x := fun i => if i = q then x i else x i + d i * x q
  map_add' x y := by
    ext i
    by_cases hi : i = q
    · simp [hi]
    · simp [hi, mul_add, add_left_comm, add_assoc]
  map_smul' a x := by
    ext i
    by_cases hi : i = q
    · simp [hi]
    · simp [hi, smul_eq_mul, mul_add, mul_left_comm]

/-- The pivot shear is its own inverse over `F₂`. -/
theorem pivotShearMap_involutive {ι : Type u} [DecidableEq ι] (q : ι) (d : ι → F2) :
    Function.Involutive (pivotShearMap q d) := by
  intro x
  ext i
  by_cases hi : i = q
  · simp [pivotShearMap, hi]
  · simp [pivotShearMap, hi, add_assoc, add_self_eq_zero_of_f2]

/-- The invertible coordinate change associated to `pivotShearMap`. -/
def pivotShearEquiv {ι : Type u} [DecidableEq ι] (q : ι) (d : ι → F2) :
    (ι → F2) ≃ₗ[F2] (ι → F2) :=
  LinearEquiv.mk (pivotShearMap q d) (pivotShearMap q d)
    (pivotShearMap_involutive q d) (pivotShearMap_involutive q d)

/-- The dual action of a pivot shear performs the corresponding frequency row operations. -/
theorem dualFrequencyAction_pivotShearEquiv {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (T : ι → V) (q : ι) (d : ι → F2) :
    dualFrequencyAction (pivotShearEquiv q d).toLinearMap T =
      fun i => if i = q then T q else T i + d i • T q := by
  classical
  ext i
  have hcoeff :
      (fun k => (pivotShearEquiv q d).toLinearMap (Pi.single k (1 : F2)) i) =
        if i = q then (Pi.single q (1 : F2) : ι → F2)
        else (Pi.single i (1 : F2) : ι → F2) + d i •
          (Pi.single q (1 : F2) : ι → F2) := by
    by_cases hi : i = q
    · subst i
      ext k
      by_cases hk : k = q
      · subst k
        simp [pivotShearEquiv, pivotShearMap]
      · simp [pivotShearEquiv, pivotShearMap, hk, Ne.symm hk]
    · ext k
      have hsingle_i :
          (Pi.single k (1 : F2) : ι → F2) i = (Pi.single i (1 : F2) : ι → F2) k := by
        by_cases hk : k = i
        · subst k
          simp
        · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (Ne.symm hk)]
      have hsingle_q :
          (Pi.single k (1 : F2) : ι → F2) q = (Pi.single q (1 : F2) : ι → F2) k := by
        by_cases hk : k = q
        · subst k
          simp
        · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (Ne.symm hk)]
      simp [pivotShearEquiv, pivotShearMap, hi, Pi.add_apply, smul_eq_mul, hsingle_i,
        hsingle_q]
  change frequencyCombination T
      (fun k => (pivotShearEquiv q d).toLinearMap (Pi.single k (1 : F2)) i) =
    if i = q then T q else T i + d i • T q
  rw [hcoeff]
  by_cases hi : i = q
  · subst i
    simp
  · rw [ite_eq_right hi, map_add, map_smul]
    rw [frequencyCombination_piSingle, frequencyCombination_piSingle]
    simp [hi]

/--
The shear bits that normalize a nonzero tail toggle using `pivot` as the
surviving tail coordinate.
-/
def tailPivotNormalizeBits (r n : ℕ) (pivot : Fin n) (c : Fin (r + n) → F2) :
    Fin (r + n) → F2 :=
  Fin.addCases
    (fun i : Fin r => prefixPart r n c i)
    (fun j : Fin n => if j = pivot then 0 else tailPart r n c j)

/--
If the selected tail coefficient is one, a pivot shear turns the corresponding
toggle tuple into the canonical tuple with prefix `T` and a single tail `A`.
-/
theorem dualFrequencyAction_tailPivotNormalize {r n : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V]
    (A : V) (T : Fin r → V) (c : Fin (r + n) → F2) {pivot : Fin n}
    (hpivot : tailPart r n c pivot = 1) :
    dualFrequencyAction
        (pivotShearEquiv (Fin.natAdd r pivot) (tailPivotNormalizeBits r n pivot c)).toLinearMap
        (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c) =
      Fin.append T (Pi.single pivot A) := by
  classical
  let Q : Fin (r + n) → V :=
    orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c
  let d : Fin (r + n) → F2 := tailPivotNormalizeBits r n pivot c
  have hQpivot : Q (Fin.natAdd r pivot) = A := by
    change (Fin.append T (fun _ : Fin n => 0)) (Fin.natAdd r pivot) +
        c (Fin.natAdd r pivot) • A = A
    have hc : c (Fin.natAdd r pivot) = 1 := by
      simpa [tailPart] using hpivot
    simp [hc]
  change dualFrequencyAction (pivotShearEquiv (Fin.natAdd r pivot) d).toLinearMap Q =
    Fin.append T (Pi.single pivot A)
  rw [dualFrequencyAction_pivotShearEquiv]
  ext i
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i
  · have hne : Fin.castAdd n a ≠ Fin.natAdd r pivot := by
      intro h
      have hlt : (Fin.natAdd r pivot : ℕ) < r := by
        rw [← h]
        exact a.isLt
      simp at hlt
    simp [Q, d, hne, hQpivot, tailPivotNormalizeBits, orthogonalToggleFrequency,
      prefixPart, add_assoc, add_self_eq_zero_of_f2]
  · by_cases hj : j = pivot
    · subst j
      simp [Q, hQpivot]
    · have hne : Fin.natAdd r j ≠ Fin.natAdd r pivot := by
        intro h
        apply hj
        ext
        exact Nat.add_left_cancel (congrArg Fin.val h)
      simp [Q, d, hne, hj, hQpivot, tailPivotNormalizeBits, orthogonalToggleFrequency,
        tailPart, add_self_eq_zero_of_f2]

/--
For a basis-invariant function, a toggle whose chosen tail bit is one has the
same Fourier coefficient as the canonical tuple with only that tail `A` present.
-/
theorem fourierCoeff_orthogonalToggleFrequency_append_zero_eq_single_tail
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : V) (T : Fin r → V) (c : Fin (r + n) → F2) {pivot : Fin n}
    (hpivot : tailPart r n c pivot = 1) :
    fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c) =
      fourierCoeff B F (Fin.append T (Pi.single pivot A)) := by
  let d : Fin (r + n) → F2 := tailPivotNormalizeBits r n pivot c
  rw [fourierCoeff_eq_dualFrequencyAction B hF (pivotShearEquiv (Fin.natAdd r pivot) d)
    (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c)]
  rw [dualFrequencyAction_tailPivotNormalize A T c hpivot]

/-- Permute coefficient coordinates by an equivalence of the index type. -/
def coordinatePermLinearEquiv {ι : Type u} (e : ι ≃ ι) :
    (ι → F2) ≃ₗ[F2] (ι → F2) where
  toFun x := fun i => x (e i)
  invFun x := fun i => x (e.symm i)
  left_inv x := by
    ext i
    simp
  right_inv x := by
    ext i
    simp
  map_add' x y := by
    ext i
    rfl
  map_smul' a x := by
    ext i
    rfl

/-- The dual action of a coordinate permutation permutes the frequency tuple. -/
theorem dualFrequencyAction_coordinatePermLinearEquiv {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (T : ι → V) (e : ι ≃ ι) :
    dualFrequencyAction (coordinatePermLinearEquiv e).toLinearMap T = T ∘ e := by
  classical
  ext i
  have hcoeff :
      (fun k => (coordinatePermLinearEquiv e).toLinearMap (Pi.single k (1 : F2)) i) =
        (Pi.single (e i) (1 : F2) : ι → F2) := by
    ext k
    by_cases hk : k = e i
    · subst k
      simp [coordinatePermLinearEquiv]
    · simp [coordinatePermLinearEquiv, hk, Ne.symm hk]
  change frequencyCombination T
      (fun k => (coordinatePermLinearEquiv e).toLinearMap (Pi.single k (1 : F2)) i) =
    T (e i)
  rw [hcoeff, frequencyCombination_piSingle]

/-- Swapping two tail coordinates moves the single `A` between them. -/
theorem append_single_tail_comp_swap {r n : ℕ} {V : Type v} [Zero V] [DecidableEq V]
    (A : V) (T : Fin r → V) (pivot target : Fin n) :
    (Fin.append T (Pi.single pivot A)) ∘
        Equiv.swap (Fin.natAdd r target) (Fin.natAdd r pivot) =
      Fin.append T (Pi.single target A) := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i
  · have htarget : Fin.castAdd n a ≠ Fin.natAdd r target := by
      intro h
      have hlt : (Fin.natAdd r target : ℕ) < r := by
        rw [← h]
        exact a.isLt
      simp at hlt
    have hpivot : Fin.castAdd n a ≠ Fin.natAdd r pivot := by
      intro h
      have hlt : (Fin.natAdd r pivot : ℕ) < r := by
        rw [← h]
        exact a.isLt
      simp at hlt
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne htarget hpivot]
    simp
  · by_cases hjt : j = target
    · subst j
      simp
    · by_cases hjp : j = pivot
      · subst j
        by_cases htp : target = pivot
        · subst target
          simp
        · simp [hjt, htp]
      · have htarget : Fin.natAdd r j ≠ Fin.natAdd r target := by
          intro h
          apply hjt
          ext
          exact Nat.add_left_cancel (congrArg Fin.val h)
        have hpivot : Fin.natAdd r j ≠ Fin.natAdd r pivot := by
          intro h
          apply hjp
          ext
          exact Nat.add_left_cancel (congrArg Fin.val h)
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne htarget hpivot]
        simp [Pi.single_eq_of_ne hjp, Pi.single_eq_of_ne hjt]

/-- All single-tail representatives have the same coefficient for basis-invariant functions. -/
theorem fourierCoeff_single_tail_eq_single_tail
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : V) (T : Fin r → V) (pivot target : Fin n) :
    fourierCoeff B F (Fin.append T (Pi.single pivot A)) =
      fourierCoeff B F (Fin.append T (Pi.single target A)) := by
  let e := Equiv.swap (Fin.natAdd r target) (Fin.natAdd r pivot)
  rw [fourierCoeff_eq_dualFrequencyAction B hF (coordinatePermLinearEquiv e)
    (Fin.append T (Pi.single pivot A))]
  rw [dualFrequencyAction_coordinatePermLinearEquiv]
  exact congrArg (fun S => fourierCoeff B F S)
    (append_single_tail_comp_swap A T pivot target)

/--
Every nonzero-tail toggle contributes the same coefficient as a fixed single-tail
representative.
-/
theorem fourierCoeff_orthogonalToggleFrequency_append_zero_tail_nonzero_eq_fixed_single_tail
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : V) (T : Fin r → V) (target : Fin n) {c : Fin (r + n) → F2}
    (htail : ∃ j : Fin n, tailPart r n c j ≠ 0) :
    fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c) =
      fourierCoeff B F (Fin.append T (Pi.single target A)) := by
  rcases htail with ⟨pivot, hpivot_ne⟩
  have hpivot : tailPart r n c pivot = 1 := by
    rcases f2_eq_zero_or_one (tailPart r n c pivot) with hzero | hone
    · exact False.elim (hpivot_ne hzero)
    · exact hone
  calc
    fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c)
        = fourierCoeff B F (Fin.append T (Pi.single pivot A)) := by
          exact fourierCoeff_orthogonalToggleFrequency_append_zero_eq_single_tail
            B hF A T c hpivot
    _ = fourierCoeff B F (Fin.append T (Pi.single target A)) := by
          exact fourierCoeff_single_tail_eq_single_tail B hF A T pivot target

/-- Collapse the nonzero-tail part of the toggle sum to cardinality times one coefficient. -/
theorem tail_nonzero_toggle_sum_eq_card_mul_single_tail
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : V) (T : Fin r → V) (target : Fin n) :
    (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
        fourierCoeff B F
          (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1)) =
      (Fintype.card {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} : ℝ) *
        fourierCoeff B F (Fin.append T (Pi.single target A)) := by
  classical
  let K := fourierCoeff B F (Fin.append T (Pi.single target A))
  calc
    (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
        fourierCoeff B F
          (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1))
        = ∑ _c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0}, K := by
          apply Finset.sum_congr rfl
          intro c _
          exact fourierCoeff_orthogonalToggleFrequency_append_zero_tail_nonzero_eq_fixed_single_tail
            B hF A T target c.2
    _ = (Fintype.card {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} : ℝ) *
        fourierCoeff B F (Fin.append T (Pi.single target A)) := by
          simp [K, nsmul_eq_mul]

/-- Counted form of the nonzero-tail collapse. -/
theorem tail_nonzero_toggle_sum_eq_count_mul_single_tail
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : V) (T : Fin r → V) (target : Fin n) :
    (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
        fourierCoeff B F
          (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1)) =
      ((2 ^ (r + n) - 2 ^ r : ℕ) : ℝ) *
        fourierCoeff B F (Fin.append T (Pi.single target A)) := by
  rw [tail_nonzero_toggle_sum_eq_card_mul_single_tail B hF A T target,
    card_coefficients_tail_nonzero]

/--
If a toggle has nonzero tail, its frequency span is exactly
`Span(A, T_1, ..., T_r)`.
-/
theorem span_orthogonalToggleFrequency_append_zero_tail_nonzero {r n : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) {c : Fin (r + n) → F2}
    (htail : ∃ j : Fin n, tailPart r n c j ≠ 0) :
    Submodule.span F2
        (Set.range (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c)) =
      Submodule.span F2 (Set.range (Fin.cons A T)) := by
  classical
  let Q : Fin (r + n) → V :=
    orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c
  let target : Fin (r + 1) → V := Fin.cons A T
  have hA_mem_Q : A ∈ Submodule.span F2 (Set.range Q) := by
    rcases htail with ⟨j, hj⟩
    have hcj : tailPart r n c j = 1 := by
      rcases f2_eq_zero_or_one (tailPart r n c j) with hzero | hone
      · exact False.elim (hj hzero)
      · exact hone
    have hQj : Q (Fin.natAdd r j) = A := by
      change (Fin.append T (fun _ : Fin n => 0)) (Fin.natAdd r j) +
          c (Fin.natAdd r j) • A = A
      have hcj' : c (Fin.natAdd r j) = 1 := by
        simpa [tailPart] using hcj
      simp [hcj']
    exact Submodule.subset_span ⟨Fin.natAdd r j, hQj⟩
  have hT_mem_Q : ∀ i : Fin r, T i ∈ Submodule.span F2 (Set.range Q) := by
    intro i
    have hQi : Q (Fin.castAdd n i) ∈ Submodule.span F2 (Set.range Q) :=
      Submodule.subset_span (Set.mem_range_self (Fin.castAdd n i))
    have hA' : c (Fin.castAdd n i) • A ∈ Submodule.span F2 (Set.range Q) :=
      Submodule.smul_mem _ _ hA_mem_Q
    have hsum : Q (Fin.castAdd n i) + c (Fin.castAdd n i) • A ∈
        Submodule.span F2 (Set.range Q) :=
      Submodule.add_mem _ hQi hA'
    have hval : Q (Fin.castAdd n i) + c (Fin.castAdd n i) • A = T i := by
      change
        ((Fin.append T (fun _ : Fin n => 0)) (Fin.castAdd n i) +
            c (Fin.castAdd n i) • A) +
          c (Fin.castAdd n i) • A = T i
      simp
      rw [add_assoc, add_self_eq_zero_of_f2 (c (Fin.castAdd n i) • A), add_zero]
    rw [← hval]
    exact hsum
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hTj : T j ∈ Submodule.span F2 (Set.range target) :=
        Submodule.subset_span ⟨j.succ, by simp [target]⟩
      have hA : A ∈ Submodule.span F2 (Set.range target) :=
        Submodule.subset_span ⟨0, by simp [target]⟩
      have hQprefix :
          orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c
              (Fin.castAdd n j) =
            T j + c (Fin.castAdd n j) • A := by
        simp [orthogonalToggleFrequency]
      rw [hQprefix]
      exact Submodule.add_mem _ hTj (Submodule.smul_mem _ _ hA)
    · have hA : A ∈ Submodule.span F2 (Set.range target) :=
        Submodule.subset_span ⟨0, by simp [target]⟩
      have hQtail :
          orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c
              (Fin.natAdd r j) =
            c (Fin.natAdd r j) • A := by
        simp [orthogonalToggleFrequency]
      rw [hQtail]
      exact Submodule.smul_mem _ _ hA
  · rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hA_mem_Q
    · exact hT_mem_Q j

/--
If every coordinate frequency is either `0` or `A`, the restricted tuple
character is constant one on `W_A`.
-/
theorem avg_hCharacter_orthogonalSubmodule_eq_one_of_forall_zero_or_self
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) {R : ι → V}
    (hR : ∀ i, R i = 0 ∨ R i = A) :
    Probability.avg (fun x : HVertex ι (orthogonalSubmodule B A) =>
      hCharacter B R (fun i => ((x i : orthogonalSubmodule B A) : V))) = 1 := by
  calc
    Probability.avg (fun x : HVertex ι (orthogonalSubmodule B A) =>
        hCharacter B R (fun i => ((x i : orthogonalSubmodule B A) : V)))
        = Probability.avg (fun _ : HVertex ι (orthogonalSubmodule B A) => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro x
          unfold hCharacter
          apply Finset.prod_eq_one
          intro i _
          rcases hR i with hzero | hself
          · rw [hzero]
            simp [walsh]
          · rw [hself]
            have hx : B A ((x i : orthogonalSubmodule B A) : V) = 0 := (x i).2
            simp [walsh, hx]
    _ = 1 := Probability.avg_const 1

/--
If one coordinate frequency is neither `0` nor `A`, the restricted tuple
character has zero average on `W_A`.
-/
theorem avg_hCharacter_orthogonalSubmodule_eq_zero_of_exists_ne_zero_ne_self
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {R : ι → V} (hbad : ∃ i, R i ≠ 0 ∧ R i ≠ A) :
    Probability.avg (fun x : HVertex ι (orthogonalSubmodule B A) =>
      hCharacter B R (fun i => ((x i : orthogonalSubmodule B A) : V))) = 0 := by
  classical
  rcases hbad with ⟨i, hi0, hiA⟩
  let W := orthogonalSubmodule B A
  let Rest := HVertex {j // j ≠ i} W
  have : Nonempty W := ⟨0⟩
  have : Nonempty Rest := ⟨fun _ => 0⟩
  have hsplit := avg_comp_equiv (hVertexSplitEquiv (V := W) i).symm
    (fun x : HVertex ι W => hCharacter B R (fun j => ((x j : W) : V)))
  rw [← hsplit]
  let restFactor : Rest → ℝ := fun r =>
    ∏ j : {j // j ≠ i}, walsh B (R j.1) ((r j : W) : V)
  have hpoint : ∀ p : W × Rest,
      hCharacter B R
          (fun j => ((((hVertexSplitEquiv (V := W) i).symm p) j : W) : V)) =
        walsh B (R i) ((p.1 : W) : V) * restFactor p.2 := by
    intro p
    unfold hCharacter restFactor
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i (fun j =>
      walsh B (R j) (((((hVertexSplitEquiv (V := W) i).symm p) j : W) : V)))]
    · congr 1
      · simp
      · rw [Finset.prod_subtype
          (s := Finset.univ \ {i}) (p := fun x => x ≠ i)
          (f := fun j =>
            walsh B (R j) (((((hVertexSplitEquiv (V := W) i).symm p) j : W) : V)))
          (h := by
            intro x
            simp)]
        apply Finset.prod_congr rfl
        intro j _
        have hji : j.1 ≠ i := j.2
        simp [hji]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  calc
    Probability.avg (fun p : W × Rest =>
        hCharacter B R
          (fun j => ((((hVertexSplitEquiv (V := W) i).symm p) j : W) : V)))
        = Probability.avg (fun p : W × Rest =>
            walsh B (R i) ((p.1 : W) : V) * restFactor p.2) := by
          apply Probability.avg_eq_of_const
          intro p
          rw [hpoint p]
    _ = Probability.avg (fun v : W =>
        ∑ r : Rest, walsh B (R i) ((v : W) : V) * restFactor r) /
          (Fintype.card Rest : ℝ) := by
          exact Probability.avg_product_right_eq_avg_sum_div
            (fun v : W => fun r : Rest => walsh B (R i) ((v : W) : V) * restFactor r)
    _ = Probability.avg (fun v : W =>
        walsh B (R i) ((v : W) : V) * ∑ r : Rest, restFactor r) /
          (Fintype.card Rest : ℝ) := by
          congr 1
          apply Probability.avg_eq_of_const
          intro v
          rw [Finset.mul_sum]
    _ = ((∑ r : Rest, restFactor r) *
          Probability.avg (fun v : W => walsh B (R i) ((v : W) : V))) /
          (Fintype.card Rest : ℝ) := by
          congr 1
          calc
            Probability.avg (fun v : W =>
                walsh B (R i) ((v : W) : V) * ∑ r : Rest, restFactor r)
                = Probability.avg (fun v : W =>
                    (∑ r : Rest, restFactor r) * walsh B (R i) ((v : W) : V)) := by
                  apply Probability.avg_eq_of_const
                  intro v
                  ring
            _ = (∑ r : Rest, restFactor r) *
                Probability.avg (fun v : W => walsh B (R i) ((v : W) : V)) := by
                  rw [Probability.avg_mul_left]
    _ = 0 := by
          rw [avg_walsh_orthogonalSubmodule_eq_zero_of_ne_zero_ne_self hB hA hi0 hiA]
          simp

/--
Tuple-character average on `W_A`: exactly the characters with every coordinate
in `{0, A}` survive.
-/
theorem avg_hCharacter_orthogonalSubmodule_eq_if_forall_zero_or_self
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (R : ι → V) :
    Probability.avg (fun x : HVertex ι (orthogonalSubmodule B A) =>
      hCharacter B R (fun i => ((x i : orthogonalSubmodule B A) : V))) =
        if ∀ i, R i = 0 ∨ R i = A then 1 else 0 := by
  classical
  by_cases hR : ∀ i, R i = 0 ∨ R i = A
  · rw [ite_eq_left hR]
    exact avg_hCharacter_orthogonalSubmodule_eq_one_of_forall_zero_or_self B A hR
  · rw [ite_eq_right hR]
    push Not at hR
    rcases hR with ⟨i, hi0, hiA⟩
    exact avg_hCharacter_orthogonalSubmodule_eq_zero_of_exists_ne_zero_ne_self
      hB hA ⟨i, hi0, hiA⟩

/--
First Fourier expansion in TR18-006 Lemma 3.4: restricting to the orthogonal
hyperplane `W_A` keeps exactly ambient frequencies whose coordinatewise sum with
the tested frequency lies in `{0, A}`.
-/
theorem submoduleFourierCoeff_orthogonalSubmodule_eq_sum
    {ell : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (F : HVertex (Fin ell) V → ℝ) (T : Fin ell → V) :
    submoduleFourierCoeff B (orthogonalSubmodule B A)
        (submoduleTupleRestriction F (orthogonalSubmodule B A)) T =
      ∑ Q : {Q : Fin ell → V // ∀ i, Q i + T i = 0 ∨ Q i + T i = A},
        fourierCoeff B F Q.1 := by
  classical
  let W := orthogonalSubmodule B A
  let good : (Fin ell → V) → Prop := fun Q => ∀ i, Q i + T i = 0 ∨ Q i + T i = A
  change submoduleFourierCoeff B W (submoduleTupleRestriction F W) T =
    ∑ Q : {Q : Fin ell → V // good Q}, fourierCoeff B F Q.1
  calc
    submoduleFourierCoeff B W (submoduleTupleRestriction F W) T =
        Probability.avg (fun x : HVertex (Fin ell) W =>
          (∑ Q : Fin ell → V,
              fourierCoeff B F Q *
                hCharacter B Q (fun i => ((x i : W) : V))) *
            hCharacter B T (fun i => ((x i : W) : V))) := by
          unfold submoduleFourierCoeff submoduleTupleRestriction
          apply Probability.avg_eq_of_const
          intro x
          rw [← congr_fun (hCharacterCombination_fourierCoeff_eq B hB F)
            (fun i => ((x i : W) : V))]
          rfl
    _ = Probability.avg (fun x : HVertex (Fin ell) W =>
        ∑ Q : Fin ell → V,
          fourierCoeff B F Q *
            hCharacter B (fun i => Q i + T i) (fun i => ((x i : W) : V))) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro Q _
          rw [hCharacter_add]
          ring
    _ = ∑ Q : Fin ell → V,
        fourierCoeff B F Q *
          Probability.avg (fun x : HVertex (Fin ell) W =>
            hCharacter B (fun i => Q i + T i) (fun i => ((x i : W) : V))) := by
          rw [Probability.avg_sum_comm]
          apply Finset.sum_congr rfl
          intro Q _
          rw [Probability.avg_mul_left]
    _ = ∑ Q : Fin ell → V, fourierCoeff B F Q * (if good Q then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro Q _
          dsimp [W]
          rw [avg_hCharacter_orthogonalSubmodule_eq_if_forall_zero_or_self hB hA]
          by_cases hQ : good Q
          · have hQ' : ∀ i, Q i + T i = 0 ∨ Q i + T i = A := hQ
            rw [ite_eq_left hQ', ite_eq_left hQ]
          · have hQ' : ¬∀ i, Q i + T i = 0 ∨ Q i + T i = A := hQ
            rw [ite_eq_right hQ', ite_eq_right hQ]
    _ = ∑ Q : {Q : Fin ell → V // good Q}, fourierCoeff B F Q.1 := by
          calc
            (∑ Q : Fin ell → V, fourierCoeff B F Q * (if good Q then 1 else 0))
                = ∑ Q : Fin ell → V, if good Q then fourierCoeff B F Q else 0 := by
                  apply Finset.sum_congr rfl
                  intro Q _
                  by_cases hQ : good Q
                  · simp [hQ]
                  · simp [hQ]
            _ = ∑ Q : {Q : Fin ell → V // good Q}, fourierCoeff B F Q.1 := by
                  rw [← Finset.sum_filter]
                  rw [← Finset.sum_subtype_eq_sum_filter]
                  have hfinset :
                      Finset.subtype good (Finset.univ : Finset (Fin ell → V)) =
                        (Finset.univ : Finset {Q : Fin ell → V // good Q}) := by
                    ext Q
                    simp [good]
                  rw [hfinset]

/--
Toggle-sum form of the first expansion in TR18-006 Lemma 3.4.  The restricted
coefficient is the sum of ambient coefficients over the `2^ell` coordinatewise
choices `Q_i ∈ {T_i, T_i + A}`.
-/
theorem submoduleFourierCoeff_orthogonalSubmodule_eq_toggle_sum
    {ell : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (F : HVertex (Fin ell) V → ℝ) (T : Fin ell → V) :
    submoduleFourierCoeff B (orthogonalSubmodule B A)
        (submoduleTupleRestriction F (orthogonalSubmodule B A)) T =
      ∑ c : Fin ell → F2, fourierCoeff B F (orthogonalToggleFrequency A T c) := by
  classical
  rw [submoduleFourierCoeff_orthogonalSubmodule_eq_sum hB hA F T]
  let e := orthogonalToggleFrequencySubtypeEquiv hA T
  let f :
      {Q : Fin ell → V // ∀ i, Q i + T i = 0 ∨ Q i + T i = A} → ℝ :=
    fun Q => fourierCoeff B F Q.1
  calc
    (∑ Q : {Q : Fin ell → V // ∀ i, Q i + T i = 0 ∨ Q i + T i = A},
        fourierCoeff B F Q.1)
        = ∑ Q, f Q := by
          rfl
    _ = ∑ c : Fin ell → F2, f (e c) := by
          exact (Equiv.sum_comp e f).symm
    _ = ∑ c : Fin ell → F2, fourierCoeff B F (orthogonalToggleFrequency A T c) := by
          rfl

/--
Split the toggle expansion for a zero-tail test tuple into the zero-tail part
and the nonzero-tail part.
-/
theorem toggle_sum_append_zero_eq_tail_split
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ)
    (A : V) (T : Fin r → V) :
    (∑ c : Fin (r + n) → F2,
        fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c)) =
      (∑ a : Fin r → F2,
        fourierCoeff B F
          (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) +
      (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
        fourierCoeff B F
          (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1)) := by
  classical
  let f : (Fin (r + n) → F2) → ℝ := fun c =>
    fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c)
  let tailZero : (Fin (r + n) → F2) → Prop :=
    fun c => ∀ j : Fin n, tailPart r n c j = 0
  have hsplit :
      (∑ c : Fin (r + n) → F2, f c) =
        (∑ c : {c : Fin (r + n) → F2 // tailZero c}, f c.1) +
        (∑ c : {c : Fin (r + n) → F2 // ¬tailZero c}, f c.1) := by
    exact (Fintype.sum_subtype_add_sum_subtype tailZero f).symm
  have hzero :
      (∑ c : {c : Fin (r + n) → F2 // tailZero c}, f c.1) =
        ∑ a : Fin r → F2,
          fourierCoeff B F
            (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0)) := by
    let e := coefficientSplitTailZeroEquiv r n
    calc
      (∑ c : {c : Fin (r + n) → F2 // tailZero c}, f c.1)
          = ∑ a : Fin r → F2, f ((e.symm a).1) := by
            exact (Equiv.sum_comp e.symm
              (fun c : {c : Fin (r + n) → F2 // tailZero c} => f c.1)).symm
      _ = ∑ a : Fin r → F2,
          fourierCoeff B F
            (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            dsimp [e, coefficientSplitTailZeroEquiv, f]
            rw [orthogonalToggleFrequency_append_zero_tail_zero]
            · simp
            · intro j
              simp
  have hnonzero :
      (∑ c : {c : Fin (r + n) → F2 // ¬tailZero c}, f c.1) =
        ∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0}, f c.1 := by
    let e :
        {c : Fin (r + n) → F2 // ¬tailZero c} ≃
          {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0} :=
      { toFun := fun c =>
          ⟨c.1, by
            by_contra h
            apply c.2
            intro j
            by_contra hj
            exact h ⟨j, hj⟩⟩
        invFun := fun c =>
          ⟨c.1, by
            intro hzero
            rcases c.2 with ⟨j, hj⟩
            exact hj (hzero j)⟩
        left_inv := by
          intro c
          apply Subtype.ext
          rfl
        right_inv := by
          intro c
          apply Subtype.ext
          rfl }
    calc
      (∑ c : {c : Fin (r + n) → F2 // ¬tailZero c}, f c.1)
          = ∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
              f ((e.symm c).1) := by
            exact (Equiv.sum_comp e.symm
              (fun c : {c : Fin (r + n) → F2 // ¬tailZero c} => f c.1)).symm
      _ = ∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
          f c.1 := by
            rfl
  calc
    (∑ c : Fin (r + n) → F2,
        fourierCoeff B F (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c))
        = (∑ c : Fin (r + n) → F2, f c) := by
          rfl
    _ = (∑ a : Fin r → F2,
          fourierCoeff B F
            (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) +
        (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
          fourierCoeff B F
            (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1)) := by
          rw [hsplit, hzero, hnonzero]

/--
TR18-006 Lemma 3.4 finite split: after restricting to `W_A`, testing a
zero-tail tuple gives the sum of prefix-only toggles plus the nonzero-tail
toggle contribution.
-/
theorem submoduleFourierCoeff_orthogonalSubmodule_append_zero_eq_tail_split
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (F : HVertex (Fin (r + n)) V → ℝ) (T : Fin r → V) :
    submoduleFourierCoeff B (orthogonalSubmodule B A)
        (submoduleTupleRestriction F (orthogonalSubmodule B A))
        (Fin.append T (fun _ : Fin n => 0)) =
      (∑ a : Fin r → F2,
        fourierCoeff B F
          (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) +
      (∑ c : {c : Fin (r + n) → F2 // ∃ j : Fin n, tailPart r n c j ≠ 0},
        fourierCoeff B F
          (orthogonalToggleFrequency A (Fin.append T (fun _ : Fin n => 0)) c.1)) := by
  rw [submoduleFourierCoeff_orthogonalSubmodule_eq_toggle_sum hB hA]
  exact toggle_sum_append_zero_eq_tail_split B F A T

/--
Collapsed TR18-006 Lemma 3.4 finite identity: for a zero-tail test tuple, the
restricted coefficient is the prefix-toggle sum plus the number of nonzero tail
toggles times one canonical single-tail coefficient.
-/
theorem submoduleFourierCoeff_orthogonalSubmodule_append_zero_eq_prefix_sum_add_count_mul
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (T : Fin r → V) (target : Fin n) :
    submoduleFourierCoeff B (orthogonalSubmodule B A)
        (submoduleTupleRestriction F (orthogonalSubmodule B A))
        (Fin.append T (fun _ : Fin n => 0)) =
      (∑ a : Fin r → F2,
        fourierCoeff B F
          (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) +
      ((2 ^ (r + n) - 2 ^ r : ℕ) : ℝ) *
        fourierCoeff B F (Fin.append T (Pi.single target A)) := by
  rw [submoduleFourierCoeff_orthogonalSubmodule_append_zero_eq_tail_split hB hA F T]
  rw [tail_nonzero_toggle_sum_eq_count_mul_single_tail B hF A T target]

/-- The number `2^(r+n) - 2^r` of toggles with nonzero tail in Lemma 3.4 of TR18-006. -/
def zoomOutTailCount (r n : ℕ) : ℕ :=
  2 ^ (r + n) - 2 ^ r

/--
The sum of the Fourier coefficients of `F` at the zero-tail toggles `(T + a·A, 0)`, over
`a ∈ F₂^r`: the remaining term in Lemma 3.4 of TR18-006.
-/
def zeroTailPrefixToggleFourierSum {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) (A : V) (T : Fin r → V) :
    ℝ :=
  ∑ a : Fin r → F2,
    fourierCoeff B F (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))

/-- The count `2^(r+n) - 2^r` is nonzero when `0 < n`. -/
theorem zoomOutTailCount_ne_zero_of_pos (r n : ℕ) (hn : 0 < n) :
    ((zoomOutTailCount r n : ℕ) : ℝ) ≠ 0 := by
  have hlt : 2 ^ r < 2 ^ (r + n) := by
    rw [pow_add]
    have htail_ge_two : 2 ≤ 2 ^ n := by
      cases n with
      | zero =>
          omega
      | succ m =>
          rw [pow_succ]
          have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega : 0 < 2)
          nlinarith
    have htail : 1 < 2 ^ n := by
      omega
    have hposr : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
    have hmul := Nat.mul_lt_mul_of_pos_left htail hposr
    simpa using hmul
  have hpos : 0 < zoomOutTailCount r n := by
    exact Nat.sub_pos_of_lt hlt
  exact_mod_cast (ne_of_gt hpos)

/--
Lemma 3.4 of TR18-006 solved for the single-tail coefficient: for a basis-invariant `F`, a
nonzero `A` and `0 < n`, the coefficient of `F` at `(T, A·e_target)` equals
`(2^(r+n) - 2^r)⁻¹` times the restricted coefficient at `(T, 0)` minus the zero-tail
prefix-toggle sum.
-/
theorem fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_prefix
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (T : Fin r → V) (target : Fin n) (hn : 0 < n) :
    fourierCoeff B F (Fin.append T (Pi.single target A)) =
      ((zoomOutTailCount r n : ℝ)⁻¹) *
        (submoduleFourierCoeff B (orthogonalSubmodule B A)
            (submoduleTupleRestriction F (orthogonalSubmodule B A))
            (Fin.append T (fun _ : Fin n => 0)) -
          zeroTailPrefixToggleFourierSum B F A T) := by
  let count : ℝ := (zoomOutTailCount r n : ℝ)
  let prefixSum : ℝ := zeroTailPrefixToggleFourierSum B F A T
  let coeff : ℝ := fourierCoeff B F (Fin.append T (Pi.single target A))
  let restricted : ℝ :=
    submoduleFourierCoeff B (orthogonalSubmodule B A)
      (submoduleTupleRestriction F (orthogonalSubmodule B A))
      (Fin.append T (fun _ : Fin n => 0))
  have hcount : count ≠ 0 := zoomOutTailCount_ne_zero_of_pos r n hn
  have hmain : restricted = prefixSum + count * coeff := by
    dsimp [restricted, prefixSum, count, coeff, zeroTailPrefixToggleFourierSum, zoomOutTailCount]
    exact submoduleFourierCoeff_orthogonalSubmodule_append_zero_eq_prefix_sum_add_count_mul
      hB hA hF T target
  change coeff = count⁻¹ * (restricted - prefixSum)
  rw [hmain]
  field_simp [hcount]
  ring

/-- A pivot shear at the first coordinate toggles the tail of `Fin.cons A T` by `A`. -/
theorem dualFrequencyAction_pivotShearEquiv_zero_cons {r : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (a : Fin r → F2) :
    dualFrequencyAction (pivotShearEquiv (0 : Fin (r + 1)) (Fin.cons 0 a)).toLinearMap
        (Fin.cons A T) =
      Fin.cons A (orthogonalToggleFrequency A T a) := by
  rw [dualFrequencyAction_pivotShearEquiv]
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp
  · simp [orthogonalToggleFrequency]

/--
If `(A,T)` is independent, then the tuple obtained by replacing each `T_i` by
`T_i + a_i A` remains independent together with `A`.
-/
theorem linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a : Fin r → F2) :
    LinearIndependent F2 (Fin.cons A (orthogonalToggleFrequency A T a)) := by
  let E := pivotShearEquiv (0 : Fin (r + 1)) (Fin.cons 0 a)
  have hRankAT : frequencyRank (Fin.cons A T) = r + 1 := by
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hAT
    unfold frequencyRank
    rw [Fin.range_cons]
    change Set.finrank F2 (insert A (Set.range T)) = r + 1
    simpa [Fintype.card_fin] using hcard.symm
  have hRank :=
    frequencyRank_dualFrequencyAction_equiv E (Fin.cons A T)
  rw [dualFrequencyAction_pivotShearEquiv_zero_cons A T a, hRankAT] at hRank
  apply linearIndependent_of_frequencyRank_eq_card
  simpa [Fintype.card_fin] using hRank

/--
If `(A,T)` is independent, then every prefix toggle `T_i + a_i A` is an
independent `r`-tuple.
-/
theorem linearIndependent_orthogonalToggleFrequency_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a : Fin r → F2) :
    LinearIndependent F2 (orthogonalToggleFrequency A T a) :=
  (linearIndependent_finCons.mp
    (linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons hAT a)).1

/--
If `(A,T)` is independent, then no prefix-toggle span contains `A`; this is the
geometric content behind the `A ∉ D` condition in TR18-006 Lemma 3.4.
-/
theorem self_notMem_span_orthogonalToggleFrequency_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a : Fin r → F2) :
    A ∉ Submodule.span F2 (Set.range (orthogonalToggleFrequency A T a)) :=
  (linearIndependent_finCons.mp
    (linearIndependent_cons_orthogonalToggleFrequency_of_linearIndependent_cons hAT a)).2

/-- The `r`-dimensional subspace produced by the zero-tail prefix toggle `a`. -/
def prefixToggleSubspace {r : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (a : Fin r → F2) :
    Submodule F2 V :=
  Submodule.span F2 (Set.range (orthogonalToggleFrequency A T a))

/-- Every prefix-toggle subspace lies inside `Span(A,T)`. -/
theorem prefixToggleSubspace_le_span_cons {r : ℕ} {V : Type v}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (a : Fin r → F2) :
    prefixToggleSubspace A T a ≤ Submodule.span F2 (Set.range (Fin.cons A T)) := by
  rw [prefixToggleSubspace, Submodule.span_le]
  rintro v ⟨i, rfl⟩
  have hA : A ∈ Submodule.span F2 (Set.range (Fin.cons A T)) :=
    Submodule.subset_span ⟨0, by simp⟩
  have hTi : T i ∈ Submodule.span F2 (Set.range (Fin.cons A T)) :=
    Submodule.subset_span ⟨i.succ, by simp⟩
  unfold orthogonalToggleFrequency
  exact Submodule.add_mem _ hTi (Submodule.smul_mem _ _ hA)

/-- Under independence of `(A,T)`, each prefix-toggle subspace has dimension `r`. -/
theorem finrank_prefixToggleSubspace_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a : Fin r → F2) :
    Module.finrank F2 (prefixToggleSubspace A T a) = r := by
  have hli := linearIndependent_orthogonalToggleFrequency_of_linearIndependent_cons hAT a
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  change Set.finrank F2 (Set.range (orthogonalToggleFrequency A T a)) = r
  simpa [prefixToggleSubspace, Fintype.card_fin] using hcard.symm

/-- Under independence of `(A,T)`, each prefix-toggle subspace avoids `A`. -/
theorem self_notMem_prefixToggleSubspace_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a : Fin r → F2) :
    A ∉ prefixToggleSubspace A T a :=
  self_notMem_span_orthogonalToggleFrequency_of_linearIndependent_cons hAT a

/--
Different prefix toggle choices give different `r`-subspaces.  This is the injective half of the
count in Lemma 3.4 of TR18-006 of the `2^r` subspaces of `Span(A, T)` avoiding `A`, each of
which is the graph of a linear map `Span(T) → Span(A)`.
-/
theorem prefixToggleSubspace_injective_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    Function.Injective (prefixToggleSubspace A T) := by
  intro a b hab
  funext i
  have hnot : A ∉ prefixToggleSubspace A T b :=
    self_notMem_prefixToggleSubspace_of_linearIndependent_cons hAT b
  have ha_mem :
      orthogonalToggleFrequency A T a i ∈ prefixToggleSubspace A T b := by
    rw [← hab]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hb_mem :
      orthogonalToggleFrequency A T b i ∈ prefixToggleSubspace A T b :=
    Submodule.subset_span (Set.mem_range_self i)
  have hsum_mem :
      orthogonalToggleFrequency A T a i + orthogonalToggleFrequency A T b i ∈
        prefixToggleSubspace A T b :=
    Submodule.add_mem _ ha_mem hb_mem
  have hsum :
      orthogonalToggleFrequency A T a i + orthogonalToggleFrequency A T b i =
        (a i + b i) • A := by
    unfold orthogonalToggleFrequency
    calc
      (T i + a i • A) + (T i + b i • A)
          = (T i + T i) + (a i • A + b i • A) := by
            abel
      _ = a i • A + b i • A := by
            rw [add_self_eq_zero_of_f2 (T i), zero_add]
      _ = (a i + b i) • A := by
            rw [add_smul]
  have hzero : a i + b i = 0 := by
    by_contra hne
    have hone : a i + b i = 1 := by
      rcases f2_eq_zero_or_one (a i + b i) with hzero | hone
      · exact False.elim (hne hzero)
      · exact hone
    apply hnot
    have hA_mem : (a i + b i) • A ∈ prefixToggleSubspace A T b := by
      rw [← hsum]
      exact hsum_mem
    simpa [hone] using hA_mem
  exact (add_eq_zero_iff_eq_of_f2 (a i) (b i)).mp hzero

/-- Equality of prefix-toggle subspaces is exactly equality of toggle vectors. -/
theorem prefixToggleSubspace_eq_iff_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (a b : Fin r → F2) :
    prefixToggleSubspace A T a = prefixToggleSubspace A T b ↔ a = b := by
  constructor
  · intro h
    exact prefixToggleSubspace_injective_of_linearIndependent_cons hAT h
  · intro h
    rw [h]

/--
The family of prefix-toggle subspaces has exactly `2^r` distinct members under
independence of `(A,T)`.
-/
theorem card_prefixToggleSubspace_image_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    ((Finset.univ : Finset (Fin r → F2)).map
      ⟨prefixToggleSubspace A T,
        prefixToggleSubspace_injective_of_linearIndependent_cons hAT⟩).card = 2 ^ r := by
  rw [Finset.card_map]
  exact card_fin_fun_f2 r

/--
Every `r`-subspace of `Span(A,T)` avoiding `A` is one of the prefix-toggle
subspaces.  This is the surjective half of the count of these subspaces behind the
last `2^r` terms in Lemma 3.4 of TR18-006.
-/
theorem exists_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {D : Submodule F2 V}
    (hDle : D ≤ Submodule.span F2 (Set.range (Fin.cons A T)))
    (hDdim : Module.finrank F2 D = r) (hAnot : A ∉ D) :
    ∃ a : Fin r → F2, prefixToggleSubspace A T a = D := by
  let S : Submodule F2 V := Submodule.span F2 (Set.range (Fin.cons A T))
  let P : Submodule F2 V := Submodule.span F2 ({A} : Set V)
  have hAne : A ≠ 0 := hAT.ne_zero 0
  have hP_le : P ≤ S := by
    change Submodule.span F2 ({A} : Set V) ≤ S
    rw [Submodule.span_le]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact Submodule.subset_span ⟨0, by simp⟩
  have hdis : Disjoint D P := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [Submodule.mem_bot]
    have hvD : v ∈ D := hv.1
    have hvP : v ∈ P := hv.2
    change v ∈ Submodule.span F2 ({A} : Set V) at hvP
    rw [Submodule.mem_span_singleton] at hvP
    rcases hvP with ⟨c, hc⟩
    rcases f2_eq_zero_or_one c with hzero | hone
    · rw [hzero, zero_smul] at hc
      exact hc.symm
    · rw [hone, one_smul] at hc
      exfalso
      apply hAnot
      rw [hc]
      exact hvD
  have hSdim : Module.finrank F2 S = r + 1 := by
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hAT
    dsimp [S]
    change Set.finrank F2 (Set.range (Fin.cons A T)) = r + 1
    simpa [Fintype.card_fin] using hcard.symm
  have hPdim : Module.finrank F2 P = 1 := by
    dsimp [P]
    exact finrank_span_singleton hAne
  have hsup_dim : Module.finrank F2 ↥(D ⊔ P) = r + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq D P
    have hinf : D ⊓ P = ⊥ := hdis.eq_bot
    rw [hinf] at h
    have hsum : Module.finrank F2 ↥(D ⊔ P) + 0 = r + 1 := by
      simpa [hDdim, hPdim] using h
    omega
  have hsup_eq : D ⊔ P = S := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hDle hP_le
    · rw [hsup_dim, hSdim]
  have hcoords : ∀ i : Fin r, ∃ c : F2, T i + c • A ∈ D := by
    intro i
    have hTi_sup : T i ∈ D ⊔ P := by
      rw [hsup_eq]
      change T i ∈ Submodule.span F2 (Set.range (Fin.cons A T))
      exact Submodule.subset_span ⟨i.succ, by simp⟩
    rw [Submodule.mem_sup] at hTi_sup
    rcases hTi_sup with ⟨d, hd, p, hp, hdp⟩
    change p ∈ Submodule.span F2 ({A} : Set V) at hp
    rw [Submodule.mem_span_singleton] at hp
    rcases hp with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hd_eq : d = T i + c • A := by
      have hdp' : d + c • A = T i := by
        rw [hc]
        exact hdp
      calc
        d = c • A + T i := (add_eq_iff_eq_add_of_f2 d (c • A) (T i)).mp hdp'
        _ = T i + c • A := by abel
    rw [← hd_eq]
    exact hd
  choose a ha using hcoords
  refine ⟨a, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [prefixToggleSubspace, Submodule.span_le]
    rintro v ⟨i, rfl⟩
    exact ha i
  · rw [finrank_prefixToggleSubspace_of_linearIndependent_cons hAT a, hDdim]

/-- The prefix-toggle representative of an avoiding `r`-subspace is unique. -/
theorem existsUnique_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {D : Submodule F2 V}
    (hDle : D ≤ Submodule.span F2 (Set.range (Fin.cons A T)))
    (hDdim : Module.finrank F2 D = r) (hAnot : A ∉ D) :
    ∃! a : Fin r → F2, prefixToggleSubspace A T a = D := by
  rcases exists_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
      hAT hDle hDdim hAnot with ⟨a, ha⟩
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply prefixToggleSubspace_injective_of_linearIndependent_cons hAT
  rw [hb, ha]

/--
Prefix toggles are equivalent to the `r`-dimensional subspaces of `Span(A,T)`
that avoid `A`.
-/
def prefixToggleAvoidingSubspaceEquiv
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    (Fin r → F2) ≃
      {D : Submodule F2 V //
        D ≤ Submodule.span F2 (Set.range (Fin.cons A T)) ∧
          Module.finrank F2 D = r ∧ A ∉ D} where
  toFun a :=
    ⟨prefixToggleSubspace A T a,
      prefixToggleSubspace_le_span_cons A T a,
      finrank_prefixToggleSubspace_of_linearIndependent_cons hAT a,
      self_notMem_prefixToggleSubspace_of_linearIndependent_cons hAT a⟩
  invFun D :=
    Classical.choose
      (existsUnique_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
        hAT D.2.1 D.2.2.1 D.2.2.2)
  left_inv a := by
    let D :
        {D : Submodule F2 V //
          D ≤ Submodule.span F2 (Set.range (Fin.cons A T)) ∧
            Module.finrank F2 D = r ∧ A ∉ D} :=
      ⟨prefixToggleSubspace A T a,
        prefixToggleSubspace_le_span_cons A T a,
        finrank_prefixToggleSubspace_of_linearIndependent_cons hAT a,
        self_notMem_prefixToggleSubspace_of_linearIndependent_cons hAT a⟩
    let hex :=
      existsUnique_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
        hAT D.2.1 D.2.2.1 D.2.2.2
    have huniq := (Classical.choose_spec hex).2
    exact (huniq a rfl).symm
  right_inv D := by
    let hex :=
      existsUnique_prefixToggleSubspace_eq_of_le_span_cons_finrank_notMem
        hAT D.2.1 D.2.2.1 D.2.2.2
    have hchosen := (Classical.choose_spec hex).1
    apply Subtype.ext
    exact hchosen

/--
The subspaces `D ≤ Span(A, T)` of dimension `r` with `A ∉ D`, over which the last sum of
Lemma 3.4 of TR18-006 ranges.
-/
def prefixAvoidingSubspace {r : ℕ} {V : Type v} [AddCommGroup V] [Module F2 V]
    (A : V) (T : Fin r → V) :=
  {D : Submodule F2 V //
    D ≤ Submodule.span F2 (Set.range (Fin.cons A T)) ∧
      Module.finrank F2 D = r ∧ A ∉ D}

instance fintypePrefixAvoidingSubspace {r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) :
    Fintype (prefixAvoidingSubspace A T) := by
  classical
  unfold prefixAvoidingSubspace
  infer_instance

/--
If `(A, T)` is independent, there are exactly `2^r` subspaces of dimension `r` of `Span(A, T)`
avoiding `A`. This is the count used in the final line of Lemma 3.4 of TR18-006.
-/
theorem card_prefixAvoidingSubspace_of_linearIndependent_cons
    {r : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    Fintype.card (prefixAvoidingSubspace A T) = 2 ^ r := by
  rw [← card_fin_fun_f2 r]
  exact Fintype.card_congr (prefixToggleAvoidingSubspaceEquiv hAT).symm

/--
The zero-tail Fourier coefficient associated to an avoiding subspace, using the
unique prefix-toggle representative supplied by `prefixToggleAvoidingSubspaceEquiv`.
-/
def prefixAvoidingSubspaceFourierCoeff
    {r n : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) (A : V) (T : Fin r → V)
    (hAT : LinearIndependent F2 (Fin.cons A T)) (D : prefixAvoidingSubspace A T) :
    ℝ :=
  fourierCoeff B F
    (Fin.append
      (orthogonalToggleFrequency A T ((prefixToggleAvoidingSubspaceEquiv hAT).symm D))
      (fun _ : Fin n => 0))

/-- The prefix-toggle representative chosen for an avoiding subspace spans that subspace. -/
theorem prefixToggleSubspace_symm_prefixToggleAvoidingSubspaceEquiv
    {r : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (D : prefixAvoidingSubspace A T) :
    prefixToggleSubspace A T ((prefixToggleAvoidingSubspaceEquiv hAT).symm D) = D.1 := by
  exact congrArg Subtype.val ((prefixToggleAvoidingSubspaceEquiv hAT).apply_symm_apply D)

/--
The full zero-tail frequency tuple selected for an avoiding subspace has exactly
that subspace as its span.
-/
theorem span_prefixAvoidingSubspaceFourierCoeff_frequency_eq
    {r n : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (D : prefixAvoidingSubspace A T) :
    Submodule.span F2
        (Set.range (Fin.append
          (orthogonalToggleFrequency A T ((prefixToggleAvoidingSubspaceEquiv hAT).symm D))
          (fun _ : Fin n => 0))) =
      D.1 := by
  let a := (prefixToggleAvoidingSubspaceEquiv hAT).symm D
  have happend :
      Submodule.span F2
          (Set.range (Fin.append (orthogonalToggleFrequency A T a) (fun _ : Fin n => 0))) =
        prefixToggleSubspace A T a := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun _ => ?_) j
      · simpa [prefixToggleSubspace] using
          (Submodule.subset_span (Set.mem_range_self i) :
            orthogonalToggleFrequency A T a i ∈
              Submodule.span F2 (Set.range (orthogonalToggleFrequency A T a)))
      · simp [prefixToggleSubspace]
    · rw [prefixToggleSubspace, Submodule.span_le]
      rintro v ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd n i, by simp⟩
  rw [happend]
  exact prefixToggleSubspace_symm_prefixToggleAvoidingSubspaceEquiv hAT D

/--
The coefficient indexed by an avoiding subspace is independent of the particular
frequency tuple used to represent that subspace.
-/
theorem prefixAvoidingSubspaceFourierCoeff_eq_of_span_eq
    {r n : ℕ} {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (D : prefixAvoidingSubspace A T) {S : Fin (r + n) → V}
    (hSspan : Submodule.span F2 (Set.range S) = D.1) :
    prefixAvoidingSubspaceFourierCoeff B F A T hAT D = fourierCoeff B F S := by
  unfold prefixAvoidingSubspaceFourierCoeff
  apply fourierCoeff_eq_of_span_eq B hF
  rw [span_prefixAvoidingSubspaceFourierCoeff_frequency_eq hAT D]
  rw [hSspan]

/-- The full zero-tail frequency tuple selected for an avoiding subspace has rank `r`. -/
theorem frequencyRank_prefixAvoidingSubspaceFourierCoeff_frequency
    {r n : ℕ} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    (D : prefixAvoidingSubspace A T) :
    frequencyRank
        (Fin.append
          (orthogonalToggleFrequency A T ((prefixToggleAvoidingSubspaceEquiv hAT).symm D))
          (fun _ : Fin n => 0)) =
      r := by
  unfold frequencyRank
  rw [span_prefixAvoidingSubspaceFourierCoeff_frequency_eq hAT D]
  exact D.2.2.1

/--
Subspace-indexed form of the zero-tail prefix-toggle sum in Lemma 3.4 of TR18-006: via
`prefixToggleAvoidingSubspaceEquiv`, the sum over toggle vectors `a ∈ F₂^r` is the sum over the
`r`-subspaces of `Span(A, T)` that avoid `A`.
-/
theorem zeroTailPrefixToggleFourierSum_eq_prefixAvoidingSubspace_sum
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    zeroTailPrefixToggleFourierSum B F A T =
      ∑ D : prefixAvoidingSubspace A T,
        prefixAvoidingSubspaceFourierCoeff B F A T hAT D := by
  classical
  let e := prefixToggleAvoidingSubspaceEquiv hAT
  let f : prefixAvoidingSubspace A T → ℝ :=
    prefixAvoidingSubspaceFourierCoeff B F A T hAT
  calc
    zeroTailPrefixToggleFourierSum B F A T = ∑ a : Fin r → F2, f (e a) := by
      unfold zeroTailPrefixToggleFourierSum
      apply Finset.sum_congr rfl
      intro a _
      dsimp [f, e, prefixAvoidingSubspaceFourierCoeff]
      rw [Equiv.symm_apply_apply]
    _ = ∑ D : prefixAvoidingSubspace A T, f D := by
      exact Equiv.sum_comp e f

/--
Lemma 3.4 of TR18-006 in subspace-indexed form: for independent `(A, T)`, basis-invariant `F`
and `0 < n`, the coefficient of `F` at `(T, A·e_target)` equals `(2^(r+n) - 2^r)⁻¹` times the
restricted coefficient at `(T, 0)` minus the sum, over the `r`-subspaces `D` of `Span(A, T)`
avoiding `A`, of the coefficient indexed by `D`.
-/
theorem fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_avoidingSubspace_sum
    {r n : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    fourierCoeff B F (Fin.append T (Pi.single target A)) =
      ((zoomOutTailCount r n : ℝ)⁻¹) *
        (submoduleFourierCoeff B (orthogonalSubmodule B A)
            (submoduleTupleRestriction F (orthogonalSubmodule B A))
            (Fin.append T (fun _ : Fin n => 0)) -
          ∑ D : prefixAvoidingSubspace A T,
            prefixAvoidingSubspaceFourierCoeff B F A T hAT D) := by
  have hA : A ≠ 0 := by
    simpa using hAT.ne_zero 0
  rw [fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_prefix
    hB hA hF T target hn]
  rw [zeroTailPrefixToggleFourierSum_eq_prefixAvoidingSubspace_sum B F hAT]

end Grassmann.Pseudorandom
