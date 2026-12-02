import Mathlib.LinearAlgebra.Dual.Lemmas
import Grassmann.Pseudorandom.Zoom.OutFourier

/-!
# Representing ambient restricted characters as submodule characters

For a submodule `W ≤ V`, an ambient frequency `T : V` restricts to a linear
functional on `W`.  After choosing an arbitrary self-dual pairing on `W`, this
functional has a unique representative frequency in `W`.  This file builds that
representative and proves that ambient-tested submodule Fourier coefficients are
ordinary Fourier coefficients for the chosen submodule pairing.

For the hyperplane `W_A` orthogonal to a nonzero `A`, two ambient frequencies restrict to the
same frequency exactly when they differ by `0` or `A`, so each restricted tuple has `2^|ι|`
ambient representatives (`card_submoduleFrequencyTuple_orthogonalSubmodule_fiber`), and a tuple
`T` with `A, T` linearly independent restricts to a linearly independent tuple on `W_A`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- A noncanonical linear equivalence from a finite `F₂` vector space to its dual. -/
noncomputable def selfDualEquiv (E : Type u)
    [Fintype E] [AddCommGroup E] [Module F2 E] :
    E ≃ₗ[F2] Module.Dual F2 E := by
  classical
  haveI : Module.Finite F2 E :=
    (Module.finite_iff_finite (R := F2) (M := E)).mpr inferInstance
  exact LinearEquiv.ofFinrankEq E (Module.Dual F2 E) (by
    rw [Subspace.dual_finrank_eq])

/-- A noncanonical orthogonal pairing on any finite `F₂` vector space. -/
noncomputable def selfDualPairing (E : Type u)
    [Fintype E] [AddCommGroup E] [Module F2 E] : Pairing E :=
  (selfDualEquiv E : E →ₗ[F2] Module.Dual F2 E)

/-- The chosen self-dual pairing is orthogonal in the Fourier sense. -/
theorem selfDualPairing_orthogonal (E : Type u)
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module F2 E] :
    PairingOrthogonal (selfDualPairing E) := by
  classical
  intro r
  unfold walsh
  by_cases hr : r = 0
  · rw [ite_eq_left hr]
    subst r
    exact avg_f2Sign_linearMap_eq_one_of_eq_zero (by
      ext x
      simp [selfDualPairing])
  · rw [ite_eq_right hr]
    have hnonzero : selfDualPairing E r ≠ 0 := by
      intro h
      apply hr
      apply (selfDualEquiv E).injective
      simpa [selfDualPairing] using h
    exact avg_f2Sign_linearMap_eq_zero_of_ne_zero hnonzero

/--
The linear map sending an ambient frequency to its restricted functional on a
submodule.
-/
noncomputable def ambientToSubmoduleDual {V : Type v}
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (W : Submodule F2 V) :
    V →ₗ[F2] Module.Dual F2 W where
  toFun T := (B T).comp W.subtype
  map_add' S T := by
    ext x
    simp
  map_smul' a T := by
    ext x
    simp

/--
The representative in `W` of the ambient frequency's restricted character,
with respect to the chosen self-dual pairing on `W`.
-/
noncomputable def submoduleFrequencyMap {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W] : V →ₗ[F2] W :=
  (selfDualEquiv W).symm.toLinearMap.comp (ambientToSubmoduleDual B W)

/--
The representative frequency vanishes exactly when the ambient character
restricts trivially to the submodule.
-/
theorem submoduleFrequencyMap_eq_zero_iff {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W] (T : V) :
    submoduleFrequencyMap B W T = 0 ↔ (B T).comp W.subtype = 0 := by
  change (selfDualEquiv W).symm ((ambientToSubmoduleDual B W) T) = 0 ↔
    (ambientToSubmoduleDual B W) T = 0
  constructor
  · intro h
    have happly := congrArg (selfDualEquiv W) h
    simp at happly
    exact happly
  · intro h
    rw [h]
    simp

/-- The representative frequency has the same character as the ambient frequency on `W`. -/
theorem selfDualPairing_submoduleFrequencyMap_apply {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W] (T : V) (x : W) :
    selfDualPairing W (submoduleFrequencyMap B W T) x = B T ((x : W) : V) := by
  change
    selfDualEquiv W ((selfDualEquiv W).symm ((ambientToSubmoduleDual B W) T)) x =
      B T ((x : W) : V)
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Coordinatewise submodule-frequency representatives for an ambient frequency tuple. -/
noncomputable def submoduleFrequencyTuple {ι : Type u} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W] (T : ι → V) : ι → W :=
  fun i => submoduleFrequencyMap B W (T i)

/-- Submodule frequency representatives commute with `Fin.append`. -/
theorem submoduleFrequencyTuple_append {r n : ℕ} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W]
    (T : Fin r → V) (U : Fin n → V) :
    submoduleFrequencyTuple B W (Fin.append T U) =
      Fin.append (submoduleFrequencyTuple B W T) (submoduleFrequencyTuple B W U) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [submoduleFrequencyTuple]
  · simp [submoduleFrequencyTuple]

/-- Appending an ambient zero tail becomes appending a zero tail after restriction. -/
theorem submoduleFrequencyTuple_append_zero {r n : ℕ} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W] (T : Fin r → V) :
    submoduleFrequencyTuple B W (Fin.append T (fun _ : Fin n => 0)) =
      Fin.append (submoduleFrequencyTuple B W T) (fun _ : Fin n => 0) := by
  rw [submoduleFrequencyTuple_append]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp [submoduleFrequencyTuple]

/-- Restricting ambient frequencies commutes with finite `F₂`-linear combinations. -/
theorem submoduleFrequencyMap_frequencyCombination {ι : Type u} {V : Type v}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W]
    (T : ι → V) (c : ι → F2) :
    submoduleFrequencyMap B W (frequencyCombination T c) =
      frequencyCombination (submoduleFrequencyTuple B W T) c := by
  classical
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  simp [submoduleFrequencyTuple, map_sum, map_smul]

/-- The distinguished frequency `A` restricts trivially to its orthogonal hyperplane. -/
theorem submoduleFrequencyMap_orthogonalSubmodule_self_eq_zero {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) :
    submoduleFrequencyMap B (orthogonalSubmodule B A) A = 0 := by
  apply (submoduleFrequencyMap_eq_zero_iff B (orthogonalSubmodule B A) A).mpr
  ext x
  exact x.2

/--
The annihilator of the orthogonal hyperplane `W_A` is exactly `{0,A}`.
Equivalently, an ambient frequency has trivial restricted representative on
`W_A` iff it is `0` or `A`.
-/
theorem submoduleFrequencyMap_orthogonalSubmodule_eq_zero_iff {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A R : V} (hA : A ≠ 0) :
    submoduleFrequencyMap B (orthogonalSubmodule B A) R = 0 ↔ R = 0 ∨ R = A := by
  let W : Submodule F2 V := orthogonalSubmodule B A
  constructor
  · intro hzero
    have hrestrict : (B R).comp W.subtype = 0 :=
      (submoduleFrequencyMap_eq_zero_iff B W R).mp hzero
    have hker : LinearMap.ker (B A) ≤ LinearMap.ker (B R) := by
      intro x hx
      change B R x = 0
      let hxW : W := ⟨x, hx⟩
      have hval : ((B R).comp W.subtype) hxW = 0 := by
        rw [hrestrict]
        rfl
      simpa [hxW] using hval
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le
        (pairing_apply_ne_zero_of_ne_zero hB hA) hker with hR0 | hRA
    · left
      exact (pairing_apply_eq_zero_iff hB R).mp hR0
    · right
      exact pairing_apply_injective hB hRA
  · intro hR
    rcases hR with hR0 | hRA
    · rw [hR0]
      simp
    · rw [hRA]
      exact submoduleFrequencyMap_orthogonalSubmodule_self_eq_zero B A

/--
Two ambient frequencies have the same restricted representative on `W_A`
exactly when they differ by `0` or by `A`.
-/
theorem submoduleFrequencyMap_orthogonalSubmodule_eq_iff {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (R S : V) :
    submoduleFrequencyMap B (orthogonalSubmodule B A) R =
        submoduleFrequencyMap B (orthogonalSubmodule B A) S ↔
      R = S ∨ R = S + A := by
  constructor
  · intro h
    have hzero :
        submoduleFrequencyMap B (orthogonalSubmodule B A) (R + S) = 0 := by
      rw [map_add, h]
      exact add_self_eq_zero_of_f2 _
    rcases (submoduleFrequencyMap_orthogonalSubmodule_eq_zero_iff
        hB hA (R := R + S)).mp hzero with hRS0 | hRSA
    · left
      exact (add_eq_zero_iff_eq_of_f2 R S).mp hRS0
    · right
      exact (add_eq_iff_eq_add_of_f2 R S A).mp hRSA
  · intro h
    rcases h with h | h
    · rw [h]
    · rw [h, map_add, submoduleFrequencyMap_orthogonalSubmodule_self_eq_zero, add_zero]

/-- Coordinatewise toggling by `A` does not change restricted representatives on `W_A`. -/
theorem submoduleFrequencyTuple_orthogonalToggleFrequency {ι : Type u} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) (T : ι → V) (c : ι → F2) :
    submoduleFrequencyTuple B (orthogonalSubmodule B A)
        (orthogonalToggleFrequency A T c) =
      submoduleFrequencyTuple B (orthogonalSubmodule B A) T := by
  ext i
  dsimp [submoduleFrequencyTuple, orthogonalToggleFrequency]
  rw [map_add, map_smul, submoduleFrequencyMap_orthogonalSubmodule_self_eq_zero]
  simp

/--
Tuple-level equality criterion for restricted representatives on `W_A`.
This is the pointwise version of the `{0,A}` annihilator.
-/
theorem submoduleFrequencyTuple_orthogonalSubmodule_eq_iff_pointwise
    {ι : Type u} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (T U : ι → V) :
    submoduleFrequencyTuple B (orthogonalSubmodule B A) T =
        submoduleFrequencyTuple B (orthogonalSubmodule B A) U ↔
      ∀ i, T i = U i ∨ T i = U i + A := by
  constructor
  · intro h i
    exact (submoduleFrequencyMap_orthogonalSubmodule_eq_iff
      hB hA (T i) (U i)).mp (congr_fun h i)
  · intro h
    ext i
    exact congrArg Subtype.val
      ((submoduleFrequencyMap_orthogonalSubmodule_eq_iff hB hA (T i) (U i)).mpr (h i))

/-- The fiber type over the restricted-frequency tuple represented by `T`. -/
def submoduleFrequencyTupleFiber {ι : Type u} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) (T : ι → V) :=
  {U : ι → V //
    submoduleFrequencyTuple B (orthogonalSubmodule B A) U =
      submoduleFrequencyTuple B (orthogonalSubmodule B A) T}

/--
The fiber of the restricted-frequency tuple map over the restricted tuple of
`T` is exactly the coordinatewise toggle cube `T_i` or `T_i + A`.
-/
noncomputable def submoduleFrequencyTupleToggleFiberEquiv
    {ι : Type u} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (T : ι → V) :
    (ι → F2) ≃ submoduleFrequencyTupleFiber B A T where
  toFun c :=
    ⟨orthogonalToggleFrequency A T c,
      submoduleFrequencyTuple_orthogonalToggleFrequency B A T c⟩
  invFun U := fun i => if U.1 i = T i + A then 1 else 0
  left_inv c := by
    ext i
    change (if orthogonalToggleFrequency A T c i = T i + A then 1 else 0) = c i
    unfold orthogonalToggleFrequency
    rcases f2_eq_zero_or_one (c i) with hzero | hone
    · rw [hzero]
      simp [hA]
    · rw [hone]
      simp
  right_inv U := by
    apply Subtype.ext
    funext i
    have hi := (submoduleFrequencyTuple_orthogonalSubmodule_eq_iff_pointwise
      hB hA U.1 T).mp U.2 i
    change T i + (if U.1 i = T i + A then 1 else 0) • A = U.1 i
    rcases hi with hsame | htoggle
    · have hnot : ¬U.1 i = T i + A := by
        intro hplus
        have hcancel : T i + A = T i + 0 := by
          rw [add_zero]
          exact hplus.symm.trans hsame
        exact hA (add_left_cancel hcancel)
      rw [ite_eq_right hnot]
      simp [hsame]
    · rw [ite_eq_left htoggle]
      simp [htoggle]

/-- Explicit finite structure on the restricted-frequency fiber, transported from `F₂^ι`. -/
@[reducible]
noncomputable def submoduleFrequencyTupleFiberFintype
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (T : ι → V) : Fintype (submoduleFrequencyTupleFiber B A T) :=
  Fintype.ofEquiv (ι → F2) (submoduleFrequencyTupleToggleFiberEquiv hB hA T)

/-- The restriction map has exactly `2^|ι|` ambient representatives over each tuple. -/
theorem card_submoduleFrequencyTuple_orthogonalSubmodule_fiber
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    (T : ι → V) :
    @Fintype.card (submoduleFrequencyTupleFiber B A T)
      (submoduleFrequencyTupleFiberFintype hB hA T) =
      2 ^ Fintype.card ι := by
  classical
  have hfiber :
      @Fintype.card (submoduleFrequencyTupleFiber B A T)
          (submoduleFrequencyTupleFiberFintype hB hA T) =
        Fintype.card (ι → F2) :=
    by
      change @Fintype.card (submoduleFrequencyTupleFiber B A T)
          (Fintype.ofEquiv (ι → F2)
            (submoduleFrequencyTupleToggleFiberEquiv hB hA T)) =
        Fintype.card (ι → F2)
      exact Fintype.ofEquiv_card (submoduleFrequencyTupleToggleFiberEquiv hB hA T)
  rw [hfiber, Fintype.card_fun]
  have hF2 : Fintype.card F2 = 2 := by
    decide
  simp [hF2]

/-- Tuple characters agree after replacing ambient frequencies by submodule representatives. -/
theorem hCharacter_selfDualPairing_submoduleFrequencyTuple {ι : Type u} {V : Type v}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W]
    (T : ι → V) (x : HVertex ι W) :
    hCharacter (selfDualPairing W) (submoduleFrequencyTuple B W T) x =
      hCharacter B T (fun i => ((x i : W) : V)) := by
  classical
  unfold hCharacter
  apply Finset.prod_congr rfl
  intro i _
  unfold walsh
  dsimp [submoduleFrequencyTuple]
  rw [selfDualPairing_submoduleFrequencyMap_apply]

/--
Ambient-tested submodule Fourier coefficients are ordinary Fourier coefficients
for the chosen self-dual pairing on the submodule.
-/
theorem submoduleFourierCoeff_eq_fourierCoeff_selfDualPairing
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (W : Submodule F2 V) [Fintype W]
    (G : HVertex ι W → ℝ) (T : ι → V) :
    submoduleFourierCoeff B W G T =
      fourierCoeff (selfDualPairing W) G (submoduleFrequencyTuple B W T) := by
  classical
  unfold submoduleFourierCoeff fourierCoeff
  apply Probability.avg_eq_of_const
  intro x
  rw [hCharacter_selfDualPairing_submoduleFrequencyTuple]

/--
If `(A,T)` is linearly independent in the ambient frequency space, then the
restricted `T`-frequencies remain linearly independent on the hyperplane
orthogonal to `A`.
-/
theorem linearIndependent_submoduleFrequencyTuple_orthogonalSubmodule_of_linearIndependent_cons
    {r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T)) :
    LinearIndependent F2
      (submoduleFrequencyTuple B (orthogonalSubmodule B A) T) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let S : V := frequencyCombination T c
  have hcomb :
      frequencyCombination (submoduleFrequencyTuple B W T) c = 0 := by
    simpa [frequencyCombination, Fintype.linearCombination_apply] using hc
  have hmap : submoduleFrequencyMap B W S = 0 := by
    dsimp [S]
    rw [submoduleFrequencyMap_frequencyCombination]
    exact hcomb
  have hA : A ≠ 0 := by
    intro hzero
    exact hAT.ne_zero 0 (by simp [hzero])
  rcases (submoduleFrequencyMap_orthogonalSubmodule_eq_zero_iff hB hA (R := S)).mp
      hmap with hSzero | hSeq
  · have hT : LinearIndependent F2 T := (linearIndependent_finCons.mp hAT).1
    apply Fintype.linearIndependent_iff.mp hT
    have hcombZero : frequencyCombination T c = 0 := by
      dsimp [S] at hSzero
      exact hSzero
    simpa [frequencyCombination, Fintype.linearCombination_apply] using hcombZero
  · have hnot : A ∉ Submodule.span F2 (Set.range T) :=
      (linearIndependent_finCons.mp hAT).2
    have hmem : A ∈ Submodule.span F2 (Set.range T) := by
      rw [← range_frequencyCombination T]
      refine ⟨c, ?_⟩
      dsimp [S] at hSeq
      exact hSeq
    exact False.elim (hnot hmem)

end Grassmann.Pseudorandom
