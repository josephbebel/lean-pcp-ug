import Grassmann.EKL.Laplacian.HyperplaneCount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The hyperplane averaging operator `𝓔_v`

For `v ≠ 0` in `V`, the operator `𝓔_v` of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL) averages the quotient averaging operator `𝓔_{V'}`
(`quotientAverage`) over the codimension-one subspaces `V'` not containing `v`. This file proves its
Fourier formula, Lemma 3.24 of EKL: `𝓔_v f = ∑_{X : v ∉ range X} q^{-rank X} f̂(X) u_X`
(`hyperplaneAverage_eq_fourier_sum_filtered`). The hyperplanes are parametrized by the functionals
`φ` with `φ v = 1` (`normalizedHyperplaneAverage`). -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] [Finite W]

local instance dualFinite : Finite (Module.Dual K V) :=
  Finite.of_injective (fun φ : Module.Dual K V => (φ : V → K)) DFunLike.coe_injective

local instance dualFintype : Fintype (Module.Dual K V) := Fintype.ofFinite _

local instance submoduleFintype (S : Submodule K V) : Fintype S := Fintype.ofFinite _

local instance lapFullMapFinite : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective

local instance lapFullMapFintype : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- `𝓔_v f`, written as the average of `𝓔_{ker φ} f` over the functionals `φ` with `φ v = 1`;
the map `φ ↦ ker φ` is a bijection onto the hyperplanes not containing `v`. -/
def normalizedHyperplaneAverage {v : V} (f : (V →ₗ[K] W) → ℂ)
    (A : V →ₗ[K] W) : ℂ :=
  (∑ φ : {φ : Module.Dual K V // φ v = 1},
      quotientAverage (LinearMap.ker φ.1) f A) /
    (Nat.card {φ : Module.Dual K V // φ v = 1} : ℂ)

lemma functionalKernel_codim_one {v : V}
    (φ : {φ : Module.Dual K V // φ v = 1}) :
    Module.finrank K (LinearMap.ker φ.1) + 1 = Module.finrank K V ∧
      v ∉ LinearMap.ker φ.1 := by
  constructor
  · exact Module.Dual.finrank_ker_add_one_of_ne_zero (by
      intro hφ
      have h := congrArg (fun g : Module.Dual K V => g v) hφ
      simp [φ.property] at h)
  · intro hv
    change φ.1 v = 0 at hv
    rw [φ.property] at hv
    exact one_ne_zero hv

lemma functionalKernel_injective {v : V} :
    Function.Injective (fun φ : {φ : Module.Dual K V // φ v = 1} => LinearMap.ker φ.1) := by
  intro φ ψ h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hk : LinearMap.ker φ.1 = LinearMap.ker ψ.1 := h
  have hx : x - φ.1 x • v ∈ LinearMap.ker φ.1 := by
    change φ.1 (x - φ.1 x • v) = 0
    simp [map_sub, map_smul, φ.property]
  have hx' : x - φ.1 x • v ∈ LinearMap.ker ψ.1 := hk ▸ hx
  have hzero : ψ.1 x - φ.1 x = 0 := by
    change ψ.1 (x - φ.1 x • v) = 0 at hx'
    simpa [map_sub, map_smul, ψ.property] using hx'
  exact sub_eq_zero.mp hzero |>.symm

lemma normalizedFunctional_kernel_surjective {v : V} :
    let k : {φ : Module.Dual K V // φ v = 1} →
        {P : Submodule K V //
          Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P} :=
      fun φ => ⟨LinearMap.ker φ.1, functionalKernel_codim_one φ⟩
    Function.Surjective k := by
  dsimp
  intro P
  obtain ⟨f, hf, hmap⟩ :=
    P.1.exists_dual_map_eq_bot_of_notMem P.2.2 inferInstance
  have hPle : P.1 ≤ LinearMap.ker f := by
    intro x hx
    have hmem : f x ∈ P.1.map f := ⟨x, hx, rfl⟩
    rw [hmap] at hmem
    exact hmem
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hf
    rw [hf0]
    rfl
  have hkerdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
  have hPdim := P.2.1
  have hdim : Module.finrank K (LinearMap.ker f) = Module.finrank K P.1 := by
    omega
  have hker : LinearMap.ker f = P.1 :=
    (Submodule.eq_of_le_of_finrank_eq hPle hdim.symm).symm
  let φ : Module.Dual K V := (f v)⁻¹ • f
  have hφv : φ v = 1 := by
    simp [φ, hf]
  have hφker : LinearMap.ker φ = LinearMap.ker f := by
    apply le_antisymm
    · intro x hx
      change (f v)⁻¹ * f x = 0 at hx
      have hne : (f v)⁻¹ ≠ 0 := inv_ne_zero hf
      exact (mul_eq_zero.mp hx).resolve_left hne
    · intro x hx
      change f x = 0 at hx
      simp [φ, hx]
  exact ⟨⟨φ, hφv⟩, Subtype.ext (hφker.trans hker)⟩

local instance hyperplaneFinite (v : V) : Finite {P : Submodule K V //
    Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P} :=
  Finite.of_injective (fun P => P.1) Subtype.val_injective

local instance hyperplaneFintype (v : V) : Fintype {P : Submodule K V //
    Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P} := Fintype.ofFinite _

/-- The operator `𝓔_v` of EKL §3: the average of `quotientAverage P f` over the codimension-one
subspaces `P` of `V` with `v ∉ P`. -/
def hyperplaneAverage {v : V} (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) : ℂ :=
  (∑ P : {P : Submodule K V //
      Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P},
      quotientAverage P.1 f A) /
    (Nat.card {P : Submodule K V //
      Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P} : ℂ)

theorem hyperplaneAverage_eq_normalizedHyperplaneAverage
    {v : V} (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    hyperplaneAverage (v := v) f A = normalizedHyperplaneAverage (v := v) f A := by
  let S := {φ : Module.Dual K V // φ v = 1}
  let T := {P : Submodule K V //
    Module.finrank K P + 1 = Module.finrank K V ∧ v ∉ P}
  let k : S → T := fun φ => ⟨LinearMap.ker φ.1, functionalKernel_codim_one φ⟩
  let e : S ≃ T := Equiv.ofBijective k ⟨
    (show Function.Injective k from by
      intro φ ψ h
      apply functionalKernel_injective (K := K) (V := V)
      exact congrArg Subtype.val h),
    (show Function.Surjective k from by
      dsimp [k]
      exact normalizedFunctional_kernel_surjective (K := K) (V := V))⟩
  unfold hyperplaneAverage normalizedHyperplaneAverage
  rw [← Nat.card_congr e]
  rw [← e.sum_comp]
  rfl

lemma range_le_ker_iff {X : W →ₗ[K] V} (φ : Module.Dual K V) :
    LinearMap.range X ≤ LinearMap.ker φ ↔ ∀ u : LinearMap.range X, φ u = 0 := by
  constructor
  · intro h u
    exact h u.property
  · intro h y hy
    obtain ⟨w, rfl⟩ := hy
    exact h ⟨X w, ⟨w, rfl⟩⟩

/-- The fraction of functionals `φ` with `φ v = 1` that vanish on `range X` is `q^{-rank X}` if
`v ∉ range X`, and `0` otherwise. -/
lemma normalizedMultiplier {v : V} (hv : v ≠ 0) (X : W →ₗ[K] V) :
    (∑ φ : {φ : Module.Dual K V // φ v = 1},
        if LinearMap.range X ≤ LinearMap.ker φ.1 then (1 : ℂ) else 0) /
        (Nat.card {φ : Module.Dual K V // φ v = 1} : ℂ) =
      if v ∉ LinearMap.range X then
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹
      else 0 := by
  classical
  let S := {φ : Module.Dual K V // φ v = 1}
  have hS : Nonempty S := by
    obtain ⟨φ, hφ⟩ := evalAtNat_surjective (K := K) (V := V) hv 1
    exact ⟨⟨φ, hφ⟩⟩
  have hS0 : (Nat.card S : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := S)))
  by_cases hX : v ∈ LinearMap.range X
  · have hnum : (∑ φ : S,
        if LinearMap.range X ≤ LinearMap.ker φ.1 then (1 : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro φ hφ
      simp only [ite_eq_right_iff]
      intro hcontain
      obtain ⟨w, hw⟩ := hX
      have hzero := hcontain ⟨w, rfl⟩
      have hzero' : φ.1 v = 0 := by
        have hzero'' : φ.1 (X w) = 0 := hzero
        calc
          φ.1 v = φ.1 (X w) := congrArg φ.1 hw.symm
          _ = 0 := hzero''
      exact False.elim (by simpa [φ.property] using hzero')
    rw [hnum]
    simp [hX]
  · let T := {φ : Module.Dual K V // φ v = 1 ∧ ∀ u : LinearMap.range X, φ u = 0}
    have hTcard : Nat.card T * (Nat.card K ^ Module.finrank K (LinearMap.range X)) =
        Nat.card S := by
      have h := normalized_dual_fiber_card_mul (K := K) hv (LinearMap.range X) hX
      simpa [S, T] using h.symm
    have hnum : (∑ φ : S,
        if LinearMap.range X ≤ LinearMap.ker φ.1 then (1 : ℂ) else 0) =
        (Nat.card T : ℂ) := by
      rw [show (∑ φ : S, if LinearMap.range X ≤ LinearMap.ker φ.1 then (1 : ℂ) else 0) =
          ((Finset.univ.filter (fun φ : S => LinearMap.range X ≤ LinearMap.ker φ.1)).card : ℂ) by
        rw [Finset.sum_boole]]
      congr 1
      let e : {φ : S // LinearMap.range X ≤ LinearMap.ker φ.1} ≃ T :=
        { toFun := fun φ => ⟨φ.1.1, ⟨φ.1.2, (range_le_ker_iff φ.1.1).1 φ.2⟩⟩
          invFun := fun φ => ⟨⟨φ.1, φ.2.1⟩, (range_le_ker_iff φ.1).2 φ.2.2⟩
          left_inv := by intro φ; rfl
          right_inv := by intro φ; rfl }
      rw [← Nat.card_congr e]
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_finset' (p := {φ : S | LinearMap.range X ≤ LinearMap.ker φ.1})
        (Finset.univ.filter
        (fun φ : S => LinearMap.range X ≤ LinearMap.ker φ.1)) (by
          intro φ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq])).symm
    rw [hnum]
    have hc := congrArg (fun n : ℕ => (n : ℂ)) hTcard
    rw [Nat.cast_mul, Nat.cast_pow] at hc
    simp only [hX, if_false]
    change (Nat.card T : ℂ) / (Nat.card S : ℂ) =
      ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹
    field_simp [hS0, show (Nat.card K : ℂ) ≠ 0 by
      exact_mod_cast (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)]
    exact hc

theorem normalizedHyperplaneAverage_eq_fourier_sum
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    normalizedHyperplaneAverage (v := v) f A =
      ∑ X : W →ₗ[K] V,
        (if v ∉ LinearMap.range X then
          ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹
        else 0) * (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
  classical
  let S := {φ : Module.Dual K V // φ v = 1}
  unfold normalizedHyperplaneAverage
  rw [show (∑ φ : S, quotientAverage (LinearMap.ker φ.1) f A) =
      ∑ φ : S, ∑ X : W →ₗ[K] V,
        if LinearMap.range X ≤ LinearMap.ker φ.1 then
          semanticCoeff ψ hψ f X * traceChar ψ X A
        else 0 by
    apply Finset.sum_congr rfl
    intro φ hφ
    rw [quotientAverage_eq_sum_range_le ψ hψ (LinearMap.ker φ.1) f A]
    rw [Finset.sum_filter]]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro X hX
  rw [show (∑ x : S,
      if LinearMap.range X ≤ LinearMap.ker x.1 then
          semanticCoeff ψ hψ f X * traceChar ψ X A
        else 0) /
      (Nat.card S : ℂ) =
      ((∑ x : S, if LinearMap.range X ≤ LinearMap.ker x.1 then (1 : ℂ) else 0) /
      (Nat.card S : ℂ)) *
        (semanticCoeff ψ hψ f X * traceChar ψ X A) by
    have hsum :
        (∑ x : S, if LinearMap.range X ≤ LinearMap.ker x.1 then
          semanticCoeff ψ hψ f X * traceChar ψ X A else 0) =
        (∑ x : S, if LinearMap.range X ≤ LinearMap.ker x.1 then (1 : ℂ) else 0) *
          (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
      have hpoint :
          (∑ x : S, if LinearMap.range X ≤ LinearMap.ker x.1 then
            semanticCoeff ψ hψ f X * traceChar ψ X A else 0) =
          ∑ x : S, (if LinearMap.range X ≤ LinearMap.ker x.1 then (1 : ℂ) else 0) *
            (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : LinearMap.range X ≤ LinearMap.ker x.1 <;> simp [h]
      rw [hpoint, ← Finset.sum_mul]
    rw [hsum]
    ring]
  rw [normalizedMultiplier (K := K) (V := V) (W := W) hv X]

theorem normalizedHyperplaneAverage_eq_fourier_sum_filtered
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    normalizedHyperplaneAverage (v := v) f A =
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V => v ∉ LinearMap.range X),
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
          (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
  rw [normalizedHyperplaneAverage_eq_fourier_sum ψ hψ hv f A]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  by_cases h : v ∉ LinearMap.range X <;> simp [h]

/-- **EKL Lemma 3.24**: for `v ≠ 0`,
`𝓔_v f = ∑_{X : v ∉ range X} q^{-rank X} f̂(X) u_X`. -/
theorem hyperplaneAverage_eq_fourier_sum_filtered
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {v : V} (hv : v ≠ 0)
    (f : (V →ₗ[K] W) → ℂ) (A : V →ₗ[K] W) :
    hyperplaneAverage (v := v) f A =
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V => v ∉ LinearMap.range X),
        ((Nat.card K : ℂ) ^ Module.finrank K (LinearMap.range X))⁻¹ *
          (semanticCoeff ψ hψ f X * traceChar ψ X A) := by
  rw [hyperplaneAverage_eq_normalizedHyperplaneAverage f A]
  exact normalizedHyperplaneAverage_eq_fourier_sum_filtered ψ hψ hv f A

end Grassmann.EKL
