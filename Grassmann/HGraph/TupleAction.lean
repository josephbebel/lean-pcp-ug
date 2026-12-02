import Mathlib.LinearAlgebra.Basis.VectorSpace
import Grassmann.HGraph.FullRowRank

/-!
# Tuple actions of full-row-rank maps

Khot, Minzer and Safra (*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006) repeatedly use the fact that, for a full-row-rank matrix `M ∈ M[i,r]`, the map
`x ↦ M x` from `r`-tuples to `i`-tuples is onto.  This file proves it for `FullRowRankMap`: an
injective coefficient map has a left inverse, so the tuple action has an explicit right inverse
(`tupleLinearMapAction_surjective`).  Consequently the action pushes the uniform distribution to
the uniform distribution (`avg_tupleLinearMapAction`), and the dual frequency action preserves
the span and rank of a frequency tuple, hence the Lemma 2.10 eigenvalue.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u v w

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup X] [AddCommGroup Y] [Module F2 X] [Module F2 Y]

instance fintypeLinearMapKer (L : X →ₗ[F2] Y) : Fintype (LinearMap.ker L) := by
  classical
  exact Fintype.ofFinite _

/--
The kernel of a linear map is in bijection with every nonempty fiber, after
choosing one point of the fiber.
-/
def linearMapKerEquivFiber (L : X →ₗ[F2] Y) {y : Y} (x0 : X) (hx0 : L x0 = y) :
    LinearMap.ker L ≃ {x : X // L x = y} where
  toFun k := ⟨x0 + k.1, by rw [map_add, hx0, k.2, add_zero]⟩
  invFun x := ⟨x.1 - x0, by
    change L (x.1 - x0) = 0
    rw [map_sub, x.2, hx0, sub_self]⟩
  left_inv k := by
    ext
    simp [add_sub_cancel_left]
  right_inv x := by
    ext
    simp

omit [Fintype Y] in
/-- Every fiber of a surjective finite linear map has cardinality `# ker L`. -/
theorem card_fiber_eq_card_ker (L : X →ₗ[F2] Y) (hL : Function.Surjective L) (y : Y) :
    Fintype.card {x : X // L x = y} = Fintype.card (LinearMap.ker L) := by
  rcases hL y with ⟨x0, hx0⟩
  exact Fintype.card_congr (linearMapKerEquivFiber L x0 hx0).symm

/--
Pushing a finite sum through a surjective linear map multiplies the target sum by
the kernel size.
-/
theorem sum_comp_surjective_linearMap (L : X →ₗ[F2] Y) (hL : Function.Surjective L)
    (F : Y → ℝ) :
    (∑ x : X, F (L x)) = (Fintype.card (LinearMap.ker L) : ℝ) * ∑ y : Y, F y := by
  classical
  have hfiber := (Finset.sum_fiberwise (s := (Finset.univ : Finset X)) (g := fun x => L x)
    (f := fun x => F (L x))).symm
  rw [hfiber]
  calc
    ∑ j : Y, ∑ i : X with L i = j, F (L i)
        = ∑ j : Y, ∑ i : X with L i = j, F j := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i hi
          have hLi : L i = j := (Finset.mem_filter.mp hi).2
          rw [hLi]
    _ = ∑ j : Y, (Finset.univ.filter (fun i : X => L i = j)).card • F j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_const]
    _ = ∑ j : Y, (Fintype.card (LinearMap.ker L) : ℝ) * F j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [nsmul_eq_mul]
          congr 1
          rw [← Fintype.card_subtype (fun i : X => L i = j)]
          exact_mod_cast card_fiber_eq_card_ker L hL j
    _ = (Fintype.card (LinearMap.ker L) : ℝ) * ∑ y : Y, F y := by
          rw [Finset.mul_sum]

/-- A finite surjective linear map has domain size `# ker L * # codomain`. -/
theorem card_domain_eq_card_ker_mul_card_of_surjective (L : X →ₗ[F2] Y)
    (hL : Function.Surjective L) :
    (Fintype.card X : ℝ) = (Fintype.card (LinearMap.ker L) : ℝ) * Fintype.card Y := by
  have hsum := sum_comp_surjective_linearMap L hL (fun _ : Y => (1 : ℝ))
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- Uniform averages are invariant under precomposition by a finite surjective linear map. -/
theorem avg_comp_surjective_linearMap (L : X →ₗ[F2] Y) (hL : Function.Surjective L)
    (F : Y → ℝ) :
    Probability.avg (fun x : X => F (L x)) = Probability.avg F := by
  classical
  unfold Probability.avg
  rw [sum_comp_surjective_linearMap L hL F]
  have hcard := card_domain_eq_card_ker_mul_card_of_surjective L hL
  rw [hcard]
  have hker : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LinearMap.ker L) ≠ 0)
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0)
  field_simp [hker, hY]

/-- A surjective linear map `L : X → Y` gives a bijection `X ≃ Y × ker L`,
`x ↦ (L x, x - s (L x))`, for a chosen (not necessarily linear) section `s` of `L`. -/
noncomputable def linearMapEquivProdKerOfSurjective
    (L : X →ₗ[F2] Y) (hL : Function.Surjective L) :
    X ≃ Y × LinearMap.ker L := by
  let sec : Y → X := fun y => Classical.choose (hL y)
  have hsec : ∀ y, L (sec y) = y := fun y => Classical.choose_spec (hL y)
  exact
    { toFun := fun x =>
        (L x, ⟨x - sec (L x), by
          change L (x - sec (L x)) = 0
          rw [map_sub, hsec, sub_self]⟩)
      invFun := fun pair => sec pair.1 + pair.2.1
      left_inv := by
        intro x
        dsimp
        abel
      right_inv := by
        rintro ⟨y, k⟩
        apply Prod.ext
        · dsimp
          rw [map_add, hsec, k.2, add_zero]
        · apply Subtype.ext
          dsimp
          rw [map_add, hsec, k.2, add_zero]
          abel }

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- Within a fixed fiber, the inverse product/kernel equivalence is affine in
the kernel coordinate. -/
theorem linearMapEquivProdKerOfSurjective_symm_apply_eq_base_add
    (L : X →ₗ[F2] Y) (hL : Function.Surjective L)
    (y : Y) (kernel : LinearMap.ker L) :
    (linearMapEquivProdKerOfSurjective L hL).symm (y, kernel) =
      (linearMapEquivProdKerOfSurjective L hL).symm (y, 0) + kernel := by
  simp [linearMapEquivProdKerOfSurjective]

/-- The tuple-coordinate action induced by a coefficient map is linear. -/
def tupleLinearMapActionLinear {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) : HVertex ι V →ₗ[F2] HVertex κ V where
  toFun := tupleLinearMapAction A
  map_add' x y := by
    ext k
    simp [tupleLinearMapAction, frequencyCombination, Fintype.linearCombination_apply,
      Finset.sum_add_distrib]
  map_smul' a x := by
    ext k
    simp [tupleLinearMapAction, frequencyCombination, Fintype.linearCombination_apply,
      Finset.smul_sum, smul_smul, mul_comm]

/-- Coordinatewise translation by a fixed tuple is a bijection on tuple space. -/
def tupleAddLeftEquiv {ι : Type u} {V : Type v} [AddCommGroup V]
    (a : HVertex ι V) : HVertex ι V ≃ HVertex ι V where
  toFun x := fun i => a i + x i
  invFun x := fun i => -a i + x i
  left_inv x := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

/-- Uniform tuple averages are invariant under coordinatewise translation. -/
theorem avg_tuple_add_left {ι : Type u} {V : Type v} [Fintype ι] [Fintype V]
    [DecidableEq ι] [AddCommGroup V] (a : HVertex ι V) (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F (fun i => a i + x i)) = Probability.avg F :=
  avg_comp_equiv (tupleAddLeftEquiv a) F

namespace FullRowRankMap

/-- A left inverse of the underlying injective coefficient map. -/
def coefficientLeftInverse {κ : Type w} {ι : Type u} (A : FullRowRankMap κ ι) :
    (ι → F2) →ₗ[F2] (κ → F2) :=
  (A : (κ → F2) →ₗ[F2] (ι → F2)).leftInverse

/-- The chosen coefficient left inverse splits the full-row-rank map. -/
theorem coefficientLeftInverse_comp {κ : Type w} {ι : Type u} (A : FullRowRankMap κ ι) :
    (coefficientLeftInverse A).comp (A : (κ → F2) →ₗ[F2] (ι → F2)) =
      (LinearMap.id : (κ → F2) →ₗ[F2] (κ → F2)) := by
  have hker : LinearMap.ker (A : (κ → F2) →ₗ[F2] (ι → F2)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr A.2
  exact LinearMap.leftInverse_comp_of_inj hker

/--
The tuple action has an explicit right inverse induced by the coefficient left
inverse.
-/
theorem tupleLinearMapAction_leftInverse {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A : FullRowRankMap κ ι) (y : HVertex κ V) :
    tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2))
        (tupleLinearMapAction (coefficientLeftInverse A) y) = y := by
  rw [tupleLinearMapAction_comp (coefficientLeftInverse A)
    (A : (κ → F2) →ₗ[F2] (ι → F2))]
  rw [coefficientLeftInverse_comp A, tupleLinearMapAction_id]

/-- Full-row-rank tuple-coordinate actions are surjective. -/
theorem tupleLinearMapAction_surjective {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A : FullRowRankMap κ ι) :
    Function.Surjective
      (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) : HVertex ι V → HVertex κ V) := by
  intro y
  exact ⟨tupleLinearMapAction (coefficientLeftInverse A) y,
    tupleLinearMapAction_leftInverse A y⟩

/-- For a full-row-rank `A`, the bijection `HVertex ι V ≃ HVertex κ V × ker` whose first
component is the tuple action of `A` (`linearMapEquivProdKerOfSurjective`). -/
noncomputable def tupleLinearMapActionEquivProdKer
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap κ ι) :
    HVertex ι V ≃
      HVertex κ V ×
        LinearMap.ker
          (tupleLinearMapActionLinear (V := V)
            (A : (κ → F2) →ₗ[F2] (ι → F2))) :=
  linearMapEquivProdKerOfSurjective
    (tupleLinearMapActionLinear (V := V)
      (A : (κ → F2) →ₗ[F2] (ι → F2)))
    (tupleLinearMapAction_surjective A)

@[simp] theorem tupleLinearMapActionEquivProdKer_apply_fst
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap κ ι) (x : HVertex ι V) :
    (tupleLinearMapActionEquivProdKer A x).1 =
      tupleLinearMapAction
        (A : (κ → F2) →ₗ[F2] (ι → F2)) x := by
  rfl

@[simp] theorem tupleLinearMapActionEquivProdKer_symm_apply_action
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap κ ι) (y : HVertex κ V)
    (kernel : LinearMap.ker
      (tupleLinearMapActionLinear (V := V)
        (A : (κ → F2) →ₗ[F2] (ι → F2)))) :
    tupleLinearMapAction
        (A : (κ → F2) →ₗ[F2] (ι → F2))
        ((tupleLinearMapActionEquivProdKer A).symm (y, kernel)) = y := by
  have h := congrArg Prod.fst
    ((tupleLinearMapActionEquivProdKer A).apply_symm_apply (y, kernel))
  exact h

/-- The inverse of `tupleLinearMapActionEquivProdKer` is affine in its kernel coordinate for a
fixed output tuple `y`. -/
theorem tupleLinearMapActionEquivProdKer_symm_apply_eq_base_add
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap κ ι) (y : HVertex κ V)
    (kernel : LinearMap.ker
      (tupleLinearMapActionLinear (V := V)
        (A : (κ → F2) →ₗ[F2] (ι → F2)))) :
    (tupleLinearMapActionEquivProdKer A).symm (y, kernel) =
      (tupleLinearMapActionEquivProdKer A).symm (y, 0) + kernel := by
  unfold tupleLinearMapActionEquivProdKer
  exact linearMapEquivProdKerOfSurjective_symm_apply_eq_base_add
    (tupleLinearMapActionLinear
      (A : (κ → F2) →ₗ[F2] (ι → F2)))
    (tupleLinearMapAction_surjective A) y kernel

/--
Full-row-rank dual frequency actions preserve the span of the frequency tuple.

This is the non-square analogue of `frequencyRank_dualFrequencyAction_equiv`:
although `A` need not be invertible on all coefficient vectors, its chosen left
inverse recovers every original frequency from the transformed family.
-/
theorem span_dualFrequencyAction_fullRowRank {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A : FullRowRankMap κ ι) (T : κ → V) :
    Submodule.span F2
      (Set.range (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T)) =
        Submodule.span F2 (Set.range T) := by
  apply le_antisymm
  · exact span_dualFrequencyAction_le (A : (κ → F2) →ₗ[F2] (ι → F2)) T
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hrecover :
        dualFrequencyAction (coefficientLeftInverse A)
            (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) = T := by
      rw [dualFrequencyAction_comp]
      rw [coefficientLeftInverse_comp A, dualFrequencyAction_id]
    have hmem :=
      dualFrequencyAction_apply_mem_span (coefficientLeftInverse A)
        (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) k
    simpa [hrecover] using hmem

/-- Full-row-rank dual frequency actions preserve Fourier frequency rank. -/
theorem frequencyRank_dualFrequencyAction_fullRowRank {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] (A : FullRowRankMap κ ι) (T : κ → V) :
    frequencyRank (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) =
      frequencyRank T := by
  unfold frequencyRank
  rw [span_dualFrequencyAction_fullRowRank A T]

/--
Full-row-rank dual frequency actions preserve the zero-combination mass, hence
the eigenvalue appearing in TR18-006 Lemma 2.10.
-/
theorem frequencyZeroMass_dualFrequencyAction_fullRowRank {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] [DecidableEq V] (A : FullRowRankMap κ ι)
    (T : κ → V) :
    frequencyZeroMass (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) =
      frequencyZeroMass T := by
  rw [frequencyZeroMass_eq_inv_pow_frequencyRank, frequencyZeroMass_eq_inv_pow_frequencyRank,
    frequencyRank_dualFrequencyAction_fullRowRank A T]

/--
Full-row-rank tuple-coordinate actions push the uniform distribution on larger
tuple spaces to the uniform distribution on smaller tuple spaces.
-/
theorem avg_tupleLinearMapAction {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap κ ι) (F : HVertex κ V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
      F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) = Probability.avg F := by
  exact avg_comp_surjective_linearMap
    (tupleLinearMapActionLinear (A : (κ → F2) →ₗ[F2] (ι → F2)))
    (tupleLinearMapAction_surjective A) F

/--
Independent coefficient rows induce independent uniform tuple variables.

Equivalently, if `T` is linearly independent, the map
`x ↦ (⟨T k, x⟩)_k` pushes the uniform distribution on the ambient tuple space to
the uniform distribution on the smaller tuple space.
-/
theorem avg_linearIndependent_linearForms {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (T : κ → ι → F2) (hT : LinearIndependent F2 T) (F : HVertex κ V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F (fun k => frequencyCombination x (T k))) =
      Probability.avg F := by
  let A : FullRowRankMap κ ι := ofRows T hT
  have haction :
      (fun x : HVertex ι V => F (fun k => frequencyCombination x (T k))) =
        fun x : HVertex ι V =>
          F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) := by
    funext x
    congr 1
    ext k
    change frequencyCombination x (T k) =
      frequencyCombination x
        ((ofRows T hT : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)))
    rw [ofRows_apply_single]
  rw [haction]
  exact avg_tupleLinearMapAction A F

/--
For a basis-invariant function on the row coordinates, tuple actions with the
same row space have the same value.  This is the row-space replacement step used
when Lemma 3.14 swaps an arbitrary codimension-one matrix for a semi-diagonal
representative.
-/
theorem basisInvariant_tupleLinearMapAction_of_rowSpace_eq {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] {G : HVertex κ V → ℝ} (hG : BasisInvariant G)
    (A B : FullRowRankMap κ ι) (hrow : A.rowSpace = B.rowSpace)
    (x : HVertex ι V) :
    G (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) =
      G (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x) := by
  obtain ⟨Q, hQ⟩ := (rowSpace_le_iff_exists_comp B A).mp (by rw [hrow])
  have hact :
      tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x =
        tupleLinearMapAction (Q : (κ → F2) →ₗ[F2] (κ → F2))
          (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x) := by
    rw [tupleLinearMapAction_comp]
    exact congrArg (fun L : (κ → F2) →ₗ[F2] (ι → F2) => tupleLinearMapAction L x)
      (congrArg Subtype.val hQ).symm
  rw [hact]
  have h := hG Q.toLinearEquiv
    (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)
  rw [tupleLinearEquivAction_toLinearEquiv] at h
  exact h

end FullRowRankMap

end Grassmann
