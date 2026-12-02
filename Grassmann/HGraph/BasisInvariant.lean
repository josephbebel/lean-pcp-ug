import Grassmann.HGraph.Basic

/-!
# Basis-invariant functions and coordinate changes

The linear coordinate changes on tuples of Khot, Minzer and Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), Definition 2.12: a linear map `A` on
coefficient space acts on a tuple `x` by `(A·x)_k = ∑ i, (A e_k)_i • x_i`
(`tupleLinearMapAction`), and a function on tuples is basis-invariant (`BasisInvariant`) when it
is unchanged by every invertible such action.  Invertible actions preserve uniform averages
(`avg_tupleLinearEquivAction`, `avg_tupleLinEquivAction`).

The file also proves the character transport identity used in Lemma 3.1
(`hCharacter_tupleLinearMapAction`): acting on the tuple coordinates sends a tuple character to
the character of the transposed action `dualFrequencyAction` on the frequency tuple, which cannot
raise the frequency rank.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann

open Boolean

universe u v w

/--
Apply a coefficient-space linear map to tuple coordinates.

If `A` is represented by rows `A e_j`, this sends an input tuple `x_i` to the output
tuple with coordinates `∑ i, (A e_j)_i • x_i`.
-/
def tupleLinearMapAction {κ : Type w} {ι : Type u} {V : Type v}
    [DecidableEq κ] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (x : HVertex ι V) : HVertex κ V :=
  fun k => frequencyCombination x (A (Pi.single k 1))

/-- Coordinate action of an invertible square change of basis. -/
def tupleLinearEquivAction {ι : Type u} {V : Type v}
    [DecidableEq ι] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (x : HVertex ι V) : HVertex ι V :=
  tupleLinearMapAction A.toLinearMap x

/-- The identity coefficient-space map acts trivially on tuples. -/
theorem tupleLinearMapAction_id {ι : Type u} {V : Type v}
    [DecidableEq ι] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (x : HVertex ι V) :
    tupleLinearMapAction (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) x = x := by
  ext i
  simp [tupleLinearMapAction, frequencyCombination]

/-- Linear combinations after a tuple-coordinate action compose on coefficient maps. -/
theorem frequencyCombination_tupleLinearMapAction {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [AddCommMonoid V]
    [Module F2 V] (A : (κ → F2) →ₗ[F2] (ι → F2)) (x : HVertex ι V)
    (c : κ → F2) :
    frequencyCombination (tupleLinearMapAction A x) c = frequencyCombination x (A c) := by
  classical
  have hc : (∑ k, c k • Pi.single k (1 : F2)) = c := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [Pi.single]
      rw [Function.update_of_ne (Ne.symm hjk)]
      simp
    · intro hk
      simp at hk
  calc
    frequencyCombination (tupleLinearMapAction A x) c
        = ∑ k, c k • frequencyCombination x (A (Pi.single k 1)) := by
          simp [frequencyCombination, tupleLinearMapAction, Fintype.linearCombination_apply]
    _ = frequencyCombination x (∑ k, c k • A (Pi.single k 1)) := by
          simp [map_sum]
    _ = frequencyCombination x (A (∑ k, c k • Pi.single k (1 : F2))) := by
          simp [map_sum]
    _ = frequencyCombination x (A c) := by
          rw [hc]

/-- Tuple-coordinate actions compose by composing the underlying coefficient maps. -/
theorem tupleLinearMapAction_comp {τ : Type*} {κ : Type w} {ι : Type u}
    {V : Type v} [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommMonoid V] [Module F2 V] (A : (κ → F2) →ₗ[F2] (ι → F2))
    (B : (τ → F2) →ₗ[F2] (κ → F2)) (x : HVertex ι V) :
    tupleLinearMapAction B (tupleLinearMapAction A x) =
      tupleLinearMapAction (A.comp B) x := by
  ext l
  exact frequencyCombination_tupleLinearMapAction A x (B (Pi.single l 1))

/-- An invertible coefficient change gives an equivalence of tuple spaces. -/
def tupleLinearEquivActionEquiv {ι : Type u} {V : Type v}
    [DecidableEq ι] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) : HVertex ι V ≃ HVertex ι V where
  toFun := tupleLinearEquivAction A
  invFun := tupleLinearEquivAction A.symm
  left_inv x := by
    unfold tupleLinearEquivAction
    rw [tupleLinearMapAction_comp]
    have hcomp : A.toLinearMap.comp A.symm.toLinearMap =
        (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
      ext c i
      simp
    rw [hcomp, tupleLinearMapAction_id]
  right_inv x := by
    unfold tupleLinearEquivAction
    rw [tupleLinearMapAction_comp]
    have hcomp : A.symm.toLinearMap.comp A.toLinearMap =
        (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
      ext c i
      simp
    rw [hcomp, tupleLinearMapAction_id]

/--
A change of basis between two coordinate spaces gives an equivalence of the
corresponding tuple spaces.

Unlike `tupleLinearEquivActionEquiv`, the two coordinate index types `ι` and `τ`
may differ: `E` is an arbitrary `F2`-linear equivalence of the coordinate
function spaces, not a relabeling of a fixed index set.  This is the form needed when
an ambient basis is changed by a basis representation map rather than by a
coordinate reindexing.
-/
def tupleLinEquivActionEquiv {ι : Type u} {τ : Type*} {V : Type v}
    [DecidableEq ι] [Fintype ι] [DecidableEq τ] [Fintype τ]
    [AddCommMonoid V] [Module F2 V]
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) : HVertex τ V ≃ HVertex ι V where
  toFun := tupleLinearMapAction E.toLinearMap
  invFun := tupleLinearMapAction E.symm.toLinearMap
  left_inv x := by
    rw [tupleLinearMapAction_comp]
    simp [tupleLinearMapAction_id]
  right_inv x := by
    rw [tupleLinearMapAction_comp]
    simp [tupleLinearMapAction_id]

@[simp] theorem tupleLinEquivActionEquiv_apply
    {ι : Type u} {τ : Type*} {V : Type v}
    [DecidableEq ι] [Fintype ι] [DecidableEq τ] [Fintype τ]
    [AddCommMonoid V] [Module F2 V]
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) (x : HVertex τ V) :
    tupleLinEquivActionEquiv E x =
      tupleLinearMapAction E.toLinearMap x := by
  rfl

/-- Uniform averages are invariant under reindexing by an equivalence. -/
theorem avg_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (F : β → ℝ) :
    Probability.avg (fun a : α => F (e a)) = Probability.avg F := by
  classical
  unfold Probability.avg
  rw [Equiv.sum_comp e F, Fintype.card_congr e]

/-- Uniform averages are invariant under invertible tuple-coordinate changes. -/
theorem avg_tupleLinearEquivAction {ι : Type u} {V : Type v}
    [DecidableEq ι] [Fintype ι] [Fintype V] [AddCommMonoid V] [Module F2 V]
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex ι V => F (tupleLinearEquivAction A x)) = Probability.avg F :=
  avg_comp_equiv (tupleLinearEquivActionEquiv A) F

/--
Uniform averages are invariant under a change of coordinate basis.

This is the heterogeneous analogue of `avg_tupleLinearEquivAction`: averaging a
function of `HVertex τ V` against the `E`-transported tuple equals averaging it
directly.  The coordinate index types `ι` and `τ` may differ, so `E` is a
change of basis between the two ambient function spaces rather than a relabeling.
-/
theorem avg_tupleLinEquivAction {ι : Type u} {τ : Type*} {V : Type v}
    [DecidableEq ι] [Fintype ι] [DecidableEq τ] [Fintype τ]
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (E : (ι → F2) ≃ₗ[F2] (τ → F2)) (F : HVertex ι V → ℝ) :
    Probability.avg (fun x : HVertex τ V =>
        F (tupleLinearMapAction E.toLinearMap x)) =
      Probability.avg F :=
  avg_comp_equiv (tupleLinEquivActionEquiv E) F

/-- TR18-006, Definition 2.12: `F` is basis-invariant when `F (A·x) = F x` for every invertible
coordinate change `A` and every tuple `x`. -/
def BasisInvariant {ι : Type u} {V : Type v}
    [DecidableEq ι] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (F : HVertex ι V → ℝ) : Prop :=
  ∀ (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (x : HVertex ι V),
    F (tupleLinearEquivAction A x) = F x

/--
The transpose/dual action on frequency tuples associated to `tupleLinearMapAction`.
The output frequency at coordinate `i` is `∑ k, (A e_k)_i • T_k`.
-/
def dualFrequencyAction {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) : ι → V :=
  fun i => ∑ k, (A (Pi.single k 1)) i • T k

/-- The identity coefficient-space map acts trivially on frequency tuples. -/
theorem dualFrequencyAction_id {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V] (T : ι → V) :
    dualFrequencyAction (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) T = T := by
  classical
  ext i
  unfold dualFrequencyAction
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi
    simp at hi

/-- The dual frequency action composes contravariantly with coefficient maps. -/
theorem dualFrequencyAction_comp {τ : Type*} {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V] (A : (κ → F2) →ₗ[F2] (ι → F2))
    (B : (τ → F2) →ₗ[F2] (κ → F2)) (T : τ → V) :
    dualFrequencyAction A (dualFrequencyAction B T) =
      dualFrequencyAction (A.comp B) T := by
  classical
  ext i
  unfold dualFrequencyAction
  calc
    (∑ k, (A (Pi.single k 1)) i • ∑ l, (B (Pi.single l 1)) k • T l)
        = ∑ k, ∑ l, ((A (Pi.single k 1)) i * (B (Pi.single l 1)) k) • T l := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [smul_smul]
    _ = ∑ l, ∑ k, ((B (Pi.single l 1)) k * (A (Pi.single k 1)) i) • T l := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_comm]
    _ = ∑ l, ((A (B (Pi.single l 1))) i) • T l := by
          apply Finset.sum_congr rfl
          intro l _
          have hA : A (B (Pi.single l 1)) =
              ∑ k, (B (Pi.single l 1)) k • A (Pi.single k 1) := by
            have hbasis : (∑ k, (B (Pi.single l 1)) k • Pi.single k (1 : F2)) =
                B (Pi.single l 1) := by
              ext k
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk
                have hsingle : (Pi.single j (1 : F2) : κ → F2) k = 0 := by
                  rw [Pi.single]
                  exact Function.update_of_ne (Ne.symm hjk) 1 0
                rw [hsingle]
                simp
              · intro hk
                simp at hk
            calc
              A (B (Pi.single l 1))
                  = A (∑ k, (B (Pi.single l 1)) k • Pi.single k (1 : F2)) := by
                    rw [hbasis]
              _ = ∑ k, A ((B (Pi.single l 1)) k • Pi.single k (1 : F2)) := by
                    rw [map_sum]
              _ = ∑ k, (B (Pi.single l 1)) k • A (Pi.single k 1) := by
                    simp
          rw [hA]
          simp [Finset.sum_smul]

/-- Every transformed frequency lies in the span of the original frequencies. -/
theorem dualFrequencyAction_apply_mem_span {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) (i : ι) :
    dualFrequencyAction A T i ∈ Submodule.span F2 (Set.range T) := by
  classical
  unfold dualFrequencyAction
  exact Submodule.sum_mem _ (fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))

/-- The adjoint identity between `dualFrequencyAction` and `tupleLinearMapAction`:
pairing a `dualFrequencyAction`-transported frequency against a coefficient vector `c`
is the same as pairing the original frequency against the `tupleLinearMapAction`-transport
of `c`.  This is the transpose identity for the coefficient matrix `A`.  Taking
`c := Pi.single i₀ 1` reads off `dualFrequencyAction A T` at one coordinate `i₀`. -/
theorem frequencyCombination_dualFrequencyAction {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommMonoid V] [Module F2 V] (A : (κ → F2) →ₗ[F2] (ι → F2))
    (T : κ → V) (c : ι → F2) :
    frequencyCombination (dualFrequencyAction A T) c =
      frequencyCombination T (tupleLinearMapAction A c) := by
  classical
  unfold frequencyCombination dualFrequencyAction tupleLinearMapAction
  simp only [Fintype.linearCombination_apply]
  calc
    (∑ i, c i • ∑ k, (A (Pi.single k 1)) i • T k)
        = ∑ i, ∑ k, (c i * (A (Pi.single k 1)) i) • T k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [smul_smul]
    _ = ∑ k, ∑ i, (c i * (A (Pi.single k 1)) i) • T k := by
          rw [Finset.sum_comm]
    _ = ∑ k, (∑ i, (A (Pi.single k 1)) i * c i) • T k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_smul]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = ∑ k, (frequencyCombination c (A (Pi.single k 1))) • T k := by
          apply Finset.sum_congr rfl
          intro k _
          unfold frequencyCombination
          rw [Fintype.linearCombination_apply]
          simp [smul_eq_mul]

/-- `frequencyCombination` against a `Sum.elim`-shaped unit coefficient picks out one
coordinate: for `S : σ ⊕ τ → V` and the coefficient `Sum.elim 0 (Pi.single j 1)`, the
combination is `S (Sum.inr j)`, since the `σ` block contributes `0` and the `τ` block is a
single indicator. -/
theorem frequencyCombination_sumElim_zero_single {σ τ : Type*} {V : Type v}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [AddCommMonoid V] [Module F2 V]
    (S : σ ⊕ τ → V) (j : τ) :
    frequencyCombination S (Sum.elim (0 : σ → F2) (Pi.single j (1 : F2))) = S (Sum.inr j) := by
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
  simp

/-- The span of transformed frequencies is contained in the original frequency span. -/
theorem span_dualFrequencyAction_le {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) :
    Submodule.span F2 (Set.range (dualFrequencyAction A T)) ≤
      Submodule.span F2 (Set.range T) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact dualFrequencyAction_apply_mem_span A T i

/-- Coordinate changes cannot increase the frequency rank. -/
theorem frequencyRank_dualFrequencyAction_le {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) :
    frequencyRank (dualFrequencyAction A T) ≤ frequencyRank T := by
  unfold frequencyRank
  have : Module.Finite F2 (Submodule.span F2 (Set.range T)) :=
    Module.Finite.span_of_finite F2 (Set.finite_range T)
  exact Submodule.finrank_mono (span_dualFrequencyAction_le A T)

/-- Invertible coordinate changes preserve frequency rank. -/
theorem frequencyRank_dualFrequencyAction_equiv {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (T : ι → V) :
    frequencyRank (dualFrequencyAction A.toLinearMap T) = frequencyRank T := by
  apply le_antisymm
  · exact frequencyRank_dualFrequencyAction_le A.toLinearMap T
  · have hle :=
      frequencyRank_dualFrequencyAction_le A.symm.toLinearMap
        (dualFrequencyAction A.toLinearMap T)
    rw [dualFrequencyAction_comp] at hle
    have hcomp : A.symm.toLinearMap.comp A.toLinearMap =
        (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
      ext c i
      simp
    rw [hcomp, dualFrequencyAction_id] at hle
    exact hle

/-- Walsh characters multiply over finite sums in their frequency argument. -/
theorem walsh_sum_left {α : Type*} {V : Type v} [Fintype α]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (r : α → V) (x : V) :
    walsh B (∑ a, r a) x = ∏ a, walsh B (r a) x := by
  unfold walsh
  have h : B (∑ a, r a) x = ∑ a, B (r a) x := by
    simp
  rw [h, f2Sign_sum]

/--
Evaluating a Walsh character on a linear combination of points transfers the same
coefficients to the frequency side.
-/
theorem walsh_linearCombination_right {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (r : V)
    (x : HVertex ι V) (c : ι → F2) :
    walsh B r (frequencyCombination x c) =
      ∏ i, walsh B (c i • r) (x i) := by
  unfold walsh frequencyCombination
  rw [Fintype.linearCombination_apply]
  have h : B r (∑ i, c i • x i) = ∑ i, B (c i • r) (x i) := by
    calc
      B r (∑ i, c i • x i) = ∑ i, B r (c i • x i) := by
        simp
      _ = ∑ i, B (c i • r) (x i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [map_smul]
  rw [h, f2Sign_sum]

/--
Character transport under tuple-coordinate changes.

This is the basic identity behind TR18-006 Lemma 3.1: changing coordinates on the
input tuple is equivalent to applying the transpose/dual coefficient action to the
frequency tuple.
-/
theorem hCharacter_tupleLinearMapAction {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V)
    (x : HVertex ι V) :
    hCharacter B T (tupleLinearMapAction A x) =
      hCharacter B (dualFrequencyAction A T) x := by
  classical
  unfold hCharacter tupleLinearMapAction dualFrequencyAction
  calc
    (∏ k, walsh B (T k) (frequencyCombination x (A (Pi.single k 1))))
        = ∏ k, ∏ i, walsh B ((A (Pi.single k 1)) i • T k) (x i) := by
          apply Finset.prod_congr rfl
          intro k _
          rw [walsh_linearCombination_right]
    _ = ∏ i, ∏ k, walsh B ((A (Pi.single k 1)) i • T k) (x i) := by
          rw [Finset.prod_comm]
    _ = ∏ i, walsh B (∑ k, (A (Pi.single k 1)) i • T k) (x i) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [← walsh_sum_left]

/--
Character combinations transport through tuple-coordinate changes by applying
the dual action to each frequency tuple.
-/
theorem hCharacterCombination_tupleLinearMapAction {σ : Type*} {κ : Type w}
    {ι : Type u} {V : Type v} [Fintype σ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : (κ → F2) →ₗ[F2] (ι → F2))
    (coeff : σ → ℝ) (T : σ → κ → V) (x : HVertex ι V) :
    hCharacterCombination B coeff T (tupleLinearMapAction A x) =
      hCharacterCombination B coeff (fun s => dualFrequencyAction A (T s)) x := by
  classical
  unfold hCharacterCombination
  apply Finset.sum_congr rfl
  intro s _
  rw [hCharacter_tupleLinearMapAction]

end Grassmann
