import Grassmann.Pseudorandom.Zoom.Levels

/-!
# One-coordinate zoom-in restrictions

Lemma 3.8 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), compares the zoom level `f_{=r+1,F}(a, x)` with the lower zoom level
of the restriction `F_a` obtained by fixing the first coordinate to `a`. This file defines that
restriction (`consTupleRestriction`, `consZoomRestriction`), shows it preserves basis invariance,
and proves the tuple and average identities used in the restriction step.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- The tail of a coefficient vector after removing the first coordinate. -/
def consTailPart (m : ℕ) (c : Fin (m + 1) → F2) : Fin m → F2 :=
  fun i => c i.succ

@[simp] theorem consTailPart_cons (m : ℕ) (a : F2) (c : Fin m → F2) :
    consTailPart m (Fin.cons a c) = c := by
  ext i
  simp [consTailPart]

@[simp] theorem consTailPart_add (m : ℕ) (c d : Fin (m + 1) → F2) :
    consTailPart m (c + d) = consTailPart m c + consTailPart m d := by
  ext i
  rfl

@[simp] theorem consTailPart_smul (m : ℕ) (a : F2) (c : Fin (m + 1) → F2) :
    consTailPart m (a • c) = a • consTailPart m c := by
  ext i
  rfl

@[simp] theorem consTailPart_single_zero (m : ℕ) :
    consTailPart m (Pi.single (0 : Fin (m + 1)) (1 : F2)) = 0 := by
  ext i
  simp [consTailPart]

@[simp] theorem consTailPart_single_succ (m : ℕ) (i : Fin m) :
    consTailPart m (Pi.single i.succ (1 : F2)) = Pi.single i (1 : F2) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [consTailPart]
  · have hsucc : j.succ ≠ i.succ := by
      intro h
      exact hji (Fin.succ_injective _ h)
    simp [consTailPart, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hsucc]

/-- Splitting a finite linear combination over a tuple written as `Fin.cons`. -/
theorem frequencyCombination_cons {m : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V] (a : V) (x : HVertex (Fin m) V)
    (c : Fin (m + 1) → F2) :
    frequencyCombination (Fin.cons a x) c =
      c 0 • a + frequencyCombination x (consTailPart m c) := by
  classical
  unfold frequencyCombination consTailPart
  simp only [Fintype.linearCombination_apply]
  rw [Fin.sum_univ_succ]
  simp

/--
Block coefficient equivalence that fixes the first coordinate and applies `E` to
the remaining coordinates.
-/
def consTailLinearEquiv (m : ℕ) (E : (Fin m → F2) ≃ₗ[F2] (Fin m → F2)) :
    (Fin (m + 1) → F2) ≃ₗ[F2] (Fin (m + 1) → F2) where
  toFun c := Fin.cons (c 0) (E (consTailPart m c))
  invFun c := Fin.cons (c 0) (E.symm (consTailPart m c))
  left_inv c := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp [consTailPart]
  right_inv c := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp [consTailPart]
  map_add' c d := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · rw [consTailPart_add, map_add]
      rfl
  map_smul' a c := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · rw [consTailPart_smul, map_smul]
      rfl

/-- The tail-block equivalence acts on `Fin.cons` tuples by changing only the tail. -/
theorem tupleLinearEquivAction_consTail {m : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (E : (Fin m → F2) ≃ₗ[F2] (Fin m → F2)) (a : V) (x : HVertex (Fin m) V) :
    tupleLinearEquivAction (consTailLinearEquiv m E) (Fin.cons a x) =
      Fin.cons a (tupleLinearEquivAction E x) := by
  classical
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_cons]
    simp [consTailLinearEquiv]
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_cons]
    simp [consTailLinearEquiv]

/-- Restrict a tuple function by fixing its first coordinate. -/
def consTupleRestriction {m : ℕ} {V : Type u}
    (F : HVertex (Fin (m + 1)) V → ℝ) (a : V) : HVertex (Fin m) V → ℝ :=
  fun x => F (Fin.cons a x)

/-- Restrict a `zoomLevel (r+1) n` ambient function by fixing its first coordinate. -/
def consZoomRestriction {r n : ℕ} {V : Type u}
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (a : V) :
    HVertex (Fin (r + n)) V → ℝ :=
  consTupleRestriction (recastTupleFunction (by omega : r + n + 1 = (r + 1) + n) F) a

/-- Basis invariance is inherited by a one-coordinate zoom-in restriction. -/
theorem consTupleRestriction_basisInvariant {m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (m + 1)) V → ℝ} (hF : BasisInvariant F) (a : V) :
    BasisInvariant (consTupleRestriction F a) := by
  intro E x
  unfold consTupleRestriction
  have h := hF (consTailLinearEquiv m E) (Fin.cons a x)
  rw [tupleLinearEquivAction_consTail] at h
  exact h

/-- Basis invariance is inherited by `consZoomRestriction`. -/
theorem consZoomRestriction_basisInvariant {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F) (a : V) :
    BasisInvariant (consZoomRestriction F a) := by
  unfold consZoomRestriction
  exact consTupleRestriction_basisInvariant
    (recastTupleFunction_basisInvariant (by omega : r + n + 1 = (r + 1) + n) hF) a

/--
Fixing the first coordinate commutes with the tuple-length recast that appears
in lower recursive calls.
-/
theorem consZoomRestriction_recastTupleFunction {r n : ℕ} {V : Type u}
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1)) (a : V) :
    consZoomRestriction
      (r := (j : ℕ)) (n := ((r + 1) + n) - (j : ℕ))
      (recastTupleFunction
        (by
          omega)
        F) a =
      recastTupleFunction
        (by
          omega)
        (consZoomRestriction F a) := by
  funext x
  unfold consZoomRestriction consTupleRestriction recastTupleFunction finTupleCast
  congr 1
  ext i
  let i' : Fin ((r + 1 + n) + 1) :=
    Fin.cast (by omega : r + 1 + 1 + n = (r + 1 + n) + 1) i
  have hi : i = Fin.cast (by omega : (r + 1 + n) + 1 = r + 1 + 1 + n) i' := by
    ext
    simp [i']
  rw [hi]
  rcases Fin.eq_zero_or_eq_succ i' with hzero | ⟨k, hk⟩
  · rw [hzero]
    simp
  · rw [hk]
    simp

/--
The lower raw summand of `consZoomRestriction F a` at level `j` is the sum over full-row-rank maps
`A` of the zoom level `j` of the restriction of the recast function, evaluated at `A · x`. This is
the form in which the induction hypothesis of Lemma 3.8 of TR18-006 is applied.
-/
theorem zoomLevelLowerRaw_consZoomRestriction_eq_sum_recast {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1))
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    zoomLevelLowerRaw (consZoomRestriction F a) j x =
      ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
        zoomLevel j (((r + 1) + n) - (j : ℕ))
          (consZoomRestriction
            (r := (j : ℕ)) (n := ((r + 1) + n) - (j : ℕ))
            (recastTupleFunction
              (by
                omega)
              F) a)
          (tupleLinearMapAction (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
  unfold zoomLevelLowerRaw
  apply Finset.sum_congr rfl
  intro A _
  rw [consZoomRestriction_recastTupleFunction]

/-- Zoom-in density commutes with fixing the first coordinate. -/
theorem zoomInDensity_consZoomRestriction {r n : ℕ} {V : Type u}
    [Fintype V] (F : HVertex (Fin ((r + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin r) V) :
    zoomInDensity F (Fin.cons a x) =
      zoomInDensity (consZoomRestriction F a) x := by
  unfold zoomInDensity consZoomRestriction consTupleRestriction recastTupleFunction
  congr 1
  funext z
  congr 1
  ext i
  refine Fin.addCases (fun i₀ : Fin (r + 1) => ?_) (fun k : Fin n => ?_) i
  · rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j, rfl⟩
    · have hidx :
          Fin.cast (by omega : (r + 1) + n = r + n + 1)
              (Fin.castAdd n (0 : Fin (r + 1))) =
            (0 : Fin (r + n + 1)) := by
        ext
        simp
      simp [finTupleCast, hidx]
    · have hidx :
          Fin.cast (by omega : (r + 1) + n = r + n + 1)
              (Fin.castAdd n j.succ) =
            (Fin.castAdd n j).succ := by
        ext
        simp
      simp [finTupleCast, hidx]
  · have hidx :
        Fin.cast (by omega : (r + 1) + n = r + n + 1)
            (Fin.natAdd (r + 1) k) =
          (Fin.natAdd r k).succ := by
      ext
      simp
      omega
    simp [finTupleCast, hidx]

end Grassmann.Pseudorandom
