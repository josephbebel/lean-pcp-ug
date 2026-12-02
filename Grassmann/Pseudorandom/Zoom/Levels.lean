import Grassmann.HGraph.ZoomIn
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# The recursive zoom-in levels `f_=r`

This file formalizes Definition 3.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006): `f_=0` is the global mean of `f`, and `f_=r` is the
zoom-in density minus `∑_{d ≤ r-1} β_{d,d}⁻¹ ∑_M f_=d ∘ M`, the inner sum running over full-row-rank
maps `M : F₂^d → F₂^r`. The definition is indexed as `zoomLevel r n F`, where `F` lives on
`(r+n)`-tuples and `n` is the number of unfixed tail coordinates, so no separate hypothesis
`r ≤ l` is needed. The file also proves the averaged, beta-normalized form of the recursion, the
`j = 0` case of Lemma 3.14 (positive zoom levels have mean zero) and Lemma 3.6 (every zoom level of
a basis-invariant function is basis-invariant).
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- Cast tuple coordinates along an equality of lengths. -/
def finTupleCast {m n : ℕ} {V : Type u} (h : m = n)
    (x : HVertex (Fin m) V) : HVertex (Fin n) V :=
  fun i => x (Fin.cast h.symm i)

@[simp] theorem finTupleCast_apply {m n : ℕ} {V : Type u} (h : m = n)
    (x : HVertex (Fin m) V) (i : Fin n) :
    finTupleCast h x i = x (Fin.cast h.symm i) := by
  rfl

@[simp] theorem finTupleCast_rfl {m : ℕ} {V : Type u} (x : HVertex (Fin m) V) :
    finTupleCast rfl x = x := by
  rfl

/-- Casting tuple coordinates along an equality is an equivalence of tuple spaces. -/
def finTupleCastEquiv {m n : ℕ} {V : Type u} (h : m = n) :
    HVertex (Fin m) V ≃ HVertex (Fin n) V where
  toFun := finTupleCast h
  invFun := finTupleCast h.symm
  left_inv x := by
    ext i
    simp [finTupleCast]
  right_inv x := by
    ext i
    simp [finTupleCast]

/-- Pull a function on `n`-tuples back to `m`-tuples along an equality `m = n`. -/
def recastTupleFunction {m n : ℕ} {V : Type u} (h : m = n)
    (F : HVertex (Fin n) V → ℝ) : HVertex (Fin m) V → ℝ :=
  fun x => F (finTupleCast h x)

@[simp] theorem recastTupleFunction_rfl {m : ℕ} {V : Type u}
    (F : HVertex (Fin m) V → ℝ) :
    recastTupleFunction rfl F = F := by
  rfl

@[simp] theorem recastTupleFunction_recastTupleFunction {m n l : ℕ} {V : Type u}
    (hmn : m = n) (hnl : n = l) (F : HVertex (Fin l) V → ℝ) :
    recastTupleFunction hmn (recastTupleFunction hnl F) =
      recastTupleFunction (hmn.trans hnl) F := by
  cases hmn
  cases hnl
  rfl

/-- Uniform averages are unchanged by recasting tuple-coordinate length along equality. -/
theorem avg_recastTupleFunction {m n : ℕ} {V : Type u} [Fintype V] (h : m = n)
    (F : HVertex (Fin n) V → ℝ) :
    Probability.avg (recastTupleFunction h F) = Probability.avg F := by
  exact avg_comp_equiv (finTupleCastEquiv h) F

/-- Basis-invariance is unchanged by recasting tuple-coordinate length along equality. -/
theorem recastTupleFunction_basisInvariant {m n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (h : m = n) {F : HVertex (Fin n) V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (recastTupleFunction h F) := by
  cases h
  exact hF

/-- There is at most one full-row-rank map with zero rows. -/
instance subsingletonFullRowRankMapFinZero (ι : Type*) :
    Subsingleton (FullRowRankMap (Fin 0) ι) where
  allEq A B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    have hc : c = 0 := by
      ext i
      exact Fin.elim0 i
    calc
      (A : (Fin 0 → F2) →ₗ[F2] (ι → F2)) c = 0 := by
        rw [hc]
        exact map_zero _
      _ = (B : (Fin 0 → F2) →ₗ[F2] (ι → F2)) c := by
        rw [hc]
        exact (map_zero _).symm

section
open Grassmann.FullRowRankMap

/--
Composing a rectangular full-row-rank map on the left by a square full-row-rank
map is the same as the codomain linear-equivalence action.
-/
theorem _root_.Grassmann.FullRowRankMap.comp_eq_codomainLinearEquivAction_toLinearEquiv {τ ι : Type*} [Fintype ι]
    (M : FullRowRankMap ι ι) (A : FullRowRankMap τ ι) :
    M.comp A = codomainLinearEquivAction M.toLinearEquiv A := by
  apply Subtype.ext
  rw [coe_comp, coe_codomainLinearEquivAction]
  apply LinearMap.ext
  intro c
  exact (congr_fun (coe_toLinearEquiv M) ((A : (τ → F2) →ₗ[F2] (ι → F2)) c)).symm

/--
The finite sum over `M[d,r]` is invariant under an invertible change of the
ambient `r` coordinates.  This is the matrix reindexing step in TR18-006
Lemma 3.6.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_tupleLinearMapAction_comp_square {d r : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V]
    (M : FullRowRankMap (Fin r) (Fin r)) (g : HVertex (Fin d) V → ℝ)
    (x : HVertex (Fin r) V) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      g (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2))
        (tupleLinearMapAction (M : (Fin r → F2) →ₗ[F2] (Fin r → F2)) x))) =
      ∑ A : FullRowRankMap (Fin d) (Fin r),
        g (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) := by
  classical
  calc
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      g (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2))
        (tupleLinearMapAction (M : (Fin r → F2) →ₗ[F2] (Fin r → F2)) x)))
        = ∑ A : FullRowRankMap (Fin d) (Fin r),
            g (tupleLinearMapAction ((M.comp A : FullRowRankMap (Fin d) (Fin r)) :
              (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) := by
          apply Finset.sum_congr rfl
          intro A _
          rw [tupleLinearMapAction_comp]
          simp [coe_comp]
    _ = ∑ A : FullRowRankMap (Fin d) (Fin r),
        g (tupleLinearMapAction
          ((codomainLinearEquivAction M.toLinearEquiv A : FullRowRankMap (Fin d) (Fin r)) :
            (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) := by
          apply Finset.sum_congr rfl
          intro A _
          rw [comp_eq_codomainLinearEquivAction_toLinearEquiv]
    _ = ∑ A : FullRowRankMap (Fin d) (Fin r),
        g (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) := by
          exact Equiv.sum_comp (codomainLinearEquivActionEquiv M.toLinearEquiv)
            (fun A : FullRowRankMap (Fin d) (Fin r) =>
              g (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x))

end

/--
TR18-006 Definition 3.5, with `r` fixed coordinates and `n` remaining tail coordinates:
`zoomLevel 0 n F` is the constant `avg F`, and `zoomLevel (r + 1) n F x` is
`zoomInDensity F x - ∑_{d ≤ r} β_{d,d}⁻¹ ∑_M zoomLevel d (r + 1 + n - d) F (M x)`, the inner sum
over full-row-rank maps `M : F₂^d → F₂^(r+1)`. The lower calls use the same ambient function,
recast from length `r + 1 + n` to `d + (r + 1 + n - d)`.
-/
def zoomLevel {V : Type u} [Fintype V] [AddCommMonoid V] [Module F2 V] :
    (r n : ℕ) → (HVertex (Fin (r + n)) V → ℝ) → HVertex (Fin r) V → ℝ
  | 0, _n, F => fun _ => Probability.avg F
  | r + 1, n, F => fun x =>
      zoomInDensity F x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) *
            ∑ M : FullRowRankMap (Fin d) (Fin (r + 1)),
              zoomLevel d (((r + 1) + n) - d)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt d.isLt)
                    (Nat.le_add_right (r + 1) n))) F)
                (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)

@[simp] theorem zoomLevel_zero {n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (0 + n)) V → ℝ) (x : HVertex (Fin 0) V) :
    zoomLevel 0 n F x = Probability.avg F := by
  unfold zoomLevel
  rfl

@[simp] theorem zoomLevel_succ {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevel (r + 1) n F x =
      zoomInDensity F x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) *
            ∑ M : FullRowRankMap (Fin d) (Fin (r + 1)),
              zoomLevel d (((r + 1) + n) - d)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt d.isLt)
                    (Nat.le_add_right (r + 1) n))) F)
                (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
  simp [zoomLevel]

/--
Changing a recursive tail length by equality, and changing the corresponding
tuple-length recast proof, does not change the evaluated zoom level.
-/
theorem zoomLevel_recastTupleFunction_eq_of_tail_eq {r n₁ n₂ l : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (hn : n₁ = n₂) (h₁ : r + n₁ = l) (h₂ : r + n₂ = l)
    (F : HVertex (Fin l) V → ℝ) (x : HVertex (Fin r) V) :
    zoomLevel r n₁ (recastTupleFunction h₁ F) x =
      zoomLevel r n₂ (recastTupleFunction h₂ F) x := by
  cases hn
  have hproof : h₁ = h₂ := Subsingleton.elim h₁ h₂
  cases hproof
  rfl

theorem zoomLevel_recastTupleFunction_recastTupleFunction_eq_of_tail_eq
    {r n₁ n₂ m l : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (hn : n₁ = n₂) (h₁ : r + n₁ = m) (h₂ : m = l) (h₃ : r + n₂ = l)
    (F : HVertex (Fin l) V → ℝ) (x : HVertex (Fin r) V) :
    zoomLevel r n₁ (recastTupleFunction h₁ (recastTupleFunction h₂ F)) x =
      zoomLevel r n₂ (recastTupleFunction h₃ F) x := by
  rw [recastTupleFunction_recastTupleFunction]
  exact zoomLevel_recastTupleFunction_eq_of_tail_eq hn (h₁.trans h₂) h₃ F x

/--
The `d`-th lower summand in `zoomLevel_succ` before the factor `β_{d,d}⁻¹`: the sum, over
full-row-rank maps `M : F₂^d → F₂^(r+1)`, of the rank-`d` zoom level of `F` at `M x`.
-/
def zoomLevelLowerRaw {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1)) :
    HVertex (Fin (r + 1)) V → ℝ :=
  fun x =>
    ∑ M : FullRowRankMap (Fin d) (Fin (r + 1)),
      zoomLevel d (((r + 1) + n) - d)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt d.isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)

/-- `zoomLevel_succ` rewritten in terms of `zoomLevelLowerRaw`. -/
theorem zoomLevel_succ_lowerRaw {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevel (r + 1) n F x =
      zoomInDensity F x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) * zoomLevelLowerRaw F d x := by
  rw [zoomLevel_succ]
  rfl

/-- The zeroth lower recursive raw summand is exactly the global mean. -/
theorem zoomLevelLowerRaw_zero {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevelLowerRaw F (0 : Fin (r + 1)) x = Probability.avg F := by
  classical
  let M₀ : FullRowRankMap (Fin 0) (Fin (r + 1)) :=
    finPrefixFullRowRankMap (Nat.zero_le (r + 1))
  have hconst : ∀ M : FullRowRankMap (Fin 0) (Fin (r + 1)),
      zoomLevel 0 (((r + 1) + n) - (0 : Fin (r + 1)))
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) =
        Probability.avg F := by
    intro M
    rw [zoomLevel_zero]
    exact avg_recastTupleFunction _ F
  unfold zoomLevelLowerRaw
  calc
    (∑ M : FullRowRankMap (Fin 0) (Fin (r + 1)),
      zoomLevel 0 (((r + 1) + n) - (0 : Fin (r + 1)))
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))
        = ∑ _M : FullRowRankMap (Fin 0) (Fin (r + 1)), Probability.avg F := by
          apply Finset.sum_congr rfl
          intro M _
          exact hconst M
    _ = Probability.avg F := by
          exact Finset.sum_eq_single M₀
            (by
              intro M _ hM
              exact False.elim (hM (Subsingleton.elim M M₀)))
            (by
              intro hM₀
              exact False.elim (hM₀ (Finset.mem_univ M₀)))

/--
The recursive formula with the zeroth lower summand evaluated, leaving only
positive lower rows.
-/
theorem zoomLevel_succ_lowerRaw_zero_succ {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevel (r + 1) n F x =
      zoomInDensity F x - Probability.avg F -
        ∑ i : Fin r,
          ((beta i.succ i.succ : ℝ)⁻¹) * zoomLevelLowerRaw F i.succ x := by
  rw [zoomLevel_succ_lowerRaw]
  rw [Fin.sum_univ_succ]
  have hbeta00 : (beta (0 : Fin (r + 1)) (0 : Fin (r + 1)) : ℝ) = 1 := by
    change (beta 0 0 : ℝ) = 1
    rw [beta_eq_prod 0 0 le_rfl]
    simp
  rw [zoomLevelLowerRaw_zero]
  rw [hbeta00]
  simp
  ring

/--
The positive lower-row split with the final summand separated.  This is the
summation shape used for the telescoping form of TR18-006 Lemma 3.8.
-/
theorem zoomLevel_succ_succ_lowerRaw_zero_succ_castSucc_last {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (x : HVertex (Fin ((r + 1) + 1)) V) :
    zoomLevel ((r + 1) + 1) n F x =
      zoomInDensity F x - Probability.avg F -
        ∑ i : Fin r,
          ((beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹) *
            zoomLevelLowerRaw F (Fin.castSucc i).succ x -
        ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
          zoomLevelLowerRaw F (Fin.last r).succ x := by
  rw [zoomLevel_succ_lowerRaw_zero_succ]
  rw [Fin.sum_univ_castSucc]
  ring

/--
Averaging the lower recursive raw summand exposes exactly one square beta factor.
This is the normalization step used when deriving TR18-006 Lemma 3.13 from the
recursive definition of `f_=r`.
-/
theorem averageLift_zoomLevelLowerRaw {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1))
    (x : HVertex (Fin ((r + 1) + n)) V) :
    FullRowRankMap.averageLift (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomLevelLowerRaw F d) x =
      (beta d d : ℝ) *
        FullRowRankMap.averageLift
          (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
          (FullRowRankMap.averageLift (κ := Fin d) (ι := Fin (r + 1)) (V := V)
            (zoomLevel d (((r + 1) + n) - d)
              (recastTupleFunction (Nat.add_sub_of_le
                (Nat.le_trans (Nat.le_of_lt d.isLt)
                  (Nat.le_add_right (r + 1) n))) F))) x := by
  classical
  let G : HVertex (Fin d) V → ℝ :=
    zoomLevel d (((r + 1) + n) - d)
      (recastTupleFunction (Nat.add_sub_of_le
        (Nat.le_trans (Nat.le_of_lt d.isLt)
          (Nat.le_add_right (r + 1) n))) F)
  have hpoint :
      zoomLevelLowerRaw F d =
        fun y : HVertex (Fin (r + 1)) V =>
          (beta d d : ℝ) *
            FullRowRankMap.averageLift (κ := Fin d) (ι := Fin (r + 1)) (V := V) G y := by
    ext y
    exact FullRowRankMap.sum_tupleLinearMapAction_eq_beta_mul_averageLift_fin G y
  rw [hpoint]
  rw [FullRowRankMap.averageLift_const_mul]

/-- Averaging the recursive `zoomLevel_succ` formula before beta simplification. -/
theorem averageLift_zoomLevel_succ_raw {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ)
    (x : HVertex (Fin ((r + 1) + n)) V) :
    FullRowRankMap.averageLift (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomLevel (r + 1) n F) x =
      FullRowRankMap.averageLift (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomInDensity F) x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) *
            FullRowRankMap.averageLift
              (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
              (zoomLevelLowerRaw F d) x := by
  classical
  rw [show zoomLevel (r + 1) n F =
      fun y : HVertex (Fin (r + 1)) V =>
        zoomInDensity F y -
          ∑ d : Fin (r + 1),
            ((beta d d : ℝ)⁻¹) * zoomLevelLowerRaw F d y from by
        ext y
        exact zoomLevel_succ_lowerRaw F y]
  rw [FullRowRankMap.averageLift_sub]
  rw [FullRowRankMap.averageLift_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [FullRowRankMap.averageLift_const_mul]

/--
The beta-normalized averaged recursion for `zoomLevel`.  This is the algebraic
form needed for the induction step toward TR18-006 Lemma 3.13.
-/
theorem averageLift_zoomLevel_succ_beta {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ)
    (x : HVertex (Fin ((r + 1) + n)) V) :
    FullRowRankMap.averageLift (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomLevel (r + 1) n F) x =
      FullRowRankMap.averageLift (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomInDensity F) x -
        ∑ d : Fin (r + 1),
          ((beta d (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
            ((beta (r + 1) ((r + 1) + n) : ℝ) / (beta d ((r + 1) + n) : ℝ)) *
              FullRowRankMap.averageLift (κ := Fin d) (ι := Fin ((r + 1) + n)) (V := V)
                (zoomLevel d (((r + 1) + n) - d)
                  (recastTupleFunction (Nat.add_sub_of_le
                    (Nat.le_trans (Nat.le_of_lt d.isLt)
                      (Nat.le_add_right (r + 1) n))) F)) x := by
  classical
  rw [averageLift_zoomLevel_succ_raw]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  let G : HVertex (Fin d) V → ℝ :=
    zoomLevel d (((r + 1) + n) - d)
      (recastTupleFunction (Nat.add_sub_of_le
        (Nat.le_trans (Nat.le_of_lt d.isLt)
          (Nat.le_add_right (r + 1) n))) F)
  have hraw := averageLift_zoomLevelLowerRaw F d x
  change ((beta d d : ℝ)⁻¹) *
      FullRowRankMap.averageLift
        (κ := Fin (r + 1)) (ι := Fin ((r + 1) + n)) (V := V)
        (zoomLevelLowerRaw F d) x =
    ((beta d (r + 1) : ℝ) / (beta (r + 1) (r + 1) : ℝ)) *
      ((beta (r + 1) ((r + 1) + n) : ℝ) / (beta d ((r + 1) + n) : ℝ)) *
        FullRowRankMap.averageLift (κ := Fin d) (ι := Fin ((r + 1) + n)) (V := V) G x
  rw [hraw]
  rw [FullRowRankMap.averageLift_averageLift_fin
    (i := d) (r := r + 1) (l := (r + 1) + n) (V := V)
    (Nat.le_trans (Nat.le_of_lt d.isLt) (Nat.le_add_right (r + 1) n)) G x]
  have hbeta : (beta d d : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero d
  rw [← mul_assoc, inv_mul_cancel₀ hbeta, one_mul]

/--
The mean of a lower raw recursive summand is the rectangular full-rank count
times the mean of the lower zoom level.
-/
theorem avg_zoomLevelLowerRaw {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1)) :
    Probability.avg (fun x : HVertex (Fin (r + 1)) V => zoomLevelLowerRaw F d x) =
      (beta d (r + 1) : ℝ) *
        Probability.avg (fun y : HVertex (Fin d) V =>
          zoomLevel d (((r + 1) + n) - d)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt d.isLt)
                (Nat.le_add_right (r + 1) n))) F) y) := by
  classical
  unfold zoomLevelLowerRaw
  rw [Probability.avg_sum_comm]
  calc
    (∑ M : FullRowRankMap (Fin d) (Fin (r + 1)),
      Probability.avg (fun x : HVertex (Fin (r + 1)) V =>
        zoomLevel d (((r + 1) + n) - d)
          (recastTupleFunction (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt d.isLt)
              (Nat.le_add_right (r + 1) n))) F)
          (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)))
        = ∑ _M : FullRowRankMap (Fin d) (Fin (r + 1)),
            Probability.avg (fun y : HVertex (Fin d) V =>
              zoomLevel d (((r + 1) + n) - d)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt d.isLt)
                    (Nat.le_add_right (r + 1) n))) F) y) := by
          apply Finset.sum_congr rfl
          intro M _
          exact FullRowRankMap.avg_tupleLinearMapAction M
            (fun y : HVertex (Fin d) V =>
              zoomLevel d (((r + 1) + n) - d)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt d.isLt)
                    (Nat.le_add_right (r + 1) n))) F) y)
    _ = (beta d (r + 1) : ℝ) *
        Probability.avg (fun y : HVertex (Fin d) V =>
          zoomLevel d (((r + 1) + n) - d)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt d.isLt)
                (Nat.le_add_right (r + 1) n))) F) y) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rfl

/--
TR18-006 Lemma 3.14, base case `j = 0`: every positive recursive zoom level has
zero global mean.
-/
theorem avg_zoomLevel_eq_zero_of_pos {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (r + n)) V → ℝ) (hr : 0 < r) :
    Probability.avg (fun x : HVertex (Fin r) V => zoomLevel r n F x) = 0 := by
  classical
  have : Nonempty V := ⟨0⟩
  refine (Nat.strong_induction_on r (motive := fun r =>
    ∀ n : ℕ, ∀ F : HVertex (Fin (r + n)) V → ℝ,
      0 < r → Probability.avg (fun x : HVertex (Fin r) V => zoomLevel r n F x) = 0) ?_) n F hr
  intro r ih n F hr
  cases r with
  | zero =>
      exact False.elim (Nat.not_lt_zero _ hr)
  | succ r =>
      rw [show (fun x : HVertex (Fin (r + 1)) V => zoomLevel (r + 1) n F x) =
          fun x : HVertex (Fin (r + 1)) V =>
            zoomInDensity F x -
              ∑ d : Fin (r + 1),
                ((beta d d : ℝ)⁻¹) * zoomLevelLowerRaw F d x from by
            funext x
            exact zoomLevel_succ_lowerRaw F x]
      rw [Probability.avg_sub]
      rw [avg_zoomInDensity]
      have hsum :
          Probability.avg (fun x : HVertex (Fin (r + 1)) V =>
            ∑ d : Fin (r + 1), ((beta d d : ℝ)⁻¹) * zoomLevelLowerRaw F d x) =
            Probability.avg F := by
        rw [Probability.avg_sum_comm]
        calc
          (∑ d : Fin (r + 1),
            Probability.avg (fun x : HVertex (Fin (r + 1)) V =>
              ((beta d d : ℝ)⁻¹) * zoomLevelLowerRaw F d x))
              = ∑ d : Fin (r + 1),
                  ((beta d d : ℝ)⁻¹) *
                    Probability.avg (fun x : HVertex (Fin (r + 1)) V =>
                      zoomLevelLowerRaw F d x) := by
                apply Finset.sum_congr rfl
                intro d _
                rw [Probability.avg_mul_left]
          _ = ∑ d : Fin (r + 1),
              ((beta d d : ℝ)⁻¹) *
                ((beta d (r + 1) : ℝ) *
                  Probability.avg (fun y : HVertex (Fin d) V =>
                    zoomLevel d (((r + 1) + n) - d)
                      (recastTupleFunction (Nat.add_sub_of_le
                        (Nat.le_trans (Nat.le_of_lt d.isLt)
                          (Nat.le_add_right (r + 1) n))) F) y)) := by
                apply Finset.sum_congr rfl
                intro d _
                rw [avg_zoomLevelLowerRaw]
          _ = Probability.avg F := by
                let term : Fin (r + 1) → ℝ := fun d =>
                  ((beta d d : ℝ)⁻¹) *
                    ((beta d (r + 1) : ℝ) *
                      Probability.avg (fun y : HVertex (Fin d) V =>
                        zoomLevel d (((r + 1) + n) - d)
                          (recastTupleFunction (Nat.add_sub_of_le
                            (Nat.le_trans (Nat.le_of_lt d.isLt)
                              (Nat.le_add_right (r + 1) n))) F) y))
                change (∑ d : Fin (r + 1), term d) = Probability.avg F
                rw [Finset.sum_eq_single (0 : Fin (r + 1))]
                · have hbeta00 : (beta 0 0 : ℝ) = 1 := by
                    rw [beta_eq_prod 0 0 le_rfl]
                    simp
                  have hbeta0r : (beta 0 (r + 1) : ℝ) = 1 := by
                    rw [beta_eq_prod 0 (r + 1) (Nat.zero_le _)]
                    simp
                  have havg0 :
                      Probability.avg (fun _y : HVertex (Fin 0) V =>
                        Probability.avg
                          (recastTupleFunction (Nat.add_sub_of_le
                            (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
                              (Nat.le_add_right (r + 1) n))) F)) =
                        Probability.avg F := by
                    calc
                      Probability.avg (fun _y : HVertex (Fin 0) V =>
                        Probability.avg
                          (recastTupleFunction (Nat.add_sub_of_le
                            (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
                              (Nat.le_add_right (r + 1) n))) F))
                          = Probability.avg
                              (recastTupleFunction (Nat.add_sub_of_le
                                (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
                                  (Nat.le_add_right (r + 1) n))) F) := by
                            exact Probability.avg_const _
                      _ = Probability.avg F := by
                            exact avg_recastTupleFunction _ F
                  simp [term, hbeta00, hbeta0r, zoomLevel_zero]
                  exact havg0
                · intro d _ hd
                  have hdpos : 0 < (d : ℕ) := by
                    apply Nat.pos_of_ne_zero
                    intro hzero
                    apply hd
                    ext
                    exact hzero
                  have hdzero :
                      Probability.avg (fun y : HVertex (Fin d) V =>
                        zoomLevel d (((r + 1) + n) - d)
                          (recastTupleFunction (Nat.add_sub_of_le
                            (Nat.le_trans (Nat.le_of_lt d.isLt)
                              (Nat.le_add_right (r + 1) n))) F) y) = 0 :=
                    ih d d.isLt (((r + 1) + n) - d)
                      (recastTupleFunction (Nat.add_sub_of_le
                        (Nat.le_trans (Nat.le_of_lt d.isLt)
                          (Nat.le_add_right (r + 1) n))) F) hdpos
                  simp [term, hdzero]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ (0 : Fin (r + 1))))
      rw [hsum]
      ring

/-- The case `r = 1` of TR18-006 Definition 3.5: `f_=1` is the zoom-in density minus the global
mean. -/
theorem zoomLevel_one {n : ℕ} {V : Type u} [Fintype V]
    [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (1 + n)) V → ℝ) (x : HVertex (Fin 1) V) :
    zoomLevel 1 n F x = zoomInDensity F x - Probability.avg F := by
  rw [zoomLevel_succ (r := 0) (n := n) F x]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero]
  have hbeta : (beta 0 0 : ℝ) = 1 := by
    rw [beta_eq_prod 0 0 le_rfl]
    simp
  rw [hbeta]
  simp only [inv_one, one_mul]
  congr 1
  let M₀ : FullRowRankMap (Fin 0) (Fin 1) :=
    finPrefixFullRowRankMap (Nat.zero_le 1)
  have hconst : ∀ M : FullRowRankMap (Fin 0) (Fin 1),
      zoomLevel 0 (0 + 1 + n)
        (recastTupleFunction
          (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (0 : Fin 1).isLt)
              (Nat.le_add_right (0 + 1) n))) F)
        (tupleLinearMapAction (M : (Fin 0 → F2) →ₗ[F2] (Fin 1 → F2)) x) =
      Probability.avg F := by
    intro M
    rw [zoomLevel_zero]
    exact avg_recastTupleFunction _ F
  calc
    (∑ M : FullRowRankMap (Fin 0) (Fin 1),
      zoomLevel 0 (0 + 1 + n)
        (recastTupleFunction
          (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (0 : Fin 1).isLt)
              (Nat.le_add_right (0 + 1) n))) F)
        (tupleLinearMapAction (M : (Fin 0 → F2) →ₗ[F2] (Fin 1 → F2)) x))
        = ∑ _M : FullRowRankMap (Fin 0) (Fin 1), Probability.avg F := by
          apply Finset.sum_congr rfl
          intro M _
          exact hconst M
    _ = Probability.avg F := by
          exact Finset.sum_eq_single M₀
            (by
              intro M _ hM
              exact False.elim (hM (Subsingleton.elim M M₀)))
            (by
              intro hM₀
              exact False.elim (hM₀ (Finset.mem_univ M₀)))

/-- The zeroth zoom level is basis-invariant.  This is the base case of Lemma 3.6. -/
theorem zoomLevel_zero_basisInvariant {n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (0 + n)) V → ℝ) :
    BasisInvariant (zoomLevel 0 n F) := by
  intro _A _x
  simp

/-- The first zoom level is basis-invariant.  This is the `r = 1` case of Lemma 3.6. -/
theorem zoomLevel_one_basisInvariant {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (1 + n)) V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (zoomLevel 1 n F) := by
  intro E x
  rw [zoomLevel_one, zoomLevel_one]
  let M : FullRowRankMap (Fin 1) (Fin 1) := ⟨E.toLinearMap, E.injective⟩
  have hzoom := zoomInDensity_basisInvariant_prefix (F := F) hF M x
  have haction :
      tupleLinearEquivAction E x =
        tupleLinearMapAction (M : (Fin 1 → F2) →ₗ[F2] (Fin 1 → F2)) x := by
    rfl
  change zoomInDensity F (tupleLinearMapAction (M : (Fin 1 → F2) →ₗ[F2] (Fin 1 → F2)) x) =
    zoomInDensity F x at hzoom
  rw [haction, hzoom]

/-- TR18-006 Lemma 3.6: every recursive zoom level is basis-invariant. -/
theorem zoomLevel_basisInvariant {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (zoomLevel r n F) := by
  cases r with
  | zero =>
      exact zoomLevel_zero_basisInvariant F
  | succ r =>
      intro E x
      let M : FullRowRankMap (Fin (r + 1)) (Fin (r + 1)) := ⟨E.toLinearMap, E.injective⟩
      have haction :
          tupleLinearEquivAction E x =
            tupleLinearMapAction
              (M : (Fin (r + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x := by
        rfl
      have hzoom := zoomInDensity_basisInvariant_prefix (F := F) hF M x
      rw [zoomLevel_succ, zoomLevel_succ]
      rw [haction, hzoom]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      exact FullRowRankMap.sum_tupleLinearMapAction_comp_square M
        (fun y : HVertex (Fin d) V =>
          zoomLevel d (((r + 1) + n) - d)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt d.isLt)
                (Nat.le_add_right (r + 1) n))) F) y)
        x

end Grassmann.Pseudorandom
