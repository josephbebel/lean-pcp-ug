import Grassmann.Pseudorandom.Zoom.Restriction
import Grassmann.Pseudorandom.RowSpace.SemiDiagonal
import Grassmann.Pseudorandom.RowSpace.FirstBasisSampler
import Grassmann.Pseudorandom.RowSpace.FirstBasisAvoidSampler

/-!
# Lemma 3.8 and the mean-zero step for recursive zoom levels

This file proves Lemma 3.8 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), and the one-fixed-coordinate case of Lemma 3.14.

Each lower summand of the recursive definition of `zoomLevel` is a sum over full-row-rank maps;
it is split according to whether the row space of the map contains the first basis vector `e₁`
(`zoomLevelLowerRawContainingFirstBasis`) or avoids it (`zoomLevelLowerRawAvoidingFirstBasis`;
such maps are called *avoid-first* below). On the avoiding side, deleting the first ambient column
preserves full row rank, so the random tail is only translated coordinatewise and the global
mean-zero lemma for positive zoom levels applies (`avg_zoomLevel_succ_cons_eq_zero_of_pos`).

The same split, combined with Lemmas 3.9 and 3.10, gives Lemma 3.8
(`zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding`): fixing the first
coordinate lowers the zoom level by one, up to a correction term, the last avoid-first lower
summand. The proof is an induction on the rank in which the avoid-first corrections left by
Lemma 3.8 at lower ranks (`lemma38PreviousAvoidingDeficit`) cancel, in a telescoping sum, the
avoid-first expansions of the current lower summands (`lemma38CurrentAvoidingExpansion`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- Full-row-rank maps whose row space contains the first basis vector. -/
noncomputable def fullRowRankMapsContainingFirstBasisVector (d r : ℕ) :
    Finset (FullRowRankMap (Fin d) (Fin (r + 1))) := by
  classical
  exact Finset.univ.filter (fun A => firstBasisVector r ∈ A.rowSpace)

@[simp] theorem mem_fullRowRankMapsContainingFirstBasisVector {d r : ℕ}
    {A : FullRowRankMap (Fin d) (Fin (r + 1))} :
    A ∈ fullRowRankMapsContainingFirstBasisVector d r ↔
      firstBasisVector r ∈ A.rowSpace := by
  classical
  unfold fullRowRankMapsContainingFirstBasisVector
  simp

/-- Full-row-rank maps whose row space avoids the first basis vector. -/
noncomputable def fullRowRankMapsAvoidingFirstBasisVector (d r : ℕ) :
    Finset (FullRowRankMap (Fin d) (Fin (r + 1))) := by
  classical
  exact Finset.univ.filter (fun A => firstBasisVector r ∉ A.rowSpace)

@[simp] theorem mem_fullRowRankMapsAvoidingFirstBasisVector {d r : ℕ}
    {A : FullRowRankMap (Fin d) (Fin (r + 1))} :
    A ∈ fullRowRankMapsAvoidingFirstBasisVector d r ↔
      firstBasisVector r ∉ A.rowSpace := by
  classical
  unfold fullRowRankMapsAvoidingFirstBasisVector
  simp

/-- Split the full matrix family according to whether its row space contains `e₁`. -/
theorem sum_fullRowRankMap_eq_sum_containing_add_sum_avoiding {d r : ℕ}
    (g : FullRowRankMap (Fin d) (Fin (r + 1)) → ℝ) :
    (∑ A : FullRowRankMap (Fin d) (Fin (r + 1)), g A) =
      (fullRowRankMapsContainingFirstBasisVector d r).sum g +
        (fullRowRankMapsAvoidingFirstBasisVector d r).sum g := by
  classical
  unfold fullRowRankMapsContainingFirstBasisVector
  unfold fullRowRankMapsAvoidingFirstBasisVector
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (FullRowRankMap (Fin d) (Fin (r + 1)))))
    (p := fun A => firstBasisVector r ∈ A.rowSpace) (f := g)]

/-- The containing part of the `d`-th lower summand of the zoom-level recursion: the sum, over
full-row-rank maps `M : F₂^d → F₂^(r+1)` whose row space contains `e₁`, of the rank-`d` zoom level
of `F` evaluated at `M x`. -/
def zoomLevelLowerRawContainingFirstBasis {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1)) :
    HVertex (Fin (r + 1)) V → ℝ :=
  fun x =>
    (fullRowRankMapsContainingFirstBasisVector d r).sum fun M =>
      zoomLevel d (((r + 1) + n) - d)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt d.isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)

/-- The avoiding part of the `d`-th lower summand of the zoom-level recursion: the sum, over
full-row-rank maps `M : F₂^d → F₂^(r+1)` whose row space avoids `e₁`, of the rank-`d` zoom level
of `F` evaluated at `M x`. -/
def zoomLevelLowerRawAvoidingFirstBasis {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1)) :
    HVertex (Fin (r + 1)) V → ℝ :=
  fun x =>
    (fullRowRankMapsAvoidingFirstBasisVector d r).sum fun M =>
      zoomLevel d (((r + 1) + n) - d)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt d.isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)

/-- Split one lower recursive raw summand by whether the row space contains `e₁`. -/
theorem zoomLevelLowerRaw_eq_containing_add_avoiding {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1))
    (x : HVertex (Fin (r + 1)) V) :
    zoomLevelLowerRaw F d x =
      zoomLevelLowerRawContainingFirstBasis F d x +
        zoomLevelLowerRawAvoidingFirstBasis F d x := by
  classical
  unfold zoomLevelLowerRaw
  unfold zoomLevelLowerRawContainingFirstBasis
  unfold zoomLevelLowerRawAvoidingFirstBasis
  exact sum_fullRowRankMap_eq_sum_containing_add_sum_avoiding
    (d := d) (r := r)
    (fun M : FullRowRankMap (Fin d) (Fin (r + 1)) =>
      zoomLevel d (((r + 1) + n) - d)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt d.isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (tupleLinearMapAction (M : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))

/-- `zoomLevel_succ` with each lower summand split by containment of `e₁`. -/
theorem zoomLevel_succ_lowerRaw_rowSpaceSplit {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevel (r + 1) n F x =
      zoomInDensity F x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) *
            (zoomLevelLowerRawContainingFirstBasis F d x +
              zoomLevelLowerRawAvoidingFirstBasis F d x) := by
  rw [zoomLevel_succ_lowerRaw]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [zoomLevelLowerRaw_eq_containing_add_avoiding]

/--
The row-space split after fixing the first coordinate: `zoomLevel (r + 1) n F (a, x)` is the zoom-in
density of `consZoomRestriction F a` at `x` minus `∑_d β_{d,d}⁻¹` times the containing plus avoiding
parts of the `d`-th lower summand. This is the starting identity of the proof of TR18-006 Lemma 3.8.
-/
theorem zoomLevel_succ_cons_lowerRaw_rowSpaceSplit {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (a : V) (x : HVertex (Fin r) V) :
    zoomLevel (r + 1) n F (Fin.cons a x) =
      zoomInDensity (consZoomRestriction F a) x -
        ∑ d : Fin (r + 1),
          ((beta d d : ℝ)⁻¹) *
            (zoomLevelLowerRawContainingFirstBasis F d (Fin.cons a x) +
              zoomLevelLowerRawAvoidingFirstBasis F d (Fin.cons a x)) := by
  rw [zoomLevel_succ_lowerRaw_rowSpaceSplit]
  rw [zoomInDensity_consZoomRestriction]

/-- A zero-row full-rank map cannot have `e₁` in its row space. -/
theorem firstBasisVector_notMem_rowSpace_finZero {r : ℕ}
    (A : FullRowRankMap (Fin 0) (Fin (r + 1))) :
    firstBasisVector r ∉ A.rowSpace := by
  intro hA
  rcases hA with ⟨c, hc⟩
  have hc_zero : c = 0 := by
    ext i
    exact Fin.elim0 i
  have hfirst_zero : firstBasisVector r = 0 := by
    rw [← hc, hc_zero, map_zero]
  have hcoord := congr_fun hfirst_zero (0 : Fin (r + 1))
  simp [firstBasisVector] at hcoord

/-- The zeroth lower containing-side summand is empty. -/
theorem zoomLevelLowerRawContainingFirstBasis_zero {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevelLowerRawContainingFirstBasis F (0 : Fin (r + 1)) x = 0 := by
  classical
  unfold zoomLevelLowerRawContainingFirstBasis
  apply Finset.sum_eq_zero
  intro M hM
  exact False.elim
    (firstBasisVector_notMem_rowSpace_finZero M
      (mem_fullRowRankMapsContainingFirstBasisVector.mp hM))

/--
Containing-side lower raw terms in the fixed-first-coordinate recursion reduce
to the tail-matrix sum, with the square basis factor from Lemma 3.9.
-/
theorem beta_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq_square_beta_mul_tail_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (i : Fin r) (a : V) (x : HVertex (Fin r) V) :
    (beta i i : ℝ) * zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) =
      (beta i.succ i.succ : ℝ) *
        ∑ A : FullRowRankMap (Fin i) (Fin r),
          zoomLevel i.succ (((r + 1) + n) - i.succ)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                (Nat.le_add_right (r + 1) n))) F)
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  classical
  let Fᵢ : HVertex (Fin (i.succ + (((r + 1) + n) - i.succ))) V → ℝ :=
    recastTupleFunction (Nat.add_sub_of_le
      (Nat.le_trans (Nat.le_of_lt i.succ.isLt) (Nat.le_add_right (r + 1) n))) F
  let containsFinset : Finset
      {B : FullRowRankMap (Fin i.succ) (Fin (r + 1)) //
        firstBasisVector r ∈ B.rowSpace} :=
    @Finset.univ
      {B : FullRowRankMap (Fin i.succ) (Fin (r + 1)) //
        firstBasisVector r ∈ B.rowSpace}
      fintypeRowSpaceContainsFirst
  have hraw :
      zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) =
        containsFinset.sum fun B =>
          zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
            (tupleLinearMapAction
              (B.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Fin.cons a x)) := by
    unfold zoomLevelLowerRawContainingFirstBasis fullRowRankMapsContainingFirstBasisVector
    rw [← Finset.sum_subtype_eq_sum_filter]
    have hfin :
        Finset.subtype (fun A : FullRowRankMap (Fin i.succ) (Fin (r + 1)) =>
            firstBasisVector r ∈ A.rowSpace) Finset.univ =
          containsFinset := by
      ext B
      simp [containsFinset]
    rw [hfin]
  have hFᵢ : BasisInvariant Fᵢ := by
    exact recastTupleFunction_basisInvariant _ hF
  have hcontains :=
    beta_mul_sum_containsFirst_zoomLevel_eq_square_beta_mul_tail_sum
      (d := i) (r := r) (n := ((r + 1) + n) - i.succ)
      (F := Fᵢ) hFᵢ a x
  calc
    (beta i i : ℝ) * zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x)
        = (beta i i : ℝ) *
            containsFinset.sum (fun B =>
              zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
                (tupleLinearMapAction
                  (B.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (r + 1) → F2))
                  (Fin.cons a x))) := by
          rw [hraw]
    _ = (beta i.succ i.succ : ℝ) *
        ∑ A : FullRowRankMap (Fin i) (Fin r),
          zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          exact hcontains

/--
Weighted containing-side form of the Lemma 3.9 identity.  This is the exact
normalization appearing inside the recursive `zoomLevel` sum.
-/
theorem inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (i : Fin r) (a : V) (x : HVertex (Fin r) V) :
    ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) =
      ((beta i i : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin i) (Fin r),
          zoomLevel i.succ (((r + 1) + n) - i.succ)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                (Nat.le_add_right (r + 1) n))) F)
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  let tailSum : ℝ :=
    ∑ A : FullRowRankMap (Fin i) (Fin r),
      zoomLevel i.succ (((r + 1) + n) - i.succ)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
            (Nat.le_add_right (r + 1) n))) F)
        (Fin.cons a
          (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin r → F2)) x))
  have hbridge :
      (beta i i : ℝ) * zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) =
        (beta i.succ i.succ : ℝ) * tailSum := by
    exact beta_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq_square_beta_mul_tail_sum
      hF i a x
  have hbi : (beta i i : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i
  have hbs : (beta i.succ i.succ : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i.succ
  calc
    ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x)
        = ((beta i i : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
            ((beta i i : ℝ) *
              zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x)) := by
          field_simp [hbi, hbs]
    _ = ((beta i i : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
        ((beta i.succ i.succ : ℝ) * tailSum) := by
          rw [hbridge]
    _ = ((beta i i : ℝ)⁻¹) * tailSum := by
          field_simp [hbi, hbs]

/-- Tail length used when applying Lemma 3.8 to a lower recursive call. -/
def lemma38Tail (r n : ℕ) (j : Fin (r + 1)) : ℕ :=
  ((r + 1) + n) - (j : ℕ)

/-- `F` recast to `(j + 1) + lemma38Tail r n j` coordinates, the shape on which Lemma 3.8 is
applied at rank `j + 1`. -/
def lemma38RecastFunction {r n : ℕ} {V : Type u}
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1)) :
    HVertex (Fin (j.succ + lemma38Tail r n j)) V → ℝ :=
  recastTupleFunction (by
    unfold lemma38Tail
    simp [Fin.val_succ]
    omega) F

/-- The one-coordinate zoom restriction at `a` of `lemma38RecastFunction F j`. -/
def lemma38RestrictedFunction {r n : ℕ} {V : Type u}
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1)) (a : V) :
    HVertex (Fin ((j : ℕ) + lemma38Tail r n j)) V → ℝ :=
  consZoomRestriction (r := (j : ℕ)) (n := lemma38Tail r n j)
    (lemma38RecastFunction F j) a

/-- The avoiding part of the last (`d = j`) lower summand in the recursion for the rank-`(j + 1)`
zoom level of `lemma38RecastFunction F j`, evaluated at `(a, y)`. Multiplied by `β_{j,j}⁻¹`, it is
the correction term of Lemma 3.8 at rank `j + 1`. -/
def lemma38AvoidingLowerRaw {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1)) (a : V)
    (y : HVertex (Fin j) V) : ℝ :=
  zoomLevelLowerRawAvoidingFirstBasis (lemma38RecastFunction F j) (Fin.last (j : ℕ))
    (Fin.cons a y)

/-- The avoid-first expansion of the `(j + 1)`-th lower summand: the double sum, over full-row-rank
`A : F₂^(j+1) → F₂^(r+1)` and avoid-first full-row-rank `Q : F₂^(j+1) → F₂^(j+2)`, of the
rank-`(j + 1)` zoom level of `F` at `Q (a, A x)`. -/
def lemma38CurrentAvoidingExpansion {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1))
    (a : V) (x : HVertex (Fin (r + 1)) V) : ℝ :=
  ∑ A : FullRowRankMap (Fin j.succ) (Fin (r + 1)),
    ∑ Q : {Q : FullRowRankMap (Fin j.succ) (Fin (j.succ + 1)) //
      firstBasisVector j.succ ∉ Q.rowSpace},
      zoomLevel j.succ ((((r + 1) + 1) + n) - j.succ)
        (recastTupleFunction (Nat.add_sub_of_le
          (Nat.le_trans (Nat.le_of_lt j.succ.isLt)
            (Nat.le_add_right ((r + 1) + 1) n))) F)
        (tupleLinearMapAction
          (Q.1 : (Fin j.succ → F2) →ₗ[F2] (Fin (j.succ + 1) → F2))
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j.succ → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)))

/--
The avoid-first correction left by Lemma 3.8 at rank `j` inside the fixed-first-coordinate
recursion: `β_{j,j}⁻²` times the sum, over full-row-rank `A : F₂^j → F₂^(r+1)`, of
`lemma38AvoidingLowerRaw F j a (A x)`.
-/
def lemma38PreviousAvoidingDeficit {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ) (j : Fin (r + 1))
    (a : V) (x : HVertex (Fin (r + 1)) V) : ℝ :=
  ((beta j j : ℝ)⁻¹ * (beta j j : ℝ)⁻¹) *
    ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
      lemma38AvoidingLowerRaw F j a
        (tupleLinearMapAction
          (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)

/--
Containing-side identity with the tail length written in the convention used by
`zoomLevelLowerRaw_consZoomRestriction_eq_sum_recast`.
-/
theorem inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq_recast
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (j : Fin (r + 1)) (a : V) (x : HVertex (Fin (r + 1)) V) :
    ((beta j.succ j.succ : ℝ)⁻¹) *
        zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) =
      ((beta j j : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
          zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
            (Fin.cons a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) := by
  rw [inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq hF]
  have hN : ((r + 1) + 1 + n) - j.succ = lemma38Tail r n j := by
    unfold lemma38Tail
    simp [Fin.val_succ]
    omega
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  exact zoomLevel_recastTupleFunction_eq_of_tail_eq hN
    (Nat.add_sub_of_le
      (Nat.le_trans (Nat.le_of_lt j.succ.isLt)
        (Nat.le_add_right ((r + 1) + 1) n)))
    (by
      unfold lemma38Tail
      simp [Fin.val_succ]
      omega)
    F (Fin.cons a
      (tupleLinearMapAction (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))

/--
Containing-side induction step for TR18-006 Lemma 3.8.  After applying Lemma 3.8 at the
lower rank pointwise, the containing row-space contribution is
the lower raw recursion for the restricted function, minus the previous
avoid-first deficit.
-/
theorem inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_induction_step
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (j : Fin (r + 1)) (a : V) (x : HVertex (Fin (r + 1)) V)
    (hIH : ∀ A : FullRowRankMap (Fin j) (Fin (r + 1)),
      zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
        zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
          (tupleLinearMapAction
            (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
          ((beta j j : ℝ)⁻¹) *
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) :
    ((beta j.succ j.succ : ℝ)⁻¹) *
        zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) =
      ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x -
        ((beta j j : ℝ)⁻¹ * (beta j j : ℝ)⁻¹) *
          ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
  rw [inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq_recast hF]
  have hsum :
      (∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
        zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))) =
        ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
          (zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
            ((beta j j : ℝ)⁻¹) *
              lemma38AvoidingLowerRaw F j a
                (tupleLinearMapAction
                  (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) := by
    apply Finset.sum_congr rfl
    intro A _
    exact hIH A
  rw [hsum]
  rw [Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  have hlower :
      zoomLevelLowerRaw (consZoomRestriction F a) j x =
        ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
          zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
    simpa [lemma38RestrictedFunction, lemma38RecastFunction, lemma38Tail] using
      zoomLevelLowerRaw_consZoomRestriction_eq_sum_recast F j a x
  rw [← hlower]
  rw [mul_sub]
  rw [Finset.mul_sum]
  ring_nf

/--
Lemma 3.10 on the avoiding side: `β_{i+1,i+1}` times the avoiding part of the `(i + 1)`-th lower
summand at `(a, x)` is the double sum, over full-row-rank `A : F₂^(i+1) → F₂^r` and avoid-first
`Q : F₂^(i+1) → F₂^(i+2)`, of the rank-`(i + 1)` zoom level at `Q (a, A x)`.
-/
theorem beta_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq_tail_avoidFirst_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ)
    (i : Fin r) (a : V) (x : HVertex (Fin r) V) :
    (beta i.succ i.succ : ℝ) *
        zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x) =
      ∑ A : FullRowRankMap (Fin i.succ) (Fin r),
        ∑ Q : {Q : FullRowRankMap (Fin i.succ) (Fin (i.succ + 1)) //
          firstBasisVector i.succ ∉ Q.rowSpace},
          zoomLevel i.succ (((r + 1) + n) - i.succ)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                (Nat.le_add_right (r + 1) n))) F)
            (tupleLinearMapAction
              (Q.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (i.succ + 1) → F2))
              (Fin.cons a
                (tupleLinearMapAction
                  (A : (Fin i.succ → F2) →ₗ[F2] (Fin r → F2)) x))) := by
  classical
  let Fᵢ : HVertex (Fin (i.succ + (((r + 1) + n) - i.succ))) V → ℝ :=
    recastTupleFunction (Nat.add_sub_of_le
      (Nat.le_trans (Nat.le_of_lt i.succ.isLt) (Nat.le_add_right (r + 1) n))) F
  let avoidFinset : Finset
      {B : FullRowRankMap (Fin i.succ) (Fin (r + 1)) //
        firstBasisVector r ∉ B.rowSpace} :=
    @Finset.univ
      {B : FullRowRankMap (Fin i.succ) (Fin (r + 1)) //
        firstBasisVector r ∉ B.rowSpace}
      fintypeRowSpaceAvoidsFirst
  have hraw :
      zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x) =
        avoidFinset.sum fun B =>
          zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
            (tupleLinearMapAction
              (B.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Fin.cons a x)) := by
    unfold zoomLevelLowerRawAvoidingFirstBasis fullRowRankMapsAvoidingFirstBasisVector
    rw [← Finset.sum_subtype_eq_sum_filter]
    have hfin :
        Finset.subtype (fun A : FullRowRankMap (Fin i.succ) (Fin (r + 1)) =>
            firstBasisVector r ∉ A.rowSpace) Finset.univ =
          avoidFinset := by
      ext B
      simp only [avoidFinset, Finset.mem_subtype, Finset.mem_univ]
    rw [hfin]
  have havoid :=
    sum_tail_avoidFirst_zoomLevel_firstBasisAugment_comp_cons
      (d := i.succ) (r := r) (n := ((r + 1) + n) - i.succ)
      Fᵢ a x
  calc
    (beta i.succ i.succ : ℝ) *
        zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x)
        = (beta i.succ i.succ : ℝ) *
            avoidFinset.sum (fun B =>
              zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
                (tupleLinearMapAction
                  (B.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (r + 1) → F2))
                  (Fin.cons a x))) := by
          rw [hraw]
    _ = ∑ A : FullRowRankMap (Fin i.succ) (Fin r),
        ∑ Q : {Q : FullRowRankMap (Fin i.succ) (Fin (i.succ + 1)) //
          firstBasisVector i.succ ∉ Q.rowSpace},
          zoomLevel i.succ (((r + 1) + n) - i.succ) Fᵢ
            (tupleLinearMapAction
              (Q.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (i.succ + 1) → F2))
              (Fin.cons a
                (tupleLinearMapAction
                  (A : (Fin i.succ → F2) →ₗ[F2] (Fin r → F2)) x))) := by
          exact havoid.symm

/--
Weighted avoiding-side form of the Lemma 3.10 identity, with the normalization `β⁻¹` that appears
in the recursive `zoomLevel` sum.
-/
theorem inv_beta_succ_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ)
    (i : Fin r) (a : V) (x : HVertex (Fin r) V) :
    ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x) =
      ((beta i.succ i.succ : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin i.succ) (Fin r),
          ∑ Q : {Q : FullRowRankMap (Fin i.succ) (Fin (i.succ + 1)) //
            firstBasisVector i.succ ∉ Q.rowSpace},
            zoomLevel i.succ (((r + 1) + n) - i.succ)
              (recastTupleFunction (Nat.add_sub_of_le
                (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                  (Nat.le_add_right (r + 1) n))) F)
              (tupleLinearMapAction
                (Q.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (i.succ + 1) → F2))
                (Fin.cons a
                  (tupleLinearMapAction
                    (A : (Fin i.succ → F2) →ₗ[F2] (Fin r → F2)) x))) := by
  let avoidSum : ℝ :=
    ∑ A : FullRowRankMap (Fin i.succ) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin i.succ) (Fin (i.succ + 1)) //
        firstBasisVector i.succ ∉ Q.rowSpace},
        zoomLevel i.succ (((r + 1) + n) - i.succ)
          (recastTupleFunction (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
              (Nat.le_add_right (r + 1) n))) F)
          (tupleLinearMapAction
            (Q.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (i.succ + 1) → F2))
            (Fin.cons a
              (tupleLinearMapAction
                (A : (Fin i.succ → F2) →ₗ[F2] (Fin r → F2)) x)))
  have hbridge :
      (beta i.succ i.succ : ℝ) *
          zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x) =
        avoidSum := by
    exact beta_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq_tail_avoidFirst_sum
      F i a x
  have hb : (beta i.succ i.succ : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i.succ
  calc
    ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x)
        = ((beta i.succ i.succ : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
            ((beta i.succ i.succ : ℝ) *
              zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x)) := by
          field_simp [hb]
    _ = ((beta i.succ i.succ : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
        avoidSum := by
          rw [hbridge]

/--
Combined one-index Lemma 3.8 induction step after the lower recursive theorem
has been applied to the containing side.
-/
theorem inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_induction_step
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (j : Fin (r + 1)) (a : V) (x : HVertex (Fin (r + 1)) V)
    (hIH : ∀ A : FullRowRankMap (Fin j) (Fin (r + 1)),
      zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
        zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
          (tupleLinearMapAction
            (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
          ((beta j j : ℝ)⁻¹) *
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) :
    ((beta j.succ j.succ : ℝ)⁻¹) *
        (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
          zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x)) =
      ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x -
        ((beta j j : ℝ)⁻¹ * (beta j j : ℝ)⁻¹) *
          ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) +
        ((beta j.succ j.succ : ℝ)⁻¹ * (beta j.succ j.succ : ℝ)⁻¹) *
          lemma38CurrentAvoidingExpansion F j a x := by
  rw [mul_add]
  rw [inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_induction_step
    hF j a x hIH]
  rw [inv_beta_succ_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq]
  unfold lemma38CurrentAvoidingExpansion
  ring

/--
For positive indices, the avoid-first deficit produced by Lemma 3.8 at the lower rank is
exactly the current avoid-first expansion at the predecessor index.  This
is the local cancellation used by the telescoping sum.
-/
theorem lemma38_previousAvoidingLowerRaw_succ_eq_currentAvoidingExpansion
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (i : Fin r) (a : V) (x : HVertex (Fin (r + 1)) V) :
    let j : Fin (r + 1) := i.succ
    ((beta j j : ℝ)⁻¹ * (beta j j : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
          lemma38AvoidingLowerRaw F j a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) =
      ((beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹ *
          (beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹) *
        lemma38CurrentAvoidingExpansion F (Fin.castSucc i) a x := by
  classical
  dsimp
  unfold lemma38AvoidingLowerRaw lemma38CurrentAvoidingExpansion
  simp only [Fin.val_succ, Fin.val_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  let avoidFinset : Finset
      {Q : FullRowRankMap (Fin (↑i + 1)) (Fin ((↑i + 1) + 1)) //
        firstBasisVector (↑i + 1) ∉ Q.rowSpace} :=
    @Finset.univ
      {Q : FullRowRankMap (Fin (↑i + 1)) (Fin ((↑i + 1) + 1)) //
        firstBasisVector (↑i + 1) ∉ Q.rowSpace}
      fintypeRowSpaceAvoidsFirst
  have hraw :
      zoomLevelLowerRawAvoidingFirstBasis
          (lemma38RecastFunction F i.succ) (Fin.last (↑i + 1))
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
        avoidFinset.sum fun Q =>
          zoomLevel (↑i + 1)
            (((↑i + 1) + 1 + lemma38Tail r n i.succ) - (Fin.last (↑i + 1)))
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt (Fin.last (↑i + 1)).isLt)
                (Nat.le_add_right ((↑i + 1) + 1) (lemma38Tail r n i.succ))))
              (lemma38RecastFunction F i.succ))
            (tupleLinearMapAction Q.1
              (Fin.cons a
                (tupleLinearMapAction
                  (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))) := by
    unfold zoomLevelLowerRawAvoidingFirstBasis fullRowRankMapsAvoidingFirstBasisVector
    rw [← Finset.sum_subtype_eq_sum_filter]
    have hfin :
        Finset.subtype
            (fun Q : FullRowRankMap (Fin (↑i + 1)) (Fin ((↑i + 1) + 1)) =>
              firstBasisVector (↑i + 1) ∉ Q.rowSpace) Finset.univ =
          avoidFinset := by
      ext Q
      simp only [avoidFinset, Finset.mem_subtype, Finset.mem_univ]
    apply Finset.sum_congr hfin
    intro Q _
    simp only [Fin.val_last]
  calc
    zoomLevelLowerRawAvoidingFirstBasis (lemma38RecastFunction F i.succ)
        (Fin.last (↑i + 1))
        (Fin.cons a
          (tupleLinearMapAction
            (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))
        = avoidFinset.sum fun Q =>
            zoomLevel (↑i + 1)
              (((↑i + 1) + 1 + lemma38Tail r n i.succ) - (Fin.last (↑i + 1)))
              (recastTupleFunction (Nat.add_sub_of_le
                (Nat.le_trans (Nat.le_of_lt (Fin.last (↑i + 1)).isLt)
                  (Nat.le_add_right ((↑i + 1) + 1) (lemma38Tail r n i.succ))))
                (lemma38RecastFunction F i.succ))
              (tupleLinearMapAction Q.1
                (Fin.cons a
                  (tupleLinearMapAction
                    (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))) := hraw
    _ = ∑ Q : {Q : FullRowRankMap (Fin (↑i + 1)) (Fin ((↑i + 1) + 1)) //
          firstBasisVector (↑i + 1) ∉ Q.rowSpace},
        zoomLevel (↑i + 1) (((r + 1) + 1) + n - (↑i + 1))
          (recastTupleFunction (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (Fin.castSucc i).succ.isLt)
              (Nat.le_add_right ((r + 1) + 1) n))) F)
          (tupleLinearMapAction Q.1
            (Fin.cons a
              (tupleLinearMapAction
                (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))) := by
        simp only [avoidFinset]
        apply Finset.sum_congr rfl
        intro Q _
        unfold lemma38RecastFunction lemma38Tail
        exact zoomLevel_recastTupleFunction_recastTupleFunction_eq_of_tail_eq
          (r := ↑i + 1)
          (n₁ := ((↑i + 1) + 1 + (((r + 1) + n) - (↑i + 1))) - (↑i + 1))
          (n₂ := (((r + 1) + 1) + n) - (↑i + 1))
          (m := (↑i + 1) + 1 + (((r + 1) + n) - (↑i + 1)))
          (l := ((r + 1) + 1) + n)
          (V := V)
          (by omega)
          (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (Fin.last (↑i + 1)).isLt)
              (Nat.le_add_right ((↑i + 1) + 1) (((r + 1) + n) - (↑i + 1)))))
          (by omega)
          (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (Fin.castSucc i).succ.isLt)
              (Nat.le_add_right ((r + 1) + 1) n)))
          F
          (tupleLinearMapAction
            (Q.1 : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin ((↑i + 1) + 1) → F2))
            (Fin.cons a
              (tupleLinearMapAction
                (A : (Fin (↑i + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)))

/--
Summed successor form of the local cancellation: all positive previous-level
avoid-first deficits match the current avoid-first expansions one index lower.
-/
theorem sum_succ_lemma38PreviousAvoidingDeficit_eq_sum_castSucc_currentAvoidingExpansion
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    (∑ i : Fin r, lemma38PreviousAvoidingDeficit F i.succ a x) =
      ∑ i : Fin r,
        ((beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹ *
            (beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹) *
          lemma38CurrentAvoidingExpansion F (Fin.castSucc i) a x := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  simpa [lemma38PreviousAvoidingDeficit] using
    lemma38_previousAvoidingLowerRaw_succ_eq_currentAvoidingExpansion F i a x

/--
Combined weighted expansion of one positive lower summand after the row-space
split.  This combines the Lemma 3.9 and Lemma 3.10 identities in the form needed
for the Lemma 3.8 telescoping induction.
-/
theorem inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_eq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (i : Fin r) (a : V) (x : HVertex (Fin r) V) :
    ((beta i.succ i.succ : ℝ)⁻¹) *
        (zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) +
          zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x)) =
      ((beta i i : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin i) (Fin r),
          zoomLevel i.succ (((r + 1) + n) - i.succ)
            (recastTupleFunction (Nat.add_sub_of_le
              (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                (Nat.le_add_right (r + 1) n))) F)
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin r → F2)) x)) +
      ((beta i.succ i.succ : ℝ)⁻¹ * (beta i.succ i.succ : ℝ)⁻¹) *
        ∑ A : FullRowRankMap (Fin i.succ) (Fin r),
          ∑ Q : {Q : FullRowRankMap (Fin i.succ) (Fin (i.succ + 1)) //
            firstBasisVector i.succ ∉ Q.rowSpace},
            zoomLevel i.succ (((r + 1) + n) - i.succ)
              (recastTupleFunction (Nat.add_sub_of_le
                (Nat.le_trans (Nat.le_of_lt i.succ.isLt)
                  (Nat.le_add_right (r + 1) n))) F)
              (tupleLinearMapAction
                (Q.1 : (Fin i.succ → F2) →ₗ[F2] (Fin (i.succ + 1) → F2))
                (Fin.cons a
                  (tupleLinearMapAction
                    (A : (Fin i.succ → F2) →ₗ[F2] (Fin r → F2)) x))) := by
  rw [mul_add]
  rw [inv_beta_succ_mul_zoomLevelLowerRawContainingFirstBasis_succ_cons_eq hF]
  rw [inv_beta_succ_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq]

/--
Summed form of the combined expansion over the non-final positive lower indices.
This is the block that telescopes in the inductive proof of Lemma 3.8.
-/
theorem sum_castSucc_inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_eq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    (∑ i : Fin r,
      let j : Fin (r + 1) := Fin.castSucc i
      ((beta j.succ j.succ : ℝ)⁻¹) *
        (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
          zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x))) =
      ∑ i : Fin r,
        let j : Fin (r + 1) := Fin.castSucc i
        ((beta j j : ℝ)⁻¹) *
          ∑ A : FullRowRankMap (Fin j) (Fin (r + 1)),
            zoomLevel j.succ ((((r + 1) + 1) + n) - j.succ)
              (recastTupleFunction (Nat.add_sub_of_le
                (Nat.le_trans (Nat.le_of_lt j.succ.isLt)
                  (Nat.le_add_right ((r + 1) + 1) n))) F)
              (Fin.cons a
                (tupleLinearMapAction
                  (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) +
        ((beta j.succ j.succ : ℝ)⁻¹ * (beta j.succ j.succ : ℝ)⁻¹) *
          ∑ A : FullRowRankMap (Fin j.succ) (Fin (r + 1)),
            ∑ Q : {Q : FullRowRankMap
                (Fin j.succ) (Fin (j.succ + 1)) //
              firstBasisVector j.succ ∉ Q.rowSpace},
              zoomLevel j.succ ((((r + 1) + 1) + n) - j.succ)
                (recastTupleFunction (Nat.add_sub_of_le
                  (Nat.le_trans (Nat.le_of_lt j.succ.isLt)
                    (Nat.le_add_right ((r + 1) + 1) n))) F)
                (tupleLinearMapAction
                  (Q.1 : (Fin j.succ → F2) →ₗ[F2] (Fin (j.succ + 1) → F2))
                  (Fin.cons a
                    (tupleLinearMapAction
                      (A : (Fin j.succ → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))) := by
  apply Finset.sum_congr rfl
  intro i _
  exact inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_eq hF (Fin.castSucc i) a x

/-- The zeroth lower avoiding-side summand is exactly the global mean. -/
theorem zoomLevelLowerRawAvoidingFirstBasis_zero {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    zoomLevelLowerRawAvoidingFirstBasis F (0 : Fin (r + 1)) x = Probability.avg F := by
  classical
  let M₀ : FullRowRankMap (Fin 0) (Fin (r + 1)) :=
    finPrefixFullRowRankMap (Nat.zero_le (r + 1))
  have hM₀_mem : M₀ ∈ fullRowRankMapsAvoidingFirstBasisVector 0 r := by
    exact mem_fullRowRankMapsAvoidingFirstBasisVector.mpr
      (firstBasisVector_notMem_rowSpace_finZero M₀)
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
  unfold zoomLevelLowerRawAvoidingFirstBasis
  calc
    (fullRowRankMapsAvoidingFirstBasisVector 0 r).sum (fun M =>
        zoomLevel 0 (((r + 1) + n) - (0 : Fin (r + 1)))
          (recastTupleFunction (Nat.add_sub_of_le
            (Nat.le_trans (Nat.le_of_lt (0 : Fin (r + 1)).isLt)
              (Nat.le_add_right (r + 1) n))) F)
          (tupleLinearMapAction (M : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))
        = (fullRowRankMapsAvoidingFirstBasisVector 0 r).sum (fun _ => Probability.avg F) := by
          apply Finset.sum_congr rfl
          intro M _hM
          exact hconst M
    _ = Probability.avg F := by
          exact Finset.sum_eq_single M₀
            (by
              intro M _ hM
              exact False.elim (hM (Subsingleton.elim M M₀)))
            (by
              intro hM₀
              exact False.elim (hM₀ hM₀_mem))

/-- The zeroth previous-level avoid-first deficit is the global mean of `F`. -/
theorem lemma38PreviousAvoidingDeficit_zero_eq_avg
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    lemma38PreviousAvoidingDeficit F (0 : Fin (r + 1)) a x = Probability.avg F := by
  classical
  unfold lemma38PreviousAvoidingDeficit lemma38AvoidingLowerRaw
  simp only [Fin.val_zero]
  have hbeta : (beta 0 0 : ℝ) = 1 := by
    rw [beta_eq_prod 0 0 le_rfl]
    simp
  rw [hbeta]
  simp only [inv_one, one_mul]
  let A₀ : FullRowRankMap (Fin 0) (Fin (r + 1)) :=
    finPrefixFullRowRankMap (Nat.zero_le (r + 1))
  calc
    (∑ A : FullRowRankMap (Fin 0) (Fin (r + 1)),
      zoomLevelLowerRawAvoidingFirstBasis (lemma38RecastFunction F 0) (Fin.last 0)
        (Fin.cons a
          (tupleLinearMapAction
            (A : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)))
        = ∑ _A : FullRowRankMap (Fin 0) (Fin (r + 1)), Probability.avg F := by
          apply Finset.sum_congr rfl
          intro A _
          calc
            zoomLevelLowerRawAvoidingFirstBasis (lemma38RecastFunction F 0) (Fin.last 0)
                (Fin.cons a
                  (tupleLinearMapAction
                    (A : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))
                = Probability.avg (lemma38RecastFunction F 0) := by
                  change zoomLevelLowerRawAvoidingFirstBasis (lemma38RecastFunction F 0)
                    (0 : Fin 1)
                    (Fin.cons a
                      (tupleLinearMapAction
                        (A : (Fin 0 → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
                      Probability.avg (lemma38RecastFunction F 0)
                  exact zoomLevelLowerRawAvoidingFirstBasis_zero
                    (lemma38RecastFunction F 0) _
            _ = Probability.avg F := by
                  exact avg_recastTupleFunction _ F
    _ = Probability.avg F := by
          exact Finset.sum_eq_single A₀
            (by
              intro A _ hA
              exact False.elim (hA (Subsingleton.elim A A₀)))
            (by
              intro hA₀
              exact False.elim (hA₀ (Finset.mem_univ A₀)))

/--
Full previous-deficit telescoping identity: the zeroth previous deficit leaves
`avg F`, and the positive previous deficits become current avoid expansions.
-/
theorem sum_lemma38PreviousAvoidingDeficit_eq_avg_add_sum_currentAvoidingExpansion
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    (∑ j : Fin (r + 1), lemma38PreviousAvoidingDeficit F j a x) =
      Probability.avg F +
        ∑ i : Fin r,
          ((beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹ *
              (beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹) *
            lemma38CurrentAvoidingExpansion F (Fin.castSucc i) a x := by
  rw [Fin.sum_univ_succ]
  rw [lemma38PreviousAvoidingDeficit_zero_eq_avg]
  rw [sum_succ_lemma38PreviousAvoidingDeficit_eq_sum_castSucc_currentAvoidingExpansion]

/--
Summed induction-step telescope for Lemma 3.8.  After summing over all lower
indices, the previous avoid-first deficits cancel all non-final current
avoid-first expansions; only the final current expansion remains.
-/
theorem sum_inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_induction_telescope
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin (r + 1)) V)
    (hIH : ∀ j : Fin (r + 1), ∀ A : FullRowRankMap (Fin j) (Fin (r + 1)),
      zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
        zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
          (tupleLinearMapAction
            (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
          ((beta j j : ℝ)⁻¹) *
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) :
    (∑ j : Fin (r + 1),
      ((beta j.succ j.succ : ℝ)⁻¹) *
        (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
          zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x))) =
      (∑ j : Fin (r + 1),
        ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x) -
        Probability.avg F +
        ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹ *
            (beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
          lemma38CurrentAvoidingExpansion F (Fin.last r) a x := by
  classical
  let lower : Fin (r + 1) → ℝ := fun j =>
    ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x
  let previous : Fin (r + 1) → ℝ := fun j =>
    lemma38PreviousAvoidingDeficit F j a x
  let current : Fin (r + 1) → ℝ := fun j =>
    ((beta j.succ j.succ : ℝ)⁻¹ * (beta j.succ j.succ : ℝ)⁻¹) *
      lemma38CurrentAvoidingExpansion F j a x
  have hpoint : ∀ j : Fin (r + 1),
      ((beta j.succ j.succ : ℝ)⁻¹) *
          (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
            zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x)) =
        lower j - previous j + current j := by
    intro j
    unfold lower previous current lemma38PreviousAvoidingDeficit
    rw [inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_induction_step hF j a x
      (hIH j)]
  have hprevious :
      (∑ j : Fin (r + 1), previous j) =
        Probability.avg F + ∑ i : Fin r, current (Fin.castSucc i) := by
    simpa [previous, current] using
      sum_lemma38PreviousAvoidingDeficit_eq_avg_add_sum_currentAvoidingExpansion F a x
  have hcurrent :
      (∑ j : Fin (r + 1), current j) =
        (∑ i : Fin r, current (Fin.castSucc i)) + current (Fin.last r) := by
    rw [Fin.sum_univ_castSucc]
  calc
    (∑ j : Fin (r + 1),
      ((beta j.succ j.succ : ℝ)⁻¹) *
        (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
          zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x)))
        = (∑ j : Fin (r + 1), (lower j - previous j + current j)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact hpoint j
    _ = (∑ j : Fin (r + 1), lower j) -
          (∑ j : Fin (r + 1), previous j) +
        (∑ j : Fin (r + 1), current j) := by
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin (r + 1), lower j) - Probability.avg F + current (Fin.last r) := by
          rw [hprevious, hcurrent]
          ring

/--
TR18-006 Lemma 3.8, base case `r = 0`: fixing the first coordinate leaves only
the zeroth avoid-side lower raw summand, which is the global mean of `F`.
-/
theorem zoomLevel_one_cons_eq_zoomLevel_zero_consZoomRestriction_sub_avoiding_zero
    {n : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (1 + n)) V → ℝ) (a : V) (x : HVertex (Fin 0) V) :
    zoomLevel 1 n F (Fin.cons a x) =
      zoomLevel 0 n (consZoomRestriction F a) x -
        ((beta (0 : Fin 1) (0 : Fin 1) : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F (0 : Fin 1) (Fin.cons a x) := by
  rw [zoomLevel_one]
  rw [zoomInDensity_consZoomRestriction]
  rw [zoomInDensity_zero]
  rw [zoomLevel_zero]
  rw [zoomLevelLowerRawAvoidingFirstBasis_zero]
  have hbeta : (beta (0 : Fin 1) (0 : Fin 1) : ℝ) = 1 := by
    change (beta 0 0 : ℝ) = 1
    rw [beta_eq_prod 0 0 le_rfl]
    simp
  rw [hbeta]
  ring

/--
The fixed-first-coordinate recursion with the zeroth summand evaluated and the
remaining lower summands indexed by positive rows.
-/
theorem zoomLevel_succ_cons_rowSpaceSplit_zero_succ {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (a : V) (x : HVertex (Fin r) V) :
    zoomLevel (r + 1) n F (Fin.cons a x) =
      zoomInDensity (consZoomRestriction F a) x - Probability.avg F -
        ∑ i : Fin r,
          ((beta i.succ i.succ : ℝ)⁻¹) *
            (zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a x) +
              zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a x)) := by
  rw [zoomLevel_succ_cons_lowerRaw_rowSpaceSplit]
  rw [Fin.sum_univ_succ]
  have hbeta00 : (beta (0 : Fin (r + 1)) (0 : Fin (r + 1)) : ℝ) = 1 := by
    change (beta 0 0 : ℝ) = 1
    rw [beta_eq_prod 0 0 le_rfl]
    simp
  rw [zoomLevelLowerRawContainingFirstBasis_zero]
  rw [zoomLevelLowerRawAvoidingFirstBasis_zero]
  rw [hbeta00]
  simp
  ring

/--
The positive-index split with the final positive lower summand separated.  This
is the summation shape needed for the Lemma 3.8 induction: the `castSucc`
summands telescope, while the `Fin.last` avoid-side term remains.
-/
theorem zoomLevel_succ_succ_cons_rowSpaceSplit_zero_succ_castSucc_last
    {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    zoomLevel ((r + 1) + 1) n F (Fin.cons a x) =
      zoomInDensity (consZoomRestriction F a) x - Probability.avg F -
        ∑ i : Fin r,
          ((beta (Fin.castSucc i).succ (Fin.castSucc i).succ : ℝ)⁻¹) *
            (zoomLevelLowerRawContainingFirstBasis F (Fin.castSucc i).succ (Fin.cons a x) +
              zoomLevelLowerRawAvoidingFirstBasis F (Fin.castSucc i).succ (Fin.cons a x)) -
        ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
          (zoomLevelLowerRawContainingFirstBasis F (Fin.last r).succ (Fin.cons a x) +
            zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r).succ (Fin.cons a x)) := by
  rw [zoomLevel_succ_cons_rowSpaceSplit_zero_succ]
  rw [Fin.sum_univ_castSucc]
  ring

/--
The final current avoid-first expansion is the final avoiding lower raw summand
with one beta normalization.  This is the last uncancelled term in Lemma 3.8.
-/
theorem lemma38_finalCurrentAvoidingExpansion_eq_inv_beta_finalAvoidingLowerRaw
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ)
    (a : V) (x : HVertex (Fin (r + 1)) V) :
    ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹ *
        (beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
      lemma38CurrentAvoidingExpansion F (Fin.last r) a x =
      ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
        zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r).succ (Fin.cons a x) := by
  unfold lemma38CurrentAvoidingExpansion
  exact (inv_beta_succ_mul_zoomLevelLowerRawAvoidingFirstBasis_succ_cons_eq
    F (Fin.last r) a x).symm

/--
TR18-006 Lemma 3.8 induction step: after fixing the first coordinate, the next
zoom level is the zoom level of the restricted function minus the final
avoid-first lower summand.
-/
theorem zoomLevel_succ_succ_cons_eq_zoomLevel_succ_consZoomRestriction_sub_finalAvoiding
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (((r + 1) + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin (r + 1)) V)
    (hIH : ∀ j : Fin (r + 1), ∀ A : FullRowRankMap (Fin j) (Fin (r + 1)),
      zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
          (Fin.cons a
            (tupleLinearMapAction
              (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
        zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
          (tupleLinearMapAction
            (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
          ((beta j j : ℝ)⁻¹) *
            lemma38AvoidingLowerRaw F j a
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) :
    zoomLevel ((r + 1) + 1) n F (Fin.cons a x) =
      zoomLevel (r + 1) n (consZoomRestriction F a) x -
        ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r).succ (Fin.cons a x) := by
  calc
    zoomLevel ((r + 1) + 1) n F (Fin.cons a x)
        = zoomInDensity (consZoomRestriction F a) x - Probability.avg F -
          ∑ j : Fin (r + 1),
            ((beta j.succ j.succ : ℝ)⁻¹) *
              (zoomLevelLowerRawContainingFirstBasis F j.succ (Fin.cons a x) +
                zoomLevelLowerRawAvoidingFirstBasis F j.succ (Fin.cons a x)) := by
          exact zoomLevel_succ_cons_rowSpaceSplit_zero_succ F a x
    _ = zoomInDensity (consZoomRestriction F a) x - Probability.avg F -
          ((∑ j : Fin (r + 1),
            ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x) -
            Probability.avg F +
            ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹ *
                (beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
              lemma38CurrentAvoidingExpansion F (Fin.last r) a x) := by
          rw [sum_inv_beta_succ_mul_lowerRaw_rowSpaceSplit_succ_cons_induction_telescope
            hF a x hIH]
    _ = zoomInDensity (consZoomRestriction F a) x -
          (∑ j : Fin (r + 1),
            ((beta j j : ℝ)⁻¹) * zoomLevelLowerRaw (consZoomRestriction F a) j x) -
          ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹ *
              (beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
            lemma38CurrentAvoidingExpansion F (Fin.last r) a x := by
          ring
    _ = zoomLevel (r + 1) n (consZoomRestriction F a) x -
          ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹ *
              (beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
            lemma38CurrentAvoidingExpansion F (Fin.last r) a x := by
          rw [zoomLevel_succ_lowerRaw]
    _ = zoomLevel (r + 1) n (consZoomRestriction F a) x -
        ((beta (Fin.last r).succ (Fin.last r).succ : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r).succ (Fin.cons a x) := by
          rw [lemma38_finalCurrentAvoidingExpansion_eq_inv_beta_finalAvoidingLowerRaw]

/--
TR18-006 Lemma 3.8: fixing the first coordinate lowers the zoom level by one, leaving only the
final avoid-first lower summand as the correction term. For basis-invariant `F`,
`zoomLevel (r + 1) n F (a, x) = zoomLevel r n (consZoomRestriction F a) x - β_{r,r}⁻¹ · E`,
where `E` is the avoiding part of the `d = r` lower summand at `(a, x)`.
-/
theorem zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin r) V) :
    zoomLevel (r + 1) n F (Fin.cons a x) =
      zoomLevel r n (consZoomRestriction F a) x -
        ((beta (Fin.last r) (Fin.last r) : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r) (Fin.cons a x) := by
  let P : ℕ → Prop := fun r =>
    ∀ (n : ℕ) (F : HVertex (Fin ((r + 1) + n)) V → ℝ), BasisInvariant F →
      ∀ x : HVertex (Fin r) V,
        zoomLevel (r + 1) n F (Fin.cons a x) =
          zoomLevel r n (consZoomRestriction F a) x -
            ((beta (Fin.last r) (Fin.last r) : ℝ)⁻¹) *
              zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r) (Fin.cons a x)
  revert n F hF x
  change P r
  refine Nat.strong_induction_on r ?_
  intro r ih
  unfold P at ih ⊢
  intro n F hF x
  cases r with
  | zero =>
      exact zoomLevel_one_cons_eq_zoomLevel_zero_consZoomRestriction_sub_avoiding_zero F a x
  | succ r =>
      have hIH : ∀ j : Fin (r + 1), ∀ A : FullRowRankMap (Fin j) (Fin (r + 1)),
          zoomLevel j.succ (lemma38Tail r n j) (lemma38RecastFunction F j)
              (Fin.cons a
                (tupleLinearMapAction
                  (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
            zoomLevel j (lemma38Tail r n j) (lemma38RestrictedFunction F j a)
              (tupleLinearMapAction
                (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) -
              ((beta j j : ℝ)⁻¹) *
                lemma38AvoidingLowerRaw F j a
                  (tupleLinearMapAction
                    (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
        intro j A
        have hFj : BasisInvariant (lemma38RecastFunction F j) := by
          unfold lemma38RecastFunction
          exact recastTupleFunction_basisInvariant _ hF
        have hrec := ih (j : ℕ) j.isLt (n := lemma38Tail r n j)
          (F := lemma38RecastFunction F j) hFj
          (tupleLinearMapAction
            (A : (Fin j → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)
        simpa [lemma38RestrictedFunction, lemma38AvoidingLowerRaw, Fin.val_last] using hrec
      have hstep :=
        zoomLevel_succ_succ_cons_eq_zoomLevel_succ_consZoomRestriction_sub_finalAvoiding
          hF a x hIH
      simpa [Fin.val_last, Fin.val_succ] using hstep

/--
The full-row-rank map `F₂^d → F₂^r` obtained by deleting the first ambient column of `A`; it has
full row rank because the row space of `A` avoids the first basis vector.
-/
def tailFullRowRankMapOfFirstBasisNotMem {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin (r + 1))) (hA : firstBasisVector r ∉ A.rowSpace) :
    FullRowRankMap (Fin d) (Fin r) where
  val :=
    { toFun := fun c => consTailPart r ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) c)
      map_add' := by
        intro c e
        ext i
        simp [consTailPart, map_add]
      map_smul' := by
        intro a c
        ext i
        simp [consTailPart, map_smul] }
  property := by
    intro c e htail
    have htail_zero :
        tailProjection r
          (((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e))) = 0 := by
      ext i
      have hi := congr_fun htail i
      simp [tailProjection, consTailPart, map_sub] at hi ⊢
      rw [hi, sub_self]
    have hrow_eq := (tailProjection_eq_zero_iff r
      ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e))).mp htail_zero
    by_cases hcoeff :
        ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e)) 0 = 0
    · have hzero :
          (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e) = 0 := by
        rw [hrow_eq, hcoeff]
        ext i
        simp [firstBasisVector]
      have hsub : c - e = 0 := by
        apply A.2
        rw [map_zero]
        exact hzero
      exact sub_eq_zero.mp hsub
    · have hscaled_mem :
          ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e)) 0 •
            firstBasisVector r ∈ A.rowSpace := by
        rw [← hrow_eq]
        exact ⟨c - e, rfl⟩
      have hfirst_mem : firstBasisVector r ∈ A.rowSpace := by
        have h :=
          A.rowSpace.smul_mem
            (((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (c - e)) 0)⁻¹
            hscaled_mem
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at h
      exact False.elim (hA hfirst_mem)

/--
When the first ambient column can be deleted without losing row rank, the action
on `(a,y)` is a coordinatewise translation of the tail action.
-/
theorem tupleLinearMapAction_cons_eq_shift_add_tail {d r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap (Fin d) (Fin (r + 1))) (hA : firstBasisVector r ∉ A.rowSpace)
    (a : V) (y : HVertex (Fin r) V) :
    tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a y) =
      fun i : Fin d =>
        ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Pi.single i 1)) 0 • a +
          tupleLinearMapAction
            ((tailFullRowRankMapOfFirstBasisNotMem A hA) :
              (Fin d → F2) →ₗ[F2] (Fin r → F2)) y i := by
  ext i
  unfold tupleLinearMapAction
  rw [frequencyCombination_cons]
  rfl

/--
If the row space avoids the first basis vector, averaging after applying the map
to `(a,y)` is just the global average on the output coordinates.
-/
theorem avg_tupleLinearMapAction_cons_of_firstBasis_notMem {d r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap (Fin d) (Fin (r + 1))) (hA : firstBasisVector r ∉ A.rowSpace)
    (a : V) (G : HVertex (Fin d) V → ℝ) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      G (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a y))) =
      Probability.avg G := by
  let shift : HVertex (Fin d) V :=
    fun i => ((A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Pi.single i 1)) 0 • a
  let B := tailFullRowRankMapOfFirstBasisNotMem A hA
  calc
    Probability.avg (fun y : HVertex (Fin r) V =>
      G (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a y)))
        = Probability.avg (fun y : HVertex (Fin r) V =>
            G (fun i : Fin d =>
              shift i +
                tupleLinearMapAction (B : (Fin d → F2) →ₗ[F2] (Fin r → F2)) y i)) := by
          congr 1
          funext y
          congr 1
          exact tupleLinearMapAction_cons_eq_shift_add_tail A hA a y
    _ = Probability.avg (fun z : HVertex (Fin d) V => G (fun i : Fin d => shift i + z i)) := by
          exact FullRowRankMap.avg_tupleLinearMapAction B
            (fun z : HVertex (Fin d) V => G (fun i : Fin d => shift i + z i))
    _ = Probability.avg G := by
          exact avg_tuple_add_left shift G

/--
Mean-zero consequence of deleting the first column: positive zoom levels still
average to zero after applying such a map to `(a,y)`.
-/
theorem avg_zoomLevel_tupleLinearMapAction_cons_of_firstBasis_notMem_general
    {d r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (d + n)) V → ℝ)
    (A : FullRowRankMap (Fin d) (Fin (r + 1))) (hA : firstBasisVector r ∉ A.rowSpace)
    (a : V) (hd : 0 < d) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevel d n F
        (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
          (Fin.cons a y))) = 0 := by
  rw [avg_tupleLinearMapAction_cons_of_firstBasis_notMem A hA a (zoomLevel d n F)]
  exact avg_zoomLevel_eq_zero_of_pos F hd

/--
Any finite family of maps whose row spaces avoid the first basis vector has zero
average contribution.  This is the summation form used after splitting the
matrix family in TR18-006 Lemma 3.14.
-/
theorem avg_sum_zoomLevel_tupleLinearMapAction_cons_firstBasis_notMem_eq_zero
    {d r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (d + n)) V → ℝ) (a : V) (hd : 0 < d)
    (As : Finset (FullRowRankMap (Fin d) (Fin (r + 1))))
    (hAs : ∀ A ∈ As, firstBasisVector r ∉ A.rowSpace) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      As.sum fun A =>
        zoomLevel d n F
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a y))) = 0 := by
  classical
  revert hAs
  induction As using Finset.induction_on with
  | empty =>
      intro hAs
      simp [Probability.avg]
  | insert A As hA_notin ih =>
      intro hAs
      have hA : firstBasisVector r ∉ A.rowSpace := hAs A (Finset.mem_insert_self A As)
      have hAs' : ∀ B ∈ As, firstBasisVector r ∉ B.rowSpace := by
        intro B hB
        exact hAs B (Finset.mem_insert_of_mem hB)
      calc
        Probability.avg (fun y : HVertex (Fin r) V =>
          (insert A As).sum fun B =>
            zoomLevel d n F
              (tupleLinearMapAction (B : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
                (Fin.cons a y)))
            = Probability.avg (fun y : HVertex (Fin r) V =>
                zoomLevel d n F
                  (tupleLinearMapAction
                    (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a y)) +
                As.sum fun B =>
                  zoomLevel d n F
                    (tupleLinearMapAction
                      (B : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a y))) := by
              congr 1
              funext y
              rw [Finset.sum_insert hA_notin]
        _ = 0 := by
              rw [Probability.avg_add]
              rw [avg_zoomLevel_tupleLinearMapAction_cons_of_firstBasis_notMem_general F A hA a hd]
              rw [ih hAs']
              ring

/--
The avoiding part of the matrix family has zero average: for `d > 0`, the average over `y` of the
sum, over full-row-rank maps `M` whose row space avoids `e₁`, of `zoomLevel d n F (M (a, y))` is
zero.
-/
theorem avg_sum_zoomLevel_tupleLinearMapAction_cons_avoidingFirstBasis_eq_zero
    {d r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (d + n)) V → ℝ) (a : V) (hd : 0 < d) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      (fullRowRankMapsAvoidingFirstBasisVector d r).sum fun A =>
        zoomLevel d n F
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a y))) = 0 := by
  exact avg_sum_zoomLevel_tupleLinearMapAction_cons_firstBasis_notMem_eq_zero
    F a hd (fullRowRankMapsAvoidingFirstBasisVector d r) (fun A hA => by
      exact (mem_fullRowRankMapsAvoidingFirstBasisVector.mp hA))

/--
Every positive lower avoiding-side raw summand has zero average after fixing the
first coordinate.
-/
theorem avg_zoomLevelLowerRawAvoidingFirstBasis_cons_eq_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (d : Fin (r + 1)) (a : V)
    (hd : 0 < d) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevelLowerRawAvoidingFirstBasis F d (Fin.cons a y)) = 0 := by
  exact avg_sum_zoomLevel_tupleLinearMapAction_cons_avoidingFirstBasis_eq_zero
    (recastTupleFunction (Nat.add_sub_of_le
      (Nat.le_trans (Nat.le_of_lt d.isLt)
        (Nat.le_add_right (r + 1) n))) F) a hd

/--
The positive-index avoiding part of the recursive sum has zero average.  The
index is written as `i.succ` to exclude exactly the zeroth summand.
-/
theorem avg_sum_succ_zoomLevelLowerRawAvoidingFirstBasis_cons_eq_zero
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (a : V) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      ∑ i : Fin r,
        ((beta i.succ i.succ : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a y)) = 0 := by
  classical
  rw [Probability.avg_sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Probability.avg_mul_left]
  rw [avg_zoomLevelLowerRawAvoidingFirstBasis_cons_eq_zero F i.succ a (by simp)]
  ring

/--
TR18-006 Lemma 3.14, one fixed coordinate: after fixing the first coordinate,
averaging a positive remaining zoom level over the free coordinates vanishes.
-/
theorem avg_zoomLevel_succ_cons_eq_zero_of_pos {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (hr : 0 < r) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevel (r + 1) n F (Fin.cons a y)) = 0 := by
  rw [show (fun y : HVertex (Fin r) V =>
      zoomLevel (r + 1) n F (Fin.cons a y)) =
        fun y : HVertex (Fin r) V =>
          zoomLevel r n (consZoomRestriction F a) y -
            ((beta (Fin.last r) (Fin.last r) : ℝ)⁻¹) *
              zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r) (Fin.cons a y) from by
    funext y
    exact zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding hF a y]
  rw [Probability.avg_sub]
  rw [avg_zoomLevel_eq_zero_of_pos (consZoomRestriction F a) hr]
  rw [Probability.avg_mul_left]
  have hlast_pos : 0 < (Fin.last r : ℕ) := by
    simpa using hr
  rw [avg_zoomLevelLowerRawAvoidingFirstBasis_cons_eq_zero F (Fin.last r) a hlast_pos]
  ring

/--
After averaging the fixed-first-coordinate recursion, the positive avoiding-side
terms vanish.  The remaining positive lower terms are exactly the containing
row-space part that participates in the Lemma 3.8 telescoping cancellation.
-/
theorem avg_zoomLevel_succ_cons_rowSpaceSplit_containingOnly
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ((r + 1) + n)) V → ℝ) (a : V) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevel (r + 1) n F (Fin.cons a y)) =
      Probability.avg (fun y : HVertex (Fin r) V =>
        zoomInDensity (consZoomRestriction F a) y) - Probability.avg F -
        Probability.avg (fun y : HVertex (Fin r) V =>
          ∑ i : Fin r,
            ((beta i.succ i.succ : ℝ)⁻¹) *
              zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a y)) := by
  classical
  have : Nonempty (HVertex (Fin r) V) := ⟨fun _ => 0⟩
  let containingSum : HVertex (Fin r) V → ℝ := fun y =>
    ∑ i : Fin r,
      ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a y)
  let avoidingSum : HVertex (Fin r) V → ℝ := fun y =>
    ∑ i : Fin r,
      ((beta i.succ i.succ : ℝ)⁻¹) *
        zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a y)
  have hsplit : ∀ y : HVertex (Fin r) V,
      (∑ i : Fin r,
        ((beta i.succ i.succ : ℝ)⁻¹) *
          (zoomLevelLowerRawContainingFirstBasis F i.succ (Fin.cons a y) +
            zoomLevelLowerRawAvoidingFirstBasis F i.succ (Fin.cons a y))) =
        containingSum y + avoidingSum y := by
    intro y
    unfold containingSum avoidingSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have havoid : Probability.avg avoidingSum = 0 := by
    exact avg_sum_succ_zoomLevelLowerRawAvoidingFirstBasis_cons_eq_zero F a
  calc
    Probability.avg (fun y : HVertex (Fin r) V =>
        zoomLevel (r + 1) n F (Fin.cons a y))
        = Probability.avg (fun y : HVertex (Fin r) V =>
            zoomInDensity (consZoomRestriction F a) y - Probability.avg F -
              (containingSum y + avoidingSum y)) := by
          apply Probability.avg_eq_of_const
          intro y
          rw [zoomLevel_succ_cons_rowSpaceSplit_zero_succ]
          rw [hsplit y]
    _ = Probability.avg (fun y : HVertex (Fin r) V =>
          zoomInDensity (consZoomRestriction F a) y) - Probability.avg F -
        Probability.avg containingSum := by
          rw [Probability.avg_sub]
          rw [Probability.avg_sub]
          rw [Probability.avg_const]
          rw [Probability.avg_add]
          rw [havoid]
          ring

/--
The avoid-first case of TR18-006 Lemma 3.14: for basis-invariant `F`, `r > 0`, and every
full-row-rank map `A : F₂^r → F₂^(r+1)` whose row space avoids `e₁`, the average over `y` of
`zoomLevel r n F (A (a, y))` vanishes. The proof replaces `A` by its semi-diagonal representative,
which only translates the free coordinates.
-/
theorem avg_zoomLevel_tupleLinearMapAction_cons_of_firstBasis_notMem {r n : ℕ}
    {V : Type u} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin r) (Fin (r + 1))) (hA : firstBasisVector r ∉ A.rowSpace)
    (a : V) (hr : 0 < r) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevel r n F
        (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
          (Fin.cons a y))) = 0 := by
  classical
  let G : HVertex (Fin r) V → ℝ := zoomLevel r n F
  have hG : BasisInvariant G := zoomLevel_basisInvariant hF
  let S : FullRowRankMap (Fin r) (Fin (r + 1)) :=
    semiDiagonalFullRowRankMap A.rowSpace
      (by simpa using FullRowRankMap.finrank_rowSpace A) hA
  have hreplace :
      Probability.avg (fun y : HVertex (Fin r) V =>
        G (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
          (Fin.cons a y))) =
        Probability.avg (fun y : HVertex (Fin r) V =>
          G (tupleLinearMapAction (S : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a y))) := by
    apply Probability.avg_eq_of_const
    intro y
    exact basisInvariant_tupleLinearMapAction_semiDiagonalReplacement hG A hA (Fin.cons a y)
  calc
    Probability.avg (fun y : HVertex (Fin r) V =>
      zoomLevel r n F
        (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
          (Fin.cons a y)))
        = Probability.avg (fun y : HVertex (Fin r) V =>
            G (tupleLinearMapAction (S : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Fin.cons a y))) := by
          exact hreplace
    _ = Probability.avg G := by
          exact avg_tupleLinearMapAction_semiDiagonalFullRowRankMap_cons
            A.rowSpace (by simpa using FullRowRankMap.finrank_rowSpace A) hA a G
    _ = 0 := by
          exact avg_zoomLevel_eq_zero_of_pos F hr

end Grassmann.Pseudorandom
