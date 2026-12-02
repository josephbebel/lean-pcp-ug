import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PCP.Composition.Soundness
import Probability.Events.FiniteField
import PCP.Polynomial.SchwartzZippel
import PCP.MRAlmostLinear.Curve.Interpolation
import PCP.HarshaSudan.GapPCS.Circuit
import Probability.Average.Lemmas

/-!
# Clause-surface sampling

This file proves the distributional fact used in Section 6.1 of Ben-Sasson–Sudan–Vadhan–Wigderson
(BSVW03). The queries of one Harsha–Sudan constraint lie on a union of `m + 7` affine lines.
Interpolating their origins and directions in a new coordinate `u` produces a ruled surface
`Qₓ(u,v)`. At the tag of the selector line `v ↦ Fin.cons v x` (the line in the node-selector
coordinate), the map `(v,x) ↦ Qₓ(u,v)` is the coordinate splitting `Fin.cons v x`.

Consequently the determinant of its linear part is a polynomial in `u` that is not identically
zero. Except at at most `(m + 1) * (m + 6)` values of `u`, the map `(v,x) ↦ Qₓ(u,v)` is an affine
bijection, so a uniform point on a uniformly selected constraint surface is exactly uniform after
conditioning on such a `u` (`clauseSurface_eventProb_sub_uniform_abs_le`).
-/

namespace PCP.BSVW03
section

open scoped BigOperators

noncomputable section

/-- The lines occurring in one Harsha–Sudan constraint: the selector line `v ↦ Fin.cons v x`, six
transformed-point lines, and one coordinate-update line for each block coordinate. -/
abbrev ClauseSurfaceLine (m : ℕ) : Type := Unit ⊕ Fin 6 ⊕ Fin m

/-- The affine line containing a Harsha–Sudan query slot. -/
def clauseSurfaceQueryLine {m h : ℕ} : PCP.HarshaSudan.QueryIdx m h → ClauseSurfaceLine m
  | Sum.inl _ => Sum.inl ()
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr (Sum.inl (j, _))) => Sum.inr (Sum.inr j)
  | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inl ()

/-- The parameter of a query on its affine line. -/
def clauseSurfaceQueryParam {F : Type*} [Field F] {m h : ℕ}
    (fs : Fin (m + 2) → F) (hs : Fin h → F) (x : Fin m → F) :
    PCP.HarshaSudan.QueryIdx m h → F
  | Sum.inl i => fs i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl (j, l))) => hs l - x j
  | Sum.inr (Sum.inr (Sum.inr _)) => fs 0

/-- The origin of a line in the structured constraint query family. -/
def clauseSurfaceLineBase {F : Type*} [Field F] (m : ℕ)
    (fs : Fin (m + 2) → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) : ClauseSurfaceLine m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 0 x
  | Sum.inr (Sum.inl j) => Fin.cons (fs 0) ((rhoHat j).mulVec x)
  | Sum.inr (Sum.inr j) => Fin.cons (fs j.castSucc.succ) x

/-- The direction of a line in the structured constraint query family. -/
def clauseSurfaceLineDirection {F : Type*} [Field F] (m : ℕ) :
    ClauseSurfaceLine m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 1 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr j) => Fin.cons 0 (fun k => if k = j then 1 else 0)

/-- Every query is the stated point on its affine line. -/
theorem clauseSurfaceQueryPoint_eq_line {F : Type*} [Field F] (m h : ℕ)
    (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (a : PCP.HarshaSudan.QueryIdx m h) :
    PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a =
      clauseSurfaceLineBase m fs rhoHat x (clauseSurfaceQueryLine a) +
        clauseSurfaceQueryParam fs hs x a •
          clauseSurfaceLineDirection m (clauseSurfaceQueryLine a) := by
  funext z
  refine Fin.cases ?_ (fun k => ?_) z
  · rcases a with i | j
    · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
        clauseSurfaceQueryParam, clauseSurfaceLineDirection]
    · rcases j with j | jl
      · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
          clauseSurfaceQueryParam, clauseSurfaceLineDirection]
      · rcases jl with jl | u
        · rcases jl with ⟨j, l⟩
          simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
            clauseSurfaceQueryParam, clauseSurfaceLineDirection]
        · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
            clauseSurfaceQueryParam, clauseSurfaceLineDirection]
  · rcases a with i | j
    · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
        clauseSurfaceQueryParam, clauseSurfaceLineDirection]
    · rcases j with j | jl
      · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
          clauseSurfaceQueryParam, clauseSurfaceLineDirection]
      · rcases jl with jl | u
        · rcases jl with ⟨j, l⟩
          by_cases hk : k = j
          · subst k
            simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
              clauseSurfaceQueryParam, clauseSurfaceLineDirection]
          · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
              clauseSurfaceQueryParam, clauseSurfaceLineDirection, hk]
        · simp [PCP.HarshaSudan.queryPoint, clauseSurfaceLineBase, clauseSurfaceQueryLine,
            clauseSurfaceQueryParam, clauseSurfaceLineDirection]

/-- The interpolation, in the first surface coordinate, of the query-line origins. -/
def clauseSurfaceBasePolynomial {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (i : Fin (m + 1)) : Polynomial F :=
  Lagrange.interpolate Finset.univ lineTag
    (fun line => clauseSurfaceLineBase m fs rhoHat x line i)

/-- The interpolation, in the first surface coordinate, of the query-line directions. -/
def clauseSurfaceDirectionPolynomial {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F)
    (i : Fin (m + 1)) : Polynomial F :=
  Lagrange.interpolate Finset.univ lineTag
    (fun line => clauseSurfaceLineDirection m line i)

/-- The ruled constraint surface `Qₓ(u,v) = Bₓ(u) + v D(u)`. -/
def clauseSurfacePoint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (u v : F) : Fin (m + 1) → F := fun i =>
  Polynomial.eval u (clauseSurfaceBasePolynomial lineTag fs rhoHat x i) +
    v * Polynomial.eval u (clauseSurfaceDirectionPolynomial lineTag i)

/-- The ruled surface contains every query of the constraint that determines it. -/
theorem clauseSurfacePoint_at_query {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m h : ℕ} (lineTag : ClauseSurfaceLine m ↪ F)
    (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (a : PCP.HarshaSudan.QueryIdx m h) :
    clauseSurfacePoint lineTag fs rhoHat x (lineTag (clauseSurfaceQueryLine a))
        (clauseSurfaceQueryParam fs hs x a) =
      PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a := by
  rw [clauseSurfaceQueryPoint_eq_line m h fs hs rhoHat x a]
  funext i
  have hbase := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => clauseSurfaceLineBase m fs rhoHat x line i)
    lineTag.injective.injOn (Finset.mem_univ (clauseSurfaceQueryLine a))
  have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag (fun line => clauseSurfaceLineDirection m line i)
    lineTag.injective.injOn (Finset.mem_univ (clauseSurfaceQueryLine a))
  simp only [clauseSurfacePoint, clauseSurfaceBasePolynomial,
    clauseSurfaceDirectionPolynomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hbase, hdirection]

/-- At the tag of the node-selector line, the surface is `Fin.cons v x`. -/
theorem clauseSurfacePoint_bundled {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F)
    (fs : Fin (m + 2) → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) (v : F) :
    clauseSurfacePoint lineTag fs rhoHat x (lineTag (Sum.inl ())) v =
      Fin.cons v x := by
  funext i
  have hbase := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag
    (fun line => clauseSurfaceLineBase m fs rhoHat x line i)
    lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
  have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
    Finset.univ lineTag (fun line => clauseSurfaceLineDirection m line i)
    lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
  rw [clauseSurfacePoint, clauseSurfaceBasePolynomial,
    clauseSurfaceDirectionPolynomial, hbase, hdirection]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [clauseSurfaceLineBase, clauseSurfaceLineDirection]
  · simp [clauseSurfaceLineBase, clauseSurfaceLineDirection]

/-- The line-origin formula is affine in the constraint-grid point `x`. -/
theorem clauseSurfaceLineBase_affine {F : Type*} [Field F] {m : ℕ}
    (fs : Fin (m + 2) → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) (line : ClauseSurfaceLine m) (i : Fin (m + 1)) :
    clauseSurfaceLineBase m fs rhoHat x line i =
      clauseSurfaceLineBase m fs rhoHat 0 line i +
        ∑ j, x j * (clauseSurfaceLineBase m fs rhoHat (Pi.single j 1) line i -
          clauseSurfaceLineBase m fs rhoHat 0 line i) := by
  rcases line with u | line
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp [clauseSurfaceLineBase]
    · simp [clauseSurfaceLineBase, Pi.single_apply]
  · rcases line with j | k
    · refine Fin.cases ?_ (fun l => ?_) i
      · simp [clauseSurfaceLineBase]
      · simp [clauseSurfaceLineBase, Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro z hz
        ring
    · refine Fin.cases ?_ (fun l => ?_) i
      · simp [clauseSurfaceLineBase]
      · simp [clauseSurfaceLineBase, Pi.single_apply]

/-- Interpolation preserves the affine dependence of the line origins on `x`. -/
theorem clauseSurfaceBasePolynomial_affine {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F)
    (fs : Fin (m + 2) → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) (i : Fin (m + 1)) :
    clauseSurfaceBasePolynomial lineTag fs rhoHat x i =
      clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i +
        ∑ j, x j •
          (clauseSurfaceBasePolynomial lineTag fs rhoHat (Pi.single j 1) i -
            clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i) := by
  let L : (ClauseSurfaceLine m → F) →ₗ[F] Polynomial F :=
    Lagrange.interpolate Finset.univ lineTag
  change L (fun line => clauseSurfaceLineBase m fs rhoHat x line i) =
    L (fun line => clauseSurfaceLineBase m fs rhoHat 0 line i) +
      ∑ j, x j •
        (L (fun line => clauseSurfaceLineBase m fs rhoHat (Pi.single j 1) line i) -
          L (fun line => clauseSurfaceLineBase m fs rhoHat 0 line i))
  have hvalues :
      (fun line => clauseSurfaceLineBase m fs rhoHat x line i) =
        (fun line => clauseSurfaceLineBase m fs rhoHat 0 line i) +
          ∑ j, x j •
            ((fun line => clauseSurfaceLineBase m fs rhoHat (Pi.single j 1) line i) -
              fun line => clauseSurfaceLineBase m fs rhoHat 0 line i) := by
    funext line
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] using clauseSurfaceLineBase_affine fs rhoHat x line i
  rw [hvalues, map_add, map_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, map_sub]

/-- The polynomial matrix of the linear part of `(v,x) ↦ Qₓ(u,v)`. -/
def clauseSurfaceLinearMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial F) := fun i =>
  Fin.cases (clauseSurfaceDirectionPolynomial lineTag i) (fun j =>
    clauseSurfaceBasePolynomial lineTag fs rhoHat (Pi.single j 1) i -
      clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i)

/-- The surface map is a translation followed by its evaluated polynomial linear part. -/
theorem clauseSurfacePoint_eq_translation_add_mulVec
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) (u v : F) :
    clauseSurfacePoint lineTag fs rhoHat x u v =
      (fun i => Polynomial.eval u
        (clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i)) +
        ((clauseSurfaceLinearMatrix lineTag fs rhoHat).map
          (Polynomial.evalRingHom u)).mulVec (Fin.cons v x) := by
  funext i
  have hbase := congrArg (Polynomial.evalRingHom u)
    (clauseSurfaceBasePolynomial_affine lineTag fs rhoHat x i)
  simp only [map_add, map_sum, Polynomial.coe_evalRingHom] at hbase
  simp_rw [Polynomial.eval_smul, Polynomial.eval_sub] at hbase
  simp only [smul_eq_mul] at hbase
  have hsum :
      (∑ j, x j *
        (Polynomial.eval u
          (clauseSurfaceBasePolynomial lineTag fs rhoHat (Pi.single j 1) i) -
          Polynomial.eval u (clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i))) =
      ∑ j,
        (Polynomial.eval u
          (clauseSurfaceBasePolynomial lineTag fs rhoHat (Pi.single j 1) i) -
          Polynomial.eval u (clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i)) * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum] at hbase
  rw [clauseSurfacePoint, Pi.add_apply, hbase]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply,
    clauseSurfaceLinearMatrix, Fin.cases_zero, Fin.cons_zero, Fin.cases_succ,
    Fin.cons_succ, Polynomial.coe_evalRingHom, Polynomial.eval_sub]
  ring

/-- At the tag of the node-selector line, the evaluated linear-part matrix is the identity. -/
theorem clauseSurfaceLinearMatrix_eval_bundled
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    (clauseSurfaceLinearMatrix lineTag fs rhoHat).map
      (Polynomial.evalRingHom (lineTag (Sum.inl ()))) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hdirection := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag (fun line => clauseSurfaceLineDirection m line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    simp only [Matrix.map_apply, clauseSurfaceLinearMatrix, Fin.cases_zero,
      Polynomial.coe_evalRingHom, Matrix.one_apply]
    rw [clauseSurfaceDirectionPolynomial, hdirection]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [clauseSurfaceLineDirection]
    · simp [clauseSurfaceLineDirection]
  · have hbaseOne := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag
      (fun line => clauseSurfaceLineBase m fs rhoHat (Pi.single k 1) line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    have hbaseZero := PCP.MRLowDegree.lagrangeInterpolate_eval_of_mem
      Finset.univ lineTag
      (fun line => clauseSurfaceLineBase m fs rhoHat 0 line i)
      lineTag.injective.injOn (Finset.mem_univ (Sum.inl ()))
    simp only [Matrix.map_apply, clauseSurfaceLinearMatrix, Fin.cases_succ,
      Polynomial.coe_evalRingHom, Matrix.one_apply]
    rw [clauseSurfaceBasePolynomial, clauseSurfaceBasePolynomial,
      Polynomial.eval_sub, hbaseOne, hbaseZero]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [clauseSurfaceLineBase, Fin.cons_zero, sub_self,
        if_neg (Fin.succ_ne_zero k).symm]
    · simp [clauseSurfaceLineBase, Pi.single_apply]

/-- Each interpolated line-origin coordinate has degree at most `m + 6`. -/
theorem clauseSurfaceBasePolynomial_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (i : Fin (m + 1)) :
    (clauseSurfaceBasePolynomial lineTag fs rhoHat x i).natDegree ≤ m + 6 := by
  let p := clauseSurfaceBasePolynomial lineTag fs rhoHat x i
  change p.natDegree ≤ m + 6
  by_cases hp : p = 0
  · simp [hp]
  · have hlt : p.natDegree < Fintype.card (ClauseSurfaceLine m) := by
      exact PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
        Finset.univ lineTag
        (fun line => clauseSurfaceLineBase m fs rhoHat x line i)
        lineTag.injective.injOn hp
    rw [show Fintype.card (ClauseSurfaceLine m) = m + 7 by
      simp [ClauseSurfaceLine]; omega] at hlt
    omega

/-- Each interpolated line-direction coordinate has degree at most `m + 6`. -/
theorem clauseSurfaceDirectionPolynomial_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (i : Fin (m + 1)) :
    (clauseSurfaceDirectionPolynomial lineTag i).natDegree ≤ m + 6 := by
  let p := clauseSurfaceDirectionPolynomial lineTag i
  change p.natDegree ≤ m + 6
  by_cases hp : p = 0
  · simp [hp]
  · have hlt : p.natDegree < Fintype.card (ClauseSurfaceLine m) := by
      exact PCP.MRLowDegree.lagrangeInterpolate_natDegree_lt_card
        Finset.univ lineTag
        (fun line => clauseSurfaceLineDirection m line i)
        lineTag.injective.injOn hp
    rw [show Fintype.card (ClauseSurfaceLine m) = m + 7 by
      simp [ClauseSurfaceLine]; omega] at hlt
    omega

/-- Every entry of the polynomial linear-part matrix has degree at most `m + 6`. -/
theorem clauseSurfaceLinearMatrix_entry_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (i j : Fin (m + 1)) :
    (clauseSurfaceLinearMatrix lineTag fs rhoHat i j).natDegree ≤ m + 6 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact clauseSurfaceDirectionPolynomial_natDegree_le lineTag i
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le
        (clauseSurfaceBasePolynomial_natDegree_le
          lineTag fs rhoHat (Pi.single k 1) i)
        (clauseSurfaceBasePolynomial_natDegree_le lineTag fs rhoHat 0 i))

/-- A square polynomial matrix whose entries have degree at most `d` has determinant degree
at most the matrix dimension times `d`. -/
theorem polynomialMatrix_det_natDegree_le
    {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial F)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro sigma hsigma
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le (s := Finset.univ)
    (fun i => M (sigma i) i)).trans ?_
  calc
    ∑ i, (M (sigma i) i).natDegree ≤ ∑ _i : n, d :=
      Finset.sum_le_sum fun i _hi => hM (sigma i) i
    _ = Fintype.card n * d := by simp

/-- The surface determinant has degree at most `(m + 1) * (m + 6)`. -/
theorem clauseSurfaceLinearMatrix_det_natDegree_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    (clauseSurfaceLinearMatrix lineTag fs rhoHat).det.natDegree ≤
      (m + 1) * (m + 6) := by
  simpa using polynomialMatrix_det_natDegree_le
    (clauseSurfaceLinearMatrix lineTag fs rhoHat) (m + 6)
    (clauseSurfaceLinearMatrix_entry_natDegree_le lineTag fs rhoHat)

/-- The determinant of the linear part evaluates to one at the tag of the node-selector line. -/
theorem clauseSurfaceLinearMatrix_det_eval_bundled
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    Polynomial.eval (lineTag (Sum.inl ()))
      (clauseSurfaceLinearMatrix lineTag fs rhoHat).det = 1 := by
  change (Polynomial.evalRingHom (lineTag (Sum.inl ())))
    (clauseSurfaceLinearMatrix lineTag fs rhoHat).det = 1
  rw [RingHom.map_det]
  change ((clauseSurfaceLinearMatrix lineTag fs rhoHat).map
    (Polynomial.evalRingHom (lineTag (Sum.inl ())))).det = 1
  rw [clauseSurfaceLinearMatrix_eval_bundled]
  exact Matrix.det_one

/-- The determinant polynomial of the surface's linear part is nonzero. -/
theorem clauseSurfaceLinearMatrix_det_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    (clauseSurfaceLinearMatrix lineTag fs rhoHat).det ≠ 0 := by
  intro hzero
  have h := clauseSurfaceLinearMatrix_det_eval_bundled lineTag fs rhoHat
  rw [hzero, Polynomial.eval_zero] at h
  exact zero_ne_one h

/-- If the determinant does not vanish at `u`, then `(v,x) ↦ Qₓ(u,v)` is an affine
bijection. -/
theorem clauseSurfaceChart_bijective_of_det_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (u : F)
    (hdet : Polynomial.eval u
      (clauseSurfaceLinearMatrix lineTag fs rhoHat).det ≠ 0) :
    Function.Bijective (fun vx : F × (Fin m → F) =>
      clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1) := by
  let M := (clauseSurfaceLinearMatrix lineTag fs rhoHat).map
    (Polynomial.evalRingHom u)
  have hdetM : M.det ≠ 0 := by
    intro hzero
    apply hdet
    change (Polynomial.evalRingHom u)
      (clauseSurfaceLinearMatrix lineTag fs rhoHat).det = 0
    rw [RingHom.map_det]
    change M.det = 0
    exact hzero
  have hMunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetM)
  have hMbij : Function.Bijective M.mulVec :=
    ((Matrix.mulVec_injective_iff_isUnit).mpr hMunit).bijective_of_finite
  let translation : Fin (m + 1) → F := fun i =>
    Polynomial.eval u (clauseSurfaceBasePolynomial lineTag fs rhoHat 0 i)
  have hadd := AddGroup.addLeft_bijective translation
  have hcons : Function.Bijective
      (fun vx : F × (Fin m → F) =>
        @Fin.cons m (fun _ : Fin (m + 1) => F) vx.1 vx.2) :=
    (Fin.consEquiv (fun _ : Fin (m + 1) => F)).bijective
  have hfun :
      (fun vx : F × (Fin m → F) =>
        clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1) =
      fun vx => translation + M.mulVec (Fin.cons vx.1 vx.2) := by
    funext vx
    exact clauseSurfacePoint_eq_translation_add_mulVec
      lineTag fs rhoHat vx.2 u vx.1
  rw [hfun]
  exact hadd.comp (hMbij.comp hcons)

/-- The exceptional first surface coordinates at which the affine chart can be singular. -/
def clauseSurfaceBadCharts
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) : Finset F :=
  Finset.univ.filter fun u =>
    Polynomial.eval u (clauseSurfaceLinearMatrix lineTag fs rhoHat).det = 0

/-- At most `(m + 1) * (m + 6)` first-coordinate charts are singular. -/
theorem clauseSurfaceBadCharts_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) :
    (clauseSurfaceBadCharts lineTag fs rhoHat).card ≤ (m + 1) * (m + 6) := by
  exact (PCP.polynomial_rootSet_card_le_natDegree
    (clauseSurfaceLinearMatrix lineTag fs rhoHat).det
    (clauseSurfaceLinearMatrix_det_ne_zero lineTag fs rhoHat)).trans
      (clauseSurfaceLinearMatrix_det_natDegree_le lineTag fs rhoHat)

/-- On every nonsingular chart, averaging over the constraint point and second surface
coordinate is exactly the ambient uniform distribution. -/
theorem clauseSurface_goodChart_eventProb_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (A : (Fin (m + 1) → F) → Prop) (u : F)
    (hdet : Polynomial.eval u
      (clauseSurfaceLinearMatrix lineTag fs rhoHat).det ≠ 0) :
    Probability.eventProb (fun vx : F × (Fin m → F) =>
      A (clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1)) =
      Probability.eventProb A := by
  let e : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
    Equiv.ofBijective
      (fun vx => clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1)
      (clauseSurfaceChart_bijective_of_det_ne_zero lineTag fs rhoHat u hdet)
  exact Probability.eventProb_equiv e
    (fun vx => A (clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1))
    A (fun vx => Iff.rfl)

/-- **Clause-surface sampler (BSVW03 Section 6.1).** Choose the first surface coordinate `u`,
the second coordinate `v`, and the constraint-grid point `x` uniformly. For every event, its
probability at `Qₓ(u,v)` differs from its ambient uniform probability by at most
`(m + 1)(m + 6)/|F|`, the determinant-degree bound on the fraction of singular charts. -/
theorem clauseSurface_eventProb_sub_uniform_abs_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (A : (Fin (m + 1) → F) → Prop) :
    |Probability.eventProb (fun sample : F × (F × (Fin m → F)) =>
        A (clauseSurfacePoint lineTag fs rhoHat sample.2.2 sample.1 sample.2.1)) -
      Probability.eventProb A| ≤
        (((m + 1) * (m + 6) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let bad := clauseSurfaceBadCharts lineTag fs rhoHat
  let fiber : F → ℝ := fun u =>
    Probability.eventProb (fun vx : F × (Fin m → F) =>
      A (clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1))
  have hpoint : ∀ u : F,
      |fiber u - Probability.eventProb A| ≤ Probability.propIndicator (u ∈ bad) := by
    intro u
    by_cases hu : u ∈ bad
    · have hFiberNonneg := Probability.eventProb_nonneg
        (fun vx : F × (Fin m → F) =>
          A (clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1))
      have hFiberLe := Probability.eventProb_le_one
        (fun vx : F × (Fin m → F) =>
          A (clauseSurfacePoint lineTag fs rhoHat vx.2 u vx.1))
      have hANonneg := Probability.eventProb_nonneg A
      have hALe := Probability.eventProb_le_one A
      simp [Probability.propIndicator, hu]
      rw [abs_le]
      constructor <;> dsimp only [fiber] <;> linarith
    · have hdet : Polynomial.eval u
          (clauseSurfaceLinearMatrix lineTag fs rhoHat).det ≠ 0 := by
        simpa only [bad, clauseSurfaceBadCharts, Finset.mem_filter,
          Finset.mem_univ, true_and] using hu
      have heq := clauseSurface_goodChart_eventProb_eq
        lineTag fs rhoHat A u hdet
      simp only [fiber, heq, sub_self, abs_zero, Probability.propIndicator]
      simp [hu]
  rw [Probability.eventProb_prod_eq_avg_right]
  have havgSub :
      Probability.avg fiber - Probability.eventProb A =
        Probability.avg (fun u : F => fiber u - Probability.eventProb A) := by
    rw [Probability.avg_sub, Probability.avg_const]
  rw [havgSub]
  calc
    |Probability.avg (fun u : F => fiber u - Probability.eventProb A)| ≤
        Probability.avg (fun u : F => |fiber u - Probability.eventProb A|) :=
      Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun u : F => Probability.propIndicator (u ∈ bad)) :=
      Probability.avg_le_avg hpoint
    _ = Probability.eventProb (fun u : F => u ∈ bad) := rfl
    _ = (bad.card : ℝ) / (Fintype.card F : ℝ) := by
      rw [Probability.eventProb_mem_finset]
    _ ≤ (((m + 1) * (m + 6) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) := by
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast clauseSurfaceBadCharts_card_le lineTag fs rhoHat)
        (Nat.cast_nonneg _)

end

end
end PCP.BSVW03
