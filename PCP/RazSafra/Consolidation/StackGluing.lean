import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stack gluing in normalized coordinates

The `(m + 1)`-variate Lagrange interpolant of polynomial data on a stack of parallel hyperplanes,
used by `exists_partGluing` in `PCP.RazSafra.Consolidation.CodeAssignment`. It generalizes the
3-variate `verticalStackInterpolant` used for Lemma 4 of Raz–Safra (RS97, "A Sub-Constant
Error-Probability Low-Degree Test") at `d = 3`.

In normalized coordinates the stack fibers are the hyperplanes `x₀ = a` for `a ∈ S`, the fiber
data are `m`-variate polynomials in `x₁, …, x_m`, and the transversal vector `e₀` is the first
basis vector. Along `e₀`-coordinate lines the fiber coordinates are constant, so the interpolant
`stackInterpolant` restricts to univariates of degree `< #S`.

## Main results

* `stackInterpolant`, `eval_stackInterpolant_of_mem`, `stackInterpolant_totalDegree_le`: the
  interpolant, its agreement with the fiber data, and the degree bound `(#S - 1) + r`.
* `stackInterpolant_eval_eq_on_vertClosed`: on a point set closed under moving along `e₀`, an
  ambient polynomial of degree `≤ r < #S` that agrees with the fiber data on the stack
  coincides with the interpolant.
* `adaptedBasis`, `adaptedCoords`, `mem_dir_iff_adaptedCoords_zero`, `adaptedCoords_symm_cons`:
  for a hyperplane direction `D` and a vector `e₀ ∉ D`, coordinates in which `D` is `{x₀ = 0}`
  and `e₀` is the first basis vector, reducing a general stack to the normalized one.
-/

namespace PCP.RazSafra
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- Embed an `m`-variate fiber polynomial into `m + 1` variables, using the
coordinates `x₁, …, x_m` (the fiber coordinates of the normalized stack). -/
def fiberEmbed (g : MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + 1)) F :=
  MvPolynomial.rename Fin.succ g

omit [DecidableEq F] in
@[simp] lemma eval_fiberEmbed (g : MvPolynomial (Fin m) F)
    (x : Fin (m + 1) → F) :
    MvPolynomial.eval x (fiberEmbed g) =
      MvPolynomial.eval (fun i : Fin m => x i.succ) g := by
  rw [fiberEmbed, MvPolynomial.eval_rename]
  rfl

omit [DecidableEq F] in
lemma totalDegree_fiberEmbed_le (g : MvPolynomial (Fin m) F) :
    (fiberEmbed g).totalDegree ≤ g.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ g

/--
The normalized hyperplane-stack Lagrange interpolant
`G(x₀, y) = ∑_{a ∈ S} L_a(x₀) · g_a(y)`.
-/
def stackInterpolant (S : Finset F) (g : F → MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m + 1)) F :=
  ∑ a ∈ S,
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F)
      (Lagrange.basis S id a) * fiberEmbed (g a)

theorem eval_stackInterpolant (S : Finset F) (g : F → MvPolynomial (Fin m) F)
    (x : Fin (m + 1) → F) :
    MvPolynomial.eval x (stackInterpolant S g) =
      ∑ a ∈ S, (Lagrange.basis S id a).eval (x 0) *
        MvPolynomial.eval (fun i : Fin m => x i.succ) (g a) := by
  classical
  unfold stackInterpolant
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [map_mul, eval_aeval_X_coord, eval_fiberEmbed]

/-- The interpolant agrees with the fiber datum on every selected fiber. -/
theorem eval_stackInterpolant_of_mem (S : Finset F)
    (g : F → MvPolynomial (Fin m) F) {a : F} (ha : a ∈ S)
    {x : Fin (m + 1) → F} (hx : x 0 = a) :
    MvPolynomial.eval x (stackInterpolant S g) =
      MvPolynomial.eval (fun i : Fin m => x i.succ) (g a) := by
  classical
  rw [eval_stackInterpolant, hx]
  rw [Finset.sum_eq_single a]
  · have hinj : Set.InjOn (id : F → F) (↑S : Set F) := fun _ _ _ _ h => h
    have hself : Polynomial.eval a (Lagrange.basis S id a) = 1 := by
      simpa using Lagrange.eval_basis_self hinj ha
    rw [hself, one_mul]
  · intro b _hb hba
    have hzero : Polynomial.eval a (Lagrange.basis S id b) = 0 := by
      simpa using Lagrange.eval_basis_of_ne (s := S) (v := id) hba ha
    rw [hzero, zero_mul]
  · intro hnot
    exact absurd ha hnot

/-- Degree bound: `(#fibers − 1) + r` with degree-`≤ r` fiber data. -/
theorem stackInterpolant_totalDegree_le (S : Finset F)
    (g : F → MvPolynomial (Fin m) F) (r : ℕ)
    (hdeg : ∀ a ∈ S, (g a).totalDegree ≤ r) :
    (stackInterpolant S g).totalDegree ≤ (S.card - 1) + r := by
  classical
  unfold stackInterpolant
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro a ha
  have hinj : Set.InjOn (id : F → F) S := Set.injOn_id _
  calc
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F)
          (Lagrange.basis S id a) * fiberEmbed (g a)).totalDegree
        ≤ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F)
              (Lagrange.basis S id a)).totalDegree +
            (fiberEmbed (g a)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ (S.card - 1) + r := by
          refine add_le_add ?_ ((totalDegree_fiberEmbed_le (g a)).trans
            (hdeg a ha))
          refine le_trans (totalDegree_aeval_X_coord_le
            (Lagrange.basis S id a) 0) ?_
          rw [Lagrange.natDegree_basis hinj ha]

/--
The univariate restriction of the interpolant to the `e₀`-coordinate line
through the fiber point `y`: the Lagrange combination of the fiber values
at `y`.
-/
def stackFiberPolynomial (S : Finset F) (g : F → MvPolynomial (Fin m) F)
    (y : Fin m → F) : Polynomial F :=
  ∑ a ∈ S, Polynomial.C (MvPolynomial.eval y (g a)) * Lagrange.basis S id a

/--
**The `e₀`-line property**: along an `e₀`-coordinate line the fiber
coordinates are constant, so the stack interpolant restricts to the
univariate `stackFiberPolynomial`.
-/
theorem eval_stackInterpolant_cons (S : Finset F)
    (g : F → MvPolynomial (Fin m) F) (s : F) (y : Fin m → F) :
    MvPolynomial.eval (Fin.cons s y) (stackInterpolant S g) =
      (stackFiberPolynomial S g y).eval s := by
  classical
  rw [eval_stackInterpolant]
  unfold stackFiberPolynomial
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Fin.cons_zero]
  have : (fun i : Fin m => (Fin.cons s y : Fin (m + 1) → F) i.succ) = y := by
    funext i
    rw [Fin.cons_succ]
  rw [this, mul_comm]

/-- The `e₀`-line restrictions have degree below the fiber count. -/
theorem stackFiberPolynomial_natDegree_lt (S : Finset F) (hS : S.Nonempty)
    (g : F → MvPolynomial (Fin m) F) (y : Fin m → F) :
    (stackFiberPolynomial S g y).natDegree < S.card := by
  classical
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hle : (stackFiberPolynomial S g y).natDegree ≤ S.card - 1 := by
    unfold stackFiberPolynomial
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro a ha
    have hinj : Set.InjOn (id : F → F) S := Set.injOn_id _
    calc (Polynomial.C (MvPolynomial.eval y (g a)) *
          Lagrange.basis S id a).natDegree
        ≤ (Polynomial.C (MvPolynomial.eval y (g a))).natDegree +
            (Lagrange.basis S id a).natDegree := Polynomial.natDegree_mul_le
      _ = (Lagrange.basis S id a).natDegree := by
          rw [Polynomial.natDegree_C, zero_add]
      _ = S.card - 1 := Lagrange.natDegree_basis hinj ha
  omega

/-! ### The `e₀`-line wall agreement

A wall containing the transversal direction `e₀` is a union of
`e₀`-coordinate lines; along each such line the stack interpolant is a
degree-`< #S` univariate (`stackFiberPolynomial`) and any degree-`≤ r`
ambient polynomial restricts to a degree-`≤ r` univariate.  If they agree
at the `#S > r` stack points of the line they agree on the whole line.
The wall is abstracted as an `e₀`-line-closed point set, so no flat
machinery enters here.
-/

/-- The `e₀`-coordinate line through the fiber point `y`. -/
def vertLine (y : Fin m → F) : AffLine F (m + 1) where
  base := Fin.cons 0 y
  dir := Pi.single 0 1

omit [DecidableEq F] in
@[simp] lemma vertLine_pointAt (y : Fin m → F) (s : F) :
    (vertLine y).pointAt s = Fin.cons s y := by
  funext i
  unfold vertLine AffLine.pointAt
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [Fin.cons_succ]

/--
**Agreement along `e₀`-lines.** Let `S` be a set of fibers with `r < #S`, and let `W` be an
ambient polynomial of total degree `≤ r`. On any set `P` closed under moving along `e₀` (e.g. a
hyperplane flat whose direction contains `e₀`), if `W` agrees with the fiber data `g` at every
point of `P` on the stack, then the stack interpolant coincides with `W` everywhere on `P`.
-/
theorem stackInterpolant_eval_eq_on_vertClosed
    {S : Finset F} {g : F → MvPolynomial (Fin m) F} {r : ℕ}
    (hrcard : r < S.card)
    {W : MvPolynomial (Fin (m + 1)) F} (hWdeg : W.totalDegree ≤ r)
    (P : (Fin (m + 1) → F) → Prop)
    (hclosed : ∀ x, P x → ∀ s : F, P (Fin.cons s (fun i => x i.succ)))
    (hdata : ∀ z, P z → z 0 ∈ S →
      MvPolynomial.eval z W =
        MvPolynomial.eval (fun i => z i.succ) (g (z 0)))
    {x : Fin (m + 1) → F} (hx : P x) :
    MvPolynomial.eval x (stackInterpolant S g) = MvPolynomial.eval x W := by
  classical
  set y : Fin m → F := fun i => x i.succ with hy
  set p : Polynomial F := stackFiberPolynomial S g y with hp
  set q : Polynomial F := restrictToLine W (vertLine y) with hq
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  -- the two univariate restrictions agree at every stack point of the line
  have hagree : ∀ s ∈ S, p.eval s = q.eval s := by
    intro s hs
    have hzP : P (Fin.cons s y) := hclosed x hx s
    have hz0 : (Fin.cons s y : Fin (m + 1) → F) 0 = s := Fin.cons_zero _ _
    have htail : (fun i : Fin m => (Fin.cons s y : Fin (m + 1) → F) i.succ) = y := by
      funext i
      rw [Fin.cons_succ]
    have hpz : p.eval s = MvPolynomial.eval y (g s) := by
      rw [hp, ← eval_stackInterpolant_cons,
        eval_stackInterpolant_of_mem S g hs hz0, htail]
    have hqz : q.eval s = MvPolynomial.eval y (g s) := by
      rw [hq, restrictToLine_eval, vertLine_pointAt]
      rw [hdata (Fin.cons s y) hzP (by rw [hz0]; exact hs)]
      rw [hz0, htail]
    rw [hpz, hqz]
  -- both have degree below the stack size
  have hpdeg : p.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast stackFiberPolynomial_natDegree_lt S hS_ne g y
  have hqdeg : q.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have hqr : q.natDegree ≤ r :=
      (restrictToLine_natDegree_le W (vertLine y)).trans hWdeg
    exact_mod_cast lt_of_le_of_lt hqr hrcard
  have hpq : p = q :=
    Polynomial.eq_of_degrees_lt_of_eval_finset_eq S hpdeg hqdeg hagree
  -- evaluate at the line parameter of `x`
  have hxcons : (Fin.cons (x 0) y : Fin (m + 1) → F) = x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero]
    · intro j
      rw [Fin.cons_succ, hy]
  calc MvPolynomial.eval x (stackInterpolant S g)
      = MvPolynomial.eval (Fin.cons (x 0) y) (stackInterpolant S g) := by
        rw [hxcons]
    _ = p.eval (x 0) := eval_stackInterpolant_cons S g (x 0) y
    _ = q.eval (x 0) := by rw [hpq]
    _ = MvPolynomial.eval (Fin.cons (x 0) y) W := by
        rw [hq, restrictToLine_eval, vertLine_pointAt]
    _ = MvPolynomial.eval x W := by rw [hxcons]

/-! ### Adapted coordinates

Given a hyperplane direction `D` (an `m`-dimensional subspace of `F^{m+1}`)
and a transversal vector `e₀ ∉ D`, the adapted basis has `e₀` as its zeroth
vector and a basis of `D` as the rest, so that in adapted coordinates the
stack fibers become the level sets of coordinate `0` and `e₀`-lines become
the coordinate lines of the normalized model.
-/

section AdaptedBasis

open Module

variable {m : ℕ} {D : Submodule F (Fin (m + 1) → F)} {e₀ : Fin (m + 1) → F}

/-- A basis of the direction, reindexed by `Fin m`. -/
noncomputable def dirBasis (hD : Module.finrank F D = m) :
    Basis (Fin m) F D :=
  (Module.finBasis F D).reindex (finCongr hD)

omit [DecidableEq F] in
lemma adaptedFamily_indep (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D) :
    LinearIndependent F
      (Fin.cons e₀ (fun i : Fin m => ((dirBasis hD i : D) : Fin (m + 1) → F))) := by
  rw [linearIndependent_finCons]
  constructor
  · exact (dirBasis hD).linearIndependent.map'
      D.subtype (Submodule.ker_subtype D)
  · intro hmem
    apply he₀
    have hspan : Submodule.span F
        (Set.range (fun i : Fin m => ((dirBasis hD i : D) : Fin (m + 1) → F))) ≤ D := by
      rw [Submodule.span_le]
      rintro - ⟨i, rfl⟩
      exact ((dirBasis hD) i).2
    exact hspan hmem

/--
The adapted basis: `e₀` followed by a basis of the direction `D`.
-/
noncomputable def adaptedBasis (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D) :
    Basis (Fin (m + 1)) F (Fin (m + 1) → F) :=
  basisOfLinearIndependentOfCardEqFinrank (adaptedFamily_indep hD he₀)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

omit [DecidableEq F] in
@[simp] lemma adaptedBasis_zero (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D) :
    adaptedBasis hD he₀ 0 = e₀ := by
  rw [adaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact Fin.cons_zero _ _

omit [DecidableEq F] in
lemma adaptedBasis_succ_mem (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D)
    (i : Fin m) : adaptedBasis hD he₀ i.succ ∈ D := by
  rw [adaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [Fin.cons_succ]
  exact ((dirBasis hD) i).2

/-- The adapted coordinate chart of `F^{m+1}`. -/
noncomputable def adaptedCoords (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D) :
    (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) :=
  (adaptedBasis hD he₀).equivFun

omit [DecidableEq F] in
/-- Coordinates of the adapted basis vectors are unit coordinate vectors. -/
lemma adaptedBasis_equivFun_self (hD : Module.finrank F D = m) (he₀ : e₀ ∉ D)
    (i : Fin (m + 1)) :
    (adaptedBasis hD he₀).equivFun ((adaptedBasis hD he₀) i) = Pi.single i 1 := by
  classical
  funext j
  rw [Basis.equivFun_self]
  by_cases hj : i = j
  · rw [ite_eq_left hj, hj, Pi.single_eq_same]
  · rw [ite_eq_right hj, Pi.single_eq_of_ne' hj]

omit [DecidableEq F] in
/-- Membership in the direction is vanishing of the zeroth adapted coordinate. -/
theorem mem_dir_iff_adaptedCoords_zero (hD : Module.finrank F D = m)
    (he₀ : e₀ ∉ D) (v : Fin (m + 1) → F) :
    v ∈ D ↔ adaptedCoords hD he₀ v 0 = 0 := by
  classical
  constructor
  · intro hv
    -- write `v` in the direction basis, pushed to the ambient space
    have hv_sum : v = ∑ i : Fin m,
        ((dirBasis hD).repr ⟨v, hv⟩ i) • ((adaptedBasis hD he₀) i.succ) := by
      have hrepr := Basis.sum_repr (dirBasis hD) ⟨v, hv⟩
      have hcoe := congrArg (D.subtype) hrepr
      rw [map_sum] at hcoe
      calc v = D.subtype ⟨v, hv⟩ := rfl
        _ = ∑ i : Fin m, ((dirBasis hD).repr ⟨v, hv⟩ i) •
              ((dirBasis hD i : D) : Fin (m + 1) → F) := by
            rw [← hcoe]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [map_smul]
            rfl
        _ = ∑ i : Fin m, ((dirBasis hD).repr ⟨v, hv⟩ i) •
              ((adaptedBasis hD he₀) i.succ) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [adaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
              Fin.cons_succ]
    rw [hv_sum]
    unfold adaptedCoords
    rw [map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [map_smul, adaptedBasis_equivFun_self hD he₀ i.succ]
    rw [Pi.smul_apply, Pi.single_eq_of_ne' (Fin.succ_ne_zero i), smul_zero]
  · intro h0
    -- expand `v` in the adapted basis; the zeroth term vanishes
    have hv_sum := Basis.sum_equivFun (adaptedBasis hD he₀) v
    rw [Fin.sum_univ_succ] at hv_sum
    rw [← hv_sum]
    refine Submodule.add_mem D ?_ ?_
    · unfold adaptedCoords at h0
      rw [h0, zero_smul]
      exact Submodule.zero_mem D
    · refine Submodule.sum_mem D ?_
      intro i _
      exact Submodule.smul_mem D _ (adaptedBasis_succ_mem hD he₀ i)

omit [DecidableEq F] in
/-- The inverse chart sends the zeroth unit coordinate vector to `e₀`. -/
theorem adaptedCoords_symm_single_zero (hD : Module.finrank F D = m)
    (he₀ : e₀ ∉ D) :
    (adaptedCoords hD he₀).symm (Pi.single 0 1) = e₀ := by
  classical
  have he : adaptedCoords hD he₀ e₀ = Pi.single 0 1 := by
    have h0 := adaptedBasis_equivFun_self hD he₀ 0
    rw [adaptedBasis_zero hD he₀] at h0
    exact h0
  rw [← he]
  exact (adaptedCoords hD he₀).symm_apply_apply e₀

omit [DecidableEq F] in
/--
**The `e₀`-line property of the chart**: replacing the zeroth adapted coordinate moves the
ambient point along the `e₀`-direction.
-/
theorem adaptedCoords_symm_cons (hD : Module.finrank F D = m)
    (he₀ : e₀ ∉ D) (z : Fin (m + 1) → F) (s : F) :
    (adaptedCoords hD he₀).symm (Fin.cons s (fun i : Fin m => z i.succ)) =
      (adaptedCoords hD he₀).symm z + (s - z 0) • e₀ := by
  classical
  have hz : (Fin.cons s (fun i : Fin m => z i.succ) : Fin (m + 1) → F) =
      z + (s - z 0) • Pi.single 0 1 := by
    funext j
    refine Fin.cases ?_ ?_ j
    · rw [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      ring
    · intro i
      rw [Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero, add_zero]
  rw [hz, map_add, map_smul, adaptedCoords_symm_single_zero]

end AdaptedBasis

/-- The linear embedding of fiber coordinates at height zero. -/
def consEmbed {m : ℕ} : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun y := Fin.cons 0 y
  map_add' y z := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.cons_succ]
  map_smul' c y := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.cons_succ]

omit [DecidableEq F] in
@[simp] lemma consEmbed_apply {m : ℕ} (y : Fin m → F) :
    (consEmbed (F := F) y : Fin (m + 1) → F) = Fin.cons 0 y := rfl

omit [DecidableEq F] in
/-- Decomposition of a cons point into height and fiber parts. -/
lemma cons_eq_smul_single_add_consEmbed {m : ℕ} (a : F) (y : Fin m → F) :
    (Fin.cons a y : Fin (m + 1) → F) =
      a • Pi.single 0 1 + consEmbed y := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      consEmbed_apply, Fin.cons_zero, smul_eq_mul, mul_one, add_zero]
  · intro j
    rw [Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero,
      consEmbed_apply, Fin.cons_succ, zero_add]

end

end
end PCP.RazSafra
