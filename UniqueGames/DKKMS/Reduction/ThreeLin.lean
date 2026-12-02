import Grassmann.Subspace.SideCondition

/-!
# The `3`-Lin source instance and the side conditions `(H_U, h_U)`

Sections 4.1–4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1
Games Conjecture?*.  The reduction starts from a regular `Gap3Lin` instance `(X, Eq)`: every
equation depends on three distinct variables, every variable occurs in a constant number of
equations, and two distinct equations share at most one variable.  The structure `ThreeLin`
records only the variables and right-hand sides of the equations; the sharing condition is the
separate hypothesis `ThreeLin.PairwiseThin`.

To each `k`-tuple `U` of equations the construction attaches

* the subspace `X_U ⊆ F₂ⁿ` of vectors supported on the variables of `U` (`ThreeLin.varSpace`);
* `x_e ∈ F₂ⁿ`, the indicator of the three variables of an equation `e` (`ThreeLin.eqVec`);
* `H_U = span {x_e : e ∈ U}` (`ThreeLin.eqSpace`); and
* `h_U : H_U → F₂` with `h_U(x_e) = b_e` (`ThreeLin.eqFun`),

so that `(H_U, h_U)` is a side condition in the sense of `Grassmann.SideCondition`
(`ThreeLin.sideCondition`) and the folded assignment is read off by `(H_U, h_U)`-extension.

## How `h_U` is built

The paper defines `h_U` by its values on the generators `x_e`, which is well posed only because
the `x_e` for `e ∈ U` are linearly independent — a consequence of `U` being *legitimate* (its
equations are pairwise variable-disjoint).  Rather than construct a basis, we exhibit `h_U` as
the restriction of an explicit global functional `⟪w_U, ·⟫`, where `w_U` places `b_e` on one
distinguished variable of each `e ∈ U`.  Legitimacy enters exactly once, to show that the
distinguished variable of `e'` misses the variables of any other `e`, which is what makes
`⟪w_U, x_e⟫ = b_e`.  This is manifestly linear and total, and agrees with the paper's `h_U`
wherever the paper's is defined.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

/-! ## Instances -/

/-- A `3`-Lin instance over `F₂`: variables indexed by `ι`, equations indexed by `E`, each
equation carrying its three variables and its right-hand side. -/
structure ThreeLin (ι E : Type*) [DecidableEq ι] where
  /-- The three variables of an equation. -/
  vars : E → Finset ι
  /-- Every equation depends on exactly three variables. -/
  card_vars : ∀ e, (vars e).card = 3
  /-- The right-hand side of an equation. -/
  rhs : E → F2

variable {ι E : Type*} [DecidableEq ι] [Fintype ι]

namespace ThreeLin
open Grassmann

variable (inst : ThreeLin ι E)

/-- The ambient space `F₂ⁿ` of assignments to the variables. -/
abbrev Space (ι : Type*) : Type _ := ι → F2

omit [Fintype ι] in
theorem vars_nonempty (e : E) : (inst.vars e).Nonempty := by
  rw [← Finset.card_pos, inst.card_vars e]
  norm_num

/-- A distinguished variable of an equation.  Any choice works; the construction only uses that
it lies in the equation. -/
def repr (e : E) : ι :=
  (inst.vars_nonempty e).choose

omit [Fintype ι] in
theorem repr_mem (e : E) : inst.repr e ∈ inst.vars e :=
  (inst.vars_nonempty e).choose_spec

/-- `x_e`: the `{0,1}`-indicator of the variables of the equation `e`. -/
def eqVec (e : E) : Space ι := fun i => if i ∈ inst.vars e then 1 else 0

omit [Fintype ι] in
@[simp] theorem eqVec_apply (e : E) (i : ι) :
    inst.eqVec e i = if i ∈ inst.vars e then 1 else 0 :=
  rfl

/-! ## The pairing used to write down `h_U` -/

/-- The standard pairing `⟪w, v⟫ = Σ wᵢ vᵢ` on `F₂ⁿ`, as a linear functional in `v`. -/
def dotFun (w : Space ι) : Space ι →ₗ[F2] F2 where
  toFun v := ∑ i, w i * v i
  map_add' v v' := by
    simp only [Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext i
    ring

omit [DecidableEq ι] in
@[simp] theorem dotFun_apply (w v : Space ι) : dotFun w v = ∑ i, w i * v i :=
  rfl

/-- Pairing against `x_e` sums the entries over the variables of `e`. -/
theorem dotFun_eqVec (w : Space ι) (e : E) :
    dotFun w (inst.eqVec e) = ∑ i ∈ inst.vars e, w i := by
  classical
  rw [dotFun_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ inst.vars e)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ inst.vars e), w i * inst.eqVec e i = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have : ¬ i ∈ inst.vars e := (Finset.mem_filter.1 hi).2
    simp [eqVec_apply, this]
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ ?_
  · ext i
    simp
  · intro i hi
    have : i ∈ inst.vars e := by simpa using hi
    simp [eqVec_apply, this]

/-! ## Legitimate tuples and the side condition `(H_U, h_U)` -/

variable [DecidableEq E]

/-- A tuple of equations is *legitimate* when its equations are pairwise variable-disjoint.
Legitimacy is what makes the generators `x_e`, `e ∈ U`, independent, hence `h_U` well posed. -/
def Legit (U : Finset E) : Prop :=
  ∀ e ∈ U, ∀ e' ∈ U, e ≠ e' → Disjoint (inst.vars e) (inst.vars e')

/-- `H_U`, the span of the equation indicators of `U`. -/
def eqSpace (U : Finset E) : Submodule F2 (Space ι) :=
  Submodule.span F2 (inst.eqVec '' (U : Set E))

omit [Fintype ι] [DecidableEq E] in
theorem eqVec_mem_eqSpace {U : Finset E} {e : E} (he : e ∈ U) :
    inst.eqVec e ∈ inst.eqSpace U :=
  Submodule.subset_span ⟨e, he, rfl⟩

/-- `w_U`: the global witness carrying `b_e` on the distinguished variable of each `e ∈ U`. -/
def rhsWitness (U : Finset E) : Space ι :=
  fun i => ∑ e ∈ U, if inst.repr e = i then inst.rhs e else 0

omit [DecidableEq E] in
/-- **The defining equation of `h_U`.**  Pairing `w_U` against `x_e` returns the right-hand side
of `e`, for every equation of a legitimate tuple. -/
theorem dotFun_rhsWitness_eqVec {U : Finset E} (hU : inst.Legit U) {e : E} (he : e ∈ U) :
    dotFun (inst.rhsWitness U) (inst.eqVec e) = inst.rhs e := by
  classical
  rw [inst.dotFun_eqVec]
  -- exchange the two sums
  have hswap : ∑ i ∈ inst.vars e, inst.rhsWitness U i =
      ∑ e' ∈ U, if inst.repr e' ∈ inst.vars e then inst.rhs e' else 0 := by
    simp only [rhsWitness]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    · intro e' _
      by_cases hmem : inst.repr e' ∈ inst.vars e
      · rw [ite_eq_left hmem, Finset.sum_eq_single (inst.repr e')]
        · rw [ite_eq_left rfl]
        · intro i _ hne
          rw [ite_eq_right (fun h => hne h.symm)]
        · intro hcon
          exact absurd hmem hcon
      · rw [ite_eq_right hmem]
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [ite_eq_right]
        intro hrepr
        exact hmem (hrepr ▸ hi)
  rw [hswap]
  -- only `e` itself contributes, by legitimacy
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left (inst.repr_mem e)]
  · intro e' he' hne
    rw [ite_eq_right]
    intro hmem
    have hdisj := hU e' he' e he hne
    exact (Finset.disjoint_left.1 hdisj (inst.repr_mem e')) hmem
  · intro hcon
    exact absurd he hcon

/-- `h_U : H_U → F₂`, the side condition attached to a legitimate tuple of equations. -/
def eqFun (U : Finset E) : LocalFun (inst.eqSpace U) :=
  globalRes (dotFun (inst.rhsWitness U)) (inst.eqSpace U)

/-- The side condition `(H_U, h_U)` attached to a tuple `U` of equations. -/
def sideCondition (U : Finset E) : SideCondition (Space ι) where
  H := inst.eqSpace U
  h := inst.eqFun U

omit [DecidableEq E] in
@[simp] theorem sideCondition_H (U : Finset E) :
    (inst.sideCondition U).H = inst.eqSpace U :=
  rfl

omit [DecidableEq E] in
/-- `h_U` takes the prescribed value `b_e` on each generator `x_e`. -/
theorem eqFun_eqVec {U : Finset E} (hU : inst.Legit U) {e : E} (he : e ∈ U) :
    inst.eqFun U ⟨inst.eqVec e, inst.eqVec_mem_eqSpace he⟩ = inst.rhs e := by
  rw [eqFun, globalRes_apply]
  exact inst.dotFun_rhsWitness_eqVec hU he

/-! ## The support subspace `X_U` -/

/-- `X_U`: the vectors supported on the variables occurring in `U`. -/
def varSpace (U : Finset E) : Submodule F2 (Space ι) where
  carrier := {v | ∀ i, i ∉ U.biUnion inst.vars → v i = 0}
  add_mem' {v v'} hv hv' := by
    intro i hi
    simp [hv i hi, hv' i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' c v hv := by
    intro i hi
    simp [hv i hi]

omit [Fintype ι] [DecidableEq E] in
theorem mem_varSpace {U : Finset E} {v : Space ι} :
    v ∈ inst.varSpace U ↔ ∀ i, i ∉ U.biUnion inst.vars → v i = 0 :=
  Iff.rfl

omit [Fintype ι] [DecidableEq E] in
/-- The equation indicators of `U` live in `X_U`, hence so does `H_U`. -/
theorem eqSpace_le_varSpace (U : Finset E) : inst.eqSpace U ≤ inst.varSpace U := by
  classical
  rw [eqSpace, Submodule.span_le]
  rintro _ ⟨e, he, rfl⟩
  intro i hi
  have : i ∉ inst.vars e := fun h => hi (Finset.mem_biUnion.2 ⟨e, he, h⟩)
  simp [eqVec_apply, this]

end ThreeLin

end UniqueGames.DKKMS
