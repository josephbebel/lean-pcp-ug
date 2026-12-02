import UniqueGames.DKKMS.Completeness.Decomposition

/-!
# DKKMS Section 5.1: the label built from the decomposition

The module `UniqueGames.DKKMS.Completeness.Decomposition` splits every `x ∈ L` uniquely as
`x = x_I + y`, with `x_I` supported on `I` and `y` a combination of the equations of `U` *not*
contained in `I`. The completeness label of Dinur–Khot–Kindler–Minzer–Safra (DKKMS) is read off
that splitting:

> `σ(x) := ⟪a, x_I⟫ + h_U(y)`.

This file turns that formula into a `LocalFun L`.  The work is linearity, and linearity
is where uniqueness is used: `reductionOff` is defined by a *weight threshold* and is not
additive as a function on all of `X_U`, but the decomposition it computes is additive, because
summing two decompositions gives a decomposition of the sum, and by uniqueness that is *the*
decomposition of the sum.  So `reductionOff` is additive on `L` (`reductionOff_add_of_mem`), and
`σ` inherits linearity.

The label agrees with the global one, `⟪a, ·⟫`, exactly when the correction contributes nothing,
which is the case when `a` satisfies the equations `reductionOff` uses (`decompRes_eq_globalRes`).
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Grassmann

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## The correction is additive on `L` -/

omit [Fintype ι] [DecidableEq ι] in
/-- A sum of two vectors supported on `I` is supported on `I`. -/
theorem support_add_of_support {I : Set ι} {u v : Space ι}
    (hu : ∀ p, u p ≠ 0 → p ∈ I) (hv : ∀ p, v p ≠ 0 → p ∈ I) :
    ∀ p, (u + v) p ≠ 0 → p ∈ I := by
  intro p hp
  rcases f2_eq_zero_or_one (u p) with h0 | h1
  · refine hv p fun hcon => hp ?_
    rw [Pi.add_apply, h0, hcon, add_zero]
  · exact hu p (by rw [h1]; decide)

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **The correction is additive on `L`.**  `reductionOff` is defined by a weight threshold, so it
is not additive as a function on `X_U`; but adding two decompositions gives a decomposition of the
sum, and uniqueness says that is the one `reductionOff` computes. -/
theorem reductionOff_add_of_mem {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {x x' : Space ι} (hx : x ∈ L) (hx' : x' ∈ L) :
    inst.reductionOff U I (x + x')
      = inst.reductionOff U I x + inst.reductionOff U I x' := by
  classical
  have hsum : x + x' ∈ L := L.add_mem hx hx'
  refine (decomposition_unique (I := I) hU (xI := (x + x') + inst.reductionOff U I (x + x'))
    (y := inst.reductionOff U I (x + x'))
    (xI' := (x + inst.reductionOff U I x) + (x' + inst.reductionOff U I x'))
    (y' := inst.reductionOff U I x + inst.reductionOff U I x') ?_
    (fun p hp => support_add_reductionOff_subset hU hI hsum (hLsupp _ hsum) hp)
    (support_add_of_support
      (fun p hp => support_add_reductionOff_subset hU hI hx (hLsupp _ hx) hp)
      (fun p hp => support_add_reductionOff_subset hU hI hx' (hLsupp _ hx') hp))
    (inst.reductionOff_mem_filter U I (x + x'))
    (Submodule.add_mem _ (inst.reductionOff_mem_filter U I x)
      (inst.reductionOff_mem_filter U I x'))).2
  funext p
  simp only [Pi.add_apply]
  generalize x p = a
  generalize x' p = b
  generalize inst.reductionOff U I (x + x') p = c
  generalize inst.reductionOff U I x p = d
  generalize inst.reductionOff U I x' p = e
  revert a b c d e
  decide

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- The zero vector needs no correction: no equation carries weight `2`. -/
@[simp] theorem reductionOff_zero (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) :
    inst.reductionOff U I (0 : Space ι) = 0 := by
  classical
  rw [reductionOff]
  refine Finset.sum_eq_zero ?_
  intro e he
  exfalso
  obtain ⟨-, hheavy, -⟩ := Finset.mem_filter.1 he
  have h0 : weightOn (0 : Space ι) (inst.vars e) = 0 := by
    rw [weightOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp
  omega

/-! ## The label -/

open Boolean
open Classical in
/-- **The paper's completeness label**, as a function on `X_U`:
`σ(x) = ⟪a, x_I⟫ + h_U(y)` for the decomposition `x = x_I + y` of
`UniqueGames.DKKMS.Completeness.Decomposition`.

`h_U` is evaluated as the pairing against the side condition's own witness `w_U`, which is what
`h_U` *is* on `H_U`. -/
def decompLabel (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (a x : Space ι) : F2 :=
  dotFun a (x + inst.reductionOff U I x)
    + dotFun (inst.rhsWitness U) (inst.reductionOff U I x)

omit [DecidableEq E] in
open Classical in
@[simp] theorem decompLabel_zero (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (a : Space ι) :
    decompLabel inst U I a 0 = 0 := by
  rw [decompLabel, reductionOff_zero, add_zero, map_zero, map_zero, add_zero]

open Boolean
omit [DecidableEq E] in
open Classical in
/-- The label is additive on `L`, because the decomposition is. -/
theorem decompLabel_add {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    (a : Space ι) {x x' : Space ι} (hx : x ∈ L) (hx' : x' ∈ L) :
    decompLabel inst U I a (x + x')
      = decompLabel inst U I a x + decompLabel inst U I a x' := by
  classical
  rw [decompLabel, decompLabel, decompLabel, reductionOff_add_of_mem hU hI hLsupp hx hx']
  rw [show x + x' + (inst.reductionOff U I x + inst.reductionOff U I x')
      = (x + inst.reductionOff U I x) + (x' + inst.reductionOff U I x') from by abel]
  simp only [map_add]
  abel

open Boolean Grassmann
open Classical in
/-- **The label as a local function on `L`.**  This is the assignment the completeness argument
hands to the vertex `(U, L)`. -/
def decompRes {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    (a : Space ι) : LocalFun L where
  toFun x := decompLabel inst U I a (x : Space ι)
  map_add' x x' := decompLabel_add hU hI hLsupp a x.2 x'.2
  map_smul' c x := by
    rcases f2_eq_zero_or_one c with h0 | h1
    · subst h0
      simp only [zero_smul, RingHom.id_apply, ZeroMemClass.coe_zero]
      rw [decompLabel_zero]
    · subst h1
      simp only [one_smul, RingHom.id_apply]

open Boolean
omit [DecidableEq E] in
open Classical in
@[simp] theorem decompRes_apply {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    (a : Space ι) (x : L) :
    decompRes hU hI hLsupp a x = decompLabel inst U I a (x : Space ι) :=
  rfl

/-! ## A closed form for the label

Unwinding both pairings turns `σ` into the global functional plus one term per equation the
correction touches, and that term is the *defect* of `a` at the equation — how far `a` is from
satisfying it.  So `σ` is `⟪a, ·⟫` repaired by exactly the equations that `x` makes heavy and that
do not lie inside `I`.
-/

/-- How far `a` is from satisfying `e`: zero exactly when it does. -/
def defect (inst : ThreeLin ι E) (a : Space ι) (e : E) : F2 :=
  dotFun a (inst.eqVec e) + inst.rhs e

omit [DecidableEq E] in
@[simp] theorem defect_eq_zero_iff {a : Space ι} {e : E} :
    inst.defect a e = 0 ↔ dotFun a (inst.eqVec e) = inst.rhs e := by
  rw [defect]
  generalize dotFun a (inst.eqVec e) = u
  generalize inst.rhs e = v
  revert u v
  decide

omit [DecidableEq E] in
open Classical in
/-- **Closed form for the label.**  `σ(x)` is the global functional `⟪a, x⟫` corrected by the
defect of `a` at each equation the decomposition's correction uses. -/
theorem decompLabel_eq_add_sum_defect {U : Finset E} (hU : inst.Legit U) (I : Set ι)
    (a x : Space ι) :
    decompLabel inst U I a x
      = dotFun a x
        + ∑ e ∈ U.filter fun e => 2 ≤ weightOn x (inst.vars e) ∧ ¬ ((inst.vars e : Set ι) ⊆ I),
            inst.defect a e := by
  classical
  have hsum : ∑ e ∈ U.filter fun e =>
        2 ≤ weightOn x (inst.vars e) ∧ ¬ ((inst.vars e : Set ι) ⊆ I), inst.defect a e
      = dotFun a (inst.reductionOff U I x)
        + dotFun (inst.rhsWitness U) (inst.reductionOff U I x) := by
    rw [reductionOff, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [defect, inst.dotFun_rhsWitness_eqVec hU (Finset.mem_filter.1 he).1]
  rw [decompLabel, hsum, map_add]
  abel

omit [DecidableEq E] in
open Classical in
/-- The label agrees with `⟪a, ·⟫` as soon as `a` satisfies the equations the correction reaches —
which is weaker than satisfying all of `U`. -/
theorem decompLabel_eq_dotFun_of_defect {U : Finset E} (hU : inst.Legit U) {I : Set ι}
    {a x : Space ι}
    (hsat : ∀ e ∈ U, 2 ≤ weightOn x (inst.vars e) → ¬ ((inst.vars e : Set ι) ⊆ I) →
      dotFun a (inst.eqVec e) = inst.rhs e) :
    decompLabel inst U I a x = dotFun a x := by
  classical
  rw [decompLabel_eq_add_sum_defect hU I a x, Finset.sum_eq_zero, add_zero]
  intro e he
  obtain ⟨heU, hheavy, hoff⟩ := Finset.mem_filter.1 he
  exact defect_eq_zero_iff.2 (hsat e heU hheavy hoff)

/-! ## Adding an equation to the argument

Adding `x_e` to the argument toggles whether `e` is heavy — its weight goes to `3 - w` — and
leaves every other equation of `U` untouched, since the equations are variable-disjoint.  So the
correction changes by exactly `x_e`, unless `e` lies inside `I`, where the correction never looks.

This is what carries the label across a class: the members of a class differ by their equation
spaces, and this says the label transforms the way the `(H_U, h_U)`-extension requires.
-/

omit [Fintype ι] [DecidableEq E] in
/-- Adding `x_e` complements the weight on `e`, hence flips heaviness there. -/
theorem weightOn_add_eqVec_self (inst : ThreeLin ι E) (x : Space ι) (e : E) :
    weightOn (x + inst.eqVec e) (inst.vars e) = 3 - weightOn x (inst.vars e) := by
  rw [weightOn_flip (fun i hi => by rw [eqVec_apply, ite_eq_left hi]), inst.card_vars e]

omit [Fintype ι] [DecidableEq E] in
/-- Adding `x_e` leaves the weight on every *other* equation of `U` alone: the equations are
variable-disjoint, so `x_e` vanishes there. -/
theorem weightOn_add_eqVec_other {U : Finset E} (hU : inst.Legit U) {e f : E} (he : e ∈ U)
    (hf : f ∈ U) (hne : f ≠ e) (x : Space ι) :
    weightOn (x + inst.eqVec e) (inst.vars f) = weightOn x (inst.vars f) := by
  classical
  rw [weightOn, weightOn]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro i hi
  have hzero : inst.eqVec e i = 0 := by
    rw [eqVec_apply, ite_eq_right]
    exact Finset.disjoint_left.1 (hU f hf e he hne) hi
  rw [Pi.add_apply, hzero, add_zero]

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **Adding `x_e` to the argument adds `x_e` to the correction** — unless `e` lies inside `I`,
which the correction never touches. -/
theorem reductionOff_add_eqVec {U : Finset E} (hU : inst.Legit U) (I : Set ι) (x : Space ι)
    {e : E} (he : e ∈ U) :
    inst.reductionOff U I (x + inst.eqVec e)
      = inst.reductionOff U I x
        + (if (inst.vars e : Set ι) ⊆ I then 0 else inst.eqVec e) := by
  classical
  funext p
  by_cases hpU : ∃ f ∈ U, p ∈ inst.vars f
  swap
  · -- outside the variables of `U` everything in sight vanishes
    push Not at hpU
    have hout : ∀ z : Space ι, inst.reductionOff U I z p = 0 := fun z =>
      (inst.mem_varSpace.1 (inst.eqSpace_le_varSpace U (inst.reductionOff_mem U I z))) p
        (fun hmem => by
          obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.1 hmem
          exact hpU f hf hpf)
    have hep : inst.eqVec e p = 0 := by
      rw [eqVec_apply, ite_eq_right]
      exact hpU e he
    rw [Pi.add_apply, hout, hout, zero_add]
    split
    · rfl
    · exact hep.symm
  obtain ⟨f, hf, hpf⟩ := hpU
  rw [Pi.add_apply, reductionOff_apply hU I _ hf hpf, reductionOff_apply hU I x hf hpf,
    apply_ite (fun g : Space ι => g p)]
  simp only [Pi.zero_apply]
  by_cases hfe : f = e
  · -- the toggled equation
    subst hfe
    rw [weightOn_add_eqVec_self, eqVec_apply, ite_eq_left hpf]
    by_cases hin : (inst.vars f : Set ι) ⊆ I
    · rw [ite_eq_left hin, ite_eq_right (fun h => h.2 hin), ite_eq_right (fun h => h.2 hin), add_zero]
    · rw [ite_eq_right hin]
      have hw := weightOn_le_card x (inst.vars f)
      rw [inst.card_vars f] at hw
      by_cases hheavy : 2 ≤ weightOn x (inst.vars f)
      · rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨hheavy, hin⟩]
        decide
      · rw [ite_eq_left ⟨by omega, hin⟩, ite_eq_right (fun h => hheavy h.1)]
        decide
  · -- every other equation is untouched
    rw [weightOn_add_eqVec_other hU he hf hfe, eqVec_apply,
      ite_eq_right (Finset.disjoint_left.1 (hU f hf e he hfe) hpf)]
    split <;> simp

omit [DecidableEq E] in
open Classical in
/-- **Adding an equation to the argument adds its right-hand side to the label.**  Both cases of
`reductionOff_add_eqVec` produce the same answer: if `e` lies outside `I` the correction absorbs
`x_e` and the pairing against `w_U` contributes `b_e`; if `e` lies inside `I` the correction is
unchanged and the pairing against `a` contributes `⟪a, x_e⟫`, which assignability makes `b_e`. -/
theorem decompLabel_add_eqVec {U : Finset E} (hU : inst.Legit U) (I : Set ι) (a x : Space ι)
    {e : E} (he : e ∈ U)
    (hsat : (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e) :
    decompLabel inst U I a (x + inst.eqVec e)
      = decompLabel inst U I a x + inst.rhs e := by
  classical
  rw [decompLabel, decompLabel, reductionOff_add_eqVec hU I x he]
  by_cases hin : (inst.vars e : Set ι) ⊆ I
  · -- the correction never looks at `e`; the pairing against `a` supplies `b_e`
    rw [ite_eq_left hin, add_zero,
      show x + inst.eqVec e + inst.reductionOff U I x
        = (x + inst.reductionOff U I x) + inst.eqVec e from by abel, map_add, hsat hin]
    abel
  · -- the correction absorbs `x_e`; the pairing against `w_U` supplies `b_e`
    rw [ite_eq_right hin,
      show x + inst.eqVec e + (inst.reductionOff U I x + inst.eqVec e)
        = x + inst.reductionOff U I x from by
          funext p
          simp only [Pi.add_apply]
          generalize x p = u
          generalize inst.eqVec e p = v
          generalize inst.reductionOff U I x p = w
          revert u v w
          decide]
    simp only [map_add]
    rw [inst.dotFun_rhsWitness_eqVec hU he]
    abel

open Classical in
/-- **The label respects the side condition.**  Shifting the argument by any combination of the
equations of `U` shifts the label by `h_U` of that combination.  This is the property that lets a
class representative's label unfold to the label at every member of the class. -/
theorem decompLabel_add_sum_eqVec {U : Finset E} (hU : inst.Legit U) (I : Set ι) (a x : Space ι)
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    {S : Finset E} (hS : S ⊆ U) :
    decompLabel inst U I a (x + ∑ e ∈ S, inst.eqVec e)
      = decompLabel inst U I a x + ∑ e ∈ S, inst.rhs e := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert e S hnew ih =>
      intro hS
      have heU : e ∈ U := hS (Finset.mem_insert_self e S)
      have hSU : S ⊆ U := fun f hf => hS (Finset.mem_insert_of_mem hf)
      rw [Finset.sum_insert hnew, Finset.sum_insert hnew,
        show x + (inst.eqVec e + ∑ f ∈ S, inst.eqVec f)
          = (x + ∑ f ∈ S, inst.eqVec f) + inst.eqVec e from by abel,
        decompLabel_add_eqVec hU I a _ heU (hsat e heU), ih hSU]
      abel

open Grassmann
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- An element of `H_U` is the sum of the indicators of a sub-tuple: over `F₂` the coefficients
are `0` or `1`, so the combination is determined by which equations it uses. -/
theorem exists_subset_sum_eqVec {U : Finset E} {y : Space ι} (hy : y ∈ inst.eqSpace U) :
    ∃ S ⊆ U, y = ∑ e ∈ S, inst.eqVec e := by
  classical
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hy
  refine ⟨U.filter fun e => c e = 1, Finset.filter_subset _ _, ?_⟩
  rw [hc, ← Finset.sum_filter_add_sum_filter_not U (fun e => c e = 1)
    (fun e => c e • inst.eqVec e)]
  have hzero : ∑ e ∈ U.filter (fun e => ¬ (c e = 1)), c e • inst.eqVec e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨-, hne⟩ := Finset.mem_filter.1 he
    rcases f2_eq_zero_or_one (c e) with h0 | h1
    · rw [h0, zero_smul]
    · exact absurd h1 hne
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2, one_smul]

open Classical in
/-- **The side-condition property in its final form.**  Shifting the argument by an element of
`H_U` shifts the label by `h_U` of that element. -/
theorem decompLabel_add_mem_eqSpace {U : Finset E} (hU : inst.Legit U) (I : Set ι) (a x : Space ι)
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    {y : Space ι} (hy : y ∈ inst.eqSpace U) :
    decompLabel inst U I a (x + y)
      = decompLabel inst U I a x + dotFun (inst.rhsWitness U) y := by
  classical
  obtain ⟨S, hS, rfl⟩ := exists_subset_sum_eqVec hy
  rw [decompLabel_add_sum_eqVec hU I a x hsat hS, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun e he =>
    (inst.dotFun_rhsWitness_eqVec hU (hS he)).symm)

/-! ## The label extends `h_U`

The paper's `σ` is built to be a *side-condition-respecting* function: it must agree with `h_U` on
`H_U`, since that is what lets `Ã(𝒞)` unfold to `A(U, L)` at every member of a class.  The closed
form makes this a one-line case analysis per equation.

The hypothesis is precisely the paper's assignability, "`I_U(L)` contains no equation from `Eq'`".
Equations *outside* `I` need no hypothesis at all: for those, the defect term added by the
correction cancels the pairing against `a` and leaves `b_e` behind, which is exactly `h_U`.  It is
the equations *inside* `I` that the correction skips, and those must be satisfied outright.
-/

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- A combination of equation indicators has weight `3` on the equations it uses and `0` on the
rest — the equations of `U` are variable-disjoint, so no cancellation can occur. -/
theorem weightOn_of_mem_eqSpace {U : Finset E} (hU : inst.Legit U) (c : E → F2) {e₀ : E}
    (he₀ : e₀ ∈ U) :
    weightOn (∑ e ∈ U, c e • inst.eqVec e) (inst.vars e₀) = if c e₀ = 1 then 3 else 0 := by
  classical
  rw [weightOn]
  by_cases h1 : c e₀ = 1
  · rw [ite_eq_left h1, Finset.filter_true_of_mem, inst.card_vars e₀]
    intro i hi
    rw [sum_smul_eqVec_apply hU he₀ hi, h1]
  · rw [ite_eq_right h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    rw [sum_smul_eqVec_apply hU he₀ hi]
    exact h1

open Grassmann
open Classical in
/-- **The label agrees with `h_U` on `H_U`.**  On an equation the correction reaches, the added
defect cancels the pairing against `a` and leaves the right-hand side; on an equation inside `I`
there is no correction, and assignability makes `a` give the right-hand side directly. -/
theorem decompLabel_eq_rhsWitness_of_mem_eqSpace {U : Finset E} (hU : inst.Legit U) {I : Set ι}
    {a y : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    (hy : y ∈ inst.eqSpace U) :
    decompLabel inst U I a y = dotFun (inst.rhsWitness U) y := by
  classical
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hy
  subst hc
  -- both pairings expand over the same index set
  have hexp : ∀ w : Space ι, dotFun w (∑ e ∈ U, c e • inst.eqVec e)
      = ∑ e ∈ U, c e * dotFun w (inst.eqVec e) := by
    intro w
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul]
  rw [decompLabel_eq_add_sum_defect hU, hexp, hexp,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [weightOn_of_mem_eqSpace hU c he, inst.dotFun_rhsWitness_eqVec hU he, defect]
  by_cases h1 : c e = 1
  · rw [ite_eq_left h1, h1, one_mul, one_mul]
    by_cases hin : (inst.vars e : Set ι) ⊆ I
    · -- no correction: assignability supplies the right-hand side
      rw [ite_eq_right (by simp [hin]), add_zero]
      exact hsat e he hin
    · -- corrected: the defect cancels the pairing against `a`
      rw [ite_eq_left (by simpa using hin)]
      generalize dotFun a (inst.eqVec e) = u
      generalize inst.rhs e = v
      revert u v
      decide
  · have h0 : c e = 0 := by
      rcases f2_eq_zero_or_one (c e) with h | h
      · exact h
      · exact absurd h h1
    rw [ite_eq_right h1, h0, zero_mul, zero_mul, ite_eq_right (by simp), add_zero]

/-! ## When the label is the global one

The correction is a combination of equations of `U`, and pairing it against `a` gives the same
answer as pairing it against `w_U` as soon as `a` satisfies those equations.  In that case the two
terms of `σ` cancel down to `⟪a, x⟫`, and the label *is* the global assignment.
-/

omit [DecidableEq E] in
open Classical in
/-- **The label collapses to the global one on the equations `a` satisfies.** -/
theorem decompLabel_eq_dotFun {U : Finset E} (hU : inst.Legit U) {I : Set ι} {a x : Space ι}
    (hsat : ∀ e ∈ U, dotFun a (inst.eqVec e) = inst.rhs e) :
    decompLabel inst U I a x = dotFun a x := by
  classical
  have hcancel : dotFun a (inst.reductionOff U I x)
      = dotFun (inst.rhsWitness U) (inst.reductionOff U I x) := by
    rw [reductionOff, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [hsat e (Finset.mem_filter.1 he).1, inst.dotFun_rhsWitness_eqVec hU (Finset.mem_filter.1 he).1]
  rw [decompLabel, map_add, hcancel]
  generalize dotFun a x = u
  generalize dotFun (inst.rhsWitness U) (inst.reductionOff U I x) = v
  revert u v
  decide

open Boolean
omit [DecidableEq E] in
open Classical in
/-- Hence, on a tuple all of whose equations `a` satisfies, the decomposition label is the global
strategy `globalRes (dotFun a)`, on which the completeness argument of
`UniqueGames.DKKMS.Completeness.GlobalStrategy` runs. -/
theorem decompRes_eq_globalRes {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I) {a : Space ι}
    (hsat : ∀ e ∈ U, dotFun a (inst.eqVec e) = inst.rhs e) :
    decompRes hU hI hLsupp a = globalRes (dotFun a) L := by
  ext x
  rw [decompRes_apply, globalRes_apply, decompLabel_eq_dotFun hU hsat]

end ThreeLin

end UniqueGames.DKKMS
