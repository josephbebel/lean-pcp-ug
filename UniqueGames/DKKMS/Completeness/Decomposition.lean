import UniqueGames.DKKMS.Reduction.Singled

/-!
# DKKMS Section 5.1: the decomposition `x = x_I + y`

In the completeness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Section 5.1), the assignment is defined by

> Every `x ∈ L` can be written uniquely as a sum `x = x_I + y` where
> `x_I ∈ span {x_i | i ∈ I(𝒞)}` and `y ∈ span {x_e | e ⊆ U, e ⊄ I(𝒞)} ⊆ H_U`.
> We define `σ : L → F₂` by `σ(x) := ⟨a, x_I⟩ + h(y)`.

and consistency between the `A` and `B` labels is asserted "directly from the definition".  This
file proves that decomposition: existence (`exists_decomposition`, and with `y` confined to the
equations outside `I`, `support_add_reductionOff_subset`), uniqueness (`decomposition_unique`,
`existsUnique_decomposition`), and independence of the label value from the decomposition
(`dotFun_eq_of_support`).

## Why it holds, and why no reducedness is needed

Work equation by equation.  `L ⊆ X_U`, so `x` is supported on the variables of `U`, and the
equations of `U` are pairwise disjoint, so each equation can be treated separately.  On an
equation `e` the correction `y` can only contribute `0` or all-ones, and the four possible weights
of `x` on `e` are all covered:

* weight `0` — take nothing; `x_I` is `0` there.
* weight `1` — the single `1` *is* singled out by `x` (the other two are `0`, hence equal to
  each other and different from it), so it may stay in `x_I`.
* weight `2` — add `x_e`, leaving a single `1` at the coordinate where `x` was `0`; that
  coordinate is singled out by `x` (the other two are `1`), so again it may stay in `x_I`.
* weight `3` — add `x_e`, leaving nothing.

So the correction is `ThreeLin.reduction` (module `UniqueGames.DKKMS.Reduction.Reduced`), and the
surviving coordinates are singled out *by `x` itself*, which places them in
`I_U(L) = singledSet inst U L` rather than merely in the singled-out set of the corrected vector.
Unlike the reduced representatives of Section 4.3, no hypothesis on `L` beyond `L ⊆ X_U` is used.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Grassmann Boolean Grassmann

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

omit [Fintype ι] [DecidableEq E] in
/-- The correction `y` of the paper's decomposition lies in `H_U`, as it must. -/
theorem reduction_mem_eqSpace (U : Finset E) (x : Space ι) :
    inst.reduction U x ∈ inst.eqSpace U :=
  inst.reduction_mem U x

omit [Fintype ι] in
/-- **The singled part of the decomposition is supported on `I_U(L)`.**

This is the existence half of the paper's `x = x_I + y`: take `y = reduction U x ∈ H_U` and
`x_I = x + y`; the claim is that `x_I` is supported on the singled-out set of `L`.  The surviving
coordinates are singled out by `x` itself, which is why they land in `I_U(L)` and not merely in
the singled-out set of `x_I`. -/
theorem support_add_reduction_subset {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} (hL : L ≤ inst.varSpace U)
    {x : Space ι} (hx : x ∈ L) {p : ι}
    (hp : (x + inst.reduction U x) p ≠ 0) :
    p ∈ singledSet inst U L := by
  classical
  -- `p` lies in some equation of `U`, else both summands vanish there
  have hpU : ∃ e ∈ U, p ∈ inst.vars e := by
    by_contra hcon
    push Not at hcon
    have hxp : x p = 0 := (inst.mem_varSpace.1 (hL hx)) p (by
      intro hmem
      obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hmem
      exact hcon e he hpe)
    have hyp : inst.reduction U x p = 0 :=
      (inst.mem_varSpace.1 (inst.eqSpace_le_varSpace U (inst.reduction_mem U x))) p (by
        intro hmem
        obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hmem
        exact hcon e he hpe)
    exact hp (by rw [Pi.add_apply, hxp, hyp, add_zero])
  obtain ⟨e, he, hpe⟩ := hpU
  by_cases hheavy : 2 ≤ weightOn x (inst.vars e)
  · -- the equation was corrected; the survivor is the coordinate where `x` vanished
    have hred : inst.reduction U x p = 1 := by
      rw [inst.reduction_apply hU x he hpe, ite_eq_left hheavy]
    have hxp : x p = 0 := by
      rcases f2_eq_zero_or_one (x p) with h0 | h1
      · exact h0
      · exact absurd (by rw [Pi.add_apply, h1, hred]; decide) hp
    -- the weight is exactly two, since the corrected vector is nonzero at `p`
    have hflip : ∀ i ∈ inst.vars e, inst.reduction U x i = 1 := by
      intro i hi
      rw [inst.reduction_apply hU x he hi, ite_eq_left hheavy]
    have hwt : weightOn (x + inst.reduction U x) (inst.vars e) = 3 - weightOn x (inst.vars e) := by
      rw [weightOn_flip hflip, inst.card_vars e]
    have hpos : 1 ≤ weightOn (x + inst.reduction U x) (inst.vars e) := by
      refine Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hpe, ?_⟩⟩
      rcases f2_eq_zero_or_one ((x + inst.reduction U x) p) with h0 | h1
      · exact absurd h0 hp
      · exact h1
    have hle : weightOn x (inst.vars e) ≤ 3 := by
      have := weightOn_le_card x (inst.vars e)
      rwa [inst.card_vars e] at this
    have hexact : 2 ≤ weightOn x (inst.vars e) := hheavy
    have hother : ∀ q ∈ inst.vars e, q ≠ p → x q = 1 :=
      eq_one_of_weight_two_of_eq_zero hexact hpe hxp
    exact ⟨x, hx, singledAt_of_others_one he hpe hxp hother⟩
  · -- the equation was untouched; the survivor is the unique `1` of `x`
    have hred : inst.reduction U x p = 0 := by
      rw [inst.reduction_apply hU x he hpe, ite_eq_right hheavy]
    have hxp : x p = 1 := by
      rcases f2_eq_zero_or_one (x p) with h0 | h1
      · exact absurd (by rw [Pi.add_apply, h0, hred]; decide) hp
      · exact h1
    exact ⟨x, hx, singledAt_of_weight_le_one he (by omega) hpe hxp⟩

omit [Fintype ι] in
/-- **The paper's decomposition, existence half.**  Every vector of a subspace of `X_U` splits as
a vector supported on `I_U(L)` plus a vector of `H_U`. -/
theorem exists_decomposition {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} (hL : L ≤ inst.varSpace U) {x : Space ι} (hx : x ∈ L) :
    ∃ xI y : Space ι, x = xI + y ∧ y ∈ inst.eqSpace U ∧
      ∀ p, xI p ≠ 0 → p ∈ singledSet inst U L := by
  refine ⟨x + inst.reduction U x, inst.reduction U x, ?_, inst.reduction_mem U x, ?_⟩
  · rw [add_assoc, add_self_eq_zero, add_zero]
  · intro p hp
    exact support_add_reduction_subset hU hL hx hp

/-! ## Confining the correction to the equations outside `I`

The paper's `y` ranges over `span {x_e : e ⊆ U, e ⊄ I}` — equations lying *inside* `I` are
excluded, and that exclusion is what makes the decomposition unique.  `reduction` corrects every
heavy equation, including those inside `I`.  Skipping the latter costs nothing: on an equation
contained in `I` the vector is already supported on `I`, so no correction is needed there.
-/

open Classical in
/-- The correction of `exists_decomposition`, restricted to the equations *not* contained in
`I` — the paper's index set for `y`. -/
def reductionOff (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (x : Space ι) : Space ι :=
  ∑ e ∈ U.filter fun e => 2 ≤ weightOn x (inst.vars e) ∧ ¬ ((inst.vars e : Set ι) ⊆ I),
    inst.eqVec e

omit [Fintype ι] [DecidableEq E] in
theorem reductionOff_mem (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (x : Space ι) :
    inst.reductionOff U I x ∈ inst.eqSpace U := by
  classical
  refine Submodule.sum_mem _ ?_
  intro e he
  exact inst.eqVec_mem_eqSpace (Finset.mem_filter.1 he).1

open Boolean Grassmann
omit [Fintype ι] in
open Classical in
/-- On the variables of an equation of `U`, the restricted correction is the indicator of "this
equation is heavy and not inside `I`". -/
theorem reductionOff_apply {U : Finset E} (hU : inst.Legit U) (I : Set ι) (x : Space ι) {e₀ : E}
    (he₀ : e₀ ∈ U) {i : ι} (hi : i ∈ inst.vars e₀) :
    inst.reductionOff U I x i =
      if 2 ≤ weightOn x (inst.vars e₀) ∧ ¬ ((inst.vars e₀ : Set ι) ⊆ I) then 1 else 0 := by
  classical
  rw [reductionOff, Finset.sum_apply]
  by_cases hcase : 2 ≤ weightOn x (inst.vars e₀) ∧ ¬ ((inst.vars e₀ : Set ι) ⊆ I)
  · rw [ite_eq_left hcase, Finset.sum_eq_single e₀]
    · rw [eqVec_apply, ite_eq_left hi]
    · intro f hf hne
      rw [eqVec_apply, ite_eq_right]
      exact Finset.disjoint_left.1
        (hU e₀ he₀ f (Finset.mem_filter.1 hf).1 (Ne.symm hne)) hi
    · intro hcon
      exact absurd (Finset.mem_filter.2 ⟨he₀, hcase⟩) hcon
  · rw [ite_eq_right hcase]
    refine Finset.sum_eq_zero ?_
    intro f hf
    rw [eqVec_apply, ite_eq_right]
    intro hmem
    by_cases hfe : f = e₀
    · subst hfe
      exact hcase (Finset.mem_filter.1 hf).2
    · exact Finset.disjoint_left.1
        (hU e₀ he₀ f (Finset.mem_filter.1 hf).1 (Ne.symm hfe)) hi hmem

omit [Fintype ι] in
/-- **The paper's decomposition, with `y` confined to the equations outside `I`.**  This is the
form uniqueness is stated for.  On an equation contained in `I` no correction happens, and none is
needed: the vector is already supported on `I` there. -/
theorem support_add_reductionOff_subset {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι}
    (hI : singledSet inst U L ⊆ I) {x : Space ι} (hx : x ∈ L)
    (hxsupp : ∀ q, x q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I) {p : ι}
    (hp : (x + inst.reductionOff U I x) p ≠ 0) :
    p ∈ I := by
  classical
  by_cases hpU : ∃ e ∈ U, p ∈ inst.vars e
  swap
  · -- `p` misses every equation of `U`, so the correction vanishes there and `x` decides
    push Not at hpU
    have hyp : inst.reductionOff U I x p = 0 :=
      (inst.mem_varSpace.1 (inst.eqSpace_le_varSpace U (inst.reductionOff_mem U I x))) p
        (fun hmem => by
          obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hmem
          exact hpU e he hpe)
    have hxp : x p ≠ 0 := fun h0 => hp (by rw [Pi.add_apply, h0, hyp, add_zero])
    rcases hxsupp p hxp with hmem | hmem
    · obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.1 hmem
      exact absurd hpe (hpU e he)
    · exact hmem
  obtain ⟨e, he, hpe⟩ := hpU
  by_cases hin : (inst.vars e : Set ι) ⊆ I
  · -- an equation inside `I` needs no correction, and `p` is already in `I`
    exact hin (by simpa using hpe)
  · -- otherwise the argument of `support_add_reduction_subset` applies verbatim
    refine hI ?_
    by_cases hheavy : 2 ≤ weightOn x (inst.vars e)
    · have hred : inst.reductionOff U I x p = 1 := by
        rw [reductionOff_apply hU I x he hpe, ite_eq_left ⟨hheavy, hin⟩]
      have hxp : x p = 0 := by
        rcases f2_eq_zero_or_one (x p) with h0 | h1
        · exact h0
        · exact absurd (by rw [Pi.add_apply, h1, hred]; decide) hp
      exact ⟨x, hx, singledAt_of_others_one he hpe hxp
        (eq_one_of_weight_two_of_eq_zero hheavy hpe hxp)⟩
    · have hred : inst.reductionOff U I x p = 0 := by
        rw [reductionOff_apply hU I x he hpe, ite_eq_right (fun h => hheavy h.1)]
      have hxp : x p = 1 := by
        rcases f2_eq_zero_or_one (x p) with h0 | h1
        · exact absurd (by rw [Pi.add_apply, h0, hred]; decide) hp
        · exact h1
      exact ⟨x, hx, singledAt_of_weight_le_one he (by omega) hpe hxp⟩

omit [Fintype ι] [DecidableEq E] in
/-- The hypothesis `support_add_reductionOff_subset` needs, in the shape the `A` side supplies it:
`L ⊆ X_U` means every vector of `L` is supported on the variables of `U` outright. -/
theorem support_or_mem_of_le_varSpace {U : Finset E} {L : Submodule F2 (Space ι)}
    (hL : L ≤ inst.varSpace U) (I : Set ι) {x : Space ι} (hx : x ∈ L) :
    ∀ q, x q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I := by
  intro q hq
  refine Or.inl ?_
  by_contra hcon
  exact hq ((inst.mem_varSpace.1 (hL hx)) q hcon)

/-! ## The label does not depend on the decomposition

The paper argues that `x = x_I + y` is *unique*, so `σ(x) := ⟨a, x_I⟩ + h(y)` is well defined.
Its `y` is constrained to `span {x_e : e ⊆ U, e ⊄ I}`, while the `y` of `exists_decomposition`
may also use equations lying *inside* `I`.  That difference is harmless because of the
assignability hypothesis: moving an equation `e ⊆ I` between `x_I` and `y` changes `⟨a, x_I⟩` by
`⟨a, x_e⟩` and `h(y)` by `b_e`, and these are equal because `a` satisfies every equation inside
`I`.  So the value of the label is the same for any two admissible decompositions
(`dotFun_eq_of_support`).  The confined decomposition is moreover unique
(`decomposition_unique`).
-/

omit [Fintype ι] [DecidableEq E] in
/-- On the variables of one equation of `U`, a combination of the equation indicators takes the
value of that equation's coefficient, since the other equations of `U` are disjoint from it.

(`ThreeLin.sum_eqVec_apply` is the same fact for a sum indexed by the *subtype* `↥U`; this
form matches the expansion `mem_eqSpace_iff` produces, which is indexed by the `Finset`.) -/
theorem sum_smul_eqVec_apply {U : Finset E} (hU : inst.Legit U) {c : E → F2} {e : E} (he : e ∈ U)
    {i : ι} (hi : i ∈ inst.vars e) :
    (∑ f ∈ U, c f • inst.eqVec f) i = c e := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single e]
  · rw [Pi.smul_apply, eqVec_apply, ite_eq_left hi, smul_eq_mul, mul_one]
  · intro f hf hfe
    rw [Pi.smul_apply, eqVec_apply, ite_eq_right, smul_zero]
    exact Finset.disjoint_left.1 (hU e he f hf (Ne.symm hfe)) hi
  · intro hcon
    exact absurd he hcon

open Grassmann
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **An element of `H_U` supported on `I` uses only equations lying inside `I`.**  If an equation
occurs in the expansion at all, the combination is `1` on all three of its variables, so the whole
equation is inside the support. -/
theorem mem_eqSpace_filter_of_support {U : Finset E} (hU : inst.Legit U) {I : Set ι}
    {d : Space ι} (hd : d ∈ inst.eqSpace U) (hsupp : ∀ p, d p ≠ 0 → p ∈ I) :
    d ∈ inst.eqSpace (U.filter fun e => (inst.vars e : Set ι) ⊆ I) := by
  classical
  obtain ⟨c, hc⟩ := mem_eqSpace_iff.1 hd
  -- the coefficient of an equation not inside `I` must vanish
  have hzero : ∀ e ∈ U, ¬ ((inst.vars e : Set ι) ⊆ I) → c e = 0 := by
    intro e he hnot
    rcases f2_eq_zero_or_one (c e) with h0 | h1
    · exact h0
    · exact absurd (fun p hp => hsupp p (by
        rw [hc, sum_smul_eqVec_apply hU he (by simpa using hp), h1]
        decide)) hnot
  -- so the expansion is supported on the filtered tuple
  have hsplit : d = ∑ e ∈ U.filter fun e => (inst.vars e : Set ι) ⊆ I, c e • inst.eqVec e := by
    rw [hc, ← Finset.sum_filter_add_sum_filter_not U
      (fun e => (inst.vars e : Set ι) ⊆ I) (fun e => c e • inst.eqVec e)]
    have : ∑ e ∈ U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I), c e • inst.eqVec e = 0 := by
      refine Finset.sum_eq_zero ?_
      intro e he
      obtain ⟨heU, hnot⟩ := Finset.mem_filter.1 he
      rw [hzero e heU hnot, zero_smul]
    rw [this, add_zero]
  rw [hsplit]
  exact Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ _ (inst.eqVec_mem_eqSpace he)

omit [DecidableEq E] in
open Classical in
/-- **The label is well defined.**  If `a` satisfies every equation of `U` lying inside `I`, then
any element of `H_U` supported on `I` pairs the same way against `a` as against the side
condition's own witness.  This is exactly the cancellation that makes two admissible
decompositions give the same `σ(x)`. -/
theorem dotFun_eq_of_support {U : Finset E} (hU : inst.Legit U) {I : Set ι} {a d : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    (hd : d ∈ inst.eqSpace U) (hsupp : ∀ p, d p ≠ 0 → p ∈ I) :
    dotFun a d = dotFun (inst.rhsWitness U) d := by
  classical
  refine inst.eqOn_eqSpace_of_agrees (U := U.filter fun e => (inst.vars e : Set ι) ⊆ I) ?_ d
    (mem_eqSpace_filter_of_support hU hd hsupp)
  intro e he
  obtain ⟨heU, hsub⟩ := Finset.mem_filter.1 he
  rw [hsat e heU hsub, inst.dotFun_rhsWitness_eqVec hU heU]

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **The confined decomposition is unique.**  A combination of equations *none* of which lies
inside `I` cannot be supported on `I`: the equations of `U` are variable-disjoint, so an equation
occurring in the combination shows up on all of its own variables, one of which is outside `I`. -/
theorem eq_zero_of_support_of_mem_eqSpace_not_subset {U : Finset E} (hU : inst.Legit U)
    {I : Set ι} {d : Space ι}
    (hd : d ∈ inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)))
    (hsupp : ∀ p, d p ≠ 0 → p ∈ I) :
    d = 0 := by
  classical
  have hlegit : inst.Legit (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)) :=
    fun e he e' he' hne =>
      hU e (Finset.filter_subset _ _ he) e' (Finset.filter_subset _ _ he') hne
  have hmem := mem_eqSpace_filter_of_support hlegit hd hsupp
  have hempty :
      (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)).filter
        (fun e => (inst.vars e : Set ι) ⊆ I) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => (Finset.mem_filter.1 he).2
  rw [hempty, eqSpace, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot] at hmem
  exact hmem

theorem f2_eq_of_add_eq_zero : ∀ a b : F2, a + b = 0 → a = b := by decide

open Grassmann
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **Uniqueness of the paper's decomposition.**  Two splittings of the same vector into a part
supported on `I` and a combination of the equations outside `I` agree in both components.  This is
the statement `σ(x) = ⟪a, x_I⟫ + h(y)` is well defined by. -/
theorem decomposition_unique {U : Finset E} (hU : inst.Legit U) {I : Set ι}
    {xI y xI' y' : Space ι} (heq : xI + y = xI' + y')
    (hxI : ∀ p, xI p ≠ 0 → p ∈ I) (hxI' : ∀ p, xI' p ≠ 0 → p ∈ I)
    (hy : y ∈ inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)))
    (hy' : y' ∈ inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I))) :
    xI = xI' ∧ y = y' := by
  classical
  -- the difference is at once supported on `I` and free of equations inside `I`
  have hdiff : y + y' = xI + xI' := by
    funext p
    have hp := congrFun heq p
    simp only [Pi.add_apply] at hp ⊢
    revert hp
    generalize xI p = a; generalize y p = b; generalize xI' p = c; generalize y' p = d
    revert a b c d
    decide
  have hzero : y + y' = 0 := by
    refine eq_zero_of_support_of_mem_eqSpace_not_subset hU (Submodule.add_mem _ hy hy') ?_
    intro p hp
    rw [hdiff] at hp
    rcases f2_eq_zero_or_one (xI p) with h0 | h1
    · exact hxI' p fun hcon => hp (by simp [Pi.add_apply, h0, hcon])
    · exact hxI p (by rw [h1]; decide)
  refine ⟨?_, ?_⟩
  · funext p
    exact f2_eq_of_add_eq_zero _ _ (by
      have := congrFun (hdiff ▸ hzero : xI + xI' = 0) p
      simpa using this)
  · funext p
    exact f2_eq_of_add_eq_zero _ _ (by
      have := congrFun hzero p
      simpa using this)

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- The restricted correction lands in the paper's span for `y`: the equations *outside* `I`. -/
theorem reductionOff_mem_filter (inst : ThreeLin ι E) (U : Finset E) (I : Set ι) (x : Space ι) :
    inst.reductionOff U I x ∈
      inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)) := by
  classical
  refine Submodule.sum_mem _ ?_
  intro e he
  obtain ⟨heU, hheavy, hoff⟩ := Finset.mem_filter.1 he
  exact inst.eqVec_mem_eqSpace (Finset.mem_filter.2 ⟨heU, hoff⟩)

open Boolean
omit [Fintype ι] in
open Classical in
/-- **The paper's decomposition, in full.**  For any `I` containing the singled-out set, every
vector of `L` splits *uniquely* as a part supported on `I` plus a combination of the equations of
`U` that are not contained in `I`.

Existence is `support_add_reductionOff_subset` (the correction is `reductionOff`, which skips the
equations inside `I` precisely because none is needed there); uniqueness is
`decomposition_unique`. -/
theorem existsUnique_decomposition {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι}
    (hI : singledSet inst U L ⊆ I) {x : Space ι} (hx : x ∈ L)
    (hxsupp : ∀ q, x q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I) :
    ∃ xI y : Space ι, x = xI + y ∧
      (∀ p, xI p ≠ 0 → p ∈ I) ∧
      y ∈ inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)) ∧
      ∀ xI' y' : Space ι, x = xI' + y' → (∀ p, xI' p ≠ 0 → p ∈ I) →
        y' ∈ inst.eqSpace (U.filter fun e => ¬ ((inst.vars e : Set ι) ⊆ I)) →
        xI' = xI ∧ y' = y := by
  classical
  refine ⟨x + inst.reductionOff U I x, inst.reductionOff U I x, ?_, ?_,
    inst.reductionOff_mem_filter U I x, ?_⟩
  · funext p
    simp only [Pi.add_apply]
    generalize x p = a; generalize inst.reductionOff U I x p = b
    revert a b
    decide
  · intro p hp
    exact support_add_reductionOff_subset hU hI hx hxsupp hp
  · intro xI' y' heq' hxI' hy'
    refine decomposition_unique hU (heq'.symm.trans ?_) hxI' ?_ hy'
      (inst.reductionOff_mem_filter U I x)
    · funext p
      simp only [Pi.add_apply]
      generalize x p = a; generalize inst.reductionOff U I x p = b
      revert a b
      decide
    · intro p hp
      exact support_add_reductionOff_subset hU hI hx hxsupp hp

end ThreeLin

end UniqueGames.DKKMS
