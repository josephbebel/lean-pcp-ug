import UniqueGames.DKKMS.Completeness.Label
import UniqueGames.DKKMS.Reduction.Unfolding

/-!
# DKKMS Section 5.1: the label unfolds correctly

The second-to-last step of the completeness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?* (Section 5.1), is

> For each assigned `𝒞`, the unfolding of `Ã(𝒞)` coincides with `A` for every `(U,L) ∈ 𝒞`.
> To see this, fix `𝒞` and a representative `(U₀,L₀)` and let us unfold `σ : L₀ → F₂` to some
> `(U,L)`.  We look at `g_U : L₀ + H_{U₀} + H_U → F₂`, the unique linear function that extends
> `σ`.  Tracing the definitions we see that the restriction of `g_U` to `L` is `A(U,L)`.

This file carries out the "tracing the definitions".  The decomposition label is not merely
*a* function on `L`: it is the restriction of a single function on all of `F₂ⁿ` (`decompLabel`),
which is linear on `L + H_U` and already agrees with `h_U` on `H_U`.  So the
`(H_U, h_U)`-extension of its restriction to `L` has to be its restriction to `L + H_U`
(`unfoldFull_decompRes`), and restricting that back down to any subspace gives the label there
(`unfoldAt_decompRes`).

This is the analogue of `ThreeLin.unfoldFull_globalRes`, which says the same for the global
strategy `⟪a, ·⟫`, and it applies where `⟪a, ·⟫` does not: when `a` fails some equations of `U`
but none inside `I`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## The paper's uniqueness parenthetical, and what it buys

> (Uniqueness is because these spaces intersect at `{0}`: the equations `e ∈ U` are pairwise
> disjoint and for each `e ⊄ I(𝒞)` there can be at most a single `i ∈ I ∩ e`.)

That parenthetical is a structural fact about `I_U(L)`, and it is proved here from
`singledSet_third_of_two`: two singled-out variables of an equation force the third, so an
equation meeting `I` twice lies inside `I` entirely.

Its consequence is the step the class-level argument turns on.  A vector supported on `I` is
light on every equation outside `I`, so the correction never fires and the label is simply
`⟪a, ·⟫` there.  That is the paper's implicit "`g(x_I) = ⟪a, x_I⟫`".
-/

omit [Fintype ι] in
/-- **An equation meeting `I_U(L)` twice lies inside it.**  The paper's "at most a single
`i ∈ I ∩ e`" for `e ⊄ I(𝒞)`, contrapositive. -/
theorem vars_subset_singledSet_of_two {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {e : E} (he : e ∈ U) {i j : ι} (hij : i ≠ j)
    (hi : i ∈ inst.vars e) (hj : j ∈ inst.vars e)
    (hiI : i ∈ singledSet inst U L) (hjI : j ∈ singledSet inst U L) :
    (inst.vars e : Set ι) ⊆ singledSet inst U L := by
  classical
  intro p hp'
  have hp : p ∈ inst.vars e := by simpa using hp'
  by_cases hpi : p = i
  · rw [hpi]; exact hiI
  by_cases hpj : p = j
  · rw [hpj]; exact hjI
  obtain ⟨x₁, hx₁, h₁⟩ := hiI
  obtain ⟨x₂, hx₂, h₂⟩ := hjI
  exact singledSet_third_of_two hU he hp hi hj hpi hpj hij hx₁ hx₂ h₁ h₂

omit [Fintype ι] in
/-- **A vector supported on `I_U(L)` is light on every equation outside it.** -/
theorem weightOn_le_one_of_support_singledSet {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {e : E} (he : e ∈ U)
    (hnot : ¬ ((inst.vars e : Set ι) ⊆ singledSet inst U L))
    {z : Space ι} (hz : ∀ p, z p ≠ 0 → p ∈ singledSet inst U L) :
    weightOn z (inst.vars e) ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcon
  obtain ⟨hie, hi1⟩ := Finset.mem_filter.1 hi
  obtain ⟨hje, hj1⟩ := Finset.mem_filter.1 hj
  refine hnot (vars_subset_singledSet_of_two hU he hij hie hje ?_ ?_)
  · exact hz i (by rw [hi1]; decide)
  · exact hz j (by rw [hj1]; decide)

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- **A vector supported on `I_U(L)` needs no correction.** -/
theorem reductionOff_eq_zero_of_support {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {z : Space ι}
    (hz : ∀ p, z p ≠ 0 → p ∈ singledSet inst U L) :
    inst.reductionOff U (singledSet inst U L) z = 0 := by
  classical
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨heU, hheavy, hoff⟩ := Finset.mem_filter.1 he
  exact absurd (weightOn_le_one_of_support_singledSet hU heU hoff hz) (by omega)

open Boolean
omit [DecidableEq E] in
open Classical in
/-- **On the singled part the label is just `⟪a, ·⟫`.**  This is the paper's unstated
`g(x_I) = ⟪a, x_I⟫`, and with it the label's defining formula `σ(x) = ⟪a, x_I⟫ + h(y)` is
recovered from `decompLabel` exactly as written. -/
theorem decompLabel_eq_dotFun_of_support {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {a z : Space ι}
    (hz : ∀ p, z p ≠ 0 → p ∈ singledSet inst U L) :
    decompLabel inst U (singledSet inst U L) a z = dotFun a z := by
  classical
  rw [decompLabel, reductionOff_eq_zero_of_support hU hz, add_zero, map_zero, add_zero]

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- The general-`I` form: if the argument is light on every equation outside `I`, the correction
never fires.  `reductionOff_eq_zero_of_support` is the case `I = I_U(L)`. -/
theorem reductionOff_eq_zero_of_light {U : Finset E} {I : Set ι} {z : Space ι}
    (hlight : ∀ e ∈ U, ¬ ((inst.vars e : Set ι) ⊆ I) → weightOn z (inst.vars e) ≤ 1) :
    inst.reductionOff U I z = 0 := by
  classical
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨heU, hheavy, hoff⟩ := Finset.mem_filter.1 he
  exact absurd (hlight e heU hoff) (by omega)

omit [DecidableEq E] in
open Classical in
/-- The general-`I` form of `decompLabel_eq_dotFun_of_support`. -/
theorem decompLabel_eq_dotFun_of_light {U : Finset E} {I : Set ι} {a z : Space ι}
    (hlight : ∀ e ∈ U, ¬ ((inst.vars e : Set ι) ⊆ I) → weightOn z (inst.vars e) ≤ 1) :
    decompLabel inst U I a z = dotFun a z := by
  rw [decompLabel, reductionOff_eq_zero_of_light hlight, add_zero, map_zero, add_zero]

open Boolean
open Classical in
/-- **The label is the paper's formula.**  For any admissible decomposition `x = x_I + y` — the
singled part supported on `I_U(L)`, the correction in `H_U` — the label is `⟪a, x_I⟫ + h_U(y)`,
which is how §5.1 defines `σ`. -/
theorem decompLabel_eq_of_decomposition {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {a xI y : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ singledSet inst U L →
      dotFun a (inst.eqVec e) = inst.rhs e)
    (hxI : ∀ p, xI p ≠ 0 → p ∈ singledSet inst U L) (hy : y ∈ inst.eqSpace U) :
    decompLabel inst U (singledSet inst U L) a (xI + y)
      = dotFun a xI + dotFun (inst.rhsWitness U) y := by
  rw [decompLabel_add_mem_eqSpace hU _ a xI hsat hy, decompLabel_eq_dotFun_of_support hU hxI]

/-! ## The label is linear on `L + H_U` -/

open Boolean
open Classical in
/-- **Additivity on `L + H_U`.**  Splitting both arguments into their `L` and `H_U` parts, the
`L` parts add by `decompLabel_add` and the `H_U` parts by `decompLabel_add_mem_eqSpace`. -/
theorem decompLabel_add_of_mem_sup {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {a : Space ι} (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    {z z' : Space ι} (hz : z ∈ L ⊔ inst.eqSpace U) (hz' : z' ∈ L ⊔ inst.eqSpace U) :
    decompLabel inst U I a (z + z')
      = decompLabel inst U I a z + decompLabel inst U I a z' := by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨x', hx', y', hy', rfl⟩ := Submodule.mem_sup.1 hz'
  rw [show x + y + (x' + y') = (x + x') + (y + y') from by abel,
    decompLabel_add_mem_eqSpace hU I a _ hsat (Submodule.add_mem _ hy hy'),
    decompLabel_add_mem_eqSpace hU I a x hsat hy,
    decompLabel_add_mem_eqSpace hU I a x' hsat hy',
    decompLabel_add hU hI hLsupp a hx hx', map_add]
  abel

open Boolean Grassmann
open Classical in
/-- **The label on `L + H_U`.**  The same formula as `decompRes`, on the larger space where it is
still linear. -/
def decompResFull {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {a : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e) :
    LocalFun (L ⊔ inst.eqSpace U) where
  toFun z := decompLabel inst U I a (z : Space ι)
  map_add' z z' := decompLabel_add_of_mem_sup hU hI hLsupp hsat z.2 z'.2
  map_smul' c z := by
    rcases f2_eq_zero_or_one c with h0 | h1
    · subst h0
      simp only [zero_smul, RingHom.id_apply, ZeroMemClass.coe_zero]
      rw [decompLabel_zero]
    · subst h1
      simp only [one_smul, RingHom.id_apply]

open Boolean
open Classical in
@[simp] theorem decompResFull_apply {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} {I : Set ι} (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {a : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    (z : (L ⊔ inst.eqSpace U : Submodule F2 (Space ι))) :
    decompResFull hU hI hLsupp hsat z = decompLabel inst U I a (z : Space ι) :=
  rfl

/-! ## The unfolding -/

open Boolean
open Classical in
/-- **The paper's `g_U`.**  The `(H_U, h_U)`-extension of the label on `L` is the label on
`L + H_U` — there is nothing to choose, because the label was already defined there and already
agrees with `h_U`.

This is the analogue of `unfoldFull_globalRes`, and unlike it, it does not need `a` to satisfy
every equation of `U`: only the ones inside `I`, which is assignability. -/
theorem unfoldFull_decompRes {U : Finset E} (hU : inst.Legit U)
    {L : Submodule F2 (Space ι)} (hR : L ⊓ inst.eqSpace U = ⊥) {I : Set ι}
    (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {a : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e) :
    unfoldFull hR (decompRes hU hI hLsupp a) = decompResFull hU hI hLsupp hsat := by
  refine (eq_extend hR _ _ _ ?_ ?_).symm
  · ext z
    rw [resLE_apply, decompResFull_apply, decompRes_apply]
  · ext z
    rw [resLE_apply, decompResFull_apply, eqFun, globalRes_apply, dotFun_apply,
      ← dotFun_apply (inst.rhsWitness U)]
    exact decompLabel_eq_rhsWitness_of_mem_eqSpace hU hsat z.2

open Boolean
open Classical in
/-- **The unfolded label at any subspace of `L + H_U` is the label there.**  This is the paper's
"the restriction of `g_U` to `L` is `A(U,L)`". -/
theorem unfoldAt_decompRes {U : Finset E} (hU : inst.Legit U)
    {L L' : Submodule F2 (Space ι)} (hR : L ⊓ inst.eqSpace U = ⊥) {I : Set ι}
    (hI : singledSet inst U L ⊆ I)
    (hLsupp : ∀ z ∈ L, ∀ q, z q ≠ 0 → q ∈ U.biUnion inst.vars ∨ q ∈ I)
    {a : Space ι}
    (hsat : ∀ e ∈ U, (inst.vars e : Set ι) ⊆ I → dotFun a (inst.eqVec e) = inst.rhs e)
    (hL' : L' ≤ L ⊔ inst.eqSpace U) (z : L') :
    unfoldAt hR (decompRes hU hI hLsupp a) hL' z = decompLabel inst U I a (z : Space ι) := by
  rw [unfoldAt, unfoldFull_decompRes hU hR hI hLsupp hsat, resLE_apply, decompResFull_apply]

end ThreeLin

end UniqueGames.DKKMS
