import UniqueGames.DKKMS.Reduction.Vertices

/-!
# The dimension of `H_U` (Section 4.2 of DKKMS)

In Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, `h_U` is defined by prescribing its values on the generators `x_e`, `e ∈ U`, which
is well posed because those generators are linearly independent.  This holds when `U` is
legitimate: the equations of `U` are then pairwise variable-disjoint and the `x_e` have pairwise
disjoint supports.

`ThreeLin.eqFun` defines `h_U` as the restriction of an explicit global functional, so the
definition does not need the independence.  It is needed for the dimension count
`dim H_U = |U| = k`, which together with `dim X_U = 3k` (`ThreeLin.finrank_varSpace`) is what
makes the paper's `A`-side condition `L ∩ H_U = {0}` generic; see `ThreeLin.badEdgeWeight_small`.

## Main results

* `ThreeLin.linearIndependent_eqVec`: the `x_e`, `e ∈ U`, are independent for legitimate `U`;
* `ThreeLin.finrank_eqSpace`: `dim H_U = |U|`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {U : Finset E}

omit [Fintype ι] [DecidableEq E] in
/-- On a legitimate tuple, a variable of one equation belongs to no other equation of the tuple. -/
theorem notMem_vars_of_ne {e e' : E} (hU : inst.Legit U) (he : e ∈ U) (he' : e' ∈ U)
    (hne : e' ≠ e) {i : ι} (hi : i ∈ inst.vars e) : i ∉ inst.vars e' :=
  fun hi' => (Finset.disjoint_left.1 (hU e' he' e he hne)) hi' hi

omit [Fintype ι] [DecidableEq E] in
/-- **The equation indicators of a legitimate tuple are linearly independent.**  Their supports
are the variable sets of the equations, which are pairwise disjoint, so evaluating a vanishing
combination at any variable of `e` reads off that equation's coefficient. -/
theorem linearIndependent_eqVec (hU : inst.Legit U) :
    LinearIndependent F2 (fun e : U => inst.eqVec (e : E)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e₀
  obtain ⟨i, hi⟩ := inst.vars_nonempty (e₀ : E)
  have hpt : (∑ e : U, g e • inst.eqVec (e : E)) i = 0 := by rw [hg]; rfl
  rw [Finset.sum_apply] at hpt
  have hsingle : ∑ e : U, (g e • inst.eqVec (e : E)) i = g e₀ := by
    rw [Finset.sum_eq_single e₀]
    · simp [Pi.smul_apply, smul_eq_mul, eqVec_apply, hi]
    · intro e _ hne
      have hnot : i ∉ inst.vars (e : E) :=
        notMem_vars_of_ne hU e₀.2 e.2 (fun h => hne (Subtype.ext h)) hi
      simp [Pi.smul_apply, smul_eq_mul, eqVec_apply, hnot]
    · intro hcon
      exact absurd (Finset.mem_univ e₀) hcon
  rw [hsingle] at hpt
  exact hpt

omit [Fintype ι] [DecidableEq E] in
/-- The generating set of `H_U`, written as the range of the family indexed by `U`. -/
theorem eqSpace_eq_span_range (inst : ThreeLin ι E) (U : Finset E) :
    inst.eqSpace U = Submodule.span F2 (Set.range fun e : U => inst.eqVec (e : E)) := by
  classical
  rw [eqSpace]
  congr 1
  ext v
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(e : E), e.2, rfl⟩

omit [Fintype ι] [DecidableEq E] in
/-- **`dim H_U = |U|`** for a legitimate tuple `U`.  For a legitimate `k`-tuple this is `k`,
which with `dim X_U = 3k` (`finrank_varSpace`) is the dimension count used in Section 4.2. -/
theorem finrank_eqSpace (hU : inst.Legit U) :
    Module.finrank F2 (inst.eqSpace U) = U.card := by
  classical
  rw [eqSpace_eq_span_range, finrank_span_eq_card (linearIndependent_eqVec hU),
    Fintype.card_coe]

end ThreeLin

end UniqueGames.DKKMS
