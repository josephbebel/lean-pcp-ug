import PCP.DinurReingold.Aggregation.Assembly

/-!
# Proposition A.2: from a rotation-consistent table to an arbitrary one

This file completes the Appendix A argument of Dinur and Reingold, *Assignment Testers: Towards a
Combinatorial Proof of the PCP Theorem*: it proves **Theorem 4.10 for an arbitrary table `F`**.
As the paper's Proposition A.2 says, and as
`PCP.DinurReingold.not_consistency_soundness_generalTable` shows is unavoidable, this statement
is about the *revised* test of Figure 3's caption (`PCP.DinurReingold.revisedConsistencyRejectProb`,
whose second query is made at a uniformly random cyclic rotation of `x̄'`), not about the test of
Figure 3 itself.

The proof is not the paper's: Proposition A.2's own argument (reduce to a rotation-consistent
table) cannot be carried out as stated, and a formal erratum to it is proved below. Instead,
Appendix A's chain argument is rerun on the enlarged state space `E_x = {(j, z̄) | z̄_j = x}`.

## Main results

* `consistency_soundness_revised`: **Theorem 4.10 for the revised test and an arbitrary `F`**
  (Proposition A.2), with the explicit constant `c = 5184`, the same as in the rotation-consistent
  case; `gamma_div_5184_le_revisedConsistencyRejectProb` is the form with the constant
  substituted.
* `consistency_soundness_revised_rotationConsistent`: the rotation-consistent case, which follows
  from `PCP.DinurReingold.consistency_soundness_rotationConsistent` and
  `PCP.DinurReingold.revisedConsistencyRejectProb_eq_consistencyRejectProb` (on a
  rotation-consistent table the revised and the original test have equal rejection probability).
  It is a special case of `consistency_soundness_revised`.
* `rotatedTable` / `RotationEquivariant` / `rotationConsistent_rotatedTable`: the tables
  `F'(x̄)_j = F(rotate (σ x̄) x̄)_{j - σ x̄}` that Proposition A.2's proof describes ("for
  every set of `ℓ` entries `x̄¹,…,x̄^ℓ` that are cyclic shifts of each other, the value of `F'` on
  all these tuples is defined as `F(x̄ⁱ)` for a random `i`"), and the condition on the
  rotation-choice function `σ` under which `F'` is rotation consistent.
* `not_rotationEquivariant` and `no_rotationConsistent_agreeing`: **a formal erratum to
  Proposition A.2**: that construction is impossible. See below.
* `two_mul_pluralityScore_le` / `pluralityScore_div_le_half`: **Proposition A.10 without any
  rotation-consistency hypothesis**, on the enlarged state space `{(j, z̄) | z̄_j = x}`. This is
  what makes the revised test sound for an arbitrary `F`.
* `Ex` / `exRot` / `exRotEquiv`: the enlarged state space as a type, with the `Z/ℓ` action
  `(j, z̄) ↦ (j - s, rotate s z̄)` induced by the revised test's rotated second query, its group
  law and its bijectivity; and `enlargedSliceSet` / `card_enlargedSliceSet` /
  `card_enlargedSliceSet_div_le_half`, which state Proposition A.10 on `E_x` in the form of the
  hypothesis `hA10` of `sum_le_three_quarters`.
* The chain on `E_x` (`exD`, `exR`, `exStep`, `exStepAdj`) and its spectral analysis, the mental
  experiment `T''` and Lemmas A.8/A.9 for the revised test; see "The argument on the enlarged
  state space" below.

## The erratum

Proposition A.2's proof reads: the revised test "is equivalent to performing the original test on
a related distribution `F'` over rotation consistent tables. More specifically, for every set of
`ℓ` entries `x̄¹,…,x̄^ℓ` that are cyclic shifts of each other, the value of `F'` on all these
tuples is defined as `F(x̄ⁱ)` for a random `i`."

This cannot be carried out, because the cyclic action on `V^ℓ` is not free. If `x̄` is fixed by a
rotation `s ≠ 0` (a constant tuple is fixed by every rotation), then rotation consistency of `F'`
forces `F'(x̄)_j = F'(x̄)_{j+s}`, i.e. `F'(x̄)` must itself be `s`-periodic, whereas the recipe
defines `F'(x̄)` to be a cyclic shift of `F(x̄)`, which need not be.
`no_rotationConsistent_agreeing` proves this, and `not_rotationEquivariant` proves the
corresponding statement about the rotation-choice function `σ`: as soon as `1 < ℓ` and `V` is
nonempty, no equivariant `σ` exists, so `rotationConsistent_rotatedTable` is vacuous. The table
`PCP.DinurReingold.parityTable` is an example: there `|V| = 1`, every tuple is constant, and
`F(x̄)` is not constant, so no rotation-consistent table agrees with `F` anywhere.

## The argument on the enlarged state space

The reduction is avoided by redoing Appendix A's chain argument on the enlarged state space
`E_x = {(j, z̄) | z̄_j = x} ≅ ⨆_j V_{x,j}` rather than on a single `V_{x,i}`:

1. **The composite operator.** The revised test's second query, `F` read at a uniformly random
   rotation of `x̄'`, is one step of the chains `G_{x,j}` of Definition A.3 followed by one
   step of the `Z/ℓ`-action `(j, z̄) ↦ (j - s, rotate s z̄)` on `E_x` (the action is well defined
   on `E_x` because `(rotate s z̄)_{j-s} = z̄_j`). As operators on functions this is
   `exStep = exD ∘ exR`, with `exD` the block-diagonal chain `⊕_j G_{x,j}` and `exR` the average
   over the action; `rotRejectCond_eq_exStep` is the identification. Both `exD` and `exR` are
   self-adjoint (`sum_exD_mul`, `sum_exR_mul`), so the operator acting on *distributions* is the
   opposite composite `exStepAdj = exR ∘ exD` (`sum_mul_exStep`).
2. **The contraction bound**, `l2sq_exR_exD_le`: `exStepAdj` contracts mean-zero functions by
   the factor `α`. Split `g = m + d` into its block mean `m = exMean g` (a function of the block
   index alone) and the deviation `d`, which has zero sum on every block. Then `exD` fixes `m`
   and contracts `d` by `α` blockwise (Proposition A.4, `Gstep_l2sq_le_of_sum_eq_zero`), while
   the group average `exR` annihilates `m` (the action permutes the `ℓ` equal-sized blocks
   transitively, so it replaces a function of the block index by its mean, which is
   `(∑ g)/|E_x| = 0`) and is an `L²` contraction in general (`l2sq_exR_le`). Hence
   `sum_le_three_quarters`, which is stated for an arbitrary finite state type, applies with
   `lam = α`, giving Equation (4) on `E_x`, `one_quarter_le_sum_compl_exStepAdj`.
3. **Proposition A.10 holds on `E_x` for every `F`**, with no rotation consistency: the set
   `S_a = {(j, z̄) ∈ E_x | F(z̄)_j = a}` has `|S_a| = pluralityScore ℓ F x a`, and its density in
   `E_x` is at most `1/2` for `a ≠ plurality ℓ F x` by the maximality in Definition 4.9
   (`two_mul_pluralityScore_le` / `pluralityScore_div_le_half`, and on the subtype
   `card_enlargedSliceSet_div_le_half`). For the original test, rotation consistency is used only
   to pass from this statement on `E_x` to a single coordinate (`pluralityScore_eq_mul`); on `E_x`
   that step is not needed, which is why the revised test is sound in general.
4. **`T''` and Lemmas A.8/A.9.** The mental experiment `T'` of
   `PCP.DinurReingold.Aggregation.TestPrime` is rerun with the rotated second query as `T''`
   (`rotRejectCond`, `rotRejectNotBadCond`, `tRotRejectNotBadProb`). Proposition A.7
   (`badEvent_prob_lt_two_ninths`) and the `γ/16` selection bound
   (`badFraction_div_sixteen_le_selectProb`) apply unchanged: they only involve `k(x̄)` and
   `|wrong(x̄)|`, and the bad event does not involve the rotation. Lemma A.8
   (`tRotRejectNotBadProb_le`) is the same pointwise comparison as before, applied inside the
   average `(1/ℓ)∑_s` common to both tests. In Lemma A.9 (`ex_event_bound`,
   `tRotRejectNotBadProb_ge`) the conditioning events are **merged over the selected
   coordinate**, i.e. indexed by `(x₀, a)` rather than by `(i₀, x₀, a)` as in
   `sum_wrong_eq_sum_events` (`sum_wrong_eq_sum_ex_events`). With the unmerged events
   Proposition A.11 would give `‖P_a‖₂² ≤ 1/(16 |S_{a,i₀}| α²)`, with the *block* `S_{a,i₀}`,
   while the mixing lemma is applied to the whole `S_a ⊆ E_x` and needs
   `‖P_a‖₂² ≤ 1/(16 |S_a| α²)`, which is up to a factor `ℓ` stronger. With the merged event,
   `P_a` (`exCondDist`) is the `1/k`-weighted law on all of `S_a ⊆ E_x` and the Bayes computation
   of Proposition A.11 gives the needed form (`sum_sq_exCondDist_le`; `Pr[E] ≥ |S_a|/(|X̄| ℓ)`
   still holds, since `k(z̄) ≤ ℓ`).
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {ℓ : ℕ}

/-! ## Theorem 4.10 for the revised test, rotation-consistent case -/

/-- **Theorem 4.10 for the revised test of Proposition A.2, for a rotation-consistent `F`**, with
the same absolute constant `c = 5184` as `consistency_soundness_rotationConsistent`.

Nothing new is needed: on a rotation-consistent table the revised test and the test of Figure 3
have equal rejection probability (`revisedConsistencyRejectProb_eq_consistencyRejectProb`). -/
theorem consistency_soundness_revised_rotationConsistent :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
        (ℓ : ℕ) (α : ℝ), 0 < α → α ≤ 1 → 16 / α ≤ (ℓ : ℝ) → α ^ 3 * (ℓ : ℝ) ≤ 1 →
        ∀ (F : (Fin ℓ → V) → Fin ℓ → A), RotationConsistent ℓ F →
        ∀ (γ : ℝ), 0 < γ →
          γ < badFraction F (plurality ℓ F) (1 / α) →
          γ / c ≤ revisedConsistencyRejectProb α F := by
  obtain ⟨c, hc, h⟩ := consistency_soundness_rotationConsistent
  refine ⟨c, hc, ?_⟩
  intro V A _ _ _ _ _ ℓ α hα0 hα1 hkl hαl F hF γ hγ hbad
  have hℓpos : 0 < ℓ := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hkl
    exact_mod_cast h1
  have : NeZero ℓ := NeZero.of_pos hℓpos
  rw [revisedConsistencyRejectProb_eq_consistencyRejectProb α hF]
  exact h ℓ α hα0 hα1 hkl hαl F hF γ hγ hbad

/-! ## Proposition A.2's rotation-consistent tables `F'`, and why they do not exist -/

section RotatedTables

variable [NeZero ℓ]

/-- The rotation-choice function `σ` is *equivariant* if rotating the argument by `s` rotates the
choice by `-s`.  This is exactly the condition under which the recipe of Proposition A.2 is
well defined: it says that `σ` picks the *same* element `rotate (σ x̄) x̄` of the orbit of `x̄` for
every member of that orbit. -/
def RotationEquivariant (σ : (Fin ℓ → V) → Fin ℓ) : Prop :=
  ∀ (s : Fin ℓ) (xbar : Fin ℓ → V), σ (rotate s xbar) = σ xbar - s

/-- Proposition A.2's table `F'`: read `F` off at the rotation `rotate (σ x̄) x̄` of `x̄` selected
by `σ`, and shift the answer back.  (In the paper `σ` is random — "`F(x̄ⁱ)` for a random `i`" —
and the same `i` is used for all `ℓ` cyclic shifts of `x̄`, which is precisely
`RotationEquivariant`.) -/
def rotatedTable (σ : (Fin ℓ → V) → Fin ℓ) (F : (Fin ℓ → V) → Fin ℓ → A) :
    (Fin ℓ → V) → Fin ℓ → A :=
  fun xbar j => F (rotate (σ xbar) xbar) (j - σ xbar)

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- Equivariance of `σ` is exactly what makes `rotatedTable σ F` rotation consistent. -/
theorem rotationConsistent_rotatedTable {σ : (Fin ℓ → V) → Fin ℓ}
    (hσ : RotationEquivariant σ) (F : (Fin ℓ → V) → Fin ℓ → A) :
    RotationConsistent ℓ (rotatedTable σ F) := by
  intro s xbar j
  show F (rotate (σ (rotate s xbar)) (rotate s xbar)) (j - σ (rotate s xbar))
      = F (rotate (σ xbar) xbar) (j + s - σ xbar)
  rw [hσ s xbar, rotate_rotate, show s + (σ xbar - s) = σ xbar by abel,
    show j - (σ xbar - s) = j + s - σ xbar by abel]

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] [NeZero ℓ] in
/-- Rotating a constant tuple does nothing — the cyclic action on `V^ℓ` is not free. -/
theorem rotate_const (s : Fin ℓ) (v : V) : rotate s (fun _ : Fin ℓ => v) = fun _ => v := rfl

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- **Erratum to Proposition A.2, first form.** As soon as `1 < ℓ` and `V` is nonempty there is no
equivariant rotation-choice function at all: a constant tuple `x̄` is fixed by the rotation by `1`,
so equivariance would force `σ x̄ = σ x̄ - 1`.  Consequently `rotationConsistent_rotatedTable` is
vacuous, and Proposition A.2's `F'` cannot be built the way the paper describes. -/
theorem not_rotationEquivariant (hℓ : 1 < ℓ) [Nonempty V] :
    ¬ ∃ σ : (Fin ℓ → V) → Fin ℓ, RotationEquivariant σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := hσ 1 (fun _ : Fin ℓ => v)
  rw [rotate_const] at h
  have h1 : (1 : Fin ℓ) = 0 := sub_eq_self.mp h.symm
  have h2 := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hℓ] at h2
  exact one_ne_zero h2

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- **Erratum to Proposition A.2, second form** (the form about tables).  Let `x̄` be
a constant tuple on which `F` is *not* constant.  Then no rotation-consistent table `F'` agrees
with `F` at `x̄` up to a cyclic shift — i.e. Proposition A.2's "the value of `F'` on all these
tuples is defined as `F(x̄ⁱ)` for a random `i`" is unsatisfiable.

Proof: `x̄` is fixed by every rotation, so rotation consistency gives `F'(x̄)_j = F'(x̄)_{j+s}` for
all `s`, i.e. `F'(x̄)` is constant; but it is supposed to be a cyclic shift of the non-constant
`F(x̄)`. -/
theorem no_rotationConsistent_agreeing {F : (Fin ℓ → V) → Fin ℓ → A} {v : V}
    (hF : ¬ ∀ j j' : Fin ℓ, F (fun _ => v) j = F (fun _ => v) j')
    (F' : (Fin ℓ → V) → Fin ℓ → A) (hF' : RotationConsistent ℓ F') (t : Fin ℓ)
    (hagree : ∀ j, F' (fun _ => v) j = F (fun _ => v) (j - t)) : False := by
  refine hF fun j j' => ?_
  have hc : ∀ j s : Fin ℓ, F' (fun _ => v) j = F' (fun _ : Fin ℓ => v) (j + s) := by
    intro j s
    have h := hF' s (fun _ : Fin ℓ => v) j
    rwa [rotate_const] at h
  have h1 := hagree (j + t)
  have h2 := hagree (j' + t)
  rw [show j + t - t = j by abel] at h1
  rw [show j' + t - t = j' by abel] at h2
  rw [← h1, ← h2, hc (j + t) (j' - j), show j + t + (j' - j) = j' + t by abel]

end RotatedTables

/-! ## Proposition A.10 on the enlarged state space, for an arbitrary table

`two_mul_card_coordSlice_le` proves `|S_a| ≤ |V_{x₀,i₀}|/2` for a *single* coordinate `i₀`, and
needs rotation consistency: Definition 4.9's `pluralityScore` counts pairs `(j, z̄)` over all
coordinates, and rotation consistency (`pluralityScore_eq_mul`) is what reduces that count to one
coordinate.

On the enlarged state space `E_x = {(j, z̄) | z̄_j = x}` no such reduction is needed, and the same
conclusion holds for every table `F`. This is step 3 of the argument in the module docstring. -/

variable (ℓ) in
/-- Summing Definition 4.9's counts over all values `a` recovers the whole enlarged slice
`E_x = {(j, z̄) | z̄_j = x}` (the analogue of `sum_card_coordSlice`, one level up). -/
theorem sum_pluralityScore (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) :
    (∑ a : A, pluralityScore ℓ F x a)
      = (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card := by
  classical
  simp only [pluralityScore, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.2 p.1 = x
  · simp only [hp, true_and, ite_true]
    rw [Finset.sum_ite_eq Finset.univ (F p.2 p.1) fun _ => 1]
    simp
  · simp [hp]

variable (ℓ) in
/-- **Proposition A.10 on the enlarged state space, with no rotation-consistency hypothesis.** If
`a` is not the plurality value of `x` then `S_a = {(j, z̄) | z̄_j = x, F(z̄)_j = a}` occupies at
most half of `E_x = {(j, z̄) | z̄_j = x}`.

The proof is Definition 4.9's maximality, verbatim: `pluralityScore` *is* `|S_a|`, the plurality
value's count is at least as large, and the two together are at most the total `|E_x|`. -/
theorem two_mul_pluralityScore_le [Nonempty A] (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A)
    (ha : a ≠ plurality ℓ F x) :
    2 * pluralityScore ℓ F x a
      ≤ (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card := by
  classical
  have hmax := pluralityScore_le_plurality ℓ F x a
  have hpair : pluralityScore ℓ F x a + pluralityScore ℓ F x (plurality ℓ F x)
      ≤ ∑ a' : A, pluralityScore ℓ F x a' := by
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({a, plurality ℓ F x} : Finset A)) (fun _ _ _ => Nat.zero_le _)
      (f := fun a' => pluralityScore ℓ F x a')
    rwa [Finset.sum_pair ha] at h2
  rw [← sum_pluralityScore ℓ F x]
  omega

variable (ℓ) in
/-- `two_mul_pluralityScore_le` as a density statement, in the form of the hypothesis `hA10` of
`sum_le_three_quarters`. -/
theorem pluralityScore_div_le_half [Nonempty A] (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A)
    (ha : a ≠ plurality ℓ F x) :
    ((pluralityScore ℓ F x a : ℝ))
        / ((Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card : ℝ) ≤ 1 / 2 := by
  classical
  have hle := two_mul_pluralityScore_le ℓ F x a ha
  rcases Nat.eq_zero_or_pos
    (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card with h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)]
    have : (2 : ℝ) * (pluralityScore ℓ F x a : ℝ)
        ≤ ((Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card : ℝ) := by
      exact_mod_cast hle
    linarith

/-! ## The enlarged state space `E_x`

The statements above are about the pair count `pluralityScore`; the chain argument of the module
docstring runs on the corresponding subtype `Ex V ℓ x = {(j, z̄) | z̄_j = x}`, on which `Z/ℓ` acts
by `(j, z̄) ↦ (j - s, rotate s z̄)`, the action induced by the revised test's rotated second query.
This section contains the type, the action and its group law, and Proposition A.10 on the
subtype, in the form of the hypothesis `hA10` of `sum_le_three_quarters`. -/

/-- The enlarged state space `E_x = {(j, z̄) | z̄_j = x}`, a disjoint union of the `ℓ` slices
`V_{x,j}` of Definition A.3. -/
def Ex (V : Type) (ℓ : ℕ) (x : V) : Type := {p : Fin ℓ × (Fin ℓ → V) // p.2 p.1 = x}

instance {x : V} : DecidableEq (Ex V ℓ x) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance {x : V} : Fintype (Ex V ℓ x) := Subtype.fintype _

omit [Fintype A] [DecidableEq A] in
theorem card_Ex (x : V) :
    Fintype.card (Ex V ℓ x)
      = (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card :=
  Fintype.card_subtype _

section EnlargedRotation

variable [NeZero ℓ]

/-- The `Z/ℓ`-action on `E_x` induced by the revised test's rotated second query: rotating the
tuple by `s` shifts the marked coordinate by `-s`.  It is well defined because
`(rotate s z̄)_{j-s} = z̄_j`. -/
def exRot {x : V} (s : Fin ℓ) (p : Ex V ℓ x) : Ex V ℓ x :=
  ⟨(p.1.1 - s, rotate s p.1.2), by
    show p.1.2 (p.1.1 - s + s) = x
    rw [sub_add_cancel]
    exact p.2⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem exRot_exRot {x : V} (s t : Fin ℓ) (p : Ex V ℓ x) :
    exRot t (exRot s p) = exRot (s + t) p := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show p.1.1 - s - t = p.1.1 - (s + t)
    abel
  · exact rotate_rotate s t p.1.2

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem exRot_zero {x : V} (p : Ex V ℓ x) : exRot 0 p = p := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show p.1.1 - 0 = p.1.1
    abel
  · exact rotate_zero p.1.2

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
/-- The action of `exRot s` as a bijection of `E_x` (its inverse is `exRot (-s)`). Averaging a
function over these bijections is an average of `ℓ` isometries, which is why the composite
operator of step 2 of the module docstring is a contraction. -/
def exRotEquiv {x : V} (s : Fin ℓ) : Ex V ℓ x ≃ Ex V ℓ x where
  toFun := exRot s
  invFun := exRot (-s)
  left_inv p := by rw [exRot_exRot, add_neg_cancel, exRot_zero]
  right_inv p := by rw [exRot_exRot, neg_add_cancel, exRot_zero]

end EnlargedRotation

/-- `S_a ⊆ E_x`, the enlarged version of `sliceSet`. -/
def enlargedSliceSet (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A) : Finset (Ex V ℓ x) :=
  Finset.univ.filter fun p => F p.1.2 p.1.1 = a

variable (ℓ) in
omit [Fintype A] in
/-- `|S_a| = pluralityScore ℓ F x a`: Definition 4.9's count *is* the size of the enlarged slice
set. -/
theorem card_enlargedSliceSet (F : (Fin ℓ → V) → Fin ℓ → A) (x : V) (a : A) :
    (enlargedSliceSet F x a).card = pluralityScore ℓ F x a := by
  classical
  rw [enlargedSliceSet, pluralityScore,
    ← Fintype.card_subtype (fun p : Ex V ℓ x => F p.1.2 p.1.1 = a),
    ← Fintype.card_subtype
      (fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x ∧ F p.2 p.1 = a)]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x) (fun p => F p.2 p.1 = a))

variable (ℓ) in
/-- **Proposition A.10 for an arbitrary table, on the subtype `E_x`**: for `a` not the plurality
value of `x`, `|S_a|/|E_x| ≤ 1/2`, in the form of the hypothesis `hA10` of
`sum_le_three_quarters`, with no rotation-consistency assumption. Compare
`card_sliceSet_div_le_half`, which needs one. -/
theorem card_enlargedSliceSet_div_le_half [Nonempty A] (F : (Fin ℓ → V) → Fin ℓ → A) (x : V)
    (a : A) (ha : a ≠ plurality ℓ F x) :
    ((enlargedSliceSet F x a).card : ℝ) / (Fintype.card (Ex V ℓ x) : ℝ) ≤ 1 / 2 := by
  rw [card_enlargedSliceSet ℓ F x a]
  rw [show Fintype.card (Ex V ℓ x)
      = (Finset.univ.filter fun p : Fin ℓ × (Fin ℓ → V) => p.2 p.1 = x).card from card_Ex x]
  exact pluralityScore_div_le_half ℓ F x a ha

/-! ## The block decomposition `E_x = ⨆_j V_{x,j}`

`exMk`/`exFib` translate between a point of `E_x` and the pair (block index, point of that
block), `exSigmaEquiv` is the resulting equivalence, and `sum_Ex` is the corresponding
decomposition of sums. -/

section EnlargedChain

variable [NeZero ℓ]

omit [Fintype A] [DecidableEq A] in
/-- The point of `E_x` sitting in block `j` over `z ∈ V_{x,j}`. -/
def exMk {x : V} (j : Fin ℓ) (z : Vxi V ℓ j x) : Ex V ℓ x := ⟨(j, z.1), z.2⟩

omit [Fintype A] [DecidableEq A] in
/-- The point of the block `V_{x,j}` underlying a point of `E_x` (with `j` its block index). -/
def exFib {x : V} (p : Ex V ℓ x) : Vxi V ℓ p.1.1 x := ⟨p.1.2, p.2⟩

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem exMk_exFib {x : V} (p : Ex V ℓ x) : exMk p.1.1 (exFib p) = p := rfl

omit [Fintype A] [DecidableEq A] in
/-- `E_x` is the disjoint union of the `ℓ` slices `V_{x,j}` of Definition A.3. -/
def exSigmaEquiv (x : V) : Ex V ℓ x ≃ Σ j : Fin ℓ, Vxi V ℓ j x where
  toFun p := ⟨p.1.1, exFib p⟩
  invFun q := exMk q.1 q.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- Summing over `E_x` is summing over the blocks. -/
theorem sum_Ex {x : V} (h : Ex V ℓ x → ℝ) :
    (∑ p, h p) = ∑ j : Fin ℓ, ∑ z : Vxi V ℓ j x, h (exMk j z) := by
  rw [← Equiv.sum_comp (exSigmaEquiv x).symm h, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- All blocks have the same size `|V|^{ℓ-1}` (Definition A.3's side remark). -/
theorem card_Vxi_eq {x : V} (j : Fin ℓ) :
    Fintype.card (Vxi V ℓ j x) = Fintype.card V ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by
    have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega⟩
  simpa using card_Vxi j x

omit [DecidableEq V] [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem blockCard_pos {x : V} : 0 < Fintype.card V ^ (ℓ - 1) :=
  Nat.pow_pos (Fintype.card_pos_iff.mpr ⟨x⟩)

/-! ## The two operators on `E_x`

`exD` is the block-diagonal chain `⊕_j G_{x,j}` of Definition A.3, and `exR` is the average over
the `Z/ℓ`-action `exRot`.  The revised test's second query is `exStep = exD ∘ exR` ("take a step
of `G_{x,j}`, then rotate by a uniformly random `s`"), whose adjoint — the operator that acts on
*distributions*, and the one the mixing lemma is applied to — is `exStepAdj = exR ∘ exD`. -/

omit [Fintype A] [DecidableEq A] in
/-- The average of `g` over the `Z/ℓ`-action on `E_x`. -/
def exR {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ :=
  fun p => (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p)

omit [Fintype A] [DecidableEq A] in
/-- The block-diagonal chain on `E_x`: inside the block `j` carried by the point, one step of
Definition A.3's chain `G_{x,j}`. -/
def exD (α : ℝ) {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ :=
  fun p => Gstep α (fun z : Vxi V ℓ p.1.1 x => g (exMk p.1.1 z)) (exFib p)

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem exD_apply (α : ℝ) {x : V} (g : Ex V ℓ x → ℝ) (j : Fin ℓ) (z : Vxi V ℓ j x) :
    exD α g (exMk j z) = Gstep α (fun w : Vxi V ℓ j x => g (exMk j w)) z := rfl

/-! ### Linearity, stochasticity and self-adjointness -/

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem exR_add {x : V} (g h : Ex V ℓ x → ℝ) : exR (g + h) = exR g + exR h := by
  funext p
  show (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, (g (exRot s p) + h (exRot s p))
    = (1 / (ℓ : ℝ)) * (∑ s : Fin ℓ, g (exRot s p)) + (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, h (exRot s p)
  rw [Finset.sum_add_distrib, mul_add]

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem exD_add (α : ℝ) {x : V} (g h : Ex V ℓ x → ℝ) :
    exD α (g + h) = exD α g + exD α h := by
  funext p
  show Gstep α ((fun z : Vxi V ℓ p.1.1 x => g (exMk p.1.1 z))
      + fun z : Vxi V ℓ p.1.1 x => h (exMk p.1.1 z)) (exFib p) = _
  rw [Gstep_add]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem exR_const {x : V} (c : ℝ) : exR (fun _ : Ex V ℓ x => c) = fun _ => c := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  funext p
  show (1 / (ℓ : ℝ)) * ∑ _s : Fin ℓ, c = c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem exD_const (α c : ℝ) {x : V} : exD α (fun _ : Ex V ℓ x => c) = fun _ => c := by
  have : Nonempty V := ⟨x⟩
  funext p
  exact congrFun (Gstep_const (V := V) (ℓ := ℓ) (i := p.1.1) (x := x) α c) (exFib p)

omit [Fintype A] [DecidableEq A] in
/-- The `Z/ℓ`-average preserves total mass (each `exRot s` is a bijection). -/
theorem sum_exR {x : V} (g : Ex V ℓ x → ℝ) : (∑ p, exR g p) = ∑ p, g p := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  calc (∑ p, exR g p) = ∑ p : Ex V ℓ x, (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p) := rfl
    _ = (1 / (ℓ : ℝ)) * ∑ p : Ex V ℓ x, ∑ s : Fin ℓ, g (exRot s p) := by rw [Finset.mul_sum]
    _ = (1 / (ℓ : ℝ)) * ∑ _s : Fin ℓ, ∑ p : Ex V ℓ x, g p := by
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun s _ => Equiv.sum_comp (exRotEquiv s) g)
    _ = ∑ p, g p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

omit [Fintype A] [DecidableEq A] in
/-- The `Z/ℓ`-average is self-adjoint (the kernel `p ↦ exRot s p` is symmetric once `s` is
averaged over, since `exRot s` and `exRot (-s)` are inverse). -/
theorem sum_exR_mul {x : V} (g h : Ex V ℓ x → ℝ) :
    (∑ p, exR g p * h p) = ∑ p, g p * exR h p := by
  have key : ∀ s : Fin ℓ, (∑ p : Ex V ℓ x, g (exRot s p) * h p)
      = ∑ q : Ex V ℓ x, g q * h (exRot (-s) q) := by
    intro s
    rw [← Equiv.sum_comp (exRotEquiv s) (fun q : Ex V ℓ x => g q * h (exRot (-s) q))]
    refine Finset.sum_congr rfl fun p _ => ?_
    show g (exRot s p) * h p = g (exRot s p) * h (exRot (-s) (exRot s p))
    rw [exRot_exRot, add_neg_cancel, exRot_zero]
  have hswap : (∑ s : Fin ℓ, ∑ q : Ex V ℓ x, g q * h (exRot (-s) q))
      = ∑ s : Fin ℓ, ∑ q : Ex V ℓ x, g q * h (exRot s q) :=
    Equiv.sum_comp (Equiv.neg (Fin ℓ)) fun s => ∑ q : Ex V ℓ x, g q * h (exRot s q)
  calc (∑ p, exR g p * h p)
      = ∑ p : Ex V ℓ x, (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p) * h p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        show ((1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p)) * h p = _
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, ∑ p : Ex V ℓ x, g (exRot s p) * h p := by
        rw [← Finset.mul_sum]
        exact congrArg _ Finset.sum_comm
    _ = (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, ∑ q : Ex V ℓ x, g q * h (exRot s q) := by
        rw [Finset.sum_congr rfl fun s _ => key s, hswap]
    _ = ∑ p, g p * exR h p := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        show (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g p * h (exRot s p) = g p * ((1 / (ℓ : ℝ)) * _)
        rw [← Finset.mul_sum]
        ring

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- The block-diagonal chain preserves total mass (each `G_{x,j}` is stochastic). -/
theorem sum_exD {x : V} (α : ℝ) (g : Ex V ℓ x → ℝ) : (∑ p, exD α g p) = ∑ p, g p := by
  rw [sum_Ex (exD α g), sum_Ex g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun z (_ : z ∈ Finset.univ) => exD_apply α g j z]
  exact sum_Gstep α _

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- The block-diagonal chain is self-adjoint (each `G_{x,j}` is reversible). -/
theorem sum_exD_mul {x : V} (α : ℝ) (g h : Ex V ℓ x → ℝ) :
    (∑ p, exD α g p * h p) = ∑ p, g p * exD α h p := by
  rw [sum_Ex fun p => exD α g p * h p, sum_Ex fun p => g p * exD α h p]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [exD_apply]
  exact (sum_mul_Gstep α (fun z => g (exMk j z)) (fun z => h (exMk j z))).symm

/-! ### The contraction bound (module docstring, step 2)

The composite operator contracts mean-zero functions by the factor `α`. Write `g = m + d` with
`m = exMean g` the *block mean* (a function of the block index alone) and `d = exDev g` the
deviation, so that `d` has zero sum on every block. Then:

* `exD` fixes `m` (each `G_{x,j}` is stochastic) and contracts `d` by `α` blockwise
  (Proposition A.4, `Gstep_l2sq_le_of_sum_eq_zero`);
* `exR` annihilates `m` when `g` is globally mean-zero (the `Z/ℓ`-action permutes the blocks
  transitively, so averaging a function of the block index over the action returns its mean,
  which is `(∑ g)/|E_x| = 0`), and is an `L²` contraction in general (it is an average of `ℓ`
  isometries).

Hence `‖exR (exD g)‖₂ ≤ ‖exD d‖₂ ≤ α‖d‖₂ ≤ α‖g‖₂`. -/

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- Every point of `E_x` is `exMk j z` for its block index `j` and its block coordinate `z`. -/
theorem ex_ind {x : V} {P : Ex V ℓ x → Prop}
    (h : ∀ (j : Fin ℓ) (z : Vxi V ℓ j x), P (exMk j z)) (p : Ex V ℓ x) : P p := by
  have hp := h p.1.1 (exFib p)
  rwa [exMk_exFib] at hp

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- The block mean of `g`: on the block `j` it is the constant `(∑_{V_{x,j}} g)/|V_{x,j}|`. -/
def exMean {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ :=
  fun p => (∑ z : Vxi V ℓ p.1.1 x, g (exMk p.1.1 z)) / ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ)

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
theorem exMean_apply {x : V} (g : Ex V ℓ x → ℝ) (j : Fin ℓ) (z : Vxi V ℓ j x) :
    exMean g (exMk j z)
      = (∑ w : Vxi V ℓ j x, g (exMk j w)) / ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) := rfl

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- The deviation of `g` from its block mean. -/
def exDev {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ := fun p => g p - exMean g p

omit [Fintype A] [DecidableEq A] in
/-- `exDev g` has zero sum on every block. -/
theorem sum_block_exDev {x : V} (g : Ex V ℓ x → ℝ) (j : Fin ℓ) :
    (∑ z : Vxi V ℓ j x, exDev g (exMk j z)) = 0 := by
  have hN : ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (blockCard_pos (V := V) (ℓ := ℓ) (x := x)).ne'
  have hcard : (Fintype.card (Vxi V ℓ j x) : ℝ) = ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (card_Vxi_eq (x := x) j)
  show (∑ z : Vxi V ℓ j x,
      (g (exMk j z) - (∑ w : Vxi V ℓ j x, g (exMk j w)) /
        ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ))) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp
  ring

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- `exD` fixes the block mean: each `G_{x,j}` is stochastic. -/
theorem exD_exMean (α : ℝ) {x : V} (g : Ex V ℓ x → ℝ) : exD α (exMean g) = exMean g := by
  have hV : Nonempty V := ⟨x⟩
  funext p
  refine ex_ind (P := fun q => exD α (exMean g) q = exMean g q) (fun j z => ?_) p
  rw [exD_apply]
  exact congrFun (Gstep_const (V := V) (ℓ := ℓ) (i := j) (x := x) α
    ((∑ w : Vxi V ℓ j x, g (exMk j w)) / ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ))) z

omit [Fintype A] [DecidableEq A] in
/-- **The `Z/ℓ`-average kills the block-mean part of a globally mean-zero function.**  Averaging a
function of the block index over the (transitive) action returns its mean over the blocks, and
that mean is `(∑_{E_x} g)/|E_x| = 0`. -/
theorem exR_exMean_eq_zero {x : V} {g : Ex V ℓ x → ℝ} (hg : ∑ p, g p = 0) :
    exR (exMean g) = 0 := by
  have hN : ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (blockCard_pos (V := V) (ℓ := ℓ) (x := x)).ne'
  funext p
  show (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, exMean g (exRot s p) = 0
  have hterm : ∀ s : Fin ℓ, exMean g (exRot s p)
      = (∑ z : Vxi V ℓ (p.1.1 - s) x, g (exMk (p.1.1 - s) z)) /
          ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) := fun _ => rfl
  have hre : (∑ s : Fin ℓ, (∑ z : Vxi V ℓ (p.1.1 - s) x, g (exMk (p.1.1 - s) z)) /
        ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ))
      = ∑ j : Fin ℓ, (∑ z : Vxi V ℓ j x, g (exMk j z)) /
          ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) :=
    Equiv.sum_comp (Equiv.subLeft p.1.1)
      fun j => (∑ z : Vxi V ℓ j x, g (exMk j z)) / ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ)
  rw [Finset.sum_congr rfl fun s _ => hterm s, hre, ← Finset.sum_div, ← sum_Ex g, hg, zero_div,
    mul_zero]

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- Pythagoras: subtracting the mean can only decrease the `L²` norm. -/
theorem sum_sq_sub_const_le {β : Type} [Fintype β] (u : β → ℝ) (c : ℝ)
    (hc : c * (Fintype.card β : ℝ) = ∑ b, u b) :
    (∑ b, (u b - c) ^ 2) ≤ ∑ b, (u b) ^ 2 := by
  have hexp : ∀ b : β, (u b - c) ^ 2 = (u b) ^ 2 - 2 * c * u b + c ^ 2 := fun _ => by ring
  rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]
  nlinarith [sq_nonneg c, (Nat.cast_nonneg (Fintype.card β) : (0 : ℝ) ≤ (Fintype.card β : ℝ))]

omit [Fintype A] [DecidableEq A] in
theorem l2sq_exDev_le {x : V} (g : Ex V ℓ x → ℝ) : l2sq (exDev g) ≤ l2sq g := by
  have hcard : ∀ j : Fin ℓ,
      (Fintype.card (Vxi V ℓ j x) : ℝ) = ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) := fun j => by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (card_Vxi_eq (x := x) j)
  have hN : ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (blockCard_pos (V := V) (ℓ := ℓ) (x := x)).ne'
  show (∑ p, (exDev g p) ^ 2) ≤ ∑ p, (g p) ^ 2
  rw [sum_Ex fun p => (exDev g p) ^ 2, sum_Ex fun p => (g p) ^ 2]
  refine Finset.sum_le_sum fun j _ => ?_
  refine sum_sq_sub_const_le (fun z => g (exMk j z))
    ((∑ w : Vxi V ℓ j x, g (exMk j w)) / ((Fintype.card V ^ (ℓ - 1) : ℕ) : ℝ)) ?_
  rw [hcard j]
  field_simp

omit [Fintype A] [DecidableEq A] [NeZero ℓ] in
/-- **Proposition A.4 on `E_x`**: on functions with zero mean *in every block*, the block-diagonal
chain contracts by `α`. -/
theorem l2sq_exD_le_of_block_mean_zero (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V}
    (g : Ex V ℓ x → ℝ) (hg : ∀ j : Fin ℓ, (∑ z : Vxi V ℓ j x, g (exMk j z)) = 0) :
    l2sq (exD α g) ≤ α ^ 2 * l2sq g := by
  show (∑ p, (exD α g p) ^ 2) ≤ α ^ 2 * ∑ p, (g p) ^ 2
  rw [sum_Ex fun p => (exD α g p) ^ 2, sum_Ex fun p => (g p) ^ 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Gstep_l2sq_le_of_sum_eq_zero (V := V) (i := j) (x := x) α hα0 hα1
    (fun z => g (exMk j z)) (hg j)
  simpa [l2sq, exD_apply] using h

omit [Fintype A] [DecidableEq A] in
/-- The `Z/ℓ`-average is an `L²` contraction: it is the average of `ℓ` isometries. -/
theorem l2sq_exR_le {x : V} (g : Ex V ℓ x → ℝ) : l2sq (exR g) ≤ l2sq g := by
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have key : ∀ p : Ex V ℓ x,
      (exR g p) ^ 2 ≤ (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, (g (exRot s p)) ^ 2 := by
    intro p
    have hcs : (∑ s : Fin ℓ, g (exRot s p)) ^ 2
        ≤ (ℓ : ℝ) * ∑ s : Fin ℓ, (g (exRot s p)) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin ℓ)))
        (f := fun s => g (exRot s p))
    show ((1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p)) ^ 2 ≤ _
    have hrw : ((1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g (exRot s p)) ^ 2
        = (1 / (ℓ : ℝ)) ^ 2 * (∑ s : Fin ℓ, g (exRot s p)) ^ 2 := by ring
    rw [hrw]
    calc (1 / (ℓ : ℝ)) ^ 2 * (∑ s : Fin ℓ, g (exRot s p)) ^ 2
        ≤ (1 / (ℓ : ℝ)) ^ 2 * ((ℓ : ℝ) * ∑ s : Fin ℓ, (g (exRot s p)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, (g (exRot s p)) ^ 2 := by
          field_simp
  calc l2sq (exR g) = ∑ p : Ex V ℓ x, (exR g p) ^ 2 := rfl
    _ ≤ ∑ p : Ex V ℓ x, (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, (g (exRot s p)) ^ 2 :=
        Finset.sum_le_sum fun p _ => key p
    _ = (1 / (ℓ : ℝ)) * ∑ _s : Fin ℓ, ∑ p : Ex V ℓ x, (g p) ^ 2 := by
        rw [← Finset.mul_sum]
        refine congrArg _ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ =>
          Equiv.sum_comp (exRotEquiv s) fun q => (g q) ^ 2
    _ = l2sq g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [l2sq]
        field_simp

omit [Fintype A] [DecidableEq A] in
/-- **The contraction bound of step 2 of the module docstring.** On mean-zero functions the
composite operator `exR ∘ exD` (the adjoint of the revised test's second query) satisfies
`‖exR (exD g)‖₂² ≤ α² ‖g‖₂²`, as `G_{x,i}` does in Proposition A.4. -/
theorem l2sq_exR_exD_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V} (g : Ex V ℓ x → ℝ)
    (hg : ∑ p, g p = 0) : l2sq (exR (exD α g)) ≤ α ^ 2 * l2sq g := by
  have hsplit : exD α g = exMean g + exD α (exDev g) := by
    calc exD α g = exD α (exMean g + exDev g) := by
          refine congrArg _ (funext fun p => ?_)
          show g p = exMean g p + (g p - exMean g p)
          ring
      _ = exD α (exMean g) + exD α (exDev g) := exD_add α _ _
      _ = exMean g + exD α (exDev g) := by rw [exD_exMean]
  have h1 : exR (exD α g) = exR (exD α (exDev g)) := by
    rw [hsplit, exR_add, exR_exMean_eq_zero hg, zero_add]
  rw [h1]
  calc l2sq (exR (exD α (exDev g))) ≤ l2sq (exD α (exDev g)) := l2sq_exR_le _
    _ ≤ α ^ 2 * l2sq (exDev g) :=
        l2sq_exD_le_of_block_mean_zero α hα0 hα1 _ (sum_block_exDev g)
    _ ≤ α ^ 2 * l2sq g := mul_le_mul_of_nonneg_left (l2sq_exDev_le g) (sq_nonneg α)

omit [Fintype A] [DecidableEq A] in
/-- `l2sq_exR_exD_le` in `L²`-norm form, the form of the hypothesis `hop` of
`sum_le_three_quarters`. -/
theorem l2_exR_exD_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : V} (g : Ex V ℓ x → ℝ)
    (hg : ∑ p, g p = 0) :
    Real.sqrt (l2sq (exR (exD α g))) ≤ α * Real.sqrt (l2sq g) := by
  calc Real.sqrt (l2sq (exR (exD α g))) ≤ Real.sqrt (α ^ 2 * l2sq g) :=
        Real.sqrt_le_sqrt (l2sq_exR_exD_le α hα0 hα1 g hg)
    _ = α * Real.sqrt (l2sq g) := by rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα0]

/-! ### The revised test's second-query operator, and Equation (4) on `E_x` -/

omit [Fintype A] [DecidableEq A] in
/-- **The revised test's second query, as an operator on `E_x`** (module docstring, step 1): from
`(j, z̄)`, take one step of `G_{x,j}` to `z̄'` and then rotate by a uniformly random `s`, landing at
`(j - s, rotate s z̄')`. -/
def exStep (α : ℝ) {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ := exD α (exR g)

omit [Fintype A] [DecidableEq A] in
/-- The adjoint of `exStep`: the same two steps in the opposite order.  This is the operator that
transports *distributions*, and the one the mixing lemma is applied to. -/
def exStepAdj (α : ℝ) {x : V} (g : Ex V ℓ x → ℝ) : Ex V ℓ x → ℝ := exR (exD α g)

omit [Fintype A] [DecidableEq A] in
theorem sum_mul_exStep (α : ℝ) {x : V} (P g : Ex V ℓ x → ℝ) :
    (∑ p, P p * exStep α g p) = ∑ p, exStepAdj α P p * g p := by
  rw [exStep, ← sum_exD_mul, exStepAdj, sum_exR_mul]

omit [Fintype A] [DecidableEq A] in
/-- `𝔼_{p ∼ P}[(exStep 1_{Sᶜ})(p)] = ∑_{p ∈ Sᶜ} (exStepAdj P)(p)`: the two readings of Equation
(5), on `E_x`. -/
theorem sum_mul_exStep_compl (α : ℝ) {x : V} (P : Ex V ℓ x → ℝ) (S : Finset (Ex V ℓ x)) :
    (∑ p, P p * exStep α (fun q => if q ∈ Sᶜ then (1 : ℝ) else 0) p)
      = ∑ p ∈ Sᶜ, exStepAdj α P p := by
  rw [sum_mul_exStep]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype A] [DecidableEq A] in
theorem sum_exStepAdj (α : ℝ) {x : V} (P : Ex V ℓ x → ℝ) :
    (∑ p, exStepAdj α P p) = ∑ p, P p := by
  rw [exStepAdj, sum_exR, sum_exD]

omit [Fintype A] [DecidableEq A] in
/-- **Proposition A.12 for the composite operator on `E_x`, combined with A.10 and A.11.**
Given the bounds `hA10` (`|S|/|E_x| ≤ 1/2`) and `hA11` (`‖P‖₂² ≤ 1/(16 |S| α²)`) as
hypotheses, one step of `exStepAdj` from `P` stays inside `S` with probability at most `3/4`. -/
theorem exStepAdj_sum_le_three_quarters {x : V} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {S : Finset (Ex V ℓ x)} {P : Ex V ℓ x → ℝ} (hP1 : ∑ p, P p = 1)
    (hA10 : (S.card : ℝ) / (Fintype.card (Ex V ℓ x) : ℝ) ≤ 1 / 2)
    (hA11 : ∑ p, (P p) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * α ^ 2)) :
    ∑ p ∈ S, exStepAdj α P p ≤ 3 / 4 := by
  refine sum_le_three_quarters hα0 hP1 (fun g h => ?_) ?_ (fun g hg => ?_) hA10 hA11
  · rw [exStepAdj, exStepAdj, exStepAdj, exD_add, exR_add]
  · rw [exStepAdj, exD_const, exR_const]
  · simpa [l2Norm, l2sq, exStepAdj] using l2_exR_exD_le α hα0.le hα1 g hg

omit [Fintype A] [DecidableEq A] in
/-- **Appendix A's Equation (4) on `E_x`**: under the same hypotheses as
`exStepAdj_sum_le_three_quarters`, at least a quarter of the mass of `P` leaves `S` after one
step of `exStepAdj`. -/
theorem one_quarter_le_sum_compl_exStepAdj {x : V} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {S : Finset (Ex V ℓ x)} {P : Ex V ℓ x → ℝ} (hP1 : ∑ p, P p = 1)
    (hA10 : (S.card : ℝ) / (Fintype.card (Ex V ℓ x) : ℝ) ≤ 1 / 2)
    (hA11 : ∑ p, (P p) ^ 2 ≤ 1 / (16 * (S.card : ℝ) * α ^ 2)) :
    1 / 4 ≤ ∑ p ∈ Sᶜ, exStepAdj α P p := by
  have hsum : ∑ p ∈ S, exStepAdj α P p + ∑ p ∈ Sᶜ, exStepAdj α P p = 1 := by
    rw [Finset.sum_add_sum_compl S (exStepAdj α P), sum_exStepAdj α P, hP1]
  have hle := exStepAdj_sum_le_three_quarters hα0 hα1 hP1 hA10 hA11
  linarith

end EnlargedChain

/-! ## The mental experiment `T''` for the revised test

Appendix A's `T'` (`PCP.DinurReingold.Aggregation.TestPrime`) is rerun with the revised test's
rotated second query. Steps 1 and 2 are unchanged (draw `x̄` uniformly, and select
`i ∈ wrong(x̄)` with probability `1/k(x̄)` each, halting and accepting otherwise), and step 3 now
reads `F` at `rotate s x̄'` for a uniformly random `s`, comparing its `(i-s)`-th entry with
`F(x̄)_i`. Since `(rotate s x̄')_{i-s} = x̄'_i = x̄_i`, this is one step of the operator
`exStep` on `E_{x̄_i}` started at `(i, x̄)`. -/

section RotTestPrime

variable [NeZero ℓ]

/-- `Pr[T'' rejects ∣ x̄ = z, i selected]`. -/
def rotRejectCond (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (z : Fin ℓ → V) (i : Fin ℓ) : ℝ :=
  ∑ b : Fin ℓ → Bool,
    coinWeightAt α i b *
      ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ y : Fin ℓ → V,
          (1 / (ℓ : ℝ)) *
            ∑ s : Fin ℓ,
              (if F z i ≠ F (rotate s (mixTuple z y b)) (i - s) then (1 : ℝ) else 0))

/-- `Pr[T'' rejects ∧ ¬B ∣ x̄ = z, i selected]` (`B` is Definition A.6's bad event, which does not
involve the rotation at all). -/
def rotRejectNotBadCond (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (z : Fin ℓ → V)
    (i : Fin ℓ) : ℝ :=
  ∑ b : Fin ℓ → Bool,
    coinWeightAt α i b *
      ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ y : Fin ℓ → V,
          (1 / (ℓ : ℝ)) *
            ∑ s : Fin ℓ,
              (if F z i ≠ F (rotate s (mixTuple z y b)) (i - s) ∧ ¬ BadEvent α F f z b then
                (1 : ℝ) else 0))

/-- `Pr[T'' rejects ∧ ¬B]`. -/
def tRotRejectNotBadProb (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) : ℝ :=
  (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
    ∑ xbar : Fin ℓ → V,
      ∑ i ∈ wrongCoords F f xbar,
        (1 / kMax α F f xbar) * rotRejectNotBadCond α F f xbar i

omit [Fintype A] [DecidableEq V] in
/-- `Pr[rejects ∧ ¬B] ≥ Pr[rejects] - Pr[B]`, at the level of `T''`'s conditional
probabilities. -/
theorem rotRejectCond_sub_badCond_le [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (z : Fin ℓ → V) (i : Fin ℓ) :
    rotRejectCond α F z i - badCond α F f z i ≤ rotRejectNotBadCond α F f z i := by
  have hN : (Fintype.card (Fin ℓ → V) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [rotRejectCond, badCond, rotRejectNotBadCond, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hB : (if BadEvent α F f z b then (1 : ℝ) else 0)
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ _y : Fin ℓ → V, (1 / (ℓ : ℝ)) *
          ∑ _s : Fin ℓ, (if BadEvent α F f z b then (1 : ℝ) else 0) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hB, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity))
    (coinWeightAt_nonneg hα0 hα1 i b)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  by_cases hb : BadEvent α F f z b <;>
    by_cases hr : F z i ≠ F (rotate s (mixTuple z y b)) (i - s) <;> simp [hb, hr]

omit [Fintype A] in
/-- **Identification of `T''`'s step with the composite operator `exStep`** (module docstring, step
1). For a point `p = (i, z̄)` of `E_{x₀}` with `F(z̄)_i = a`, the conditional rejection probability
of `T''` (having selected `i`) is exactly one step of `exStep` applied to the indicator of
`S_aᶜ ⊆ E_{x₀}`: `T''` rejects iff the rotated second query lands outside `S_a`. -/
theorem rotRejectCond_eq_exStep (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) {x₀ : V} {a : A}
    (p : Ex V ℓ x₀) (hp : F p.1.2 p.1.1 = a) :
    rotRejectCond α F p.1.2 p.1.1
      = exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p := by
  have h := sum_coinAt_filler_eq_Gstep (V := V) α (exFib p)
    (fun u => (1 / (ℓ : ℝ)) *
      ∑ s : Fin ℓ, (if F p.1.2 p.1.1 ≠ F (rotate s u) (p.1.1 - s) then (1 : ℝ) else 0))
  have hrc : rotRejectCond α F p.1.2 p.1.1
      = ∑ b : Fin ℓ → Bool,
          (∏ j, if j = p.1.1 then (if b j then (1 : ℝ) else 0)
            else (if b j then α else (1 - α))) *
            ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
              ∑ y : Fin ℓ → V,
                (1 / (ℓ : ℝ)) *
                  ∑ s : Fin ℓ,
                    (if F p.1.2 p.1.1
                        ≠ F (rotate s fun j => if b j then (exFib p).1 j else y j) (p.1.1 - s) then
                      (1 : ℝ) else 0)) := rfl
  have hstep : exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p
      = Gstep α (fun w : Vxi V ℓ p.1.1 x₀ =>
          exR (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0)
            (exMk p.1.1 w)) (exFib p) := rfl
  rw [hrc, h, hstep]
  congr 1
  funext w
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  have hmem : exRot s (exMk p.1.1 w) ∈ (enlargedSliceSet F x₀ a)ᶜ
      ↔ ¬ (F (rotate s w.1) (p.1.1 - s) = a) := by
    simp only [Finset.mem_compl, enlargedSliceSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  refine if_congr (Iff.trans ?_ hmem.symm) rfl rfl
  rw [hp]
  exact ne_comm

/-! ## Lemma A.9 on `E_x`: the merged conditioning events

Appendix A conditions on the events `E_{x₀,i₀,a}` ("`T'` selected `i = i₀`, and `x̄_{i₀} = x₀`,
`F(x̄)_{i₀} = a`"). Here the events are **merged over the selected coordinate**: they are indexed
by `(x₀, a)` alone, and `E_{x₀,a}` is the event that the selected pair `(i, x̄)` lies in
`S_a ⊆ E_{x₀}`. The change of state space requires this: the mixing lemma is applied to the
whole of `S_a ⊆ E_{x₀}` (the set Proposition A.10 controls, `card_enlargedSliceSet_div_le_half`),
so Proposition A.11 must bound `‖P_a‖₂²` by `1/(16|S_a|α²)` with the same `S_a`. Conditioning on
`i₀` as well would only give the bound for one block, weaker by a factor of up to `ℓ`. -/

omit [Fintype A] [NeZero ℓ] in
/-- A sum over `E_x` written as a sum over all pairs, cut down by an indicator (the analogue of
`sum_Vxi_eq_sum_ite`). -/
theorem sum_Ex_eq_sum_ite {x : V} (H : Fin ℓ × (Fin ℓ → V) → ℝ) :
    (∑ p : Ex V ℓ x, H p.1) = ∑ q : Fin ℓ × (Fin ℓ → V), (if q.2 q.1 = x then H q else 0) := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun q => by simp) H).symm

omit [Fintype A] [NeZero ℓ] in
/-- A sum over `S_a ⊆ E_{x₀}` written as a sum over the corresponding set of pairs. -/
theorem sum_enlargedSliceSet_eq_sum_filter (F : (Fin ℓ → V) → Fin ℓ → A) (x₀ : V) (a : A)
    (H : Fin ℓ × (Fin ℓ → V) → ℝ) :
    (∑ p ∈ enlargedSliceSet F x₀ a, H p.1)
      = ∑ q ∈ Finset.univ.filter fun q : Fin ℓ × (Fin ℓ → V) =>
          (q.2 q.1, F q.2 q.1) = (x₀, a), H q := by
  rw [enlargedSliceSet, Finset.sum_filter,
    sum_Ex_eq_sum_ite (x := x₀) fun q => if F q.2 q.1 = a then H q else 0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h1 : q.2 q.1 = x₀ <;> by_cases h2 : F q.2 q.1 = a <;> simp [h1, h2, Prod.ext_iff]

omit [NeZero ℓ] in
/-- **The merged event partition.**  Summing any quantity `G(x̄, i)` over the pairs `(x̄, i)` with
`i ∈ wrong(x̄)` — the index set of `T''`'s outer sums — is the same as summing it over the merged
conditioning events: over all `x₀ ∈ V` and `a ≠ f(x₀)`, of the sum over
`S_a = {(j, z̄) ∈ E_{x₀} | F(z̄)_j = a}`. -/
theorem sum_wrong_eq_sum_ex_events (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (G : (Fin ℓ → V) → Fin ℓ → ℝ) :
    (∑ xbar : Fin ℓ → V, ∑ i ∈ wrongCoords F f xbar, G xbar i)
      = ∑ x₀ : V, ∑ a : A,
          (if a ≠ f x₀ then ∑ p ∈ enlargedSliceSet F x₀ a, G p.1.2 p.1.1 else 0) := by
  have h1 : ∀ xbar : Fin ℓ → V, (∑ i ∈ wrongCoords F f xbar, G xbar i)
      = ∑ i : Fin ℓ, (if F xbar i ≠ f (xbar i) then G xbar i else 0) := by
    intro xbar
    rw [wrongCoords, Finset.sum_filter]
  have h2 : (∑ xbar : Fin ℓ → V, ∑ i : Fin ℓ, (if F xbar i ≠ f (xbar i) then G xbar i else 0))
      = ∑ q : Fin ℓ × (Fin ℓ → V), (if F q.2 q.1 ≠ f (q.2 q.1) then G q.2 q.1 else 0) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun xbar (_ : xbar ∈ Finset.univ) => h1 xbar, h2,
    ← Finset.sum_fiberwise Finset.univ (fun q : Fin ℓ × (Fin ℓ → V) => (q.2 q.1, F q.2 q.1))
      (fun q => if F q.2 q.1 ≠ f (q.2 q.1) then G q.2 q.1 else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = f x₀
  · rw [ite_eq_right (by simp [ha])]
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨-, hx⟩ := Finset.mem_filter.mp hq
    have hx1 : q.2 q.1 = x₀ := congrArg Prod.fst hx
    have hx2 : F q.2 q.1 = a := congrArg Prod.snd hx
    exact ite_eq_right (not_not.mpr (by rw [hx1, hx2]; exact ha))
  · rw [ite_eq_left ha, sum_enlargedSliceSet_eq_sum_filter F x₀ a fun q => G q.2 q.1]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨-, hx⟩ := Finset.mem_filter.mp hq
    have hx1 : q.2 q.1 = x₀ := congrArg Prod.fst hx
    have hx2 : F q.2 q.1 = a := congrArg Prod.snd hx
    exact ite_eq_left (by rw [hx1, hx2]; exact ha)

/-! ### The conditional distribution `P_a` on `E_{x₀}`, and Proposition A.11 -/

omit [Fintype A] in
/-- `Pr[E_{x₀,a}] · |X̄|`, the unnormalised weight of the merged conditioning event: each pair
`(j, z̄) ∈ S_a` contributes `T''`'s selection probability `1/k(z̄)`. -/
def exEventWeight (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A) : ℝ :=
  ∑ p ∈ enlargedSliceSet F x₀ a, 1 / kMax α F f p.1.2

omit [Fintype A] in
/-- `P_a`, the law of the selected pair conditioned on `E_{x₀,a}`: proportional to `1/k(z̄)` on
`S_a`, and `0` elsewhere. -/
def exCondDist (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A) :
    Ex V ℓ x₀ → ℝ :=
  fun p => (if p ∈ enlargedSliceSet F x₀ a then 1 / kMax α F f p.1.2 else 0) /
    exEventWeight α F f x₀ a

omit [Fintype A] [NeZero ℓ] in
theorem exEventWeight_pos {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (x₀ : V) (a : A) (hS : (enlargedSliceSet F x₀ a).Nonempty) :
    0 < exEventWeight α F f x₀ a :=
  Finset.sum_pos (fun p _ => one_div_pos.mpr (kMax_pos hα F f p.1.2)) hS

omit [Fintype A] [NeZero ℓ] in
/-- The normalising constant is at least `|S_a|/ℓ`, because `k(z̄) ≤ ℓ` always. -/
theorem card_div_le_exEventWeight {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A) :
    ((enlargedSliceSet F x₀ a).card : ℝ) / (ℓ : ℝ) ≤ exEventWeight α F f x₀ a := by
  have h := Finset.sum_le_sum (s := enlargedSliceSet F x₀ a)
    (f := fun _ : Ex V ℓ x₀ => 1 / (ℓ : ℝ)) (g := fun p => 1 / kMax α F f p.1.2)
    fun p _ => one_div_card_le_one_div_kMax hα hkl F f p.1.2
  rwa [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h

omit [Fintype A] [NeZero ℓ] in
theorem exCondDist_nonneg {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (x₀ : V) (a : A) (p : Ex V ℓ x₀) : 0 ≤ exCondDist α F f x₀ a p := by
  refine div_nonneg ?_ (Finset.sum_nonneg fun p' _ => ?_)
  · split
    · exact le_of_lt (one_div_pos.mpr (kMax_pos hα F f p.1.2))
    · exact le_rfl
  · exact le_of_lt (one_div_pos.mpr (kMax_pos hα F f p'.1.2))

omit [Fintype A] [NeZero ℓ] in
theorem exCondDist_eq_zero_of_notMem (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (x₀ : V) (a : A) {p : Ex V ℓ x₀} (hp : p ∉ enlargedSliceSet F x₀ a) :
    exCondDist α F f x₀ a p = 0 := by
  rw [exCondDist, ite_eq_right hp, zero_div]

omit [Fintype A] [NeZero ℓ] in
theorem sum_exCondDist {α : ℝ} (hα : 0 < α) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A)
    (x₀ : V) (a : A) (hS : (enlargedSliceSet F x₀ a).Nonempty) :
    ∑ p, exCondDist α F f x₀ a p = 1 := by
  have hD := exEventWeight_pos hα F f x₀ a hS
  unfold exCondDist
  rw [← Finset.sum_div, show (∑ p : Ex V ℓ x₀,
      (if p ∈ enlargedSliceSet F x₀ a then 1 / kMax α F f p.1.2 else 0))
      = exEventWeight α F f x₀ a by
    rw [exEventWeight, ← Finset.sum_filter]
    exact Finset.sum_congr (by simp [enlargedSliceSet]) fun _ _ => rfl]
  exact div_self (ne_of_gt hD)

omit [Fintype A] [NeZero ℓ] in
/-- **Proposition A.11 on `E_{x₀}`** (the pointwise bound): the largest atom of `P_a` is at most
`αℓ/(16|S_a|)`, combining `1/k(z̄) ≤ α/16` with `Pr[E_{x₀,a}] ≥ |S_a|/(|X̄| ℓ)`. -/
theorem exCondDist_le {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A)
    (hS : (enlargedSliceSet F x₀ a).Nonempty) (p : Ex V ℓ x₀) :
    exCondDist α F f x₀ a p ≤ α * (ℓ : ℝ) / (16 * ((enlargedSliceSet F x₀ a).card : ℝ)) := by
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hkl
  have hcard : (0 : ℝ) < ((enlargedSliceSet F x₀ a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hD := exEventWeight_pos hα F f x₀ a hS
  have hnum : (if p ∈ enlargedSliceSet F x₀ a then 1 / kMax α F f p.1.2 else 0) ≤ α / 16 := by
    split
    · exact one_div_kMax_le hα F f p.1.2
    · positivity
  have hden := card_div_le_exEventWeight hα hkl F f x₀ a
  unfold exCondDist
  rw [div_le_iff₀ hD]
  calc (if p ∈ enlargedSliceSet F x₀ a then 1 / kMax α F f p.1.2 else 0) ≤ α / 16 := hnum
    _ = (α * (ℓ : ℝ) / (16 * ((enlargedSliceSet F x₀ a).card : ℝ))) *
          (((enlargedSliceSet F x₀ a).card : ℝ) / (ℓ : ℝ)) := by field_simp
    _ ≤ (α * (ℓ : ℝ) / (16 * ((enlargedSliceSet F x₀ a).card : ℝ))) *
          exEventWeight α F f x₀ a :=
        mul_le_mul_of_nonneg_left hden (by positivity)

omit [Fintype A] [NeZero ℓ] in
/-- **Proposition A.11 on `E_{x₀}`**, in the form `‖P_a‖₂² ≤ 1/(16 |S_a| α²)` used in
Proposition A.12. -/
theorem sum_sq_exCondDist_le {α : ℝ} (hα : 0 < α) (hkl : 16 / α ≤ (ℓ : ℝ))
    (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A)
    (hS : (enlargedSliceSet F x₀ a).Nonempty) :
    ∑ p, (exCondDist α F f x₀ a p) ^ 2
      ≤ 1 / (16 * ((enlargedSliceSet F x₀ a).card : ℝ) * α ^ 2) := by
  have hcard : (0 : ℝ) < ((enlargedSliceSet F x₀ a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  refine le_trans (sum_sq_le_of_sum_eq_one (exCondDist_nonneg hα F f x₀ a)
    (sum_exCondDist hα F f x₀ a hS) (exCondDist_le hα hkl F f x₀ a hS)) ?_
  exact alpha_card_bound hα hαl hcard

omit [Fintype A] [NeZero ℓ] in
/-- **Bayes' rule for `T''`.** Averaging any quantity `R` against the posterior `P_a` is the
`1/k`-weighted sum of `R` over `S_a`, normalised by `exEventWeight`. -/
theorem sum_exCondDist_mul (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (x₀ : V) (a : A)
    (R : Ex V ℓ x₀ → ℝ) :
    (∑ p, exCondDist α F f x₀ a p * R p)
      = (∑ p ∈ enlargedSliceSet F x₀ a, (1 / kMax α F f p.1.2) * R p) /
          exEventWeight α F f x₀ a := by
  have hterm : ∀ p : Ex V ℓ x₀,
      exCondDist α F f x₀ a p * R p
        = (if p ∈ enlargedSliceSet F x₀ a then (1 / kMax α F f p.1.2) * R p else 0) /
            exEventWeight α F f x₀ a := by
    intro p
    rw [exCondDist]
    split <;> simp [div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hterm p, ← Finset.sum_div,
    Finset.sum_ite_mem, Finset.univ_inter]

/-! ### Lemma A.9 -/

/-- **Lemma A.9 for a single merged conditioning event `E_{x₀,a}`.**
`Pr[T'' rejects ∧ ¬B ∣ E_{x₀,a}] ≥ 1/4 - 2/9 = 1/36`, in unnormalised form (both sides
multiplied by `Pr[E_{x₀,a}] · |X̄| = exEventWeight`).

The `1/4` is Equation (4) on `E_{x₀}` (`one_quarter_le_sum_compl_exStepAdj`, applied with
Proposition A.10 for an arbitrary table, `card_enlargedSliceSet_div_le_half`, and
Proposition A.11, `sum_sq_exCondDist_le`); the `2/9` is Proposition A.7
(`badEvent_prob_lt_two_ninths`), which does not depend on the state space since the bad event
does not involve the rotation. -/
theorem ex_event_bound [Nonempty A] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hkl : 16 / α ≤ (ℓ : ℝ))
    (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A) (x₀ : V) (a : A)
    (ha : a ≠ plurality ℓ F x₀) :
    (1 / 36) * exEventWeight α F (plurality ℓ F) x₀ a
      ≤ ∑ p ∈ enlargedSliceSet F x₀ a,
          (1 / kMax α F (plurality ℓ F) p.1.2) *
            rotRejectNotBadCond α F (plurality ℓ F) p.1.2 p.1.1 := by
  have hV : Nonempty V := ⟨x₀⟩
  rcases (enlargedSliceSet F x₀ a).eq_empty_or_nonempty with hemp | hne
  · rw [exEventWeight, hemp]
    simp
  have hD : 0 < exEventWeight α F (plurality ℓ F) x₀ a :=
    exEventWeight_pos hα0 F (plurality ℓ F) x₀ a hne
  rw [← le_div_iff₀ hD, ← sum_exCondDist_mul α F (plurality ℓ F) x₀ a
    (fun p => rotRejectNotBadCond α F (plurality ℓ F) p.1.2 p.1.1)]
  -- the pointwise comparison `Pr[rejects ∧ ¬B ∣ x̄ = z̄, i] ≥ (exStep 1_{S_aᶜ})(p) - 2/9`
  have hpoint : ∀ p : Ex V ℓ x₀,
      exCondDist α F (plurality ℓ F) x₀ a p *
          (exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p - 2 / 9)
        ≤ exCondDist α F (plurality ℓ F) x₀ a p *
            rotRejectNotBadCond α F (plurality ℓ F) p.1.2 p.1.1 := by
    intro p
    by_cases hp : p ∈ enlargedSliceSet F x₀ a
    · refine mul_le_mul_of_nonneg_left ?_
        (exCondDist_nonneg hα0 F (plurality ℓ F) x₀ a p)
      have hpa : F p.1.2 p.1.1 = a := by simpa [enlargedSliceSet] using hp
      have hi : p.1.1 ∈ wrongCoords F (plurality ℓ F) p.1.2 := by
        rw [wrongCoords, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hpa, p.2]; exact ha⟩
      have h1 := rotRejectCond_sub_badCond_le hα0.le hα1 F (plurality ℓ F) p.1.2 p.1.1
      have h2 := badCond_lt hα0 hα1 F (plurality ℓ F) p.1.2 hi
      have h3 := rotRejectCond_eq_exStep α F p hpa
      linarith
    · rw [exCondDist_eq_zero_of_notMem α F (plurality ℓ F) x₀ a hp]
      simp
  calc (1 : ℝ) / 36
      ≤ (∑ p ∈ (enlargedSliceSet F x₀ a)ᶜ,
          exStepAdj α (exCondDist α F (plurality ℓ F) x₀ a) p) - 2 / 9 := by
        have h4 := one_quarter_le_sum_compl_exStepAdj hα0 hα1
          (sum_exCondDist hα0 F (plurality ℓ F) x₀ a hne)
          (card_enlargedSliceSet_div_le_half ℓ F x₀ a ha)
          (sum_sq_exCondDist_le hα0 hkl hαl F (plurality ℓ F) x₀ a hne)
        linarith
    _ = ∑ p, exCondDist α F (plurality ℓ F) x₀ a p *
          (exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p
            - 2 / 9) := by
        have hsum1 := sum_mul_exStep_compl (V := V) α (exCondDist α F (plurality ℓ F) x₀ a)
          (enlargedSliceSet F x₀ a)
        have hsum2 := sum_exCondDist hα0 F (plurality ℓ F) x₀ a hne
        have hexp : (∑ p, exCondDist α F (plurality ℓ F) x₀ a p *
              (exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p
                - 2 / 9))
            = (∑ p, exCondDist α F (plurality ℓ F) x₀ a p *
                exStep α (fun q => if q ∈ (enlargedSliceSet F x₀ a)ᶜ then (1 : ℝ) else 0) p)
              - (2 / 9) * ∑ p, exCondDist α F (plurality ℓ F) x₀ a p := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [hexp, hsum1, hsum2]
        ring
    _ ≤ ∑ p, exCondDist α F (plurality ℓ F) x₀ a p *
          rotRejectNotBadCond α F (plurality ℓ F) p.1.2 p.1.1 :=
        Finset.sum_le_sum fun p _ => hpoint p

/-- **Lemma A.9 for the revised test**: `Pr[T'' rejects ∧ ¬B] = Ω(γ)`, with the paper's explicit
constant `576 = 36 · 16` — `36 = 1/(1/4 - 2/9)` from `ex_event_bound` and `16` from the selection
bound `badFraction_div_sixteen_le_selectProb`, which is unchanged (it only involves `k(x̄)` and
`|wrong(x̄)|`). -/
theorem tRotRejectNotBadProb_ge [Nonempty A] [Nonempty V] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A) :
    badFraction F (plurality ℓ F) (1 / α) / 576
      ≤ tRotRejectNotBadProb α F (plurality ℓ F) := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  have hkey : badFraction F (plurality ℓ F) (1 / α) / 576
      ≤ (1 / 36) * ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V, ∑ _i ∈ wrongCoords F (plurality ℓ F) xbar,
          1 / kMax α F (plurality ℓ F) xbar) := by
    have h := badFraction_div_sixteen_le_selectProb hα0 F (plurality ℓ F)
    linarith
  refine le_trans hkey ?_
  rw [tRotRejectNotBadProb,
    sum_wrong_eq_sum_ex_events F (plurality ℓ F)
      (fun xbar _i => 1 / kMax α F (plurality ℓ F) xbar),
    sum_wrong_eq_sum_ex_events F (plurality ℓ F)
      (fun xbar i => (1 / kMax α F (plurality ℓ F) xbar) *
        rotRejectNotBadCond α F (plurality ℓ F) xbar i),
    ← mul_assoc, mul_comm (1 / 36 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hNnn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ≠ plurality ℓ F x₀
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hb := ex_event_bound hα0 hα1 hkl hαl F x₀ a ha
    rw [exEventWeight] at hb
    exact hb
  · rw [ite_eq_right ha, ite_eq_right ha, mul_zero]

/-! ### Lemma A.8 for the revised test

`T''` and the revised test of Figure 3's caption make the *same* rotated second query — the
rotation `s` is drawn identically by both — so the paper's comparison goes through unchanged: the
extra `(1/ℓ)∑_s` is common to the two sides and the pointwise estimate is applied inside it. -/

omit [Fintype A] [DecidableEq V] [NeZero ℓ] in
/-- `revisedConsistencyRejectProb` restated with the abbreviations `coinWeight`/`mixTuple`. -/
theorem revisedConsistencyRejectProb_eq' (α : ℝ) (F : (Fin ℓ → V) → Fin ℓ → A) :
    revisedConsistencyRejectProb α F
      = (1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
        ∑ xbar : Fin ℓ → V,
          ∑ b : Fin ℓ → Bool,
            coinWeight α b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (1 / (ℓ : ℝ)) *
                    ∑ s : Fin ℓ,
                      (if ∃ j, b (j + s) ∧
                          F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
                        (1 : ℝ) else 0)) :=
  rfl

omit [Fintype V] [Fintype A] [DecidableEq V] in
/-- The pointwise core of Lemma A.8 for the revised test, at a fixed tuple `x̄`, coin pattern `b`,
filler `y` and rotation `s`.  Exactly `tPrime_pointwise_le` with the rotated
predicates: `T''` rejects at the single coordinate `i` (reading the rotated query at `i - s`),
whereas the revised test rejects on *any* coordinate `j + s ∈ J_T`. -/
theorem rot_pointwise_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) (xbar y : Fin ℓ → V) (b : Fin ℓ → Bool)
    (s : Fin ℓ) :
    (∑ i ∈ wrongCoords F f xbar,
        (1 / kMax α F f xbar) *
          (coinWeightAt α i b *
            (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
              then (1 : ℝ) else 0)))
      ≤ 9 * (coinWeight α b *
          (if ∃ j, b (j + s) ∧ F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
            (1 : ℝ) else 0)) := by
  have hcw : 0 ≤ coinWeight α b := coinWeight_nonneg hα0.le hα1 b
  have hk : 0 < kMax α F f xbar := kMax_pos hα0 F f xbar
  have hRHSnonneg : 0 ≤ 9 * (coinWeight α b *
      (if ∃ j, b (j + s) ∧ F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
        (1 : ℝ) else 0)) := by
    refine mul_nonneg (by norm_num) (mul_nonneg hcw ?_)
    split <;> norm_num
  by_cases hB : BadEvent α F f xbar b
  · -- The bad event occurred: the left-hand side is identically zero.
    have hzero : ∀ i ∈ wrongCoords F f xbar,
        (1 / kMax α F f xbar) *
          (coinWeightAt α i b *
            (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
              then (1 : ℝ) else 0)) = 0 := by
      intro i _
      rw [ite_eq_right (fun h => h.2 hB)]
      ring
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    exact hRHSnonneg
  · by_cases hrej : ∃ j, b (j + s) ∧ F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j
    · -- the revised test rejects too; bound the left-hand side by the total `T''`-weight
      rw [ite_eq_left hrej, mul_one]
      have hstep1 : (∑ i ∈ wrongCoords F f xbar,
          (1 / kMax α F f xbar) *
            (coinWeightAt α i b *
              (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
                then (1 : ℝ) else 0)))
          ≤ ∑ i ∈ wrongCoords F f xbar, (1 / kMax α F f xbar) * coinWeightAt α i b := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnn : 0 ≤ coinWeightAt α i b := coinWeightAt_nonneg hα0.le hα1 i b
        rcases (by split <;> simp :
            (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
              then (1 : ℝ) else 0) = 1 ∨
            (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
              then (1 : ℝ) else 0) = 0) with h | h <;> rw [h] <;> linarith
      have hstep2 : (∑ i ∈ wrongCoords F f xbar, (1 / kMax α F f xbar) * coinWeightAt α i b)
          = (1 / kMax α F f xbar) *
            (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hc : ∀ i ∈ wrongCoords F f xbar,
            coinWeightAt α i b = if b i = true then α⁻¹ * coinWeight α b else 0 := by
          intro i _
          exact coinWeightAt_eq (ne_of_gt hα0) i b
        rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          jPrimeWrong]
      have hnb : ((jPrimeWrong F f xbar b).card : ℝ) / kMax α F f xbar ≤ 9 * α :=
        (not_badEvent_iff α F f xbar b).mp hB
      have hfin : (1 / kMax α F f xbar) *
          (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b))
            ≤ 9 * coinWeight α b := by
        have hnn : 0 ≤ α⁻¹ * coinWeight α b := mul_nonneg (by positivity) hcw
        have h1 : (1 / kMax α F f xbar) *
            (((jPrimeWrong F f xbar b).card : ℝ) * (α⁻¹ * coinWeight α b))
              = (((jPrimeWrong F f xbar b).card : ℝ) / kMax α F f xbar) *
                (α⁻¹ * coinWeight α b) := by ring
        have h2 : (((jPrimeWrong F f xbar b).card : ℝ) / kMax α F f xbar) *
            (α⁻¹ * coinWeight α b) ≤ (9 * α) * (α⁻¹ * coinWeight α b) :=
          mul_le_mul_of_nonneg_right hnb hnn
        have h3 : (9 * α) * (α⁻¹ * coinWeight α b) = 9 * coinWeight α b := by field_simp
        rw [h1, ← h3]
        exact h2
      exact hstep1.trans (hstep2.trans_le hfin)
    · -- the revised test accepts, hence so does `T''` at every candidate index
      have hzero : ∀ i ∈ wrongCoords F f xbar,
          (1 / kMax α F f xbar) *
            (coinWeightAt α i b *
              (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s) ∧ ¬ BadEvent α F f xbar b
                then (1 : ℝ) else 0)) = 0 := by
        intro i _
        by_cases hbi : b i = true
        · have hne : ¬ (F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s)) := fun h =>
            hrej ⟨i - s, by rwa [sub_add_cancel], by rwa [sub_add_cancel]⟩
          rw [ite_eq_right (fun h => hne h.1)]
          ring
        · rw [coinWeightAt_eq_zero (by simpa using hbi)]
          ring
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      exact hRHSnonneg

omit [Fintype A] [DecidableEq V] in
/-- Lemma A.8 for the revised test, conditioned on a fixed value of `x̄`. -/
theorem rot_inner_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (F : (Fin ℓ → V) → Fin ℓ → A)
    (f : V → A) (xbar : Fin ℓ → V) :
    (∑ i ∈ wrongCoords F f xbar, (1 / kMax α F f xbar) * rotRejectNotBadCond α F f xbar i)
      ≤ 9 * ∑ b : Fin ℓ → Bool,
            coinWeight α b *
              ((1 / (Fintype.card (Fin ℓ → V) : ℝ)) *
                ∑ y : Fin ℓ → V,
                  (1 / (ℓ : ℝ)) *
                    ∑ s : Fin ℓ,
                      (if ∃ j, b (j + s) ∧
                          F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
                        (1 : ℝ) else 0)) := by
  set N : ℝ := (Fintype.card (Fin ℓ → V) : ℝ) with hN
  have hCnn : (0 : ℝ) ≤ (1 / N) * (1 / (ℓ : ℝ)) := by positivity
  have hpush : ∀ (c : ℝ) (g : (Fin ℓ → V) → Fin ℓ → ℝ),
      c * ((1 / N) * ∑ y : Fin ℓ → V, (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ, g y s)
        = ∑ y : Fin ℓ → V, ∑ s : Fin ℓ, ((1 / N) * (1 / (ℓ : ℝ))) * (c * g y s) := by
    intro c g
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
  have hLHS : (∑ i ∈ wrongCoords F f xbar,
      (1 / kMax α F f xbar) * rotRejectNotBadCond α F f xbar i)
      = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, ∑ s : Fin ℓ,
          ((1 / N) * (1 / (ℓ : ℝ))) *
            ∑ i ∈ wrongCoords F f xbar,
              (1 / kMax α F f xbar) *
                (coinWeightAt α i b *
                  (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s)
                      ∧ ¬ BadEvent α F f xbar b then (1 : ℝ) else 0)) := by
    have h1 : ∀ i : Fin ℓ, (1 / kMax α F f xbar) * rotRejectNotBadCond α F f xbar i
        = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, ∑ s : Fin ℓ,
            ((1 / N) * (1 / (ℓ : ℝ))) *
              ((1 / kMax α F f xbar) *
                (coinWeightAt α i b *
                  (if F xbar i ≠ F (rotate s (mixTuple xbar y b)) (i - s)
                      ∧ ¬ BadEvent α F f xbar b then (1 : ℝ) else 0))) := by
      intro i
      rw [rotRejectNotBadCond, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hpush (coinWeightAt α i b) _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl fun i (_ : i ∈ wrongCoords F f xbar) => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hRHS : (9 : ℝ) * ∑ b : Fin ℓ → Bool,
      coinWeight α b *
        ((1 / N) * ∑ y : Fin ℓ → V, (1 / (ℓ : ℝ)) * ∑ s : Fin ℓ,
          (if ∃ j, b (j + s) ∧ F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
            (1 : ℝ) else 0))
      = ∑ b : Fin ℓ → Bool, ∑ y : Fin ℓ → V, ∑ s : Fin ℓ,
          ((1 / N) * (1 / (ℓ : ℝ))) *
            (9 * (coinWeight α b *
              (if ∃ j, b (j + s) ∧ F xbar (j + s) ≠ F (rotate s (mixTuple xbar y b)) j then
                (1 : ℝ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpush (coinWeight α b) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left (rot_pointwise_le hα0 hα1 F f xbar y b s) hCnn

omit [Fintype A] [DecidableEq V] in
/-- **Lemma A.8 for the revised test**: `Pr[T'' rejects ∧ ¬B] ≤ 9 · Pr[revised test rejects]`,
with the paper's explicit constant `9`. -/
theorem tRotRejectNotBadProb_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) (f : V → A) :
    tRotRejectNotBadProb α F f ≤ 9 * revisedConsistencyRejectProb α F := by
  have hNnn : (0 : ℝ) ≤ 1 / (Fintype.card (Fin ℓ → V) : ℝ) := by positivity
  rw [tRotRejectNotBadProb, revisedConsistencyRejectProb_eq']
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun xbar _ => rot_inner_le hα0 hα1 F f xbar) hNnn) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring

end RotTestPrime

/-! ## Theorem 4.10 for the revised test and an arbitrary table -/

/-- **Theorem 4.10** (Consistency, Dinur–Reingold, Appendix A) **for an arbitrary table `F`**, in
the form Proposition A.2 states it, about the *revised* test of Figure 3's caption
(`revisedConsistencyRejectProb`), whose second query is made at a uniformly random cyclic rotation
of `x̄'`: if `16/α ≤ ℓ`, `α³ℓ ≤ 1` and the fraction of bad tuples exceeds `γ > 0`, the revised
test rejects with probability at least `γ/5184`.

The statement has to be about the revised test: `not_consistency_soundness_generalTable` refutes
the same statement for `consistencyRejectProb`. The parameter hypotheses `16/α ≤ ℓ` and `α³ℓ ≤ 1`
are the paper's `α = ℓ^{-1/3}` regime, and some such constraint is necessary
(`not_consistency_soundness_unconstrained`).

**This is Proposition A.2**, proved by the argument on the enlarged state space rather than by
the paper's reduction, which cannot be carried out as stated (`no_rotationConsistent_agreeing`
above). The rotation-consistent case is `consistency_soundness_revised_rotationConsistent`, with
the same constant.

**The constant.** `c = 5184 = 9 · 576 = 9 · 36 · 16`, as in
`consistency_soundness_rotationConsistent`: the `9` is Lemma A.8 for the revised test
(`tRotRejectNotBadProb_le`), the `36` is `1/(1/4 - 2/9)` from Equation (4) on `E_x`
(`one_quarter_le_sum_compl_exStepAdj`) and Proposition A.7 (`badEvent_prob_lt_two_ninths`), and
the `16` is the selection bound `Pr[i ≠ 0] ≥ γ/16` (`badFraction_div_sixteen_le_selectProb`). -/
theorem gamma_div_5184_le_revisedConsistencyRejectProb [Nonempty A] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hkl : 16 / α ≤ (ℓ : ℝ)) (hαl : α ^ 3 * (ℓ : ℝ) ≤ 1)
    (F : (Fin ℓ → V) → Fin ℓ → A) {γ : ℝ} (hγ : 0 < γ)
    (hbad : γ < badFraction F (plurality ℓ F) (1 / α)) :
    γ / 5184 ≤ revisedConsistencyRejectProb α F := by
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hkl
  have : NeZero ℓ := ⟨fun h => by rw [h] at hℓ; norm_num at hℓ⟩
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hVne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have hcV : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr hV
    have hc : Fintype.card (Fin ℓ → V) = 0 := by
      rw [Fintype.card_fun, Fintype.card_fin, hcV, Nat.zero_pow hℓ0]
    rw [badFraction, hc] at hbad
    simp at hbad
    linarith
  have h9 := tRotRejectNotBadProb_le hα0 hα1 F (plurality ℓ F)
  have hA9 := tRotRejectNotBadProb_ge hα0 hα1 hkl hαl F
  linarith

/-- **Theorem 4.10 for the revised test and an arbitrary table `F`** (Dinur–Reingold,
Proposition A.2): there is an absolute constant `c > 0` (here `c = 5184`, as in the
rotation-consistent case) such that, if `16/α ≤ ℓ`, `α³ℓ ≤ 1` and the fraction of bad tuples
exceeds `γ > 0`, the revised test rejects with probability at least `γ/c`.

This is `gamma_div_5184_le_revisedConsistencyRejectProb`, stated in the same `∃ c` form as
`consistency_soundness_rotationConsistent`. -/
theorem consistency_soundness_revised :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Nonempty A]
        (ℓ : ℕ) (α : ℝ), 0 < α → α ≤ 1 → 16 / α ≤ (ℓ : ℝ) → α ^ 3 * (ℓ : ℝ) ≤ 1 →
        ∀ (F : (Fin ℓ → V) → Fin ℓ → A) (γ : ℝ), 0 < γ →
          γ < badFraction F (plurality ℓ F) (1 / α) →
          γ / c ≤ revisedConsistencyRejectProb α F :=
  ⟨5184, by norm_num, fun _ℓ _α hα0 hα1 hkl hαl F _γ hγ hbad =>
    gamma_div_5184_le_revisedConsistencyRejectProb hα0 hα1 hkl hαl F hγ hbad⟩

end

end
end PCP.DinurReingold
