import UniqueGames.DKKMS.Reduction.BadEdge

/-!
# The auxiliary lemma of Section 5.2 of DKKMS

Section 5.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, uses the following lemma in the soundness proof.

> **Lemma.**  Let `U` be a fixed question to the first prover, let `Q ⊆ F₂ⁿ` have dimension `q`
> and let `W ⊆ X_U` have codimension `r`.  Let `V ⊆ U` be a random question to the second prover
> in the outer PCP game conditioned on `Q`.  Then, with probability at least `1 - 2^{3q+r+1}β` we
> have `dim(W ∩ X_V) = |V| - r`.

This file proves the unconditional form of that estimate (the case `q = 0` of the paper's),
`ThreeLin.lem_aux_uncond`.  The bound obtained here is `2^r·β`, which is better than the
`2^{3q+r+1}β` the statement asks for by a factor `2^{3q+1}`.  `ThreeLin.lem_aux` restates it with
the paper's constant, and `ThreeLin.lem_aux_conditional` is the form conditioned on `Q`.

## The proof, and how it departs from the paper's

The paper argues dually: it writes `W ⊆ X_U` as the solution set of `r` equations
`⟨u_j, x⟩ = 0`, observes that `dim(W ∩ X_V) < |V| - r` exactly when some nonzero linear
combination of the `u_j` is supported inside `U \ V`, and union-bounds over the `2^r`
combinations.  The proof here works with subspaces directly and replaces the dual argument by an
equivalent primal one:

* `finrank_inf_add_eq_iff`: for `W, Y ⊆ A` with `dim W + r = dim A`, the event
  `dim(W ⊓ Y) + r = dim Y` is exactly `W ⊔ Y = A`.  This is the modular law
  `dim(W ⊔ Y) + dim(W ⊓ Y) = dim W + dim Y` together with `W ⊔ Y ≤ A`, and it replaces the
  paper's linear-dependence reformulation.
* `exists_hyperplane_of_sup_ne`: if `W ⊔ X_V ≠ X_U` then some hyperplane `H` of `X_U` contains
  both `W` and `X_V`.  The hyperplanes containing `W` are the members of the zoom window
  `Zoom[W, X_U]` at dimension `dim X_U - 1`, and `card_hyperplanes_le` (via
  `Grassmann.grCard_pred_le`) shows there are at most `2^r`.  So they, and not the `2^r` linear
  combinations, index the union bound.
* `wexp_coordSpace_le_le`: for each such `H`, `Pr[X_V ⊆ H] ≤ β`.  Since `H` does not contain all
  of `X_U`, some standard basis vector `e_a` with `a` a variable of `U` is outside `H`, and then
  `X_V ⊆ H` forces `a ∉ V`; that requires the equation of `U` containing `a` to be restricted to a
  single variable, which has probability exactly `β`.

The last step needs the marginal of the product weight `restrictionWeight` at one coordinate,
`wexp_restrictionWeight_coord`, the analogue of `sum_restrictionWeight` with a general
integrand at one coordinate.

`unitVec` and `coordSpace_le_of_unitVec_mem` supply the fact that `X_S` is spanned by the
standard basis vectors indexed by `S`.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

/-! ## Three generic facts about weighted expectations -/

/-- Monotonicity of `wexp` where it matters: a pointwise bound at the restrictions of nonzero
weight suffices.  `restrictionFinset` contains invalid restrictions too, and those are exactly
the ones carrying weight `0`. -/
theorem wexp_le_wexp_of_weight_ne_zero {α : Type*} {s : Finset α} {w f g : α → ℝ}
    (hw : IsProbWeight s w) (h : ∀ x ∈ s, w x ≠ 0 → f x ≤ g x) :
    wexp s w f ≤ wexp s w g := by
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases hwx : w x = 0
  · rw [hwx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx hwx) (hw.nonneg x hx)

/-- The expectation of `1 - f` is `1 - E f`.  This is how a lower bound on the probability of an
event is turned into an upper bound on the probability of its complement. -/
theorem wexp_one_sub {α : Type*} {s : Finset α} {w : α → ℝ} (hw : IsProbWeight s w)
    (f : α → ℝ) : wexp s w (fun x => 1 - f x) = 1 - wexp s w f := by
  unfold wexp
  rw [Finset.sum_congr rfl fun x _ => mul_sub (w x) 1 (f x), Finset.sum_sub_distrib]
  simp [hw.total]

/-- `wexp` commutes with a finite sum in the integrand: the union bound. -/
theorem wexp_sum {α ι' : Type*} (s : Finset α) (w : α → ℝ) (t : Finset ι') (f : ι' → α → ℝ) :
    wexp s w (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, wexp s w (f i) := by
  simp only [wexp, Finset.mul_sum]
  rw [Finset.sum_comm]

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## The standard basis of a coordinate subspace

`unitVec` is the paper's `e_a`; this section shows that the `e_a`, `a ∈ S`, span `X_S`.
-/

omit [Fintype ι] [DecidableEq E] in
theorem unitVec_mem_coordSpace {S : Finset ι} {a : ι} (ha : a ∈ S) :
    unitVec a ∈ coordSpace (ι := ι) S := by
  rw [mem_coordSpace]
  intro i hi
  rw [unitVec_apply, ite_eq_right]
  rintro rfl
  exact hi ha

omit [Fintype ι] [DecidableEq E] in
/-- **`X_S` is spanned by its standard basis vectors.**  A submodule containing every `e_a` with
`a ∈ S` contains all of `X_S`, because a vector supported on `S` is the sum of its coordinates
times the corresponding basis vectors. -/
theorem coordSpace_le_of_unitVec_mem {S : Finset ι} {H : Submodule F2 (Space ι)}
    (h : ∀ a ∈ S, unitVec a ∈ H) : coordSpace (ι := ι) S ≤ H := by
  classical
  intro v hv
  have hv' : v = ∑ a ∈ S, v a • unitVec a := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        have : ¬ i = b := fun h => hbi h.symm
        simp [this]
      · intro hcon
        exact absurd hi hcon
    · rw [(mem_coordSpace.1 hv) i hi]
      refine (Finset.sum_eq_zero ?_).symm
      intro b hb
      have : ¬ i = b := fun h => hi (h ▸ hb)
      simp [this]
  rw [hv']
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (h a ha)

omit [Fintype ι] [DecidableEq E] in
/-- Contrapositive form: a subspace that does not contain `X_S` misses one of the basis
vectors. -/
theorem exists_unitVec_notMem {S : Finset ι} {H : Submodule F2 (Space ι)}
    (h : ¬ coordSpace (ι := ι) S ≤ H) : ∃ a ∈ S, unitVec a ∉ H := by
  by_contra hc
  push Not at hc
  exact h (coordSpace_le_of_unitVec_mem hc)

/-! ## The event, primally

The paper's `dim(W ∩ X_V) = |V| - r` is a statement about a *codimension* inside `X_V`; the
modular law turns it into the statement that `W` and `X_V` together span `X_U`, which is what
the union bound below refutes.
-/

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] in
/-- **The event of the auxiliary lemma, restated.**  For `W, Y ⊆ A` with `dim W + r = dim A`,
the paper's `dim(W ⊓ Y) = dim Y - r` holds exactly when `W ⊔ Y = A`.

Both directions are the modular law `dim(W ⊔ Y) + dim(W ⊓ Y) = dim W + dim Y`; the forward one
also uses that a subspace of `A` of the full dimension is `A`. -/
theorem finrank_inf_add_eq_iff {A W Y : Submodule F2 (Space ι)} {r : ℕ}
    (hWA : W ≤ A) (hYA : Y ≤ A)
    (hcodim : Module.finrank F2 W + r = Module.finrank F2 A) :
    Module.finrank F2 ↥(W ⊓ Y) + r = Module.finrank F2 Y ↔ W ⊔ Y = A := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W Y
  constructor
  · intro h
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hWA hYA) (by omega)
  · intro h
    rw [h] at hmod
    omega

open Boolean Grassmann
omit [DecidableEq ι] [Fintype (Space ι)] in
open Classical in
/-- **A hyperplane witnessing the failure.**  If `W` and `Y` do not span `A`, some subspace `H`
of `A` of codimension one contains both.  The conclusion records that `H` lies in `Zoom[W, A]`,
the index set of the union bound, and that it is a proper subspace of `A`, which later supplies a
missing basis vector.  `H` is obtained from `zoom_nonempty` applied to `Zoom[W ⊔ Y, A]`. -/
theorem exists_hyperplane_of_sup_ne {A W Y : Submodule F2 (Space ι)}
    (hWA : W ≤ A) (hYA : Y ≤ A) (hne : W ⊔ Y ≠ A) :
    ∃ H ∈ (zoom (Module.finrank F2 A - 1) W A).filter
        fun H : GrVertex (Module.finrank F2 A - 1) (Space ι) =>
          ¬ A ≤ (H : Submodule F2 (Space ι)),
      Y ≤ (H : Submodule F2 (Space ι)) := by
  classical
  have hlt : W ⊔ Y < A := lt_of_le_of_ne (sup_le hWA hYA) hne
  have hrank : Module.finrank F2 ↥(W ⊔ Y) < Module.finrank F2 A :=
    Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨H, hH⟩ := zoom_nonempty (V := Space ι) (Q := W ⊔ Y) (W := A)
    (ell := Module.finrank F2 A - 1) hlt.le (by omega) (by omega)
  have hHmem := mem_zoom.1 hH
  refine ⟨H, Finset.mem_filter.2 ⟨mem_zoom.2 ⟨le_trans le_sup_left hHmem.1, hHmem.2⟩, ?_⟩,
    le_trans le_sup_right hHmem.1⟩
  intro hAH
  have : Module.finrank F2 A ≤ Module.finrank F2 ↥(H : Submodule F2 (Space ι)) :=
    Submodule.finrank_mono hAH
  rw [H.2] at this
  omega

omit [DecidableEq ι] [Fintype (Space ι)] in
/-- **The union bound's index set is small.**  The subspaces of `A` of codimension one that
contain `W` correspond to the hyperplanes of the `r`-dimensional quotient `A/W`, so there are at
most `2^r` of them; this is `Grassmann.grCard_pred_le`.  In the case `r = 0` (where `W = A`) the
window has at most one member. -/
theorem card_hyperplanes_le {A W : Submodule F2 (Space ι)} {r : ℕ} (hWA : W ≤ A)
    (hcodim : Module.finrank F2 W + r = Module.finrank F2 A) :
    (zoom (Module.finrank F2 A - 1) W A).card ≤ 2 ^ r := by
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · -- `W = A`, so the window is `{A}` or empty
    subst hr
    have hWeq : W = A := Submodule.eq_of_le_of_finrank_eq hWA (by omega)
    refine le_trans (Finset.card_le_one.2 ?_) (by norm_num)
    intro L hL K hK
    have hL' := mem_zoom.1 hL
    have hK' := mem_zoom.1 hK
    exact GrVertex.ext (le_antisymm hL'.2 (hWeq ▸ hL'.1) |>.trans
      (le_antisymm hK'.2 (hWeq ▸ hK'.1)).symm)
  · have hle : Module.finrank F2 W ≤ Module.finrank F2 A - 1 := by omega
    rw [card_zoom_eq_grCard hWA rfl hle]
    have h1 : Module.finrank F2 A - Module.finrank F2 W = r := by omega
    have h2 : Module.finrank F2 A - 1 - Module.finrank F2 W = r - 1 := by omega
    rw [h1, h2]
    exact grCard_pred_le r

/-! ## The marginal of the restriction weight at one coordinate -/

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The mass of "single out a variable" at one equation is `β`; this is the half of
`sum_stepWeight` that the marginal computation needs on its own. -/
theorem sum_stepWeight_some (inst : ThreeLin ι E) (β : ℝ) (e : E) :
    ∑ i : ι, stepWeight inst β e (some i) = β := by
  classical
  have hset : ∑ i : ι, (if i ∈ inst.vars e then β / 3 else 0)
      = ∑ _i ∈ inst.vars e, β / 3 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [show (∑ i : ι, stepWeight inst β e (some i))
      = ∑ i : ι, (if i ∈ inst.vars e then β / 3 else 0) from rfl, hset,
    Finset.sum_const, inst.card_vars e, nsmul_eq_mul]
  ring

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The marginal of `restrictionWeight` at a single equation of `U`.**  The choices at the
coordinates of `U` are independent, so integrating a function of the choice at `e₀` against the
product weight leaves the single-coordinate weight `stepWeight` at `e₀`; the other factors sum to
`1` by `sum_stepWeight`.

This is `sum_restrictionWeight` with one coordinate's total replaced by a general integrand, and
it is what makes "the probability that `a ∉ V`" computable. -/
theorem wexp_restrictionWeight_coord (inst : ThreeLin ι E) (β : ℝ) {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) (g : Option ι → ℝ) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p => g (p e₀ he₀))
      = ∑ o : Option ι, stepWeight inst β e₀ o * g o := by
  classical
  have key := Finset.prod_sum (s := U) (t := fun _ : E => (Finset.univ : Finset (Option ι)))
    (f := fun (e : E) (o : Option ι) => stepWeight inst β e o * (if e = e₀ then g o else 1))
  have hL : (∏ e ∈ U, ∑ o : Option ι, stepWeight inst β e o * (if e = e₀ then g o else 1))
      = ∑ o : Option ι, stepWeight inst β e₀ o * g o := by
    rw [Finset.prod_eq_single e₀]
    · simp
    · intro e _ hne
      simp only [ite_eq_right hne, mul_one]
      exact sum_stepWeight inst β e
    · intro hcon
      exact absurd he₀ hcon
  have hR : ∀ p : ∀ e ∈ U, Option ι,
      (∏ x ∈ U.attach, stepWeight inst β x.1 (p x.1 x.2) *
          (if x.1 = e₀ then g (p x.1 x.2) else 1))
        = restrictionWeight inst β U p * g (p e₀ he₀) := by
    intro p
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (⟨e₀, he₀⟩ : {x // x ∈ U})]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      intro hx1
      exact hx (Subtype.ext hx1)
    · intro hcon
      exact absurd (Finset.mem_attach U _) hcon
  rw [← hL, key, wexp]
  exact (Finset.sum_congr rfl fun p _ => hR p).symm

/-! ## The probability that a fixed variable is dropped -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`Pr[a ∉ V] ≤ β`** for a variable `a` of an equation `e₀ ∈ U`.  Keeping `e₀` whole keeps
every one of its variables, so `a ∉ V` forces the restriction to single out a variable at `e₀`,
and that has probability exactly `β`.

The bound ignores the further gain (`a ∉ V` also needs the singled-out variable to differ from
`a`, which costs another factor `2/3`); `β` is all the union bound needs. -/
theorem wexp_notMem_restrVars_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {U : Finset E} {e₀ : E}
    {a : ι} (he₀ : e₀ ∈ U) (ha : a ∈ inst.vars e₀) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p => if a ∈ restrVars inst U p then (0 : ℝ) else 1) ≤ β := by
  classical
  set g : Option ι → ℝ := fun o => if o = none then 0 else 1 with hg
  have hdom : ∀ p ∈ restrictionFinset inst U,
      (if a ∈ restrVars inst U p then (0 : ℝ) else 1) ≤ g (p e₀ he₀) := by
    intro p _
    by_cases hmem : a ∈ restrVars inst U p
    · rw [ite_eq_left hmem, hg]
      dsimp only
      split <;> norm_num
    · rw [ite_eq_right hmem, hg]
      dsimp only
      rw [ite_eq_right]
      intro hnone
      refine hmem (mem_restrictVars.2 ⟨e₀, he₀, ?_⟩)
      rw [keptVars_none (by rw [toRestriction_mem he₀]; exact hnone)]
      exact ha
  calc wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p => if a ∈ restrVars inst U p then (0 : ℝ) else 1)
      ≤ wexp (restrictionFinset inst U) (restrictionWeight inst β U)
          (fun p => g (p e₀ he₀)) :=
        (isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp hdom
    _ = ∑ o : Option ι, stepWeight inst β e₀ o * g o :=
        wexp_restrictionWeight_coord inst β he₀ g
    _ = β := by
        rw [Fintype.sum_option]
        have hnone : stepWeight inst β e₀ none * g none = 0 := by simp [hg]
        have hsome : ∀ i : ι, stepWeight inst β e₀ (some i) * g (some i)
            = stepWeight inst β e₀ (some i) := by
          intro i
          simp [hg]
        rw [hnone, Finset.sum_congr rfl fun i _ => hsome i, sum_stepWeight_some, zero_add]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Each hyperplane is hit with probability at most `β`.**  If `H` does not contain `X_U` then
some standard basis vector `e_a`, `a` a variable of `U`, is outside `H`; and `X_V ⊆ H` forces
`a ∉ V`, whose probability is `β` by `wexp_notMem_restrVars_le`. -/
theorem wexp_coordSpace_le_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {U : Finset E}
    {H : Submodule F2 (Space ι)} (hH : ¬ inst.varSpace U ≤ H) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U)
        (fun p => if coordSpace (restrVars inst U p) ≤ H then (1 : ℝ) else 0) ≤ β := by
  classical
  rw [inst.varSpace_eq_coordSpace U] at hH
  obtain ⟨a, haS, haH⟩ := exists_unitVec_notMem hH
  obtain ⟨e₀, he₀, ha⟩ := Finset.mem_biUnion.1 haS
  refine le_trans ((isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp ?_)
    (wexp_notMem_restrVars_le h0 h1 he₀ ha)
  intro p _
  by_cases hsub : coordSpace (restrVars inst U p) ≤ H
  · rw [ite_eq_left hsub, ite_eq_right]
    intro hmemV
    exact haH (hsub (unitVec_mem_coordSpace hmemV))
  · rw [ite_eq_right hsub]
    split <;> norm_num

/-! ## The auxiliary lemma, unconditional form -/

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The auxiliary lemma of Section 5.2 with `q = 0`, and with the better constant `2^r`.**

For every tuple `U`, legitimate or not, every `W ⊆ X_U` of codimension `r`, and `0 ≤ β ≤ 1`, a
`β`-random restriction `V` of `U` satisfies `dim(W ∩ X_V) = |V| - r` except with probability at
most `2^r·β`.

The paper states the version conditioned on the first player's subspace `Q`, whose extra factor
`2^{3q}` comes from conditioning; that version is `ThreeLin.lem_aux_conditional`.  The
hypotheses here are those of `ThreeLin.lem_aux` without `q`. -/
theorem lem_aux_uncond (inst : ThreeLin ι E) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (r : ℕ)
    (U : Finset E) (Wsub : Submodule F2 (Space ι)) (hW : Wsub ≤ inst.varSpace U)
    (hcodim : Module.finrank F2 Wsub + r = Module.finrank F2 (inst.varSpace U)) :
    1 - 2 ^ r * β
      ≤ wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
          if Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
              Submodule F2 (Space ι))) + r
              = (restrVars inst U p).card then (1 : ℝ) else 0 := by
  classical
  set A := inst.varSpace U with hA
  set n := Module.finrank F2 A with hn
  set Hs := (zoom (n - 1) Wsub A).filter
    fun H : GrVertex (n - 1) (Space ι) => ¬ A ≤ (H : Submodule F2 (Space ι)) with hHs
  set good : (∀ e ∈ U, Option ι) → ℝ := fun p =>
    if Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
        Submodule F2 (Space ι))) + r = (restrVars inst U p).card then (1 : ℝ) else 0 with hgood
  set ind : GrVertex (n - 1) (Space ι) → (∀ e ∈ U, Option ι) → ℝ := fun H p =>
    if coordSpace (restrVars inst U p) ≤ (H : Submodule F2 (Space ι)) then (1 : ℝ) else 0
    with hind
  have hprob := isProbWeight_restrictionWeight (inst := inst) (β := β) h0 h1 U
  -- the pointwise union bound, at the restrictions of nonzero weight
  have hpt : ∀ p ∈ restrictionFinset inst U, restrictionWeight inst β U p ≠ 0 →
      1 - good p ≤ ∑ H ∈ Hs, ind H p := by
    intro p _ hwp
    have hvalid := validRestriction_of_restrictionWeight_ne_zero hwp
    have hYA : coordSpace (restrVars inst U p) ≤ A := coordSpace_restrictVars_le hvalid
    have hnn : ∀ H ∈ Hs, (0 : ℝ) ≤ ind H p := by
      intro H _
      rw [hind]
      dsimp only
      split <;> norm_num
    by_cases hev : Module.finrank F2 ((Wsub ⊓ coordSpace (restrVars inst U p) :
        Submodule F2 (Space ι))) + r = (restrVars inst U p).card
    · rw [hgood]
      dsimp only
      rw [ite_eq_left hev, sub_self]
      exact Finset.sum_nonneg hnn
    · rw [hgood]
      dsimp only
      rw [ite_eq_right hev, sub_zero]
      -- the event fails, so `W ⊔ X_V ≠ X_U` and a hyperplane witnesses it
      have hrk : Module.finrank F2 ↥(coordSpace (restrVars inst U p))
          = (restrVars inst U p).card := finrank_coordSpace _
      have hne : Wsub ⊔ coordSpace (restrVars inst U p) ≠ A := by
        intro hsup
        exact hev (((finrank_inf_add_eq_iff hW hYA hcodim).2 hsup).trans hrk)
      obtain ⟨H, hHmem, hYH⟩ := exists_hyperplane_of_sup_ne hW hYA hne
      refine le_trans ?_ (Finset.single_le_sum hnn hHmem)
      rw [hind]
      dsimp only
      rw [ite_eq_left hYH]
  -- integrate the pointwise bound against the restriction weight
  have hmain : wexp (restrictionFinset inst U) (restrictionWeight inst β U)
      (fun p => 1 - good p) ≤ ∑ H ∈ Hs, wexp (restrictionFinset inst U)
        (restrictionWeight inst β U) (ind H) := by
    refine le_trans (wexp_le_wexp_of_weight_ne_zero hprob hpt) (le_of_eq ?_)
    exact wexp_sum _ _ _ _
  have hterm : ∀ H ∈ Hs, wexp (restrictionFinset inst U) (restrictionWeight inst β U) (ind H)
      ≤ β := by
    intro H hH
    exact wexp_coordSpace_le_le h0 h1 (Finset.mem_filter.1 hH).2
  have hcard : (Hs.card : ℝ) ≤ 2 ^ r := by
    have hsub : Hs ⊆ zoom (n - 1) Wsub A := by
      rw [hHs]
      exact Finset.filter_subset _ _
    have h := le_trans (Finset.card_le_card hsub) (card_hyperplanes_le hW hcodim)
    exact_mod_cast h
  have hsum : ∑ H ∈ Hs, wexp (restrictionFinset inst U) (restrictionWeight inst β U) (ind H)
      ≤ 2 ^ r * β := by
    calc ∑ H ∈ Hs, wexp (restrictionFinset inst U) (restrictionWeight inst β U) (ind H)
        ≤ ∑ _H ∈ Hs, β := Finset.sum_le_sum hterm
      _ = (Hs.card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ r * β := mul_le_mul_of_nonneg_right hcard h0
  rw [wexp_one_sub hprob] at hmain
  linarith

end ThreeLin

end UniqueGames.DKKMS
