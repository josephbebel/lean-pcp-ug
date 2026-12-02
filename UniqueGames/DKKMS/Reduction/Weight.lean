import UniqueGames.DKKMS.Reduction.Restriction

/-!
# Weighted expectations and the β-biased restriction of Section 4.2

`wexp` is a finite weighted sum, with constant, linearity, monotonicity, union-bound and
indicator laws under `IsProbWeight`.

In the edge distribution of Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a
Proof of the 2-to-1 Games Conjecture?*, each equation of the tuple `U` is independently kept
with probability `1-β`; otherwise one of its three variables is selected uniformly.  The
single-coordinate weights (`ThreeLin.stepWeight`) are therefore `1-β` and `β/3` for each
variable, with total `(1-β) + 3·(β/3) = 1`.  Their product over the equations of `U` is the
weight `ThreeLin.restrictionWeight` on restrictions of `U`, which is again a probability weight
(`ThreeLin.sum_restrictionWeight`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-! ## Weighted expectations -/

/-- The `w`-weighted sum of `f` over `s`.  With `w` a probability weight this is an expectation. -/
def wexp {α : Type*} (s : Finset α) (w f : α → ℝ) : ℝ :=
  ∑ x ∈ s, w x * f x

/-- `w` is a probability weight on `s`: nonnegative and summing to one. -/
structure IsProbWeight {α : Type*} (s : Finset α) (w : α → ℝ) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ x ∈ s, 0 ≤ w x
  /-- Weights sum to one. -/
  total : ∑ x ∈ s, w x = 1

namespace IsProbWeight

variable {α : Type*} {s : Finset α} {w : α → ℝ}

/-- The expectation of a constant is that constant. -/
theorem wexp_const (hw : IsProbWeight s w) (c : ℝ) : wexp s w (fun _ => c) = c := by
  rw [wexp, ← Finset.sum_mul, hw.total, one_mul]

/-- Expectations are monotone. -/
theorem wexp_le_wexp (hw : IsProbWeight s w) {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    wexp s w f ≤ wexp s w g := by
  refine Finset.sum_le_sum ?_
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x hx) (hw.nonneg x hx)

/-- A pointwise lower bound is a bound on the expectation. -/
theorem le_wexp (hw : IsProbWeight s w) {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, c ≤ f x) :
    c ≤ wexp s w f := by
  have := hw.wexp_le_wexp (f := fun _ => c) (g := f) h
  rwa [hw.wexp_const] at this

/-- A pointwise upper bound is a bound on the expectation. -/
theorem wexp_le (hw : IsProbWeight s w) {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) :
    wexp s w f ≤ c := by
  have := hw.wexp_le_wexp (f := f) (g := fun _ => c) h
  rwa [hw.wexp_const] at this

theorem wexp_nonneg (hw : IsProbWeight s w) {f : α → ℝ} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ wexp s w f :=
  hw.le_wexp h

/-- **A union bound for two events.**  If each holds with probability at least `a`, `b`, their
conjunction holds with probability at least `a + b - 1`.

Stated for `wexp` because the events of the soundness lemma of Section 5.2 are measured against
the game's own edge and `Q`-distributions, not against uniform ones. -/
theorem wexp_and_ge (hw : IsProbWeight s w) (P R : α → Prop)
    [DecidablePred P] [DecidablePred R] {a b : ℝ}
    (hP : a ≤ wexp s w fun x => if P x then (1 : ℝ) else 0)
    (hR : b ≤ wexp s w fun x => if R x then (1 : ℝ) else 0) :
    a + b - 1 ≤ wexp s w fun x => if P x ∧ R x then (1 : ℝ) else 0 := by
  classical
  have hlin : wexp s w (fun x => (if P x then (1 : ℝ) else 0) + (if R x then (1 : ℝ) else 0) - 1)
      = (wexp s w fun x => if P x then (1 : ℝ) else 0)
        + (wexp s w fun x => if R x then (1 : ℝ) else 0) - 1 := by
    rw [wexp, wexp, wexp]
    rw [show ∑ x ∈ s, w x * ((if P x then (1 : ℝ) else 0) + (if R x then (1 : ℝ) else 0) - 1)
        = (∑ x ∈ s, w x * (if P x then (1 : ℝ) else 0))
          + (∑ x ∈ s, w x * (if R x then (1 : ℝ) else 0)) - ∑ x ∈ s, w x from by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring]
    rw [hw.total]
  have hmono : wexp s w (fun x => (if P x then (1 : ℝ) else 0) + (if R x then (1 : ℝ) else 0) - 1)
      ≤ wexp s w fun x => if P x ∧ R x then (1 : ℝ) else 0 := by
    refine hw.wexp_le_wexp fun x _ => ?_
    by_cases hp : P x <;> by_cases hr : R x <;> simp [hp, hr]
  rw [hlin] at hmono
  linarith

end IsProbWeight

/-- Expectations are additive in the integrand. -/
theorem wexp_add {α : Type*} (s : Finset α) (w f g : α → ℝ) :
    wexp s w (f + g) = wexp s w f + wexp s w g := by
  rw [wexp, wexp, wexp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply, mul_add]

/-! ## The `β`-biased choice at one coordinate -/

namespace ThreeLin



variable {ι E : Type*} [DecidableEq ι] [Fintype ι]

/-- The weight of a single coordinate's choice: keep the equation with mass `1-β`, or single out
one of its three variables, the mass `β` being split evenly among them. -/
def stepWeight (inst : ThreeLin ι E) (β : ℝ) (e : E) : Option ι → ℝ
  | none => 1 - β
  | some i => if i ∈ inst.vars e then β / 3 else 0

omit [Fintype ι] in
@[simp] theorem stepWeight_none (inst : ThreeLin ι E) (β : ℝ) (e : E) :
    stepWeight inst β e none = 1 - β :=
  rfl

omit [Fintype ι] in
@[simp] theorem stepWeight_some (inst : ThreeLin ι E) (β : ℝ) (e : E) (i : ι) :
    stepWeight inst β e (some i) = if i ∈ inst.vars e then β / 3 else 0 :=
  rfl

omit [Fintype ι] in
theorem stepWeight_nonneg {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (e : E)
    (o : Option ι) : 0 ≤ stepWeight inst β e o := by
  cases o with
  | none => simpa using h1
  | some i =>
      rw [stepWeight_some]
      split
      · positivity
      · exact le_rfl

/-- **The single-coordinate weight is a probability weight.**  The mass `β` for "single out a
variable" is split evenly among the equation's three variables, so `(1-β) + 3·(β/3) = 1`. -/
theorem sum_stepWeight (inst : ThreeLin ι E) (β : ℝ) (e : E) :
    ∑ o : Option ι, stepWeight inst β e o = 1 := by
  classical
  rw [Fintype.sum_option]
  have hpick : ∑ i : ι, stepWeight inst β e (some i) = β := by
    have hset : ∑ i : ι, (if i ∈ inst.vars e then β / 3 else 0)
        = ∑ _i ∈ inst.vars e, β / 3 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [show (∑ i : ι, stepWeight inst β e (some i))
        = ∑ i : ι, (if i ∈ inst.vars e then β / 3 else 0) from rfl, hset,
      Finset.sum_const, inst.card_vars e, nsmul_eq_mul]
    ring
  rw [stepWeight_none, hpick]
  ring

/-- The single-coordinate weight is an `IsProbWeight` on all of `Option ι`, for `0 ≤ β ≤ 1`. -/
theorem isProbWeight_stepWeight {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (e : E) : IsProbWeight (Finset.univ : Finset (Option ι)) (stepWeight inst β e) :=
  ⟨fun o _ => stepWeight_nonneg h0 h1 e o, sum_stepWeight inst β e⟩

/-! ## The product over the coordinates of `U`

A restriction of `U` is a choice at each of its equations, so it is a dependent function
`∀ e ∈ U, Option ι`.  Indexing by `Finset.pi` rather than by the total function space
`E → Option ι` is what keeps coordinates *outside* `U` from multiplying the total mass.
-/

variable [DecidableEq E]

/-- The restrictions of `U`, as dependent choice functions. -/
def restrictionFinset (_inst : ThreeLin ι E) (U : Finset E) : Finset (∀ e ∈ U, Option ι) :=
  U.pi fun _ => Finset.univ

@[simp] theorem mem_restrictionFinset {inst : ThreeLin ι E} {U : Finset E}
    {p : ∀ e ∈ U, Option ι} : p ∈ restrictionFinset inst U := by
  rw [restrictionFinset, Finset.mem_pi]
  intro a ha
  exact Finset.mem_univ _

/-- The `β`-weight of a restriction: the product of the independent per-coordinate choices. -/
def restrictionWeight (inst : ThreeLin ι E) (β : ℝ) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) : ℝ :=
  ∏ e ∈ U.attach, stepWeight inst β e.1 (p e.1 e.2)

omit [Fintype ι] [DecidableEq E] in
theorem restrictionWeight_nonneg {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (U : Finset E) (p : ∀ e ∈ U, Option ι) : 0 ≤ restrictionWeight inst β U p :=
  Finset.prod_nonneg fun e _ => stepWeight_nonneg h0 h1 e.1 (p e.1 e.2)

/-- **The restriction weights sum to one.**  The choices at the `k` coordinates of `U` are
independent, so the total is the product of the per-coordinate totals, each of which is `1` by
`sum_stepWeight`. -/
theorem sum_restrictionWeight (inst : ThreeLin ι E) (β : ℝ) (U : Finset E) :
    ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p = 1 := by
  classical
  have hexpand := Finset.prod_sum (s := U) (t := fun _ : E => (Finset.univ : Finset (Option ι)))
    (f := fun (e : E) (o : Option ι) => stepWeight inst β e o)
  have hone : ∏ e ∈ U, (∑ o : Option ι, stepWeight inst β e o) = 1 :=
    Finset.prod_eq_one fun e _ => sum_stepWeight inst β e
  rw [hone] at hexpand
  exact hexpand.symm

/-- For `0 ≤ β ≤ 1`, the `β`-weighting on the restrictions of `U` is a probability weight. -/
theorem isProbWeight_restrictionWeight {inst : ThreeLin ι E} {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (U : Finset E) :
    IsProbWeight (restrictionFinset inst U) (restrictionWeight inst β U) :=
  ⟨fun p _ => restrictionWeight_nonneg h0 h1 U p, sum_restrictionWeight inst β U⟩

/-! ## Reading a restriction as a total function -/

/-- A dependent choice on `U`, read as a `Restriction` that keeps every equation outside `U`. -/
def toRestriction (U : Finset E) (p : ∀ e ∈ U, Option ι) : Restriction ι E :=
  fun e => if h : e ∈ U then p e h else none

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem toRestriction_mem {U : Finset E} {p : ∀ e ∈ U, Option ι} {e : E} (he : e ∈ U) :
    toRestriction U p e = p e he := by
  rw [toRestriction, dite_eq_left he]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem toRestriction_notMem {U : Finset E} {p : ∀ e ∈ U, Option ι} {e : E}
    (he : e ∉ U) : toRestriction U p e = none := by
  rw [toRestriction, dite_eq_right he]

omit [Fintype ι] in
/-- Every dependent choice landing in an equation's own variables gives a valid restriction. -/
theorem validRestriction_toRestriction {inst : ThreeLin ι E} {U : Finset E}
    {p : ∀ e ∈ U, Option ι}
    (hp : ∀ (e : E) (he : e ∈ U) (i : ι), p e he = some i → i ∈ inst.vars e) :
    inst.ValidRestriction U (toRestriction U p) := by
  intro e he i hi
  rw [toRestriction_mem he] at hi
  exact hp e he i hi

end ThreeLin

end UniqueGames.DKKMS
