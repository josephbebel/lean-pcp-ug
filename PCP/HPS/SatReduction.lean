import PCP.HPS.Basic

/-!
# Theorem 4.2 (Håstad–Phillips–Safra): exact `QS_p` is NP-complete

This file formalizes the reduction underlying **Theorem 4.2** of

> J. Håstad, S. Phillips, S. Safra,
> *A well-characterized approximation problem*,
> Information Processing Letters.

> **Theorem 4.2.** Given an instance of `QS_p` it is NP-complete to determine
> whether it is possible to satisfy *all* equations simultaneously.

The paper proves this by reducing from Boolean satisfiability of a *straight line
program* (Boolean circuit).  We follow the gadget verbatim:

* The circuit is a straight-line program computing `φ(x)` leaving `x₀,…,x_{n-1}`
  free, using extra variables `xₙ,…,x_{m-1}`, where each instruction is either
  - an **AND** gate `xᵢ = x_j ∧ x_k` with `i > j > k`, or
  - a **NOT** gate `xᵢ = ¬ x_j` with `i > j`,
  and there is a designated output variable.

* From such a circuit over `GF[p]` we build a `QSystem p N s` whose equations are:
  - for an AND gate `xᵢ = x_j ∧ x_k`: the equation `xᵢ - x_j x_k = 0`
    (degree `2`, and `j ≠ k` so **no square**);
  - for a NOT gate `xᵢ = ¬ x_j`: the equation `xᵢ + x_j - 1 = 0`;
  - for the output: `x_out - 1 = 0`;
  - and, to force `xᵢ ∈ {0,1}` over `GF[p]` with `p > 2` *without using square
    monomials*, the paper adds auxiliary variables `zᵢ` and the two equations
    `zᵢ - xᵢ = 0` and `xᵢ (1 - zᵢ) = 0`.  Together these force `xᵢ² = xᵢ`, hence
    `xᵢ ∈ {0,1}`, while every monomial `xᵢ zᵢ` is square-free.

We lay out the `QSystem` variables as `Fin (2*m)`: index `i < m` is the circuit
variable `xᵢ`, and index `m + i` is the auxiliary variable `zᵢ`.

The main theorem `PCP.Circuit.toQSystem_fullySat_iff_satisfiable` proves *both* directions of
Theorem 4.2's gadget correctness:

* **completeness**: a satisfying Boolean input, extended to all gate values and
  with `zᵢ := xᵢ`, gives a common root of the whole system;
* **soundness**: any common root of the whole system restricts on the input
  variables to a satisfying Boolean assignment.

This file does *not* formalize the (standard) statement that Boolean
circuit-SAT is itself NP-complete, nor the polynomial-time computability of the
reduction; it formalizes the mathematical heart of Theorem 4.2, namely that the
constructed `QSystem` is fully satisfiable iff the circuit is satisfiable,
with the polynomials having exactly the special form the paper requires.
-/

namespace PCP.HPS

open scoped BigOperators
open MvPolynomial

noncomputable section

/-! ## Boolean straight-line programs (circuits) -/

/-- A single instruction of a straight-line program defining variable `xᵢ`,
where `i` is the (implicit) position of the gate in the program and the gate
refers only to earlier variables.

* `andGate j k` defines `xᵢ = x_j ∧ x_k`;
* `notGate j` defines `xᵢ = ¬ x_j`.

We do *not* bake the inequalities `i > j > k` into the type; instead a
`Circuit` carries proofs that every gate refers only to strictly earlier
variables (which in particular guarantees `j ≠ k` for AND gates). -/
inductive _root_.PCP.Gate (m : ℕ) where
  | andGate (j k : Fin m) : Gate m
  | notGate (j : Fin m) : Gate m
deriving DecidableEq

section

/-- The largest variable index referenced by a gate, as a natural number.
Used to express the "refers only to earlier variables" wellformedness. -/
def _root_.PCP.Gate.maxRef {m : ℕ} : Gate m → ℕ
  | PCP.Gate.andGate j k => max (j : ℕ) (k : ℕ)
  | PCP.Gate.notGate j => (j : ℕ)
open PCP.Gate

/-- The set of variables referenced by a gate are all `≤ maxRef`. -/
theorem _root_.PCP.Gate.ref_le_maxRef {m : ℕ} :
    ∀ (g : Gate m),
      (∀ j k, g = andGate j k → (j : ℕ) ≤ g.maxRef ∧ (k : ℕ) ≤ g.maxRef) ∧
      (∀ j, g = notGate j → (j : ℕ) ≤ g.maxRef)
  | andGate j k => by
      refine ⟨?_, ?_⟩
      · rintro a b h; cases h; simp [maxRef]
      · rintro a h; cases h
  | notGate j => by
      refine ⟨?_, ?_⟩
      · rintro a b h; cases h
      · rintro a h; cases h; simp [maxRef]

/-- Boolean evaluation of a gate, given the values of all earlier variables.
`vals` provides the value of every program variable; only earlier ones matter
for a wellformed program. -/
def _root_.PCP.Gate.eval {m : ℕ} (g : Gate m) (vals : Fin m → Bool) : Bool :=
  match g with
  | andGate j k => vals j && vals k
  | notGate j => !(vals j)

/-- Evaluation of a gate using a *partial* value function `rec` that is only
defined on references known to be `< bound`.  This is the form used by the
straight-line program's wellfounded recursion: `rec r hr` produces the value of
variable `r` given a proof `hr : (r : ℕ) < bound`.  We require `g.maxRef < bound`
so that every reference of `g` is `< bound`. -/
def _root_.PCP.Gate.evalRec {m : ℕ} (g : Gate m) (bound : ℕ) (hb : g.maxRef < bound)
    (rec : (r : Fin m) → (r : ℕ) < bound → Bool) : Bool :=
  match g, hb with
  | andGate j k, hb =>
      have hj : (j : ℕ) < bound := lt_of_le_of_lt (le_max_left _ _) hb
      have hk : (k : ℕ) < bound := lt_of_le_of_lt (le_max_right _ _) hb
      rec j hj && rec k hk
  | notGate j, hb =>
      have hj : (j : ℕ) < bound := hb
      !(rec j hj)

/-- `evalRec` agrees with `eval` whenever `rec` is the restriction of a total
value function `vals`. -/
theorem _root_.PCP.Gate.evalRec_eq_eval {m : ℕ} (g : Gate m) (bound : ℕ) (hb : g.maxRef < bound)
    (vals : Fin m → Bool) (rec : (r : Fin m) → (r : ℕ) < bound → Bool)
    (hrec : ∀ r hr, rec r hr = vals r) :
    g.evalRec bound hb rec = g.eval vals := by
  cases g with
  | andGate j k => simp [evalRec, PCP.Gate.eval, hrec]
  | notGate j => simp only [evalRec, PCP.Gate.eval]; rw [hrec j hb]

end

/-- A Boolean straight-line program (circuit) on `n` free input variables.

* `nInputs` (`= n`) input variables come first;
* `gates` is the list of instructions; the gate at list position `t` *defines*
  the program variable with index `n + t`, so the total number of program
  variables is `m = n + gates.length`;
* `wf` records that every gate refers only to strictly-earlier variables
  (gate `t` defining variable `n + t` may only reference indices `< n + t`);
* `output` is the index of the designated output variable. -/
structure _root_.PCP.Circuit (n : ℕ) where
  /-- Number of program variables (inputs plus gates). -/
  numVars : ℕ
  /-- `n ≤ numVars`: the inputs occupy the first `n` indices. -/
  inputs_le : n ≤ numVars
  /-- For each gate index `t : Fin (numVars - n)`, the gate defining variable
  `n + t`. -/
  gate : Fin (numVars - n) → Gate numVars
  /-- Wellformedness: gate `t` (defining variable `n + t`) only references
  variables with index `< n + t`. -/
  wf : ∀ t : Fin (numVars - n), (gate t).maxRef < n + (t : ℕ)
  /-- The two operands of an AND gate are distinct.  This is automatic in the
  paper's straight-line program, where each AND instruction has the form
  `xᵢ = x_j ∧ x_k` with `i > j > k` (so in particular `j ≠ k`).  It is exactly
  what guarantees the gadget polynomial `X_i - X_j X_k` has **no square
  monomial** `x_j²`. -/
  andDistinct : ∀ (t : Fin (numVars - n)) (j k : Fin numVars),
    gate t = Gate.andGate j k → j ≠ k
  /-- The designated output variable index. -/
  output : Fin numVars

section

variable {n : ℕ}

/-- One step of the straight-line-program recursion at index `v`, given a
recursor `ih` producing the value of every strictly-earlier index.

* if `v < n`, return the input value `inp ⟨v, _⟩`;
* otherwise `v` is a gate variable `n + (v - n)`; run the gate via
  `Gate.evalRec`, querying `ih` only on strictly-earlier references. -/
def _root_.PCP.Circuit.valueStep (C : Circuit n) (inp : Fin n → Bool) (v : ℕ)
    (ih : ∀ m, m < v → m < C.numVars → Bool) : v < C.numVars → Bool :=
  fun hv => by
    by_cases hlt : v < n
    · exact inp ⟨v, hlt⟩
    · simp only [not_lt] at hlt
      have ht : v - n < C.numVars - n := by omega
      have hvn : n + (v - n) = v := by omega
      have hmax : (C.gate ⟨v - n, ht⟩).maxRef < v := by
        have := C.wf ⟨v - n, ht⟩
        simpa [hvn] using this
      exact (C.gate ⟨v - n, ht⟩).evalRec v hmax
        (fun r hr => ih r hr (lt_trans hr hv))
open PCP.Circuit

/-- The value of program variable `i` under a Boolean input assignment `inp`,
computed by running the straight-line program.  Defined by strong recursion on
the variable index via `valueStep`. -/
def _root_.PCP.Circuit.valueN (C : Circuit n) (inp : Fin n → Bool) : ∀ v : ℕ, v < C.numVars → Bool :=
  fun v => Nat.strongRec (motive := fun v => v < C.numVars → Bool)
    (fun w ih => C.valueStep inp w (fun m hm => ih m hm)) v

/-- The value of program variable `i : Fin C.numVars`. -/
def _root_.PCP.Circuit.value (C : Circuit n) (inp : Fin n → Bool) (i : Fin C.numVars) : Bool :=
  C.valueN inp i i.2

/-- The defining recursion equation for `valueN`. -/
theorem _root_.PCP.Circuit.valueN_eq (C : Circuit n) (inp : Fin n → Bool) (v : ℕ) (hv : v < C.numVars) :
    C.valueN inp v hv =
      C.valueStep inp v (fun m _ => C.valueN inp m) hv := by
  unfold valueN
  rw [Nat.strongRec_eq]

/-- Unfolding of `value` on an **input** variable `i < n`. -/
theorem _root_.PCP.Circuit.value_input (C : Circuit n) (inp : Fin n → Bool) (i : Fin C.numVars)
    (hi : (i : ℕ) < n) :
    C.value inp i = inp ⟨i, hi⟩ := by
  unfold value
  rw [valueN_eq]
  unfold valueStep
  simp only [hi, dite_eq_left]

/-- Unfolding of `value` on a **gate** variable `i = n + t`: the value is the
gate `C.gate t` applied (via `Gate.eval`) to the values of all variables. -/
theorem _root_.PCP.Circuit.value_gate (C : Circuit n) (inp : Fin n → Bool) (t : Fin (C.numVars - n))
    (i : Fin C.numVars) (hi : (i : ℕ) = n + (t : ℕ)) :
    C.value inp i = (C.gate t).eval (C.value inp) := by
  unfold value
  rw [valueN_eq]
  unfold valueStep
  have hlt : ¬ (i : ℕ) < n := by omega
  simp only [hlt, dite_eq_right, not_false_iff]
  -- the gate index `i - n` equals `t`
  have ht : (i : ℕ) - n = (t : ℕ) := by omega
  -- generalize the bound proof of `evalRec`, so that the gate term can be rewritten
  generalize hmax : (_ : (C.gate ⟨(i : ℕ) - n, by omega⟩).maxRef < (i : ℕ)) = hb
  -- Step 1: `evalRec` with the recursor equals `eval` of the total value function.
  rw [Gate.evalRec_eq_eval (vals := C.value inp) (rec := fun r _ => C.valueN inp r r.2)
        (hrec := fun r _ => rfl)]
  -- Step 2: rewrite the gate index `⟨i - n, _⟩` to `t`.
  have hgi : (⟨(i : ℕ) - n, by omega⟩ : Fin (C.numVars - n)) = t := Fin.ext ht
  rw [show C.gate ⟨(i : ℕ) - n, by omega⟩ = C.gate t from congrArg _ hgi]
  rfl

/-- A Boolean input `inp` satisfies the circuit when the output variable
evaluates to `true`. -/
def _root_.PCP.Circuit.satByInput (C : Circuit n) (inp : Fin n → Bool) : Prop :=
  C.value inp C.output = true

/-- The circuit is satisfiable when some Boolean input makes the output true. -/
def _root_.PCP.Circuit.Satisfiable (C : Circuit n) : Prop :=
  ∃ inp : Fin n → Bool, C.satByInput inp

end

/-! ## Degree facts for the gadget polynomials

We collect the structural facts (`totalDegree ≤ 2`, `degreeOf i ≤ 1`,
`totalDegree ≥ 1`) needed to package each gadget polynomial as a `QuadEq`.
Throughout, `p` is prime so that `ZMod p` is a nontrivial commutative ring (in
fact a field), which the `degreeOf`/`totalDegree` lemmas require. -/

section Degrees

variable {p N : ℕ} [hp : Fact p.Prime]

instance : Nontrivial (ZMod p) := by
  have : Fact (1 < p) := ⟨hp.1.one_lt⟩
  infer_instance

/-- The AND-gate polynomial `X i - X j * X k` (for `xᵢ = x_j ∧ x_k`)
has total degree at most `2`. -/
theorem totalDegree_and_le (i j k : Fin N) :
    (X i - X j * X k : MvPolynomial (Fin N) (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le
  · exact (totalDegree_X i).le.trans (by norm_num)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]

/-- Each variable occurs to degree `≤ 1` in `X i - X j * X k`, provided
`j ≠ k` (no square monomial `x_j²`). -/
theorem degreeOf_and_le (i j k : Fin N) (hjk : j ≠ k) (v : Fin N) :
    (X i - X j * X k : MvPolynomial (Fin N) (ZMod p)).degreeOf v ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_sub_le v _ _).trans ?_
  apply max_le
  · -- degreeOf v (X i) ≤ 1
    by_cases h : v = i
    · subst h; simp
    · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num
  · -- degreeOf v (X j * X k) ≤ 1 since j ≠ k
    refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
    by_cases hj : v = j
    · subst hj
      rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne hjk]
    · rw [MvPolynomial.degreeOf_X_of_ne hj]
      by_cases hk : v = k
      · subst hk; simp
      · rw [MvPolynomial.degreeOf_X_of_ne hk]; norm_num

/-- `X i - X j * X k` is nonconstant, provided `i ≠ j` and `i ≠ k`
(so the variable `i` survives with degree exactly `1`). -/
theorem one_le_totalDegree_and (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) :
    1 ≤ (X i - X j * X k : MvPolynomial (Fin N) (ZMod p)).totalDegree := by
  classical
  have hdeg : (X i - X j * X k : MvPolynomial (Fin N) (ZMod p)).degreeOf i = 1 := by
    have hmul : (X j * X k : MvPolynomial (Fin N) (ZMod p)).degreeOf i = 0 := by
      refine Nat.le_zero.mp ((MvPolynomial.degreeOf_mul_le i _ _).trans ?_)
      rw [MvPolynomial.degreeOf_X_of_ne hij,
          MvPolynomial.degreeOf_X_of_ne hik]
    -- X i - X j X k = X i + (-(X j X k)); the degreeOf i of the second is 0 < 1
    rw [sub_eq_add_neg]
    rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt]
    · simp
    · rw [MvPolynomial.degreeOf_neg, hmul, MvPolynomial.degreeOf_X_self]; norm_num
  calc 1 = (X i - X j * X k : MvPolynomial (Fin N) (ZMod p)).degreeOf i := hdeg.symm
    _ ≤ _ := MvPolynomial.degreeOf_le_totalDegree _ i

/-! ### The linear binomial `X i + X j - 1` (NOT gate) -/

theorem totalDegree_not_le (i j : Fin N) :
    (X i + X j - 1 : MvPolynomial (Fin N) (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le
  · refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]; norm_num
  · rw [totalDegree_one]; norm_num

theorem degreeOf_not_le (i j : Fin N) (v : Fin N) :
    (X i + X j - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf v ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_sub_le v _ _).trans ?_
  apply max_le
  · refine (MvPolynomial.degreeOf_add_le v _ _).trans ?_
    apply max_le
    · by_cases h : v = i
      · subst h; simp
      · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num
    · by_cases h : v = j
      · subst h; simp
      · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num
  · rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; norm_num

theorem one_le_totalDegree_not (i j : Fin N) (hij : i ≠ j) :
    1 ≤ (X i + X j - 1 : MvPolynomial (Fin N) (ZMod p)).totalDegree := by
  classical
  have hdeg : (X i + X j - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf i = 1 := by
    rw [sub_eq_add_neg]
    -- degreeOf i (X i + X j) = 1, degreeOf i (-1) = 0 < 1
    rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := i)]
    · -- degreeOf i (X i + X j) = 1
      rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := i)]
      · simp
      · rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne hij]; norm_num
    · -- degreeOf i (-1) < degreeOf i (X i + X j)
      rw [MvPolynomial.degreeOf_neg, ← MvPolynomial.C_1, MvPolynomial.degreeOf_C]
      rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := i)]
      · rw [MvPolynomial.degreeOf_X_self]; norm_num
      · rw [MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_X_of_ne hij]; norm_num
  calc 1 = (X i + X j - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf i := hdeg.symm
    _ ≤ _ := MvPolynomial.degreeOf_le_totalDegree _ i

/-! ### The linear binomial `X out - 1` (output) -/

theorem totalDegree_out_le (o : Fin N) :
    (X o - 1 : MvPolynomial (Fin N) (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le
  · exact (totalDegree_X o).le.trans (by norm_num)
  · rw [totalDegree_one]; norm_num

theorem degreeOf_out_le (o : Fin N) (v : Fin N) :
    (X o - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf v ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_sub_le v _ _).trans ?_
  apply max_le
  · by_cases h : v = o
    · subst h; simp
    · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num
  · rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; norm_num

theorem one_le_totalDegree_out (o : Fin N) :
    1 ≤ (X o - 1 : MvPolynomial (Fin N) (ZMod p)).totalDegree := by
  classical
  have hdeg : (X o - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf o = 1 := by
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := o)]
    · simp
    · rw [MvPolynomial.degreeOf_neg, ← MvPolynomial.C_1, MvPolynomial.degreeOf_C,
          MvPolynomial.degreeOf_X_self]; norm_num
  calc 1 = (X o - 1 : MvPolynomial (Fin N) (ZMod p)).degreeOf o := hdeg.symm
    _ ≤ _ := MvPolynomial.degreeOf_le_totalDegree _ o

/-! ### The linear binomial `X u - X v` (constraint `zᵢ = xᵢ`) -/

theorem totalDegree_sub_X_le (u v : Fin N) :
    (X u - X v : MvPolynomial (Fin N) (ZMod p)).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le <;> exact (totalDegree_X _).le.trans (by norm_num)

theorem degreeOf_sub_X_le (u v : Fin N) (w : Fin N) :
    (X u - X v : MvPolynomial (Fin N) (ZMod p)).degreeOf w ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_sub_le w _ _).trans ?_
  apply max_le
  · by_cases h : w = u
    · subst h; simp
    · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num
  · by_cases h : w = v
    · subst h; simp
    · rw [MvPolynomial.degreeOf_X_of_ne h]; norm_num

theorem one_le_totalDegree_sub_X (u v : Fin N) (huv : u ≠ v) :
    1 ≤ (X u - X v : MvPolynomial (Fin N) (ZMod p)).totalDegree := by
  classical
  have hdeg : (X u - X v : MvPolynomial (Fin N) (ZMod p)).degreeOf u = 1 := by
    rw [sub_eq_add_neg, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := u)]
    · simp
    · rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X_self,
          MvPolynomial.degreeOf_X_of_ne huv]; norm_num
  calc 1 = (X u - X v : MvPolynomial (Fin N) (ZMod p)).degreeOf u := hdeg.symm
    _ ≤ _ := MvPolynomial.degreeOf_le_totalDegree _ u

/-! ### The quadratic `X v - X v * X u` (constraint `xᵢ(1 - zᵢ) = 0`) -/

theorem totalDegree_zeroOne_le (v u : Fin N) :
    (X v - X v * X u : MvPolynomial (Fin N) (ZMod p)).totalDegree ≤ 2 :=
  totalDegree_and_le v v u

theorem degreeOf_zeroOne_le (v u : Fin N) (huv : v ≠ u) (w : Fin N) :
    (X v - X v * X u : MvPolynomial (Fin N) (ZMod p)).degreeOf w ≤ 1 :=
  degreeOf_and_le v v u huv w

theorem one_le_totalDegree_zeroOne (v u : Fin N) (huv : v ≠ u) :
    1 ≤ (X v - X v * X u : MvPolynomial (Fin N) (ZMod p)).totalDegree := by
  classical
  -- degreeOf u of `X v - X v X u` is 1
  have hdeg : (X v - X v * X u : MvPolynomial (Fin N) (ZMod p)).degreeOf u = 1 := by
    have hXv : (X v : MvPolynomial (Fin N) (ZMod p)).degreeOf u = 0 :=
      MvPolynomial.degreeOf_X_of_ne (Ne.symm huv)
    have hprod : (X v * X u : MvPolynomial (Fin N) (ZMod p)).degreeOf u = 1 := by
      rw [(MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff u (X v)).mpr
            (MvPolynomial.X_ne_zero v), hXv]
    rw [sub_eq_add_neg, add_comm, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (i := u)]
    · rw [MvPolynomial.degreeOf_neg, hprod]
    · rw [MvPolynomial.degreeOf_neg, hprod, hXv]; norm_num
  calc 1 = (X v - X v * X u : MvPolynomial (Fin N) (ZMod p)).degreeOf u := hdeg.symm
    _ ≤ _ := MvPolynomial.degreeOf_le_totalDegree _ u

end Degrees

/-! ## The reduction: from a circuit to a `QSystem`

We lay out the `QSystem` over `Fin (2 * C.numVars)` variables.  Writing
`m = C.numVars`, variable `i` (for `i < m`) is the circuit variable `xᵢ`, and
variable `m + i` is the auxiliary variable `zᵢ`.  We provide coercions and the
gadget equation for each kind of index. -/

section
open PCP.Circuit

variable {n : ℕ} (C : Circuit n)

/-- The number of program variables, abbreviated `m`. -/
abbrev _root_.PCP.Circuit.m : ℕ := C.numVars

/-- The variable index of circuit variable `xᵢ` in the `QSystem` (just `i`). -/
def _root_.PCP.Circuit.xVar (i : Fin C.m) : Fin (2 * C.m) :=
  ⟨(i : ℕ), by have := i.2; omega⟩

/-- The variable index of the auxiliary variable `zᵢ` in the `QSystem`. -/
def _root_.PCP.Circuit.zVar (i : Fin C.m) : Fin (2 * C.m) :=
  ⟨C.m + (i : ℕ), by have := i.2; omega⟩

theorem _root_.PCP.Circuit.xVar_ne_zVar (i j : Fin C.m) : C.xVar i ≠ C.zVar j := by
  intro h
  have : (i : ℕ) = C.m + (j : ℕ) := congrArg (·.val) h
  have := i.2; omega

theorem _root_.PCP.Circuit.xVar_injective : Function.Injective C.xVar := by
  intro a b h
  have : (a : ℕ) = (b : ℕ) := congrArg (·.val) h
  exact Fin.ext this

theorem _root_.PCP.Circuit.zVar_injective : Function.Injective C.zVar := by
  intro a b h
  have : C.m + (a : ℕ) = C.m + (b : ℕ) := congrArg (·.val) h
  exact Fin.ext (by omega)

/-- The circuit variable (in `Fin C.m`) *defined* by gate `t`, namely `x_{n+t}`. -/
def _root_.PCP.Circuit.gateOut (t : Fin (C.numVars - n)) : Fin C.m :=
  ⟨n + (t : ℕ), by show n + (t : ℕ) < C.numVars; have := t.2; omega⟩

/-- Any reference of gate `t` is strictly less than the index it defines. -/
theorem _root_.PCP.Circuit.gate_ref_lt_out (t : Fin (C.numVars - n)) :
    (C.gate t).maxRef < (C.gateOut t : ℕ) := by
  have := C.wf t
  simpa [gateOut] using this

end

/-! ### The gadget equations -/

section

variable {p n : ℕ} [Fact p.Prime] (C : Circuit n)

/-- The gadget equation for an AND gate `out = x_j ∧ x_k`:
`X_out - X_j X_k = 0`. -/
def _root_.PCP.Circuit.andEq (out j k : Fin C.m) (hjk : j ≠ k) (hoj : out ≠ j) (hok : out ≠ k) :
    QuadEq p (2 * C.m) where
  poly := X (C.xVar out) - X (C.xVar j) * X (C.xVar k)
  deg_le := totalDegree_and_le _ _ _
  noSquares := degreeOf_and_le _ _ _ (fun h => hjk (C.xVar_injective h))
  nonconstant := one_le_totalDegree_and _ _ _ (fun h => hoj (C.xVar_injective h))
    (fun h => hok (C.xVar_injective h))

/-- The gadget equation for a NOT gate `out = ¬ x_j`: `X_out + X_j - 1 = 0`. -/
def _root_.PCP.Circuit.notEq (out j : Fin C.m) (hoj : out ≠ j) : QuadEq p (2 * C.m) where
  poly := X (C.xVar out) + X (C.xVar j) - 1
  deg_le := totalDegree_not_le _ _
  noSquares := degreeOf_not_le _ _
  nonconstant := one_le_totalDegree_not _ _ (fun h => hoj (C.xVar_injective h))

/-- The output equation `X_output - 1 = 0`. -/
def _root_.PCP.Circuit.outputEq : QuadEq p (2 * C.m) where
  poly := X (C.xVar ⟨(C.output : ℕ), C.output.2⟩) - 1
  deg_le := totalDegree_out_le _
  noSquares := degreeOf_out_le _
  nonconstant := one_le_totalDegree_out _

/-- The constraint `zᵢ = xᵢ`, i.e. `X_{zᵢ} - X_{xᵢ} = 0`. -/
def _root_.PCP.Circuit.zEq (i : Fin C.m) : QuadEq p (2 * C.m) where
  poly := X (C.zVar i) - X (C.xVar i)
  deg_le := totalDegree_sub_X_le _ _
  noSquares := degreeOf_sub_X_le _ _
  nonconstant := one_le_totalDegree_sub_X _ _ (fun h => C.xVar_ne_zVar i i h.symm)

/-- The constraint `xᵢ(1 - zᵢ) = 0`, written squarelessly as
`X_{xᵢ} - X_{xᵢ} X_{zᵢ} = 0`. -/
def _root_.PCP.Circuit.oneEq (i : Fin C.m) : QuadEq p (2 * C.m) where
  poly := X (C.xVar i) - X (C.xVar i) * X (C.zVar i)
  deg_le := totalDegree_zeroOne_le _ _
  noSquares := degreeOf_zeroOne_le _ _ (C.xVar_ne_zVar i i)
  nonconstant := one_le_totalDegree_zeroOne _ _ (C.xVar_ne_zVar i i)

/-- A gate operand `r` (with `(r : ℕ) ≤ (C.gate t).maxRef`) is distinct from the
gate's output variable, because `maxRef < gateOut`. -/
theorem _root_.PCP.Circuit.gateOut_ne_ref (t : Fin (C.numVars - n)) (r : Fin C.numVars)
    (hr : (r : ℕ) ≤ (C.gate t).maxRef) : C.gateOut t ≠ r := by
  intro h
  have hlt := C.gate_ref_lt_out t
  have : (C.gateOut t : ℕ) = (r : ℕ) := congrArg (·.val) h
  omega

/-- The gadget equation for a gate `g` defining the output variable `out`, given
the wellformedness facts (operands earlier than `out`, AND-operands distinct).
This matches *non-dependently* on `g` so that it reduces cleanly once `g` is a
literal constructor. -/
def _root_.PCP.Circuit.gateEqOfGate (out : Fin C.m) (g : Gate C.numVars)
    (hwf : g.maxRef < (out : ℕ))
    (hd : ∀ j k, g = Gate.andGate j k → j ≠ k) : QuadEq p (2 * C.m) :=
  match g, hwf, hd with
  | Gate.andGate j k, hwf, hd =>
      C.andEq out j k (hd j k rfl)
        (by intro h; have : (out : ℕ) = (j : ℕ) := congrArg (·.val) h
            have : (j : ℕ) ≤ max (j : ℕ) (k : ℕ) := le_max_left _ _
            simp only [Gate.maxRef] at hwf; omega)
        (by intro h; have : (out : ℕ) = (k : ℕ) := congrArg (·.val) h
            have : (k : ℕ) ≤ max (j : ℕ) (k : ℕ) := le_max_right _ _
            simp only [Gate.maxRef] at hwf; omega)
  | Gate.notGate j, hwf, _ =>
      C.notEq out j
        (by intro h; have : (out : ℕ) = (j : ℕ) := congrArg (·.val) h
            simp only [Gate.maxRef] at hwf; omega)

/-- The gadget equation associated with gate `t`. -/
def _root_.PCP.Circuit.gateEq (t : Fin (C.numVars - n)) : QuadEq p (2 * C.m) :=
  C.gateEqOfGate (C.gateOut t) (C.gate t) (C.gate_ref_lt_out t)
    (fun j k hjk => C.andDistinct t j k hjk)

/-- For an AND gate `g = andGate j k`, the polynomial of `gateEqOfGate out g` is
`X_out - X_j X_k`, whatever the wellformedness proofs. -/
theorem _root_.PCP.Circuit.gateEqOfGate_poly_eq_andGate (out : Fin C.m) (g : Gate C.numVars)
    (j k : Fin C.numVars) (hg : g = Gate.andGate j k)
    (hwf : g.maxRef < (out : ℕ)) (hd) :
    (C.gateEqOfGate (p := p) out g hwf hd).poly
      = X (C.xVar out) - X (C.xVar j) * X (C.xVar k) := by
  subst hg
  rfl

theorem _root_.PCP.Circuit.gateEqOfGate_poly_eq_notGate (out : Fin C.m) (g : Gate C.numVars)
    (j : Fin C.numVars) (hg : g = Gate.notGate j)
    (hwf : g.maxRef < (out : ℕ)) (hd) :
    (C.gateEqOfGate (p := p) out g hwf hd).poly
      = X (C.xVar out) + X (C.xVar j) - 1 := by
  subst hg
  rfl

theorem _root_.PCP.Circuit.gateEq_poly_andGate (t : Fin (C.numVars - n)) (j k : Fin C.numVars)
    (hgt : C.gate t = Gate.andGate j k) :
    (C.gateEq (p := p) t).poly
      = X (C.xVar (C.gateOut t)) - X (C.xVar j) * X (C.xVar k) :=
  C.gateEqOfGate_poly_eq_andGate (C.gateOut t) (C.gate t) j k hgt _ _

/-- The polynomial of `gateEq t` for a NOT gate. -/
theorem _root_.PCP.Circuit.gateEq_poly_notGate (t : Fin (C.numVars - n)) (j : Fin C.numVars)
    (hgt : C.gate t = Gate.notGate j) :
    (C.gateEq (p := p) t).poly
      = X (C.xVar (C.gateOut t)) + X (C.xVar j) - 1 :=
  C.gateEqOfGate_poly_eq_notGate (C.gateOut t) (C.gate t) j hgt _ _

end

/-! ### Assembling the `QSystem`

The equations are indexed by `GadgetIndex C`, a finite type comprising:
* one `gate t` equation per gate;
* the single `output` equation;
* a `zeq i` and a `oneeq i` constraint per circuit variable. -/

/-- Index type for the gadget equations of a circuit `C`. -/
inductive GadgetIndex {n : ℕ} (C : Circuit n) where
  | gate (t : Fin (C.numVars - n)) : GadgetIndex C
  | output : GadgetIndex C
  | zeq (i : Fin C.m) : GadgetIndex C
  | oneeq (i : Fin C.m) : GadgetIndex C
  deriving DecidableEq, Fintype

section
open PCP.Circuit

variable {p n : ℕ} [Fact p.Prime] (C : Circuit n)

/-- The `QuadEq` associated with each gadget index. -/
def _root_.PCP.Circuit.gadgetEq : GadgetIndex C → QuadEq p (2 * C.m)
  | .gate t => C.gateEq t
  | .output => C.outputEq
  | .zeq i => C.zEq i
  | .oneeq i => C.oneEq i

/-- The number of gadget equations. -/
def _root_.PCP.Circuit.numEqs : ℕ := Fintype.card (GadgetIndex C)

/-- The explicit ordering of the gadget equations: the gate equations, then the output equation,
then the `m` equations `zᵢ = xᵢ`, then the `m` equations `xᵢ(1 - zᵢ) = 0`. -/
def _root_.PCP.Circuit.gadgetIndexFormulaEquiv : GadgetIndex C ≃ Fin (C.numVars - n + 1 + 2 * C.m) where
  toFun := fun idx => match idx with
    | .gate t => ⟨t.val, by have := t.isLt; omega⟩
    | .output => ⟨C.numVars - n, by omega⟩
    | .zeq i => ⟨C.numVars - n + 1 + i.val, by have := i.isLt; omega⟩
    | .oneeq i => ⟨C.numVars - n + 1 + C.m + i.val, by have := i.isLt; omega⟩
  invFun := fun r =>
    if hgate : r.val < C.numVars - n then .gate ⟨r.val, hgate⟩
    else if hout : r.val = C.numVars - n then .output
    else if hzeq : r.val < C.numVars - n + 1 + C.m then
      .zeq ⟨r.val - (C.numVars - n + 1), by omega⟩
    else .oneeq ⟨r.val - (C.numVars - n + 1 + C.m), by omega⟩
  left_inv := by
    intro idx
    cases idx with
    | gate t => simp
    | output => simp
    | zeq i =>
      have hi := i.isLt
      simp only
      split_ifs <;> try omega
      congr 1
      apply Fin.ext
      simp
    | oneeq i =>
      have hi := i.isLt
      simp only
      split_ifs <;> try omega
      congr 1
      apply Fin.ext
      simp
  right_inv := by
    intro r
    have hr := r.isLt
    simp only
    split_ifs <;> apply Fin.ext <;> simp only <;> omega

/-- The system has `(numVars - n) + 1 + 2m` equations: one per gate, the output equation, and two
per circuit variable (`m = numVars`). -/
theorem _root_.PCP.Circuit.numEqs_eq : C.numEqs = C.numVars - n + 1 + 2 * C.m := by
  exact (Fintype.card_congr C.gadgetIndexFormulaEquiv).trans (Fintype.card_fin _)

/-- The ordering `gadgetIndexFormulaEquiv` of the gadget equations, as a bijection onto
`Fin C.numEqs`. -/
def _root_.PCP.Circuit.gadgetIndexEquiv : GadgetIndex C ≃ Fin C.numEqs :=
  C.gadgetIndexFormulaEquiv.trans (finCongr C.numEqs_eq.symm)

@[simp] theorem _root_.PCP.Circuit.gadgetIndexEquiv_gate_val (t : Fin (C.numVars - n)) :
    (C.gadgetIndexEquiv (.gate t)).val = t.val := rfl

@[simp] theorem _root_.PCP.Circuit.gadgetIndexEquiv_output_val :
    (C.gadgetIndexEquiv .output).val = C.numVars - n := rfl

@[simp] theorem _root_.PCP.Circuit.gadgetIndexEquiv_zeq_val (i : Fin C.m) :
    (C.gadgetIndexEquiv (.zeq i)).val = C.numVars - n + 1 + i.val := rfl

@[simp] theorem _root_.PCP.Circuit.gadgetIndexEquiv_oneeq_val (i : Fin C.m) :
    (C.gadgetIndexEquiv (.oneeq i)).val = C.numVars - n + 1 + C.m + i.val := rfl

/-- The reduction: the `QSystem` produced from circuit `C`, with its equations in the order
given by `gadgetIndexEquiv` (gates, output, the `zᵢ = xᵢ` equations, the Booleanity equations). -/
def _root_.PCP.Circuit.toQSystem : QSystem p (2 * C.m) (C.numEqs) where
  eqs := fun i => C.gadgetEq (C.gadgetIndexEquiv.symm i)

/-- An assignment satisfies *all* gadget equations.  This is the index-free
form of `fullySat` for the produced system. -/
def _root_.PCP.Circuit.gadgetFullySat (a : Fin (2 * C.m) → ZMod p) : Prop :=
  ∀ idx : GadgetIndex C, (C.gadgetEq (p := p) idx).sat a

/-- `fullySat` of the produced `QSystem` is exactly `gadgetFullySat`. -/
theorem _root_.PCP.Circuit.toQSystem_fullySat_iff (a : Fin (2 * C.m) → ZMod p) :
    (C.toQSystem (p := p)).fullySat a ↔ C.gadgetFullySat (p := p) a := by
  unfold QSystem.fullySat toQSystem gadgetFullySat
  constructor
  · intro h idx
    have hrow := h (C.gadgetIndexEquiv idx)
    simp at hrow
    exact hrow
  · intro h i
    exact h _

end

/-! ## Boolean ↔ `GF[p]` dictionary -/

/-- The field element representing a Boolean value: `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

@[simp] theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl
@[simp] theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

/-- `boolToZMod` of an AND is the product. -/
theorem boolToZMod_and (p : ℕ) (b c : Bool) :
    boolToZMod p (b && c) = boolToZMod p b * boolToZMod p c := by
  cases b <;> cases c <;> simp [boolToZMod]

/-- `boolToZMod` of a NOT: `boolToZMod (!b) + boolToZMod b = 1`. -/
theorem boolToZMod_not_add (p : ℕ) (b : Bool) :
    boolToZMod p (!b) + boolToZMod p b = 1 := by
  cases b <;> simp [boolToZMod]

/-- `boolToZMod` is idempotent under squaring: `x² = x`, equivalently `x - x*x = 0`. -/
theorem boolToZMod_sq (p : ℕ) (b : Bool) :
    boolToZMod p b - boolToZMod p b * boolToZMod p b = 0 := by
  cases b <;> simp [boolToZMod]

/-- A field element of `ZMod p` (`p` prime) satisfying `x - x*x = 0` is `0` or `1`. -/
theorem zmod_zeroOne_of_sq_eq {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (h : x - x * x = 0) : x = 0 ∨ x = 1 := by
  have h' : x * (x - 1) = 0 := by ring_nf; linear_combination -h
  rcases mul_eq_zero.mp h' with hx | hx
  · exact Or.inl hx
  · exact Or.inr (by linear_combination hx)

section
open PCP.Circuit

variable {p n : ℕ} [Fact p.Prime] (C : Circuit n)

/-- The `QSystem` assignment induced by a Boolean valuation `vals` of the circuit
variables: both `xᵢ` and `zᵢ` are set to `boolToZMod (vals i)`. -/
def _root_.PCP.Circuit.assignOfVals (vals : Fin C.m → Bool) : Fin (2 * C.m) → ZMod p :=
  fun v =>
    if h : (v : ℕ) < C.m then boolToZMod p (vals ⟨(v : ℕ), h⟩)
    else boolToZMod p (vals ⟨(v : ℕ) - C.m, by have := v.2; omega⟩)

omit [Fact p.Prime] in
theorem _root_.PCP.Circuit.assignOfVals_xVar (vals : Fin C.m → Bool) (i : Fin C.m) :
    C.assignOfVals (p := p) vals (C.xVar i) = boolToZMod p (vals i) := by
  unfold assignOfVals xVar
  have hi : (i : ℕ) < C.m := i.2
  simp only [hi, dite_eq_left]

omit [Fact p.Prime] in
theorem _root_.PCP.Circuit.assignOfVals_zVar (vals : Fin C.m → Bool) (i : Fin C.m) :
    C.assignOfVals (p := p) vals (C.zVar i) = boolToZMod p (vals i) := by
  unfold assignOfVals zVar
  have hi : ¬ (C.m + (i : ℕ)) < C.m := by have := i.2; omega
  simp only [hi, dite_eq_right, not_false_iff]
  have : (⟨C.m + (i : ℕ) - C.m, by have := i.2; omega⟩ : Fin C.m) = i := by
    apply Fin.ext; show C.m + (i : ℕ) - C.m = (i : ℕ); omega
  rw [this]

/-! ### Evaluating the gadget equations under `assignOfVals` -/

variable (vals : Fin C.m → Bool)

/-- Evaluation of the AND-gate polynomial under `assignOfVals vals`. -/
theorem _root_.PCP.Circuit.eval_andEq (out j k : Fin C.m) (hjk hoj hok) :
    MvPolynomial.eval (C.assignOfVals (p := p) vals) (C.andEq (p := p) out j k hjk hoj hok).poly
      = boolToZMod p (vals out) - boolToZMod p (vals j) * boolToZMod p (vals k) := by
  simp only [andEq, map_sub, map_mul, eval_X, assignOfVals_xVar]

/-- Evaluation of the NOT-gate polynomial under `assignOfVals vals`. -/
theorem _root_.PCP.Circuit.eval_notEq (out j : Fin C.m) (hoj) :
    MvPolynomial.eval (C.assignOfVals (p := p) vals) (C.notEq (p := p) out j hoj).poly
      = boolToZMod p (vals out) + boolToZMod p (vals j) - 1 := by
  simp only [notEq, map_sub, map_add, map_one, eval_X, assignOfVals_xVar]

/-- Evaluation of the output polynomial under `assignOfVals vals`. -/
theorem _root_.PCP.Circuit.eval_outputEq :
    MvPolynomial.eval (C.assignOfVals (p := p) vals) (C.outputEq (p := p)).poly
      = boolToZMod p (vals ⟨(C.output : ℕ), C.output.2⟩) - 1 := by
  simp only [outputEq, map_sub, map_one, eval_X, assignOfVals_xVar]

/-- Evaluation of the `zᵢ = xᵢ` polynomial under `assignOfVals vals`. -/
theorem _root_.PCP.Circuit.eval_zEq (i : Fin C.m) :
    MvPolynomial.eval (C.assignOfVals (p := p) vals) (C.zEq (p := p) i).poly = 0 := by
  simp only [zEq, map_sub, eval_X, assignOfVals_xVar, assignOfVals_zVar, sub_self]

/-- Evaluation of the `xᵢ(1 - zᵢ) = 0` polynomial under `assignOfVals vals`. -/
theorem _root_.PCP.Circuit.eval_oneEq (i : Fin C.m) :
    MvPolynomial.eval (C.assignOfVals (p := p) vals) (C.oneEq (p := p) i).poly
      = boolToZMod p (vals i) - boolToZMod p (vals i) * boolToZMod p (vals i) := by
  simp only [oneEq, map_sub, map_mul, eval_X, assignOfVals_xVar, assignOfVals_zVar]

/-! ### Completeness of the reduction

If `inp` satisfies the circuit, the induced assignment `assignOfVals (C.value inp)`
satisfies every gadget equation. -/

/-- The value of the variable defined by gate `t` equals the gate applied to all
values — restated at the `Fin C.m` level. -/
theorem _root_.PCP.Circuit.value_gateOut (inp : Fin n → Bool) (t : Fin (C.numVars - n)) :
    C.value inp (C.gateOut t) = (C.gate t).eval (C.value inp) :=
  C.value_gate inp t (C.gateOut t) (by show n + (t : ℕ) = n + (t : ℕ); rfl)

/-- Each gate equation is satisfied by `assignOfVals (C.value inp)`. -/
theorem _root_.PCP.Circuit.gateEq_sat (inp : Fin n → Bool) (t : Fin (C.numVars - n)) :
    (C.gateEq (p := p) t).sat (C.assignOfVals (p := p) (C.value inp)) := by
  unfold QuadEq.sat
  have hval := C.value_gateOut inp t
  -- case on the gate, computing `(gateEq t).poly` via the poly lemmas.
  cases hgt : C.gate t with
  | andGate j k =>
    rw [C.gateEq_poly_andGate t j k hgt]
    simp only [map_sub, map_mul, eval_X, assignOfVals_xVar]
    rw [hgt, Gate.eval] at hval
    rw [hval, boolToZMod_and, sub_self]
  | notGate j =>
    rw [C.gateEq_poly_notGate t j hgt]
    simp only [map_sub, map_add, map_one, eval_X, assignOfVals_xVar]
    rw [hgt, Gate.eval] at hval
    rw [hval, boolToZMod_not_add, sub_self]

/-! ### Soundness of the reduction

Conversely, any common root `a` of the whole system restricts on the input
variables to a satisfying Boolean assignment. -/

/-- From the `zᵢ = xᵢ` and `xᵢ(1-zᵢ)=0` constraints, each `a (xVar i)` is `0`
or `1`. -/
theorem _root_.PCP.Circuit.xVar_zeroOne_of_sat {a : Fin (2 * C.m) → ZMod p}
    (hz : (C.zEq (p := p) i).sat a) (h1 : (C.oneEq (p := p) i).sat a) :
    a (C.xVar i) = 0 ∨ a (C.xVar i) = 1 := by
  -- the equation `zᵢ - xᵢ = 0` gives `zᵢ = xᵢ`
  have hz' : a (C.zVar i) = a (C.xVar i) := by
    have : MvPolynomial.eval a (C.zEq (p := p) i).poly = 0 := hz
    simp only [zEq, map_sub, eval_X] at this
    linear_combination this
  have h1' : a (C.xVar i) - a (C.xVar i) * a (C.xVar i) = 0 := by
    have : MvPolynomial.eval a (C.oneEq (p := p) i).poly = 0 := h1
    simp only [oneEq, map_sub, map_mul, eval_X] at this
    rw [hz'] at this
    linear_combination this
  exact zmod_zeroOne_of_sq_eq h1'

/-- The Boolean input induced by a root `a`: input variable `j` is `true` iff
`a (xⱼ) = 1`. -/
def _root_.PCP.Circuit.inputOfRoot (a : Fin (2 * C.m) → ZMod p) : Fin n → Bool :=
  fun j => decide (a (C.xVar ⟨(j : ℕ), by have := j.2; have := C.inputs_le; simp [Circuit.m]; omega⟩) = 1)

/-- For a `0/1` field element `x`, `boolToZMod (decide (x = 1)) = x`. -/
theorem _root_.PCP.Circuit.boolToZMod_decide_eq {x : ZMod p} (hx : x = 0 ∨ x = 1) :
    boolToZMod p (decide (x = 1)) = x := by
  rcases hx with hx | hx <;> subst hx <;> simp [boolToZMod]

/-- The AND-gate equation, satisfied by `a`, expressed as a field identity. -/
theorem _root_.PCP.Circuit.andEq_sat_eq {a : Fin (2 * C.m) → ZMod p} (out j k : Fin C.m)
    (hjk hoj hok) (h : (C.andEq (p := p) out j k hjk hoj hok).sat a) :
    a (C.xVar out) = a (C.xVar j) * a (C.xVar k) := by
  have : MvPolynomial.eval a (C.andEq (p := p) out j k hjk hoj hok).poly = 0 := h
  simp only [andEq, map_sub, map_mul, eval_X] at this
  linear_combination this

/-- The NOT-gate equation, satisfied by `a`, expressed as a field identity. -/
theorem _root_.PCP.Circuit.notEq_sat_eq {a : Fin (2 * C.m) → ZMod p} (out j : Fin C.m) (hoj)
    (h : (C.notEq (p := p) out j hoj).sat a) :
    a (C.xVar out) = 1 - a (C.xVar j) := by
  have : MvPolynomial.eval a (C.notEq (p := p) out j hoj).poly = 0 := h
  simp only [notEq, map_sub, map_add, map_one, eval_X] at this
  linear_combination this

/-- `boolToZMod` of a NOT equals `1 - boolToZMod`. -/
theorem _root_.PCP.Circuit.boolToZMod_not (b : Bool) : boolToZMod p (!b) = 1 - boolToZMod p b := by
  cases b <;> simp [boolToZMod]

/-- **Core soundness induction.**  If `a` satisfies all gadget equations, then
on every circuit variable the circuit value agrees with `a` (transported through
`boolToZMod`).  Proved by strong induction on the variable index, mirroring the
straight-line-program recursion. -/
theorem _root_.PCP.Circuit.value_eq_root_of_gadgetFullySat {a : Fin (2 * C.m) → ZMod p}
    (h : C.gadgetFullySat (p := p) a) :
    ∀ i : Fin C.m, boolToZMod p (C.value (C.inputOfRoot a) i) = a (C.xVar i) := by
  intro i
  -- strong induction on (i : ℕ)
  induction hi : (i : ℕ) using Nat.strong_induction_on generalizing i with
  | _ v ih =>
    subst hi
    -- the 0/1-ness of `a (xVar i)`
    have hzo : a (C.xVar i) = 0 ∨ a (C.xVar i) = 1 :=
      C.xVar_zeroOne_of_sat (h (.zeq i)) (h (.oneeq i))
    by_cases hlt : (i : ℕ) < n
    · -- input variable
      have hval : C.value (C.inputOfRoot a) i = C.inputOfRoot a ⟨(i : ℕ), hlt⟩ := by
        rw [C.value_input (C.inputOfRoot a) i hlt]
      rw [hval]
      unfold inputOfRoot
      have hxv : C.xVar ⟨(i : ℕ), by show (i : ℕ) < C.numVars; exact i.2⟩ = C.xVar i :=
        congrArg C.xVar (Fin.ext rfl)
      rw [hxv]
      exact boolToZMod_decide_eq hzo
    · -- gate variable: i = gateOut t for some t
      rw [not_lt] at hlt
      have ht : (i : ℕ) - n < C.numVars - n := by have := i.2; simp [Circuit.m] at *; omega
      set t : Fin (C.numVars - n) := ⟨(i : ℕ) - n, ht⟩ with htdef
      have hgo : C.gateOut t = i := Fin.ext (by show n + ((i : ℕ) - n) = (i : ℕ); omega)
      have hvalgate : C.value (C.inputOfRoot a) (C.gateOut t)
          = (C.gate t).eval (C.value (C.inputOfRoot a)) :=
        C.value_gateOut (C.inputOfRoot a) t
      rw [hgo] at hvalgate
      -- the gate equation, satisfied
      have hgeq := h (.gate t)
      -- reference bound: any ref r has (r:ℕ) ≤ maxRef < gateOut = i
      have hrefbnd := C.gate_ref_lt_out t
      rw [hgo] at hrefbnd
      -- case on the gate
      cases hgt : C.gate t with
      | andGate j k =>
          -- field identity from the gate equation `X_out - X_j X_k = 0`
          have hsatpoly : MvPolynomial.eval a (C.gateEq (p := p) t).poly = 0 := hgeq
          rw [C.gateEq_poly_andGate t j k hgt] at hsatpoly
          simp only [map_sub, map_mul, eval_X] at hsatpoly
          have heq : a (C.xVar (C.gateOut t)) = a (C.xVar j) * a (C.xVar k) := by
            linear_combination hsatpoly
          rw [hgo] at heq
          -- references are < i, so IH applies
          have hjlt : (j : ℕ) < (i : ℕ) := by
            have : (j : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_max_left _ _
            omega
          have hklt : (k : ℕ) < (i : ℕ) := by
            have : (k : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_max_right _ _
            omega
          have hj : boolToZMod p (C.value (C.inputOfRoot a) j) = a (C.xVar j) :=
            ih (j : ℕ) hjlt j rfl
          have hk : boolToZMod p (C.value (C.inputOfRoot a) k) = a (C.xVar k) :=
            ih (k : ℕ) hklt k rfl
          rw [hvalgate, hgt, Gate.eval, boolToZMod_and, hj, hk, heq]
      | notGate j =>
          have hsatpoly : MvPolynomial.eval a (C.gateEq (p := p) t).poly = 0 := hgeq
          rw [C.gateEq_poly_notGate t j hgt] at hsatpoly
          simp only [map_sub, map_add, map_one, eval_X] at hsatpoly
          have heq : a (C.xVar (C.gateOut t)) = 1 - a (C.xVar j) := by
            linear_combination hsatpoly
          rw [hgo] at heq
          have hjlt : (j : ℕ) < (i : ℕ) := by
            have : (j : ℕ) ≤ (C.gate t).maxRef := by rw [hgt]; exact le_refl _
            omega
          have hj : boolToZMod p (C.value (C.inputOfRoot a) j) = a (C.xVar j) :=
            ih (j : ℕ) hjlt j rfl
          rw [hvalgate, hgt, Gate.eval, boolToZMod_not, hj, heq]

/-- **Completeness** of Theorem 4.2's gadget: a satisfying Boolean input induces
a common root of the whole system. -/
theorem _root_.PCP.Circuit.gadgetFullySat_of_satByInput (inp : Fin n → Bool) (hsat : C.satByInput inp) :
    C.gadgetFullySat (p := p) (C.assignOfVals (p := p) (C.value inp)) := by
  intro idx
  cases idx with
  | gate t => exact C.gateEq_sat inp t
  | output =>
      show (C.outputEq (p := p)).sat _
      unfold QuadEq.sat
      rw [eval_outputEq]
      -- the output value is true
      have : C.value inp ⟨(C.output : ℕ), C.output.2⟩ = true := by
        have : (⟨(C.output : ℕ), C.output.2⟩ : Fin C.numVars) = C.output := Fin.ext rfl
        rw [this]; exact hsat
      rw [this]; simp
  | zeq i =>
      show (C.zEq (p := p) i).sat _
      unfold QuadEq.sat
      exact C.eval_zEq (C.value inp) i
  | oneeq i =>
      show (C.oneEq (p := p) i).sat _
      unfold QuadEq.sat
      rw [eval_oneEq]
      exact boolToZMod_sq p (C.value inp i)

/-- The output equation forces `a (xVar output) = 1`. -/
theorem _root_.PCP.Circuit.output_root_eq_one {a : Fin (2 * C.m) → ZMod p}
    (h : C.gadgetFullySat (p := p) a) :
    a (C.xVar ⟨(C.output : ℕ), C.output.2⟩) = 1 := by
  have hsat : MvPolynomial.eval a (C.outputEq (p := p)).poly = 0 := h .output
  simp only [outputEq, map_sub, map_one, eval_X] at hsat
  linear_combination hsat

/-- **Soundness** of Theorem 4.2's gadget: any common root of the whole system
restricts on the input variables to a satisfying Boolean assignment. -/
theorem _root_.PCP.Circuit.satByInput_of_gadgetFullySat {a : Fin (2 * C.m) → ZMod p}
    (h : C.gadgetFullySat (p := p) a) :
    C.satByInput (C.inputOfRoot a) := by
  unfold satByInput
  -- the value at the output, transported through `boolToZMod`, equals `a`'s root,
  -- which the output equation pins to `1`.
  have hkey := C.value_eq_root_of_gadgetFullySat (a := a) h
    ⟨(C.output : ℕ), C.output.2⟩
  have houtput := C.output_root_eq_one (a := a) h
  rw [houtput] at hkey
  -- `boolToZMod p (value output) = 1` forces `value output = true`
  have hval : C.value (C.inputOfRoot a) ⟨(C.output : ℕ), C.output.2⟩ = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    rw [hne] at hkey
    simp only [boolToZMod_false] at hkey
    exact (zero_ne_one hkey)
  have hidx : (⟨(C.output : ℕ), C.output.2⟩ : Fin C.numVars) = C.output := Fin.ext rfl
  rw [hidx] at hval
  exact hval

/-! ## Theorem 4.2: the gadget is fully satisfiable iff the circuit is -/

/-- **Theorem 4.2 (gadget correctness).** The `QSystem` produced from a circuit
`C` is fully satisfiable iff `C` is satisfiable.

This is the mathematical content of the NP-completeness reduction in Theorem 4.2
of Håstad–Phillips–Safra: exact-`QS_p` satisfiability is at least as hard as
Boolean circuit satisfiability. -/
theorem _root_.PCP.Circuit.toQSystem_fullySat_iff_satisfiable :
    (∃ a, (C.toQSystem (p := p)).fullySat a) ↔ C.Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    rw [C.toQSystem_fullySat_iff] at ha
    exact ⟨C.inputOfRoot a, C.satByInput_of_gadgetFullySat ha⟩
  · rintro ⟨inp, hinp⟩
    refine ⟨C.assignOfVals (p := p) (C.value inp), ?_⟩
    rw [C.toQSystem_fullySat_iff]
    exact C.gadgetFullySat_of_satByInput inp hinp

end

end

end PCP.HPS
