import PCP.BenSassonSudan.DeBruijn.Embedding

/-!
# The wrapped de Bruijn constraint system as an omega-network circuit

`PCP.BenSassonSudan.Theorem9.CnfEmbedding` reduces step 1 of Theorem 9 of Ben-Sasson–Sudan
to a *layered* statement: a coloring of the wrapped de Bruijn graph is one Boolean word per layer, a local
rule is one ternary relation per layer and word, and the constraint at layer `i`
and word `u` relates

* `c i u`, the bit at `(u, i)`;
* `c (i+1) (cyclicShift u)` and `c (i+1) (toggleFirst (cyclicShift u))`, the two
  bits at the two de Bruijn successors.

This file identifies that constraint system with a **circuit in the omega
(shuffle-exchange) network** and proves the identification used by the CNF
layout construction there, separating the circuit argument
from the graph, the coloring, and the wrap-around.

## The box picture

Write a word as the bit list `(u 0, …, u (k-1))`.  Then

* `cyclicShift u = (u (k-1), u 0, …, u (k-2))`, so the two successors of `u` are
  the two words `(x, u 0, …, u (k-2))`, `x : Bool`.  `upB x u` is that word.
* Dually the two *predecessors* of `v` are `(v 1, …, v (k-1), b)`, `b : Bool`;
  `dn b v` is that word.

So the words of layer `i` are partitioned into **boxes** `{dn false v, dn true v}`
and each box has exactly two successors `{upB false u, upB true u}`: the layered
constraint system is a two-in two-out switching network, one box column per
layer, wired by the perfect shuffle.

## What one layer of rules can express

Fix a box, with lower bits `l₀ = x (dn false v)`, `l₁ = x (dn true v)` and upper
bits `y (upB false u)`, `y (upB true u)`.  The two rules of the box are
`R₀ (l₀, ·, ·)` and `R₁ (l₁, ·, ·)`, so for fixed lowers the admissible pairs of
uppers are an *intersection* `S₀ l₀ ∩ S₁ l₁` of two sets, the first depending
only on `l₀` and the second only on `l₁`.  That is enough for

> one upper is a copy of a *selected* lower, and the other upper is an
> **arbitrary** function of both lowers,

because the copied upper can be read as an input by the rule computing the gate.
It is *not* enough for two arbitrary functions: for `u₀ = l₀ ⊕ l₁`, `u₁ = 0` one
would need `S₀ 0 ⊇ {(0,0), (1,0)}` and `S₁ 0 ⊇ {(0,0), (1,0)}`, whose
intersection is not a singleton.  `NetStep` records the admissible data, a
selector `sel` and a gate `gate`, with the canonical convention that the upper
with first bit `true` is the copy and the upper with first bit `false` is the
gate.  Since `gate` is arbitrary it may itself be a copy, so `NetStep` also
covers pure routing and pure broadcast steps.  (The convention is a choice: a
column with the roles of the two uppers exchanged is not literally a `NetStep`,
though it becomes one after relabelling.  What is proved below is the exact
`iff` for the columns in this form, which is all the layout needs.)

`levelRule_iff` proves the identification for one layer and
`exists_rule_of_circuit` for a whole circuit: a list of `NetStep`s of length
below the layer count, plus one output word, is turned into a rule family whose
legal colorings with layer zero equal to `x` exist exactly when the circuit
outputs `true` on `x`.  `circuitRuleWithFinal` is the Boolean-valued variant used for the
exact-depth layout, in which the layer after the circuit applies an arbitrary unary check to
every word instead of testing a single output word.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-! ## Predecessors and successors in the omega network -/

/-- `dn b v` is the predecessor `(v 1, …, v (k-1), b)` of `v`: the member of the
box below `v` whose last bit is `b`. -/
def dn {k : ℕ} (b : Bool) (v : Fin k → Bool) : Fin k → Bool :=
  fun j => if h : j.val + 1 < k then v ⟨j.val + 1, h⟩ else b

/-- `upB x u` is the successor `(x, u 0, …, u (k-2))` of `u`: the de Bruijn
successor of `u` whose first bit is `x`. -/
def upB {k : ℕ} [NeZero k] (x : Bool) (u : Fin k → Bool) : Fin k → Bool :=
  fun j => if j = firstBit then x else
    u ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

variable {k : ℕ} [NeZero k]

@[simp] theorem dn_lastBit (b : Bool) (v : Fin k → Bool) :
    dn b v (lastBit : Fin k) = b := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have : ¬ ((lastBit : Fin k).val + 1 < k) := by simp [lastBit]; omega
  simp [dn, this]

@[simp] theorem upB_firstBit (x : Bool) (u : Fin k → Bool) :
    upB x u (firstBit : Fin k) = x := by simp [upB]

/-- The shift is the successor with first bit the last bit of the source. -/
theorem cyclicShift_eq_upB (u : Fin k → Bool) :
    cyclicShift u = upB (u (lastBit : Fin k)) u := by
  funext j
  by_cases hj : j = firstBit
  · subst hj; simp
  · rw [cyclicShift_eq_previous _ hj]
    simp [upB, hj]

/-- The other successor is the one with the opposite first bit. -/
theorem toggleFirst_cyclicShift_eq_upB (u : Fin k → Bool) :
    toggleFirst (cyclicShift u) = upB (!(u (lastBit : Fin k))) u := by
  funext j
  by_cases hj : j = firstBit
  · subst hj; simp
  · rw [toggleFirst_eq_self_of_ne _ hj, cyclicShift_eq_previous _ hj]
    simp [upB, hj]

/-- Going up and then down again changes only the last bit. -/
theorem dn_upB (b x : Bool) (u : Fin k → Bool) :
    dn b (upB x u) = Function.update u (lastBit : Fin k) b := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  funext j
  by_cases hj : j = lastBit
  · subst hj; simp
  · have hjk : j.val + 1 < k := by
      have h1 : j.val < k := j.isLt
      have h2 : j.val ≠ k - 1 := by
        intro h
        exact hj (Fin.ext (by simp [lastBit, h]))
      omega
    have hne : (⟨j.val + 1, hjk⟩ : Fin k) ≠ firstBit := by
      intro h
      have := congrArg Fin.val h
      simp [firstBit] at this
    rw [Function.update_of_ne hj]
    simp only [dn, hjk, ↓reduceDIte, upB, hne, ↓reduceIte]
    congr 1

/-- Going up and then down along the source's own last bit returns the source. -/
theorem dn_upB_self (x : Bool) (u : Fin k → Bool) :
    dn (u (lastBit : Fin k)) (upB x u) = u := by
  rw [dn_upB]
  exact Function.update_eq_self _ _

/-- Going down and then up again changes only the first bit. -/
theorem upB_dn (x b : Bool) (v : Fin k → Bool) :
    upB x (dn b v) = Function.update v (firstBit : Fin k) x := by
  funext j
  by_cases hj : j = firstBit
  · subst hj; simp
  · have hj0 : j.val ≠ 0 := by
      intro h
      exact hj (Fin.ext (by simp [firstBit, h]))
    have hjk : (j.val - 1) + 1 < k := by
      have := j.isLt
      omega
    rw [Function.update_of_ne hj]
    simp only [upB, hj, ite_false, dn, hjk, dite_eq_left]
    congr 1
    apply Fin.ext
    simp
    omega

/-- Going down and then up along the target's own first bit returns the target. -/
theorem upB_dn_self (b : Bool) (v : Fin k → Bool) :
    upB (v (firstBit : Fin k)) (dn b v) = v := by
  rw [upB_dn]
  exact Function.update_eq_self _ _

@[simp] theorem dn_upB_dn (b b' x : Bool) (v : Fin k → Bool) :
    dn b (upB x (dn b' v)) = dn b v := by
  rw [upB_dn]
  funext j
  by_cases hj : j.val + 1 < k
  · have hne : (⟨j.val + 1, hj⟩ : Fin k) ≠ firstBit := by
      intro h
      have := congrArg Fin.val h
      simp [firstBit] at this
    simp [dn, hj, Function.update_of_ne hne]
  · simp [dn, hj]

/-! ## One layer of the network -/

/-- One column of the omega network: at every box the upper with first bit
`true` copies the lower selected by `sel`, and the upper with first bit `false`
computes `gate` of the two lowers.

`levelRule_iff` shows these columns are exactly the layers a column of ternary
local rules enforces in this normal form; two arbitrary gates per box are *not*
available.  See the module docstring. -/
structure NetStep (k : ℕ) where
  /-- The gate computed at the upper whose first bit is `false`. -/
  gate : (Fin k → Bool) → Bool → Bool → Bool
  /-- Which lower is copied to the upper whose first bit is `true`. -/
  sel : (Fin k → Bool) → Bool

/-- The word map of one column. -/
def NetStep.apply (s : NetStep k) (x : (Fin k → Bool) → Bool) :
    (Fin k → Bool) → Bool :=
  fun v => if v (firstBit : Fin k) then x (dn (s.sel v) v)
    else s.gate v (x (dn false v)) (x (dn true v))

/-- The local ternary rule at the word `u` realizing the column `s`.

`t0` is the bit at the successor `cyclicShift u` (first bit `u lastBit`), `t1`
the bit at the other successor.  The rule at the *selected* lower forces the
copy; the rule at the other lower reads the copy back and computes the gate. -/
def levelRule (s : NetStep k) (u : Fin k → Bool) (a t0 t1 : Bool) : Prop :=
  if s.sel (upB true u) = u (lastBit : Fin k) then
    (if u (lastBit : Fin k) then t0 else t1) = a
  else
    (if u (lastBit : Fin k) then t1 else t0) =
      s.gate (upB false u) (if u (lastBit : Fin k) then t0 else a)
        (if u (lastBit : Fin k) then a else t1)

/-- The Boolean-valued version of `levelRule`. -/
def levelRuleBool (s : NetStep k) (u : Fin k → Bool) (a t0 t1 : Bool) : Bool :=
  if s.sel (upB true u) == u (lastBit : Fin k) then
    (if u (lastBit : Fin k) then t0 else t1) == a
  else
    (if u (lastBit : Fin k) then t1 else t0) ==
      s.gate (upB false u) (if u (lastBit : Fin k) then t0 else a)
        (if u (lastBit : Fin k) then a else t1)

theorem levelRuleBool_iff (s : NetStep k) (u : Fin k → Bool) (a t0 t1 : Bool) :
    levelRuleBool s u a t0 t1 = true ↔ levelRule s u a t0 t1 := by
  by_cases hs : s.sel (upB true u) = u (lastBit : Fin k)
  · simp [levelRuleBool, levelRule, hs]
  · simp [levelRuleBool, levelRule, hs]

/-- The rule at `u`, read off at the two successors of `u` indexed by their own
first bit rather than by the de Bruijn branch: the successor with first bit
`true` carries the copy, the one with first bit `false` carries the gate. -/
theorem levelRule_upB (s : NetStep k) (u : Fin k → Bool) (a : Bool)
    (y : (Fin k → Bool) → Bool) :
    levelRule s u a (y (cyclicShift u)) (y (toggleFirst (cyclicShift u))) ↔
      (if s.sel (upB true u) = u (lastBit : Fin k) then y (upB true u) = a
       else y (upB false u) = s.gate (upB false u)
              (if u (lastBit : Fin k) then y (upB true u) else a)
              (if u (lastBit : Fin k) then a else y (upB true u))) := by
  rw [toggleFirst_cyclicShift_eq_upB, cyclicShift_eq_upB, levelRule]
  cases hc : u (lastBit : Fin k) <;> simp

/-- **One layer is one column.**  The colorings `y` of the next layer that
satisfy every local rule of the column `s` against the layer `x` are exactly the
image of `x` under the column. -/
theorem levelRule_iff (s : NetStep k) (x y : (Fin k → Bool) → Bool) :
    (∀ u, levelRule s u (x u) (y (cyclicShift u))
        (y (toggleFirst (cyclicShift u)))) ↔ y = s.apply x := by
  simp only [levelRule_upB]
  constructor
  · intro h
    funext v
    by_cases hv : v (firstBit : Fin k) = true
    · -- `v` is the successor carrying the copy of the lower selected at `v`
      have hup : upB true (dn (s.sel v) v) = v := by
        rw [upB_dn, ← hv]
        exact Function.update_eq_self _ _
      have hlast : (dn (s.sel v) v) (lastBit : Fin k) = s.sel v := dn_lastBit _ _
      have hrule := h (dn (s.sel v) v)
      rw [hup, hlast, ite_eq_left rfl] at hrule
      rw [NetStep.apply, ite_eq_left hv]
      exact hrule
    · -- `v` is the successor carrying the gate of the two lowers
      have hv' : v (firstBit : Fin k) = false := by simpa using hv
      have hw : ∀ b : Bool,
          upB true (dn b v) = Function.update v (firstBit : Fin k) true :=
        fun b => upB_dn _ _ _
      have hv0 : ∀ b : Bool, upB false (dn b v) = v := by
        intro b
        rw [upB_dn, ← hv']
        exact Function.update_eq_self _ _
      -- the rule at the selected lower forces the copy
      have hcopy : ∀ b : Bool, s.sel (Function.update v (firstBit : Fin k) true) = b →
          y (Function.update v (firstBit : Fin k) true) = x (dn b v) := by
        intro b hb
        have hrule := h (dn b v)
        rw [hw, dn_lastBit, hb, ite_eq_left rfl] at hrule
        exact hrule
      -- the rule at the other lower computes the gate
      have hgate : ∀ b : Bool, s.sel (Function.update v (firstBit : Fin k) true) = b →
          y v = s.gate v (if (!b) then y (Function.update v (firstBit : Fin k) true)
              else x (dn (!b) v))
            (if (!b) then x (dn (!b) v)
              else y (Function.update v (firstBit : Fin k) true)) := by
        intro b hb
        have hne : ¬ (s.sel (Function.update v (firstBit : Fin k) true) =
            (dn (!b) v) (lastBit : Fin k)) := by
          rw [dn_lastBit, hb]
          cases b <;> simp
        have hrule := h (dn (!b) v)
        rw [hw, ite_eq_right hne, dn_lastBit, hv0] at hrule
        exact hrule
      rw [NetStep.apply, ite_eq_right hv]
      cases hb : s.sel (Function.update v (firstBit : Fin k) true) with
      | false =>
        have h1 := hcopy false hb
        have h2 := hgate false hb
        simp only [Bool.not_false, ite_true] at h2
        rw [h1] at h2
        exact h2
      | true =>
        have h1 := hcopy true hb
        have h2 := hgate true hb
        simp only [Bool.not_true] at h2
        rw [h1] at h2
        exact h2
  · rintro rfl u
    have hval1 : (s.apply x) (upB true u) =
        x (Function.update u (lastBit : Fin k) (s.sel (upB true u))) := by
      rw [NetStep.apply, ite_eq_left (by simp), dn_upB]
    have hval0 : (s.apply x) (upB false u) =
        s.gate (upB false u) (x (Function.update u (lastBit : Fin k) false))
          (x (Function.update u (lastBit : Fin k) true)) := by
      rw [NetStep.apply, ite_eq_right (by simp), dn_upB, dn_upB]
    by_cases hsel : s.sel (upB true u) = u (lastBit : Fin k)
    · rw [ite_eq_left hsel, hval1, hsel]
      exact congrArg x (Function.update_eq_self _ _)
    · have hsel' : s.sel (upB true u) = !(u (lastBit : Fin k)) := by
        cases hc : u (lastBit : Fin k) <;> cases hs : s.sel (upB true u) <;>
          simp_all
      rw [ite_eq_right hsel, hval0, hval1, hsel']
      cases hc : u (lastBit : Fin k) with
      | false =>
        have h1 : Function.update u (lastBit : Fin k) false = u := by
          rw [← hc]
          exact Function.update_eq_self _ _
        simp [h1]
      | true =>
        have h1 : Function.update u (lastBit : Fin k) true = u := by
          rw [← hc]
          exact Function.update_eq_self _ _
        simp [h1]


/-- **Routing columns.**  Any *bijection* of the words that moves every word to
one of its own two de Bruijn successors is realized by a single column: put the
copy on the successors with first bit `true` and let the gate copy as well.

This is what makes a shuffle-exchange routing stage a `NetStep`, and hence
`RealizesIn` schedules usable as circuits. -/
theorem exists_netStep_of_successorPerm {g : (Fin k → Bool) → (Fin k → Bool)}
    (hg : Function.Bijective g) (hsucc : ∀ u, ∃ c, g u = upB c u) :
    ∃ s : NetStep k, ∀ (x : (Fin k → Bool) → Bool) (u : Fin k → Bool),
      s.apply x (g u) = x u := by
  classical
  let e : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective g hg
  refine ⟨⟨fun v a0 a1 => if (e.symm v) (lastBit : Fin k) then a1 else a0,
    fun v => (e.symm v) (lastBit : Fin k)⟩, ?_⟩
  intro x u
  have hsymm : e.symm (g u) = u := e.symm_apply_apply u
  obtain ⟨c, hc⟩ := hsucc u
  have hdn : ∀ b : Bool, b = u (lastBit : Fin k) → dn b (g u) = u := by
    intro b hb
    rw [hb, hc]
    exact dn_upB_self _ _
  by_cases hv : (g u) (firstBit : Fin k) = true
  · rw [NetStep.apply, ite_eq_left hv]
    simp only [hsymm]
    rw [hdn _ rfl]
  · rw [NetStep.apply, ite_eq_right hv]
    simp only [hsymm]
    cases hb : u (lastBit : Fin k) with
    | false => rw [ite_eq_right (by simp), hdn false hb.symm]
    | true => rw [ite_eq_left (by simp), hdn true hb.symm]

/-- **Copy columns.**  Every word may read *either* of its two predecessors,
selected arbitrarily by `β`: the gate is used as a copy as well.  This is the
shape of a fan-out (broadcast) pass, and it also contains every routing column
as the special case where `β` makes `v ↦ dn (β v) v` injective. -/
def netStepCopy (β : (Fin k → Bool) → Bool) : NetStep k :=
  ⟨fun v a0 a1 => if β v then a1 else a0, β⟩

theorem netStepCopy_apply (β : (Fin k → Bool) → Bool)
    (x : (Fin k → Bool) → Bool) (v : Fin k → Bool) :
    (netStepCopy β).apply x v = x (dn (β v) v) := by
  rw [NetStep.apply]
  by_cases hv : v (firstBit : Fin k) = true
  · rw [ite_eq_left hv]
    rfl
  · rw [ite_eq_right hv]
    cases hb : β v <;> simp [netStepCopy, hb]

/-! ## Circuits -/

/-- The word map of a whole circuit: the columns are applied left to right. -/
def runCircuit (steps : List (NetStep k)) (x : (Fin k → Bool) → Bool) :
    (Fin k → Bool) → Bool :=
  steps.foldl (fun y s => s.apply y) x

@[simp] theorem runCircuit_nil (x : (Fin k → Bool) → Bool) :
    runCircuit ([] : List (NetStep k)) x = x := rfl

theorem runCircuit_cons (s : NetStep k) (l : List (NetStep k))
    (x : (Fin k → Bool) → Bool) :
    runCircuit (s :: l) x = runCircuit l (s.apply x) := rfl

theorem runCircuit_append (l₁ l₂ : List (NetStep k)) (x : (Fin k → Bool) → Bool) :
    runCircuit (l₁ ++ l₂) x = runCircuit l₂ (runCircuit l₁ x) := by
  simp [runCircuit, List.foldl_append]

theorem runCircuit_concat (l : List (NetStep k)) (s : NetStep k)
    (x : (Fin k → Bool) → Bool) :
    runCircuit (l ++ [s]) x = s.apply (runCircuit l x) := by
  rw [runCircuit_append]
  rfl

/-! ## The prefix tree of the network -/

/-- The value the prefix tree of the network computes at depth `i`.

The two predecessors of `v` are `dn false v` and `dn true v`, so at the words
`v` whose first `i` bits vanish the network computes a complete binary tree of
depth `i` over the words of layer zero: the node at depth `i` sits over the
words sharing the prefix `v i, …, v (k-1)`.  `F i` is the node function used at
depth `i`; it may depend on the word, which is what lets a layout mask out
unused leaves and apply per-leaf literal signs. -/
def treeVal (F : ℕ → (Fin k → Bool) → Bool → Bool → Bool)
    (x : (Fin k → Bool) → Bool) : ℕ → (Fin k → Bool) → Bool
  | 0, v => x v
  | (i + 1), v => F i v (treeVal F x i (dn false v)) (treeVal F x i (dn true v))

/-- **The evaluation pass.**  `n ≤ k` gate columns compute the depth-`n` prefix
tree at every word whose first `n` bits vanish.

This is the evaluation pass of `exists_omegaCircuit_of_cnf`: with `n = k`
the single word `0…0` carries a tree over *all* of layer zero, so a CNF laid out
in aligned blocks (disjunction inside a clause block, conjunction above it,
`true` on the unused subtrees) is evaluated there. -/
def treePass (F : ℕ → (Fin k → Bool) → Bool → Bool → Bool) :
    ℕ → List (NetStep k)
  | 0 => []
  | n + 1 => treePass F n ++ [⟨F n, fun _ => false⟩]

theorem treePass_correct (F : ℕ → (Fin k → Bool) → Bool → Bool → Bool) (n : ℕ)
    (hn : n ≤ k) :
    (treePass F n).length = n ∧
    ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      (∀ j : Fin k, j.val < n → v j = false) →
      runCircuit (treePass F n) x v = treeVal F x n v := by
  induction n with
  | zero =>
    constructor
    · rfl
    · intro x v _
      rfl
  | succ n ih =>
    obtain ⟨hlen, hspec⟩ := ih (by omega)
    constructor
    · simp [treePass, hlen]
    · intro x v hv
      have hfirst : v (firstBit : Fin k) = false := by
        refine hv firstBit ?_
        simp [firstBit]
      have hdn : ∀ b : Bool, ∀ j : Fin k, j.val < n → (dn b v) j = false := by
        intro b j hj
        have hjk : j.val + 1 < k := by omega
        simp only [dn, hjk, ↓reduceDIte]
        exact hv _ (by simpa using by omega)
      rw [treePass, runCircuit_concat, NetStep.apply,
        ite_eq_right (by simp [hfirst]),
        hspec x (dn false v) (hdn false),
        hspec x (dn true v) (hdn true)]
      rfl

/-- **The constraint system is a circuit.**  A list of at most `m - 1` columns
together with an output word is realized by a family of local ternary rules on
the wrapped de Bruijn graph: a coloring whose layer zero is `x` exists exactly
when the circuit outputs `true` on `x`.

The rules are: the column rules at the layers `0, …, d-1`; at the layer `d` the
single check "the bit at `out` is `true`"; and no constraint at all above `d`,
which is what keeps the wrap-around layer `m-1 → 0` from feeding back. -/
theorem exists_rule_of_circuit {k m : ℕ} [NeZero k] [NeZero m]
    (steps : List (NetStep k)) (hd : steps.length < m) (out : Fin k → Bool) :
    ∃ Rule : Fin m → (Fin k → Bool) → Bool → Bool → Bool → Prop,
      ∀ x : (Fin k → Bool) → Bool,
        (runCircuit steps x out = true ↔
          ∃ c : Fin m → (Fin k → Bool) → Bool,
            (∀ (i : Fin m) (u : Fin k → Bool),
              Rule i u (c i u) (c (wrappedNext i) (cyclicShift u))
                (c (wrappedNext i) (toggleFirst (cyclicShift u)))) ∧
            c 0 = x) := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨fun i u a t0 t1 =>
    if h : i.val < steps.length then levelRule (steps[i.val]'h) u a t0 t1
    else (i.val = steps.length ∧ u = out) → a = true, fun x => ?_⟩
  constructor
  · -- the circuit's own layer-by-layer evaluation is a coloring
    intro hout
    refine ⟨fun i => runCircuit (steps.take i.val) x, ?_, ?_⟩
    · intro i u
      by_cases hi : i.val < steps.length
      · simp only [hi, ↓reduceDIte]
        have hnext : (wrappedNext i).val = i.val + 1 := by
          rw [wrappedNext_eq_succ (by omega)]
        have hstep : runCircuit (steps.take (wrappedNext i).val) x =
            (steps[i.val]'hi).apply (runCircuit (steps.take i.val) x) := by
          rw [hnext, List.take_add_one, List.getElem?_eq_getElem hi]
          simpa using runCircuit_concat (steps.take i.val) (steps[i.val]'hi) x
        exact (levelRule_iff (steps[i.val]'hi) _ _).mpr hstep _
      · simp only [hi, ↓reduceDIte]
        rintro ⟨hid, rfl⟩
        rw [hid, List.take_length]
        exact hout
    · rfl
  · -- conversely every coloring evaluates the circuit
    rintro ⟨c, hc, hc0⟩
    have key : ∀ j : ℕ, ∀ hjm : j < m, j ≤ steps.length →
        c ⟨j, hjm⟩ = runCircuit (steps.take j) x := by
      intro j
      induction j with
      | zero =>
        intro _ _
        simpa using hc0
      | succ n ih =>
        intro hnm hn
        have hnd : n < steps.length := by omega
        have hnm' : n < m := by omega
        have ihn := ih hnm' (by omega)
        have hnext : wrappedNext (⟨n, hnm'⟩ : Fin m) = ⟨n + 1, hnm⟩ := by
          rw [wrappedNext_eq_succ (by simpa using hnm)]
        have hrule : ∀ u, levelRule (steps[n]'hnd) u
            (c ⟨n, hnm'⟩ u) (c ⟨n + 1, hnm⟩ (cyclicShift u))
            (c ⟨n + 1, hnm⟩ (toggleFirst (cyclicShift u))) := by
          intro u
          have hcu := hc ⟨n, hnm'⟩ u
          simp only [hnd, ↓reduceDIte, hnext] at hcu
          exact hcu
        have hstep := (levelRule_iff (steps[n]'hnd) _ _).mp hrule
        rw [hstep, ihn, List.take_add_one, List.getElem?_eq_getElem hnd]
        simpa using (runCircuit_concat (steps.take n) (steps[n]'hnd) x).symm
    have hfin := key steps.length hd le_rfl
    rw [List.take_length] at hfin
    have hcheck := hc ⟨steps.length, hd⟩ out
    simp only [Nat.lt_irrefl, ↓reduceDIte] at hcheck
    rw [← hfin]
    exact hcheck (by simp)

/-- The Boolean local rule family of a circuit followed by unary checks: layer `i` applies
the column rule `levelRuleBool` of the `i`-th step for `i < steps.length`, layer
`steps.length` checks `Final u a`, and higher layers impose no constraint. -/
def circuitRuleWithFinal {k m : ℕ} [NeZero k] (steps : List (NetStep k))
    (Final : (Fin k → Bool) → Bool → Bool) :
    Fin m → (Fin k → Bool) → Bool → Bool → Bool → Bool :=
  fun i u a t0 t1 =>
    if h : i.val < steps.length then levelRuleBool (steps[i.val]'h) u a t0 t1
    else if i.val = steps.length then Final u a else true

/-- Semantics of `circuitRuleWithFinal`: from layer `steps.length` on, the rule ignores the two
neighbor colors, and a coloring with layer zero `x` satisfying every rule exists if and only if
`Final u` accepts the circuit output at every word `u`. -/
theorem circuitRuleWithFinal_spec {k m : ℕ} [NeZero k] [NeZero m]
    (steps : List (NetStep k)) (hd : steps.length < m)
    (Final : (Fin k → Bool) → Bool → Bool) :
    (∀ (i : Fin m) (u : Fin k → Bool) (a t0 t1 t0' t1' : Bool),
      steps.length ≤ i.val →
        (circuitRuleWithFinal steps Final i u a t0 t1 = true ↔
         circuitRuleWithFinal steps Final i u a t0' t1' = true)) ∧
      ∀ x : (Fin k → Bool) → Bool,
        ((∀ u, Final u (runCircuit steps x u) = true) ↔
          ∃ c : Fin m → (Fin k → Bool) → Bool,
            (∀ (i : Fin m) (u : Fin k → Bool),
              circuitRuleWithFinal steps Final i u (c i u)
                (c (wrappedNext i) (cyclicShift u))
                (c (wrappedNext i) (toggleFirst (cyclicShift u))) = true) ∧
            c 0 = x) := by
  constructor
  · intro i u a t0 t1 t0' t1' hi
    simp only [circuitRuleWithFinal, show ¬i.val < steps.length by omega, ↓reduceDIte]
  intro x
  constructor
  · intro hfinal
    refine ⟨fun i => runCircuit (steps.take i.val) x, ?_, ?_⟩
    · intro i u
      by_cases hi : i.val < steps.length
      · simp only [circuitRuleWithFinal, hi, ↓reduceDIte, levelRuleBool_iff]
        have hnext : (wrappedNext i).val = i.val + 1 := by
          rw [wrappedNext_eq_succ (by omega)]
        have hstep : runCircuit (steps.take (wrappedNext i).val) x =
            (steps[i.val]'hi).apply (runCircuit (steps.take i.val) x) := by
          rw [hnext, List.take_add_one, List.getElem?_eq_getElem hi]
          simpa using runCircuit_concat (steps.take i.val) (steps[i.val]'hi) x
        exact (levelRule_iff (steps[i.val]'hi) _ _).mpr hstep _
      · simp only [circuitRuleWithFinal, hi, ↓reduceDIte]
        by_cases heq : i.val = steps.length
        · simp only [heq, ↓reduceIte, List.take_length]
          exact hfinal u
        · simp [heq]
    · rfl
  · rintro ⟨c, hc, hc0⟩
    have key : ∀ j : ℕ, ∀ hjm : j < m, j ≤ steps.length →
        c ⟨j, hjm⟩ = runCircuit (steps.take j) x := by
      intro j
      induction j with
      | zero =>
        intro _ _
        simpa using hc0
      | succ n ih =>
        intro hnm hn
        have hnd : n < steps.length := by omega
        have hnm' : n < m := by omega
        have ihn := ih hnm' (by omega)
        have hnext : wrappedNext (⟨n, hnm'⟩ : Fin m) = ⟨n + 1, hnm⟩ := by
          rw [wrappedNext_eq_succ (by simpa using hnm)]
        have hrule : ∀ u, levelRule (steps[n]'hnd) u
            (c ⟨n, hnm'⟩ u) (c ⟨n + 1, hnm⟩ (cyclicShift u))
            (c ⟨n + 1, hnm⟩ (toggleFirst (cyclicShift u))) := by
          intro u
          have hcu := hc ⟨n, hnm'⟩ u
          simp only [circuitRuleWithFinal, hnd, ↓reduceDIte, hnext,
            levelRuleBool_iff] at hcu
          exact hcu
        have hstep := (levelRule_iff (steps[n]'hnd) _ _).mp hrule
        rw [hstep, ihn, List.take_add_one, List.getElem?_eq_getElem hnd]
        simpa using (runCircuit_concat (steps.take n) (steps[n]'hnd) x).symm
    have hfin := key steps.length hd le_rfl
    rw [List.take_length] at hfin
    intro u
    have hcheck := hc ⟨steps.length, hd⟩ u
    simp only [circuitRuleWithFinal, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte] at hcheck
    rwa [hfin] at hcheck

end

end
end PCP.BenSassonSudan
