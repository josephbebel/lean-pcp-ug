import PCP.BGHSV05.LinearMaps

/-!
# Arithmetizing Boolean circuits (§5.2, Theorem 5.5)

This file sets up a circuit-complexity model and proves Theorem 5.5 of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, using the §5.1
sparse-polynomial results of `PCP.BGHSV05.LinearMaps`.

Theorem 5.5: for any Boolean `f : {0,1}^{mh} → {0,1}` computed by a circuit `C` of size `s` and
depth `d`, there is a polynomial `f̂ : 𝔽^m → 𝔽` of degree `≤ |H|·2^d`, computed by an
`𝔽`-algebraic circuit of size `O(s + m·h²)`, with `bit(f̂(x₁,…,x_m)) = f(bin(x₁,…,x_m))` for all
`(x₁,…,x_m) ∈ H^m`.

## The complexity model

The `timeBound` fields of the definitions in `PCP.BGHSV05.Basic` are numeric parameters that no
theorem constrains. Theorem 5.5 is a complexity claim, so here costs are computed from the
circuit: `BoolCircuit`/`AlgCircuit` are inductive types, and `size`/`depth` are defined from the
term by structural recursion, so a bound cannot be asserted without the circuit having it.

Two design decisions:

* **Sharing.** Modelling circuits as *trees* would model formulas, not circuits; the
  repeated-squaring circuit `x, x², x⁴, …, x^{2^{h-1}}` (the core of Theorem 5.5's `O(h)`-size
  bit extractor) has DAG size `O(h)` but tree size `2^{Θ(h)}`, so a tree model cannot state the
  theorem at all. We therefore make sharing explicit with a `letIn` constructor: circuits are
  indexed by the number `n` of wires in scope, wires are `Fin n`, and `letIn e b` evaluates `b` in
  the scope extended (via `Fin.snoc`, i.e. at the *last* index) by the value of `e`. This is the
  standard de Bruijn presentation of a straight-line program; `size (letIn e b) = size e + size b`
  counts each gate exactly once, so it is DAG size.
* **The gate set is minimal.** Boolean gates are `const`/`not`/`and` (functionally complete: `and` +
  `not` gives nand), algebraic gates are `const`/`add`/`mul` (over a commutative ring, so `-1` is
  available as a constant and `1 - x` is expressible). The minimal Turing-machine model of
  `PCP.BGHSV05.Coloring.DeBruijnGraph` follows the same convention. With this gate set the
  arithmetization duplicates no subcircuit (`not`/`and` each use their argument once), which is
  why `arithmetize` needs no auxiliary sharing.

## Contents

* `BoolCircuit`, `AlgCircuit`, their `eval`, `size`, `depthIn`/`depth`, `degreeBound`, and the
  renaming operation `mapVar`.
* `AlgCircuit.toPoly`: the `MvPolynomial` computed by an algebraic circuit, with
  `AlgCircuit.eval_toPoly` (it computes the circuit's function) and
  `AlgCircuit.totalDegree_toPoly_le` (`degreeBound` bounds its total degree).
* `arithmetize`: the gate-by-gate translation, with `eval_arithmetize` (correctness on
  `{0,1}`-valued inputs), `size_arithmetize_le` (`≤ 4·s`) and `degreeBound_arithmetize_le`
  (degree multiplies by at most `2^depth`).
* `sparseCircuit`: the size-`O(q·h)` algebraic circuit evaluating §5.1's sparse polynomial
  `∑_{i<h} c_i x^{q^i}` at one coordinate, by repeated `q`-th powering.
* `theorem5_5` and `theorem5_5_poly`: the assembly (the latter in the paper's own phrasing, with
  the polynomial `f̂` rather than the circuit's evaluation function in front).
-/

namespace PCP.BGHSV05
section

/-- Pushing a function through `Fin.snoc`, in the pointwise form the `letIn` cases of the
inductions below produce. This is `Fin.comp_snoc` with `Function.comp` unfolded. -/
theorem snoc_apply_comp {A B : Type*} {n : ℕ} (g : A → B) (p : Fin n → A) (v : A) :
    (fun i => g (Fin.snoc (α := fun _ => A) p v i)) =
      Fin.snoc (α := fun _ => B) (fun i => g (p i)) (g v) :=
  Fin.comp_snoc g p v

/-! ## Boolean circuits -/

/-- A Boolean circuit with `n` wires in scope, in de Bruijn form. `var i` reads wire `i`;
`letIn e b` computes `e` and runs `b` with that value appended (as the *last* wire) to the scope.
The gate set `{const, not, and}` is functionally complete. -/
inductive BoolCircuit : ℕ → Type
  | var {n : ℕ} : Fin n → BoolCircuit n
  | const {n : ℕ} : Bool → BoolCircuit n
  | not {n : ℕ} : BoolCircuit n → BoolCircuit n
  | and {n : ℕ} : BoolCircuit n → BoolCircuit n → BoolCircuit n
  | letIn {n : ℕ} : BoolCircuit n → BoolCircuit (n + 1) → BoolCircuit n

namespace BoolCircuit

/-- The Boolean function computed by a circuit, given the values of the `n` wires in scope. -/
def eval : {n : ℕ} → BoolCircuit n → (Fin n → Bool) → Bool
  | _, var i, x => x i
  | _, const b, _ => b
  | _, not a, x => !(eval a x)
  | _, and a b, x => (eval a x) && (eval b x)
  | _, letIn e b, x => eval b (Fin.snoc x (eval e x))

/-- The number of gates of a circuit. A `letIn` node is not a gate: it only names the value of its
first argument, so it costs `size e + size b`, i.e. each gate is counted exactly once. This is
DAG size. -/
def size : {n : ℕ} → BoolCircuit n → ℕ
  | _, var _ => 1
  | _, const _ => 1
  | _, not a => size a + 1
  | _, and a b => size a + size b + 1
  | _, letIn e b => size e + size b

/-- The depth of a circuit relative to a vector `ee` of depths assigned to the wires in scope: the
length of the longest gate path from a wire to the output, where wire `i` counts as already being
at depth `ee i`. -/
def depthIn : {n : ℕ} → BoolCircuit n → (Fin n → ℕ) → ℕ
  | _, var i, ee => ee i
  | _, const _, _ => 0
  | _, not a, ee => depthIn a ee + 1
  | _, and a b, ee => max (depthIn a ee) (depthIn b ee) + 1
  | _, letIn e b, ee => depthIn b (Fin.snoc ee (depthIn e ee))

/-- The depth of a circuit: `depthIn` with all input wires at depth `0`. -/
def depth {n : ℕ} (C : BoolCircuit n) : ℕ := depthIn C (fun _ => 0)

end BoolCircuit

/-! ## Algebraic circuits -/

/-- An `R`-algebraic circuit with `n` wires in scope, in de Bruijn form (see `BoolCircuit`). The
gate set is `{const c, add, mul}`; over a commutative ring this is adequate for arithmetizing
Boolean gates, since `-1` is available as a constant. -/
inductive AlgCircuit (R : Type*) : ℕ → Type _
  | var {n : ℕ} : Fin n → AlgCircuit R n
  | const {n : ℕ} : R → AlgCircuit R n
  | add {n : ℕ} : AlgCircuit R n → AlgCircuit R n → AlgCircuit R n
  | mul {n : ℕ} : AlgCircuit R n → AlgCircuit R n → AlgCircuit R n
  | letIn {n : ℕ} : AlgCircuit R n → AlgCircuit R (n + 1) → AlgCircuit R n

namespace AlgCircuit

variable {R : Type*} [CommRing R]

/-- The `R`-valued function computed by an algebraic circuit. -/
def eval : {n : ℕ} → AlgCircuit R n → (Fin n → R) → R
  | _, var i, x => x i
  | _, const c, _ => c
  | _, add a b, x => eval a x + eval b x
  | _, mul a b, x => eval a x * eval b x
  | _, letIn e b, x => eval b (Fin.snoc x (eval e x))

/-- The number of gates of an algebraic circuit (DAG size; see `BoolCircuit.size`). -/
def size : {n : ℕ} → AlgCircuit R n → ℕ
  | _, var _ => 1
  | _, const _ => 1
  | _, add a b => size a + size b + 1
  | _, mul a b => size a + size b + 1
  | _, letIn e b => size e + size b

/-- The syntactic degree bound of an algebraic circuit, relative to degrees `d` assigned to the
wires in scope: constants have degree `0`, `add` takes the max, `mul` the sum. -/
def degreeBound : {n : ℕ} → AlgCircuit R n → (Fin n → ℕ) → ℕ
  | _, var i, d => d i
  | _, const _, _ => 0
  | _, add a b, d => max (degreeBound a d) (degreeBound b d)
  | _, mul a b, d => degreeBound a d + degreeBound b d
  | _, letIn e b, d => degreeBound b (Fin.snoc d (degreeBound e d))

/-- Renaming of wires. Under a `letIn`, the freshly bound (last) wire is kept fresh and the rest
are renamed by `f`. -/
def mapVar : {n n' : ℕ} → (Fin n → Fin n') → AlgCircuit R n → AlgCircuit R n'
  | _, _, f, var i => var (f i)
  | _, _, _, const c => const c
  | _, _, f, add a b => add (mapVar f a) (mapVar f b)
  | _, _, f, mul a b => mul (mapVar f a) (mapVar f b)
  | _, n', f, letIn e b =>
      letIn (mapVar f e) (mapVar (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) b)

omit [CommRing R] in
@[simp] theorem size_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : AlgCircuit R n) :
    (mapVar f C).size = C.size := by
  induction C generalizing n' with
  | var i => rfl
  | const c => rfl
  | add a b iha ihb => simp [mapVar, size, iha, ihb]
  | mul a b iha ihb => simp [mapVar, size, iha, ihb]
  | letIn e b ihe ihb => simp [mapVar, size, ihe, ihb]

theorem eval_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : AlgCircuit R n) (x : Fin n' → R) :
    (mapVar f C).eval x = C.eval (x ∘ f) := by
  induction C generalizing n' with
  | var i => rfl
  | const c => rfl
  | add a b iha ihb => simp [mapVar, eval, iha, ihb]
  | mul a b iha ihb => simp [mapVar, eval, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp : (Fin.snoc x (eval (mapVar f e) x) : Fin (n' + 1) → R) ∘
          (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) =
          Fin.snoc (x ∘ f) (eval e (x ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j; simp
      simp only [mapVar, eval, ihb, hcomp]

omit [CommRing R] in
theorem degreeBound_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : AlgCircuit R n)
    (d : Fin n' → ℕ) : (mapVar f C).degreeBound d = C.degreeBound (d ∘ f) := by
  induction C generalizing n' with
  | var i => rfl
  | const c => rfl
  | add a b iha ihb => simp [mapVar, degreeBound, iha, ihb]
  | mul a b iha ihb => simp [mapVar, degreeBound, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp : (Fin.snoc d (degreeBound (mapVar f e) d) : Fin (n' + 1) → ℕ) ∘
          (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) =
          Fin.snoc (d ∘ f) (degreeBound e (d ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j; simp
      simp only [mapVar, degreeBound, ihb, hcomp]

/-! ### The multivariate polynomial computed by an algebraic circuit -/

variable {σ : Type*}

/-- The polynomial computed by an algebraic circuit, given a polynomial for each wire in scope.
Taking `env = MvPolynomial.X` (see `AlgCircuit.poly`) gives *the* polynomial computed by the
circuit; the general form is what makes the induction for `totalDegree_toPoly_le` go through under
`letIn`. -/
noncomputable def toPoly : {n : ℕ} → AlgCircuit R n → (Fin n → MvPolynomial σ R) →
    MvPolynomial σ R
  | _, var i, env => env i
  | _, const c, _ => MvPolynomial.C c
  | _, add a b, env => toPoly a env + toPoly b env
  | _, mul a b, env => toPoly a env * toPoly b env
  | _, letIn e b, env => toPoly b (Fin.snoc env (toPoly e env))

/-- Evaluating the polynomial computed by a circuit is the same as evaluating the circuit. -/
theorem eval_toPoly {n : ℕ} (C : AlgCircuit R n) (env : Fin n → MvPolynomial σ R) (x : σ → R) :
    MvPolynomial.eval x (C.toPoly env) = C.eval (fun i => MvPolynomial.eval x (env i)) := by
  induction C generalizing σ with
  | var i => rfl
  | const c => simp [toPoly, eval]
  | add a b iha ihb => simp [toPoly, eval, iha, ihb]
  | mul a b iha ihb => simp [toPoly, eval, iha, ihb]
  | letIn e b ihe ihb =>
      rw [toPoly, eval, ihb, snoc_apply_comp (MvPolynomial.eval x) env (toPoly e env), ihe]

/-- `degreeBound` bounds the total degree of the polynomial computed by the circuit. -/
theorem totalDegree_toPoly_le {n : ℕ} (C : AlgCircuit R n) (env : Fin n → MvPolynomial σ R)
    (d : Fin n → ℕ) (h : ∀ i, (env i).totalDegree ≤ d i) :
    (C.toPoly env).totalDegree ≤ C.degreeBound d := by
  induction C generalizing σ with
  | var i => exact h i
  | const c => simp [toPoly, degreeBound, MvPolynomial.totalDegree_C]
  | add a b iha ihb =>
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le_max (iha env d h) (ihb env d h))
  | mul a b iha ihb =>
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (iha env d h) (ihb env d h))
  | letIn e b ihe ihb =>
      refine ihb _ _ ?_
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ihe env d h
      · intro j; simpa using h j

/-- The polynomial computed by an algebraic circuit, in its `n` input variables. -/
noncomputable def poly {n : ℕ} (C : AlgCircuit R n) : MvPolynomial (Fin n) R :=
  C.toPoly MvPolynomial.X

theorem eval_poly {n : ℕ} (C : AlgCircuit R n) (x : Fin n → R) :
    MvPolynomial.eval x C.poly = C.eval x := by
  simpa [poly] using eval_toPoly C MvPolynomial.X x

theorem totalDegree_poly_le [Nontrivial R] {n : ℕ} (C : AlgCircuit R n) :
    C.poly.totalDegree ≤ C.degreeBound (fun _ => 1) :=
  totalDegree_toPoly_le C _ _ (fun i => by simp [MvPolynomial.totalDegree_X])

end AlgCircuit

/-! ## Gate-by-gate arithmetization -/

section Arithmetize

variable (R : Type*) [CommRing R]

/-- The embedding `{0,1} ↪ R` of Boolean values into a ring: `false ↦ 0`, `true ↦ 1`. This is the
map the paper writes as the inverse of `bit : 𝔽 → {0,1,⊥}`. -/
def boolVal (b : Bool) : R := if b then 1 else 0

@[simp] theorem boolVal_true : boolVal R true = 1 := rfl
@[simp] theorem boolVal_false : boolVal R false = 0 := rfl

@[simp] theorem boolVal_not (b : Bool) : boolVal R (!b) = 1 + (-1) * boolVal R b := by
  cases b <;> simp [boolVal]

@[simp] theorem boolVal_and (b b' : Bool) : boolVal R (b && b') = boolVal R b * boolVal R b' := by
  cases b <;> cases b' <;> simp [boolVal]

/-- **Gate-by-gate arithmetization** of a Boolean circuit into an `R`-algebraic circuit:
`NOT(x) = 1 + (-1)·x` and `AND(x, y) = x · y`, which are the paper's own formulas (§5.2). Wires and
`letIn` sharing are carried over unchanged, and no subcircuit is duplicated, so the translation is
size-linear (`size_arithmetize_le`). -/
def arithmetize : {n : ℕ} → BoolCircuit n → AlgCircuit R n
  | _, .var i => .var i
  | _, .const b => .const (boolVal R b)
  | _, .not a => .add (.const 1) (.mul (.const (-1)) (arithmetize a))
  | _, .and a b => .mul (arithmetize a) (arithmetize b)
  | _, .letIn e b => .letIn (arithmetize e) (arithmetize b)

/-- **Correctness of the arithmetization**: on `{0,1}`-valued inputs, the arithmetized circuit
computes the `boolVal`-image of the Boolean circuit's output. -/
theorem eval_arithmetize {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) (env : Fin n → R)
    (h : ∀ i, env i = boolVal R (x i)) :
    (arithmetize R C).eval env = boolVal R (C.eval x) := by
  induction C with
  | var i => exact h i
  | const b => rfl
  | not a ih => simp [arithmetize, AlgCircuit.eval, BoolCircuit.eval, ih x env h]
  | and a b iha ihb =>
      simp [arithmetize, AlgCircuit.eval, BoolCircuit.eval, iha x env h, ihb x env h]
  | letIn e b ihe ihb =>
      refine (ihb (Fin.snoc x (BoolCircuit.eval e x)) _ ?_).trans rfl
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ihe x env h
      · intro j; simpa using h j

/-- **The size bound of Theorem 5.5's arithmetization step**: the arithmetized circuit has at most
`4` times as many gates as the Boolean circuit (`NOT` costs the most: four algebraic gates
`1`, `-1`, `·`, `+` for one Boolean gate). In particular it is `O(s)`. -/
theorem size_arithmetize_le {n : ℕ} (C : BoolCircuit n) : (arithmetize R C).size ≤ 4 * C.size := by
  induction C with
  | var i => simp [arithmetize, AlgCircuit.size, BoolCircuit.size]
  | const b => simp [arithmetize, AlgCircuit.size, BoolCircuit.size]
  | not a ih => simp only [arithmetize, AlgCircuit.size, BoolCircuit.size]; omega
  | and a b iha ihb => simp only [arithmetize, AlgCircuit.size, BoolCircuit.size]; omega
  | letIn e b ihe ihb => simp only [arithmetize, AlgCircuit.size, BoolCircuit.size]; omega

/-- **The degree bound of Theorem 5.5's arithmetization step**: if every input wire feeds in a
polynomial of degree at most `D · 2 ^ (ee i)`, then the arithmetized circuit has degree at most
`D · 2 ^ depth`, where `depth` is measured with the input wires starting at depth `ee`. The point is
that `AND` doubles the degree and `NOT` does not increase it, so each level of the circuit at most
doubles. Instantiated at `ee = 0` this is "degree multiplies by at most `2 ^ d`". -/
theorem degreeBound_arithmetize_le {n : ℕ} (C : BoolCircuit n) (d ee : Fin n → ℕ) (D : ℕ)
    (h : ∀ i, d i ≤ D * 2 ^ ee i) :
    (arithmetize R C).degreeBound d ≤ D * 2 ^ C.depthIn ee := by
  induction C with
  | var i => exact h i
  | const b => simp [arithmetize, AlgCircuit.degreeBound]
  | not a ih =>
      have := ih d ee h
      simp only [arithmetize, AlgCircuit.degreeBound, BoolCircuit.depthIn, zero_add, max_le_iff]
      refine ⟨Nat.zero_le _, this.trans ?_⟩
      exact Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  | and a b iha ihb =>
      have ha := iha d ee h
      have hb := ihb d ee h
      simp only [arithmetize, AlgCircuit.degreeBound, BoolCircuit.depthIn]
      have hmax : ∀ k : ℕ, k ≤ max (BoolCircuit.depthIn a ee) (BoolCircuit.depthIn b ee) →
          D * 2 ^ k ≤ D * 2 ^ max (BoolCircuit.depthIn a ee) (BoolCircuit.depthIn b ee) :=
        fun k hk => Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by norm_num) hk)
      have ha' := ha.trans (hmax _ (le_max_left _ _))
      have hb' := hb.trans (hmax _ (le_max_right _ _))
      have : D * 2 ^ (max (BoolCircuit.depthIn a ee) (BoolCircuit.depthIn b ee) + 1) =
          D * 2 ^ max (BoolCircuit.depthIn a ee) (BoolCircuit.depthIn b ee) +
            D * 2 ^ max (BoolCircuit.depthIn a ee) (BoolCircuit.depthIn b ee) := by
        rw [pow_succ]; ring
      omega
  | letIn e b ihe ihb =>
      refine ihb _ _ ?_
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ihe d ee h
      · intro j; simpa using h j

end Arithmetize

namespace AlgCircuit

variable {R : Type*} [CommRing R]

/-! ### §5.1's sparse polynomials as small algebraic circuits

The bit-extraction base case of Theorem 5.5: by Proposition 5.1 (`PCP.BGHSV05.LinearMaps`), the
`k`-th coordinate functional of `H` extends to the sparse polynomial `∑_{i<h} c_i x^{q^i}`, and
the paper observes that this is computable by an `O(h)`-size algebraic circuit "by repeated
squaring". `sparseTail`/`sparseCircuit` are that circuit: a chain of `h` `letIn`s, the `i`-th
holding `x^{q^i}`, each obtained from the previous by one `q`-th power. Sharing is essential: as a
tree this circuit would have size `q^h`. -/

/-- `powLast n e` computes `y ^ e`, where `y` is the last of `n + 1` wires in scope. This is the
naive `e`-fold product chain (size `2e + 1`), which is what we want: the exponent is the *constant*
`q = |𝔹|` (`= 2` in the paper's §5.2, where it is literally a squaring). -/
def powLast (n : ℕ) : ℕ → AlgCircuit R (n + 1)
  | 0 => const 1
  | e + 1 => mul (var (Fin.last n)) (powLast n e)

theorem eval_powLast (n e : ℕ) (env : Fin n → R) (y : R) :
    (powLast (R := R) n e).eval (Fin.snoc env y) = y ^ e := by
  induction e with
  | zero => simp [powLast, eval]
  | succ e ih => simp [powLast, eval, ih, pow_succ]; ring

theorem size_powLast (n e : ℕ) : (powLast (R := R) n e).size = 2 * e + 1 := by
  induction e with
  | zero => simp [powLast, size]
  | succ e ih => simp only [powLast, size, ih]; omega

theorem degreeBound_powLast (n e : ℕ) (d : Fin (n + 1) → ℕ) :
    (powLast (R := R) n e).degreeBound d = e * d (Fin.last n) := by
  induction e with
  | zero => simp [powLast, degreeBound]
  | succ e ih => simp only [powLast, degreeBound, ih]; ring

/-- `sparseTail q c n k r` computes `∑_{i<r} c_{k+i} · y^{q^i}`, where `y` is the last of `n + 1`
wires in scope. Each summand is produced from the previous power of `y` by a single `q`-th
powering, whose result is `letIn`-bound (hence *shared*) before the recursive call. -/
def sparseTail (q : ℕ) (c : ℕ → R) : (n : ℕ) → ℕ → ℕ → AlgCircuit R (n + 1)
  | _, _, 0 => const 0
  | n, k, r + 1 =>
      add (mul (const (c k)) (var (Fin.last n)))
        (letIn (powLast n q) (sparseTail q c (n + 1) (k + 1) r))

theorem eval_sparseTail (q : ℕ) (c : ℕ → R) (r : ℕ) :
    ∀ (n k : ℕ) (env : Fin n → R) (y : R),
      (sparseTail q c n k r).eval (Fin.snoc env y) =
        ∑ i ∈ Finset.range r, c (k + i) * y ^ q ^ i := by
  induction r with
  | zero => intro n k env y; simp [sparseTail, eval]
  | succ r ih =>
      intro n k env y
      have h1 : (sparseTail q c n k (r + 1)).eval (Fin.snoc env y) =
          c k * y + (sparseTail q c (n + 1) (k + 1) r).eval
            (Fin.snoc (Fin.snoc env y) (y ^ q)) := by
        simp [sparseTail, eval, eval_powLast]
      rw [h1, ih (n + 1) (k + 1) (Fin.snoc env y) (y ^ q), Finset.sum_range_succ']
      have hterm : ∀ i ∈ Finset.range r,
          c (k + 1 + i) * (y ^ q) ^ q ^ i = c (k + (i + 1)) * y ^ q ^ (i + 1) := by
        intro i _
        rw [← pow_mul, ← pow_succ']
        congr 1
        congr 1
        omega
      rw [Finset.sum_congr rfl hterm]
      simp [add_comm]

theorem size_sparseTail (q : ℕ) (c : ℕ → R) (r : ℕ) :
    ∀ n k : ℕ, (sparseTail q c n k r).size = r * (2 * q + 5) + 1 := by
  induction r with
  | zero => intro n k; simp [sparseTail, size]
  | succ r ih =>
      intro n k
      simp only [sparseTail, size, ih (n + 1) (k + 1), size_powLast]
      ring

/-- One unfolding step of `sparseTail`'s degree bound: the head term `c_k · y` contributes
`deg y`, and the tail is evaluated with the last wire holding `y^q`, of degree `q · deg y`. -/
theorem degreeBound_sparseTail_eq (q : ℕ) (c : ℕ → R) (n k r : ℕ) (d : Fin (n + 1) → ℕ) :
    (sparseTail q c n k (r + 1)).degreeBound d =
      max (d (Fin.last n))
        ((sparseTail q c (n + 1) (k + 1) r).degreeBound
          (Fin.snoc d (q * d (Fin.last n)))) := by
  simp [sparseTail, degreeBound, degreeBound_powLast]

/-- The degree bound for `sparseTail`: `r + 1` terms of a sparse polynomial in `y` reach degree at
most `q ^ r` in `y`. (Stated at `r + 1` because at `r = 0` the circuit is the constant `0`, whose
bound `0` is not of the form `q ^ (r-1) · deg y`.) -/
theorem degreeBound_sparseTail_succ (q : ℕ) (hq : 1 ≤ q) (c : ℕ → R) (r : ℕ) :
    ∀ (n k : ℕ) (d : Fin (n + 1) → ℕ),
      (sparseTail q c n k (r + 1)).degreeBound d ≤ q ^ r * d (Fin.last n) := by
  induction r with
  | zero =>
      intro n k d
      rw [degreeBound_sparseTail_eq]
      simp [sparseTail, degreeBound]
  | succ r ih =>
      intro n k d
      rw [degreeBound_sparseTail_eq]
      have hrec := ih (n + 1) (k + 1) (Fin.snoc d (q * d (Fin.last n)))
      rw [Fin.snoc_last] at hrec
      have hpow : 1 ≤ q ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      have hd : d (Fin.last n) ≤ q ^ (r + 1) * d (Fin.last n) :=
        Nat.le_mul_of_pos_left _ hpow
      refine max_le hd (hrec.trans (le_of_eq ?_))
      rw [← mul_assoc, ← pow_succ]

/-- The bit-extraction circuit: `∑_{i<h} c_i · x_j^{q^i}`, the sparse polynomial of Proposition 5.1
applied to the `j`-th coordinate of the input. It has `h·(2q+5) + 2 = O(q·h)` gates
(`size_sparseCircuit`) and degree at most `q^h` times the degree of `x_j`
(`degreeBound_sparseCircuit_le`). -/
def sparseCircuit (q : ℕ) (c : ℕ → R) (h : ℕ) {m : ℕ} (j : Fin m) : AlgCircuit R m :=
  letIn (var j) (sparseTail q c m 0 h)

theorem eval_sparseCircuit (q : ℕ) (c : ℕ → R) (h : ℕ) {m : ℕ} (j : Fin m) (x : Fin m → R) :
    (sparseCircuit q c h j).eval x = ∑ i ∈ Finset.range h, c i * x j ^ q ^ i := by
  simp [sparseCircuit, eval, eval_sparseTail]

theorem size_sparseCircuit (q : ℕ) (c : ℕ → R) (h : ℕ) {m : ℕ} (j : Fin m) :
    (sparseCircuit q c h j).size = h * (2 * q + 5) + 2 := by
  simp only [sparseCircuit, size, size_sparseTail]
  omega

theorem degreeBound_sparseCircuit_le (q : ℕ) (hq : 1 ≤ q) (c : ℕ → R) (h : ℕ) {m : ℕ}
    (j : Fin m) (d : Fin m → ℕ) : (sparseCircuit q c h j).degreeBound d ≤ q ^ h * d j := by
  cases h with
  | zero => simp [sparseCircuit, sparseTail, degreeBound]
  | succ h =>
      have hrec := degreeBound_sparseTail_succ q hq c h m 0 (Fin.snoc d (d j))
      simp only [Fin.snoc_last] at hrec
      have hmono : q ^ h * d j ≤ q ^ (h + 1) * d j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.le_succ h))
      exact (by simpa [sparseCircuit, degreeBound] using hrec : _ ≤ q ^ h * d j).trans hmono

/-! ### Attaching the bit-extraction circuits by a shared `let` prefix

The final circuit of Theorem 5.5 is `let b₀ = ext₀ in … let b_{t-1} = ext_{t-1} in (body)`, where
`body` is the arithmetized Boolean circuit reading the bits `b₀, …, b_{t-1}`. Because the `ext`
circuits are bound once and shared, the total size is `∑ size(ext k) + size(body)` — this is exactly
where the paper's `O(s + mh²)` (rather than `O(s · h)`) comes from. -/

/-- `bitLets ext t body` prefixes `body`, which lives in a scope of `m + t` wires, with `t`
`letIn`s binding the values of `ext 0, …, ext (t-1)`; wire `m + k` of `body`'s scope holds
`ext k`. -/
def bitLets {m : ℕ} (ext : ℕ → AlgCircuit R m) :
    (t : ℕ) → AlgCircuit R (m + t) → AlgCircuit R m
  | 0, body => body
  | t + 1, body => bitLets ext t (letIn (mapVar (Fin.castAdd t) (ext t)) body)

omit [CommRing R] in
theorem size_bitLets {m : ℕ} (ext : ℕ → AlgCircuit R m) (t : ℕ) :
    ∀ body : AlgCircuit R (m + t),
      (bitLets ext t body).size = (∑ k ∈ Finset.range t, (ext k).size) + body.size := by
  induction t with
  | zero => intro body; simp [bitLets]
  | succ t ih =>
      intro body
      rw [bitLets, ih, Finset.sum_range_succ]
      simp only [size, size_mapVar]
      omega

theorem eval_bitLets {m : ℕ} (ext : ℕ → AlgCircuit R m) (t : ℕ) :
    ∀ (body : AlgCircuit R (m + t)) (x : Fin m → R),
      (bitLets ext t body).eval x =
        body.eval (Fin.append x (fun k : Fin t => (ext (k : ℕ)).eval x)) := by
  induction t with
  | zero =>
      intro body x
      have : (Fin.append x (fun k : Fin 0 => (ext (k : ℕ)).eval x) : Fin (m + 0) → R) = x := by
        funext i
        simpa using (Fin.append_left x (fun k : Fin 0 => (ext (k : ℕ)).eval x) i).symm ▸ rfl
      rw [bitLets, this]
  | succ t ih =>
      intro body x
      rw [bitLets, ih]
      have hlow : (fun i => Fin.append x (fun k : Fin t => (ext (k : ℕ)).eval x)
          (Fin.castAdd t i)) = x := by
        funext i; exact Fin.append_left _ _ i
      have hext : (mapVar (Fin.castAdd t) (ext t)).eval
          (Fin.append x (fun k : Fin t => (ext (k : ℕ)).eval x)) = (ext t).eval x := by
        rw [eval_mapVar]; exact congrArg _ hlow
      have hsnoc : (Fin.snoc (Fin.append x (fun k : Fin t => (ext (k : ℕ)).eval x))
            ((ext t).eval x) : Fin (m + t + 1) → R) =
          Fin.append x (fun k : Fin (t + 1) => (ext (k : ℕ)).eval x) := by
        rw [show (fun k : Fin (t + 1) => (ext (k : ℕ)).eval x) =
            Fin.snoc (fun k : Fin t => (ext (k : ℕ)).eval x) ((ext t).eval x) by
          funext k; refine Fin.lastCases ?_ ?_ k <;> simp]
        exact (Fin.append_snoc _ _ _).symm
      rw [eval, hext, hsnoc]

omit [CommRing R] in
theorem degreeBound_bitLets {m : ℕ} (ext : ℕ → AlgCircuit R m) (t : ℕ) :
    ∀ (body : AlgCircuit R (m + t)) (d : Fin m → ℕ),
      (bitLets ext t body).degreeBound d =
        body.degreeBound (Fin.append d (fun k : Fin t => (ext (k : ℕ)).degreeBound d)) := by
  induction t with
  | zero =>
      intro body d
      have : (Fin.append d (fun k : Fin 0 => (ext (k : ℕ)).degreeBound d) : Fin (m + 0) → ℕ) =
          d := by
        funext i
        simpa using (Fin.append_left d (fun k : Fin 0 => (ext (k : ℕ)).degreeBound d) i).symm ▸ rfl
      rw [bitLets, this]
  | succ t ih =>
      intro body d
      rw [bitLets, ih]
      have hlow : (fun i => Fin.append d (fun k : Fin t => (ext (k : ℕ)).degreeBound d)
          (Fin.castAdd t i)) = d := by
        funext i; exact Fin.append_left _ _ i
      have hext : (mapVar (Fin.castAdd t) (ext t)).degreeBound
          (Fin.append d (fun k : Fin t => (ext (k : ℕ)).degreeBound d)) =
          (ext t).degreeBound d := by
        rw [degreeBound_mapVar]; exact congrArg _ hlow
      have hsnoc : (Fin.snoc (Fin.append d (fun k : Fin t => (ext (k : ℕ)).degreeBound d))
            ((ext t).degreeBound d) : Fin (m + t + 1) → ℕ) =
          Fin.append d (fun k : Fin (t + 1) => (ext (k : ℕ)).degreeBound d) := by
        rw [show (fun k : Fin (t + 1) => (ext (k : ℕ)).degreeBound d) =
            Fin.snoc (fun k : Fin t => (ext (k : ℕ)).degreeBound d) ((ext t).degreeBound d) by
          funext k; refine Fin.lastCases ?_ ?_ k <;> simp]
        exact (Fin.append_snoc _ _ _).symm
      rw [degreeBound, hext, hsnoc]

end AlgCircuit

/-! ## Theorem 5.5 -/

section Theorem55

variable {𝔹 𝔽 : Type*} [Field 𝔹] [Field 𝔽] [Fintype 𝔹] [Fintype 𝔽] [Algebra 𝔹 𝔽]

/-- In a field with exactly two elements, every element is `0` or `1`. (The paper's §5.2 fixes
`B = GF(2)`; we keep `B` abstract and assume only `|B| = 2`.) -/
theorem eq_zero_or_one_of_card_two (hq : Fintype.card 𝔹 = 2) (a : 𝔹) : a = 0 ∨ a = 1 := by
  classical
  have huniv : ({0, 1} : Finset 𝔹) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair (zero_ne_one), hq])
  have ha : a ∈ ({0, 1} : Finset 𝔹) := huniv ▸ Finset.mem_univ a
  simpa using ha

variable [DecidableEq 𝔹]

omit [Fintype 𝔽] in
/-- The paper's `bit : F → {0,1,⊥}` read backwards: for `|B| = 2`, the image in `F` of a "bit" of
`B` is `boolVal` of the Boolean "is it nonzero?". -/
theorem algebraMap_eq_boolVal (hq : Fintype.card 𝔹 = 2) (a : 𝔹) :
    algebraMap 𝔹 𝔽 a = boolVal 𝔽 (decide (a ≠ 0)) := by
  rcases eq_zero_or_one_of_card_two hq a with rfl | rfl <;> simp [boolVal]

omit [DecidableEq 𝔹] in
/-- **Proposition 5.1's bit-extraction corollary** (`exists_unique_sparsePolyMap_eq_coord`),
restated for an arbitrary basis of `H` indexed by `Fin h` rather than by
`Fin (Module.finrank B H)`: the `k`-th coordinate functional of `H` agrees on `H` with the sparse
polynomial `x ↦ ∑_{i<h} c_i x^{q^i}`. -/
theorem exists_sparse_coord {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H)
    (k : Fin h) : ∃ c : Fin h → 𝔽, ∀ y : H,
      ∑ i, c i * (y : 𝔽) ^ (Fintype.card 𝔹) ^ (i : ℕ) = algebraMap 𝔹 𝔽 (bs.repr y k) := by
  classical
  have hfr : Module.finrank 𝔹 H = h := by
    rw [Module.finrank_eq_card_basis bs, Fintype.card_fin]
  set e : Fin (Module.finrank 𝔹 H) ≃ Fin h := finCongr hfr with he
  obtain ⟨c, hc⟩ :=
    (exists_unique_sparsePolyMap_eq_coord H (bs.reindex e.symm) (e.symm k)).exists
  refine ⟨fun i => c (e.symm i), fun y => ?_⟩
  have hval := congrArg (fun f : H →ₗ[𝔹] 𝔽 => f y) hc
  simp only [sparsePolyMap_apply, LinearMap.coe_comp, Function.comp_apply,
    Algebra.linearMap_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hval
  rw [← hval]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (Equiv.sum_comp e.symm (fun j => c j * (y : 𝔽) ^ (Fintype.card 𝔹) ^ (j : ℕ)))
  simp [he]

/-- **The map `bin : H^m → {0,1}^{mh}`** of §5.2: `bin(x₁,…,x_m)` is the concatenation of the
coordinate vectors of the `x_j` in the chosen basis `e₁,…,e_h` of `H`; bit `i` of the concatenation
belongs to component `i / h` and is coordinate `i % h` of it. Since `|B| = 2` in the application, a
coordinate is a bit: `true` iff it is nonzero. -/
noncomputable def binBool {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H) {m : ℕ}
    (x : Fin m → H) (i : Fin (m * h)) : Bool :=
  decide (bs.repr (x i.divNat) i.modNat ≠ 0)

/-- **Theorem 5.5** (§5.2, *Efficient Algebraic Computation*). Let `B ⊆ F` be finite fields
with `|B| = 2`, let `H ⊆ F` be an `h`-dimensional `B`-subspace with basis `bs`, and let `bin` be the
resulting binary encoding `H^m → {0,1}^{mh}`. Then any Boolean function computed by a circuit `C`
of size `s` and depth `d` is computed, through `bin`, by an `F`-algebraic circuit `C'` of size
`4s + mh(9h+2) = O(s + mh²)` whose polynomial has total degree at most `|H|·2^d`.

The construction is exactly the paper's: extract each of the `mh` bits with the sparse polynomial
of Proposition 5.1 (`exists_sparse_coord`, realized as the `O(h)`-gate circuit `sparseCircuit`),
bind those `mh` values with a shared `let` prefix (`bitLets`), and run the gate-by-gate
arithmetization (`arithmetize`) of `C` on them.

`size`, `degreeBound` and `depth` are computed from the circuit terms by structural recursion,
and `poly` is the `MvPolynomial` computed by `C'` (`AlgCircuit.eval_poly`). The paper's
`bit(f̂(x)) = f(bin(x))` is the third conjunct, with the `{0,1} ⊆ F` identification made explicit
by `boolVal`. -/
theorem theorem5_5 (hq : Fintype.card 𝔹 = 2) (H : Submodule 𝔹 𝔽) {h : ℕ}
    (bs : Module.Basis (Fin h) 𝔹 H) (m : ℕ) (C : BoolCircuit (m * h)) :
    ∃ C' : AlgCircuit 𝔽 m,
      C'.size ≤ 4 * C.size + m * h * (9 * h + 2) ∧
        C'.poly.totalDegree ≤ Nat.card H * 2 ^ C.depth ∧
        ∀ x : Fin m → H, C'.eval (fun j => (x j : 𝔽)) = boolVal 𝔽 (C.eval (binBool bs x)) := by
  classical
  have hq1 : 1 ≤ Fintype.card 𝔹 := Fintype.card_pos
  -- Proposition 5.1, applied to each of the `h` coordinate functionals of `H`.
  choose cf hcf using fun k : Fin h => exists_sparse_coord bs k
  -- The `N`-indexed coefficient table and the `mh` bit-extraction circuits.
  set cfN : ℕ → ℕ → 𝔽 := fun k i =>
    if hk : k < h then (if hi : i < h then cf ⟨k, hk⟩ ⟨i, hi⟩ else 0) else 0 with hcfN
  set ext : ℕ → AlgCircuit 𝔽 m := fun b =>
    if hj : b / h < m then AlgCircuit.sparseCircuit (Fintype.card 𝔹) (cfN (b % h)) h ⟨b / h, hj⟩
    else AlgCircuit.const 0 with hextdef
  refine ⟨AlgCircuit.bitLets ext (m * h)
    (AlgCircuit.mapVar (Fin.natAdd m) (arithmetize 𝔽 C)), ?_, ?_, ?_⟩
  · -- **Size**: `∑_{bits} O(qh) + 4·s`.
    rw [AlgCircuit.size_bitLets, AlgCircuit.size_mapVar]
    have hb : ∀ b ∈ Finset.range (m * h),
        (ext b).size ≤ h * (2 * Fintype.card 𝔹 + 5) + 2 := by
      intro b _
      by_cases hj : b / h < m
      · simp [hextdef, hj, AlgCircuit.size_sparseCircuit]
      · simp only [hextdef, dite_eq_right hj, AlgCircuit.size]
        omega
    have hsum : ∑ b ∈ Finset.range (m * h), (ext b).size ≤
        m * h * (h * (2 * Fintype.card 𝔹 + 5) + 2) :=
      (Finset.sum_le_sum hb).trans (by simp [Finset.sum_const, Finset.card_range])
    have harith : (arithmetize 𝔽 C).size ≤ 4 * C.size := size_arithmetize_le 𝔽 C
    have hqval : h * (2 * Fintype.card 𝔹 + 5) + 2 = 9 * h + 2 := by rw [hq]; ring
    rw [hqval] at hsum
    omega
  · -- **Degree**: `|H| · 2^d`.
    refine (AlgCircuit.totalDegree_poly_le _).trans ?_
    rw [AlgCircuit.degreeBound_bitLets, AlgCircuit.degreeBound_mapVar]
    have hbits : ∀ k : Fin (m * h),
        ((Fin.append (fun _ => 1)
          (fun k : Fin (m * h) => (ext (k : ℕ)).degreeBound fun _ => 1)) ∘ Fin.natAdd m) k ≤
            Fintype.card 𝔹 ^ h * 2 ^ (0 : ℕ) := by
      intro k
      simp only [Function.comp_apply, Fin.append_right, pow_zero, mul_one]
      by_cases hj : (k : ℕ) / h < m
      · simpa [hextdef, hj] using
          AlgCircuit.degreeBound_sparseCircuit_le (Fintype.card 𝔹) hq1 (cfN ((k : ℕ) % h)) h
            (⟨(k : ℕ) / h, hj⟩ : Fin m) (fun _ => 1)
      · simp [hextdef, hj, AlgCircuit.degreeBound]
    have hmain :=
      degreeBound_arithmetize_le 𝔽 C _ (fun _ => 0) (Fintype.card 𝔹 ^ h) hbits
    have hcard : Nat.card H = Fintype.card 𝔹 ^ h := by
      have : Fintype H := Fintype.ofFinite H
      have hfr : Module.finrank 𝔹 H = h := by
        rw [Module.finrank_eq_card_basis bs, Fintype.card_fin]
      rw [Nat.card_eq_fintype_card, ← hfr]
      exact Module.card_eq_pow_finrank
    rw [hcard]
    simpa [BoolCircuit.depth] using hmain
  · -- **Correctness on `H^m`**.
    intro x
    rw [AlgCircuit.eval_bitLets, AlgCircuit.eval_mapVar]
    refine eval_arithmetize 𝔽 C (binBool bs x) _ ?_
    intro k
    have hh : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h0 | hpos
      · subst h0; exact absurd k.isLt (by simp)
      · exact hpos
    have hklt : (k : ℕ) < h * m := lt_of_lt_of_le k.isLt (le_of_eq (Nat.mul_comm m h))
    have hkm : (k : ℕ) / h < m := Nat.div_lt_of_lt_mul hklt
    have hkh : (k : ℕ) % h < h := Nat.mod_lt _ hh
    have hdiv : k.divNat = (⟨(k : ℕ) / h, hkm⟩ : Fin m) := rfl
    have hmod : k.modNat = (⟨(k : ℕ) % h, hkh⟩ : Fin h) := rfl
    simp only [Function.comp_apply, Fin.append_right, hextdef, dite_eq_left hkm,
      AlgCircuit.eval_sparseCircuit]
    have hsum : ∑ i ∈ Finset.range h, cfN ((k : ℕ) % h) i *
          ((x (⟨(k : ℕ) / h, hkm⟩ : Fin m) : 𝔽)) ^ (Fintype.card 𝔹) ^ i =
        ∑ i : Fin h, cf ⟨(k : ℕ) % h, hkh⟩ i *
          ((x (⟨(k : ℕ) / h, hkm⟩ : Fin m) : 𝔽)) ^ (Fintype.card 𝔹) ^ (i : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => cfN ((k : ℕ) % h) i *
          ((x (⟨(k : ℕ) / h, hkm⟩ : Fin m) : 𝔽)) ^ (Fintype.card 𝔹) ^ i) h]
      exact Finset.sum_congr rfl fun i _ => by simp [hcfN, hkh, i.isLt]
    rw [hsum, hcf ⟨(k : ℕ) % h, hkh⟩ (x ⟨(k : ℕ) / h, hkm⟩),
      algebraMap_eq_boolVal (𝔽 := 𝔽) hq]
    simp [binBool, hdiv, hmod]

/-- **Theorem 5.5, in the paper's own phrasing**: "there exists a polynomial `f̂ : 𝔽^m → 𝔽` of
degree at most `|H|·2^d`, computable by an `𝔽`-algebraic circuit `C'` of size `O(s + mh²)`, such
that `∀ (x₁,…,x_m) ∈ H^m`, `bit(f̂(x₁,…,x_m)) = f(bin(x₁,…,x_m))`". This is `theorem5_5` with the
polynomial rather than the circuit's evaluation function put in front, using
`AlgCircuit.eval_poly`. -/
theorem theorem5_5_poly (hq : Fintype.card 𝔹 = 2) (H : Submodule 𝔹 𝔽) {h : ℕ}
    (bs : Module.Basis (Fin h) 𝔹 H) (m : ℕ) (C : BoolCircuit (m * h)) :
    ∃ (C' : AlgCircuit 𝔽 m) (fhat : MvPolynomial (Fin m) 𝔽),
      fhat = C'.poly ∧
        C'.size ≤ 4 * C.size + m * h * (9 * h + 2) ∧
        fhat.totalDegree ≤ Nat.card H * 2 ^ C.depth ∧
        ∀ x : Fin m → H, MvPolynomial.eval (fun j => (x j : 𝔽)) fhat =
          boolVal 𝔽 (C.eval (binBool bs x)) := by
  obtain ⟨C', hsize, hdeg, heval⟩ := theorem5_5 hq H bs m C
  exact ⟨C', C'.poly, rfl, hsize, hdeg, fun x => (AlgCircuit.eval_poly C' _).trans (heval x)⟩

end Theorem55

/-! ## Sanity checks

`size`, `depth` and `eval` are ordinary computable functions of the circuit term, so the model can
be checked by evaluation. The last two examples exhibit the sharing the model was designed for: a
circuit of `92` gates computing a polynomial of degree at most `2^10`. -/

section Examples

/-- `x₀ ∧ ¬x₁`, as a circuit. -/
private def testCircuit : BoolCircuit 2 :=
  .and (.var 0) (.not (.var 1))

example : testCircuit.size = 4 := rfl
example : testCircuit.depth = 2 := rfl
example : testCircuit.eval ![true, true] = false := rfl
example : testCircuit.eval ![true, false] = true := rfl
example : (arithmetize ℚ testCircuit).eval ![1, 0] = 1 := by
  norm_num [testCircuit, arithmetize, AlgCircuit.eval, boolVal]

/-- The bit extractor for `h = 10` over `𝔹 = GF(2)`: `92` gates. -/
example : (AlgCircuit.sparseCircuit (R := ℚ) 2 (fun _ => 1) 10 (0 : Fin 1)).size = 92 := by
  rw [AlgCircuit.size_sparseCircuit]

/-- …computing a polynomial of degree at most `2 ^ 10`. -/
example : (AlgCircuit.sparseCircuit (R := ℚ) 2 (fun _ => 1) 10 (0 : Fin 1)).degreeBound
    (fun _ => 1) ≤ 2 ^ 10 := by
  simpa using AlgCircuit.degreeBound_sparseCircuit_le (R := ℚ) 2 (by norm_num) (fun _ => 1) 10
    (0 : Fin 1) (fun _ => 1)

end Examples

end
end PCP.BGHSV05
