import Mathlib
import PCP.BGHSV05.Coloring.DeBruijnGraph
import PCP.BGHSV05.Arithmetization

/-!
# §6 Algebraic Constraint Satisfaction Problems

This file formalizes **Definition 6.1** (`UniAlgCSP`, the Univariate Algebraic CSP) and
**Definition 6.3** (`MultiAlgCSP`, the Multivariate Algebraic CSP) of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*
(§6). Both problems arithmetize the Generalized de Bruijn Graph Coloring problem of §4
(`PCP.BGHSV05.GeneralizedDeBruijnGraphColoring`, in `PCP.BGHSV05.Coloring.DeBruijnGraph`) into
an algebraic constraint satisfaction problem: the univariate one is the input to the
Ben-Sasson–Sudan [BS05]-style PCP construction (Theorem 2.5) and the multivariate one to the
[BGH⁺04a]-style construction (Theorem 2.6).

**Theorems 6.2 and 6.4** (universality of these two CSPs, i.e. that bounded halting reduces to
them via the identity map) are not proved here; `PCP.BGHSV05.CSP.Universality` assembles parts of
them from Theorem 4.4 (`PCP.BGHSV05.Coloring.DeBruijnEmbedding`) and Theorem 5.5
(`PCP.BGHSV05.Arithmetization`). This file states Definitions 6.1 and 6.3 as Lean structures
against which Theorems 6.2/6.4 can be stated.

## Modeling notes

Both structures contain a base field `𝔹` (standing for the field the paper measures dimensions
against, `GF(2)` throughout §6; `𝔹` is kept as a generic finite field here, following the
`𝔹 ⊆ 𝔽` convention of `PCP.BGHSV05.LinearMaps` for §5.1's sparse polynomials) together with the
extension field `𝔽 = 𝔽_t`. Concretely, we use `[Field 𝔹] [Fintype 𝔹] [Field 𝔽] [Algebra 𝔹 𝔽]`,
and `𝔹`-linear subspaces of `𝔽` are `Submodule 𝔹 𝔽`.

* **The field family `𝔽_t = GF(2^f)`** (item 1 of both definitions) is modeled as an
  abstract field `𝔽` with `Algebra 𝔹 𝔽`; the precise exponent `f` (`= t + O(log t)` for
  `UniAlgCSP`, `= ⌈(t+3)/m⌉ + α log₂ t` for `MultiAlgCSP`) and the "specified by an irreducible
  polynomial of degree `f`" data are omitted, since no statement in this file uses the value of
  `f` (only the dimension `h` of `H_t`, which is a field). The constant `α` from both definitions'
  preambles is omitted for the same reason: it appears only inside asymptotic bounds (the
  field-size formula, and `MultiAlgCSP`'s degree bound on `T_i`) that the structures do not
  record (see the next bullet).
* **"Specified by an algebraic circuit"** (Definition 6.1's constraint polynomial `C_t`, item 4;
  Definition 6.3's type-assignment polynomials `T_i`, item 4, and constraint polynomials `ψ_t`,
  item 5) is modeled literally: these fields are `AlgCircuit`s (`PCP.BGHSV05.Arithmetization`),
  de Bruijn-indexed straight-line programs over `𝔽` whose `size`, `degreeBound` and computed
  `MvPolynomial` (`AlgCircuit.poly`) are all computed from the term by structural recursion. So the
  parameters are circuits, not arbitrary functions, and a size or degree claim about a particular
  instance is a claim about that circuit. `ψ_t : 𝔽^4 → 𝔽^2` is modeled as two circuits
  `Fin 2 → AlgCircuit 𝔽 4`, one per output coordinate, since `AlgCircuit` has a single output wire.

  The accompanying numeric clauses are not structure fields: the `poly(t)` size bounds, the
  `2^{f-10}`/constant per-variable degree bounds on `C_t` (item 4 of Definition 6.1), the
  `t^{α-1}·2^h` degree bound on `T_i` and the constant degree `κ` of `ψ_t` (items 4–5 of
  Definition 6.3). Stating them as fields would require fixing the constants `α`, `f` and the
  implicit `poly(·)`, which the paper leaves unspecified; such bounds are instead theorems about
  `AlgCircuit.size` and `AlgCircuit.degreeBound`/`(AlgCircuit.poly _).totalDegree` of particular
  circuits (see `PCP.BGHSV05.CSP.Universality`).
* **The extraction function `f_extract`** is not circuit-specified in the paper (Definition 6.1
  item 7 and Definition 6.3 item 6 both say "specified by a polynomial-time procedure"), so it
  is a plain function `𝔽 → Option Bool`, with no efficiency requirement; likewise the maps `I_t`.
* **The degree bound on the sought assignment polynomial(s) `A`** (`≤ 2^h` for `UniAlgCSP`,
  `≤ m·2^h` per coordinate for `MultiAlgCSP`) is part of the definition of a solution, so it is
  stated exactly, using `Polynomial.natDegree`/`MvPolynomial.totalDegree`.
* **The affine subspace `S_t ⊆ H_t`** (`UniAlgCSP`, item 5) is modeled as an explicit
  offset-plus-linear-part pair `(Soffset, Slin)` with `Soffset ∈ H_t` and `Slin ≤ H_t`, rather than
  via Mathlib's `AffineSubspace`: membership is the predicate `fun x => x - Soffset ∈ Slin`.
* **The bijection `I_t`** (item 6 of `UniAlgCSP`) is modeled as an `Equiv` onto the subtype of
  `S_t`. For `MultiAlgCSP` the map `I_t` is an injective map into `H_t^m` (next bullet).
* **Definition 6.3's item 7 says `I_t : [2^t] → H_t`, not `H_t^m`.** This is a typo or elision
  in the paper: condition (2) evaluates `A_0`, an `m`-variate polynomial, at `I_t(k)`, which only
  type-checks if `I_t(k) : 𝔽^m`. We therefore model `I_t` as an injective map into `H_t^m`; its
  image is the set of input locations, and injectivity is all the acceptance predicate uses. An
  equivalence onto all of `H_t^m` would be impossible in general, since with the padding
  `t+3 ≤ m·h` the set `H_t^m` usually has more than `2^t` points.
* **The affine maps `Γ_{i,b} : 𝔽_t^m → 𝔽_t^m`** (`MultiAlgCSP`, item 3) mirror
  `deBruijnSucc0`/`deBruijnSucc1` and `flipBit`/`deBruijnFlipIndex` of Definition 4.1
  (`PCP.BGHSV05.Coloring.DeBruijnGraph`), lifted from `Bool`-string vertices to `m`-tuples of
  `H_t`-elements: `Γ_{i,0}` is the identity (`MultiAlgCSP.Gamma0`); `Γ_{i,1}`
  (`MultiAlgCSP.Gamma1`) flips bit `i mod (t+3)` of the concatenation of `m` length-`h` blocks
  (one block per coordinate, each block being that coordinate's `𝔹`-coefficient vector in the
  basis `basis` of `H_t`, following Definition 6.3's "specified by a basis" convention for `H_t`,
  item 2). The graph index is taken modulo `t+3`, as `deBruijnFlipIndex` does; the field
  `hcover : t+3 ≤ m·h` makes this location valid in the concatenated block. Since `Γ_{i,1}` is
  only applied to points of `H_t^m` (condition (1) of Definition 6.3 quantifies over
  `x ∈ H_t^m`), its behaviour off `H_t^m` is irrelevant; it leaves such `x` unchanged, so that the
  map has the paper's type `𝔽^m → 𝔽^m`. The fields `hh_pos : 0 < h` and `hcover` ensure the
  bit-decomposition has room for the flipped bit; for `h = ⌈(t+3)/m⌉` with `m > 0` both hold.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## §6.1 Univariate Algebraic CSP (Definition 6.1) -/

/-- **Definition 6.1** (Univariate Algebraic CSP `UniAlgCSP_t`), of size `t` with `d` neighborhood
maps: the seven fixed parameters. See the module docstring for how the elided constant `α` and the
"specified by a circuit/procedure of size/time `poly(t)`" efficiency clauses are (not) modeled. -/
structure UniAlgCSP (t d : ℕ) where
  /-- The base field `𝔹` (standing for `GF(2)`; see the module docstring). -/
  𝔹 : Type
  [instField𝔹 : Field 𝔹]
  [instFintype𝔹 : Fintype 𝔹]
  /-- (1) The field family `𝔽_t = GF(2^f)`. -/
  𝔽 : Type
  [instField𝔽 : Field 𝔽]
  [instFintype𝔽 : Fintype 𝔽]
  [instAlgebra𝔹𝔽 : Algebra 𝔹 𝔽]
  /-- (2) The linear space `H_t ⊆ 𝔽_t`. -/
  H : Submodule 𝔹 𝔽
  /-- (2) Its dimension `h = t + O(1)`. -/
  h : ℕ
  /-- (2) A basis of `H_t` witnessing its dimension `h` ("each specified by a basis that spans
  it"). -/
  basis : Module.Basis (Fin h) 𝔹 H
  /-- (3) The slopes `a_i` of the `d` affine neighborhood maps `ℓ^i_t(x) = a_i x + b_i`. -/
  slope : Fin d → 𝔽
  /-- (3) The offsets `b_i` of the `d` affine neighborhood maps. -/
  offset : Fin d → 𝔽
  /-- (4) The constraint polynomial `C_t : 𝔽_t^{d+1} → 𝔽_t`, "specified by an algebraic circuit":
  an `AlgCircuit` on `d+1` input wires. The size and degree clauses of item 4 are not fields (see
  the module docstring). -/
  C : AlgCircuit 𝔽 (d + 1)
  /-- (5) The offset of the affine subspace `S_t = Soffset + Slin ⊆ H_t`. -/
  Soffset : 𝔽
  /-- (5) The linear part of `S_t`. -/
  Slin : Submodule 𝔹 𝔽
  hSoffset_mem : Soffset ∈ H
  hSlin_le : Slin ≤ H
  /-- (5) A basis of `Slin` witnessing `S_t`'s dimension `t` ("each specified by a basis and an
  offset"). -/
  Sbasis : Module.Basis (Fin t) 𝔹 Slin
  /-- (6) The bijection `I_t : [2^t] → S_t`. -/
  I : Fin (2 ^ t) ≃ {x : 𝔽 // x - Soffset ∈ Slin}
  /-- (7) The extraction function `f_extract : 𝔽_t → {0,1} ∪ {⊥}` (`none` standing for `⊥`). -/
  extract : 𝔽 → Option Bool

namespace UniAlgCSP

attribute [instance] instField𝔹 instFintype𝔹 instField𝔽 instFintype𝔽 instAlgebra𝔹𝔽

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- (3) The neighborhood map `ℓ^i_t(x) = a_i x + b_i`. -/
def neighborhood (i : Fin d) (x : P.𝔽) : P.𝔽 := P.slope i * x + P.offset i

/-- The argument vector `(x, A(ℓ^1_t(x)), …, A(ℓ^d_t(x)))` fed to the constraint polynomial `C_t`
in condition (1) of Definition 6.1. -/
def evalArgs (A : Polynomial P.𝔽) (x : P.𝔽) : Fin (d + 1) → P.𝔽 :=
  Fin.cons x (fun i => A.eval (P.neighborhood i x))

/-- Condition (1) of Definition 6.1: the assignment polynomial `A` satisfies the constraint
polynomial `C_t` on all of `H_t`. The constraint circuit is *evaluated* (`AlgCircuit.eval`); see
`satisfiesConstraint_iff_poly` for the equivalent phrasing in terms of the `MvPolynomial` it
computes, which is the form Definition 6.1's degree clause talks about. -/
def SatisfiesConstraint (A : Polynomial P.𝔽) : Prop :=
  ∀ x ∈ P.H, P.C.eval (P.evalArgs A x) = 0

/-- Condition (1), phrased against the *polynomial* `C_t` computes rather than the circuit's
evaluation function (`AlgCircuit.eval_poly`). -/
lemma satisfiesConstraint_iff_poly (A : Polynomial P.𝔽) :
    P.SatisfiesConstraint A ↔ ∀ x ∈ P.H, MvPolynomial.eval (P.evalArgs A x) P.C.poly = 0 := by
  simp only [SatisfiesConstraint, AlgCircuit.eval_poly]

/-- Condition (2) of Definition 6.1: `A` is consistent with the input `y : Fin K → Bool`
(`K ≤ 2^t`), via `f_extract ∘ A ∘ I_t`. -/
def ConsistentWithInput (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) (A : Polynomial P.𝔽) : Prop :=
  ∀ k : Fin K, P.extract (A.eval (P.I ⟨k.1, lt_of_lt_of_le k.isLt hK⟩).1) = some (y k)

/-- **Definition 6.1**: the assignment polynomial `A` (of degree at most `2^h`) satisfies the
`UniAlgCSP_t` instance `P` on input `y`. -/
def Satisfies (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) (A : Polynomial P.𝔽) : Prop :=
  A.natDegree ≤ 2 ^ P.h ∧ P.SatisfiesConstraint A ∧ P.ConsistentWithInput K hK y A

/-- **Definition 6.1** (the decision problem): `P` accepts `y` when some assignment polynomial
satisfies `P` on input `y`. -/
def Accepts (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) : Prop :=
  ∃ A : Polynomial P.𝔽, P.Satisfies K hK y A

end UniAlgCSP

/-! ## §6.2 Multivariate Algebraic CSP (Definition 6.3) -/

/-- **Definition 6.3** (Multivariate Algebraic CSP `MultiAlgCSP_{t,m}`), of dimension `m` and size
`t`: the seven fixed parameters. See the module docstring for how the elided constant `α`, the
"specified by a circuit/procedure of size/time `poly(t)`" efficiency clauses, and the affine maps'
bit-flip encoding are modeled. -/
structure MultiAlgCSP (m t : ℕ) where
  /-- The base field `𝔹` (standing for `GF(2)`; see the module docstring). -/
  𝔹 : Type
  [instField𝔹 : Field 𝔹]
  [instFintype𝔹 : Fintype 𝔹]
  /-- (1) The field family `𝔽_t = GF(2^f)`. -/
  𝔽 : Type
  [instField𝔽 : Field 𝔽]
  [instAlgebra𝔹𝔽 : Algebra 𝔹 𝔽]
  /-- (2) The `GF(2)`-linear space `H_t ⊆ 𝔽_t`. -/
  H : Submodule 𝔹 𝔽
  /-- (2) Its dimension `h = ⌈(t+3)/m⌉`. -/
  h : ℕ
  hh_pos : 0 < h
  /-- The padding condition: the `t+3` graph bits fit into `m` blocks of `h` bits. -/
  hcover : t + 3 ≤ m * h
  /-- (2) A basis of `H_t`, doubling as the "binary representation" used by the affine maps
  `Γ_{i,b}` (item 3) to identify which bit they flip. -/
  basis : Module.Basis (Fin h) 𝔹 H
  /-- (4) The type-assignment polynomials `T_i : 𝔽^m → 𝔽`, `i = 0, …, (t+3)² - 1`, "specified by
  algebraic circuits": `AlgCircuit`s on `m` input wires (see the module docstring). -/
  T : Fin ((t + 3) ^ 2) → AlgCircuit 𝔽 m
  /-- (5) The constraint polynomials `ψ_t : 𝔽^4 → 𝔽^2`, "specified by an algebraic circuit": one
  `AlgCircuit` on `4` input wires per output coordinate. -/
  ψ : Fin 2 → AlgCircuit 𝔽 4
  /-- (6) The extraction function `f_extract : 𝔽_t → {0,1} ∪ {⊥}`. -/
  extract : 𝔽 → Option Bool
  /-- (7) The injective input-location map `I_t : [2^t] ↪ H_t^m` (the module docstring explains
  why this targets `H_t^m` rather than the paper's literal `H_t`). -/
  I : Fin (2 ^ t) → {x : Fin m → 𝔽 // ∀ j, x j ∈ H}
  I_injective : Function.Injective I

namespace MultiAlgCSP

attribute [instance] instField𝔹 instFintype𝔹 instField𝔽 instAlgebra𝔹𝔽

variable {m t : ℕ} [NeZero m] (P : MultiAlgCSP m t)

/-- The `(coordinate, within-coordinate-bit)` location flipped by `Γ_{i,1}`: bit `i mod (t+3)` of
the concatenation of `m` blocks of `h` bits, one block per coordinate — the field-vector analogue
of `deBruijnFlipIndex` (Definition 4.1), with the unused padded block positions left untouched. -/
def flipLoc (i : ℕ) : Fin m × Fin P.h :=
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmh : 0 < m * P.h := Nat.mul_pos hm P.hh_pos
  have hgraph : 0 < t + 3 := by omega
  have hj0 : i % (t + 3) < t + 3 := Nat.mod_lt _ hgraph
  have hj : i % (t + 3) < m * P.h := hj0.trans_le P.hcover
  (⟨i % (t + 3) / P.h, (Nat.div_lt_iff_lt_mul P.hh_pos).mpr hj⟩,
   ⟨i % (t + 3) % P.h, Nat.mod_lt _ P.hh_pos⟩)

@[simp] theorem flipLoc_encode (i : ℕ) :
    let loc := P.flipLoc i
    loc.1.val * P.h + loc.2.val = i % (t + 3) := by
  change (i % (t + 3) / P.h) * P.h + i % (t + 3) % P.h = i % (t + 3)
  simpa [Nat.mul_comm] using Nat.div_add_mod (i % (t + 3)) P.h

theorem flipLoc_encode_eq_deBruijnFlipIndex
    (i : Fin ((t + 3) ^ 2)) :
    let loc := P.flipLoc i.val
    loc.1.val * P.h + loc.2.val = (deBruijnFlipIndex (k := t + 3) i).val := by
  change (let loc := P.flipLoc i.val; loc.1.val * P.h + loc.2.val) =
    i.val % (t + 3)
  exact P.flipLoc_encode i.val

/-- Flip bit `b : Fin h` of `x`'s `basis`-coefficient representation, if `x ∈ H_t`; leave `x`
unchanged otherwise. `Γ_{i,1}` (below) is only evaluated on points of `H_t^m` (condition (1) of
Definition 6.3 quantifies over `x ∈ H_t^m`); the value off `H_t` only makes the map total with the
paper's signature `𝔽 → 𝔽`. -/
def flipHBit (b : Fin P.h) (x : P.𝔽) : P.𝔽 := by
  classical
  exact if hx : x ∈ P.H then
    (P.basis.equivFun.symm
      (Function.update (P.basis.equivFun ⟨x, hx⟩) b (1 - P.basis.equivFun ⟨x, hx⟩ b))).1
  else x

/-- (3) `Γ_{i,0}`: the identity map. -/
def Gamma0 (_ : Fin ((t + 3) ^ 2)) (x : Fin m → P.𝔽) : Fin m → P.𝔽 := x

/-- (3) `Γ_{i,1}`: flips the bit of `x` at location `flipLoc i` (see the module docstring). -/
def Gamma1 (i : Fin ((t + 3) ^ 2)) (x : Fin m → P.𝔽) : Fin m → P.𝔽 :=
  Function.update x (P.flipLoc i.1).1 (P.flipHBit (P.flipLoc i.1).2 (x (P.flipLoc i.1).1))

/-- Condition (1) of Definition 6.3: the assignment polynomials `A = {A_i}` satisfy the
constraint polynomials `ψ_t`, i.e. `ψ_t(T_i(x), A_i(x), A_{i+1}(Γ_{i,0}(x)), A_{i+1}(Γ_{i,1}(x)))
= (0,0)` for all `i` and all `x ∈ H_t^m`. -/
def SatisfiesConstraint (A : Fin ((t + 3) ^ 2) → (Fin m → P.𝔽) → P.𝔽) : Prop :=
  ∀ (i : Fin ((t + 3) ^ 2)) (x : Fin m → P.𝔽), (∀ j, x j ∈ P.H) → ∀ o : Fin 2,
    (P.ψ o).eval ![(P.T i).eval x, A i x, A (i + 1) (P.Gamma0 i x), A (i + 1) (P.Gamma1 i x)] = 0

/-- Condition (1), phrased against the *polynomials* `ψ_t` and `T_i` compute rather than the
circuits' evaluation functions (`AlgCircuit.eval_poly`). -/
lemma satisfiesConstraint_iff_poly (A : Fin ((t + 3) ^ 2) → (Fin m → P.𝔽) → P.𝔽) :
    P.SatisfiesConstraint A ↔
      ∀ (i : Fin ((t + 3) ^ 2)) (x : Fin m → P.𝔽), (∀ j, x j ∈ P.H) → ∀ o : Fin 2,
        MvPolynomial.eval
            ![MvPolynomial.eval x (P.T i).poly, A i x, A (i + 1) (P.Gamma0 i x),
              A (i + 1) (P.Gamma1 i x)]
            (P.ψ o).poly = 0 := by
  simp only [SatisfiesConstraint, AlgCircuit.eval_poly]

/-- Condition (2) of Definition 6.3: `A` is consistent with the input `y : Fin K → Bool`
(`K ≤ 2^t`), via `f_extract ∘ A_0 ∘ I_t`. -/
def ConsistentWithInput (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (A : Fin ((t + 3) ^ 2) → (Fin m → P.𝔽) → P.𝔽) : Prop :=
  ∀ k : Fin K, P.extract (A 0 (P.I ⟨k.1, lt_of_lt_of_le k.isLt hK⟩).1) = some (y k)

/-- **Definition 6.3**: the assignment polynomials `A = {A_i}`, each `m`-variate of degree at
most `m · 2^h`, satisfy the `MultiAlgCSP_{t,m}` instance `P` on input `y`. -/
def Satisfies (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (A : Fin ((t + 3) ^ 2) → MvPolynomial (Fin m) P.𝔽) : Prop :=
  (∀ i, (A i).totalDegree ≤ m * 2 ^ P.h) ∧
    P.SatisfiesConstraint (fun i x => MvPolynomial.eval x (A i)) ∧
    P.ConsistentWithInput K hK y (fun i x => MvPolynomial.eval x (A i))

/-- **Definition 6.3** (the decision problem): `P` accepts `y` when some family of assignment
polynomials satisfies `P` on input `y`. -/
def Accepts (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) : Prop :=
  ∃ A : Fin ((t + 3) ^ 2) → MvPolynomial (Fin m) P.𝔽, P.Satisfies K hK y A

end MultiAlgCSP

end
end
end PCP.BGHSV05
