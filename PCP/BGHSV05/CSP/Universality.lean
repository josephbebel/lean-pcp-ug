import PCP.BGHSV05.CSP.Basic
import PCP.BGHSV05.FieldCSP.ConstraintTable
import PCP.BGHSV05.Coloring.DeBruijnEmbedding
import PCP.BGHSV05.CSP.FixedAffine
import PCP.BGHSV05.CSP.ConcreteFrame
import PCP.BGHSV05.CSP.AffineCovariance
import PCP.BGHSV05.CSP.FieldChoice
import PCP.BGHSV05.CSP.AffineInput
import PCP.BGHSV05.CSP.ColorConstraint
import PCP.BGHSV05.ConstraintCircuit.PolynomialCompiler
import PCP.BGHSV05.CSP.LowPowerCarrier
import PCP.BGHSV05.ConstraintCircuit.ColoringPredicate
import PCP.BGHSV05.MainConstruct.BundleEncoding

/-!
# Universality of the algebraic CSPs (§6)

This module proves Theorems 6.2 and 6.4 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Short PCPs Verifiable in Polylogarithmic Time*: bounded halting of a fixed machine reduces, by the
identity map on `(y, t)`, to the univariate and multivariate algebraic constraint satisfaction
problems of Definitions 6.1 and 6.3. It combines the de Bruijn coloring embedding and the §5.5
low-degree extension with explicit Boolean-circuit interpolation.

## Main results

* `BoolCircuit.mapVar` and `BoolCircuit.ofFun`, including the exact
  `10 · 2^n - 9` size and depth bound `4n+1`;
* `hOfBits` and `binBool_hOfBits`, showing that every binary pattern is
  represented inside the two-element subfield encoding;
* `exists_algCircuit_of_boolCircuit` and
  `exists_algCircuit_of_finFun_on`, the low-degree extensions of Boolean functions. The
  latter gives size
  `40 · 2^n + m·h·(9h+2)` and degree at most `|H|·2^(4n+1)`;
* `exists_colorConstraint_lde`, which applies the extension to generalized
  de Bruijn coloring constraints;
* `gridLDE`, `eval_gridLDE`, and `totalDegree_gridLDE_le`, multivariate
  interpolation over a grid; and
* `theorem6_2` and `theorem6_4`, the two universality theorems.

As printed, Definitions 6.1 and 6.3 have the defect of erratum E6 (recorded for them as erratum
E7): their acceptance condition constrains only the first `K` input positions, so acceptance is
monotone in input length while bounded halting is not. The corrected
`Accepts'` predicates require the input tail to extract to `⊥`, and the
universality statements in this module use those predicates.

Quantitative efficiency is not established here. In particular,
`exists_colorConstraint_lde` has degree `|H|·2^{O(1)}`, while Definition 6.3
asks for a constant-degree constraint; this module does not assert that
stronger clause.

## References

* [BS05]: Ben-Sasson and Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*
  (formalized in `PCP.BenSassonSudan`).
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan
open PCP.BGHSV05.FixedAffineEmbedding

/-! ## Wire renaming for Boolean circuits

`BoolCircuit.mapVar` is the Boolean analogue of `AlgCircuit.mapVar`. It places a small
decision-tree circuit onto a chosen subset of the wires of a larger circuit. -/

namespace BoolCircuit

/-- Renaming of wires (the Boolean analogue of `AlgCircuit.mapVar`). Under a `letIn`, the freshly
bound (last) wire is kept fresh and the rest are renamed by `f`. -/
def mapVar : {n n' : ℕ} → (Fin n → Fin n') → BoolCircuit n → BoolCircuit n'
  | _, _, f, var i => var (f i)
  | _, _, _, const b => const b
  | _, _, f, not a => not (mapVar f a)
  | _, _, f, and a b => and (mapVar f a) (mapVar f b)
  | _, n', f, letIn e b =>
      letIn (mapVar f e) (mapVar (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) b)

@[simp] theorem size_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : BoolCircuit n) :
    (mapVar f C).size = C.size := by
  induction C generalizing n' with
  | var i => rfl
  | const b => rfl
  | not a iha => simp [mapVar, size, iha]
  | and a b iha ihb => simp [mapVar, size, iha, ihb]
  | letIn e b ihe ihb => simp [mapVar, size, ihe, ihb]

theorem eval_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : BoolCircuit n) (x : Fin n' → Bool) :
    (mapVar f C).eval x = C.eval (x ∘ f) := by
  induction C generalizing n' with
  | var i => rfl
  | const b => rfl
  | not a iha => simp [mapVar, eval, iha]
  | and a b iha ihb => simp [mapVar, eval, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp : (Fin.snoc x (eval (mapVar f e) x) : Fin (n' + 1) → Bool) ∘
          (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) =
          Fin.snoc (x ∘ f) (eval e (x ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j; simp
      simp only [mapVar, eval, ihb, hcomp]

theorem depthIn_mapVar {n n' : ℕ} (f : Fin n → Fin n') (C : BoolCircuit n) (ee : Fin n' → ℕ) :
    (mapVar f C).depthIn ee = C.depthIn (ee ∘ f) := by
  induction C generalizing n' with
  | var i => rfl
  | const b => rfl
  | not a iha => simp [mapVar, depthIn, iha]
  | and a b iha ihb => simp [mapVar, depthIn, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp : (Fin.snoc ee (depthIn (mapVar f e) ee) : Fin (n' + 1) → ℕ) ∘
          (Fin.snoc (fun i => (f i).castSucc) (Fin.last n')) =
          Fin.snoc (ee ∘ f) (depthIn e (ee ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j; simp
      simp only [mapVar, depthIn, ihb, hcomp]

/-! ## Every finite Boolean function is a circuit -/

/-- The complete binary decision tree computing an arbitrary `n`-ary Boolean function: split on the
*last* variable (de Bruijn order, so the two branches are circuits on `n` wires, lifted by
`mapVar Fin.castSucc`), and select with `(¬v ∧ b₀) ∨ (v ∧ b₁)`, written with the available gate set
as `¬(¬(¬v ∧ b₀) ∧ ¬(v ∧ b₁))`.

This is deliberately the crudest possible construction — its size is `Θ(2^n)`. It is what makes the
*fixed, finite* data of a Definition 4.3 coloring problem (the color set, the vertex-type set and
the constraint `f_color` between them) arithmetizable at all; for data whose input length grows
with `t`, a `poly(t)`-size circuit has to be built by hand instead, and none is built here (see the
module docstring). -/
def ofFun : (n : ℕ) → ((Fin n → Bool) → Bool) → BoolCircuit n
  | 0, f => const (f Fin.elim0)
  | (n + 1), f =>
      not (and
        (not (and (not (var (Fin.last n)))
          (mapVar Fin.castSucc (ofFun n (fun x => f (Fin.snoc x false))))))
        (not (and (var (Fin.last n))
          (mapVar Fin.castSucc (ofFun n (fun x => f (Fin.snoc x true)))))))

@[simp] theorem eval_ofFun : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
    (ofFun n f).eval x = f x
  | 0, f, x => by
      have : x = Fin.elim0 := funext fun i => i.elim0
      simp [ofFun, eval, this]
  | (n + 1), f, x => by
      have hx : Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      have h0 := eval_ofFun n (fun y => f (Fin.snoc y false)) (fun i => x i.castSucc)
      have h1 := eval_ofFun n (fun y => f (Fin.snoc y true)) (fun i => x i.castSucc)
      have hcomp : (x ∘ Fin.castSucc) = fun i : Fin n => x i.castSucc := rfl
      cases hlast : x (Fin.last n) with
      | false =>
          simp only [ofFun, eval, eval_mapVar, hcomp, h0, hlast]
          rw [← hx, hlast]
          simp
      | true =>
          simp only [ofFun, eval, eval_mapVar, hcomp, h1, hlast]
          rw [← hx, hlast]
          simp

/-- The exact size of the decision-tree circuit: `10·2^n - 9` gates (stated additively to avoid
truncated subtraction). -/
theorem size_ofFun : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (ofFun n f).size + 9 = 10 * 2 ^ n
  | 0, f => by simp [ofFun, size]
  | (n + 1), f => by
      have h0 := size_ofFun n (fun y => f (Fin.snoc y false))
      have h1 := size_ofFun n (fun y => f (Fin.snoc y true))
      simp only [ofFun, size, size_mapVar, pow_succ]
      omega

theorem size_ofFun_le (n : ℕ) (f : (Fin n → Bool) → Bool) : (ofFun n f).size ≤ 10 * 2 ^ n := by
  have := size_ofFun n f; omega

/-- The decision-tree circuit has depth `≤ 4n+1` — in particular it is `NC₁`-shallow in its own
input length, which is what keeps Theorem 5.5's degree bound `|H|·2^d` under control. -/
theorem depth_ofFun_le : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), (ofFun n f).depth ≤ 4 * n + 1
  | 0, f => by simp [ofFun, depth, depthIn]
  | (n + 1), f => by
      have h0 := depth_ofFun_le n (fun y => f (Fin.snoc y false))
      have h1 := depth_ofFun_le n (fun y => f (Fin.snoc y true))
      have hc : ((fun _ : Fin (n + 1) => 0) ∘ (Fin.castSucc : Fin n → Fin (n + 1))) =
          fun _ : Fin n => 0 := rfl
      simp only [depth, ofFun, depthIn, depthIn_mapVar, hc] at h0 h1 ⊢
      omega

/-- `ofFun` placed on a chosen tuple of wires of a wider circuit: `ofFunOn N vars f` is a circuit on
`N` wires computing `f (x ∘ vars)`, of size `≤ 10·2^n` where `n` is the *arity of `f`*, not `N`. -/
def ofFunOn {n : ℕ} (N : ℕ) (vars : Fin n → Fin N) (f : (Fin n → Bool) → Bool) : BoolCircuit N :=
  mapVar vars (ofFun n f)

@[simp] theorem eval_ofFunOn {n N : ℕ} (vars : Fin n → Fin N) (f : (Fin n → Bool) → Bool)
    (x : Fin N → Bool) : (ofFunOn N vars f).eval x = f (x ∘ vars) := by
  simp [ofFunOn, eval_mapVar]

theorem size_ofFunOn_le {n N : ℕ} (vars : Fin n → Fin N) (f : (Fin n → Bool) → Bool) :
    (ofFunOn N vars f).size ≤ 10 * 2 ^ n := by
  simpa [ofFunOn] using size_ofFun_le n f

theorem depth_ofFunOn_le {n N : ℕ} (vars : Fin n → Fin N) (f : (Fin n → Bool) → Bool) :
    (ofFunOn N vars f).depth ≤ 4 * n + 1 := by
  have hc : ((fun _ : Fin N => 0) ∘ vars) = fun _ : Fin n => 0 := rfl
  simpa [ofFunOn, depth, depthIn_mapVar, hc] using depth_ofFun_le n f

end BoolCircuit

/-! ## Realizing bit patterns inside `H`

Theorem 5.5 states its conclusion through the encoding `bin : H^m → {0,1}^{mh}` (`binBool`). To use
it one needs the *section* of that encoding: for `|𝔹| = 2` every bit pattern is the coordinate
vector of an element of `H`. -/

section Bits

variable {𝔹 𝔽 : Type*} [Field 𝔹] [Field 𝔽] [Fintype 𝔹] [Fintype 𝔽] [Algebra 𝔹 𝔽] [DecidableEq 𝔹]

/-- The element of `H` whose `bs`-coordinate vector is the given bit pattern (for `|𝔹| = 2` a
coordinate *is* a bit; for larger `𝔹` this is the `{0,1}`-valued section). -/
def hOfBits {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H) (b : Fin h → Bool) : H :=
  bs.equivFun.symm (fun i => if b i then 1 else 0)

omit [Fintype 𝔹] [Fintype 𝔽] [DecidableEq 𝔹] in
@[simp] theorem repr_hOfBits {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H)
    (b : Fin h → Bool) (i : Fin h) : bs.repr (hOfBits bs b) i = if b i then 1 else 0 := by
  have := congrFun (bs.equivFun.apply_symm_apply (fun i => if b i then (1 : 𝔹) else 0)) i
  simpa [hOfBits, Module.Basis.equivFun_apply] using this

omit [Fintype 𝔹] [Fintype 𝔽] in
/-- `hOfBits` is a section of Theorem 5.5's encoding `bin : H^m → {0,1}^{mh}`. -/
@[simp] theorem binBool_hOfBits {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H)
    {m : ℕ} (b : Fin m → Fin h → Bool) (i : Fin (m * h)) :
    binBool bs (fun j => hOfBits bs (b j)) i = b i.divNat i.modNat := by
  by_cases hb : b i.divNat i.modNat <;> simp [binBool, hb]

omit [Fintype 𝔹] [Fintype 𝔽] [DecidableEq 𝔹] in
/-- `hOfBits` is injective: distinct bit patterns give distinct elements of `H`. This turns a
*field-level* equality test (`a = code c`, as in the predicate `allowed` of
`ProperWitness.exists_at`) into the *bit-level* equality test a `BoolCircuit` can read
(`ColoringPredicateBoolCircuit.eqConstOn`/`memberOf`). -/
theorem hOfBits_injective {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H) :
    Function.Injective (hOfBits bs) := by
  intro b1 b2 hb
  simp only [hOfBits] at hb
  have hfun : (fun i => if b1 i then (1 : 𝔹) else 0) = (fun i => if b2 i then (1 : 𝔹) else 0) :=
    bs.equivFun.symm.injective hb
  funext i
  have hi := congrFun hfun i
  cases hb1 : b1 i <;> cases hb2 : b2 i <;> simp_all

section BinaryBasis

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]

omit [Fintype 𝔽] in
/-- Flipping one GF(2)-coordinate is translation by the corresponding basis vector.  This is the
identity used by the [BS05] affine embedding: after the vertex name is read in basis coordinates,
the de Bruijn branch edge changes one coordinate and hence adds a constant field element. -/
theorem hOfBits_flip {H : Submodule (ZMod 2) 𝔽} {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) (b : Fin h → Bool) (i : Fin h) :
    hOfBits bs (Function.update b i (!b i)) = hOfBits bs b + bs i := by
  apply bs.equivFun.injective
  funext j
  simp only [Module.Basis.equivFun_apply, map_add, Pi.add_apply]
  by_cases hji : j = i
  · subst j
    rw [repr_hOfBits bs (Function.update b i (!b i)) i, repr_hOfBits bs b i,
      bs.repr_self_apply]
    cases hb : b i
    · simp
    · simp
      decide
  · rw [repr_hOfBits bs (Function.update b i (!b i)) j, repr_hOfBits bs b j,
      bs.repr_self_apply]
    simp [hji, Ne.symm hji]

end BinaryBasis

/-! ### Concrete characteristic-two fields

The CSP interfaces leave the field family abstract, but the paper's intended choice is
`GF(2^f)`.  Mathlib supplies the field and its finite-dimensionality; the following helpers keep
the concrete choice available to the construction without imposing a global `Fintype` instance on
the type (the latter is deliberately installed locally at the points that need enumeration). -/

section GaloisField

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- The `Fintype` structure on `GaloisField 2 f` obtained from its finiteness. It is a `def`, not
a global instance. -/
@[instance_reducible]
noncomputable def galoisFieldFintype (f : ℕ) : Fintype (GaloisField 2 f) :=
  Fintype.ofFinite _

/-- A basis of `GaloisField 2 f` over `ZMod 2`, indexed by `Fin f` (for `f ≠ 0`). -/
def galoisFieldBasis (f : ℕ) (hf : f ≠ 0) :
    Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 f) (GaloisField.finrank 2 hf)

/-- The basis `galoisFieldBasis f hf`, viewed as a basis of the submodule `⊤`. -/
def galoisFieldTopBasis (f : ℕ) (hf : f ≠ 0) :
    Module.Basis (Fin f) (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 f)) :=
  (galoisFieldBasis f hf).map Submodule.topEquiv.symm

theorem galoisField_natCard (f : ℕ) (hf : f ≠ 0) :
    Nat.card (GaloisField 2 f) = 2 ^ f :=
  GaloisField.card 2 f hf

theorem galoisField_top_finrank (f : ℕ) (hf : f ≠ 0) :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 f)) = f := by
  simpa using Module.finrank_eq_card_basis (galoisFieldTopBasis f hf)

end GaloisField

/-- **Theorem 5.5 read through the section `hOfBits`**: the low-degree extension of the function
computed by a Boolean circuit `C` on the `m·h` bits of a point of `H^m` agrees with `C` at *every*
bit pattern (not merely at the patterns of the form `bin x`). This is the form in which Theorem 5.5
is used downstream, and the form in which §6.2's proof sketch states it ("the low-degree extension
of any function specified by a circuit of size `s` and depth `d` …"). -/
theorem exists_algCircuit_of_boolCircuit (hq : Fintype.card 𝔹 = 2) (H : Submodule 𝔹 𝔽) {h : ℕ}
    (bs : Module.Basis (Fin h) 𝔹 H) (m : ℕ) (C : BoolCircuit (m * h)) :
    ∃ C' : AlgCircuit 𝔽 m,
      C'.size ≤ 4 * C.size + m * h * (9 * h + 2) ∧
        C'.poly.totalDegree ≤ Nat.card H * 2 ^ C.depth ∧
        ∀ b : Fin m → Fin h → Bool,
          C'.eval (fun j => ((hOfBits bs (b j) : H) : 𝔽)) =
            boolVal 𝔽 (C.eval fun i => b i.divNat i.modNat) := by
  obtain ⟨C', hsize, hdeg, heval⟩ := theorem5_5 hq H bs m C
  refine ⟨C', hsize, hdeg, fun b => ?_⟩
  rw [heval (fun j => hOfBits bs (b j))]
  have hbin : (binBool bs fun j => hOfBits bs (b j)) = fun i => b i.divNat i.modNat :=
    funext (binBool_hOfBits bs b)
  rw [hbin]

/-- **The low-degree extension of an arbitrary finite Boolean function**. Let `𝔹 ⊆ 𝔽` be finite
fields with `|𝔹| = 2`, let `H ⊆ 𝔽` be an `h`-dimensional `𝔹`-subspace with basis `bs`, and let
`f` be *any* Boolean function of `n` bits, those bits being read (via `vars`) out of the `m·h` bits of a point of `H^m`. Then `f` is computed
on `H^m` by an `𝔽`-algebraic circuit on `m` wires, of size `≤ 40·2^n + m·h·(9h+2)`, computing a
polynomial of total degree `≤ |H|·2^{4n+1}`.

This is what both of §6's proof sketches invoke Theorem 5.5 for. The point of the `vars`
indirection is that the size and degree bounds depend on the *arity of `f`*, not on `m·h`: the
fixed finite data of a Definition 4.3 coloring problem (its `f_color`, its `f_extract`) reads a
constant number of bits, so its extension has size and degree `|H|·2^{O(1)}`, uniformly in `t`. -/
theorem exists_algCircuit_of_finFun_on (hq : Fintype.card 𝔹 = 2) (H : Submodule 𝔹 𝔽) {h : ℕ}
    (bs : Module.Basis (Fin h) 𝔹 H) {m n : ℕ} (vars : Fin n → Fin (m * h))
    (f : (Fin n → Bool) → Bool) :
    ∃ C' : AlgCircuit 𝔽 m,
      C'.size ≤ 40 * 2 ^ n + m * h * (9 * h + 2) ∧
        C'.poly.totalDegree ≤ Nat.card H * 2 ^ (4 * n + 1) ∧
        ∀ b : Fin m → Fin h → Bool,
          C'.eval (fun j => ((hOfBits bs (b j) : H) : 𝔽)) =
            boolVal 𝔽 (f fun i => b (vars i).divNat (vars i).modNat) := by
  obtain ⟨C', hsize, hdeg, heval⟩ :=
    theorem5_5 hq H bs m (BoolCircuit.ofFunOn (m * h) vars f)
  refine ⟨C', ?_, ?_, ?_⟩
  · have := BoolCircuit.size_ofFunOn_le vars f
    omega
  · refine hdeg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_))
    exact BoolCircuit.depth_ofFunOn_le vars f
  · intro b
    rw [heval (fun j => hOfBits bs (b j)), BoolCircuit.eval_ofFunOn]
    simp only [Function.comp_def, binBool_hOfBits]

/-! ### The same extension at arbitrary points of a binary subspace

`exists_algCircuit_of_finFun_on` is stated at bit patterns because that is the interface supplied by
Theorem 5.5.  When the base field is `ZMod 2`, those patterns are all of the points of `H`: every
coordinate of a basis representation is either zero or one.  This bridge is needed by §6.1, where
the values `A (ℓ^i x)` are field elements rather than syntactically constructed `hOfBits` values.
-/

section BinarySubspaceEvaluation

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]

/-- The bit pattern of `x ∈ H`: its coordinates in the basis `bs`, read as Booleans. This is the
inverse of `hOfBits bs` (`hOfBits_hBitsOf`). -/
def hBitsOf {H : Submodule (ZMod 2) 𝔽} {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) (x : H) : Fin h → Bool :=
  fun i => PCP.BenSassonSudan.zmodTwoToBool (bs.repr x i)

omit [Fintype 𝔽] in
theorem hOfBits_hBitsOf {H : Submodule (ZMod 2) 𝔽} {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) (x : H) :
    hOfBits bs (hBitsOf bs x) = x := by
  apply bs.repr.injective
  apply Finsupp.ext
  intro i
  rw [repr_hOfBits]
  change PCP.BenSassonSudan.boolCoefficient
      (PCP.BenSassonSudan.zmodTwoToBool ((bs.repr x) i)) = (bs.repr x) i
  exact PCP.BenSassonSudan.boolCoefficient_zmodTwoToBool _

/-- **`exists_algCircuit_of_finFun_on` at arbitrary points of `H^m`.** Over the base field
`ZMod 2`, the low-degree extension of a Boolean function `g` of `n` bits read (via `vars`) out of
the bits of a point of `H^m` evaluates, at every `x ∈ H^m`, to `g` of the bits
`hBitsOf bs (x j)`. -/
theorem exists_algCircuit_of_finFun_on_eval
    (H : Submodule (ZMod 2) 𝔽) {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) {m n : ℕ}
    (vars : Fin n → Fin (m * h)) (g : (Fin n → Bool) → Bool) :
    ∃ C' : AlgCircuit 𝔽 m,
      C'.size ≤ 40 * 2 ^ n + m * h * (9 * h + 2) ∧
        C'.poly.totalDegree ≤ Nat.card H * 2 ^ (4 * n + 1) ∧
        ∀ x : Fin m → 𝔽, (hx : ∀ j, x j ∈ H) →
          C'.eval x = boolVal 𝔽
            (g (fun i =>
              hBitsOf bs ⟨x (vars i).divNat, hx (vars i).divNat⟩
                (vars i).modNat)) := by
  obtain ⟨C', hsize, hdegree, heval⟩ :=
    exists_algCircuit_of_finFun_on (𝔹 := ZMod 2) (𝔽 := 𝔽)
      (by norm_num) H bs vars g
  refine ⟨C', hsize, hdegree, ?_⟩
  intro x hx
  let b : Fin m → Fin h → Bool := fun j i =>
    hBitsOf bs ⟨x j, hx j⟩ i
  have hb := heval b
  have hxrep :
      (fun j : Fin m => ((hOfBits bs (b j) : H) : 𝔽)) = x := by
    funext j
    exact congrArg Subtype.val (hOfBits_hBitsOf bs ⟨x j, hx j⟩)
  rw [hxrep] at hb
  simpa [b] using hb

end BinarySubspaceEvaluation

/-! ### From `ColoringPredicateBoolCircuit.coloringAllowedCircuit` to a field-level predicate

`coloringAllowedCircuit` (in `PCP.BGHSV05.ConstraintCircuit.ColoringPredicate`) decides its
predicate on the concatenated bit pattern of *three* `h`-bit blocks.
`exists_algCircuit_of_boolCircuit` (above) turns any such `BoolCircuit (3 * h)` into a small
`AlgCircuit 𝔽 3`, agreeing with it at every point of `H^3` (`H` an `h`-dimensional
`(ZMod 2)`-subspace). To use this for the predicate
`allowed v a := ∃ c0 c1 c2, a 0 = codeFor v c0 ∧ …` of `ProperWitness.exists_at` one needs the
field-level restatement of the bit-level predicate of `coloringAllowedCircuit`: `a i = code_i c`
(an `𝔽`-equality) rather than `∀ j, x (blockVarI h j) = code_i c j` (an equality of bit patterns).
This section proves that restatement, generically in `code0, code1, code2 : Color → 𝔽` (with
values inside `H`), so it applies regardless of which vertex supplies the codewords. -/

section ColoringAllowedBridge

open ColoringPredicateBoolCircuit

/-- The three-block index arithmetic `coloringAllowedCircuit`'s wires resolve to, restated through
`Fin.divNat`/`Fin.modNat`, the form in which the conclusion of `exists_algCircuit_of_boolCircuit`
is stated. -/
theorem coloringAllowedCircuit_eval_expand3 {h : ℕ} (hh : 0 < h) {Color : Type*} [Fintype Color]
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) (b : Fin 3 → Fin h → Bool) :
    (coloringAllowedCircuit code0 code1 code2 ok guard).eval
        (fun i => b i.divNat i.modNat) = true ↔
      ∃ c0 c1 c2 : Color, b 0 = code0 c0 ∧ b 1 = code1 c1 ∧ b 2 = code2 c2 ∧
        ok c0 c1 c2 = true ∧ guard c0 = true := by
  have hb0 : ∀ i : Fin h, (blockVar0 h i).divNat = (0 : Fin 3) ∧
      (blockVar0 h i).modNat = i := by
    intro i
    refine ⟨?_, ?_⟩
    · apply Fin.ext; simp only [blockVar0, Fin.divNat]; simp [Nat.div_eq_of_lt i.isLt]
    · apply Fin.ext; simp only [blockVar0, Fin.modNat]; simp [Nat.mod_eq_of_lt i.isLt]
  have hb1 : ∀ i : Fin h, (blockVar1 h i).divNat = (1 : Fin 3) ∧
      (blockVar1 h i).modNat = i := by
    intro i
    have hd : (h + i.val) / h = 1 := by
      rw [add_comm, Nat.add_div_right i.val hh, Nat.div_eq_of_lt i.isLt]
    have hm : (h + i.val) % h = i.val := by
      rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    refine ⟨?_, ?_⟩
    · apply Fin.ext; simp only [blockVar1, Fin.divNat]; simp [hd]
    · apply Fin.ext; simp only [blockVar1, Fin.modNat]; simp [hm]
  have hb2 : ∀ i : Fin h, (blockVar2 h i).divNat = (2 : Fin 3) ∧
      (blockVar2 h i).modNat = i := by
    intro i
    have heq : 2 * h + i.val = (i.val + h) + h := by ring
    have hd : (2 * h + i.val) / h = 2 := by
      rw [heq, Nat.add_div_right _ hh, Nat.add_div_right _ hh, Nat.div_eq_of_lt i.isLt]
    have hm : (2 * h + i.val) % h = i.val := by
      rw [heq, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    refine ⟨?_, ?_⟩
    · apply Fin.ext; simp only [blockVar2, Fin.divNat]; simp [hd]
    · apply Fin.ext; simp only [blockVar2, Fin.modNat]; simp [hm]
  rw [eval_coloringAllowedCircuit]
  constructor
  · rintro ⟨c0, c1, c2, e0, e1, e2, hok, hguard⟩
    refine ⟨c0, c1, c2, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, hok, hguard⟩
    · have := e0 i; rwa [(hb0 i).1, (hb0 i).2] at this
    · have := e1 i; rwa [(hb1 i).1, (hb1 i).2] at this
    · have := e2 i; rwa [(hb2 i).1, (hb2 i).2] at this
  · rintro ⟨c0, c1, c2, e0, e1, e2, hok, hguard⟩
    refine ⟨c0, c1, c2, fun i => ?_, fun i => ?_, fun i => ?_, hok, hguard⟩
    · show b (blockVar0 h i).divNat (blockVar0 h i).modNat = code0 c0 i
      rw [(hb0 i).1, (hb0 i).2, e0]
    · show b (blockVar1 h i).divNat (blockVar1 h i).modNat = code1 c1 i
      rw [(hb1 i).1, (hb1 i).2, e1]
    · show b (blockVar2 h i).divNat (blockVar2 h i).modNat = code2 c2 i
      rw [(hb2 i).1, (hb2 i).2, e2]

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]

omit [Fintype 𝔽] in
/-- A single bit-block agrees with a fixed codeword's bit pattern iff the underlying field element
equals the codeword — the "one comparison" building block of the theorem below, isolated so it is
proved once and instantiated at each of the three query slots. -/
theorem hBitsOf_eq_iff_eq (H : Submodule (ZMod 2) 𝔽) {h : ℕ} (bs : Module.Basis (Fin h) (ZMod 2) H)
    {Color : Type*} (code : Color → 𝔽) (mem : ∀ c, code c ∈ H)
    (a : 𝔽) (ha : a ∈ H) (c : Color) :
    hBitsOf bs ⟨a, ha⟩ = hBitsOf bs ⟨code c, mem c⟩ ↔ a = code c := by
  rw [← (hOfBits_injective bs).eq_iff, hOfBits_hBitsOf, hOfBits_hBitsOf, Subtype.mk_eq_mk]

/-- **The field-level per-vertex `allowed`-predicate circuit.** For a fixed finite `Color` type,
codewords `code0, code1, code2 : Color → 𝔽` valued in `H` (an `h`-dimensional `(ZMod 2)`-subspace),
and lookup tables `ok, guard`, there is an `AlgCircuit 𝔽 3` of size `O(h^2)` computing exactly
`∃ c0 c1 c2, a0 = code0 c0 ∧ a1 = code1 c1 ∧ a2 = code2 c2 ∧ ok c0 c1 c2 ∧ guard c0` on `H^3`. This
is `allowed v` from `ProperWitness.exists_at` once `code0 := codeFor v`,
`code1 := codeFor (deBruijnSucc v false)`, `code2 := codeFor (deBruijnSucc v true)`,
`ok := fun c0 c1 c2 => !(P.colorConstraint (P.vType t v) c0 c1 c2)`, and
`guard := fun c0 => decide (¬ extraInputVertex v) || decide (P.extract c0 = none)`, for a *fixed*
vertex `v` (see the module docstring of `PCP.BGHSV05.ConstraintCircuit.ColoringPredicate`).
It combines `coloringAllowedCircuit` with `exists_algCircuit_of_boolCircuit`. -/
theorem exists_algCircuit_coloringAllowed
    (H : Submodule (ZMod 2) 𝔽) {h : ℕ} (hh : 0 < h) (bs : Module.Basis (Fin h) (ZMod 2) H)
    {Color : Type*} [Fintype Color]
    (code0 code1 code2 : Color → 𝔽)
    (mem0 : ∀ c, code0 c ∈ H) (mem1 : ∀ c, code1 c ∈ H) (mem2 : ∀ c, code2 c ∈ H)
    (ok : Color → Color → Color → Bool) (guard : Color → Bool) :
    ∃ C' : AlgCircuit 𝔽 3,
      C'.size ≤ 4 * ((Fintype.card Color) ^ 3 * (9 * h + 11) + 1) + 3 * h * (9 * h + 2) ∧
      ∀ (a0 a1 a2 : 𝔽), a0 ∈ H → a1 ∈ H → a2 ∈ H →
        (C'.eval ![a0, a1, a2] = 1 ↔
          ∃ c0 c1 c2 : Color, a0 = code0 c0 ∧ a1 = code1 c1 ∧ a2 = code2 c2 ∧
            ok c0 c1 c2 = true ∧ guard c0 = true) := by
  classical
  set cbits0 : Color → Fin h → Bool := fun c => hBitsOf bs ⟨code0 c, mem0 c⟩ with hcbits0def
  set cbits1 : Color → Fin h → Bool := fun c => hBitsOf bs ⟨code1 c, mem1 c⟩ with hcbits1def
  set cbits2 : Color → Fin h → Bool := fun c => hBitsOf bs ⟨code2 c, mem2 c⟩ with hcbits2def
  obtain ⟨C', hsize, -, heval⟩ :=
    exists_algCircuit_of_boolCircuit (𝔹 := ZMod 2) (𝔽 := 𝔽) (by norm_num) H bs 3
      (coloringAllowedCircuit cbits0 cbits1 cbits2 ok guard)
  refine ⟨C', ?_, ?_⟩
  · refine hsize.trans ?_
    have hcirc := size_coloringAllowedCircuit cbits0 cbits1 cbits2 ok guard
    omega
  · intro a0 a1 a2 ha0 ha1 ha2
    have hmem : ∀ j : Fin 3, (![a0, a1, a2] j : 𝔽) ∈ H := by
      intro j
      fin_cases j
      · simpa using ha0
      · simpa using ha1
      · simpa using ha2
    have hev := heval (fun j => hBitsOf bs ⟨![a0, a1, a2] j, hmem j⟩)
    have hxrep : (fun j : Fin 3 =>
        ((hOfBits bs (hBitsOf bs ⟨![a0, a1, a2] j, hmem j⟩) : H) : 𝔽)) = ![a0, a1, a2] := by
      funext j
      exact congrArg Subtype.val (hOfBits_hBitsOf bs ⟨![a0, a1, a2] j, hmem j⟩)
    rw [hxrep] at hev
    have hboolVal1 : ∀ y : Bool, boolVal 𝔽 y = 1 ↔ y = true := by
      intro y; cases y <;> simp [boolVal]
    have hexpand := coloringAllowedCircuit_eval_expand3 hh cbits0 cbits1 cbits2 ok guard
      (fun j => hBitsOf bs ⟨![a0, a1, a2] j, hmem j⟩)
    rw [hev, hboolVal1, hexpand]
    have key : ∀ (j : Fin 3) (code : Color → 𝔽) (mem : ∀ c, code c ∈ H) (c : Color),
        hBitsOf bs ⟨![a0, a1, a2] j, hmem j⟩ = hBitsOf bs ⟨code c, mem c⟩ ↔
          ![a0, a1, a2] j = code c :=
      fun j code mem c => hBitsOf_eq_iff_eq H bs code mem (![a0, a1, a2] j) (hmem j) c
    constructor
    · rintro ⟨c0, c1, c2, e0, e1, e2, hok, hguard⟩
      exact ⟨c0, c1, c2, by simpa using (key 0 code0 mem0 c0).mp e0,
        by simpa using (key 1 code1 mem1 c1).mp e1,
        by simpa using (key 2 code2 mem2 c2).mp e2, hok, hguard⟩
    · rintro ⟨c0, c1, c2, e0, e1, e2, hok, hguard⟩
      exact ⟨c0, c1, c2, (key 0 code0 mem0 c0).mpr (by simpa using e0),
        (key 1 code1 mem1 c1).mpr (by simpa using e1),
        (key 2 code2 mem2 c2).mpr (by simpa using e2), hok, hguard⟩

end ColoringAllowedBridge

/-! ### Circuits for field-valued bit vectors

Theorem 5.5 is scalar-valued, while the encoded vertex type in §6.2 is a vector of basis bits
assembled into one field element. The following finite sum is the assembly step of the paper:
extend each output bit with Theorem 5.5, multiply by its basis vector, and add the coordinates.
This keeps the circuit-size and degree bounds explicit, without whole-field grid interpolation.
-/

/-- The circuit computing the sum of a family of `m` circuits (`0` for `m = 0`). -/
def sumAlgCircuit {R : Type*} [CommRing R] {n : ℕ} :
    {m : ℕ} → (Fin m → AlgCircuit R n) → AlgCircuit R n
  | 0, _ => AlgCircuit.const 0
  | m + 1, cs => AlgCircuit.add (cs 0)
      (sumAlgCircuit (fun j : Fin m => cs j.succ))

theorem eval_sumAlgCircuit {R : Type*} [CommRing R] {n m : ℕ}
    (cs : Fin m → AlgCircuit R n) (x : Fin n → R) :
    (sumAlgCircuit cs).eval x = ∑ j, (cs j).eval x := by
  induction m with
  | zero => simp [sumAlgCircuit, AlgCircuit.eval]
  | succ m ih =>
      simp only [sumAlgCircuit, AlgCircuit.eval, Fin.sum_univ_succ, ih]

theorem poly_sumAlgCircuit {R : Type*} [CommRing R] {n m : ℕ}
    (cs : Fin m → AlgCircuit R n) :
    (sumAlgCircuit cs).poly = ∑ j, (cs j).poly := by
  induction m with
  | zero => simp [sumAlgCircuit, AlgCircuit.poly, AlgCircuit.toPoly]
  | succ m ih =>
      change (AlgCircuit.add (cs 0)
        (sumAlgCircuit (fun j : Fin m => cs j.succ))).poly = _
      rw [show (AlgCircuit.add (cs 0)
          (sumAlgCircuit (fun j : Fin m => cs j.succ))).poly =
          (cs 0).poly + (sumAlgCircuit (fun j : Fin m => cs j.succ)).poly by rfl]
      rw [Fin.sum_univ_succ, ih]

theorem size_sumAlgCircuit_le {R : Type*} [CommRing R] {n m B : ℕ}
    (cs : Fin m → AlgCircuit R n) (hcs : ∀ j, (cs j).size ≤ B) :
    (sumAlgCircuit cs).size ≤ m * B + m + 1 := by
  induction m with
  | zero => simp [sumAlgCircuit, AlgCircuit.size]
  | succ m ih =>
      simp only [sumAlgCircuit, AlgCircuit.size]
      have htail : ∀ j : Fin m, (cs j.succ).size ≤ B := by
        intro j
        exact hcs j.succ
      have htailSize := ih (cs := fun j : Fin m => cs j.succ) htail
      have hhead := hcs 0
      rw [Nat.succ_mul]
      omega

theorem totalDegree_sumAlgCircuit_le {R : Type*} [Field R] {n m D : ℕ}
    (cs : Fin m → AlgCircuit R n)
    (hcs : ∀ j, (cs j).poly.totalDegree ≤ D) :
    (sumAlgCircuit cs).poly.totalDegree ≤ D := by
  induction m with
  | zero => simp [sumAlgCircuit, AlgCircuit.poly, AlgCircuit.toPoly]
  | succ m ih =>
      rw [poly_sumAlgCircuit, Fin.sum_univ_succ]
      have htail : (∑ j : Fin m, (cs j.succ).poly).totalDegree ≤ D := by
        rw [← poly_sumAlgCircuit]
        apply ih
        intro j
        exact hcs j.succ
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hcs 0) htail)

theorem hOfBits_coe_eq_sum {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    [Algebra (ZMod 2) 𝔽] {H : Submodule (ZMod 2) 𝔽} {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) (b : Fin h → Bool) :
    (hOfBits bs b : 𝔽) = ∑ j, (bs j : 𝔽) * boolVal 𝔽 (b j) := by
  have hrepr := bs.sum_repr (hOfBits bs b)
  have hrepr' := congrArg Subtype.val hrepr
  rw [← hrepr']
  change (Submodule.subtype H) (∑ i, (bs.repr (hOfBits bs b)) i • bs i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hb : b i <;> simp [repr_hOfBits, hb, boolVal]

/-- **Low-degree extension of a bit-vector-valued function.** For `f` mapping `n` bits (read
via `vars` out of the bits of a point of `H^m`) to an `h`-bit pattern, there is an algebraic circuit
on `m` wires of size at most `h·(40·2^n + m·h·(9h+2) + 2) + h + 1` and total degree at most
`|H|·2^(4n+1)` whose value at every `x ∈ H^m` is the element `hOfBits bs (f …)` of `H`. -/
theorem exists_algCircuit_of_bitVector_on_eval
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]
    (H : Submodule (ZMod 2) 𝔽) {h m n : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H)
    (vars : Fin n → Fin (m * h))
    (f : (Fin n → Bool) → Fin h → Bool) :
    ∃ C : AlgCircuit 𝔽 m,
      C.size ≤ h * (40 * 2 ^ n + m * h * (9 * h + 2) + 2) + h + 1 ∧
        C.poly.totalDegree ≤ Nat.card H * 2 ^ (4 * n + 1) ∧
        ∀ x : Fin m → 𝔽, (hx : ∀ j, x j ∈ H) →
          C.eval x = (hOfBits bs (fun j => f (fun i =>
            hBitsOf bs ⟨x (vars i).divNat, hx (vars i).divNat⟩ (vars i).modNat) j) : 𝔽) := by
  choose C hCsize hCdegree hCeval using fun j : Fin h =>
    exists_algCircuit_of_finFun_on_eval H bs vars (fun bits => f bits j)
  let W : Fin h → AlgCircuit 𝔽 m := fun j =>
    AlgCircuit.mul (AlgCircuit.const (bs j : 𝔽)) (C j)
  refine ⟨sumAlgCircuit W, ?_, ?_, ?_⟩
  · have hWsize : ∀ j, (W j).size ≤
        2 + (40 * 2 ^ n + m * h * (9 * h + 2)) := by
      intro j
      simp only [W, AlgCircuit.size]
      have h := hCsize j
      omega
    have hsum := size_sumAlgCircuit_le (cs := W)
      (B := 2 + (40 * 2 ^ n + m * h * (9 * h + 2))) hWsize
    calc
      (sumAlgCircuit W).size ≤
          h * (2 + (40 * 2 ^ n + m * h * (9 * h + 2))) + h + 1 := hsum
      _ = h * (40 * 2 ^ n + m * h * (9 * h + 2) + 2) + h + 1 := by ring
  · apply totalDegree_sumAlgCircuit_le W
    intro j
    have hdeg := hCdegree j
    have hconst : (AlgCircuit.const (n := m) (bs j : 𝔽)).poly.totalDegree = 0 := by
      simp [AlgCircuit.poly, AlgCircuit.toPoly]
    change ((AlgCircuit.const (n := m) (bs j : 𝔽)).poly * (C j).poly).totalDegree ≤ _
    calc
      ((AlgCircuit.const (n := m) (bs j : 𝔽)).poly * (C j).poly).totalDegree ≤
          (AlgCircuit.const (n := m) (bs j : 𝔽)).poly.totalDegree +
            (C j).poly.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ _ := by omega
  · intro x hx
    rw [eval_sumAlgCircuit]
    simp only [W, AlgCircuit.eval]
    rw [hOfBits_coe_eq_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hCeval j x hx]

end Bits

/-! ## Encoding finite data as bit patterns -/

section Encode

/-- The binary encoding `(Fin k → Bool) ≃ Fin (2^k)`, assembled from Mathlib's
`finFunctionFinEquiv`. -/
def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) finTwoEquiv.symm).trans finFunctionFinEquiv

variable {α : Type*} [Fintype α]

/-- An injective encoding of a finite type into `k` bits, available whenever `|α| ≤ 2^k`. -/
def finBitEnc {k : ℕ} (hα : Fintype.card α ≤ 2 ^ k) (a : α) : Fin k → Bool :=
  (bitsEquiv k).symm (Fin.castLE hα (Fintype.equivFin α a))

/-- Its left inverse; bit patterns outside the image decode to an arbitrary fixed element (which
is harmless: a coloring constraint is a *total* function of colors, so junk patterns simply name
some color). -/
def finBitDec [Nonempty α] {k : ℕ} (b : Fin k → Bool) : α :=
  if hb : ((bitsEquiv k b : Fin (2 ^ k)) : ℕ) < Fintype.card α then
    (Fintype.equivFin α).symm ⟨_, hb⟩
  else Classical.arbitrary α

@[simp] theorem finBitDec_finBitEnc [Nonempty α] {k : ℕ} (hα : Fintype.card α ≤ 2 ^ k) (a : α) :
    finBitDec (finBitEnc hα a) = a := by
  have h1 : (bitsEquiv k) (finBitEnc hα a) = Fin.castLE hα (Fintype.equivFin α a) := by
    simp [finBitEnc]
  have h2 : ((bitsEquiv k (finBitEnc hα a) : Fin (2 ^ k)) : ℕ) < Fintype.card α := by
    rw [h1]; exact (Fintype.equivFin α a).isLt
  rw [finBitDec, dite_eq_left h2]
  have h3 : (⟨((bitsEquiv k (finBitEnc hα a) : Fin (2 ^ k)) : ℕ), h2⟩ :
      Fin (Fintype.card α)) = Fintype.equivFin α a := by
    apply Fin.ext; simp [h1]
  rw [h3, Equiv.symm_apply_apply]

/-- Pad a `k`-bit pattern out to `h` bits (`k ≤ h`), the extra high bits being `false`. The
inequality is carried as an argument only to pin the target width `h`. -/
def padBits {k h : ℕ} (_hk : k ≤ h) (b : Fin k → Bool) : Fin h → Bool :=
  fun i => if hi : (i : ℕ) < k then b ⟨i, hi⟩ else false

@[simp] theorem padBits_castLE {k h : ℕ} (hk : k ≤ h) (b : Fin k → Bool) (i : Fin k) :
    padBits hk b (Fin.castLE hk i) = b i := by
  simp [padBits]

/-- The wire selector reading the low `k` bits of each of the `m` blocks of `h` bits that make up
a point of `H^m`. -/
def blockVars (m : ℕ) {k h : ℕ} (hk : k ≤ h) (i : Fin (m * k)) : Fin (m * h) :=
  Fin.mkDivMod i.divNat (Fin.castLE hk i.modNat)

@[simp] theorem divNat_blockVars {m k h : ℕ} (hk : k ≤ h) (i : Fin (m * k)) :
    (blockVars m hk i).divNat = i.divNat := by simp [blockVars]

@[simp] theorem modNat_blockVars {m k h : ℕ} (hk : k ≤ h) (i : Fin (m * k)) :
    (blockVars m hk i).modNat = Fin.castLE hk i.modNat := by simp [blockVars]

/-! ### The affine input cube, with the unused last slot as its completion point

The graph's input vertices are numbered `2 · 2^t + k` with `1 ≤ k < 2^t`. Their lower `t` bits
are therefore the nonzero points of a Boolean `t`-cube. The missing zero point is never queried
because the theorem assumes `K < 2^t`; we use it as the final (unused) value of the bijection
`I_t`. With this indexing the [BS05] embedding supplies the affine subspace of Definition 6.1. -/

/-- The `t` low-order binary digits of `i` (least significant first). -/
def natBits (t : ℕ) (i : Fin (2 ^ t)) : Fin t → Bool :=
  fun j => i.val.testBit j.val

theorem natBits_injective (t : ℕ) : Function.Injective (natBits t) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < t
  · exact congrFun hab ⟨j, hj⟩
  · have hpow : 2 ^ t ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt hpow)]

/-- `natBits t` as an equivalence `Fin (2 ^ t) ≃ (Fin t → Bool)`. -/
noncomputable def natBitsEquiv (t : ℕ) : Fin (2 ^ t) ≃ (Fin t → Bool) := by
  apply Equiv.ofBijective (natBits t)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact natBits_injective t
  · simp

/-- The Boolean word represented by an input slot.  The top three bits are `010` (with the least
significant bit first), while the lower `t` bits run through the cube in cyclic order. -/
def inputBits (t : ℕ) (i : Fin (2 ^ t)) : Fin (t + 3) → Bool :=
  Fin.snoc (Fin.snoc (Fin.snoc (natBits t (finRotate (2 ^ t) i)) false) true) false

theorem finRotate_used (t K : ℕ) (hK : K < 2 ^ t) (i : Fin K) :
    (finRotate (2 ^ t) (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) : ℕ) = i.val + 1 := by
  let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
  have hnext : i.val + 1 < 2 ^ t := by omega
  have hj : j.val + 1 < 2 ^ t := by simpa [j] using hnext
  rw [finRotate_apply]
  simpa [j] using (Fin.val_add_one_of_lt' hj)

theorem inputBits_used {t K : ℕ} (hK : K < 2 ^ t) (i : Fin K) :
    inputBits t (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) =
      natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + i.val) := by
  simp only [inputBits]
  have hnext : i.val + 1 < 2 ^ t := by omega
  have hrot : finRotate (2 ^ t)
      (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) = ⟨i.val + 1, hnext⟩ := by
    apply Fin.ext
    exact finRotate_used t K hK i
  rw [hrot]
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc, natToDeBruijnBits]
    rw [Nat.testBit_eq_false_of_lt]
    have hn : 2 * 2 ^ t + 1 + i.val < 2 ^ (t + 2) := by
      rw [show 2 ^ (t + 2) = 4 * 2 ^ t by ring]
      omega
    exact hn
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc, natToDeBruijnBits]
      rw [show 2 * 2 ^ t + 1 + i.val = 2 ^ (t + 1) + (1 + i.val) by ring]
      rw [Nat.testBit_two_pow_add_eq]
      rw [Nat.testBit_lt_two_pow (by omega)]
      decide
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc, natToDeBruijnBits]
        rw [show 2 * 2 ^ t + 1 + i.val = 2 ^ (t + 1) + (1 + i.val) by ring]
        rw [Nat.testBit_two_pow_add_gt (by omega)]
        rw [Nat.testBit_lt_two_pow (by omega)]
      · intro k
        have hk : k.val < t + 2 := by omega
        simp [natBits, Fin.snoc, natToDeBruijnBits, hk]
        rw [show 2 * 2 ^ t + 1 + i.val = 2 ^ (t + 1) + (1 + i.val) by ring]
        symm
        simpa [Nat.add_comm] using
          (Nat.testBit_two_pow_add_gt (i := t + 1) (j := k.val) (by omega) (1 + i.val))

theorem inputBits_injective (t : ℕ) : Function.Injective (inputBits t) := by
  intro i j hij
  apply (finRotate (2 ^ t)).injective
  apply natBits_injective t
  funext k
  have hk := congrFun hij ⟨k.val, by omega⟩
  have hkt : k.val < t + 2 := by omega
  simpa [inputBits, Fin.snoc, k.isLt, hkt] using hk

/-- The position in the reversed word frame occupied by the `j`th varying input bit. -/
def inputFramePosition (t : ℕ) (j : Fin t) : Fin (t + 3) :=
  ⟨t + 2 - j.val, by omega⟩

theorem inputFramePosition_injective (t : ℕ) :
    Function.Injective (inputFramePosition t) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [inputFramePosition] at h
  omega

/-- The `t` low-order binary digits of `i + 1 mod 2 ^ t`, most significant first: the varying
input bits in the order in which they appear in the reversed word frame. -/
def reversedNatBits (t : ℕ) (i : Fin (2 ^ t)) (j : Fin t) : Bool :=
  natBits t (finRotate (2 ^ t) i) ⟨t - 1 - j.val, by omega⟩

/-- The input word of slot `i` read in the frame of layer `0`: the bits `0, 1, 0` followed by
`reversedNatBits t i` (`concreteFrame_zero_inputBits`). -/
def frameInputBits (t : ℕ) (i : Fin (2 ^ t)) : Fin (t + 3) → Bool :=
  Fin.cons false (Fin.cons true (Fin.cons false (reversedNatBits t i)))

theorem concreteFrame_zero_inputBits (t : ℕ) (i : Fin (2 ^ t)) :
    concreteFrame (k := t + 3) ((t + 3) ^ 2)
      (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) (inputBits t i) =
      frameInputBits t i := by
  have hframe_lt (x : ℕ) : t + 3 - 1 - x < t + 3 := by
    have h1 : t + 3 - 1 < t + 3 := Nat.sub_lt (by omega) (by omega)
    exact lt_of_le_of_lt (Nat.sub_le _ _) h1
  have hminus_one : t + 3 - 1 = t + 2 := by omega
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have hidx : frameCoord (k := t + 3) 0 (0 : Fin (t + 3)) =
        Fin.last (t + 2) := by
      apply Fin.ext
      simp only [frameCoord, Fin.val_zero, Fin.val_last, Fin.val_mk]
      rw [Nat.mod_eq_of_lt (by
        simp)]
      rw [hminus_one]
      omega
    change inputBits t i (frameCoord (k := t + 3) 0 (0 : Fin (t + 3))) =
      frameInputBits t i 0
    rw [hidx]
    simp only [inputBits, Fin.snoc_last, frameInputBits,
      Fin.cons_zero]
  refine Fin.cases ?_ (fun j => ?_) j
  · have hidx : frameCoord (k := t + 3) 0 (Fin.succ (0 : Fin (t + 2))) =
        (Fin.last (t + 1)).castSucc := by
      apply Fin.ext
      simp only [frameCoord, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_mk]
      rw [Nat.mod_eq_of_lt (by
        simp)]
      rw [hminus_one]
      norm_num
    change inputBits t i
        (frameCoord (k := t + 3) 0 (Fin.succ (0 : Fin (t + 2)))) =
      frameInputBits t i (Fin.succ (0 : Fin (t + 2)))
    rw [hidx]
    simp only [inputBits, Fin.snoc_castSucc, Fin.snoc_last, frameInputBits,
      Fin.cons_succ, Fin.cons_zero]
  refine Fin.cases ?_ (fun j => ?_) j
  · have hidx : frameCoord (k := t + 3) 0 (Fin.succ (Fin.succ (0 : Fin (t + 1)))) =
        ((Fin.last t).castSucc).castSucc := by
      apply Fin.ext
      simp only [frameCoord, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_mk]
      rw [Nat.mod_eq_of_lt (by
        simp)]
      rw [hminus_one]
      norm_num
    change inputBits t i
        (frameCoord (k := t + 3) 0 (Fin.succ (Fin.succ (0 : Fin (t + 1))))) =
      frameInputBits t i (Fin.succ (Fin.succ (0 : Fin (t + 1))))
    rw [hidx]
    simp only [inputBits, Fin.snoc_castSucc, Fin.snoc_last, frameInputBits,
      Fin.cons_succ, Fin.cons_zero]
  have hidx : frameCoord (k := t + 3) 0 j.succ.succ.succ =
      ((⟨t - 1 - j.val, by omega⟩ : Fin t).castSucc).castSucc.castSucc := by
    apply Fin.ext
    simp only [frameCoord, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
    rw [Nat.mod_eq_of_lt (by
      simpa [Nat.zero_add, Nat.sub_zero] using hframe_lt (j.val + 1 + 1 + 1))]
    rw [hminus_one]
    omega
  change inputBits t i (frameCoord (k := t + 3) 0 j.succ.succ.succ) =
    frameInputBits t i j.succ.succ.succ
  rw [hidx]
  simp only [inputBits, Fin.snoc_castSucc, frameInputBits, Fin.cons_succ,
    reversedNatBits]

theorem wordPolynomial_frameDifference (s t : ℕ) (i : Fin (2 ^ t)) :
    wordPolynomial s (frameInputBits t i) +
        wordPolynomial s (frameInputBits t (⟨0, by positivity⟩ : Fin (2 ^ t))) =
      ∑ j : Fin t,
        Polynomial.C (boolCoefficient
          (xor (reversedNatBits t i j)
            (reversedNatBits t (⟨0, by positivity⟩ : Fin (2 ^ t)) j))) *
          Polynomial.X ^ (s + (3 + j.val) + 1) := by
  rw [← wordPolynomial_xor, wordPolynomial_eq_bool_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [frameInputBits, Fin.cons_zero, Fin.cons_succ]
  have hmod : 2 % (t + 3) = 2 := by
    rw [Nat.mod_eq_of_lt]
    omega
  simp [boolCoefficient, hmod, Nat.add_left_comm, Nat.add_comm]

/-- The position `3 + j` of the `j`-th varying input bit in `frameInputBits`. -/
def frameTailPosition (t : ℕ) (j : Fin t) : Fin (t + 3) :=
  ⟨3 + j.val, by omega⟩

theorem frameTailPosition_injective (t : ℕ) :
    Function.Injective (frameTailPosition t) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [frameTailPosition] at h
  omega

theorem deBruijnFieldEmbedding_frameDifference
    {s t : ℕ} {S q : Polynomial (ZMod 2)}
    [Fact (Irreducible q)]
    (i : Fin (2 ^ t)) :
    deBruijnFieldEmbedding (s := s) S q (frameInputBits t i) 0 =
      deBruijnFieldEmbedding (s := s) S q
          (frameInputBits t (⟨0, by positivity⟩ : Fin (2 ^ t))) 0 +
        ∑ j : Fin t,
          (boolCoefficient
            (xor (reversedNatBits t i j)
              (reversedNatBits t (⟨0, by positivity⟩ : Fin (2 ^ t)) j))) •
            rootPowerDirection q s (frameTailPosition t j) := by
  let i0 : Fin (2 ^ t) := ⟨0, by positivity⟩
  let b : Fin t → Bool := fun j =>
    xor (reversedNatBits t i j) (reversedNatBits t i0 j)
  have hpoly :
      wordPolynomial s (frameInputBits t i) +
          wordPolynomial s (frameInputBits t i0) =
        ∑ j : Fin t,
          Polynomial.C (boolCoefficient (b j)) *
            Polynomial.X ^ (s + (3 + j.val) + 1) := by
    simpa [b, i0] using wordPolynomial_frameDifference s t i
  have hterm (j : Fin t) :
      AdjoinRoot.mk q
          (Polynomial.C (boolCoefficient (b j)) *
            Polynomial.X ^ (s + (3 + j.val) + 1)) =
        (boolCoefficient (b j)) •
          rootPowerDirection q s (frameTailPosition t j) := by
    simp [rootPowerDirection, frameTailPosition, Algebra.smul_def]
  have hsum :
      AdjoinRoot.mk q
          (∑ j : Fin t,
            Polynomial.C (boolCoefficient (b j)) *
              Polynomial.X ^ (s + (3 + j.val) + 1)) =
        ∑ j : Fin t,
          (boolCoefficient (b j)) •
            rootPowerDirection q s (frameTailPosition t j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hterm j)
  unfold deBruijnFieldEmbedding quotientRepresentative
  calc
    AdjoinRoot.mk q
        (wordPolynomial s (frameInputBits t i) + wordRemainder S 0) =
        AdjoinRoot.mk q
          ((wordPolynomial s (frameInputBits t i0) + wordRemainder S 0) +
            (wordPolynomial s (frameInputBits t i) +
              wordPolynomial s (frameInputBits t i0))) := by
          apply congrArg (AdjoinRoot.mk q)
          calc
            wordPolynomial s (frameInputBits t i) + wordRemainder S 0 =
                wordPolynomial s (frameInputBits t i) + wordRemainder S 0 + 0 := by
                  simp
            _ = wordPolynomial s (frameInputBits t i) + wordRemainder S 0 +
                (wordPolynomial s (frameInputBits t i0) +
                  wordPolynomial s (frameInputBits t i0)) := by
                  rw [polynomial_add_self_eq_zero]
            _ = (wordPolynomial s (frameInputBits t i0) + wordRemainder S 0) +
                (wordPolynomial s (frameInputBits t i) +
                  wordPolynomial s (frameInputBits t i0)) := by
                  abel
    _ = AdjoinRoot.mk q
          (wordPolynomial s (frameInputBits t i0) + wordRemainder S 0) +
          AdjoinRoot.mk q
            (wordPolynomial s (frameInputBits t i) +
              wordPolynomial s (frameInputBits t i0)) := by
          rw [map_add]
    _ = AdjoinRoot.mk q
          (wordPolynomial s (frameInputBits t i0) + wordRemainder S 0) +
          AdjoinRoot.mk q
            (∑ j : Fin t,
              Polynomial.C (boolCoefficient (b j)) *
                Polynomial.X ^ (s + (3 + j.val) + 1)) := by
          rw [hpoly]
    _ = AdjoinRoot.mk q
          (wordPolynomial s (frameInputBits t i0) + wordRemainder S 0) +
          ∑ j : Fin t,
            (boolCoefficient (b j)) •
              rootPowerDirection q s (frameTailPosition t j) := by
          rw [hsum]

/-! ### The affine input cube used by the univariate construction

The input locations are the affine translate of the span of the `t` distinct tail powers. These
definitions are stated separately from the CSP record, so that the field and subspace construction
and its finite interpolation can be checked on their own. -/

section UniAffineInput

variable {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- The generator power `X ^ (s + 3 + j + 1)` attached to the `j`-th varying input bit. -/
def uniDirection (q : Polynomial (ZMod 2)) (s t : ℕ) (j : Fin t) : AdjoinRoot q :=
  rootPowerDirection q s (frameTailPosition t j)

theorem uniDirection_linearIndependent
    (q : Polynomial (ZMod 2)) (s t : ℕ) [Fact (Irreducible q)] (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) :
    LinearIndependent (ZMod 2) (uniDirection q s t) := by
  apply (rootPowerDirection_linearIndependent (q := q) (s := s) (k := t + 3)
    hq hqdeg).comp
  exact frameTailPosition_injective t

/-- The linear part of the affine input subspace: the `𝔽₂`-span of the `t` input directions. -/
def uniSlin (q : Polynomial (ZMod 2)) (s t : ℕ) :
    Submodule (ZMod 2) (AdjoinRoot q) :=
  Submodule.span (ZMod 2) (Set.range (uniDirection q s t))

theorem uniSlin_le_lowPower
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)] :
    uniSlin q s t ≤ lowPowerSubmodule q (s + (t + 3) + 2) := by
  rw [uniSlin]
  apply Submodule.span_le.2
  rintro _ ⟨j, rfl⟩
  unfold uniDirection rootPowerDirection frameTailPosition
  apply root_pow_mem_lowPower
  omega

/-- The basis of `uniSlin` given by the input directions. -/
def uniSbasis (q : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)] :
    Module.Basis (Fin t) (ZMod 2) (uniSlin q s t) :=
  Module.Basis.span (uniDirection_linearIndependent q s t hq hqdeg)

/-- The vector of `uniSlin` whose coordinates in the direction basis are the bits
`reversedNatBits t i`. -/
def uniDirectionVector (q : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)]
    (i : Fin (2 ^ t)) : uniSlin q s t :=
  (uniSbasis q s t hq hqdeg).equivFun.symm
    (fun j => boolCoefficient (reversedNatBits t i j))

/-- The `i`-th input vertex: the de Bruijn field embedding of the word `frameInputBits t i` at
layer `0`. -/
def uniVertex (q S : Polynomial (ZMod 2)) (s t : ℕ) (i : Fin (2 ^ t)) : AdjoinRoot q :=
  deBruijnFieldEmbedding (s := s) S q (frameInputBits t i) 0

/-- The offset of the affine input subspace, chosen so that the point indexed by `0` is the input
vertex indexed by `0`. -/
def uniOffset (q S : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)] : AdjoinRoot q :=
  uniVertex q S s t ⟨0, by simp⟩ +
    uniDirectionVector q s t hq hqdeg ⟨0, by simp⟩

theorem uniOffset_mem_lowPower
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree) :
    uniOffset q S s t hq hqdeg ∈ lowPowerSubmodule q (s + (t + 3) + 2) := by
  have hvertex :
      uniVertex q S s t ⟨0, by simp⟩ ∈
        lowPowerSubmodule q (s + (t + 3) + 2) := by
    unfold uniVertex deBruijnFieldEmbedding
    apply mk_mem_lowPower (by omega)
    exact (quotientRepresentative_natDegree_le hS hSdeg (by omega)
      (frameInputBits t ⟨0, by simp⟩) 0).trans_lt (by omega)
  have hdirection :
      (uniDirectionVector q s t hq hqdeg ⟨0, by simp⟩ : AdjoinRoot q) ∈
        lowPowerSubmodule q (s + (t + 3) + 2) := by
    exact uniSlin_le_lowPower
      (uniDirectionVector q s t hq hqdeg ⟨0, by simp⟩).property
  unfold uniOffset
  exact Submodule.add_mem _ hvertex hdirection

/-- The `i`-th point of the affine input subspace: the offset plus the direction vector of `i`.
It equals the `i`-th input vertex (`uniPoint_eq_vertex`). -/
def uniPoint (q S : Polynomial (ZMod 2)) (s t : ℕ) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) [Fact (Irreducible q)]
    (i : Fin (2 ^ t)) : AdjoinRoot q :=
  uniOffset q S s t hq hqdeg + uniDirectionVector q s t hq hqdeg i

theorem uniDirectionVector_coe
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (i : Fin (2 ^ t)) :
    (uniDirectionVector q s t hq hqdeg i : AdjoinRoot q) =
      ∑ j : Fin t,
        boolCoefficient (reversedNatBits t i j) •
          rootPowerDirection q s (frameTailPosition t j) := by
  unfold uniDirectionVector
  rw [Module.Basis.equivFun_symm_apply]
  have hcoe :
      (↑(∑ j : Fin t, boolCoefficient (reversedNatBits t i j) •
        (uniSbasis q s t hq hqdeg j)) : AdjoinRoot q) =
        ∑ j : Fin t, boolCoefficient (reversedNatBits t i j) •
          ((uniSbasis q s t hq hqdeg j : uniSlin q s t) : AdjoinRoot q) := by
    change (uniSlin q s t).subtype (∑ j : Fin t,
      boolCoefficient (reversedNatBits t i j) • uniSbasis q s t hq hqdeg j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact Submodule.coe_smul _ _
  rw [hcoe]
  apply Finset.sum_congr rfl
  intro j hj
  have hB :
      ((uniSbasis q s t hq hqdeg j : uniSlin q s t) : AdjoinRoot q) =
        rootPowerDirection q s (frameTailPosition t j) := by
    change ((Module.Basis.span (uniDirection_linearIndependent q s t hq hqdeg) j :
      uniSlin q s t) : AdjoinRoot q) = uniDirection q s t j
    exact Module.Basis.coe_span_apply
      (uniDirection_linearIndependent q s t hq hqdeg) j
  rw [hB]

theorem uniPoint_eq_vertex
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (i : Fin (2 ^ t)) :
    uniPoint q S s t hq hqdeg i = uniVertex q S s t i := by
  unfold uniPoint uniOffset uniVertex
  rw [uniDirectionVector_coe (q := q) (s := s) (t := t) hq hqdeg ⟨0, by simp⟩,
    uniDirectionVector_coe (q := q) (s := s) (t := t) hq hqdeg i]
  rw [deBruijnFieldEmbedding_frameDifference (S := S) (q := q) (s := s) (t := t) i]
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (fun z => deBruijnFieldEmbedding S q (frameInputBits t ⟨0, by simp⟩) 0 + z)
  apply Finset.sum_congr rfl
  intro j hj
  rw [boolCoefficient_xor, add_smul]
  abel

theorem reversedNatBits_injective (t : ℕ) :
    Function.Injective (fun i : Fin (2 ^ t) => reversedNatBits t i) := by
  intro i j hij
  apply (finRotate (2 ^ t)).injective
  apply natBits_injective t
  funext k
  have h := congrFun hij ⟨t - 1 - k.val, by omega⟩
  change natBits t (finRotate (2 ^ t) i) ⟨t - 1 - (t - 1 - k.val), by omega⟩ =
    natBits t (finRotate (2 ^ t) j) ⟨t - 1 - (t - 1 - k.val), by omega⟩ at h
  have hk : k.val < t := k.isLt
  have ht : 0 < t := by omega
  have hrev : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin t) = k := by
    apply Fin.ext
    have hkle : k.val ≤ t - 1 := by omega
    apply (Nat.sub_eq_iff_eq_add (Nat.sub_le _ _)).2
    exact (Nat.add_sub_of_le hkle).symm
  rw [hrev] at h
  simpa [reversedNatBits] using h

theorem reversedNatBits_surjective (t : ℕ) :
    Function.Surjective (fun i : Fin (2 ^ t) => reversedNatBits t i) := by
  intro b
  let br : Fin t → Bool := fun j => b ⟨t - 1 - j.val, by omega⟩
  let j : Fin (2 ^ t) := (natBitsEquiv t).symm br
  let i : Fin (2 ^ t) := (finRotate (2 ^ t)).symm j
  refine ⟨i, ?_⟩
  funext k
  have hj := congrFun ((natBitsEquiv t).apply_symm_apply br)
    ⟨t - 1 - k.val, by omega⟩
  change natBits t j ⟨t - 1 - k.val, by omega⟩ =
    br ⟨t - 1 - k.val, by omega⟩ at hj
  dsimp [br] at hj
  have hk : k.val < t := k.isLt
  have ht : 0 < t := by omega
  have hrot : finRotate (2 ^ t) i = j :=
    (finRotate (2 ^ t)).apply_symm_apply j
  change reversedNatBits t i k = b k
  rw [reversedNatBits, hrot]
  have hrev : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin t) = k := by
    apply Fin.ext
    have hkle : k.val ≤ t - 1 := by omega
    apply (Nat.sub_eq_iff_eq_add (Nat.sub_le _ _)).2
    exact (Nat.add_sub_of_le hkle).symm
  rw [hrev] at hj
  simpa [reversedNatBits, br] using hj

end UniAffineInput

end Encode

/-! ## The low-degree extension of a coloring problem's constraint

This combines the two sections above. It is the first of the two "differences" that the proof
sketch of §6.2 lists between the Generalized deBruijn Graph Coloring problem and the
Structured-CktSAT of [BGH⁺04b] (the paper's citation of *Robust PCPs of Proximity, Shorter PCPs
and Applications to Coding*): the *fixed finite* data of a Definition 4.3 coloring problem has a
low-degree extension of degree `|H| · 2^{O(1)}` computable by an algebraic circuit whose size does
not grow with `t`. -/

section Coloring

variable {𝔹 𝔽 : Type*} [Field 𝔹] [Field 𝔽] [Fintype 𝔹] [Fintype 𝔽] [Algebra 𝔹 𝔽] [DecidableEq 𝔹]

/-- The element of `H ⊆ 𝔽` coding a value of a finite type `α` with `|α| ≤ 2^k` and `k ≤ h`: its
`k`-bit code, padded to `h` bits and read as a coordinate vector in the basis `bs` of `H`. -/
def hCode {α : Type*} [Fintype α] {k : ℕ} (hα : Fintype.card α ≤ 2 ^ k)
    {H : Submodule 𝔹 𝔽} {h : ℕ} (bs : Module.Basis (Fin h) 𝔹 H) (hk : k ≤ h) (a : α) : 𝔽 :=
  ((hOfBits bs (padBits hk (finBitEnc hα a)) : H) : 𝔽)

/-- **The low-degree extension of `f_color`.** For any Definition 4.3 coloring problem `P`, any
finite fields `𝔹 ⊆ 𝔽` with `|𝔹| = 2`, and any `h`-dimensional `𝔹`-subspace `H ⊆ 𝔽` roomy enough to
code `P`'s vertex types and colors in `k ≤ h` bits, there is an `𝔽`-algebraic circuit `ψ` on `4`
wires with

* `size ψ ≤ 40·2^{4k} + 4h(9h+2)` — the first summand depends only on `P`'s own (fixed, finite)
  data, not on `h`;
* `deg ψ ≤ |H|·2^{16k+1}` — the shape `|H|·2^d` of Theorem 5.5's bound;
* `ψ(code vt, code a, code b, code c) = 0` exactly when `f_color(vt, a, b, c) = 0`, i.e. exactly
  when the coloring constraint at a vertex of type `vt` whose color and successors' colors are
  `a, b, c` is satisfied.

This is precisely the shape Definition 6.3's constraint polynomial `ψ_t : 𝔽^4 → 𝔽^2` needs of its
first output coordinate, applied to `(T_i(x), A_i(x), A_{i+1}(Γ_{i,0}x), A_{i+1}(Γ_{i,1}x))`. -/
theorem exists_colorConstraint_lde (P : GeneralizedDeBruijnGraphColoring)
    [Nonempty P.VType] [Nonempty P.Color] (hq : Fintype.card 𝔹 = 2) (H : Submodule 𝔹 𝔽)
    {h k : ℕ} (bs : Module.Basis (Fin h) 𝔹 H) (hk : k ≤ h)
    (hV : Fintype.card P.VType ≤ 2 ^ k) (hC : Fintype.card P.Color ≤ 2 ^ k) :
    ∃ ψ : AlgCircuit 𝔽 4,
      ψ.size ≤ 40 * 2 ^ (4 * k) + 4 * h * (9 * h + 2) ∧
        ψ.poly.totalDegree ≤ Nat.card H * 2 ^ (4 * (4 * k) + 1) ∧
        ∀ (vt : P.VType) (a b c : P.Color),
          ψ.eval ![hCode hV bs hk vt, hCode hC bs hk a, hCode hC bs hk b, hCode hC bs hk c] =
            boolVal 𝔽 (P.colorConstraint vt a b c) := by
  classical
  obtain ⟨ψ, hsize, hdeg, heval⟩ :=
    exists_algCircuit_of_finFun_on (m := 4) hq H bs (blockVars 4 hk)
      (fun bits => P.colorConstraint
        (finBitDec fun c => bits (Fin.mkDivMod 0 c))
        (finBitDec fun c => bits (Fin.mkDivMod 1 c))
        (finBitDec fun c => bits (Fin.mkDivMod 2 c))
        (finBitDec fun c => bits (Fin.mkDivMod 3 c)))
  refine ⟨ψ, hsize, hdeg, fun vt a b c => ?_⟩
  have hb := heval ![padBits hk (finBitEnc hV vt), padBits hk (finBitEnc hC a),
    padBits hk (finBitEnc hC b), padBits hk (finBitEnc hC c)]
  have hvec : (fun j : Fin 4 => ((hOfBits bs
      (![padBits hk (finBitEnc hV vt), padBits hk (finBitEnc hC a),
        padBits hk (finBitEnc hC b), padBits hk (finBitEnc hC c)] j) : H) : 𝔽)) =
      ![hCode hV bs hk vt, hCode hC bs hk a, hCode hC bs hk b, hCode hC bs hk c] := by
    funext j
    fin_cases j <;> rfl
  rw [hvec] at hb
  rw [hb]
  norm_num [hCode, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

end Coloring

/-! ## Multivariate low-degree extension over a grid

Definition 6.3 asks for assignment *polynomials* `A_i : 𝔽^m → 𝔽` of total degree at most `m·2^h`
whose values on `H_t^m` encode a coloring. Turning an arbitrary coloring into such polynomials is
multivariate Lagrange interpolation over the grid `S^m` (`S = H_t`, `|S| = 2^h`), which is
what this section provides: `gridLDE` and `eval_gridLDE`, with the degree bound `m·|S|`, exactly
Definition 6.3's bound. It is used in `exists_multiAlgCSP_of_coloring` (below). -/

section GridLDE

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {m : ℕ}

/-- The Lagrange indicator of the grid point `a ∈ S^m`: the product over coordinates `j` and over
the other grid values `s ≠ a j` of `(x_j - s)/(a_j - s)`. -/
def gridIndicator (S : Finset 𝔽) (a : Fin m → 𝔽) : MvPolynomial (Fin m) 𝔽 :=
  ∏ j : Fin m, ∏ s ∈ S.erase (a j),
    MvPolynomial.C (a j - s)⁻¹ * (MvPolynomial.X j - MvPolynomial.C s)

/-- The low-degree extension of an arbitrary function on the grid `S^m ⊆ 𝔽^m`. -/
def gridLDE (S : Finset 𝔽) (f : (Fin m → 𝔽) → 𝔽) : MvPolynomial (Fin m) 𝔽 :=
  ∑ a ∈ Fintype.piFinset fun _ : Fin m => S, MvPolynomial.C (f a) * gridIndicator S a

theorem totalDegree_gridIndicator_le (S : Finset 𝔽) (a : Fin m → 𝔽) :
    (gridIndicator S a).totalDegree ≤ m * S.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hj : ∀ j : Fin m, (∏ s ∈ S.erase (a j),
      MvPolynomial.C (a j - s)⁻¹ * (MvPolynomial.X j - MvPolynomial.C s)).totalDegree
      ≤ S.card := by
    intro j
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hs : ∀ s ∈ S.erase (a j), (MvPolynomial.C (a j - s)⁻¹ *
        (MvPolynomial.X j - MvPolynomial.C s) : MvPolynomial (Fin m) 𝔽).totalDegree ≤ 1 := by
      intro s _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.X j - MvPolynomial.C s : MvPolynomial (Fin m) 𝔽).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact h1
    refine (Finset.sum_le_sum hs).trans ?_
    simpa using Finset.card_le_card (Finset.erase_subset _ _)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  simp [Finset.sum_const]

theorem totalDegree_gridLDE_le (S : Finset 𝔽) (f : (Fin m → 𝔽) → 𝔽) :
    (gridLDE S f).totalDegree ≤ m * S.card := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun a _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using totalDegree_gridIndicator_le S a

theorem eval_gridIndicator_self (S : Finset 𝔽) {a : Fin m → 𝔽} :
    MvPolynomial.eval a (gridIndicator S a) = 1 := by
  simp only [gridIndicator, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun s hs => ?_
  have hne : a j - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hs))
  field_simp

theorem eval_gridIndicator_of_ne (S : Finset 𝔽) {a x : Fin m → 𝔽} (hx : ∀ j, x j ∈ S)
    (hne : x ≠ a) : MvPolynomial.eval x (gridIndicator S a) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  simp only [gridIndicator, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, hx j⟩) ?_
  simp

/-- **The low-degree extension extends `f`**: on the grid `S^m`, `gridLDE S f` agrees with
`f`. Together with `totalDegree_gridLDE_le` this is the interpolation fact Definition 6.3's
assignment polynomials need (`S = H_t`, degree bound `m·|H_t| = m·2^h`). -/
theorem eval_gridLDE (S : Finset 𝔽) (f : (Fin m → 𝔽) → 𝔽) {x : Fin m → 𝔽} (hx : ∀ j, x j ∈ S) :
    MvPolynomial.eval x (gridLDE S f) = f x := by
  have hxmem : x ∈ Fintype.piFinset fun _ : Fin m => S := Fintype.mem_piFinset.mpr hx
  simp only [gridLDE, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single x]
  · rw [eval_gridIndicator_self]; ring
  · intro a _ hax
    rw [eval_gridIndicator_of_ne S hx (fun hc => hax hc.symm), mul_zero]
  · intro hc; exact absurd hxmem hc

/-- Every multivariate polynomial is computed by an algebraic circuit. In the §6.2 construction,
interpolation gives the vertex-type table as a polynomial, and this turns it into the `AlgCircuit`
stored in `MultiAlgCSP.T`. -/
theorem exists_algCircuit_of_mpoly_eval {R : Type*} [Field R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    ∃ C : AlgCircuit R n, ∀ x, C.eval x = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨AlgCircuit.const c, by simp [AlgCircuit.eval, MvPolynomial.eval_C]⟩
  | add p q ihp ihq =>
      obtain ⟨Cp, hp⟩ := ihp
      obtain ⟨Cq, hq⟩ := ihq
      refine ⟨AlgCircuit.add Cp Cq, ?_⟩
      intro x
      simp [AlgCircuit.eval, hp x, hq x, MvPolynomial.eval_add]
  | mul_X p i ih =>
      obtain ⟨Cp, hp⟩ := ih
      refine ⟨AlgCircuit.mul Cp (.var i), ?_⟩
      intro x
      simp [AlgCircuit.eval, hp x, MvPolynomial.eval_mul, MvPolynomial.eval_X]

end GridLDE

/-! ## Erratum E7: the defect of E6 in Definitions 6.1 and 6.3

Definition 6.1's condition (2), "for all `1 ≤ k ≤ K` we have `y_k = f_extract(A(I_t(k)))`", and
Definition 6.3's identical condition (2) constrain the assignment only at the *first `K`* input
positions, and neither `C_t`/`ψ_t` nor `f_extract` is given `K`. They therefore have exactly the
defect that erratum **E6** records for Definition 4.3's condition (2) (see `L47ConsistentWithInput`
and its section docstring); for Definitions 6.1 and 6.3 it is erratum **E7**. Acceptance is
*monotone decreasing* in the input length, since an assignment witnessing acceptance of an
extension `y'` of `y` satisfies strictly fewer conditions for `y` itself and so witnesses
acceptance of `y` too. Bounded halting is not monotone in that way (a machine that accepts iff the
cell to the right of its start position holds `1` rejects the empty input but accepts `(1)`), so
Theorems 6.2 and 6.4, as literally stated, are false for *any* setting of the parameters, just like
the literal Theorem 4.4.

The repair is the one of E6: also require that the input region *beyond* `y` extracts
to `⊥`. `ConsistentWithInput'`/`Satisfies'`/`Accepts'` below are Definitions 6.1/6.3 with that one
clause added, and the universality theorems are stated with them, matching
`GeneralizedDeBruijnGraphColoring.Accepts'`, which is what the corrected Theorem 4.4 uses. -/

namespace UniAlgCSP

variable {t d : ℕ} (P : UniAlgCSP t d)

/-- **The defect, made precise.** Definition 6.1's decision problem is *monotone decreasing* in the
input length: an assignment witnessing acceptance of `y` also witnesses acceptance of every prefix
of `y`, since condition (2) for a prefix is a sub-family of condition (2) for `y` and conditions
(1) and the degree bound do not mention the input at all. Bounded halting has no such monotonicity
(a machine may reject the empty input and accept `(1)`), so no setting of Definition 6.1's
parameters can make the literal Theorem 6.2 an `↔`. This is the defect of erratum E6 for
Definition 4.3, recorded for Definition 6.1 as erratum E7; see the section docstring. -/
theorem accepts_of_le {K K' : ℕ} (hKK' : K ≤ K') (hK' : K' ≤ 2 ^ t) (y : Fin K' → Bool)
    (h : P.Accepts K' hK' y) : P.Accepts K (hKK'.trans hK') (fun i => y (Fin.castLE hKK' i)) := by
  obtain ⟨A, hdeg, hsat, hcons⟩ := h
  exact ⟨A, hdeg, hsat, fun k => hcons (Fin.castLE hKK' k)⟩

/-- Definition 6.1's condition (2), **corrected** as in erratum E7: consistency with `y`
*plus* the clause saying where the input ends (every later position of `S_t` extracts to `⊥`). -/
def ConsistentWithInput' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) (A : Polynomial P.𝔽) : Prop :=
  P.ConsistentWithInput K hK y A ∧
    ∀ k : Fin (2 ^ t), K ≤ (k : ℕ) → P.extract (A.eval (P.I k).1) = none

/-- The corrected polynomial input witness specializes to the verifier-level
field-oracle predicate used by the sampled input test. -/
theorem inputConsistency_of_consistentWithInput'
    {K : ℕ} (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (A : Polynomial P.𝔽)
    (hA : P.ConsistentWithInput' K hK y A) :
    P.inputConsistency K hK y (fun x => A.eval x) := by
  rcases hA with ⟨hprefix, hsuffix⟩
  constructor
  · exact hprefix
  · exact hsuffix

/-- **Definition 6.1** with condition (2) corrected (erratum E7). -/
def Satisfies' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) (A : Polynomial P.𝔽) : Prop :=
  A.natDegree ≤ 2 ^ P.h ∧ P.SatisfiesConstraint A ∧ P.ConsistentWithInput' K hK y A

/-- **Definition 6.1**'s decision problem with condition (2) corrected (erratum E7). -/
def Accepts' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) : Prop :=
  ∃ A : Polynomial P.𝔽, P.Satisfies' K hK y A

theorem Accepts'.toAccepts {K : ℕ} {hK : K ≤ 2 ^ t} {y : Fin K → Bool} (h : P.Accepts' K hK y) :
    P.Accepts K hK y := by
  obtain ⟨A, hdeg, hsat, hcons, -⟩ := h
  exact ⟨A, hdeg, hsat, hcons⟩

end UniAlgCSP

namespace MultiAlgCSP

variable {m t : ℕ} [NeZero m] (P : MultiAlgCSP m t)

/-- **The defect, made precise** (the `MultiAlgCSP` twin of `UniAlgCSP.accepts_of_le`). -/
theorem accepts_of_le {K K' : ℕ} (hKK' : K ≤ K') (hK' : K' ≤ 2 ^ t) (y : Fin K' → Bool)
    (h : P.Accepts K' hK' y) : P.Accepts K (hKK'.trans hK') (fun i => y (Fin.castLE hKK' i)) := by
  obtain ⟨A, hdeg, hsat, hcons⟩ := h
  exact ⟨A, hdeg, hsat, fun k => hcons (Fin.castLE hKK' k)⟩

/-- Definition 6.3's condition (2), **corrected** as in erratum E7 (see the section
docstring). -/
def ConsistentWithInput' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (A : Fin ((t + 3) ^ 2) → (Fin m → P.𝔽) → P.𝔽) : Prop :=
  P.ConsistentWithInput K hK y A ∧
    ∀ k : Fin (2 ^ t), K ≤ (k : ℕ) → P.extract (A 0 (P.I k).1) = none

/-- **Definition 6.3** with condition (2) corrected (erratum E7). -/
def Satisfies' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool)
    (A : Fin ((t + 3) ^ 2) → MvPolynomial (Fin m) P.𝔽) : Prop :=
  (∀ i, (A i).totalDegree ≤ m * 2 ^ P.h) ∧
    P.SatisfiesConstraint (fun i x => MvPolynomial.eval x (A i)) ∧
    P.ConsistentWithInput' K hK y (fun i x => MvPolynomial.eval x (A i))

/-- **Definition 6.3**'s decision problem with condition (2) corrected (erratum E7). -/
def Accepts' (K : ℕ) (hK : K ≤ 2 ^ t) (y : Fin K → Bool) : Prop :=
  ∃ A : Fin ((t + 3) ^ 2) → MvPolynomial (Fin m) P.𝔽, P.Satisfies' K hK y A

theorem Accepts'.toAccepts {K : ℕ} {hK : K ≤ 2 ^ t} {y : Fin K → Bool} (h : P.Accepts' K hK y) :
    P.Accepts K hK y := by
  obtain ⟨A, hdeg, hsat, hcons, -⟩ := h
  exact ⟨A, hdeg, hsat, hcons⟩

end MultiAlgCSP

/-! ## Theorems 6.2 and 6.4

The univariate and multivariate constructions below follow the paper: the affine embedding of the
de Bruijn graph, finite tables for the fixed data of the coloring problem, and a padded carrier
subspace. The other ingredients (Lemmas 4.5, 4.6, 4.7 and Theorem 4.4 for a concrete machine)
are proved in `PCP.BGHSV05.Coloring` and composed here. -/

/-- **The remaining content of Theorem 6.2**: reduce, by the identity map on `(y, t)`, the
Generalized deBruijn Graph Coloring problem (Definition 4.3, corrected per erratum E6) to the
Univariate Algebraic CSP (Definition 6.1, corrected per erratum E7).

The paper's proof sketch says this arithmetization "is performed in 2 steps: First,
we embed the extended de Bruijn graph in an affine graph, and then we arithmetize the coloring
constraints to efficiently-computable low-degree polynomials", both "along the lines of [BS05]",
and gives no further detail.

* The *second* step: `exists_colorConstraint_lde` low-degree-extends `f_color`
  (and `exists_algCircuit_of_boolCircuit` does the same for any circuit-specified `f_v-type`).
* The graph step is split into layers. `PCP.BGHSV05.CSP.AffineEmbedding` gives the
  elementary injective coordinate embedding. `PCP.BGHSV05.CSP.FixedAffine` defines the
  fixed sixteen-map [BS05] affine family and its `FrameLaws` interface,
  `PCP.BGHSV05.CSP.ConcreteFrame` proves the required reversal-plus-cyclic-shift frame for
  the `k²` layer schedule, and `PCP.BGHSV05.CSP.AffineCovariance` proves the resulting
  affine covariance, including the finite-layer wrap.

The `UniAlgCSP` record, the finite-field size bound, the tagged completion value, and the
constraint outside the image are constructed in this proof; the reduction is the identity map,
as in the paper. `exists_uniAlgCSP_of_coloring_proper` gives a second construction, over the
low-power carrier, that also bounds the field dimension and the constraint degree; `theorem6_2`
uses that one. -/

theorem frameCoord_injective {k : ℕ} [NeZero k] (i : ℕ) :
    Function.Injective (FixedAffineEmbedding.frameCoord (k := k) i) := by
  intro a b hab
  apply Fin.ext
  have hmod := congrArg Fin.val hab
  have hZ := congrArg (fun n : ℕ => (n : ZMod k)) hmod
  simp only [FixedAffineEmbedding.frameCoord, Fin.val_mk] at hZ
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at hZ
  have hsubA :
      ((k - 1 - a.val : ℕ) : ZMod k) =
        (k : ZMod k) - 1 - (a.val : ZMod k) := by
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    rw [Nat.cast_sub (show a.val ≤ k - 1 by omega)]
    rw [Nat.cast_sub hk]
    norm_num
  have hsubB :
      ((k - 1 - b.val : ℕ) : ZMod k) =
        (k : ZMod k) - 1 - (b.val : ZMod k) := by
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    rw [Nat.cast_sub (show b.val ≤ k - 1 by omega)]
    rw [Nat.cast_sub hk]
    norm_num
  push_cast at hZ
  rw [hsubA, hsubB] at hZ
  simp only [ZMod.natCast_self] at hZ
  have hZcancel :
      (0 - 1 - (a.val : ZMod k)) = 0 - 1 - (b.val : ZMod k) := by
    exact add_left_cancel hZ
  have hcast : (a.val : ZMod k) = (b.val : ZMod k) :=
    sub_right_injective hZcancel
  have hv := congrArg (fun z : ZMod k => z.val) hcast
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hv

theorem concreteFrame_injective {k : ℕ} [NeZero k] (i : Fin (k ^ 2)) :
    Function.Injective
      (FixedAffineEmbedding.concreteFrame (k := k) (k ^ 2) i) := by
  intro w w' h
  have hcoord : Function.Injective
      (FixedAffineEmbedding.frameCoord (k := k) i.val) := frameCoord_injective i.val
  have hsurj : Function.Surjective
      (FixedAffineEmbedding.frameCoord (k := k) i.val) :=
    (Finite.injective_iff_surjective.mp hcoord)
  funext j
  obtain ⟨j', hj'⟩ := hsurj j
  have hh := congrFun h j'
  simp only [FixedAffineEmbedding.concreteFrame] at hh
  rw [hj'] at hh
  exact hh

theorem uniVertexEmbed_injective
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hprimitive : PrimitivePolynomial s S) (hs : 1 < s)
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree)
    (hlbound : (t + 3) ^ 2 < 2 ^ s - 1) :
    Function.Injective
      (FixedAffineEmbedding.vertexEmbed (s := s)
        (frame := FixedAffineEmbedding.concreteFrame (k := t + 3) ((t + 3) ^ 2)) S q :
        DeBruijnVertex (t + 3) ((t + 3) ^ 2) → AdjoinRoot q) := by
  intro u v huv
  let eu : (Fin (t + 3) → Bool) × Fin (2 ^ s - 1) :=
    (FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) u.1 u.2,
      ⟨u.1.val, u.1.isLt.trans hlbound⟩)
  let ev : (Fin (t + 3) → Bool) × Fin (2 ^ s - 1) :=
    (FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) v.1 v.2,
      ⟨v.1.val, v.1.isLt.trans hlbound⟩)
  have hev : eu = ev := by
    apply PCP.BenSassonSudan.deBruijnFieldEmbedding_injective hprimitive hs hq hqdeg
    simpa [eu, ev, FixedAffineEmbedding.vertexEmbed] using huv
  have hlayer : u.1 = v.1 := by
    apply Fin.ext
    exact congrArg (fun z => z.2.val) hev
  have hword : u.2 = v.2 := by
    have hframe : FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) u.1 u.2 =
        FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) v.1 v.2 := by
      exact congrArg Prod.fst hev
    have hframe' : FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) u.1 u.2 =
        FixedAffineEmbedding.concreteFrame ((t + 3) ^ 2) u.1 v.2 := by
      simpa [hlayer] using hframe
    exact concreteFrame_injective u.1 hframe'
  exact Prod.ext hlayer hword

theorem inputBits_index {t m : ℕ} (hm : m + 1 < 2 ^ t) :
    inputBits t ⟨m, by omega⟩ =
      natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + m) := by
  have h := inputBits_used (t := t) (K := m + 1) hm ⟨m, by omega⟩
  simpa using h

theorem inputBits_completion (t : ℕ) :
    inputBits t ⟨2 ^ t - 1, by
      have hpow : 0 < 2 ^ t := by positivity
      omega⟩ = natToDeBruijnBits (t + 3) (2 * 2 ^ t) := by
  simp only [inputBits]
  have hpow : 0 < 2 ^ t := by positivity
  have hrot : finRotate (2 ^ t)
      (⟨2 ^ t - 1, by omega⟩ : Fin (2 ^ t)) = ⟨0, by simp⟩ := by
    cases t with
    | zero => norm_num [finRotate_apply]
    | succ t =>
      have hn : 1 < 2 ^ (t + 1) := by
        have htwo : 2 ≤ 2 ^ (t + 1) := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (t + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add_eq_ite]
      simp only [Fin.val_one']
      rw [Nat.mod_eq_of_lt hn]
      rw [Nat.sub_add_cancel (by omega)]
      simp
  rw [hrot]
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc, natToDeBruijnBits]
    rw [Nat.testBit_eq_false_of_lt]
    rw [show 2 ^ (t + 2) = 4 * 2 ^ t by ring]
    omega
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc, natToDeBruijnBits]
      rw [show 2 * 2 ^ t = 2 ^ (t + 1) by ring]
      simp
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc, natToDeBruijnBits]
        rw [show 2 * 2 ^ t = 2 ^ (t + 1) by ring]
        simp
      · intro k
        have hk : k.val < t + 2 := by omega
        simp [natBits, Fin.snoc, natToDeBruijnBits, hk]
        rw [show 2 * 2 ^ t = 2 ^ (t + 1) by ring]
        simpa using (Nat.testBit_two_pow_add_gt
          (i := t + 1) (j := k.val) (by omega) 0)

theorem uniDirectionVector_injective
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree) :
    Function.Injective (uniDirectionVector q s t hq hqdeg) := by
  intro i j hij
  change
    (uniSbasis q s t hq hqdeg).equivFun.symm
        (fun k => boolCoefficient (reversedNatBits t i k)) =
      (uniSbasis q s t hq hqdeg).equivFun.symm
        (fun k => boolCoefficient (reversedNatBits t j k)) at hij
  have hrepr := congrArg (fun z => (uniSbasis q s t hq hqdeg).equivFun z) hij
  have hfun : (fun k => boolCoefficient (reversedNatBits t i k)) =
      (fun k => boolCoefficient (reversedNatBits t j k)) := by
    simpa only [LinearEquiv.apply_symm_apply] using hrepr
  apply reversedNatBits_injective t
  funext k
  apply boolCoefficient_injective
  exact congrFun hfun k

theorem uniDirectionVector_surjective
    {q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree) :
    Function.Surjective (uniDirectionVector q s t hq hqdeg) := by
  intro z
  let b : Fin t → Bool :=
    fun j => zmodTwoToBool ((uniSbasis q s t hq hqdeg).equivFun z j)
  obtain ⟨i, hi⟩ := reversedNatBits_surjective t b
  refine ⟨i, ?_⟩
  apply (uniSbasis q s t hq hqdeg).equivFun.injective
  funext j
  change
    ((uniSbasis q s t hq hqdeg).equivFun
      ((uniSbasis q s t hq hqdeg).equivFun.symm
        (fun k => boolCoefficient (reversedNatBits t i k)))) j =
      ((uniSbasis q s t hq hqdeg).equivFun z) j
  rw [LinearEquiv.apply_symm_apply]
  have hij := congrFun hi j
  dsimp [b] at hij
  rw [hij]
  exact boolCoefficient_zmodTwoToBool _

/-- The bijection `I_t` of Definition 6.1, from `Fin (2 ^ t)` onto the affine input subspace
`uniOffset + uniSlin`, sending `i` to `uniPoint i`. -/
noncomputable def uniInputEquiv
    {S q : Polynomial (ZMod 2)} {s t : ℕ} [Fact (Irreducible q)]
    (hq : q.Monic) (hqdeg : s + (t + 3) < q.natDegree) :
    Fin (2 ^ t) ≃
      {x : AdjoinRoot q //
        x - uniOffset q S s t hq hqdeg ∈ uniSlin q s t} := by
  let f : Fin (2 ^ t) →
      {x : AdjoinRoot q //
        x - uniOffset q S s t hq hqdeg ∈ uniSlin q s t} :=
    fun i => ⟨uniPoint q S s t hq hqdeg i, by
      unfold uniPoint
      rw [add_sub_cancel_left]
      exact (uniDirectionVector q s t hq hqdeg i).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have hpoint : uniPoint q S s t hq hqdeg i =
        uniPoint q S s t hq hqdeg j := congrArg Subtype.val hij
    have hsub := congrArg (fun z : AdjoinRoot q =>
      z - uniOffset q S s t hq hqdeg) hpoint
    have hdir : uniDirectionVector q s t hq hqdeg i =
        uniDirectionVector q s t hq hqdeg j := by
      apply Subtype.ext
      simpa [uniPoint, add_sub_cancel_left] using hsub
    exact uniDirectionVector_injective hq hqdeg hdir
  · intro x
    let z : uniSlin q s t :=
      ⟨x.1 - uniOffset q S s t hq hqdeg, x.2⟩
    obtain ⟨i, hi⟩ := uniDirectionVector_surjective hq hqdeg z
    refine ⟨i, ?_⟩
    apply Subtype.ext
    have hval := congrArg Subtype.val hi
    change uniOffset q S s t hq hqdeg +
        (uniDirectionVector q s t hq hqdeg i : AdjoinRoot q) = x.1
    rw [hval]
    change uniOffset q S s t hq hqdeg +
        (x.1 - uniOffset q S s t hq hqdeg) = x.1
    abel

/-- Decode a padded finite-type code, returning `none` for bit patterns outside the code image. -/
noncomputable def decodeBits {α : Type*} [Fintype α] {k h : ℕ}
    (hα : Fintype.card α ≤ 2 ^ k) (hk : k ≤ h) (b : Fin h → Bool) : Option α :=
  if hb : ∃ a, padBits hk (finBitEnc hα a) = b then
    some (Classical.choose hb)
  else none

theorem decodeBits_code {α : Type*} [Fintype α] {k h : ℕ}
    (hα : Fintype.card α ≤ 2 ^ k) (hk : k ≤ h) (a : α) :
    decodeBits hα hk (padBits hk (finBitEnc hα a)) = some a := by
  unfold decodeBits
  split
  · rename_i hb
    congr 1
    have hchoose := Classical.choose_spec hb
    have hlow : finBitEnc hα (Classical.choose hb) = finBitEnc hα a := by
      funext i
      have hi := congrFun hchoose (Fin.castLE hk i)
      simpa only [padBits_castLE] using hi
    have hbits := congrArg (bitsEquiv k) hlow
    have hfin :
        Fin.castLE hα (Fintype.equivFin α (Classical.choose hb)) =
          Fin.castLE hα (Fintype.equivFin α a) := by
      simpa [finBitEnc] using hbits
    exact (Fintype.equivFin α).injective
      ((Fin.castLE_injective hα) hfin)
  · rename_i hb
    exact False.elim (hb ⟨a, rfl⟩)

theorem decodeBits_some {α : Type*} [Fintype α] {k h : ℕ}
    (hα : Fintype.card α ≤ 2 ^ k) (hk : k ≤ h) {b : Fin h → Bool} {a : α}
    (ha : decodeBits hα hk b = some a) :
    padBits hk (finBitEnc hα a) = b := by
  unfold decodeBits at ha
  split at ha
  · rename_i hb
    have hc := Classical.choose_spec hb
    have heq : Classical.choose hb = a := Option.some.inj ha
    simpa [heq] using hc
  · rename_i hb
    simp at ha

theorem hBitsOf_hOfBits
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]
    {H : Submodule (ZMod 2) 𝔽} {h : ℕ}
    (bs : Module.Basis (Fin h) (ZMod 2) H) (b : Fin h → Bool) :
    hBitsOf bs (hOfBits bs b) = b := by
  funext i
  change zmodTwoToBool (bs.repr (hOfBits bs b) i) = b i
  rw [repr_hOfBits]
  simp [zmodTwoToBool]

theorem flipHBit_top_hBitsOf
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]
    {h : ℕ} (bs : Module.Basis (Fin h) (ZMod 2)
      (⊤ : Submodule (ZMod 2) 𝔽)) (i : Fin h) (x : 𝔽) :
    hBitsOf bs
        ⟨(bs.equivFun.symm
          (Function.update (bs.equivFun ⟨x, Submodule.mem_top⟩) i
            (1 - bs.equivFun ⟨x, Submodule.mem_top⟩ i))).1,
          Submodule.mem_top⟩ =
      Function.update (hBitsOf bs ⟨x, Submodule.mem_top⟩) i
        (!(hBitsOf bs ⟨x, Submodule.mem_top⟩ i)) := by
  let bx : Fin h → Bool := hBitsOf bs ⟨x, Submodule.mem_top⟩
  have hrepr (j : Fin h) :
      bs.repr ⟨x, Submodule.mem_top⟩ j = if bx j then 1 else 0 := by
    change bs.repr ⟨x, Submodule.mem_top⟩ j =
      boolCoefficient (zmodTwoToBool (bs.repr ⟨x, Submodule.mem_top⟩ j))
    exact (boolCoefficient_zmodTwoToBool _).symm
  have hflip :
      (bs.equivFun.symm
          (Function.update (bs.equivFun ⟨x, Submodule.mem_top⟩) i
            (1 - bs.equivFun ⟨x, Submodule.mem_top⟩ i))).1 =
        (hOfBits bs (Function.update bx i (!bx i))).1 := by
    apply congrArg Subtype.val
    apply bs.equivFun.injective
    funext j
    rw [bs.equivFun.apply_symm_apply]
    change
      (Function.update (bs.repr ⟨x, Submodule.mem_top⟩) i
        (1 - bs.repr ⟨x, Submodule.mem_top⟩ i)) j =
        bs.repr (hOfBits bs (Function.update bx i (!bx i))) j
    rw [repr_hOfBits]
    change
      (Function.update (bs.repr ⟨x, Submodule.mem_top⟩) i
        (1 - bs.repr ⟨x, Submodule.mem_top⟩ i)) j =
        if (Function.update bx i (!bx i)) j then 1 else 0
    by_cases hj : j = i
    · subst j
      simp [Function.update, hrepr]
      cases hbi : bx i <;> simp
    · simp [Function.update, hj, hrepr]
  rw [hflip]
  simpa [bx] using hBitsOf_hOfBits bs (Function.update bx i (!bx i))

theorem padBits_flip {k h : ℕ} (hk : k ≤ h) (w : Fin k → Bool) (i : Fin k) :
    padBits hk (flipBit w i) =
      Function.update (padBits hk w) (Fin.castLE hk i)
        (!(padBits hk w (Fin.castLE hk i))) := by
  funext j
  by_cases hj : (j : ℕ) < k
  · let j' : Fin k := ⟨j.val, hj⟩
    have hjcast : (Fin.castLE hk j' : Fin h) = j := by
      apply Fin.ext
      rfl
    rw [← hjcast]
    by_cases hji : j' = i
    · have hjidx : j = Fin.castLE hk i := by
        calc
          j = Fin.castLE hk j' := hjcast.symm
          _ = Fin.castLE hk i := congrArg (Fin.castLE hk) hji
      simp [padBits, flipBit, hji, Function.update]
    · simp [padBits, flipBit, hji, Function.update]
  · have hne : j ≠ Fin.castLE hk i := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castLE] at hv
      omega
    simp [padBits, hj, Function.update, hne]

theorem flipHBit_top_value
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod 2) 𝔽]
    {h : ℕ} (bs : Module.Basis (Fin h) (ZMod 2)
      (⊤ : Submodule (ZMod 2) 𝔽)) (b : Fin h → Bool) (i : Fin h) :
    (bs.equivFun.symm
        (Function.update (bs.equivFun ⟨(hOfBits bs b : 𝔽), Submodule.mem_top⟩) i
          (1 - bs.equivFun ⟨(hOfBits bs b : 𝔽), Submodule.mem_top⟩ i))).1 =
      (hOfBits bs (Function.update b i (!b i)) : 𝔽) := by
  have hflip := flipHBit_top_hBitsOf bs i (hOfBits bs b : 𝔽)
  have hxsub :
      (⟨(hOfBits bs b : 𝔽), Submodule.mem_top⟩ :
        (⊤ : Submodule (ZMod 2) 𝔽)) = hOfBits bs b := by
    apply Subtype.ext
    rfl
  have hbitsx :
      hBitsOf bs ⟨(hOfBits bs b : 𝔽), Submodule.mem_top⟩ = b := by
    rw [hxsub]
    exact hBitsOf_hOfBits bs b
  have hval := congrArg (fun z : Fin h → Bool => (hOfBits bs z : 𝔽)) hflip
  rw [hOfBits_hBitsOf, hbitsx] at hval
  simpa using hval

/-!
### The head-vertex tagged coloring codes

`exists_uniAlgCSP_of_coloring`, `ProperWitness.exists_at` and `ProperWitnessScratch.construct`
each build the same shape of gadget: bit-vector codewords for `P.Color`, tagged at one designated
coordinate to mark whether the codeword lives at the frame's distinguished "head" input vertex.
The definitions below are that gadget as top-level declarations; each of those proofs binds its
local name to one of them, applied to its own choice of field, basis-reconstruction map, tag
coordinate and bit widths, so other code can state facts about `headVertex`, `normalCode`,
`headCode` and `codeFor` without re-deriving the construction.

`q` is kept an explicit argument throughout (never bundled into an instance), and `hOfBitsF` is
passed as a plain function `(Fin h → Bool) → AdjoinRoot q` rather than as a
`Module.Basis`/`Submodule` pair, so none of these definitions carries any `Field`/`Algebra`
instance obligation of its own; this keeps them clear of the
`Algebra (ZMod 2) (AdjoinRoot q)` instance diamond, which causes slow elaboration. -/

/-- The distinguished "head" vertex of the length-`t` input frame: the last input coordinate
(index `2 ^ t - 1`). The coloring construction reserves this vertex for a tag-set ("head") codeword
instead of an ordinary payload symbol. -/
def headVertex (t : ℕ) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  (⟨0, by positivity⟩, inputBits t ⟨2 ^ t - 1, by
    have hpow : 0 < 2 ^ t := by positivity
    omega⟩)

/-- A bit-vector codeword for `c`: `c` encoded and zero-padded to width `h`, with the designated
`tag` coordinate forced to `bit`. This is the common shape behind `normalCode` (`bit = false`) and
`headCode` (`bit = true`). -/
def taggedColorCode {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q) (bit : Bool) (c : Color) : AdjoinRoot q :=
  hOfBitsF (Function.update (padBits hbits (finBitEnc hC c)) tag bit)

/-- The "normal" codeword for color `c`: the tag bit is cleared. -/
def normalCode {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q) (c : Color) : AdjoinRoot q :=
  taggedColorCode q hC hbits tag hOfBitsF false c

/-- The "head" codeword for color `c`: the tag bit is set, marking it as the coloring code
installed at the distinguished head vertex. -/
def headCode {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q) (c : Color) : AdjoinRoot q :=
  taggedColorCode q hC hbits tag hOfBitsF true c

open Classical in
/-- The codeword installed at vertex `v` for color `c`: the head codeword at the head vertex, the
normal codeword everywhere else. -/
def codeFor {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) (t : ℕ) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : Color) : AdjoinRoot q :=
  if v = headVertex t then headCode q hC hbits tag hOfBitsF c
  else normalCode q hC hbits tag hOfBitsF c

open Classical in
/-- `codeFor` unfolds to the head/normal case split, unconditionally in `v` and `c`. -/
theorem codeFor_eq {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) (t : ℕ) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : Color) :
    codeFor q t hC hbits tag hOfBitsF v c =
      if v = headVertex t then headCode q hC hbits tag hOfBitsF c
      else normalCode q hC hbits tag hOfBitsF c := rfl

/-- **The values of `codeFor` lie in every submodule containing the values of `hOfBitsF`.**
`codeFor` uses `hOfBitsF` only through `taggedColorCode`. With `hOfBitsF` the map `hOfBits` of a
basis of `H`, this gives the membership obligations `mem0`/`mem1`/`mem2` of `vertexLocalRule`
(there the membership is `Subtype.property`). -/
theorem codeFor_mem {Color : Type*} [Fintype Color] (q : Polynomial (ZMod 2)) (t : ℕ) {h cBits : ℕ}
    (hC : Fintype.card Color ≤ 2 ^ cBits) (hbits : cBits ≤ h) (tag : Fin h)
    (hOfBitsF : (Fin h → Bool) → AdjoinRoot q) (H : Submodule (ZMod 2) (AdjoinRoot q))
    (hmem : ∀ b : Fin h → Bool, hOfBitsF b ∈ H)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : Color) :
    codeFor q t hC hbits tag hOfBitsF v c ∈ H := by
  rw [codeFor_eq]
  split
  · exact hmem _
  · exact hmem _

theorem exists_uniAlgCSP_of_coloring (P : GeneralizedDeBruijnGraphColoring) :
    ∃ (d : ℕ) (R : (t : ℕ) → UniAlgCSP t d),
      ∀ (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔ (R t).Accepts' K hK.le y := by
  classical
  have succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; simp [Nat.mul_comm]
  have fixed (t : ℕ) :
      ∃ (R : UniAlgCSP t 17),
        ∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
          P.Accepts' t K y ↔ R.Accepts' K hK.le y := by
    obtain ⟨choice⟩ := exists_univariateFieldChoice t
    let cBits := Fintype.card P.Color + 1
    have hC : Fintype.card P.Color ≤ 2 ^ cBits := by
      dsimp [cBits]
      have hpow : 2 ^ Fintype.card P.Color ≤
          2 ^ (Fintype.card P.Color + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      exact (Nat.le_succ _).trans ((succ_le_two_pow _).trans hpow)
    obtain ⟨q, hq, hqdeg0, hqirr⟩ :=
      exists_irreduciblePolynomial (choice.s + choice.k + cBits + 2) (by omega)
    have hqdeg : choice.s + (t + 3) < q.natDegree := by
      have hst : choice.s + (t + 3) = choice.s + choice.k := by
        rw [choice.hk]
      rw [hst, hqdeg0]
      omega
    have hlbound : (t + 3) ^ 2 < 2 ^ choice.s - 1 := by
      simpa [choice.hk] using choice.hlbound
    have hCbits : cBits ≤ q.natDegree := by
      rw [hqdeg0]
      omega
    have htag : cBits < q.natDegree := by
      rw [hqdeg0]
      omega
    let : Fact (Irreducible q) := ⟨hqirr⟩
    let fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q) :=
      (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis
    let topBasis : Module.Basis (Fin q.natDegree) (ZMod 2)
        (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) :=
      fBasis.map Submodule.topEquiv.symm
    let : Module.Finite (ZMod 2) (AdjoinRoot q) :=
      Module.Finite.of_basis fBasis
    let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
    let : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
    have hfinrank : Module.finrank (ZMod 2) (AdjoinRoot q) = q.natDegree := by
      simpa [fBasis] using Module.finrank_eq_card_basis fBasis
    have hcardF : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot q), hfinrank]
      norm_num
    let frame := FixedAffineEmbedding.concreteFrame (k := t + 3) ((t + 3) ^ 2)
    let embed : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → AdjoinRoot q :=
      FixedAffineEmbedding.vertexEmbed (s := choice.s) (frame := frame) choice.S q
    have hembed : Function.Injective embed := by
      simpa [embed, frame, choice.hk] using
        (uniVertexEmbed_injective (S := choice.S) (q := q) (s := choice.s) (t := t)
          choice.hprimitive choice.hs hq hqdeg hlbound)
    let inputVertex (i : Fin (2 ^ t)) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
      (⟨0, by positivity⟩, inputBits t i)
    let headVertex := headVertex t
    have hembedInput (i : Fin (2 ^ t)) :
        embed (inputVertex i) = uniPoint q choice.S choice.s t hq hqdeg i := by
      rw [uniPoint_eq_vertex hq hqdeg i]
      simp only [embed, inputVertex, frame, FixedAffineEmbedding.vertexEmbed,
        uniVertex]
      rw [concreteFrame_zero_inputBits]
    have hvertexIndex_injective {a b : ℕ}
        (ha : a < 2 ^ (t + 3)) (hb : b < 2 ^ (t + 3))
        (hab : deBruijnVertexOfIndex t a = deBruijnVertexOfIndex t b) : a = b := by
      have hbits := congrArg Prod.snd hab
      have hnatBits : natBits (t + 3) ⟨a, ha⟩ = natBits (t + 3) ⟨b, hb⟩ := by
        funext j
        have hj := congrFun hbits j
        change a.testBit j.val = b.testBit j.val at hj
        simpa [natBits] using hj
      exact congrArg Fin.val ((natBits_injective (t + 3)) hnatBits)
    have hheadIndex :
        deBruijnVertexOfIndex t (2 * 2 ^ t) = headVertex := by
      apply Prod.ext
      · rfl
      · exact (inputBits_completion t).symm
    let extraInputVertex
        (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
      ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧
        2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
        v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
    have hextra_not_head {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
        (hv : extraInputVertex v) : v ≠ headVertex := by
      intro hhead
      obtain ⟨m, hm, hmbound, hvindex⟩ := hv
      have hindex :
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m) =
            deBruijnVertexOfIndex t (2 * 2 ^ t) := by
        exact hvindex.symm.trans (hhead.trans hheadIndex.symm)
      have hmbound' : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by
        rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
        exact hmbound
      have hpow : 0 < 2 ^ t := by positivity
      have hheadbound : 2 * 2 ^ t < 2 ^ (t + 3) := by
        rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
        omega
      have hEq := hvertexIndex_injective hmbound' hheadbound hindex
      omega
    let tag : Fin q.natDegree := ⟨cBits, htag⟩
    let clearTag : (Fin q.natDegree → Bool) → Fin q.natDegree → Bool :=
      fun b => Function.update b tag false
    let codeBits (c : P.Color) : Fin q.natDegree → Bool :=
      padBits hCbits (finBitEnc hC c)
    let normalBits (c : P.Color) : Fin q.natDegree → Bool :=
      Function.update (codeBits c) tag false
    let headBits (c : P.Color) : Fin q.natDegree → Bool :=
      Function.update (codeBits c) tag true
    have hclearCode (c : P.Color) (hb : Bool) :
        clearTag (Function.update (codeBits c) tag hb) = codeBits c := by
      funext i
      by_cases hi : i = tag
      · subst i
        have hcode : codeBits c tag = false := by
          simp [codeBits, tag, padBits]
        simp [clearTag, hcode]
      · simp [clearTag, hi]
    have hclearNormal (c : P.Color) :
        clearTag (normalBits c) = codeBits c := hclearCode c false
    have hclearHead (c : P.Color) :
        clearTag (headBits c) = codeBits c := hclearCode c true
    let payloadFromBits (b : Fin q.natDegree → Bool) : Option P.Color :=
      decodeBits hC hCbits (clearTag b)
    let extractFromBits (b : Fin q.natDegree → Bool) : Option Bool :=
      match payloadFromBits b with
      | some c => if b tag then none else P.extract c
      | none => none
    have hpNormal (c : P.Color) :
        payloadFromBits (normalBits c) = some c := by
      change decodeBits hC hCbits (clearTag (normalBits c)) = some c
      rw [hclearNormal c, decodeBits_code]
    have hpHead (c : P.Color) :
        payloadFromBits (headBits c) = some c := by
      change decodeBits hC hCbits (clearTag (headBits c)) = some c
      rw [hclearHead c, decodeBits_code]
    have heNormal (c : P.Color) :
        extractFromBits (normalBits c) = P.extract c := by
      dsimp [extractFromBits]
      rw [hpNormal]
      simp [normalBits]
    have heHead (c : P.Color) :
        extractFromBits (headBits c) = none := by
      dsimp [extractFromBits]
      rw [hpHead]
      simp [headBits]
    let bitsOf (z : AdjoinRoot q) : Fin q.natDegree → Bool :=
      hBitsOf topBasis ⟨z, Submodule.mem_top⟩
    let hOfBitsF (b : Fin q.natDegree → Bool) : AdjoinRoot q :=
      (hOfBits topBasis b : AdjoinRoot q)
    have hbits_hOfBits (b : Fin q.natDegree → Bool) :
        bitsOf (hOfBitsF b) = b := by
      change hBitsOf topBasis (hOfBits topBasis b) = b
      exact hBitsOf_hOfBits topBasis b
    let colorOf (z : AdjoinRoot q) : Option P.Color := payloadFromBits (bitsOf z)
    let extractValue (z : AdjoinRoot q) : Option Bool :=
      extractFromBits (bitsOf z)
    let normalCode : P.Color → AdjoinRoot q := normalCode q hC hCbits tag hOfBitsF
    let headCode : P.Color → AdjoinRoot q := headCode q hC hCbits tag hOfBitsF
    have hcolorNormal (c : P.Color) : colorOf (normalCode c) = some c := by
      change payloadFromBits (bitsOf (hOfBitsF (normalBits c))) = some c
      rw [hbits_hOfBits, hpNormal]
    have hcolorHead (c : P.Color) : colorOf (headCode c) = some c := by
      change payloadFromBits (bitsOf (hOfBitsF (headBits c))) = some c
      rw [hbits_hOfBits, hpHead]
    have hextractNormal (c : P.Color) : extractValue (normalCode c) = P.extract c := by
      change extractFromBits (bitsOf (hOfBitsF (normalBits c))) = P.extract c
      rw [hbits_hOfBits, heNormal]
    have hextractHead (c : P.Color) : extractValue (headCode c) = none := by
      change extractFromBits (bitsOf (hOfBitsF (headBits c))) = none
      rw [hbits_hOfBits, heHead]
    let blockBits (b : Fin (18 * q.natDegree) → Bool) (j : Fin 18) :
        Fin q.natDegree → Bool :=
      fun c => b (Fin.mkDivMod j c)
    let badColor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
        (a b c : P.Color) : Bool :=
      constraintBool
        (P.colorConstraint (P.vType t v) a b c = false)
    let badTag (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
        (b : Fin q.natDegree → Bool) : Bool :=
      constraintBool (b tag = if v = headVertex then true else false)
    let neighborIndex (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) : Fin 16 :=
      FixedAffineEmbedding.affineNeighborIndex frame choice.S v.1 v.2 branch
    let g : (Fin (18 * q.natDegree) → Bool) → Bool := fun bits =>
      if hv : ∃ v, hOfBitsF (blockBits bits 0) = embed v then
        let v := Classical.choose hv
        match payloadFromBits (blockBits bits 1),
            payloadFromBits (blockBits bits
              (Fin.succ (Fin.succ (neighborIndex v false)))),
            payloadFromBits (blockBits bits
              (Fin.succ (Fin.succ (neighborIndex v true)))) with
        | some a, some b, some c =>
            badColor v a b c || badTag v (blockBits bits 1) ||
              if extraInputVertex v then
                if v = headVertex then false else constraintBool (P.extract a = none)
              else false
        | _, _, _ => true
      else false
    obtain ⟨circuit, _hsize, _hdegree, hcircuit⟩ :=
      exists_algCircuit_of_finFun_on_eval
        (H := (⊤ : Submodule (ZMod 2) (AdjoinRoot q))) topBasis
        (m := 18) (n := 18 * q.natDegree) (vars := fun i => i) g
    let slopes : Fin 17 → AdjoinRoot q :=
      Fin.cases 1 (fun j =>
        (FixedAffineEmbedding.affineMaps
          (s := choice.s) (k := t + 3) (l := (t + 3) ^ 2) choice.S q j).slope)
    let offsets : Fin 17 → AdjoinRoot q :=
      Fin.cases 0 (fun j =>
        (FixedAffineEmbedding.affineMaps
          (s := choice.s) (k := t + 3) (l := (t + 3) ^ 2) choice.S q j).offset)
    let extract : AdjoinRoot q → Option Bool := extractValue
    let R : UniAlgCSP t 17 := {
      𝔹 := ZMod 2
      𝔽 := AdjoinRoot q
      instFintype𝔽 := inferInstance
      H := ⊤
      h := q.natDegree
      basis := topBasis
      slope := slopes
      offset := offsets
      C := circuit
      Soffset := uniOffset q choice.S choice.s t hq hqdeg
      Slin := uniSlin q choice.s t
      hSoffset_mem := Submodule.mem_top
      hSlin_le := le_top
      Sbasis := uniSbasis q choice.s t hq hqdeg
      I := uniInputEquiv (S := choice.S) (q := q) hq hqdeg
      extract := extract
    }
    have hidentity (x : AdjoinRoot q) : R.neighborhood 0 x = x := by
      simp [R, UniAlgCSP.neighborhood, slopes, offsets]
    have hneighbor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
        R.neighborhood (Fin.succ (neighborIndex v branch)) (embed v) =
          embed (deBruijnSucc v branch) := by
      change R.neighborhood (Fin.succ (neighborIndex (v.1, v.2) branch))
          (embed (v.1, v.2)) = embed (deBruijnSucc (v.1, v.2) branch)
      simpa [R, UniAlgCSP.neighborhood, slopes, offsets, neighborIndex, embed, frame,
        FixedAffineEmbedding.affineNeighborMap, AffineMap.eval] using
        (FixedAffineEmbedding.affineNeighbor_covariance_concrete
          (S := choice.S) (q := q) choice.hs choice.hS choice.hSdeg choice.hperiod
          hlbound v.1 v.2 branch)
    refine ⟨R, ?_⟩
    have hI (i : Fin (2 ^ t)) :
        (R.I i).1 = uniPoint q choice.S choice.s t hq hqdeg i := rfl
    have hblock_bits (x : Fin 18 → AdjoinRoot q)
        (hx : ∀ j, x j ∈ (⊤ : Submodule (ZMod 2) (AdjoinRoot q)))
        (j : Fin 18) :
        blockBits (fun i =>
          hBitsOf topBasis ⟨x i.divNat, hx i.divNat⟩ i.modNat) j = bitsOf (x j) := by
      funext c
      simp [blockBits, bitsOf]
    intro K y hK
    constructor
    · rintro ⟨C, hSat, hCons⟩
      let colorValue (z : AdjoinRoot q) : AdjoinRoot q :=
        if hz : ∃ v, embed v = z then
          let v := Classical.choose hz
          if v = headVertex then headCode (C v) else normalCode (C v)
        else 0
      let A : Polynomial (AdjoinRoot q) :=
        Lagrange.interpolate (Finset.univ : Finset (AdjoinRoot q)) id colorValue
      have hcolorValue (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          colorValue (embed v) =
            if v = headVertex then headCode (C v) else normalCode (C v) := by
        unfold colorValue
        split
        · rename_i hz
          have hchoose := Classical.choose_spec hz
          have hcv : Classical.choose hz = v := hembed hchoose
          simp [hcv]
        · rename_i hz
          exact False.elim (hz ⟨v, rfl⟩)
      have hA_embed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          A.eval (embed v) =
            if v = headVertex then headCode (C v) else normalCode (C v) := by
        have hinj : Set.InjOn id
            (↑(Finset.univ : Finset (AdjoinRoot q)) : Set (AdjoinRoot q)) := by
          intro a _ b _ h
          exact h
        have hev := Lagrange.eval_interpolate_at_node
          (s := (Finset.univ : Finset (AdjoinRoot q))) (v := id) (r := colorValue)
          hinj (Finset.mem_univ (embed v))
        calc
          A.eval (embed v) = colorValue (embed v) := by simpa [A] using hev
          _ = _ := hcolorValue v
      have hpayload_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          payloadFromBits (bitsOf (A.eval (embed v))) = some (C v) := by
        rw [hA_embed]
        by_cases hv : v = headVertex
        · rw [ite_eq_left hv]
          simp only [headCode, PCP.BGHSV05.headCode, taggedColorCode]
          rw [hbits_hOfBits, hpHead]
        · rw [ite_eq_right hv]
          simp only [normalCode, PCP.BGHSV05.normalCode, taggedColorCode]
          rw [hbits_hOfBits, hpNormal]
      have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          extractValue (A.eval (embed v)) =
            if v = headVertex then none else P.extract (C v) := by
        dsimp [extractValue]
        rw [hA_embed]
        by_cases hv : v = headVertex
        · simp only [ite_eq_left hv]
          simp only [headCode, PCP.BGHSV05.headCode, taggedColorCode]
          rw [hbits_hOfBits, heHead]
        · simp only [ite_eq_right hv]
          simp only [normalCode, PCP.BGHSV05.normalCode, taggedColorCode]
          rw [hbits_hOfBits, heNormal]
      have htag_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          bitsOf (A.eval (embed v)) tag = if v = headVertex then true else false := by
        rw [hA_embed]
        by_cases hv : v = headVertex
        · simp only [ite_eq_left hv]
          simp only [headCode, PCP.BGHSV05.headCode, taggedColorCode]
          rw [hbits_hOfBits]
          simp
        · simp only [ite_eq_right hv]
          simp only [normalCode, PCP.BGHSV05.normalCode, taggedColorCode]
          rw [hbits_hOfBits]
          simp
      have hAdeg : A.natDegree ≤ 2 ^ q.natDegree := by
        have hinj : Set.InjOn id
            (↑(Finset.univ : Finset (AdjoinRoot q)) : Set (AdjoinRoot q)) := by
          intro a _ b _ h
          exact h
        have hle : A.natDegree ≤ Fintype.card (AdjoinRoot q) := by
          by_cases hzero : A = 0
          · rw [hzero]
            simp
          · have hdeg :
                A.degree < ((Finset.univ : Finset (AdjoinRoot q)).card : WithBot ℕ) :=
              Lagrange.degree_interpolate_lt
                (s := (Finset.univ : Finset (AdjoinRoot q))) (v := id)
                (r := colorValue) hinj
            have hlt : A.natDegree <
                (Finset.univ : Finset (AdjoinRoot q)).card :=
              (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hdeg
            simpa using Nat.le_of_lt hlt
        simpa [hcardF] using hle
      have hsatA : R.SatisfiesConstraint A := by
        intro x hx
        let args := R.evalArgs A x
        have hxargs : ∀ j, args j ∈ (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) := by
          intro j
          exact Submodule.mem_top
        let b : Fin (18 * q.natDegree) → Bool := fun i =>
          hBitsOf topBasis ⟨args i.divNat, hxargs i.divNat⟩ i.modNat
        have hblock (j : Fin 18) : blockBits b j = bitsOf (args j) := by
          simpa [b] using hblock_bits args hxargs j
        have hb0 : blockBits b 0 = bitsOf x := by
          simpa [args, UniAlgCSP.evalArgs] using hblock 0
        have hb1 : blockBits b 1 =
            bitsOf (A.eval (R.neighborhood 0 x)) := by
          simpa [args, UniAlgCSP.evalArgs] using hblock 1
        have hbn (j : Fin 16) :
            blockBits b (Fin.succ (Fin.succ j)) =
              bitsOf (A.eval (R.neighborhood (Fin.succ j) x)) := by
          simpa [args, UniAlgCSP.evalArgs] using
            hblock (Fin.succ (Fin.succ j))
        have hraw : hOfBitsF (blockBits b 0) = x := by
          rw [hb0]
          change (hOfBits topBasis (hBitsOf topBasis ⟨x, hx⟩) : AdjoinRoot q) = x
          rw [hOfBits_hBitsOf]
        have hg : g b = false := by
          by_cases himage : ∃ v, hOfBitsF (blockBits b 0) = embed v
          · let v := Classical.choose himage
            have hxv : x = embed v := by
              exact hraw.symm.trans (Classical.choose_spec himage)
            have hown : payloadFromBits (blockBits b 1) = some (C v) := by
              rw [hb1, hidentity, hxv]
              exact hpayload_at v
            have hnb (branch : Bool) :
                payloadFromBits (blockBits b
                  (Fin.succ (Fin.succ (neighborIndex v branch)))) =
                  some (C (deBruijnSucc v branch)) := by
              rw [hbn, hxv, hneighbor]
              exact hpayload_at _
            have htaggood : badTag v (blockBits b 1) = false := by
              apply (constraintBool_eq_false_iff _).2
              rw [hb1, hidentity, hxv]
              exact htag_at v
            have hblankgood :
                (if extraInputVertex v then
                  if v = headVertex then false else
                    constraintBool (P.extract (C v) = none)
                else false) = false := by
              by_cases hvh : v = headVertex
              · simp [hvh]
              · by_cases he : extraInputVertex v
                · have he' : extraInputVertex v := he
                  obtain ⟨m, hm, hmbound, hvindex⟩ := he
                  have hblank := hCons.2 m (by omega) hmbound
                  have hblankv : P.extract (C v) = none := by
                    simpa [hvindex] using hblank
                  have hbad := (constraintBool_eq_false_iff _).2 hblankv
                  simp [he', hvh, hbad]
                · simp [he]
            have hbadcolor :
                badColor v (C v) (C (deBruijnSucc v false))
                  (C (deBruijnSucc v true)) = false := by
              apply (constraintBool_eq_false_iff _).2
              exact hSat v
            have hchoose : Classical.choose himage = v := rfl
            dsimp [g]
            rw [dite_eq_left himage, hchoose]
            simp only [hown, hnb false, hnb true]
            rw [hbadcolor, htaggood, hblankgood]
            rfl
          · dsimp [g]
            rw [dite_eq_right himage]
        change circuit.eval (R.evalArgs A x) = 0
        have heval := hcircuit (R.evalArgs A x) hxargs
        have heval' : circuit.eval (R.evalArgs A x) = boolVal (AdjoinRoot q) (g b) := by
          simpa [b] using heval
        rw [heval', hg]
        rfl
      have hinput : R.ConsistentWithInput K hK.le y A := by
        intro i
        let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
        let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
        have hvinput : inputVertex j = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := i.val) (by omega)
        have hvnothead : inputVertex j ≠ headVertex := by
          intro hh
          have hbits : inputBits t j = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t j = (inputVertex j).2 := rfl
              _ = (headVertex).2 := congrArg Prod.snd hh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hij : j = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have := congrArg Fin.val hij
          dsimp [j] at this
          omega
        have hpoint : (R.I j).1 = embed v := by
          rw [hI j, ← hembedInput j, hvinput]
        change extractValue (A.eval (R.I ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩).1) = some (y i)
        rw [show (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) = j by rfl,
          hpoint, hextract_at v, ite_eq_right (by simpa [hvinput] using hvnothead)]
        exact hCons.1 i
      have hblank : ∀ k : Fin (2 ^ t), K ≤ (k : ℕ) →
          R.extract (A.eval (R.I k).1) = none := by
        intro k hk
        by_cases hdirect : k.val + 1 < 2 ^ t
        · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
            deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + k.val)
          have hvinput : inputVertex k = v := by
            apply Prod.ext
            · rfl
            · simpa [inputVertex, v, deBruijnVertexOfIndex] using
                inputBits_index (t := t) (m := k.val) hdirect
          have hpoint : (R.I k).1 = embed v := by
            rw [hI k, ← hembedInput k, hvinput]
          have hblankv := hCons.2 k.val (by omega)
            (by omega : 2 * 2 ^ t + 1 + k.val < 8 * 2 ^ t)
          have hvnothead : v ≠ headVertex := by
            intro hvh
            have hbits : inputBits t k = inputBits t
                ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := by
              calc
                inputBits t k = (inputVertex k).2 := rfl
                _ = v.2 := congrArg Prod.snd hvinput
                _ = (headVertex).2 := congrArg Prod.snd hvh
                _ = inputBits t ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := rfl
            have hfin : k = ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := inputBits_injective t hbits
            have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
            have hnot : ¬ (2 ^ t - 1 + 1 < 2 ^ t) := by
              have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
                have hone : 1 ≤ 2 ^ t :=
                  Nat.one_le_iff_ne_zero.mpr (by positivity)
                rw [Nat.sub_add_cancel hone]
              exact Nat.not_lt_of_ge hle
            exact hnot (by simpa [hval] using hdirect)
          change extractValue (A.eval (R.I k).1) = none
          rw [hpoint, hextract_at v, ite_eq_right hvnothead]
          exact hblankv
        · have hlast : k = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
            apply Fin.ext
            have hs : k.val + 1 = 2 ^ t := Nat.le_antisymm
              (Nat.succ_le_of_lt k.isLt)
              (Nat.le_of_not_gt (a := k.val + 1) (b := 2 ^ t) hdirect)
            have hval := congrArg (fun n => n - 1) hs
            simpa [Nat.add_sub_cancel] using hval
          rw [hlast]
          change extractValue (A.eval (R.I ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩).1) = none
          rw [hI, ← hembedInput, hextract_at]
          exact ite_eq_left rfl
      exact ⟨A, hAdeg, hsatA, hinput, hblank⟩
    · rintro ⟨A, _hAdeg, hSat, hCons⟩
      let bitVector (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          Fin (18 * q.natDegree) → Bool := fun i =>
        hBitsOf topBasis ⟨(R.evalArgs A (embed v)) i.divNat,
          Submodule.mem_top⟩ i.modNat
      have hblockAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (j : Fin 18) :
          blockBits (bitVector v) j = bitsOf (R.evalArgs A (embed v) j) := by
        simpa [bitVector] using
          hblock_bits (R.evalArgs A (embed v)) (fun _ => Submodule.mem_top) j
      have hrawAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          hOfBitsF (blockBits (bitVector v) 0) = embed v := by
        have hb0 : blockBits (bitVector v) 0 = bitsOf (embed v) := by
          simpa [UniAlgCSP.evalArgs] using hblockAt v 0
        rw [hb0]
        change (hOfBits topBasis (hBitsOf topBasis ⟨embed v, Submodule.mem_top⟩) :
          AdjoinRoot q) = embed v
        rw [hOfBits_hBitsOf]
      have hmatchAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          (match payloadFromBits (blockBits (bitVector v) 1),
            payloadFromBits (blockBits (bitVector v)
              (Fin.succ (Fin.succ (neighborIndex v false)))),
            payloadFromBits (blockBits (bitVector v)
              (Fin.succ (Fin.succ (neighborIndex v true)))) with
          | some a, some b, some c =>
              badColor v a b c || badTag v (blockBits (bitVector v) 1) ||
                if extraInputVertex v then
                  if v = headVertex then false else constraintBool (P.extract a = none)
                else false
          | _, _, _ => true) = false := by
        have hxargs : ∀ j, (R.evalArgs A (embed v)) j ∈
            (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) := fun _ => Submodule.mem_top
        have heval := hcircuit (R.evalArgs A (embed v)) hxargs
        have hzero := hSat (embed v) Submodule.mem_top
        change circuit.eval (R.evalArgs A (embed v)) = 0 at hzero
        have hg : g (bitVector v) = false := by
          have heval' : circuit.eval (R.evalArgs A (embed v)) =
              boolVal (AdjoinRoot q) (g (bitVector v)) := by
            simpa [bitVector] using heval
          have hz : boolVal (AdjoinRoot q) (g (bitVector v)) = 0 := by
            rw [← heval']
            exact hzero
          cases hgb : g (bitVector v) <;> simp [hgb] at hz ⊢
        have himage : ∃ u, hOfBitsF (blockBits (bitVector v) 0) = embed u :=
          ⟨v, hrawAt v⟩
        have hchoose : Classical.choose himage = v := by
          have heq : embed (Classical.choose himage) = embed v :=
            (Classical.choose_spec himage).symm.trans (hrawAt v)
          exact hembed heq
        dsimp [g] at hg
        rw [dite_eq_left himage, hchoose] at hg
        exact hg
      have hcolor_exists (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          ∃ c : P.Color, colorOf (A.eval (embed v)) = some c := by
        have hmatch := hmatchAt v
        have hown : ∃ c : P.Color,
            payloadFromBits (blockBits (bitVector v) 1) = some c := by
          by_contra hnone
          have hnone' : payloadFromBits (blockBits (bitVector v) 1) = none := by
            cases hv : payloadFromBits (blockBits (bitVector v) 1) with
            | none => rfl
            | some c => exact False.elim (hnone ⟨c, hv⟩)
          simp [hnone'] at hmatch
        obtain ⟨c, hc⟩ := hown
        refine ⟨c, ?_⟩
        change payloadFromBits (bitsOf (A.eval (embed v))) = some c
        have harg : R.evalArgs A (embed v) 1 =
            A.eval (embed v) := by
          simp [UniAlgCSP.evalArgs, hidentity]
        rw [← harg, ← hblockAt v 1]
        exact hc
      choose C hC using hcolor_exists
      have hlocal (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
          P.colorConstraint (P.vType t v) (C v)
              (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false ∧
            bitsOf (A.eval (embed v)) tag =
              (if v = headVertex then true else false) ∧
            (if extraInputVertex v then
              if v = headVertex then false else constraintBool (P.extract (C v) = none)
             else false) = false := by
        have harg1 : R.evalArgs A (embed v) 1 =
            A.eval (R.neighborhood 0 (embed v)) := by
          simp [UniAlgCSP.evalArgs]
        have hblock1 : blockBits (bitVector v) 1 =
            bitsOf (A.eval (embed v)) := by
          rw [hblockAt v 1, harg1, hidentity]
        have hown : payloadFromBits (blockBits (bitVector v) 1) = some (C v) := by
          rw [hblock1]
          exact hC v
        have hnb (branch : Bool) :
            payloadFromBits (blockBits (bitVector v)
              (Fin.succ (Fin.succ (neighborIndex v branch)))) =
              some (C (deBruijnSucc v branch)) := by
          rw [hblockAt v (Fin.succ (Fin.succ (neighborIndex v branch)))]
          have harg : R.evalArgs A (embed v)
                (Fin.succ (Fin.succ (neighborIndex v branch))) =
              A.eval (R.neighborhood (Fin.succ (neighborIndex v branch)) (embed v)) := by
            simp [UniAlgCSP.evalArgs]
          rw [harg]
          rw [hneighbor]
          exact hC _
        have hmatch := hmatchAt v
        have hor :
            ((badColor v (C v) (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) ||
                badTag v (blockBits (bitVector v) 1)) ||
              (if extraInputVertex v then
                if v = headVertex then false else constraintBool (P.extract (C v) = none)
               else false)) = false := by
          rw [hown, hnb false, hnb true] at hmatch
          simpa only using hmatch
        have hparts := Bool.or_eq_false_iff.mp hor
        have hparts' := Bool.or_eq_false_iff.mp hparts.1
        have hconstraint :
            P.colorConstraint (P.vType t v) (C v)
                (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false := by
          apply (constraintBool_eq_false_iff _).mp
          simpa [badColor] using hparts'.1
        have htagval :
            bitsOf (A.eval (embed v)) tag = if v = headVertex then true else false := by
          have htaggood := hparts'.2
          apply (constraintBool_eq_false_iff _).mp
          simpa [badTag, hblock1] using htaggood
        exact ⟨hconstraint, htagval, hparts.2⟩
      have hSatC : P.SatisfiesColoringConstraints t C := by
        intro v
        exact (hlocal v).1
      have hInputC : P.ConsistentWithInput t K y C := by
        intro i
        let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
        let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
        have hvinput : inputVertex j = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := i.val) (by omega)
        have htagval := (hlocal v).2.1
        have hvnothead : v ≠ headVertex := by
          intro hvh
          have hbits : inputBits t j = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t j = (inputVertex j).2 := rfl
              _ = v.2 := congrArg Prod.snd hvinput
              _ = (headVertex).2 := congrArg Prod.snd hvh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hij : j = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have := congrArg Fin.val hij
          dsimp [j] at this
          omega
        have hz : extractValue (A.eval (embed v)) = some (y i) := by
          have hR := hCons.1 i
          rw [hI j, ← hembedInput j, hvinput] at hR
          change extractValue (A.eval (embed v)) = some (y i) at hR
          exact hR
        have hpayload := hC v
        have htagfalse : bitsOf (A.eval (embed v)) tag = false := by
          simpa [hvnothead] using htagval
        have hextract : extractValue (A.eval (embed v)) =
            if bitsOf (A.eval (embed v)) tag then none else P.extract (C v) := by
          change (match colorOf (A.eval (embed v)) with
            | some c => if bitsOf (A.eval (embed v)) tag then none else P.extract c
            | none => none) = _
          rw [hpayload]
        rw [hextract, htagfalse] at hz
        exact hz
      have hBlankC : ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
          P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none := by
        intro m hm hmbound
        by_cases hdirect : m + 1 < 2 ^ t
        · let k : Fin (2 ^ t) := ⟨m, by omega⟩
          let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
            deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
          have hvinput : inputVertex k = v := by
            apply Prod.ext
            · rfl
            · simpa [inputVertex, v, deBruijnVertexOfIndex] using
                inputBits_index (t := t) (m := m) hdirect
          have hpoint : (R.I k).1 = embed v := by
            rw [hI k, ← hembedInput k, hvinput]
          have hnone := hCons.2 k (by simpa [k] using hm)
          rw [hpoint] at hnone
          change extractValue (A.eval (embed v)) = none at hnone
          have htagval := (hlocal v).2.1
          have hvnothead : v ≠ headVertex := by
            intro hvh
            have hbits : inputBits t k = inputBits t
                ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := by
              calc
                inputBits t k = (inputVertex k).2 := rfl
                _ = v.2 := congrArg Prod.snd hvinput
                _ = (headVertex).2 := congrArg Prod.snd hvh
                _ = inputBits t ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := rfl
            have hfin : k = ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := inputBits_injective t hbits
            have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
            have hone : 1 ≤ 2 ^ t :=
              Nat.one_le_iff_ne_zero.mpr (by positivity)
            have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
              rw [Nat.sub_add_cancel hone]
            have hnot : ¬ ((2 ^ t - 1) + 1 < 2 ^ t) := Nat.not_lt_of_ge hle
            have hmval : m = 2 ^ t - 1 := by simpa [k] using hval
            exact hnot (by simpa [hmval] using hdirect)
          have htagfalse : bitsOf (A.eval (embed v)) tag = false := by
            simpa [hvnothead] using htagval
          have hpayload := hC v
          have hextract : extractValue (A.eval (embed v)) =
              if bitsOf (A.eval (embed v)) tag then none else P.extract (C v) := by
            change (match colorOf (A.eval (embed v)) with
              | some c => if bitsOf (A.eval (embed v)) tag then none else P.extract c
              | none => none) = _
            rw [hpayload]
          rw [hextract, htagfalse] at hnone
          simpa [v] using hnone
        · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
            deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
          have hmextra : 2 ^ t - 1 ≤ m := by
            have hge : 2 ^ t ≤ m + 1 :=
              Nat.le_of_not_gt (a := m + 1) (b := 2 ^ t) hdirect
            omega
          have hvextra : extraInputVertex v := ⟨m, hmextra, hmbound, rfl⟩
          have hguard := (hlocal v).2.2
          have hnothead := hextra_not_head hvextra
          have hbad : constraintBool (P.extract (C v) = none) = false := by
            simpa [hvextra, hnothead] using hguard
          have hnone := (constraintBool_eq_false_iff _).mp hbad
          simpa [v] using hnone
      exact ⟨C, hSatC, hInputC, hBlankC⟩
  refine ⟨17, fun t => (Classical.choose (fixed t)), ?_⟩
  intro t K y hK
  exact Classical.choose_spec (fixed t) K y hK

/-- The `basis`-coordinate, at a designated position `idx k`, of a linear combination of `basis`
vectors supported exactly on `idx`'s image. -/
theorem fieldBasisBitsEquiv_designatedSum_eq {F : Type} [Field F] [Algebra (ZMod 2) F] {f t : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (idx : Fin t → Fin f)
    (hidx : Function.Injective idx) (c : Fin t → Bool) (k : Fin t) :
    fieldBasisBitsEquiv basis (∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis (idx j))
        (idx k) = c k := by
  have hrepr : basis.repr (∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis (idx j)) =
      ∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis.repr (basis (idx j)) := by
    rw [map_sum]; congr 1; funext j; rw [map_smul]
  simp only [Module.Basis.repr_self] at hrepr
  show finTwoEquiv ((ZMod.finEquiv 2).symm (basis.repr _ (idx k))) = c k
  rw [hrepr, Finset.sum_apply', Finset.sum_eq_single k]
  · simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    cases c k <;> simp [PCP.BenSassonSudan.boolCoefficient, finTwoEquiv, ZMod.finEquiv]
  · intro j _ hjk
    simp only [Finsupp.smul_apply, Finsupp.single_apply]
    rw [ite_eq_right (fun h => hjk (hidx h.symm))]; simp
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **The same, off the designated positions**: such a combination's coordinate vanishes
outside `idx`'s image. -/
theorem fieldBasisBitsEquiv_designatedSum_eq_of_not_mem {F : Type} [Field F] [Algebra (ZMod 2) F]
    {f t : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F) (idx : Fin t → Fin f)
    (c : Fin t → Bool) (l : Fin f) (hl : l ∉ Set.range idx) :
    fieldBasisBitsEquiv basis (∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis (idx j)) l =
      false := by
  have hrepr : basis.repr (∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis (idx j)) =
      ∑ j : Fin t, PCP.BenSassonSudan.boolCoefficient (c j) • basis.repr (basis (idx j)) := by
    rw [map_sum]; congr 1; funext j; rw [map_smul]
  simp only [Module.Basis.repr_self] at hrepr
  show finTwoEquiv ((ZMod.finEquiv 2).symm (basis.repr _ l)) = false
  rw [hrepr, Finset.sum_apply']
  have hz : ∀ j : Fin t,
      (PCP.BenSassonSudan.boolCoefficient (c j) • (Finsupp.single (idx j) (1 : ZMod 2))) l = 0 := by
    intro j
    simp only [Finsupp.smul_apply, Finsupp.single_apply]
    rw [ite_eq_right (fun h => hl ⟨j, h.symm⟩)]; simp
  rw [Finset.sum_congr rfl (fun j _ => hz j), Finset.sum_const_zero]
  simp [finTwoEquiv, ZMod.finEquiv]

/-! ### The `H`-basis and the ambient basis

The low-power submodule `H = lowPowerSubmodule q carrierDim` of `exists_at_witness` carries its
own basis `hBasis` (`lowPowerBasis`), whose vectors are the first `carrierDim` powers of the
generator, the same vectors with which the ambient power basis `fBasis`
(`AdjoinRoot.powerBasis'`) starts. The three lemmas below connect the bit-level coordinates of `H`
(`hBitsOf`/`hOfBits`) to the ambient coordinates `fieldBasisBitsEquiv` over which the `code` of
`l47Extract_satisfies_hextract` is phrased. They use the designated-sum identities also used by
`uniInputEquiv_satisfies_hI`. -/

/-- **`hOfBits` in ambient coordinates**: an element of a submodule `H` built via `hOfBits` from a
basis whose vectors coincide with the ambient power basis at a designated (`Fin.castLE`) set of
positions reads, in the ambient `fieldBasisBitsEquiv` coordinates, exactly the supplied bit
pattern at those designated positions. -/
theorem fieldBasisBitsEquiv_hOfBits_designated
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    {d : ℕ} {H : Submodule (ZMod 2) (AdjoinRoot q)} (bs : Module.Basis (Fin d) (ZMod 2) H)
    (hd : d ≤ q.natDegree)
    (hbs : ∀ i : Fin d, (bs i : AdjoinRoot q) = AdjoinRoot.root q ^ (i : ℕ))
    (b : Fin d → Bool) (k : Fin d) :
    fieldBasisBitsEquiv fBasis (hOfBits bs b : AdjoinRoot q) (Fin.castLE hd k) = b k := by
  have hsum : (hOfBits bs b : AdjoinRoot q) =
      ∑ i : Fin d, boolCoefficient (b i) • fBasis (Fin.castLE hd i) := by
    have hx : hOfBits bs b = ∑ i : Fin d, (bs.repr (hOfBits bs b) i) • bs i := (bs.sum_repr _).symm
    calc (hOfBits bs b : AdjoinRoot q)
        = H.subtype (∑ i : Fin d, (bs.repr (hOfBits bs b) i) • bs i) := by rw [← hx]; rfl
      _ = ∑ i : Fin d, (bs.repr (hOfBits bs b) i) • (H.subtype (bs i)) := by
          rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
      _ = ∑ i : Fin d, boolCoefficient (b i) • fBasis (Fin.castLE hd i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [repr_hOfBits]
          show (if b i then (1 : ZMod 2) else 0) • (bs i : AdjoinRoot q) = _
          rw [hbs i, hbasis (Fin.castLE hd i)]
          rfl
  rw [hsum]
  exact fieldBasisBitsEquiv_designatedSum_eq fBasis (Fin.castLE hd) (Fin.castLE_injective hd) b k

/-- **`hOfBits` in ambient coordinates, off the designated positions**: such an element's ambient
coordinate vanishes outside the designated `Fin.castLE` range. -/
theorem fieldBasisBitsEquiv_hOfBits_of_not_mem
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    {d : ℕ} {H : Submodule (ZMod 2) (AdjoinRoot q)} (bs : Module.Basis (Fin d) (ZMod 2) H)
    (hd : d ≤ q.natDegree)
    (hbs : ∀ i : Fin d, (bs i : AdjoinRoot q) = AdjoinRoot.root q ^ (i : ℕ))
    (b : Fin d → Bool) (l : Fin q.natDegree) (hl : l ∉ Set.range (Fin.castLE hd)) :
    fieldBasisBitsEquiv fBasis (hOfBits bs b : AdjoinRoot q) l = false := by
  have hsum : (hOfBits bs b : AdjoinRoot q) =
      ∑ i : Fin d, boolCoefficient (b i) • fBasis (Fin.castLE hd i) := by
    have hx : hOfBits bs b = ∑ i : Fin d, (bs.repr (hOfBits bs b) i) • bs i := (bs.sum_repr _).symm
    calc (hOfBits bs b : AdjoinRoot q)
        = H.subtype (∑ i : Fin d, (bs.repr (hOfBits bs b) i) • bs i) := by rw [← hx]; rfl
      _ = ∑ i : Fin d, (bs.repr (hOfBits bs b) i) • (H.subtype (bs i)) := by
          rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
      _ = ∑ i : Fin d, boolCoefficient (b i) • fBasis (Fin.castLE hd i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [repr_hOfBits]
          show (if b i then (1 : ZMod 2) else 0) • (bs i : AdjoinRoot q) = _
          rw [hbs i, hbasis (Fin.castLE hd i)]
          rfl
  rw [hsum]
  exact fieldBasisBitsEquiv_designatedSum_eq_of_not_mem fBasis (Fin.castLE hd) b l hl

/-- **The converse**: a field element whose ambient `fieldBasisBitsEquiv` coordinates vanish from
position `d` on lies in the low-power submodule `lowPowerSubmodule q d`. With this, the
`code`-match hypothesis of `l47Extract_satisfies_hextract` (which fixes every ambient coordinate,
including the high ones, which are `false`) gives the membership `z ∈ H` tested by the extraction
map. -/
theorem mem_lowPowerSubmodule_of_fieldBasisBitsEquiv_eq_false
    {q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q))
    (hbasis : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ))
    {d : ℕ} (hd : d ≤ q.natDegree) (z : AdjoinRoot q)
    (hz : ∀ l : Fin q.natDegree, d ≤ (l : ℕ) → fieldBasisBitsEquiv fBasis z l = false) :
    z ∈ lowPowerSubmodule q d := by
  set w : AdjoinRoot q :=
    ∑ k : Fin d, boolCoefficient (fieldBasisBitsEquiv fBasis z (Fin.castLE hd k)) •
      (AdjoinRoot.root q ^ (k : ℕ)) with hw
  have hmemw : w ∈ lowPowerSubmodule q d := by
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (root_pow_mem_lowPower k.isLt)
  have hweq : w = z := by
    have hwb : w = ∑ k : Fin d,
        boolCoefficient (fieldBasisBitsEquiv fBasis z (Fin.castLE hd k)) •
          fBasis (Fin.castLE hd k) := by
      rw [hw]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [hbasis (Fin.castLE hd k), Fin.val_castLE])
    rw [hwb]
    apply (fieldBasisBitsEquiv fBasis).injective
    funext l
    by_cases hl : l ∈ Set.range (Fin.castLE hd)
    · obtain ⟨k, hk⟩ := hl
      rw [← hk, fieldBasisBitsEquiv_designatedSum_eq fBasis (Fin.castLE hd)
        (Fin.castLE_injective hd) _ k]
    · rw [fieldBasisBitsEquiv_designatedSum_eq_of_not_mem fBasis (Fin.castLE hd) _ l hl]
      symm
      apply hz
      by_contra hcon
      push Not at hcon
      exact hl ⟨⟨l.val, hcon⟩, Fin.ext rfl⟩
  rw [← hweq]; exact hmemw

namespace ProperWitness

/-- **`exists_at` with the codeword data exposed.**

The conclusion of `exists_at` names a `UniAlgCSP` instance `R` but not how it is built: the
clause producing a coloring `C` from a satisfying assignment `A` relates `A` to `C` only through
`R.extract`, not through the codewords `codeFor`/`headCode`/`normalCode`. So `exists_at` alone does
not say that the value of the assignment at a vertex `v` is `codeFor v (C v)`, which is needed, for
example, to compare the codewords at two vertices with the same local rule.

This theorem also returns the parameters of the codewords (`q`, `hC`, `hbitsCarrier`, `tag`,
`hOfBitsF`) and the vertex embedding `embed`, together with `hFeq : R.𝔽 = AdjoinRoot q`
identifying the field of `R` with the one `codeFor` is stated over, and its decoding clause asserts,
for *every* vertex `v` (not only the input positions), that `A.eval (embed v)` is
`codeFor v (C v)` (transported across `hFeq`). -/
theorem exists_at_witness
    (P : GeneralizedDeBruijnGraphColoring) (t : ℕ) :
    ∃ (R : UniAlgCSP t 18) (q : Polynomial (ZMod 2)) (hFeq : R.𝔽 = AdjoinRoot q)
      (hC : Fintype.card P.Color ≤ 2 ^ (Fintype.card P.Color + 1))
      (hbitsCarrier : Fintype.card P.Color + 1 ≤ R.h) (tag : Fin R.h)
      (hOfBitsF : (Fin R.h → Bool) → AdjoinRoot q)
      (embed : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → R.𝔽)
      -- The low-power submodule `H` into which `hOfBitsF` maps, with a basis.
      -- `NodalSubspaceCircuit.vertexLocalRule` and `allowedCircuitOf` need such a submodule and
      -- basis to build the field-level circuit at each vertex; in this construction `hOfBitsF` is
      -- `hOfBits` for this basis.
      (H : Submodule (ZMod 2) (AdjoinRoot q)) (_bs : Module.Basis (Fin R.h) (ZMod 2) H),
      -- The extraction map attains both a `some` and a `none` value. `UniAlgCSP.extract` is an
      -- arbitrary structure field, so this is a fact about the map this construction installs,
      -- `extractValue`, which reads the colour off a normal codeword and returns `none` on a
      -- head-tagged one. The antecedent, the same fact for the colouring, cannot be dropped: if
      -- `P.Color` is empty or `P.extract` is constantly `none`, no field element extracts to a
      -- `some`.
      ((∃ (c : P.Color) (b : Bool), P.extract c = some b) →
        (∃ (v : R.𝔽) (b : Bool), R.extract v = some b) ∧
          (∃ v : R.𝔽, R.extract v = none)) ∧
      -- Every Boolean value attained by `P.extract` is attained by `R.extract`. This refines the
      -- clause above, which does not say which value is attained; it holds because
      -- `extractValue (normalCode c) = P.extract c` for every `c`.
      (∀ b : Bool, (∃ c : P.Color, P.extract c = some b) → ∃ v : R.𝔽, R.extract v = some b) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      (∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      R.h + (Fintype.card P.Color + 1) + 9 ≤ Module.finrank R.𝔹 R.𝔽 ∧
      (∀ (A : Polynomial R.𝔽), R.SatisfiesConstraint A →
        ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color,
          P.SatisfiesColoringConstraints t C ∧
          -- The value of the assignment at every vertex `v` (not only at the input positions of
          -- the next conjunct) is the codeword `codeFor` installs for `C v`, transported across
          -- `hFeq`.
          (∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
            A.eval (embed v) =
              cast hFeq.symm (codeFor q t hC hbitsCarrier tag hOfBitsF v (C v))) ∧
          (∀ i : Fin (2 ^ t),
            R.extract (A.eval (R.I i).1) =
              if i.val = 2 ^ t - 1 then none else
                P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))))) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (Fintype.card P.Color + 1) + 6)) ∧
      (∃ (choice : UnivariateFieldChoice t) (carrierDim : ℕ),
        R.h = carrierDim ∧
          carrierDim =
            max
            (choice.s + (t + 3) + 2)
            (Fintype.card P.Color + 2) ∧
        Module.finrank R.𝔹 R.𝔽 =
          carrierDim + (Fintype.card P.Color + 1) + 9) ∧
      -- The values of `codeFor` lie in `H`: these are the membership obligations
      -- `mem0`/`mem1`/`mem2` of `vertexLocalRule` when `codeFor` and its compositions with
      -- `deBruijnSucc` are used as `code0`/`code1`/`code2`. This follows from `codeFor_mem`, since
      -- `hOfBitsF` is built from the basis of `H` via `hOfBits`.
      (∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color),
        codeFor q t hC hbitsCarrier tag hOfBitsF v c ∈ H) ∧
      -- `R.extract` described through the coordinates `fieldBasisBitsEquiv basis` in a basis of
      -- `R.𝔽` of dimension `q.natDegree` (not `R.h`), the form a Boolean-circuit decision procedure
      -- reads (used by `l47Extract_satisfies_hextract`). The clause is stated over `R.𝔽` itself,
      -- not over `AdjoinRoot q` transported along `hFeq`: a `cast` along an equality of types does
      -- not identify the `Algebra (ZMod 2) R.𝔽` instance coming from the fields of `R` with one
      -- transported from `AdjoinRoot q`. Inside the proof `R.𝔽` is definitionally `AdjoinRoot q`,
      -- so the witnesses need no cast. The witness for `Color` is a subtype of `P.Color × Bool`:
      -- the tag bit separates normal and head codewords, which `code` alone does not, and the
      -- subtype excludes the pairs "normal, with `P.extract` equal to `none`", which would
      -- falsify the `none` clause whenever some color extracts to `none`.
      (∃ (_ : Algebra (ZMod 2) R.𝔽) (basis : Module.Basis (Fin q.natDegree) (ZMod 2) R.𝔽)
        (Color : Type) (_ : Fintype Color)
        (code : Color → Fin q.natDegree → Bool) (tag' : Fin q.natDegree)
        (extractC : Color → Option Bool),
        (∀ (value : R.𝔽) (bit : Bool), R.extract value = some bit ↔
            ∃ c : Color, (∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
              fieldBasisBitsEquiv basis value tag' = false ∧ extractC c = some bit) ∧
          (∀ value : R.𝔽, R.extract value = none ↔
              (¬ ∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∨
                ((∃ c : Color, ∀ i, fieldBasisBitsEquiv basis value i = code c i) ∧
                  fieldBasisBitsEquiv basis value tag' = true))) := by
  classical
  have succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; simp [Nat.mul_comm]
  obtain ⟨choice⟩ := exists_univariateFieldChoice t
  have hkt : choice.k = t + 3 := choice.hk
  have hs1 : 1 < choice.s := choice.hs
  have hs0 : 0 < choice.s := by omega
  let cBits := Fintype.card P.Color + 1
  let carrierDim := max (choice.s + (t + 3) + 2) (cBits + 1)
  obtain ⟨q, hq, hqdeg0, hqirr⟩ :=
    exists_irreduciblePolynomial (carrierDim + cBits + 9) (by omega)
  have hqdeg : choice.s + (t + 3) < q.natDegree := by
    have hst : choice.s + (t + 3) = choice.s + choice.k := by
      rw [choice.hk]
    rw [hst, hqdeg0]
    omega
  have hlbound : (t + 3) ^ 2 < 2 ^ choice.s - 1 := by
    simpa [choice.hk] using choice.hlbound
  let : Fact (Irreducible q) := ⟨hqirr⟩
  let fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q) :=
    (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis
  let : Module.Finite (ZMod 2) (AdjoinRoot q) :=
    Module.Finite.of_basis fBasis
  let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  let : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  have hcarrier : carrierDim ≤ q.natDegree := by
    dsimp [carrierDim]
    rw [hqdeg0]
    omega
  let H : Submodule (ZMod 2) (AdjoinRoot q) := lowPowerSubmodule q carrierDim
  let hBasis : Module.Basis (Fin carrierDim) (ZMod 2) H := by
    dsimp [H]
    exact lowPowerBasis hq carrierDim hcarrier
  let : Fintype H := Fintype.ofFinite H
  let Hset : Finset (AdjoinRoot q) :=
    Finset.univ.image (fun z : H => (z : AdjoinRoot q))
  have hHset_card : Hset.card = 2 ^ carrierDim := by
    have hcard : Hset.card = Fintype.card H := by
      dsimp [Hset]
      apply Finset.card_image_of_injective
      exact fun a b h => Subtype.ext h
    rw [hcard]
    exact lowPower_card hq hcarrier
  let frame := FixedAffineEmbedding.concreteFrame (k := t + 3) ((t + 3) ^ 2)
  let embed : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → AdjoinRoot q :=
    FixedAffineEmbedding.vertexEmbed (s := choice.s) (frame := frame) choice.S q
  let ζ : AdjoinRoot q := (AdjoinRoot.root q) ^ (choice.s + (t + 3) + 1)
  have hEmbedH (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : embed v ∈ H := by
    change deBruijnFieldEmbedding (s := choice.s) choice.S q
      (frame v.1 v.2) v.1.val ∈ lowPowerSubmodule q carrierDim
    unfold deBruijnFieldEmbedding
    apply mk_mem_lowPower (by
      dsimp [carrierDim]
      omega)
    have hrep := quotientRepresentative_natDegree_le choice.hS choice.hSdeg hs0
      (frame v.1 v.2) v.1.val
    apply hrep.trans_lt
    dsimp [carrierDim]
    omega
  have hZetaH : ζ ∈ H := by
    dsimp [ζ, H, carrierDim]
    exact root_pow_mem_lowPower (by omega)
  have hTranslateH (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
      ζ + embed v ∈ H := by
    exact H.add_mem hZetaH (hEmbedH v)
  have hEmbedMem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : embed v ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨embed v, hEmbedH v⟩, Finset.mem_univ _, rfl⟩
  have hTranslateMem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
      ζ + embed v ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨ζ + embed v, hTranslateH v⟩, Finset.mem_univ _, rfl⟩
  have hEmbed : Function.Injective embed := by
    simpa [embed, frame, hkt] using
      (uniVertexEmbed_injective (S := choice.S) (q := q) (s := choice.s) (t := t)
        choice.hprimitive choice.hs hq hqdeg hlbound)
  have hDisjoint : ∀ u v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
      embed u ≠ ζ + embed v := by
    intro u v
    simpa [ζ, embed, hkt] using
      (affineVertex_ne_rootPow_add_affineVertex (e := choice.s + choice.k + 1)
        choice.hS choice.hSdeg hs0 hq (by omega)
        (by rw [hqdeg0, hkt]; omega) frame u v)
  let inputVertex (i : Fin (2 ^ t)) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
    (⟨0, by positivity⟩, inputBits t i)
  let headVertex := headVertex t
  have hembedInput (i : Fin (2 ^ t)) :
      embed (inputVertex i) = uniPoint q choice.S choice.s t hq hqdeg i := by
    rw [uniPoint_eq_vertex hq hqdeg i]
    simp only [embed, inputVertex, frame, FixedAffineEmbedding.vertexEmbed,
      uniVertex]
    rw [concreteFrame_zero_inputBits]
  have hvertexIndex_injective {a b : ℕ}
      (ha : a < 2 ^ (t + 3)) (hb : b < 2 ^ (t + 3))
      (hab : deBruijnVertexOfIndex t a = deBruijnVertexOfIndex t b) : a = b := by
    have hbits := congrArg Prod.snd hab
    have hnatBits : natBits (t + 3) ⟨a, ha⟩ = natBits (t + 3) ⟨b, hb⟩ := by
      funext j
      have hj := congrFun hbits j
      change a.testBit j.val = b.testBit j.val at hj
      simpa [natBits] using hj
    exact congrArg Fin.val ((natBits_injective (t + 3)) hnatBits)
  have hheadIndex :
      deBruijnVertexOfIndex t (2 * 2 ^ t) = headVertex := by
    apply Prod.ext
    · rfl
    · exact (inputBits_completion t).symm
  have hextra_not_head {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
      (hv : ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧
        2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
        v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)) :
      v ≠ headVertex := by
    intro hhead
    obtain ⟨m, hm, hmbound, hvindex⟩ := hv
    have hindex :
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m) =
          deBruijnVertexOfIndex t (2 * 2 ^ t) := by
      exact hvindex.symm.trans (hhead.trans hheadIndex.symm)
    have hmbound' : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by
      rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
      exact hmbound
    have hpow : 0 < 2 ^ t := by positivity
    have hheadbound : 2 * 2 ^ t < 2 ^ (t + 3) := by
      rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
      omega
    have hEq := hvertexIndex_injective hmbound' hheadbound hindex
    omega
  let tag : Fin carrierDim := ⟨cBits, by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  ⟩
  have hC : Fintype.card P.Color ≤ 2 ^ cBits := by
    dsimp [cBits]
    have hpow : 2 ^ Fintype.card P.Color ≤
        2 ^ (Fintype.card P.Color + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact (Nat.le_succ _).trans ((succ_le_two_pow _).trans hpow)
  have hbitsCarrier : cBits ≤ carrierDim := by
    simp [carrierDim]
  let hOfBitsF (b : Fin carrierDim → Bool) : AdjoinRoot q :=
    (hOfBits hBasis b : AdjoinRoot q)
  let normalCode : P.Color → AdjoinRoot q := normalCode q hC hbitsCarrier tag hOfBitsF
  let headCode : P.Color → AdjoinRoot q := headCode q hC hbitsCarrier tag hOfBitsF
  let clearTag (b : Fin carrierDim → Bool) : Fin carrierDim → Bool :=
    Function.update b tag false
  let payloadFromBits (b : Fin carrierDim → Bool) : Option P.Color :=
    decodeBits hC hbitsCarrier (clearTag b)
  have hclear (c : P.Color) (hb : Bool) :
      clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag hb) =
        padBits hbitsCarrier (finBitEnc hC c) := by
    funext i
    by_cases hi : i = tag
    · subst i
      have hcode : padBits hbitsCarrier (finBitEnc hC c) tag = false := by
        simp [padBits, tag]
      simp [clearTag, hcode]
    · simp [clearTag, hi]
  have hpNormal (c : P.Color) :
      payloadFromBits (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false) =
        some c := by
    change decodeBits hC hbitsCarrier
      (clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false)) =
        some c
    rw [hclear c false]
    exact decodeBits_code hC hbitsCarrier c
  have hpHead (c : P.Color) :
      payloadFromBits (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true) =
        some c := by
    change decodeBits hC hbitsCarrier
      (clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true)) =
        some c
    rw [hclear c true]
    exact decodeBits_code hC hbitsCarrier c
  let bitsOf (z : AdjoinRoot q) : Fin carrierDim → Bool :=
    if hz : z ∈ H then hBitsOf hBasis ⟨z, hz⟩ else fun _ => false
  let colorOf (z : AdjoinRoot q) : Option P.Color := payloadFromBits (bitsOf z)
  -- The extraction map is `none` outside `H`, whatever the default value of `bitsOf` there
  -- would decode to, so `value ∉ H → R.extract value = none` holds by construction, as
  -- `l47Extract_satisfies_hextract` requires.
  let extractValue (z : AdjoinRoot q) : Option Bool :=
    if hz : z ∈ H then
      (match colorOf z with
        | some c => if bitsOf z tag then none else P.extract c
        | none => none)
    else none
  have hbits_hOfBits (b : Fin carrierDim → Bool) : bitsOf (hOfBitsF b) = b := by
    simp [bitsOf, hOfBitsF, hBitsOf_hOfBits]
  have hOfBitsF_mem (b : Fin carrierDim → Bool) : hOfBitsF b ∈ H := (hOfBits hBasis b).2
  have hcolorNormal (c : P.Color) : colorOf (normalCode c) = some c := by
    change payloadFromBits (bitsOf (hOfBitsF
      (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false))) = some c
    rw [hbits_hOfBits]
    exact hpNormal c
  have hcolorHead (c : P.Color) : colorOf (headCode c) = some c := by
    change payloadFromBits (bitsOf (hOfBitsF
      (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true))) = some c
    rw [hbits_hOfBits]
    exact hpHead c
  have hextractNormal (c : P.Color) : extractValue (normalCode c) = P.extract c := by
    have hmem : normalCode c ∈ H := by
      change hOfBitsF (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false) ∈ H
      exact hOfBitsF_mem _
    dsimp only [extractValue]
    rw [dite_eq_left hmem, hcolorNormal]
    have htagfalse : bitsOf (normalCode c) tag = false := by
      change bitsOf (hOfBitsF
        (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false)) tag = false
      rw [hbits_hOfBits]
      simp
    simp [htagfalse]
  have hextractHead (c : P.Color) : extractValue (headCode c) = none := by
    have hmem : headCode c ∈ H := by
      change hOfBitsF (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true) ∈ H
      exact hOfBitsF_mem _
    dsimp only [extractValue]
    rw [dite_eq_left hmem, hcolorHead]
    have htagtrue : bitsOf (headCode c) tag = true := by
      change bitsOf (hOfBitsF
        (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true)) tag = true
      rw [hbits_hOfBits]
      simp
    simp [htagtrue]
  have hextractOfNotMem {z : AdjoinRoot q} (hz : z ∉ H) : extractValue z = none := by
    dsimp only [extractValue]
    rw [dite_eq_right hz]
  let colorSet : Finset (AdjoinRoot q) :=
    (Finset.univ.image normalCode) ∪ (Finset.univ.image headCode)
  let extraInputVertex
      (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
    ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧
      2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
      v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
  let neighborIndex (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) : Fin 16 :=
    FixedAffineEmbedding.affineNeighborIndex frame choice.S v.1 v.2 branch
  let selectorZero := fun v => neighborIndex v false
  let selectorOne := fun v => neighborIndex v true
  let affine (j : Fin 16) : AffineMap (AdjoinRoot q) :=
    FixedAffineEmbedding.affineMaps
      (s := choice.s) (k := t + 3) (l := (t + 3) ^ 2) choice.S q j
  let : Fintype (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
    dsimp [DeBruijnVertex]
    infer_instance
  let codeFor : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color → AdjoinRoot q :=
    codeFor q t hC hbitsCarrier tag hOfBitsF
  let allowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (a : Fin 3 → AdjoinRoot q) : Prop :=
    ∃ c0 c1 c2 : P.Color,
      a 0 = codeFor v c0 ∧
      a 1 = codeFor (deBruijnSucc v false) c1 ∧
      a 2 = codeFor (deBruijnSucc v true) c2 ∧
      P.colorConstraint (P.vType t v) c0 c1 c2 = false ∧
      (if extraInputVertex v then P.extract c0 = none else True)
  let poly :=
    UniColorConstraint.bundledConstraintOfAllowed Hset embed ζ selectorZero selectorOne
      allowed colorSet
  let circuit := PolynomialCircuit.polynomialCircuit poly
  let graphSlopes : Fin 16 → AdjoinRoot q := fun j => (affine j).slope
  let graphOffsets : Fin 16 → AdjoinRoot q := fun j => (affine j).offset
  let slopes : Fin 18 → AdjoinRoot q :=
    Fin.cases 1 (fun i : Fin 17 =>
      Fin.lastCases 1 (fun j : Fin 16 => graphSlopes j) i)
  let offsets : Fin 18 → AdjoinRoot q :=
    Fin.cases 0 (fun i : Fin 17 =>
      Fin.lastCases ζ (fun j : Fin 16 => graphOffsets j) i)
  have hDcarrier : choice.s + (t + 3) + 2 ≤ carrierDim := by
    exact Nat.le_max_left _ _
  have hLowMono :
      lowPowerSubmodule q (choice.s + (t + 3) + 2) ≤ H := by
    simpa [H] using lowPower_mono hDcarrier
  have hSlin : uniSlin q choice.s t ≤ H := by
    intro x hx
    exact hLowMono (uniSlin_le_lowPower hx)
  have hSoffset : uniOffset q choice.S choice.s t hq hqdeg ∈ H := by
    exact hLowMono (uniOffset_mem_lowPower choice.hS choice.hSdeg hs1 hq hqdeg)
  let R : UniAlgCSP t 18 := {
    𝔹 := ZMod 2
    𝔽 := AdjoinRoot q
    instFintype𝔽 := inferInstance
    H := H
    h := carrierDim
    basis := hBasis
    slope := slopes

    offset := offsets
    C := circuit
    Soffset := uniOffset q choice.S choice.s t hq hqdeg
    Slin := uniSlin q choice.s t
    hSoffset_mem := hSoffset
    hSlin_le := hSlin
    Sbasis := uniSbasis q choice.s t hq hqdeg
    I := uniInputEquiv (S := choice.S) (q := q) hq hqdeg
    extract := extractValue
  }
  have hqdeg1 : 1 < q.natDegree := by
    have hlower : 1 < choice.s + (t + 3) := by omega
    exact lt_trans hlower hqdeg
  have hroot : AdjoinRoot.root q ≠ 0 := by
    rw [AdjoinRoot.root]
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hq
    · exact Polynomial.X_ne_zero
    · simp only [Polynomial.natDegree_X]
      omega
  have hslopes : ∀ i : Fin 18, R.slope i ≠ 0 := by
    intro i
    change slopes i ≠ 0
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slopes]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.lastCases_last, Fin.cases_succ, slopes] using
          (one_ne_zero : (1 : AdjoinRoot q) ≠ 0)
      · simpa only [Fin.lastCases_castSucc, Fin.cases_succ, slopes, graphSlopes,
          affine, FixedAffineEmbedding.affineMaps,
          FixedAffineEmbedding.affineMap, FixedAffineEmbedding.affineIndex] using hroot
  have hidentity (x : AdjoinRoot q) : R.neighborhood 0 x = x := by
    simp [R, UniAlgCSP.neighborhood, slopes, offsets]
  have hneighbor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
      R.neighborhood (Fin.succ (Fin.castSucc (neighborIndex v branch))) (embed v) =
        embed (deBruijnSucc v branch) := by
    change R.neighborhood
        (Fin.succ (Fin.castSucc (neighborIndex (v.1, v.2) branch)))
      (embed (v.1, v.2)) = embed (deBruijnSucc (v.1, v.2) branch)
    simpa [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
      affine, neighborIndex, embed, frame, FixedAffineEmbedding.affineNeighborMap,
      AffineMap.eval] using
      (FixedAffineEmbedding.affineNeighbor_covariance_concrete
        (S := choice.S) (q := q) choice.hs choice.hS choice.hSdeg choice.hperiod
        hlbound v.1 v.2 branch)
  refine ⟨R, q, rfl, hC, hbitsCarrier, tag, hOfBitsF, embed, H, hBasis, ?_, ?_, ?_⟩
  · rintro ⟨c, b, hcb⟩
    refine ⟨⟨normalCode c, b, ?_⟩, ⟨headCode c, ?_⟩⟩
    · show extractValue (normalCode c) = some b
      rw [hextractNormal c, hcb]
    · show extractValue (headCode c) = none
      exact hextractHead c
  · rintro b ⟨c, hcb⟩
    refine ⟨normalCode c, ?_⟩
    show extractValue (normalCode c) = some b
    rw [hextractNormal c, hcb]
  refine ⟨hslopes, ?_⟩
  have hI (i : Fin (2 ^ t)) :
      (R.I i).1 = uniPoint q choice.S choice.s t hq hqdeg i := rfl
  have hgraph (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
      (affine (neighborIndex v branch)).eval (embed v) =
        embed (deBruijnSucc v branch) := by
    simpa [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
      affine, neighborIndex, embed, frame, FixedAffineEmbedding.affineNeighborMap,
      AffineMap.eval] using hneighbor v branch
  have hnormal_mem (c : P.Color) : normalCode c ∈ colorSet := by
    dsimp [colorSet]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hhead_mem (c : P.Color) : headCode c ∈ colorSet := by
    dsimp [colorSet]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hcodeFor_mem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      codeFor v c ∈ colorSet := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hhead_mem c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hnormal_mem c
  have hcolorCodeFor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      colorOf (codeFor v c) = some c := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hcolorHead c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hcolorNormal c
  have hextractCodeFor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      extractValue (codeFor v c) =
        if v = headVertex then none else P.extract c := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hextractHead c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hextractNormal c
  have hHset_of_H {x : AdjoinRoot q} (hx : x ∈ H) : x ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hH_of_Hset {x : AdjoinRoot q} (hx : x ∈ Hset) : x ∈ H := by
    rcases Finset.mem_image.mp hx with ⟨z, -, hz⟩
    rw [← hz]
    exact z.property
  have hdecode :
      ∀ (A : Polynomial (AdjoinRoot q)), R.SatisfiesConstraint A →
        ∃ (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color),
          P.SatisfiesColoringConstraints t C ∧
          (∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
            A.eval (embed v) = codeFor v (C v)) ∧
          (∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
            extractValue (A.eval (embed v)) =
              if v = headVertex then none else P.extract (C v)) ∧
          (∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
            extraInputVertex v → P.extract (C v) = none) := by
    intro A hSat
    have hquery0 : ∀ (x : AdjoinRoot q),
        R.evalArgs A x 0 = x := by
      intro x
      simp [UniAlgCSP.evalArgs]
    have hqueryCentral : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.centralQuery = A.eval x := by
      intro x
      simp [UniColorConstraint.centralQuery, UniAlgCSP.evalArgs, hidentity]
    have hqueryReflect : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.reflectedQuery = A.eval (ζ - x) := by
      intro x
      change A.eval (R.neighborhood (Fin.last 17) x) = A.eval (ζ - x)
      have hreflection : R.neighborhood (Fin.last 17) x = ζ + x := by
        have hlast : (Fin.last 17 : Fin 18) = Fin.succ (Fin.last 16) := by
          apply Fin.ext
          rfl
        rw [hlast]
        simp only [R, UniAlgCSP.neighborhood, slopes, offsets, Fin.cases_succ,
          Fin.lastCases_last]
        ring
      rw [hreflection, CharTwo.sub_eq_add]
    have hqueryGraph : ∀ (x : AdjoinRoot q) (j : Fin 16),
        R.evalArgs A x (UniColorConstraint.graphQueryIndex j) =
          A.eval ((affine j).eval x) := by
      intro x j
      change A.eval (R.neighborhood (Fin.succ (Fin.castSucc j)) x) =
        A.eval ((affine j).eval x)
      simp [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
        affine, AffineMap.eval]
    have hpolyCircuit (z : Fin 19 → AdjoinRoot q) :
        circuit.eval z = MvPolynomial.eval z poly := by
      simpa [circuit] using PolynomialCircuit.eval_polynomialCircuit poly z
    have hzeroPoly : ∀ x : AdjoinRoot q, x ∈ Hset →
        MvPolynomial.eval (R.evalArgs A x) poly = 0 := by
      intro x hx
      have hzero := hSat x (hH_of_Hset hx)
      change circuit.eval (R.evalArgs A x) = 0 at hzero
      rw [hpolyCircuit] at hzero
      exact hzero
    have hiff := UniColorConstraint.bundledConstraint_vanishes_on_H_iff
      Hset embed ζ selectorZero selectorOne affine
      (localConstraintPolynomial colorSet allowed) colorSet
      hEmbed hEmbedMem hTranslateMem hDisjoint
      (fun v => charTwo_reflection ζ (embed v)) A
      (fun x => R.evalArgs A x) hquery0 hqueryCentral hqueryReflect hqueryGraph
    have hpair : ∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
        MvPolynomial.eval
            (UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v)
            (localConstraintPolynomial colorSet allowed v) = 0 ∧
          (vanishingPolynomial colorSet).eval (A.eval (embed v)) = 0 := by
      apply hiff.mp
      intro x hx
      simpa [poly, UniColorConstraint.bundledConstraintOfAllowed] using
        hzeroPoly x hx
    have hcolorAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) ∈ colorSet :=
      (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp (hpair v).2
    have hColor : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (i : Fin 3),
        UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v i ∈ colorSet := by
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [UniColorConstraint.localAssignmentArgs_zero]
        exact hcolorAt v
      · refine Fin.cases ?_ (fun j => ?_) j
        · change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 1 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
          exact hcolorAt (deBruijnSucc v false)
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 2 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
          exact hcolorAt (deBruijnSucc v true)
    have hallowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        allowed v (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) :=
      (localConstraintPolynomial_eval_iff colorSet allowed v
        (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) (hColor v)).mp (hpair v).1
    have hcolor_exists (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        ∃ c : P.Color, colorOf (A.eval (embed v)) = some c := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      refine ⟨c0, ?_⟩
      rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
    choose C hC using hcolor_exists
    have hcentral_code (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) = codeFor v (C v) := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      calc
        A.eval (embed v) =
            UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 0 :=
          (UniColorConstraint.localAssignmentArgs_zero
            embed affine selectorZero selectorOne A v).symm
        _ = codeFor v c0 := ha0
        _ = codeFor v (C v) := by rw [hc0]
    have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        extractValue (A.eval (embed v)) =
          if v = headVertex then none else P.extract (C v) := by
      rw [hcentral_code v]
      exact hextractCodeFor v (C v)
    have hlocal (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        P.colorConstraint (P.vType t v) (C v)
            (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false ∧
          (if extraInputVertex v then P.extract (C v) = none else True) := by
      obtain ⟨c0, c1, c2, ha0, ha1, ha2, hconstraint, hblank⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      have harg1 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 1 =
            A.eval (embed (deBruijnSucc v false)) := by
        rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
      have hcentral1 :
          colorOf (A.eval (embed (deBruijnSucc v false))) = some c1 := by
        rw [← harg1, ha1, hcolorCodeFor]
      have hc1 : C (deBruijnSucc v false) = c1 :=
        Option.some.inj ((hC (deBruijnSucc v false)).symm.trans hcentral1)
      have harg2 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 2 =
            A.eval (embed (deBruijnSucc v true)) := by
        rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
      have hcentral2 :
          colorOf (A.eval (embed (deBruijnSucc v true))) = some c2 := by
        rw [← harg2, ha2, hcolorCodeFor]
      have hc2 : C (deBruijnSucc v true) = c2 :=
        Option.some.inj ((hC (deBruijnSucc v true)).symm.trans hcentral2)
      constructor
      · simpa [hc0, hc1, hc2] using hconstraint
      · by_cases hv : extraInputVertex v
        · simpa [hv, hc0] using hblank
        · simp [hv]
    have hSatC : P.SatisfiesColoringConstraints t C := by
      intro v
      exact (hlocal v).1
    refine ⟨C, hSatC, hcentral_code, hextract_at, ?_⟩
    intro v hv
    simpa [hv] using (hlocal v).2
  refine ⟨?_, ?_⟩
  intro K y hK
  constructor
  · rintro ⟨C, hSat, hCons⟩
    let colorValue (z : AdjoinRoot q) : AdjoinRoot q :=
      if hz : ∃ v, embed v = z then
        let v := Classical.choose hz
        if v = headVertex then headCode (C v) else normalCode (C v)
      else 0
    let A : Polynomial (AdjoinRoot q) :=
      Lagrange.interpolate Hset id colorValue
    have hcolorValue (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        colorValue (embed v) =
          if v = headVertex then headCode (C v) else normalCode (C v) := by
      unfold colorValue
      split
      · rename_i hz
        have hchoose := Classical.choose_spec hz
        have hcv : Classical.choose hz = v := hEmbed hchoose
        simp [hcv]
      · rename_i hz
        exact False.elim (hz ⟨v, rfl⟩)
    have hA_embed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) =
          if v = headVertex then headCode (C v) else normalCode (C v) := by
      have hinj : Set.InjOn id (↑Hset : Set (AdjoinRoot q)) := by
        intro a _ b _ h
        exact h
      have hev := Lagrange.eval_interpolate_at_node
        (s := Hset) (v := id) (r := colorValue) hinj (hEmbedMem v)
      calc
        A.eval (embed v) = colorValue (embed v) := by simpa [A] using hev
        _ = _ := hcolorValue v
    have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        extractValue (A.eval (embed v)) =
          if v = headVertex then none else P.extract (C v) := by
      rw [hA_embed]
      by_cases hv : v = headVertex
      · simp only [ite_eq_left hv]
        exact hextractHead _
      · simp only [ite_eq_right hv]
        exact hextractNormal _
    have hargs0 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 0 =
          codeFor v (C v) := by
      rw [UniColorConstraint.localAssignmentArgs_zero]
      rw [hA_embed]
      rfl
    have hargs1 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 1 =
          codeFor (deBruijnSucc v false) (C (deBruijnSucc v false)) := by
      rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false,
        hA_embed]
      rfl
    have hargs2 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 2 =
          codeFor (deBruijnSucc v true) (C (deBruijnSucc v true)) := by
      rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true,
        hA_embed]
      rfl
    have hallowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        allowed v (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) := by
      refine ⟨C v, C (deBruijnSucc v false), C (deBruijnSucc v true),
        hargs0 v, hargs1 v, hargs2 v, hSat v, ?_⟩
      by_cases hv : extraInputVertex v
      · rw [ite_eq_left hv]
        obtain ⟨m, hm, hmbound, hvindex⟩ := hv
        have hKm : K ≤ 2 ^ t - 1 := by omega
        simpa [hvindex] using hCons.2 m (hKm.trans hm) hmbound
      · rw [ite_eq_right hv]
        trivial
    have hColor : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (i : Fin 3),
        UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v i ∈ colorSet := by
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hargs0 v]
        exact hcodeFor_mem v (C v)
      · refine Fin.cases ?_ (fun j => ?_) j
        · change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 1 ∈ colorSet
          rw [hargs1 v]
          exact hcodeFor_mem (deBruijnSucc v false) _
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 2 ∈ colorSet
          rw [hargs2 v]
          exact hcodeFor_mem (deBruijnSucc v true) _
    have hquery0 : ∀ (x : AdjoinRoot q),
        R.evalArgs A x 0 = x := by
      intro x
      simp [UniAlgCSP.evalArgs]
    have hqueryCentral : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.centralQuery = A.eval x := by
      intro x
      simp [UniColorConstraint.centralQuery, UniAlgCSP.evalArgs, hidentity]
    have hqueryReflect : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.reflectedQuery = A.eval (ζ - x) := by
      intro x
      change A.eval (R.neighborhood (Fin.last 17) x) = A.eval (ζ - x)
      have hreflection : R.neighborhood (Fin.last 17) x = ζ + x := by
        have hlast : (Fin.last 17 : Fin 18) = Fin.succ (Fin.last 16) := by
          apply Fin.ext
          rfl
        rw [hlast]
        simp only [R, UniAlgCSP.neighborhood, slopes, offsets, Fin.cases_succ,
          Fin.lastCases_last]
        ring
      rw [hreflection, CharTwo.sub_eq_add]
    have hqueryGraph : ∀ (x : AdjoinRoot q) (j : Fin 16),
        R.evalArgs A x (UniColorConstraint.graphQueryIndex j) =
          A.eval ((affine j).eval x) := by
      intro x j
      change A.eval (R.neighborhood (Fin.succ (Fin.castSucc j)) x) =
        A.eval ((affine j).eval x)
      simp [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
        affine, AffineMap.eval]
    have hA_mem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) ∈ colorSet := by
      rw [hA_embed]
      by_cases hv : v = headVertex
      · simp [hv, colorSet]
      · simp [hv, colorSet]
    have hzeroPoly : ∀ x : AdjoinRoot q, x ∈ Hset →
        MvPolynomial.eval (R.evalArgs A x) poly = 0 := by
      intro x hx
      have hiff := UniColorConstraint.bundledConstraintOfAllowed_vanishes_on_H_iff
        Hset embed ζ selectorZero selectorOne affine allowed colorSet
        hEmbed hEmbedMem hTranslateMem hDisjoint A
        (fun x => R.evalArgs A x) hquery0 hqueryCentral hqueryReflect hqueryGraph hColor
      have hright := hiff.mpr (fun v => ⟨hallowed v, hA_mem v⟩)
      simpa [poly] using hright x hx
    have hpolyCircuit (z : Fin 19 → AdjoinRoot q) :
        circuit.eval z = MvPolynomial.eval z poly := by
      simpa [circuit] using PolynomialCircuit.eval_polynomialCircuit poly z
    have hsatA : R.SatisfiesConstraint A := by
      intro x hx
      rw [hpolyCircuit]
      exact hzeroPoly x (Finset.mem_image.mpr
        ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    have hAdeg : A.natDegree ≤ 2 ^ carrierDim := by
      have hinj : Set.InjOn id (↑Hset : Set (AdjoinRoot q)) := by
        intro a _ b _ h
        exact h
      have hle : A.natDegree ≤ Hset.card := by
        by_cases hzero : A = 0
        · rw [hzero]
          simp
        · have hdeg : A.degree < (Hset.card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt (s := Hset) (v := id)
              (r := colorValue) hinj
          have hlt : A.natDegree < Hset.card :=
            (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hdeg
          exact Nat.le_of_lt hlt
      simpa [hHset_card] using hle
    have hinput : R.ConsistentWithInput K hK.le y A := by
      intro i
      let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
      let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
      have hvinput : inputVertex j = v := by
        apply Prod.ext
        · rfl
        · simpa [inputVertex, v, deBruijnVertexOfIndex] using
            inputBits_index (t := t) (m := i.val) (by omega)
      have hvnothead : inputVertex j ≠ headVertex := by
        intro hh
        have hbits : inputBits t j = inputBits t
            ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
          calc
            inputBits t j = (inputVertex j).2 := rfl
            _ = (headVertex).2 := congrArg Prod.snd hh
            _ = inputBits t ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := rfl
        have hij : j = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := inputBits_injective t hbits
        have := congrArg Fin.val hij
        dsimp [j] at this
        omega
      have hpoint : (R.I j).1 = embed v := by
        rw [hI j, ← hembedInput j, hvinput]
      change extractValue (A.eval (R.I ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩).1) =
        some (y i)
      rw [show (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) = j by rfl,
        hpoint, hextract_at v,
        ite_eq_right (by simpa [hvinput] using hvnothead)]
      exact hCons.1 i
    have hblank : ∀ k : Fin (2 ^ t), K ≤ (k : ℕ) →
        R.extract (A.eval (R.I k).1) = none := by
      intro k hk
      by_cases hdirect : k.val + 1 < 2 ^ t
      · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + k.val)
        have hvinput : inputVertex k = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := k.val) hdirect
        have hpoint : (R.I k).1 = embed v := by
          rw [hI k, ← hembedInput k, hvinput]
        have hblankv := hCons.2 k.val (by omega)
          (by omega : 2 * 2 ^ t + 1 + k.val < 8 * 2 ^ t)
        have hvnothead : v ≠ headVertex := by
          intro hvh
          have hbits : inputBits t k = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t k = (inputVertex k).2 := rfl
              _ = v.2 := congrArg Prod.snd hvinput
              _ = (headVertex).2 := congrArg Prod.snd hvh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hfin : k = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
          have hone : 1 ≤ 2 ^ t :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
            rw [Nat.sub_add_cancel hone]
          have hnot : ¬ ((2 ^ t - 1) + 1 < 2 ^ t) := Nat.not_lt_of_ge hle
          exact hnot (by omega)
        change extractValue (A.eval (R.I k).1) = none
        rw [hpoint, hextract_at v, ite_eq_right hvnothead]
        exact hblankv
      · have hlast : k = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := by
          apply Fin.ext
          have hs : k.val + 1 = 2 ^ t := Nat.le_antisymm
            (Nat.succ_le_of_lt k.isLt)
            (Nat.le_of_not_gt (a := k.val + 1) (b := 2 ^ t) hdirect)
          have hval := congrArg (fun n => n - 1) hs
          simpa [Nat.add_sub_cancel] using hval

        rw [hlast]
        change extractValue (A.eval (R.I ⟨2 ^ t - 1, by
          have hpow : 0 < 2 ^ t := by positivity
          omega⟩).1) = none
        rw [hI, ← hembedInput, hextract_at]
        exact ite_eq_left rfl
    exact ⟨A, hAdeg, hsatA, hinput, hblank⟩
  · rintro ⟨A, _hAdeg, hSat, hCons⟩
    have hquery0 : ∀ (x : AdjoinRoot q),
        R.evalArgs A x 0 = x := by
      intro x
      simp [UniAlgCSP.evalArgs]
    have hqueryCentral : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.centralQuery = A.eval x := by
      intro x
      simp [UniColorConstraint.centralQuery, UniAlgCSP.evalArgs, hidentity]
    have hqueryReflect : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.reflectedQuery = A.eval (ζ - x) := by
      intro x
      change A.eval (R.neighborhood (Fin.last 17) x) = A.eval (ζ - x)
      have hreflection : R.neighborhood (Fin.last 17) x = ζ + x := by
        have hlast : (Fin.last 17 : Fin 18) = Fin.succ (Fin.last 16) := by
          apply Fin.ext
          rfl
        rw [hlast]
        simp only [R, UniAlgCSP.neighborhood, slopes, offsets, Fin.cases_succ,
          Fin.lastCases_last]
        ring
      rw [hreflection, CharTwo.sub_eq_add]
    have hqueryGraph : ∀ (x : AdjoinRoot q) (j : Fin 16),
        R.evalArgs A x (UniColorConstraint.graphQueryIndex j) =
          A.eval ((affine j).eval x) := by
      intro x j
      change A.eval (R.neighborhood (Fin.succ (Fin.castSucc j)) x) =
        A.eval ((affine j).eval x)
      simp [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
        affine, AffineMap.eval]
    have hpolyCircuit (z : Fin 19 → AdjoinRoot q) :
        circuit.eval z = MvPolynomial.eval z poly := by
      simpa [circuit] using PolynomialCircuit.eval_polynomialCircuit poly z
    have hzeroPoly : ∀ x : AdjoinRoot q, x ∈ Hset →
        MvPolynomial.eval (R.evalArgs A x) poly = 0 := by
      intro x hx
      have hzero := hSat x (hH_of_Hset hx)
      change circuit.eval (R.evalArgs A x) = 0 at hzero
      rw [hpolyCircuit] at hzero
      exact hzero
    have hiff := UniColorConstraint.bundledConstraint_vanishes_on_H_iff
      Hset embed ζ selectorZero selectorOne affine
      (localConstraintPolynomial colorSet allowed) colorSet
      hEmbed hEmbedMem hTranslateMem hDisjoint
      (fun v => charTwo_reflection ζ (embed v)) A
      (fun x => R.evalArgs A x) hquery0 hqueryCentral hqueryReflect hqueryGraph
    have hpair : ∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
        MvPolynomial.eval
            (UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v)
            (localConstraintPolynomial colorSet allowed v) = 0 ∧
          (vanishingPolynomial colorSet).eval (A.eval (embed v)) = 0 := by
      apply hiff.mp
      intro x hx
      simpa [poly, UniColorConstraint.bundledConstraintOfAllowed] using
        hzeroPoly x hx
    have hcolorAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) ∈ colorSet :=
      (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp (hpair v).2
    have hColor : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (i : Fin 3),
        UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v i ∈ colorSet := by
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [UniColorConstraint.localAssignmentArgs_zero]
        exact hcolorAt v
      · refine Fin.cases ?_ (fun j => ?_) j
        · change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 1 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
          exact hcolorAt (deBruijnSucc v false)
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 2 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
          exact hcolorAt (deBruijnSucc v true)
    have hallowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        allowed v (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) :=
      (localConstraintPolynomial_eval_iff colorSet allowed v
        (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) (hColor v)).mp (hpair v).1
    have hcolor_exists (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        ∃ c : P.Color, colorOf (A.eval (embed v)) = some c := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      refine ⟨c0, ?_⟩
      rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
    choose C hC using hcolor_exists
    have hcentral_code (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) = codeFor v (C v) := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      calc
        A.eval (embed v) =
            UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 0 :=
          (UniColorConstraint.localAssignmentArgs_zero
            embed affine selectorZero selectorOne A v).symm
        _ = codeFor v c0 := ha0
        _ = codeFor v (C v) := by rw [hc0]
    have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        extractValue (A.eval (embed v)) =
          if v = headVertex then none else P.extract (C v) := by
      rw [hcentral_code v]
      exact hextractCodeFor v (C v)
    have hlocal (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        P.colorConstraint (P.vType t v) (C v)
            (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false ∧
          (if extraInputVertex v then P.extract (C v) = none else True) := by
      obtain ⟨c0, c1, c2, ha0, ha1, ha2, hconstraint, hblank⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      have harg1 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 1 =
            A.eval (embed (deBruijnSucc v false)) := by
        rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
      have hcentral1 :
          colorOf (A.eval (embed (deBruijnSucc v false))) = some c1 := by
        rw [← harg1, ha1, hcolorCodeFor]
      have hc1 : C (deBruijnSucc v false) = c1 :=
        Option.some.inj ((hC (deBruijnSucc v false)).symm.trans hcentral1)
      have harg2 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 2 =
            A.eval (embed (deBruijnSucc v true)) := by
        rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
      have hcentral2 :
          colorOf (A.eval (embed (deBruijnSucc v true))) = some c2 := by
        rw [← harg2, ha2, hcolorCodeFor]
      have hc2 : C (deBruijnSucc v true) = c2 :=
        Option.some.inj ((hC (deBruijnSucc v true)).symm.trans hcentral2)
      constructor
      · simpa [hc0, hc1, hc2] using hconstraint
      · by_cases hv : extraInputVertex v
        · simpa [hv, hc0] using hblank
        · simp [hv]
    have hSatC : P.SatisfiesColoringConstraints t C := by
      intro v
      exact (hlocal v).1
    have hInputC : P.ConsistentWithInput t K y C := by
      intro i
      let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
      let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
      have hvinput : inputVertex j = v := by
        apply Prod.ext
        · rfl
        · simpa [inputVertex, v, deBruijnVertexOfIndex] using
            inputBits_index (t := t) (m := i.val) (by omega)
      have hpoint : (R.I j).1 = embed v := by
        rw [hI j, ← hembedInput j, hvinput]
      have hz := hCons.1 i
      rw [hI j, ← hembedInput j, hvinput] at hz
      change extractValue (A.eval (embed v)) = some (y i) at hz
      have hvnothead : v ≠ headVertex := by
        intro hvh
        have hbits : inputBits t j = inputBits t
            ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
          calc
            inputBits t j = (inputVertex j).2 := rfl
            _ = v.2 := congrArg Prod.snd hvinput
            _ = (headVertex).2 := congrArg Prod.snd hvh
            _ = inputBits t ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := rfl
        have hij : j = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := inputBits_injective t hbits
        have hval := congrArg Fin.val hij
        dsimp [j] at hval
        omega
      rw [hextract_at v, ite_eq_right hvnothead] at hz
      exact hz
    have hBlankC : ∀ m : ℕ, K ≤ m →
        2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
          P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none := by
      intro m hm hmbound
      by_cases hdirect : m + 1 < 2 ^ t
      · let k : Fin (2 ^ t) := ⟨m, by omega⟩
        let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
        have hvinput : inputVertex k = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := m) hdirect
        have hpoint : (R.I k).1 = embed v := by
          rw [hI k, ← hembedInput k, hvinput]
        have hnone := hCons.2 k (by simpa [k] using hm)
        rw [hpoint] at hnone
        change extractValue (A.eval (embed v)) = none at hnone
        have hvnothead : v ≠ headVertex := by
          intro hvh
          have hbits : inputBits t k = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t k = (inputVertex k).2 := rfl
              _ = v.2 := congrArg Prod.snd hvinput
              _ = (headVertex).2 := congrArg Prod.snd hvh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hfin : k = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
          have hone : 1 ≤ 2 ^ t :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
            rw [Nat.sub_add_cancel hone]
          have hnot : ¬ ((2 ^ t - 1) + 1 < 2 ^ t) := Nat.not_lt_of_ge hle
          have hdirect' : k.val + 1 < 2 ^ t := by
            change m + 1 < 2 ^ t
            exact hdirect
          exact hnot (by omega)
        rw [hextract_at v, ite_eq_right hvnothead] at hnone
        simpa [v] using hnone
      · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
        have hmextra : 2 ^ t - 1 ≤ m := by
          have hge : 2 ^ t ≤ m + 1 :=
            Nat.le_of_not_gt (a := m + 1) (b := 2 ^ t) hdirect
          omega
        have hvextra : extraInputVertex v := ⟨m, hmextra, hmbound, rfl⟩
        have hguard := (hlocal v).2
        have hnothead := hextra_not_head hvextra
        simpa [hvextra, hnothead] using hguard
    exact ⟨C, hSatC, hInputC, hBlankC⟩
  · constructor
    · change carrierDim + cBits + 9 ≤
        Module.finrank (ZMod 2) (AdjoinRoot q)
      have hfinrank :
          Module.finrank (ZMod 2) (AdjoinRoot q) = q.natDegree := by
        simpa using Module.finrank_eq_card_basis fBasis
      rw [hfinrank, hqdeg0]
    · constructor
      · intro A hSat
        rcases hdecode A hSat with ⟨C, hSatC2, hcentralC, hextract, -⟩
        refine ⟨C, hSatC2, hcentralC, ?_⟩
        intro i
        have hIpoint : (R.I i).1 = embed (inputVertex i) := by
          rw [hI i, ← hembedInput i]
        change extractValue (A.eval ((R.I i).1)) = _
        rw [hIpoint, hextract]
        by_cases hi : i.val = 2 ^ t - 1
        · have hi' : i = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
            apply Fin.ext
            exact hi
          have hhead : inputVertex i = headVertex := by
            rw [hi']; rfl
          simp [hhead, hi]
        · have hsmall : i.val + 1 < 2 ^ t := by omega
          have hnothead : inputVertex i ≠ headVertex := by
            intro hhead
            have hbits : inputBits t i = inputBits t
                ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := by
              calc
                inputBits t i = (inputVertex i).2 := rfl
                _ = (headVertex).2 := congrArg Prod.snd hhead
                _ = inputBits t ⟨2 ^ t - 1, by
                  have hpow : 0 < 2 ^ t := by positivity
                  omega⟩ := rfl
            have hi' := inputBits_injective t hbits
            exact hi (congrArg Fin.val hi')
          have hvindex : inputVertex i =
              deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val) := by
            apply Prod.ext
            · rfl
            · simpa [inputVertex, deBruijnVertexOfIndex] using
                inputBits_index (t := t) (m := i.val) hsmall
          have hvnothead : deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val) ≠
              headVertex := by
            intro hhead
            exact hnothead (hvindex.trans hhead)
          simp [hi, hvnothead, hvindex]
      · constructor
        · intro A hA
          have hAdeg : A.natDegree ≤ 2 ^ carrierDim := by
            simpa [R] using hA
          have hAmax : max 1 A.natDegree ≤ 2 ^ carrierDim := by
            have hpow : 1 ≤ 2 ^ carrierDim :=
              Nat.one_le_iff_ne_zero.mpr (by positivity)
            exact max_le hpow hAdeg
          have hcolorSet_card : colorSet.card ≤ 2 ^ (cBits + 1) := by
            dsimp [colorSet]
            calc
              (Finset.univ.image normalCode ∪ Finset.univ.image headCode).card ≤
                  (Finset.univ.image normalCode).card +
                    (Finset.univ.image headCode).card :=
                Finset.card_union_le _ _
              _ ≤ Fintype.card P.Color + Fintype.card P.Color := by
                gcongr
                · exact Finset.card_image_le
                · exact Finset.card_image_le
              _ = 2 * Fintype.card P.Color := by omega
              _ ≤ 2 * 2 ^ cBits := Nat.mul_le_mul_left 2 hC
              _ = 2 ^ (cBits + 1) := by
                calc
                  2 * 2 ^ cBits = 2 ^ cBits * 2 := by ring
                  _ = 2 ^ (cBits + 1) := (pow_succ 2 cBits).symm
          have hselector : ∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
              selectorZero v ≠ selectorOne v := by
            intro v
            simp [selectorZero, selectorOne, neighborIndex,
              FixedAffineEmbedding.affineNeighborIndex,
              FixedAffineEmbedding.affineIndex, deBruijnAffineSecondBit]
            cases frame v.1 v.2 lastBit <;> simp
          have hpolyZero :
              MvPolynomial.degreeOf (0 : Fin 19) poly ≤ Hset.card - 1 := by
            simpa [poly, UniColorConstraint.bundledConstraintOfAllowed] using
              (UniColorConstraint.bundledConstraint_degreeOf_zero_le
                Hset embed ζ selectorZero selectorOne
                (PCP.BenSassonSudan.localConstraintPolynomial colorSet allowed) colorSet
                hEmbedMem hTranslateMem)
          have hpolyTail (j : Fin 18) :
              MvPolynomial.degreeOf j.succ poly ≤ colorSet.card := by
            simpa [poly, UniColorConstraint.bundledConstraintOfAllowed] using
              (UniColorConstraint.bundledConstraintOfAllowed_degreeOf_succ_le
                Hset embed ζ selectorZero selectorOne hselector allowed colorSet j)
          have hCircuitPoly : circuit.poly = poly := by
            simpa [circuit] using PolynomialCircuit.poly_polynomialCircuit poly
          change (R.constraintPolynomial A).natDegree ≤
            2 ^ (carrierDim + cBits + 6)
          apply R.natDegree_constraintPolynomial_le_of_weighted A
            (2 ^ (carrierDim + cBits + 6))
          intro m hm
          have hmPoly : m ∈ poly.support := by
            have hmCircuit : m ∈ circuit.poly.support := by
              simpa [R] using hm
            simpa [hCircuitPoly] using hmCircuit
          let f : Fin 19 → ℕ := fun i =>
            m i * (R.assignmentSubstitution A i).natDegree
          have hmzero : m 0 ≤ Hset.card - 1 :=
            (MvPolynomial.monomial_le_degreeOf 0 hmPoly).trans hpolyZero
          have hsubst0 : (R.assignmentSubstitution A 0).natDegree = 1 := by
            simp [UniAlgCSP.assignmentSubstitution]
          have hsubst : ∀ i : Fin 19,
              (R.assignmentSubstitution A i).natDegree ≤ 2 ^ carrierDim := by
            intro i
            exact (R.natDegree_assignmentSubstitution_le A i).trans hAmax
          have htermzero : f 0 ≤ 2 ^ carrierDim := by
            dsimp [f]
            rw [hsubst0]
            calc
              m 0 * 1 ≤ (Hset.card - 1) * 1 := Nat.mul_le_mul_right 1 hmzero
              _ ≤ 2 ^ carrierDim := by rw [hHset_card]; omega
          have hterm_tail : ∀ (i : Fin 19), i ∈ m.support → i ≠ 0 →
              f i ≤ colorSet.card * 2 ^ carrierDim := by
            intro i hi hne
            obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne
            dsimp [f]
            have hmj : m j.succ ≤ colorSet.card :=
              (MvPolynomial.monomial_le_degreeOf j.succ hmPoly).trans (hpolyTail j)
            exact Nat.mul_le_mul hmj (hsubst j.succ)
          have htail_sum :
              ∑ i ∈ m.support.erase 0, f i ≤
                19 * (colorSet.card * 2 ^ carrierDim) := by
            calc
              ∑ i ∈ m.support.erase 0, f i ≤
                  ∑ i ∈ m.support.erase 0, colorSet.card * 2 ^ carrierDim := by
                apply Finset.sum_le_sum
                intro i hi
                apply hterm_tail i
                · exact Finset.mem_of_mem_erase hi
                · exact Finset.ne_of_mem_erase hi
              _ = (m.support.erase 0).card *
                  (colorSet.card * 2 ^ carrierDim) := by simp
              _ ≤ 19 * (colorSet.card * 2 ^ carrierDim) := by
                gcongr
                exact Finset.card_le_univ _
          have hfinal :
              ∑ i ∈ m.support, f i ≤
                19 * (colorSet.card * 2 ^ carrierDim) + 2 ^ carrierDim := by
            by_cases hmem : (0 : Fin 19) ∈ m.support
            · have hsplit := Finset.sum_erase_add m.support f hmem
              calc
                ∑ i ∈ m.support, f i =
                    (∑ i ∈ m.support.erase 0, f i) + f 0 := by
                  dsimp [f]
                  exact hsplit.symm
                _ ≤ 19 * (colorSet.card * 2 ^ carrierDim) + 2 ^ carrierDim :=
                  Nat.add_le_add htail_sum htermzero
            · have hsum :
                  (∑ i ∈ m.support, f i) =
                    ∑ i ∈ m.support.erase 0, f i := by
                simp [f, hmem]
              rw [hsum]
              exact htail_sum.trans (Nat.le_add_right _ _)
          calc
            ∑ i ∈ m.support,
                m i * (R.assignmentSubstitution A i).natDegree =
                ∑ i ∈ m.support, f i := by rfl
            _ ≤ 19 * (colorSet.card * 2 ^ carrierDim) + 2 ^ carrierDim := hfinal
            _ ≤ 19 * ((2 ^ (cBits + 1)) * 2 ^ carrierDim) + 2 ^ carrierDim := by
              gcongr
            _ = 38 * (2 ^ cBits * 2 ^ carrierDim) + 2 ^ carrierDim := by
              rw [show 2 ^ (cBits + 1) = 2 * 2 ^ cBits by
                simp [pow_succ, Nat.mul_comm]]
              ring
            _ ≤ 39 * (2 ^ cBits * 2 ^ carrierDim) := by
              have hpowc0 : 0 < 2 ^ cBits := by positivity
              have hprod : 2 ^ carrierDim ≤ 2 ^ cBits * 2 ^ carrierDim :=
                Nat.le_mul_of_pos_left (2 ^ carrierDim) hpowc0
              nlinarith
            _ = 39 * 2 ^ (cBits + carrierDim) := by
              conv_rhs => rw [pow_add]
            _ ≤ 64 * 2 ^ (cBits + carrierDim) := by gcongr; norm_num
            _ = 2 ^ (carrierDim + cBits + 6) := by
              calc
                64 * 2 ^ (cBits + carrierDim) =
                    2 ^ 6 * 2 ^ (cBits + carrierDim) := by norm_num
                _ = 2 ^ (6 + (cBits + carrierDim)) := by rw [← pow_add]
                _ = 2 ^ (carrierDim + cBits + 6) := by congr 1; omega
        · refine ⟨⟨choice, carrierDim, ?_, ?_, ?_⟩, ?_, ?_⟩
          · rfl
          · dsimp [carrierDim, cBits]
          · change Module.finrank (ZMod 2) (AdjoinRoot q) =
              carrierDim + cBits + 9
            calc
              Module.finrank (ZMod 2) (AdjoinRoot q) = q.natDegree := by
                simpa using Module.finrank_eq_card_basis fBasis
              _ = carrierDim + cBits + 9 := hqdeg0
          · have hOfBitsF_mem : ∀ b : Fin carrierDim → Bool, hOfBitsF b ∈ H :=
              fun b => (hOfBits hBasis b).2
            exact fun v c => codeFor_mem q t hC hbitsCarrier tag hOfBitsF H hOfBitsF_mem v c
          · -- `R.extract` described through the ambient power basis.
            have hbasis' : ∀ i : Fin q.natDegree, fBasis i = AdjoinRoot.root q ^ (i : ℕ) :=
              fun i => (AdjoinRoot.powerBasis' hq).basis_eq_pow i
            have hbsBasis : ∀ i : Fin carrierDim, (hBasis i : AdjoinRoot q) =
                AdjoinRoot.root q ^ (i : ℕ) := by
              intro i
              show (Module.Basis.span (lowPower_linearIndependent hq hcarrier) i : AdjoinRoot q) = _
              exact Module.Basis.coe_span_apply _ i
            let tag' : Fin q.natDegree := Fin.castLE hcarrier tag
            let ValidColor := {p : P.Color × Bool // p.2 = true ∨ P.extract p.1 ≠ none}
            let code : ValidColor → Fin q.natDegree → Bool := fun p i =>
              if hi : i.val < carrierDim then
                Function.update (padBits hbitsCarrier (finBitEnc hC p.1.1)) tag p.1.2 ⟨i.val, hi⟩
              else false
            let extractC : ValidColor → Option Bool :=
              fun p => if p.1.2 then none else P.extract p.1.1
            have hcode_eq : ∀ (p : ValidColor) (k : Fin carrierDim),
                code p (Fin.castLE hcarrier k) =
                  Function.update (padBits hbitsCarrier (finBitEnc hC p.1.1)) tag p.1.2 k := by
              intro p k
              show (if hi : (Fin.castLE hcarrier k : Fin q.natDegree).val < carrierDim then _
                else _) = _
              rw [Fin.val_castLE]
              rw [dite_eq_left k.isLt]
            have hcode_false : ∀ (p : ValidColor) (l : Fin q.natDegree), carrierDim ≤ l.val →
                code p l = false := by
              intro p l hl
              show (if hi : l.val < carrierDim then _ else _) = false
              rw [dite_eq_right (by omega)]
            have hbitsOf_eq_ambient : ∀ (z : AdjoinRoot q) (hz : z ∈ H) (k : Fin carrierDim),
                bitsOf z k = fieldBasisBitsEquiv fBasis z (Fin.castLE hcarrier k) := by
              intro z hz k
              have hbz : bitsOf z = hBitsOf hBasis ⟨z, hz⟩ := dite_eq_left hz
              have hzeq : z = hOfBitsF (bitsOf z) := by
                rw [hbz]
                show z = (hOfBits hBasis (hBitsOf hBasis ⟨z, hz⟩) : AdjoinRoot q)
                rw [hOfBits_hBitsOf]
              conv_rhs => rw [hzeq]
              exact (fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier hbsBasis
                (bitsOf z) k).symm
            have hmemH_of_high_false : ∀ z : AdjoinRoot q,
                (∀ l : Fin q.natDegree, carrierDim ≤ l.val →
                  fieldBasisBitsEquiv fBasis z l = false) → z ∈ H :=
              fun z hz =>
                mem_lowPowerSubmodule_of_fieldBasisBitsEquiv_eq_false fBasis hbasis' hcarrier z hz
            have hmatch_iff : ∀ (value : AdjoinRoot q) (p : ValidColor),
                (∀ i : Fin q.natDegree, fieldBasisBitsEquiv fBasis value i = code p i) ↔
                  value = hOfBitsF
                    (Function.update (padBits hbitsCarrier (finBitEnc hC p.1.1)) tag p.1.2) := by
              intro value p
              constructor
              · intro hmatch
                have hmemv : value ∈ H := by
                  apply hmemH_of_high_false value
                  intro l hl
                  rw [hmatch l, hcode_false p l hl]
                have hbv : bitsOf value =
                    Function.update (padBits hbitsCarrier (finBitEnc hC p.1.1)) tag p.1.2 := by
                  funext k
                  rw [hbitsOf_eq_ambient value hmemv k, hmatch (Fin.castLE hcarrier k), hcode_eq]
                have hzeq : value = hOfBitsF (bitsOf value) := by
                  have hbz : bitsOf value = hBitsOf hBasis ⟨value, hmemv⟩ := dite_eq_left hmemv
                  rw [hbz]
                  show value = (hOfBits hBasis (hBitsOf hBasis ⟨value, hmemv⟩) : AdjoinRoot q)
                  rw [hOfBits_hBitsOf]
                rw [hzeq, hbv]
              · intro heq i
                rw [heq]
                by_cases hi : i.val < carrierDim
                · have hkey : i = Fin.castLE hcarrier ⟨i.val, hi⟩ := Fin.ext rfl
                  rw [hkey, fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier
                    hbsBasis _ _, hcode_eq]
                · rw [fieldBasisBitsEquiv_hOfBits_of_not_mem fBasis hbasis' hBasis hcarrier
                    hbsBasis _ i ?_, hcode_false p i (by omega)]
                  rintro ⟨k, hk⟩
                  exact hi (hk ▸ k.isLt)
            have hextractC_eq : ∀ p : ValidColor,
                extractValue (hOfBitsF
                  (Function.update (padBits hbitsCarrier (finBitEnc hC p.1.1)) tag p.1.2)) =
                  extractC p := by
              intro p
              obtain ⟨⟨c, b⟩, _⟩ := p
              cases b
              · exact hextractNormal c
              · exact hextractHead c
            have hSomeChar : ∀ (value : AdjoinRoot q) (bit : Bool), extractValue value = some bit →
                ∃ p : ValidColor, (∀ i, fieldBasisBitsEquiv fBasis value i = code p i) ∧
                  fieldBasisBitsEquiv fBasis value tag' = false ∧ extractC p = some bit := by
              intro value bit hval
              have hmemv : value ∈ H := by
                by_contra hnot
                simp [hextractOfNotMem hnot] at hval
              dsimp only [extractValue] at hval
              simp only [dite_eq_left hmemv] at hval
              rcases hc0 : colorOf value with _ | c0
              · simp [hc0] at hval
              · simp only [hc0] at hval
                have htagval : bitsOf value tag = false := by
                  by_contra htagtrue
                  simp only [Bool.not_eq_false] at htagtrue
                  simp [htagtrue] at hval
                simp [htagval] at hval
                have hclearv : clearTag (bitsOf value) = padBits hbitsCarrier (finBitEnc hC c0) :=
                  (decodeBits_some hC hbitsCarrier hc0).symm
                have hbveq : bitsOf value =
                    Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag false := by
                  funext k
                  by_cases hk : k = tag
                  · subst hk; rw [htagval]; simp
                  · have hcf := congrFun hclearv k
                    simpa [clearTag, hk] using hcf
                have hveq : value =
                    hOfBitsF (Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag false) := by
                  have hzeq : value = hOfBitsF (bitsOf value) := by
                    have hbz : bitsOf value = hBitsOf hBasis ⟨value, hmemv⟩ := dite_eq_left hmemv
                    rw [hbz]
                    show value = (hOfBits hBasis (hBitsOf hBasis ⟨value, hmemv⟩) : AdjoinRoot q)
                    rw [hOfBits_hBitsOf]
                  rw [hzeq, hbveq]
                have hvalidc0 : (c0, false).2 = true ∨ P.extract (c0, false).1 ≠ none := by
                  right; show P.extract c0 ≠ none; rw [hval]; simp
                refine ⟨⟨(c0, false), hvalidc0⟩, ?_, ?_, ?_⟩
                · exact (hmatch_iff value ⟨(c0, false), hvalidc0⟩).mpr hveq
                · rw [hveq]
                  show fieldBasisBitsEquiv fBasis (hOfBitsF _) tag' = false
                  rw [show tag' = Fin.castLE hcarrier tag from rfl,
                    fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier hbsBasis
                      _ tag]
                  simp
                · show (if (false : Bool) then none else P.extract c0) = some bit
                  exact hval
            have hSomeIff : ∀ (value : AdjoinRoot q) (bit : Bool), extractValue value = some bit ↔
                ∃ c : ValidColor, (∀ i, fieldBasisBitsEquiv fBasis value i = code c i) ∧
                  fieldBasisBitsEquiv fBasis value tag' = false ∧ extractC c = some bit := by
              intro value bit
              constructor
              · exact hSomeChar value bit
              · rintro ⟨⟨⟨c, b⟩, hvalid⟩, hmatch, htagfalse, hextractceq⟩
                have hveq := (hmatch_iff value ⟨(c, b), hvalid⟩).mp hmatch
                have hbeqfalse : b = false := by
                  by_contra hbtrue
                  simp only [Bool.not_eq_false] at hbtrue
                  subst hbtrue
                  rw [hveq] at htagfalse
                  change fieldBasisBitsEquiv fBasis (hOfBitsF _) tag' = false at htagfalse
                  rw [show tag' = Fin.castLE hcarrier tag from rfl,
                    fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier hbsBasis
                      _ tag] at htagfalse
                  simp at htagfalse
                subst hbeqfalse
                rw [hveq, hextractC_eq ⟨(c, false), hvalid⟩]
                exact hextractceq
            have hNoneIff : ∀ value : AdjoinRoot q, extractValue value = none ↔
                (¬ ∃ c : ValidColor, ∀ i, fieldBasisBitsEquiv fBasis value i = code c i) ∨
                  ((∃ c : ValidColor, ∀ i, fieldBasisBitsEquiv fBasis value i = code c i) ∧
                    fieldBasisBitsEquiv fBasis value tag' = true) := by
              intro value
              constructor
              · intro hnone
                by_cases hmemv : value ∈ H
                · rcases hc0 : colorOf value with _ | c0
                  · left
                    rintro ⟨⟨⟨c, b⟩, hvalid⟩, hmatch⟩
                    have hveq := (hmatch_iff value ⟨(c, b), hvalid⟩).mp hmatch
                    have hcolor_eq : colorOf value = some c := by
                      rw [hveq]
                      cases b
                      · exact hcolorNormal c
                      · exact hcolorHead c
                    rw [hc0] at hcolor_eq
                    exact absurd hcolor_eq (by simp)
                  · by_cases htagval : bitsOf value tag
                    · right
                      have hvalidc0 : (c0, true).2 = true ∨ P.extract (c0, true).1 ≠ none :=
                        Or.inl rfl
                      have hclearv : clearTag (bitsOf value) =
                          padBits hbitsCarrier (finBitEnc hC c0) :=
                        (decodeBits_some hC hbitsCarrier hc0).symm
                      have hbveq : bitsOf value =
                          Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag true := by
                        funext k
                        by_cases hk : k = tag
                        · subst hk; rw [htagval]; simp
                        · have hcf := congrFun hclearv k
                          simpa [clearTag, hk] using hcf
                      have hveq : value = hOfBitsF
                          (Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag true) := by
                        have hzeq : value = hOfBitsF (bitsOf value) := by
                          have hbz : bitsOf value = hBitsOf hBasis ⟨value, hmemv⟩ := dite_eq_left hmemv
                          rw [hbz]
                          show value =
                            (hOfBits hBasis (hBitsOf hBasis ⟨value, hmemv⟩) : AdjoinRoot q)
                          rw [hOfBits_hBitsOf]
                        rw [hzeq, hbveq]
                      refine ⟨⟨⟨(c0, true), hvalidc0⟩,
                        (hmatch_iff value ⟨(c0, true), hvalidc0⟩).mpr hveq⟩, ?_⟩
                      rw [hveq]
                      show fieldBasisBitsEquiv fBasis (hOfBitsF _) tag' = true
                      rw [show tag' = Fin.castLE hcarrier tag from rfl,
                        fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier
                          hbsBasis _ tag]
                      simp
                    · left
                      rintro ⟨⟨⟨c, b⟩, hvalid⟩, hmatch⟩
                      have hveq := (hmatch_iff value ⟨(c, b), hvalid⟩).mp hmatch
                      have hcolor_eq : colorOf value = some c := by
                        rw [hveq]
                        cases b
                        · exact hcolorNormal c
                        · exact hcolorHead c
                      rw [hc0] at hcolor_eq
                      have hceq : c0 = c := Option.some.inj hcolor_eq
                      subst hceq
                      have hbfalse : b = false := by
                        by_contra hbtrue
                        simp only [Bool.not_eq_false] at hbtrue
                        subst hbtrue
                        have htagtrue' : bitsOf value tag = true := by
                          rw [hveq]
                          change bitsOf (hOfBitsF
                            (Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag true))
                            tag = true
                          rw [hbits_hOfBits]
                          simp
                        rw [htagtrue'] at htagval
                        exact htagval rfl
                      subst hbfalse
                      have htagfalse' : bitsOf value tag = false := by
                        rw [hveq]
                        change bitsOf (hOfBitsF
                          (Function.update (padBits hbitsCarrier (finBitEnc hC c0)) tag false))
                          tag = false
                        rw [hbits_hOfBits]
                        simp
                      have hextractnone : P.extract c0 = none := by
                        dsimp only [extractValue] at hnone
                        simp [dite_eq_left hmemv, hc0, htagfalse'] at hnone
                        exact hnone
                      rcases hvalid with hvalid | hvalid
                      · exact Bool.noConfusion hvalid
                      · exact hvalid hextractnone
                · left
                  rintro ⟨⟨⟨c, b⟩, hvalid⟩, hmatch⟩
                  have hveq := (hmatch_iff value ⟨(c, b), hvalid⟩).mp hmatch
                  apply hmemv
                  rw [hveq]
                  exact (hOfBits hBasis _).2
              · rintro (hnoexist | ⟨⟨⟨⟨c, b⟩, hvalid⟩, hmatch⟩, htagtrue⟩)
                · rcases hres : extractValue value with _ | bit
                  · rfl
                  · obtain ⟨p, hp1, -, -⟩ := hSomeChar value bit hres
                    exact absurd ⟨p, hp1⟩ hnoexist
                · have hveq := (hmatch_iff value ⟨(c, b), hvalid⟩).mp hmatch
                  have hbtrue : b = true := by
                    by_contra hbfalse
                    simp only [Bool.not_eq_true] at hbfalse
                    subst hbfalse
                    rw [hveq] at htagtrue
                    change fieldBasisBitsEquiv fBasis (hOfBitsF _) tag' = true at htagtrue
                    rw [show tag' = Fin.castLE hcarrier tag from rfl,
                      fieldBasisBitsEquiv_hOfBits_designated fBasis hbasis' hBasis hcarrier
                        hbsBasis _ tag] at htagtrue
                    simp at htagtrue
                  subst hbtrue
                  rw [hveq]
                  exact hextractHead c
            refine ⟨(inferInstance : Algebra (ZMod 2) R.𝔽), fBasis, ValidColor, inferInstance, code,
              tag', extractC, hSomeIff, hNoneIff⟩

/-- `exists_at` is the projection of `exists_at_witness` that forgets the codeword gadgets and the
vertex embedding. -/
theorem exists_at
    (P : GeneralizedDeBruijnGraphColoring) (t : ℕ) :
    ∃ (R : UniAlgCSP t 18),
      ((∃ (c : P.Color) (b : Bool), P.extract c = some b) →
        (∃ (v : R.𝔽) (b : Bool), R.extract v = some b) ∧
          (∃ v : R.𝔽, R.extract v = none)) ∧
      (∀ b : Bool, (∃ c : P.Color, P.extract c = some b) → ∃ v : R.𝔽, R.extract v = some b) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      (∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      R.h + (Fintype.card P.Color + 1) + 9 ≤ Module.finrank R.𝔹 R.𝔽 ∧
      (∀ (A : Polynomial R.𝔽), R.SatisfiesConstraint A →
        ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color,
          P.SatisfiesColoringConstraints t C ∧
          (∀ i : Fin (2 ^ t),
            R.extract (A.eval (R.I i).1) =
              if i.val = 2 ^ t - 1 then none else
                P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))))) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (Fintype.card P.Color + 1) + 6)) ∧
      ∃ (choice : UnivariateFieldChoice t) (carrierDim : ℕ),
        R.h = carrierDim ∧
          carrierDim =
            max
            (choice.s + (t + 3) + 2)
            (Fintype.card P.Color + 2) ∧
        Module.finrank R.𝔹 R.𝔽 =
          carrierDim + (Fintype.card P.Color + 1) + 9 := by
  obtain ⟨R, q, hFeq, hC, hbitsCarrier, tag, hOfBitsF, embed, _H, _bs, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_at_witness P t
  refine ⟨R, h1, h2, h3, h4, h5, ?_, h7.1, h7.2.1⟩
  intro A hSat
  obtain ⟨C, hSatC, -, hextract⟩ := h6 A hSat
  exact ⟨C, hSatC, hextract⟩

end ProperWitness

/-- **Theorem 6.2 for coloring problems, with bounds.** Every Generalized deBruijn Graph Coloring
problem `P` reduces by the identity map on `(y, t)` to a family of univariate algebraic CSPs
(both corrected as in errata E6 and E7), for inputs of length `K < 2 ^ t`. In addition the field
of each instance has dimension at least `h + cBits + 9` over its base field, and the constraint
polynomial of an assignment of degree at most `2 ^ h` has degree at most `2 ^ (h + cBits + 6)`.
The instances are those of `ProperWitness.exists_at`, built over the low-power carrier. -/
theorem exists_uniAlgCSP_of_coloring_proper (P : GeneralizedDeBruijnGraphColoring) :
    ∃ (d : ℕ) (R : (t : ℕ) → UniAlgCSP t d) (cBits : ℕ),
      (∀ (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔ (R t).Accepts' K hK.le y) ∧
      0 < cBits ∧
      (∀ t, (R t).h + cBits + 9 ≤ Module.finrank (R t).𝔹 (R t).𝔽) ∧
      (∀ (t : ℕ) (A : Polynomial (R t).𝔽), A.natDegree ≤ 2 ^ (R t).h →
        ((R t).constraintPolynomial A).natDegree ≤
          2 ^ ((R t).h + cBits + 6)) := by
  let cBits := Fintype.card P.Color + 1
  refine ⟨18, fun t => Classical.choose (ProperWitness.exists_at P t), cBits, ?_⟩
  have hproper : ∀ t,
      (∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔
          (Classical.choose (ProperWitness.exists_at P t)).Accepts' K hK.le y) ∧
      (Classical.choose (ProperWitness.exists_at P t)).h + cBits + 9 ≤
        Module.finrank (Classical.choose (ProperWitness.exists_at P t)).𝔹
          (Classical.choose (ProperWitness.exists_at P t)).𝔽 ∧
      (∀ (A : Polynomial (Classical.choose (ProperWitness.exists_at P t)).𝔽),
        A.natDegree ≤ 2 ^ (Classical.choose (ProperWitness.exists_at P t)).h →
          ((Classical.choose (ProperWitness.exists_at P t)).constraintPolynomial A).natDegree ≤
            2 ^ ((Classical.choose (ProperWitness.exists_at P t)).h + cBits + 6)) := by
    intro t
    have hs := Classical.choose_spec (ProperWitness.exists_at P t)
    refine ⟨hs.2.2.2.1, hs.2.2.2.2.1, ?_⟩
    simpa [cBits] using hs.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t K y hK
    exact (hproper t).1 K y hK
  · dsimp [cBits]
    omega
  · intro t
    exact (hproper t).2.1
  · intro t A hA
    exact (hproper t).2.2 A hA
/-- **Theorem 6.2 (Universality of the Univariate Algebraic CSP)**, corrected per erratum E7 (see
the section docstring above `UniAlgCSP.ConsistentWithInput'`; the literal statement is false, for
the same reason the literal Theorem 4.4 is).

For every machine `M` there is a setting of Definition 6.1's parameters, one per size
parameter `t`, such that the bounded-halting problem for `M` reduces **by the identity mapping on
`(y, t)`**: for `K < 2^t`, `M` halts on `y` within `2^t` steps iff there is an assignment
polynomial `A` of degree at most `2^h` satisfying the constraint polynomial and consistent with
`y`. In addition the field has dimension at least `h + cBits + 9` over the base field, and the
constraint polynomial of an assignment of degree at most `2^h` has degree at most
`2^(h + cBits + 6)`.

Proved by composing Theorem 4.4 for concrete machines (`accepts_iff_l47Accepts` and
`l47Accepts_iff_accepts'`, as in `exists_deBruijnColoringUniversal_corrected`, itself Lemmas
4.5+4.6+4.7) with `exists_uniAlgCSP_of_coloring_proper`. -/
theorem theorem6_2 {Q : Type} (Mach : BHMachine Q) [Fintype Q] :
    ∃ (d : ℕ) (R : (t : ℕ) → UniAlgCSP t d) (cBits : ℕ),
      (∀ (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        Mach.Accepts K y t ↔ (R t).Accepts' K hK.le y) ∧
      0 < cBits ∧
      (∀ t, (R t).h + cBits + 9 ≤ Module.finrank (R t).𝔹 (R t).𝔽) ∧
      (∀ (t : ℕ) (A : Polynomial (R t).𝔽), A.natDegree ≤ 2 ^ (R t).h →
        ((R t).constraintPolynomial A).natDegree ≤
          2 ^ ((R t).h + cBits + 6)) := by
  obtain ⟨d, R, cBits, hR, hcBits, hslack, hdegree⟩ :=
    exists_uniAlgCSP_of_coloring_proper (l47Coloring Mach)
  refine ⟨d, R, cBits, ?_, hcBits, hslack, hdegree⟩
  intro t K y hK
  refine ((accepts_iff_l47Accepts Mach t K y hK).trans ?_).trans (hR t K y hK)
  exact l47Accepts_iff_accepts' Mach t K y

/-- **The remaining content of Theorem 6.4**: reduce, by the identity map on `(y, t)`, the
Generalized deBruijn Graph Coloring problem (Definition 4.3, corrected per erratum E6) to the
Multivariate Algebraic CSP (Definition 6.3, corrected per erratum E7).

The paper is explicit that it proves the multivariate arithmetization by reference: "The
arithmetization to a multivariate algebraic CSP is similar to the one performed in [BGH⁺04b].
Hence, we omit the details of the proof and mention only the differences between the original
arithmetization and the one done here." The construction below formalizes the omitted proof and
uses the two *differences* prepared above:

* the low-degree extension of `f_v-type` ("using the fact that the vertex type is specified by an
  `NC₁` circuit (applied to the vertex name) and using Theorem 5.5, we obtain the desired low-degree
  extension", of degree at most `2^d·|H|`) is `exists_algCircuit_of_boolCircuit` (for a supplied
  circuit) and `exists_algCircuit_of_finFun_on` (for arbitrary finite data);
* the low-degree extension of `f_extract`, "a constant sized circuit", is the same theorem, and
  `exists_colorConstraint_lde` is the analogous statement for `f_color`, in exactly the `𝔽^4 → 𝔽`
  shape Definition 6.3's `ψ_t` needs.

A third ingredient, the multivariate low-degree extension turning a coloring into assignment
polynomials `A_i` of total degree `≤ m·2^h`, is `gridLDE`/`eval_gridLDE`/`totalDegree_gridLDE_le`
above.

The construction uses the padded `H^m` embedding of the vertex set, aligns the successor maps
with `Gamma`, interpolates the type and color payloads, and enforces the input/suffix clauses and
the converse color-code condition directly. It does not go through the Structured-CktSAT
arithmetization of [BGH⁺04b]. The dimension of the instance `R m t` is `m + 1`, and the
reduction holds for `m + 1 < t` and `K < 2^t`. -/
theorem exists_multiAlgCSP_of_coloring (P : GeneralizedDeBruijnGraphColoring) :
    ∃ R : (m t : ℕ) → MultiAlgCSP (m + 1) t,
      ∀ (m t K : ℕ) (y : Fin K → Bool), m + 1 < t → ∀ hK : K < 2 ^ t,
        P.Accepts' t K y ↔ (R m t).Accepts' K hK.le y := by
  classical
  have succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; simp [Nat.mul_comm]
  have fixed (m t : ℕ) :
      ∃ R : MultiAlgCSP (m + 1) t,
        ∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
          P.Accepts' t K y ↔ R.Accepts' K hK.le y := by
    let M := m + 1
    let : NeZero M := ⟨by dsimp [M]; omega⟩
    let k := t + 3
    let l := k ^ 2
    let cBits := Fintype.card P.Color + 1
    have hC : Fintype.card P.Color ≤ 2 ^ cBits := by
      dsimp [cBits]
      have hpow : 2 ^ Fintype.card P.Color ≤
          2 ^ (Fintype.card P.Color + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      exact (Nat.le_succ _).trans ((succ_le_two_pow _).trans hpow)
    let f := k + l + cBits + 2
    obtain ⟨q, hq, hqdeg, hqirr⟩ :=
      PCP.BenSassonSudan.exists_irreduciblePolynomial f (by
        dsimp [f, k, l, cBits]
        omega)
    let : Fact (Irreducible q) := ⟨hqirr⟩
    let fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q) :=
      (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis
    let topBasis : Module.Basis (Fin q.natDegree) (ZMod 2)
        (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) :=
      fBasis.map Submodule.topEquiv.symm
    let : Module.Finite (ZMod 2) (AdjoinRoot q) :=
      Module.Finite.of_basis fBasis
    let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
    let : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
    have hfinrank : Module.finrank (ZMod 2) (AdjoinRoot q) = q.natDegree := by
      simpa [fBasis] using Module.finrank_eq_card_basis fBasis
    have hcardF : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot q), hfinrank]
      norm_num
    have hk : k ≤ q.natDegree := by
      rw [hqdeg]
      dsimp [f]
      omega
    have hl : l ≤ q.natDegree := by
      rw [hqdeg]
      dsimp [f]
      omega
    have hcBits : cBits ≤ q.natDegree := by
      rw [hqdeg]
      dsimp [f]
      omega
    have htag : cBits + k < q.natDegree := by
      rw [hqdeg]
      dsimp [f]
      omega
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hcover : k ≤ M * q.natDegree := by
      calc
        k ≤ 1 * q.natDegree := by simpa using hk
        _ ≤ M * q.natDegree := Nat.mul_le_mul_right _ hM
    have hhpos : 0 < q.natDegree := lt_of_lt_of_le (by dsimp [k]; omega) hk
    have hlcard : Fintype.card (Fin l) ≤ 2 ^ l := by
      rw [Fintype.card_fin]
      exact (Nat.le_succ l).trans (succ_le_two_pow l)
    let layerBits (i : Fin l) : Fin q.natDegree → Bool :=
      padBits hl (finBitEnc hlcard i)
    let hOfBitsF (b : Fin q.natDegree → Bool) : AdjoinRoot q :=
      (hOfBits topBasis b : AdjoinRoot q)
    let bitsOf (z : AdjoinRoot q) : Fin q.natDegree → Bool :=
      hBitsOf topBasis ⟨z, Submodule.mem_top⟩
    have hbits_hOfBits (b : Fin q.natDegree → Bool) : bitsOf (hOfBitsF b) = b := by
      change hBitsOf topBasis (hOfBits topBasis b) = b
      exact hBitsOf_hOfBits topBasis b
    let inputVertex (i : Fin (2 ^ t)) : DeBruijnVertex k l :=
      (⟨0, by positivity⟩, inputBits t i)
    let actualHead : DeBruijnVertex k l :=
      inputVertex ⟨2 ^ t - 1, by
        have hpow : 0 < 2 ^ t := by positivity
        omega⟩
    have hheadEq : actualHead = deBruijnVertexOfIndex t (2 * 2 ^ t) := by
      apply Prod.ext
      · rfl
      · exact inputBits_completion t
    have hvertexIndex_injective {a b : ℕ}
        (ha : a < 2 ^ (t + 3)) (hb : b < 2 ^ (t + 3))
        (hab : deBruijnVertexOfIndex t a = deBruijnVertexOfIndex t b) : a = b := by
      have hbits := congrArg Prod.snd hab
      have hnatBits : natBits (t + 3) ⟨a, ha⟩ = natBits (t + 3) ⟨b, hb⟩ := by
        funext j
        have hj := congrFun hbits j
        change a.testBit j.val = b.testBit j.val at hj
        simpa [natBits] using hj
      exact congrArg Fin.val ((natBits_injective (t + 3)) hnatBits)
    let extraInputVertex (v : DeBruijnVertex k l) : Prop :=
      ∃ n : ℕ, 2 ^ t - 1 ≤ n ∧
        2 * 2 ^ t + 1 + n < 8 * 2 ^ t ∧
        v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + n)
    have hextra_not_head {v : DeBruijnVertex k l}
        (hv : extraInputVertex v) : v ≠ actualHead := by
      intro hhead
      obtain ⟨n, hn, hnbound, hvindex⟩ := hv
      have hindex :
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + n) =
            deBruijnVertexOfIndex t (2 * 2 ^ t) := by
        exact hvindex.symm.trans (hhead.trans hheadEq)
      have hnbound' : 2 * 2 ^ t + 1 + n < 2 ^ (t + 3) := by
        rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
        exact hnbound
      have hpow : 0 < 2 ^ t := by positivity
      have hheadbound : 2 * 2 ^ t < 2 ^ (t + 3) := by
        rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
        omega
      have hEq := hvertexIndex_injective hnbound' hheadbound hindex
      omega
    let tag : Fin q.natDegree := ⟨cBits + k, htag⟩
    let codeBits (c : P.Color) : Fin q.natDegree → Bool :=
      padBits hcBits (finBitEnc hC c)
    let packedBits (v : DeBruijnVertex k l) (c : P.Color) : Fin q.natDegree → Bool :=
      fun j =>
        if h0 : j.val < cBits then
          (finBitEnc hC c) ⟨j.val, h0⟩
        else if h1 : j.val < cBits + k then
          v.2 ⟨j.val - cBits, by omega⟩
        else if _ : j.val = cBits + k then
          decide (v = actualHead)
        else false
    let colorPayload (b : Fin q.natDegree → Bool) : Fin q.natDegree → Bool :=
      padBits hcBits (fun j : Fin cBits => b (Fin.castLE hcBits j))
    let wordOfPacked (b : Fin q.natDegree → Bool) : Fin k → Bool :=
      fun j => b ⟨cBits + j.val, by omega⟩
    let tagOfPacked (b : Fin q.natDegree → Bool) : Bool :=
      b ⟨cBits + k, by omega⟩
    have hcolor (v : DeBruijnVertex k l) (c : P.Color) :
        colorPayload (packedBits v c) = codeBits c := by
      funext j
      change padBits hcBits (fun j : Fin cBits =>
          packedBits v c (Fin.castLE hcBits j)) j =
        padBits hcBits (finBitEnc hC c) j
      by_cases hj : j.val < cBits
      · let j' : Fin cBits := ⟨j.val, hj⟩
        have hcast : (Fin.castLE hcBits j' : Fin q.natDegree) = j := by
          apply Fin.ext
          rfl
        rw [← hcast, padBits_castLE]
        simp [packedBits]
      · simp [padBits, hj]
    have hword (v : DeBruijnVertex k l) (c : P.Color) :
        wordOfPacked (packedBits v c) = v.2 := by
      funext j
      have hjk : cBits + j.val < cBits + k := by omega
      simp [wordOfPacked, packedBits, hjk]
    have htagOf (v : DeBruijnVertex k l) (c : P.Color) :
        tagOfPacked (packedBits v c) = decide (v = actualHead) := by
      have hjk : ¬ cBits + k < cBits := by omega
      have hjk' : ¬ cBits + k < cBits + k := by omega
      simp [tagOfPacked, packedBits, hjk]
    let payloadFromBits (b : Fin q.natDegree → Bool) : Option P.Color :=
      decodeBits hC hcBits (colorPayload b)
    let colorDecode (b : Fin q.natDegree → Bool) : Option P.Color :=
      payloadFromBits b
    have hcolorDecode (v : DeBruijnVertex k l) (c : P.Color) :
        colorDecode (packedBits v c) = some c := by
      change decodeBits hC hcBits (colorPayload (packedBits v c)) = some c
      rw [hcolor, decodeBits_code]
    let extractFromBits (b : Fin q.natDegree → Bool) : Option Bool :=
      match payloadFromBits b with
      | some c => if b tag then none else P.extract c
      | none => none
    let extractValue (z : AdjoinRoot q) : Option Bool :=
      extractFromBits (bitsOf z)
    have hextract_of_color (z : AdjoinRoot q) (c : P.Color)
        (hc : colorDecode (bitsOf z) = some c) :
        extractValue z = if bitsOf z tag then none else P.extract c := by
      change (match colorDecode (bitsOf z) with
        | some c => if bitsOf z tag then none else P.extract c
        | none => none) = _
      rw [hc]
    let layerDecode (b : Fin q.natDegree → Bool) : Option (Fin l) :=
      decodeBits hlcard hl b
    have hlayer (i : Fin l) : layerDecode (padBits hl (finBitEnc hlcard i)) = some i :=
      decodeBits_code hlcard hl i
    let vertexCodeBits (v : DeBruijnVertex k l) : Fin q.natDegree → Bool :=
      fun j =>
        if h0 : j.val < l then
          (finBitEnc hlcard v.1) ⟨j.val, h0⟩
        else if h1 : j.val < l + k then
          v.2 ⟨j.val - l, by omega⟩
        else false
    let vertexLayerBits (b : Fin q.natDegree → Bool) : Fin l → Bool :=
      fun j => b ⟨j.val, by omega⟩
    let vertexLayerDecode (b : Fin q.natDegree → Bool) : Option (Fin l) :=
      decodeBits hlcard le_rfl (vertexLayerBits b)
    let wordOfVertexCode (b : Fin q.natDegree → Bool) : Fin k → Bool :=
      fun j => b ⟨l + j.val, by omega⟩
    let vertexDecode (b : Fin q.natDegree → Bool) :
        Option (DeBruijnVertex k l) :=
      match vertexLayerDecode b with
      | some i => some (i, wordOfVertexCode b)
      | none => none
    have hvertexCodeBits (v : DeBruijnVertex k l) :
        vertexDecode (vertexCodeBits v) = some v := by
      have hlayerCode : vertexLayerDecode (vertexCodeBits v) = some v.1 := by
        dsimp [vertexLayerDecode]
        have hbits : vertexLayerBits (vertexCodeBits v) = finBitEnc hlcard v.1 := by
          funext j
          simp [vertexLayerBits, vertexCodeBits]
        rw [hbits]
        have hpad : padBits (le_rfl : l ≤ l) (finBitEnc hlcard v.1) =
            finBitEnc hlcard v.1 := by
          funext j
          simp [padBits]
        rw [← hpad]
        exact decodeBits_code hlcard le_rfl v.1
      have hwordCode : wordOfVertexCode (vertexCodeBits v) = v.2 := by
        funext j
        simp [wordOfVertexCode, vertexCodeBits]
      simp only [vertexDecode, hlayerCode]
      rw [hwordCode]
      rfl
    let guard (v : DeBruijnVertex k l) (c : P.Color) : Bool :=
      if extraInputVertex v then
        if v = actualHead then false else constraintBool (P.extract c = none)
      else false
    let assemble (b0 b1 b2 b3 : Fin q.natDegree → Bool) :
        Fin (4 * q.natDegree) → Bool := fun q' =>
      if q'.divNat = 0 then b0 q'.modNat
      else if q'.divNat = 1 then b1 q'.modNat
      else if q'.divNat = 2 then b2 q'.modNat
      else b3 q'.modNat
    let blockBits (b : Fin (4 * q.natDegree) → Bool) (j : Fin 4) :
        Fin q.natDegree → Bool := fun c => b (Fin.mkDivMod j c)
    have hblock (b0 b1 b2 b3 : Fin q.natDegree → Bool) (j : Fin 4) :
        blockBits (assemble b0 b1 b2 b3) j =
          fun c => if j = 0 then b0 c else if j = 1 then b1 c
            else if j = 2 then b2 c else b3 c := by
      funext c
      change (if (Fin.mkDivMod j c).divNat = 0 then b0 (Fin.mkDivMod j c).modNat
          else if (Fin.mkDivMod j c).divNat = 1 then b1 (Fin.mkDivMod j c).modNat
          else if (Fin.mkDivMod j c).divNat = 2 then b2 (Fin.mkDivMod j c).modNat
          else b3 (Fin.mkDivMod j c).modNat) = _
      rw [Fin.divNat_mkDivMod, Fin.modNat_mkDivMod]
    let psiBad (blocks : Fin 4 → Fin q.natDegree → Bool) : Bool :=
      match vertexDecode (blocks 0) with
      | none => true
      | some v =>
          match colorDecode (blocks 1), colorDecode (blocks 2), colorDecode (blocks 3) with
          | some a, some b, some c =>
              constraintBool
                  (P.colorConstraint (P.vType t v) a b c = false) ||
                constraintBool
                  (tagOfPacked (blocks 1) = decide (v = actualHead)) ||
                constraintBool
                  (tagOfPacked (blocks 2) = decide (deBruijnSucc v false = actualHead)) ||
                constraintBool
                  (tagOfPacked (blocks 3) = decide (deBruijnSucc v true = actualHead)) ||
                guard v a
          | _, _, _ => true
    let g : (Fin (4 * q.natDegree) → Bool) → Bool := fun bits =>
      psiBad (fun j => blockBits bits j)
    obtain ⟨psiCircuit, _hsize, _hdegree, hpsiCircuit⟩ :=
      exists_algCircuit_of_finFun_on_eval
        (H := (⊤ : Submodule (ZMod 2) (AdjoinRoot q))) topBasis
        (m := 4) (n := 4 * q.natDegree) (vars := fun i => i) g
    let layerCode (i : Fin l) : AdjoinRoot q := hOfBitsF (layerBits i)
    let embed (w : Fin k → Bool) : Fin M → AdjoinRoot q := fun j =>
      if j = 0 then hOfBitsF (padBits hk w) else 0
    let pointWord (x : Fin M → AdjoinRoot q) : Fin k → Bool := fun j =>
      hBitsOf topBasis ⟨x 0, Submodule.mem_top⟩ (Fin.castLE hk j)
    let vertexAt (i : Fin l) (x : Fin M → AdjoinRoot q) : DeBruijnVertex k l :=
      (i, pointWord x)
    have hpointWord_embed (w : Fin k → Bool) :
        pointWord (embed w) = w := by
      funext j
      change hBitsOf topBasis
          ⟨hOfBitsF (padBits hk w), Submodule.mem_top⟩ (Fin.castLE hk j) = w j
      rw [hBitsOf_hOfBits]
      exact padBits_castLE hk w j
    have hembed_injective : Function.Injective embed := by
      intro a b hab
      have hzero := congrFun hab (0 : Fin M)
      have hpad : padBits hk a = padBits hk b := by
        have hbits := congrArg (fun z : AdjoinRoot q =>
          hBitsOf topBasis ⟨z, Submodule.mem_top⟩) hzero
        change bitsOf (hOfBitsF (padBits hk a)) =
          bitsOf (hOfBitsF (padBits hk b)) at hbits
        rw [hbits_hOfBits, hbits_hOfBits] at hbits
        exact hbits
      funext j
      have hj := congrFun hpad (Fin.castLE hk j)
      simpa only [padBits_castLE] using hj
    let typeValue (i : Fin l) (x : Fin M → AdjoinRoot q) : AdjoinRoot q :=
      hOfBitsF (vertexCodeBits (vertexAt i x))
    have htypeCircuit (i : Fin l) :
        ∃ C : AlgCircuit (AdjoinRoot q) M,
          C.size ≤ q.natDegree *
              (40 * 2 ^ q.natDegree + M * q.natDegree *
                (9 * q.natDegree + 2) + 2) + q.natDegree + 1 ∧
            C.poly.totalDegree ≤
              Nat.card (⊤ : Submodule (ZMod 2) (AdjoinRoot q)) *
                2 ^ (4 * q.natDegree + 1) ∧
            ∀ x, C.eval x = typeValue i x := by
      have hvar : q.natDegree ≤ M * q.natDegree := by
        calc
          q.natDegree = 1 * q.natDegree := by simp
          _ ≤ M * q.natDegree := Nat.mul_le_mul_right _ hM
      have hdiv (j : Fin q.natDegree) :
          (Fin.castLE hvar j).divNat = (0 : Fin M) := by
        apply Fin.ext
        simp [Fin.divNat, Nat.div_eq_of_lt j.isLt]
      have hmod (j : Fin q.natDegree) :
          (Fin.castLE hvar j).modNat = j := by
        apply Fin.ext
        simp [Fin.modNat, Nat.mod_eq_of_lt j.isLt]
      obtain ⟨C, hsize, hdegree, hC⟩ :=
        exists_algCircuit_of_bitVector_on_eval
          (H := (⊤ : Submodule (ZMod 2) (AdjoinRoot q))) topBasis
          (m := M) (n := q.natDegree) (vars := fun j => Fin.castLE hvar j)
          (f := fun b j => vertexCodeBits (i,
            fun u : Fin k => b (Fin.castLE hk u)) j)
      refine ⟨C, hsize, hdegree, ?_⟩
      intro x
      let bits : Fin q.natDegree → Bool := fun j =>
        hBitsOf topBasis
          ⟨x (Fin.castLE hvar j).divNat, Submodule.mem_top⟩
          (Fin.castLE hvar j).modNat
      have hbits (u : Fin k) : bits (Fin.castLE hk u) = pointWord x u := by
        dsimp [bits, pointWord]
        rw [hdiv (Fin.castLE hk u), hmod (Fin.castLE hk u)]
      have hvertex :
          (i, fun u : Fin k => bits (Fin.castLE hk u)) = vertexAt i x := by
        apply Prod.ext
        · rfl
        · dsimp [vertexAt]
          funext u
          exact hbits u
      have hx := hC x (fun _ => Submodule.mem_top)
      change C.eval x =
        (hOfBits topBasis
          (fun j => vertexCodeBits (i, fun u : Fin k => bits (Fin.castLE hk u)) j) :
            AdjoinRoot q) at hx
      rw [hvertex] at hx
      simpa [typeValue, hOfBitsF] using hx
    choose T hT using htypeCircuit
    have hcanonical (i : Fin l) (w : Fin k → Bool) (a b c : P.Color)
        (hconstraint : P.colorConstraint (P.vType t (i, w)) a b c = false)
        (hguard : guard (i, w) a = false) :
        psiBad (fun j =>
          blockBits (assemble (vertexCodeBits (i, w)) (packedBits (i, w) a)
            (packedBits (deBruijnSucc (i, w) false) b)
            (packedBits (deBruijnSucc (i, w) true) c)) j) = false := by
      let v : DeBruijnVertex k l := (i, w)
      have hconstraint' : P.colorConstraint (P.vType t v) a b c = false := by
        simpa [v] using hconstraint
      have hguard' : guard v a = false := by simpa [v] using hguard
      let B : Fin 4 → Fin q.natDegree → Bool := fun j =>
        blockBits (assemble (vertexCodeBits v) (packedBits v a)
          (packedBits (deBruijnSucc v false) b)
          (packedBits (deBruijnSucc v true) c)) j
      have hB0 : B 0 = vertexCodeBits v := by
        dsimp [B]
        rw [hblock]
        simp
      have hB1 : B 1 = packedBits v a := by
        dsimp [B]
        rw [hblock]
        simp
      have hB2 : B 2 = packedBits (deBruijnSucc v false) b := by
        dsimp [B]
        rw [hblock]
        simp
      have hB3 : B 3 = packedBits (deBruijnSucc v true) c := by
        dsimp [B]
        rw [hblock]
        simp
      have hbadColor :
          constraintBool (P.colorConstraint (P.vType t v) a b c = false) = false :=
        (constraintBool_eq_false_iff _).2 hconstraint'
      have htag0 :
          constraintBool (tagOfPacked (packedBits v a) = decide (v = actualHead)) = false :=
        (constraintBool_eq_false_iff _).2 (htagOf _ _)
      have htag1 :
          constraintBool (tagOfPacked (packedBits (deBruijnSucc v false) b) =
            decide (deBruijnSucc v false = actualHead)) = false :=
        (constraintBool_eq_false_iff _).2 (htagOf _ _)
      have htag2 :
          constraintBool (tagOfPacked (packedBits (deBruijnSucc v true) c) =
            decide (deBruijnSucc v true = actualHead)) = false :=
        (constraintBool_eq_false_iff _).2 (htagOf _ _)
      have hcolor0 := hcolorDecode v a
      have hcolor1 := hcolorDecode (deBruijnSucc v false) b
      have hcolor2 := hcolorDecode (deBruijnSucc v true) c
      have hbadGuard : guard v a = false := hguard'
      change psiBad B = false
      simp only [psiBad]
      rw [hB0, hB1, hB2, hB3, hvertexCodeBits]
      simp [hcolor0, hcolor1, hcolor2, hbadColor, htag0, htag1, htag2, hbadGuard]
    have hinput_injective : Function.Injective
        (fun i : Fin (2 ^ t) => embed (inputBits t i)) := by
      intro i j hij
      apply inputBits_injective t
      have hword := congrArg pointWord hij
      simpa [hpointWord_embed] using hword
    let R : MultiAlgCSP M t := {
      𝔹 := ZMod 2
      𝔽 := AdjoinRoot q
      H := ⊤
      h := q.natDegree
      hh_pos := hhpos
      hcover := hcover
      basis := topBasis
      T := T
      ψ := fun _ => psiCircuit
      extract := extractValue
      I := fun i => ⟨embed (inputBits t i), fun _ => Submodule.mem_top⟩
      I_injective := by
        intro i j hij
        apply hinput_injective
        exact congrArg Subtype.val hij
    }
    have hI (i : Fin (2 ^ t)) :
        (R.I i).1 = embed (inputBits t i) := rfl
    have hloc (i : Fin l) :
        R.flipLoc i.val =
          (⟨0, by positivity⟩,
            Fin.castLE hk (deBruijnFlipIndex (k := k) i)) := by
      have hpos : 0 < k := by dsimp [k]; omega
      have hmod : i.val % k < q.natDegree :=
        (Nat.mod_lt _ hpos).trans_le hk
      have hmod' : i.val % (t + 3) < q.natDegree := by
        simpa [k] using hmod
      have hdiv' : i.val % (t + 3) / q.natDegree = 0 :=
        Nat.div_eq_of_lt hmod'
      apply Prod.ext
      · apply Fin.ext
        simp [R, MultiAlgCSP.flipLoc, hdiv']
      · apply Fin.ext
        change i.val % (t + 3) % q.natDegree = i.val % k
        simpa [k] using (Nat.mod_eq_of_lt hmod')
    have hflipValue (b : Fin q.natDegree) (z : AdjoinRoot q) :
        R.flipHBit b z =
          (topBasis.equivFun.symm
            (Function.update (topBasis.equivFun ⟨z, Submodule.mem_top⟩) b
              (1 - topBasis.equivFun ⟨z, Submodule.mem_top⟩ b))).1 := by
      simp [R, MultiAlgCSP.flipHBit]
    have hflipBits (i : Fin l) (x : Fin M → AdjoinRoot q) :
        hBitsOf topBasis ⟨(R.Gamma1 i x) 0, Submodule.mem_top⟩ =
          Function.update (hBitsOf topBasis ⟨x 0, Submodule.mem_top⟩)
            (Fin.castLE hk (deBruijnFlipIndex (k := k) i))
            (!(hBitsOf topBasis ⟨x 0, Submodule.mem_top⟩
              (Fin.castLE hk (deBruijnFlipIndex (k := k) i)))) := by
      rw [show (R.Gamma1 i x) 0 =
          R.flipHBit (Fin.castLE hk (deBruijnFlipIndex (k := k) i)) (x 0) by
            simp [MultiAlgCSP.Gamma1, hloc i]]
      rw [hflipValue]
      exact flipHBit_top_hBitsOf topBasis
        (Fin.castLE hk (deBruijnFlipIndex (k := k) i)) (x 0)
    have hrestrict (b : Fin q.natDegree → Bool) (i : Fin k) (j : Fin k) :
        Function.update b (Fin.castLE hk i)
            (!(b (Fin.castLE hk i))) (Fin.castLE hk j) =
          Function.update (fun r : Fin k => b (Fin.castLE hk r)) i
            (!(b (Fin.castLE hk i))) j := by
      by_cases hji : j = i
      · subst j
        simp
      · have hcast : Fin.castLE hk j ≠ Fin.castLE hk i := by
          intro hEq
          exact hji ((Fin.castLE_injective hk) hEq)
        simp [Function.update, hji, hcast]
    have hpointWord_gamma1 (i : Fin l) (x : Fin M → AdjoinRoot q) :
        pointWord (R.Gamma1 i x) =
          flipBit (pointWord x) (deBruijnFlipIndex (k := k) i) := by
      funext j
      change hBitsOf topBasis ⟨(R.Gamma1 i x) 0, Submodule.mem_top⟩
          (Fin.castLE hk j) =
        Function.update (fun r : Fin k =>
          hBitsOf topBasis ⟨x 0, Submodule.mem_top⟩ (Fin.castLE hk r))
          (deBruijnFlipIndex (k := k) i)
          (!(hBitsOf topBasis ⟨x 0, Submodule.mem_top⟩
            (Fin.castLE hk (deBruijnFlipIndex (k := k) i)))) j
      rw [hflipBits i x]
      exact hrestrict _ _ _
    have hvertex_gamma0 (i : Fin l) (x : Fin M → AdjoinRoot q) :
        vertexAt (i + 1) (R.Gamma0 i x) =
          deBruijnSucc (vertexAt i x) false := by
      rfl
    have hvertex_gamma1 (i : Fin l) (x : Fin M → AdjoinRoot q) :
        vertexAt (i + 1) (R.Gamma1 i x) =
          deBruijnSucc (vertexAt i x) true := by
      apply Prod.ext
      · rfl
      · exact hpointWord_gamma1 i x
    have hextractPacked (v : DeBruijnVertex k l) (c : P.Color) :
        extractValue (hOfBitsF (packedBits v c)) =
          if v = actualHead then none else P.extract c := by
      have hc : colorDecode (bitsOf (hOfBitsF (packedBits v c))) = some c := by
        rw [hbits_hOfBits]
        exact hcolorDecode v c
      have h := hextract_of_color (hOfBitsF (packedBits v c)) c hc
      rw [hbits_hOfBits] at h
      have htagEq : tag = (⟨cBits + k, by omega⟩ : Fin q.natDegree) := by
        apply Fin.ext
        rfl
      have htagValue : (packedBits v c) tag = decide (v = actualHead) := by
        rw [htagEq]
        simpa [tagOfPacked] using htagOf v c
      rw [htagValue] at h
      simpa using h
    have hvertex_input (i : Fin (2 ^ t)) :
        vertexAt 0 (embed (inputBits t i)) = inputVertex i := by
      apply Prod.ext
      · rfl
      · simp [vertexAt, pointWord, inputVertex, hpointWord_embed]
    have hnothead_input {i : Fin (2 ^ t)} (hi : i.val + 1 < 2 ^ t) :
        inputVertex i ≠ actualHead := by
      intro hh
      have hbits : inputBits t i = inputBits t
          ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := by
        calc
          inputBits t i = (inputVertex i).2 := rfl
          _ = actualHead.2 := congrArg Prod.snd hh
          _ = inputBits t ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := rfl
      have hij := inputBits_injective t hbits
      have hval := congrArg Fin.val hij
      have hpow : 0 < 2 ^ t := by positivity
      have hone : 1 ≤ 2 ^ t := by omega
      have hlast : (2 ^ t - 1) + 1 = 2 ^ t := Nat.sub_add_cancel hone
      rw [hval, hlast] at hi
      exact (Nat.lt_irrefl _ hi)
    let flatBits (z : Fin 4 → AdjoinRoot q) : Fin (4 * q.natDegree) → Bool :=
      fun i => bitsOf (z i.divNat) i.modNat
    have hblock_bits (z : Fin 4 → AdjoinRoot q) (j : Fin 4) :
        blockBits (flatBits z) j = bitsOf (z j) := by
      funext c
      change bitsOf (z (Fin.mkDivMod j c).divNat) (Fin.mkDivMod j c).modNat =
        bitsOf (z j) c
      rw [Fin.divNat_mkDivMod, Fin.modNat_mkDivMod]
    refine ⟨R, ?_⟩
    intro K y hK
    constructor
    · rintro ⟨C, hSat, hCons⟩
      let assignmentValue (i : Fin l) (x : Fin M → AdjoinRoot q) : AdjoinRoot q :=
        hOfBitsF (packedBits (vertexAt i x) (C (vertexAt i x)))
      let A : Fin l → MvPolynomial (Fin M) (AdjoinRoot q) := fun i =>
        gridLDE (Finset.univ : Finset (AdjoinRoot q)) (assignmentValue i)
      have hAeval (i : Fin l) (x : Fin M → AdjoinRoot q) :
          MvPolynomial.eval x (A i) = assignmentValue i x := by
        dsimp [A]
        apply eval_gridLDE
        intro j
        simp
      have hAdeg (i : Fin l) : (A i).totalDegree ≤ M * 2 ^ q.natDegree := by
        have hdeg := totalDegree_gridLDE_le
          (Finset.univ : Finset (AdjoinRoot q)) (assignmentValue i)
        simpa [A, hcardF] using hdeg
      have hguardC (v : DeBruijnVertex k l) : guard v (C v) = false := by
        by_cases he : extraInputVertex v
        · obtain ⟨n, hn, hnbound, hv⟩ := he
          have hblank := hCons.2 n (by omega) hnbound
          have hextra : extraInputVertex v := ⟨n, hn, hnbound, hv⟩
          have hnothead := hextra_not_head hextra
          have hp : P.extract (C v) = none := by
            simpa [hv] using hblank
          simp [guard, hextra, hnothead, (constraintBool_eq_false_iff _).2 hp]
        · simp [guard, he]
      have hsatA : R.SatisfiesConstraint
          (fun i x => MvPolynomial.eval x (A i)) := by
        intro i x hx o
        let v := vertexAt i x
        let z : Fin 4 → AdjoinRoot q :=
          ![(T i).eval x,
            MvPolynomial.eval x (A i),
            MvPolynomial.eval (R.Gamma0 i x) (A (i + 1)),
            MvPolynomial.eval (R.Gamma1 i x) (A (i + 1))]
        have hb0 : blockBits (flatBits z) 0 = vertexCodeBits v := by
          rw [hblock_bits]
          change bitsOf ((T i).eval x) = vertexCodeBits v
          rw [(hT i).2.2]
          simp [typeValue, hOfBitsF, hbits_hOfBits, v]
        have hb1 : blockBits (flatBits z) 1 =
            packedBits v (C v) := by
          rw [hblock_bits]
          simp [z, assignmentValue, v, hAeval, hOfBitsF, hbits_hOfBits]
        have hb2 : blockBits (flatBits z) 2 =
            packedBits (deBruijnSucc v false) (C (deBruijnSucc v false)) := by
          rw [hblock_bits]
          change bitsOf (MvPolynomial.eval (R.Gamma0 i x) (A (i + 1))) = _
          rw [hAeval (i + 1) (R.Gamma0 i x)]
          dsimp [assignmentValue]
          rw [hvertex_gamma0 i x]
          simp [hOfBitsF, hbits_hOfBits, v]
        have hb3 : blockBits (flatBits z) 3 =
            packedBits (deBruijnSucc v true) (C (deBruijnSucc v true)) := by
          rw [hblock_bits]
          change bitsOf (MvPolynomial.eval (R.Gamma1 i x) (A (i + 1))) = _
          rw [hAeval (i + 1) (R.Gamma1 i x)]
          dsimp [assignmentValue]
          rw [hvertex_gamma1 i x]
          simp [hOfBitsF, hbits_hOfBits, v]
        have hgood := hcanonical v.1 v.2 (C v)
          (C (deBruijnSucc v false)) (C (deBruijnSucc v true))
          (hSat v) (hguardC v)
        have hgood' : psiBad (fun j => blockBits (flatBits z) j) = false := by
          have hveta : (v.1, v.2) = v := by cases v; rfl
          rw [hveta] at hgood
          have hblocks :
              (fun j => blockBits (flatBits z) j) =
                (fun j => blockBits
                  (assemble (vertexCodeBits v)
                    (packedBits v (C v))
                    (packedBits (deBruijnSucc v false)
                      (C (deBruijnSucc v false)))
                    (packedBits (deBruijnSucc v true)
                      (C (deBruijnSucc v true)))) j) := by
            funext j
            fin_cases j
            · rw [hblock]
              exact hb0
            · rw [hblock]
              exact hb1
            · rw [hblock]
              exact hb2
            · rw [hblock]
              exact hb3
          rw [hblocks]
          exact hgood
        have heval := hpsiCircuit z (fun _ => Submodule.mem_top)
        have heval' : psiCircuit.eval z = boolVal (AdjoinRoot q) (g (flatBits z)) := by
          simpa [flatBits, bitsOf] using heval
        have hg : g (flatBits z) = false := by
          simpa [g] using hgood'
        change psiCircuit.eval z = 0
        rw [heval', hg]
        rfl
      have hinput : R.ConsistentWithInput K hK.le y
          (fun i x => MvPolynomial.eval x (A i)) := by
        intro j
        let i : Fin (2 ^ t) := ⟨j.val, lt_of_lt_of_le j.isLt hK.le⟩
        let v := inputVertex i
        have hi : i.val + 1 < 2 ^ t := by
          change j.val + 1 < 2 ^ t
          omega
        have hnothead := hnothead_input hi
        have hnothead' : v ≠ actualHead := by simpa [v] using hnothead
        have hpoint : (R.I i).1 = embed (inputBits t i) := hI i
        have hvpoint : vertexAt 0 (embed (inputBits t i)) = v := hvertex_input i
        change extractValue (MvPolynomial.eval (R.I ⟨j.val,
          lt_of_lt_of_le j.isLt hK.le⟩).1 (A 0)) = some (y j)
        rw [show (⟨j.val, lt_of_lt_of_le j.isLt hK.le⟩ : Fin (2 ^ t)) = i by rfl,
          hpoint, hAeval]
        dsimp [assignmentValue]
        rw [hvpoint, hextractPacked]
        simp [hnothead']
        have hvindex : v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + j.val) := by
          apply Prod.ext
          · rfl
          · simpa [v, i, inputVertex, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := j.val) (by omega)
        rw [hvindex]
        exact hCons.1 j
      have hblank : ∀ i : Fin (2 ^ t), K ≤ (i : ℕ) →
          R.extract (MvPolynomial.eval (R.I i).1 (A 0)) = none := by
        intro i hi
        by_cases hdirect : i.val + 1 < 2 ^ t
        · let v := inputVertex i
          have hnothead := hnothead_input hdirect
          have hnothead' : v ≠ actualHead := by simpa [v] using hnothead
          have hpoint : (R.I i).1 = embed (inputBits t i) := hI i
          have hvpoint : vertexAt 0 (embed (inputBits t i)) = v := hvertex_input i
          have hblankv := hCons.2 i.val (by omega)
            (by omega : 2 * 2 ^ t + 1 + i.val < 8 * 2 ^ t)
          change extractValue (MvPolynomial.eval (R.I i).1 (A 0)) = none
          rw [hpoint, hAeval]
          dsimp [assignmentValue]
          rw [hvpoint, hextractPacked]
          simp [hnothead']
          have hvindex : v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val) := by
            apply Prod.ext
            · rfl
            · simpa [v, inputVertex, deBruijnVertexOfIndex] using
                inputBits_index (t := t) (m := i.val) (by omega)
          rw [hvindex]
          exact hblankv
        · have hlast : i = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
            apply Fin.ext
            have hs : i.val + 1 = 2 ^ t := Nat.le_antisymm
              (Nat.succ_le_of_lt i.isLt)
              (Nat.le_of_not_gt (a := i.val + 1) (b := 2 ^ t) hdirect)
            have hval := congrArg (fun n => n - 1) hs
            simpa [Nat.add_sub_cancel] using hval
          rw [hlast]
          change extractValue (MvPolynomial.eval (R.I ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩).1 (A 0)) = none
          rw [hI, hAeval]
          dsimp [assignmentValue]
          rw [hvertex_input, hextractPacked]
          simp [actualHead]
      exact ⟨A, hAdeg, hsatA, hinput, hblank⟩
    · rintro ⟨A, _hAdeg, hSat, hCons⟩
      have hgamma0 (v : DeBruijnVertex k l) :
          R.Gamma0 v.1 (embed v.2) = embed (deBruijnSucc v false).2 := by
        funext j
        simp [R, MultiAlgCSP.Gamma0, embed, deBruijnSucc, DeBruijnVertex.bits]
      have hgamma1 (v : DeBruijnVertex k l) :
          R.Gamma1 v.1 (embed v.2) = embed (deBruijnSucc v true).2 := by
        funext j
        by_cases hj : j = 0
        · subst j
          have hbits := hflipBits v.1 (embed v.2)
          have hbits' :
              hBitsOf topBasis
                  ⟨(R.Gamma1 v.1 (embed v.2)) 0, Submodule.mem_top⟩ =
                padBits hk (flipBit v.2 (deBruijnFlipIndex v.1)) := by
            rw [hbits]
            have hembedBits :
                hBitsOf topBasis
                    ⟨(embed v.2) 0, Submodule.mem_top⟩ = padBits hk v.2 := by
              change hBitsOf topBasis
                  ⟨hOfBitsF (padBits hk v.2), Submodule.mem_top⟩ = _
              exact hBitsOf_hOfBits topBasis _
            rw [hembedBits]
            simpa using
              (padBits_flip hk v.2 (deBruijnFlipIndex v.1)).symm
          change (R.Gamma1 v.1 (embed v.2)) 0 =
            hOfBitsF (padBits hk (deBruijnSucc v true).2)
          have hsucc : (deBruijnSucc v true).2 =
              flipBit v.2 (deBruijnFlipIndex v.1) := by
            rfl
          rw [hsucc]
          have hvalue :
              (R.Gamma1 v.1 (embed v.2)) 0 =
                (hOfBits topBasis
                  (hBitsOf topBasis
                    ⟨(R.Gamma1 v.1 (embed v.2)) 0, Submodule.mem_top⟩) :
                  AdjoinRoot q) := by
            symm
            exact congrArg Subtype.val
              (hOfBits_hBitsOf topBasis
                ⟨(R.Gamma1 v.1 (embed v.2)) 0, Submodule.mem_top⟩)
          rw [hbits'] at hvalue
          simpa [hOfBitsF, deBruijnSucc] using hvalue
        · simp [R, MultiAlgCSP.Gamma1, embed, hloc v.1, hj]
      let assignmentValue (i : Fin l) (x : Fin M → AdjoinRoot q) : AdjoinRoot q :=
        MvPolynomial.eval x (A i)
      let zAt (v : DeBruijnVertex k l) : Fin 4 → AdjoinRoot q :=
        ![(T v.1).eval (embed v.2),
          assignmentValue v.1 (embed v.2),
          assignmentValue (v.1 + 1) (R.Gamma0 v.1 (embed v.2)),
          assignmentValue (v.1 + 1) (R.Gamma1 v.1 (embed v.2))]
      let bitVector (v : DeBruijnVertex k l) : Fin (4 * q.natDegree) → Bool :=
        flatBits (zAt v)
      have hblockAt (v : DeBruijnVertex k l) (j : Fin 4) :
          blockBits (bitVector v) j = bitsOf (zAt v j) := by
        simpa [bitVector] using hblock_bits (zAt v) j
      have hblock0 (v : DeBruijnVertex k l) :
          blockBits (bitVector v) 0 = vertexCodeBits v := by
        rw [hblockAt]
        change bitsOf ((T v.1).eval (embed v.2)) = vertexCodeBits v
        rw [(hT v.1).2.2]
        dsimp [typeValue]
        have hvAt : vertexAt v.1 (embed v.2) = v := by
          apply Prod.ext
          · rfl
          · exact hpointWord_embed v.2
        rw [hvAt]
        exact hbits_hOfBits _
      have hmatchAt (v : DeBruijnVertex k l) :
          psiBad (fun j => blockBits (bitVector v) j) = false := by
        have hzero := hSat v.1 (embed v.2) (fun _ => Submodule.mem_top) 0
        change psiCircuit.eval (zAt v) = 0 at hzero
        have heval := hpsiCircuit (zAt v) (fun _ => Submodule.mem_top)
        have heval' : psiCircuit.eval (zAt v) =
            boolVal (AdjoinRoot q) (g (bitVector v)) := by
          simpa [bitVector, flatBits, bitsOf] using heval
        have hz : boolVal (AdjoinRoot q) (g (bitVector v)) = 0 := by
          rw [← heval']
          exact hzero
        have hg : g (bitVector v) = false := by
          cases hgb : g (bitVector v) <;> simp [hgb] at hz ⊢
        simpa [g] using hg
      have hcolor_exists (v : DeBruijnVertex k l) :
          ∃ c : P.Color,
            colorDecode (bitsOf (assignmentValue v.1 (embed v.2))) = some c := by
        have hmatch := hmatchAt v
        have hown : ∃ c : P.Color,
            colorDecode (blockBits (bitVector v) 1) = some c := by
          by_contra hnone
          have hnone' : colorDecode (blockBits (bitVector v) 1) = none := by
            cases hv : colorDecode (blockBits (bitVector v) 1) with
            | none => rfl
            | some c => exact False.elim (hnone ⟨c, hv⟩)
          have hmatch' := hmatch
          dsimp [psiBad] at hmatch'
          rw [hblock0 v, hvertexCodeBits v] at hmatch'
          simp [hnone'] at hmatch'
        obtain ⟨c, hc⟩ := hown
        refine ⟨c, ?_⟩
        rw [hblockAt v 1] at hc
        simpa [zAt, assignmentValue] using hc
      choose C hCcolor using hcolor_exists
      have hlocal (v : DeBruijnVertex k l) :
          P.colorConstraint (P.vType t v) (C v)
              (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false ∧
            bitsOf (assignmentValue v.1 (embed v.2)) tag =
              (if v = actualHead then true else false) ∧
            (if extraInputVertex v then
              if v = actualHead then false else constraintBool (P.extract (C v) = none)
             else false) = false := by
        have hblock1 : blockBits (bitVector v) 1 =
            bitsOf (assignmentValue v.1 (embed v.2)) := by
          rw [hblockAt]
          rfl
        have hblock2 : blockBits (bitVector v) 2 =
            bitsOf (assignmentValue (v.1 + 1)
              (R.Gamma0 v.1 (embed v.2))) := by
          rw [hblockAt]
          rfl
        have hblock3 : blockBits (bitVector v) 3 =
            bitsOf (assignmentValue (v.1 + 1)
              (R.Gamma1 v.1 (embed v.2))) := by
          rw [hblockAt]
          rfl
        have hown : colorDecode (blockBits (bitVector v) 1) = some (C v) := by
          rw [hblock1]
          exact hCcolor v
        have hnb0 : colorDecode (blockBits (bitVector v) 2) =
            some (C (deBruijnSucc v false)) := by
          rw [hblock2, hgamma0 v]
          change colorDecode (bitsOf (assignmentValue (deBruijnSucc v false).1
            (embed (deBruijnSucc v false).2))) = _
          exact hCcolor (deBruijnSucc v false)
        have hnb1 : colorDecode (blockBits (bitVector v) 3) =
            some (C (deBruijnSucc v true)) := by
          rw [hblock3, hgamma1 v]
          change colorDecode (bitsOf (assignmentValue (deBruijnSucc v true).1
            (embed (deBruijnSucc v true).2))) = _
          exact hCcolor (deBruijnSucc v true)
        have hmatch := hmatchAt v
        dsimp [psiBad] at hmatch
        rw [hblock0 v, hvertexCodeBits v, hown, hnb0, hnb1] at hmatch
        rw [hblock1] at hmatch
        have hor := Bool.or_eq_false_iff.mp hmatch
        have hparts := Bool.or_eq_false_iff.mp hor.1
        have hparts' := Bool.or_eq_false_iff.mp hparts.1
        have hparts'' := Bool.or_eq_false_iff.mp hparts'.1
        have hconstraint :
            P.colorConstraint (P.vType t v) (C v)
                (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false := by
          exact (constraintBool_eq_false_iff _).mp hparts''.1
        have htagval : tagOfPacked (bitsOf (assignmentValue v.1 (embed v.2))) =
            decide (v = actualHead) := by
          exact (constraintBool_eq_false_iff _).mp hparts''.2
        have htagval' : bitsOf (assignmentValue v.1 (embed v.2)) tag =
            if v = actualHead then true else false := by
          simpa [tagOfPacked] using htagval
        exact ⟨hconstraint, htagval', hor.2⟩
      have hSatC : P.SatisfiesColoringConstraints t C := by
        intro v
        exact (hlocal v).1
      have hInputC : P.ConsistentWithInput t K y C := by
        intro j
        let i : Fin (2 ^ t) := ⟨j.val, lt_of_lt_of_le j.isLt hK.le⟩
        let v : DeBruijnVertex k l := inputVertex i
        have hi : i.val + 1 < 2 ^ t := by
          change j.val + 1 < 2 ^ t
          omega
        have hnothead := hnothead_input hi
        have hnothead' : v ≠ actualHead := by simpa [v] using hnothead
        have hpoint : (R.I i).1 = embed (inputBits t i) := hI i
        have hvpoint : vertexAt 0 (embed (inputBits t i)) = v := hvertex_input i
        have hcolor := hCcolor v
        have htag := (hlocal v).2.1
        have hR := hCons.1 j
        change extractValue (assignmentValue 0 (R.I ⟨j.val,
          lt_of_lt_of_le j.isLt hK.le⟩)) = some (y j) at hR
        rw [show (⟨j.val, lt_of_lt_of_le j.isLt hK.le⟩ : Fin (2 ^ t)) = i by rfl,
          hpoint] at hR
        have hR' : extractValue (assignmentValue v.1 (embed v.2)) = some (y j) := by
          simpa [i, v, inputVertex] using hR
        have hextract : extractValue (assignmentValue v.1 (embed v.2)) =
            if bitsOf (assignmentValue v.1 (embed v.2)) tag then none else P.extract (C v) := by
          exact hextract_of_color _ (C v) hcolor
        rw [hextract] at hR'
        rw [htag] at hR'
        have hvindex : v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + j.val) := by
          apply Prod.ext
          · rfl
          · simpa [v, i, inputVertex, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := j.val) (by omega)
        rw [← hvindex]
        simpa [hnothead'] using hR'
      have hBlankC : ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
          P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none := by
        intro m hm hmbound
        by_cases hdirect : m + 1 < 2 ^ t
        · let i : Fin (2 ^ t) := ⟨m, by omega⟩
          let v : DeBruijnVertex k l := inputVertex i
          have hpoint : (R.I i).1 = embed (inputBits t i) := hI i
          have hvpoint : vertexAt 0 (embed (inputBits t i)) = v := hvertex_input i
          have hnone := hCons.2 i (by simpa [i] using hm)
          have hcolor := hCcolor v
          have htag := (hlocal v).2.1
          change extractValue (assignmentValue 0 (R.I i)) = none at hnone
          rw [hpoint] at hnone
          have hnone' : extractValue (assignmentValue v.1 (embed v.2)) = none := by
            simpa [i, v, inputVertex] using hnone
          have hextract : extractValue (assignmentValue v.1 (embed v.2)) =
              if bitsOf (assignmentValue v.1 (embed v.2)) tag then none else P.extract (C v) := by
            exact hextract_of_color _ (C v) hcolor
          rw [hextract] at hnone'
          rw [htag] at hnone'
          have hnothead : v ≠ actualHead := hnothead_input (by simpa [i] using hdirect)
          have hnothead' : v ≠ actualHead := by simpa [v] using hnothead
          have hvindex : v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m) := by
            apply Prod.ext
            · rfl
            · simpa [v, i, inputVertex, deBruijnVertexOfIndex] using
                inputBits_index (t := t) (m := m) (by omega)
          rw [← hvindex]
          simpa [hnothead'] using hnone'
        · let v : DeBruijnVertex k l := deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
          have hmextra : 2 ^ t - 1 ≤ m := by
            have hge : 2 ^ t ≤ m + 1 := Nat.le_of_not_gt (a := m + 1) (b := 2 ^ t) hdirect
            omega
          have hvextra : extraInputVertex v := ⟨m, hmextra, hmbound, rfl⟩
          have hguard := (hlocal v).2.2
          have hnothead := hextra_not_head hvextra
          have hbad : constraintBool (P.extract (C v) = none) = false := by
            simpa [hvextra, hnothead] using hguard
          have hnone := (constraintBool_eq_false_iff _).mp hbad
          simpa [v] using hnone
      exact ⟨C, hSatC, hInputC, hBlankC⟩
  refine ⟨fun m t => Classical.choose (fixed m t), ?_⟩
  intro m t K y hmt hK
  exact Classical.choose_spec (fixed m t) K y hK

/-- **Theorem 6.4 (Universality of the Multivariate Algebraic CSP)**, corrected per erratum E7
(see the section docstring above `UniAlgCSP.ConsistentWithInput'`).

For every machine `M` there is a setting of Definition 6.3's parameters, one per dimension
`m + 1` and size parameter `t`, such that for `m + 1 < t` the bounded-halting problem for `M`
reduces **by the identity mapping on `(y, t)`**: for `K < 2^t`, `M` halts on `y` within `2^t`
steps iff there are assignment polynomials `A = {A_i}`, each of total degree at most
`(m + 1)·2^h`, satisfying the constraint polynomials and consistent with `y`.

Proved by composing Theorem 4.4 for concrete machines with the direct
`exists_multiAlgCSP_of_coloring` construction above. -/
theorem theorem6_4 {Q : Type} (Mach : BHMachine Q) [Fintype Q] :
    ∃ R : (m t : ℕ) → MultiAlgCSP (m + 1) t,
      ∀ (m t K : ℕ) (y : Fin K → Bool), m + 1 < t → ∀ hK : K < 2 ^ t,
        Mach.Accepts K y t ↔ (R m t).Accepts' K hK.le y := by
  obtain ⟨R, hR⟩ := exists_multiAlgCSP_of_coloring (l47Coloring Mach)
  refine ⟨R, fun m t K y hm hK => ?_⟩
  refine ((accepts_iff_l47Accepts Mach t K y hK).trans ?_).trans (hR m t K y hm hK)
  exact l47Accepts_iff_accepts' Mach t K y

end

end
end PCP.BGHSV05
