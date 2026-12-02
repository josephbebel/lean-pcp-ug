import PCP.DFKRS.Foundations
import PCP.DFKRS.Extensions.PowerSubstitution
import PCP.DFKRS.Extensions.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Linearization extension (Proposition 4.20)

The extension `paperLinearizationExtension` of DFKRS Proposition 4.20
introduces a variable for every monomial of degree at most the input lower
degree `s(F)`. Its dimension is `binom(s(F) + d(F), d(F))`, and both output
degree parameters are `1`. The variant `linearizationExtension`, with
`linGluing` and `linEncode`, instead uses monomials through the input upper
degree `r(F)`, giving dimension `binom(r(F) + d(F), d(F))`.

The linearization is the final step of the CR LDF-reader chain: it turns an
LDF-reader on a domain of small lower-degree `s` (polylog) into one on a
domain of *degree 1* (where the polynomials are literal linear forms). This
matches the paper's Section 4.7 where after the K composition rounds the
final reader is on a domain of linear LDFs.

This file formalizes the monomial gluing, coefficient encoding, linear
restriction, and the Definition 4.17 extension object
`paperLinearizationExtension`.
-/

namespace PCP.DFKRS
section
namespace Extensions

open scoped BigOperators

noncomputable section

/-! ### Linearization parameter map

`linDim s d` counts the monomials through degree `s` in `d` variables.
The paper's extension uses `s = D.lowerDeg` and output degrees `1, 1`;
the upper-degree variant uses `s = D.upperDeg` and output degrees `1, 1`.
`linUpperDeg` below separately records the unchanged upper-degree parameter. -/

/-- The new dimension after linearization: number of monomials of degree
≤ `s` in `d` variables, which is `binom(s + d, d)`. -/
def linDim (s d : ℕ) : ℕ := Nat.choose (s + d) d

/-- The new lower-degree after linearization: `1`. -/
def linLowerDeg : ℕ := 1

/-- The new upper-degree after linearization: unchanged. -/
def linUpperDeg (r : ℕ) : ℕ := r

/-! ### Basic identities for the parameter map -/

/-- `linDim` is always strictly positive (at least one monomial of degree ≤ s). -/
theorem linDim_pos (s d : ℕ) : 0 < linDim s d :=
  Nat.choose_pos (Nat.le_add_left d s)

/-- For `s = 0`, the only monomial is the constant — so `linDim 0 d = 1`. -/
@[simp] theorem linDim_zero_lowerDeg (d : ℕ) : linDim 0 d = 1 := by
  unfold linDim
  simp

/-- For `d = 0`, the only monomial is the empty product — so `linDim s 0 = 1`. -/
@[simp] theorem linDim_zero_dim (s : ℕ) : linDim s 0 = 1 := by
  unfold linDim
  simp

/-- If degree-one monomials are included, the linearization dimension contains
at least the constant monomial and the `d` coordinate monomials. -/
theorem linDim_ge_dim_succ_of_one_le {s d : ℕ} (hs : 1 ≤ s) :
    d + 1 ≤ linDim s d := by
  unfold linDim
  calc
    d + 1 = Nat.choose (d + 1) 1 := by
      rw [Nat.choose_one_right]
    _ = Nat.choose (d + 1) d := by
      rw [show d + 1 = 1 + d by omega]
      exact Nat.choose_symm_add
    _ ≤ Nat.choose (s + d) d := by
      exact Nat.choose_le_choose d (by omega)

/-- A convenient `3 ≤` form of `linDim_ge_dim_succ_of_one_le`, matching the
positive-arity SubSp reader's ambient-dimension requirement. -/
theorem linDim_ge_three_of_one_le_of_two_le_dim {s d : ℕ}
    (hs : 1 ≤ s) (hd : 2 ≤ d) :
    3 ≤ linDim s d := by
  have hdim := linDim_ge_dim_succ_of_one_le (s := s) (d := d) hs
  omega

/-- Monotonicity of the Proposition 4.20 binomial dimension in the
lower-degree parameter, with the active dimension fixed. -/
theorem linDim_mono_lower {s₁ s₂ d : ℕ} (hs : s₁ ≤ s₂) :
    linDim s₁ d ≤ linDim s₂ d := by
  unfold linDim
  exact Nat.choose_le_choose d (by omega)

/-- Crude polynomial upper bound for the Proposition 4.20 binomial dimension:
`binom(s+d,d) ≤ (s+d)^d`.  This is the finite form of the paper's use of a
constant active dimension in the final §4.7 stopping estimate. -/
theorem linDim_le_pow_add (s d : ℕ) :
    linDim s d ≤ (s + d) ^ d := by
  unfold linDim
  exact Nat.choose_le_pow (s + d) d

/-- If the polynomial envelope `(s+d)^d` is at most `B`, then so is Proposition 4.20's
binomial dimension. -/
theorem linDim_le_of_add_pow_le {s d B : ℕ}
    (h : (s + d) ^ d ≤ B) :
    linDim s d ≤ B :=
  (linDim_le_pow_add s d).trans h

/-- A version of `linDim_le_pow_add` for a bound `s + d ≤ B`: then
`linDim s d ≤ B ^ d`. -/
theorem linDim_le_pow_of_add_le {s d B : ℕ}
    (hB : s + d ≤ B) :
    linDim s d ≤ B ^ d := by
  exact (linDim_le_pow_add s d).trans (Nat.pow_le_pow_left hB d)

@[simp] theorem linLowerDeg_eq : linLowerDeg = 1 := rfl

@[simp] theorem linUpperDeg_eq (r : ℕ) : linUpperDeg r = r := rfl

/-! ### Linearization restriction property (Proposition 4.20)

The linearized extension `G` has upper-degree `1` (linear LDFs). The gluing
`φ x = (m₁(x), …, m_t(x))` sends each auxiliary variable to the value of a
monomial of `F` of degree `≤ s(F) ≤ r(F)`. Composing a feasible (i.e. *linear*)
LDF `g` on `G` with this gluing yields a feasible LDF on `F` of degree
`≤ D = max monomial degree`. This is the restriction property `r(F) ← 1·D`. -/

/-- **Linearization restriction property** (Proposition 4.20). A *linear* LDF `g`
on the linearized extension `G` (upper-degree `1`) restricts, via a gluing `ψ`
whose coordinates are monomials of degree `≤ D`, to an LDF on `F` of degree `≤ D`.
The restriction is the composition `g ∘ φ`. -/
noncomputable def linearizationRestrict {F : Type*} [Field F] {d t D : ℕ}
    (g : LDF F t 1) (ψ : Fin t → MvPolynomial (Fin d) F)
    (hψ : ∀ i, (ψ i).totalDegree ≤ D) : LDF F d D :=
  (g.comp ψ hψ).ofLE (le_of_eq (Nat.one_mul D))

/-- The linearization restriction is `g ∘ φ`. -/
theorem linearizationRestrict_eval {F : Type*} [Field F] {d t D : ℕ}
    (g : LDF F t 1) (ψ : Fin t → MvPolynomial (Fin d) F)
    (hψ : ∀ i, (ψ i).totalDegree ≤ D) (x : Fin d → F) :
    (linearizationRestrict g ψ hψ).eval x =
    g.eval (fun i => MvPolynomial.eval x (ψ i)) := by
  unfold linearizationRestrict
  rw [LDF.ofLE_eval]
  exact LDF.comp_eval _ _ _ x

/-! ### Linearization output data -/

variable {F : Type*}

/-- The output of applying linearization to an input domain, with parameter
promises. -/
structure LinearizationOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    (D_in : Domain F) where
  /-- The new domain. -/
  D_out : Domain F
  /-- New dimension: `dim(D_out) ≤ binom(s + d, d)`. -/
  dim_le : D_out.dim ≤ linDim D_in.lowerDeg D_in.dim
  /-- New lower-degree: `≤ 1` (linear). -/
  lower_deg_le : D_out.lowerDeg ≤ linLowerDeg
  /-- New upper-degree: unchanged. -/
  upper_deg_le : D_out.upperDeg ≤ linUpperDeg D_in.upperDeg

variable [CommSemiring F] [DecidableEq F]

/-! ### A linearization extension (Definition 4.17 instance)

We construct a `Domain.Extension` realizing linearization: the gluing
enumerates all monomials of degree `≤ s`, and the encoding sends a degree-`s` LDF to
the linear LDF of its coefficients. Feeding this to `Domain.Extension.preserves_soundness`
gives Proposition 4.18 for linearization with no further hypotheses. -/

open scoped Classical in
/-- The finite set of monomials (exponent vectors) of total degree `≤ s` in `d`
variables. -/
def monomialFinset (d s : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := Fin d) s).toFinset

theorem mem_monomialFinset {d s : ℕ} {m : Fin d →₀ ℕ} :
    m ∈ monomialFinset d s ↔ Finsupp.degree m ≤ s := by
  unfold monomialFinset
  rw [Set.Finite.mem_toFinset]; rfl

/-- For finite index types, `Finsupp.degree` is the ordinary full sum of the
exponents. -/
theorem finsuppDegree_eq_univ_sum {d : ℕ} (m : Fin d →₀ ℕ) :
    Finsupp.degree m = ∑ i : Fin d, m i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (by intro x _; simp) (by
    intro x _ hx
    exact Finsupp.notMem_support_iff.mp hx)

/-- Bounded-degree exponent vectors are the same as exact-degree exponent
vectors after adding one slack coordinate.  This is the concrete stars-and-bars
identification behind Proposition 4.20's dimension `binom(s + d, d)`. -/
noncomputable def boundedDegreeFinsuppEquivNatSum (d s : ℕ) :
    {m : Fin d →₀ ℕ // Finsupp.degree m ≤ s} ≃
      {P : Fin (d + 1) → ℕ // ∑ i, P i = s} where
  toFun m :=
    ⟨Fin.cases (s - Finsupp.degree m.1) (fun i : Fin d => m.1 i), by
      rw [Fin.sum_univ_succ]
      simp
      rw [← finsuppDegree_eq_univ_sum m.1]
      exact Nat.sub_add_cancel m.2⟩
  invFun P :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin d => P.1 i.succ), by
      have hdegree :
          Finsupp.degree (Finsupp.equivFunOnFinite.symm
              (fun i : Fin d => P.1 i.succ)) =
            ∑ i : Fin d, P.1 i.succ := by
        simp [finsuppDegree_eq_univ_sum]
      rw [hdegree]
      have hsum := P.2
      rw [Fin.sum_univ_succ] at hsum
      omega⟩
  left_inv m := by
    ext i
    simp
  right_inv P := by
    ext j
    refine Fin.cases ?_ ?_ j
    · have hdegree :
          Finsupp.degree (Finsupp.equivFunOnFinite.symm
              (fun i : Fin d => P.1 i.succ)) =
            ∑ i : Fin d, P.1 i.succ := by
        simp [finsuppDegree_eq_univ_sum]
      have hsum := P.2
      rw [Fin.sum_univ_succ] at hsum
      simp [hdegree]
      omega
    · intro i
      simp

/-- The monomial-coordinate count used by the paper linearization extension is
the binomial dimension from Proposition 4.20. -/
theorem monomialFinset_card_eq_linDim (d s : ℕ) :
    (monomialFinset d s).card = linDim s d := by
  classical
  let : Fintype {P : Fin (d + 1) → ℕ // ∑ i, P i = s} :=
    Fintype.ofEquiv (Sym (Fin (d + 1)) s)
      (Sym.equivNatSumOfFintype (Fin (d + 1)) s)
  let : Fintype {m : Fin d →₀ ℕ // Finsupp.degree m ≤ s} :=
    Fintype.ofEquiv {P : Fin (d + 1) → ℕ // ∑ i, P i = s}
      (boundedDegreeFinsuppEquivNatSum d s).symm
  let emem :
      {m : Fin d →₀ ℕ // m ∈ monomialFinset d s} ≃
        {m : Fin d →₀ ℕ // Finsupp.degree m ≤ s} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro m
      exact mem_monomialFinset)
  calc
    (monomialFinset d s).card
        = Fintype.card {m : Fin d →₀ ℕ // m ∈ monomialFinset d s} := by
          rw [Fintype.card_coe]
    _ = Fintype.card {m : Fin d →₀ ℕ // Finsupp.degree m ≤ s} := by
          exact Fintype.card_congr emem
    _ = Fintype.card {P : Fin (d + 1) → ℕ // ∑ i, P i = s} := by
          exact Fintype.card_congr (boundedDegreeFinsuppEquivNatSum d s)
    _ = Fintype.card (Sym (Fin (d + 1)) s) := by
          exact (Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (d + 1)) s)).symm
    _ = Nat.choose (s + d) d := by
          rw [Sym.card_sym_eq_choose]
          simp only [Fintype.card_fin]
          rw [show d + 1 + s - 1 = s + d by omega]
          exact Nat.choose_symm_add

/-- The support of a degree-`s` LDF lies in the degree-`≤ s` monomial set. -/
theorem support_subset_monomialFinset {F : Type*} [CommSemiring F] {d s : ℕ}
    (f : LDF F d s) : f.poly.support ⊆ monomialFinset d s := by
  intro m hm
  rw [mem_monomialFinset, Finsupp.degree_apply]
  calc ∑ i ∈ m.support, m i = m.sum (fun _ e => e) := rfl
    _ ≤ f.poly.totalDegree := MvPolynomial.le_totalDegree hm
    _ ≤ s := f.total_degree_le

/-- The monomial-value gluing for a domain `D` of upper-degree `s = D.upperDeg`:
the `i`-th coordinate is the value at `x` of the `i`-th monomial of degree `≤ s`. -/
noncomputable def linGluing (D : Domain F) :
    (Fin D.dim → F) → (Fin (monomialFinset D.dim D.upperDeg).card → F) :=
  fun x i => MvPolynomial.eval x
    (MvPolynomial.monomial (((monomialFinset D.dim D.upperDeg).equivFin.symm i).val) (1 : F))

theorem linGluing_apply (D : Domain F) (x : Fin D.dim → F)
    (i : Fin (monomialFinset D.dim D.upperDeg).card) :
    linGluing D x i = MvPolynomial.eval x
      (MvPolynomial.monomial (((monomialFinset D.dim D.upperDeg).equivFin.symm i).val) (1 : F)) :=
  rfl

/-- The linearization encoding: a degree-`s` LDF maps to the *linear* LDF whose
`i`-th coefficient is the coefficient of the `i`-th monomial in `f`. -/
noncomputable def linEncode [Nontrivial F] (D : Domain F)
    (f : LDF F D.dim D.upperDeg) :
    LDF F (monomialFinset D.dim D.upperDeg).card 1 :=
  ⟨MvPolynomial.linearComb
      (fun i => (f.poly).coeff ((((monomialFinset D.dim D.upperDeg).equivFin.symm i).val))),
   MvPolynomial.linearComb_totalDegree_le _⟩

theorem linEncode_poly [Nontrivial F] (D : Domain F) (f : LDF F D.dim D.upperDeg) :
    (linEncode D f).poly =
    MvPolynomial.linearComb
      (fun i => (f.poly).coeff ((((monomialFinset D.dim D.upperDeg).equivFin.symm i).val))) :=
  rfl

/-- The encoding identity `g ∘ φ = f`: the linear encoding evaluated through the
monomial-value gluing recovers `f`. -/
theorem linEncode_eval [Nontrivial F] (D : Domain F) (f : LDF F D.dim D.upperDeg)
    (x : Fin D.dim → F) :
    (linEncode D f).eval (linGluing D x) = f.eval x := by
  classical
  rw [LDF.eval, linEncode_poly, MvPolynomial.linearComb_eval, LDF.eval]
  -- goal: ∑ i, linGluing D x i * coeff (e i).val f.poly = eval x f.poly
  simp only [linGluing_apply]
  -- reindex Fin t → monomialFinset
  rw [show (∑ i, MvPolynomial.eval x
          (MvPolynomial.monomial (((monomialFinset D.dim D.upperDeg).equivFin.symm i).val) (1 : F)) *
          (f.poly).coeff ((((monomialFinset D.dim D.upperDeg).equivFin.symm i).val)))
        = ∑ m ∈ monomialFinset D.dim D.upperDeg,
            MvPolynomial.eval x (MvPolynomial.monomial m (1 : F)) *
              (f.poly).coeff (m) from ?_]
  · -- drop zero coefficients down to f.support, then recognise eval_eq
    rw [← Finset.sum_subset (support_subset_monomialFinset f) ?_]
    · rw [MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [MvPolynomial.eval_monomial, one_mul, mul_comm]
      rfl
    · intro m _ hm
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  · rw [← Finset.sum_coe_sort (monomialFinset D.dim D.upperDeg)
          (fun m => MvPolynomial.eval x (MvPolynomial.monomial m (1 : F)) *
            (f.poly).coeff (m))]
    exact Equiv.sum_comp (monomialFinset D.dim D.upperDeg).equivFin.symm
      (fun m : ↥(monomialFinset D.dim D.upperDeg) =>
        MvPolynomial.eval x (MvPolynomial.monomial m.val (1 : F)) *
          (f.poly).coeff (m.val))

/-- The monomial-value gluing is injective when `1 ≤ s = D.upperDeg`: the degree-1
monomials `X_j` are among the enumerated monomials, and `φ(x)` at the index of `X_j`
recovers `x_j`. -/
theorem linGluing_injective (D : Domain F) (hs : 1 ≤ D.upperDeg) :
    Function.Injective (linGluing D) := by
  classical
  intro x x' hxx'
  funext j
  have hmem : (Finsupp.single j 1) ∈ monomialFinset D.dim D.upperDeg := by
    rw [mem_monomialFinset, Finsupp.degree_single]; exact hs
  set ij := (monomialFinset D.dim D.upperDeg).equivFin ⟨Finsupp.single j 1, hmem⟩ with hij
  have hval : (((monomialFinset D.dim D.upperDeg).equivFin.symm) ij).val = Finsupp.single j 1 := by
    rw [hij, Equiv.symm_apply_apply]
  have key : ∀ y : Fin D.dim → F, linGluing D y ij = y j := by
    intro y
    rw [linGluing_apply, hval, MvPolynomial.eval_monomial,
        Finsupp.prod_single_index (by simp), pow_one, one_mul]
  calc x j = linGluing D x ij := (key x).symm
    _ = linGluing D x' ij := congrFun hxx' ij
    _ = x' j := key x'

/-- **Linearization extension** (Definition 4.17 instance). Given a domain `D`
with `1 ≤ D.upperDeg`, the monomial-value gluing and the coefficient encoding form a
`Domain.Extension`: `dom_out` is linear (upper-degree `1`) of dimension
`|monomials of degree ≤ s|`, and the encoding satisfies `g ∘ φ = f`. -/
noncomputable def linearizationExtension [Nontrivial F] (D : Domain F) (hs : 1 ≤ D.upperDeg) :
    Domain.Extension F where
  dom_in := D
  dom_out :=
    { dim := (monomialFinset D.dim D.upperDeg).card
      lowerDeg := 1
      upperDeg := 1
      param := D.param.image (linGluing D)
      lower_le_upper := le_refl 1
      param_nonempty := D.param_nonempty.image _ }
  gluing := linGluing D
  param_image := rfl
  gluing_injOn := (linGluing_injective D hs).injOn
  encode := linEncode D
  encode_spec := fun f _ _ => linEncode_eval D f _

/-- **Linearization preserves soundness, unconditionally** (Proposition 4.18 + 4.20).
The pullback of a `(ρ, ε)`-sound reader along the linearization extension is
`(ρ, ε)`-sound on the linearized (degree-1) domain. -/
theorem linearization_preserves_soundness [Nontrivial F] (D : Domain F)
    (hs : 1 ≤ D.upperDeg) {Rand : Type*} [Fintype Rand]
    (reader_in : D.LDFReader Rand) (ρ ε : ℝ)
    (h_in : D.Reader_isSound reader_in ρ ε) :
    (linearizationExtension D hs).dom_out.Reader_isSound
      ((linearizationExtension D hs).readerPullback reader_in) ρ ε :=
  (linearizationExtension D hs).preserves_soundness reader_in ρ ε h_in

/-! ### Lower-degree linearization data (Proposition 4.20 as stated)

Proposition 4.20 counts monomials of degree at most the *lower* degree `s(F)`.
The `Domain.Extension` above is stronger, as the pullback reader
requires: it encodes every feasible upper-degree polynomial. The following concrete
lemmas record the paper's two algebraic properties at the lower-degree
dimension `binom(s(F) + d(F), d(F))`: good lower-degree assignments linearly
extend, and every linear feasible assignment on the extension restricts to a
feasible assignment on the original domain. -/

/-- The paper linearization gluing using monomials of degree `≤ s(F)`. -/
noncomputable def linLowerGluing (D : Domain F) :
    (Fin D.dim → F) → (Fin (monomialFinset D.dim D.lowerDeg).card → F) :=
  fun x i => MvPolynomial.eval x
    (MvPolynomial.monomial (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F))

theorem linLowerGluing_apply (D : Domain F) (x : Fin D.dim → F)
    (i : Fin (monomialFinset D.dim D.lowerDeg).card) :
    linLowerGluing D x i = MvPolynomial.eval x
      (MvPolynomial.monomial (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F)) :=
  rfl

/-- The lower-degree coefficient encoding used by Proposition 4.20. -/
noncomputable def linLowerEncode [Nontrivial F] (D : Domain F)
    (f : LDF F D.dim D.lowerDeg) :
    LDF F (monomialFinset D.dim D.lowerDeg).card 1 :=
  ⟨MvPolynomial.linearComb
      (fun i => (f.poly).coeff ((((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val))),
   MvPolynomial.linearComb_totalDegree_le _⟩

theorem linLowerEncode_poly [Nontrivial F] (D : Domain F)
    (f : LDF F D.dim D.lowerDeg) :
    (linLowerEncode D f).poly =
    MvPolynomial.linearComb
      (fun i => (f.poly).coeff ((((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val))) :=
  rfl

/-- Proposition 4.20 extension property at the paper's lower-degree dimension. -/
theorem linLowerEncode_eval [Nontrivial F] (D : Domain F)
    (f : LDF F D.dim D.lowerDeg) (x : Fin D.dim → F) :
    (linLowerEncode D f).eval (linLowerGluing D x) = f.eval x := by
  classical
  rw [LDF.eval, linLowerEncode_poly, MvPolynomial.linearComb_eval, LDF.eval]
  simp only [linLowerGluing_apply]
  rw [show (∑ i, MvPolynomial.eval x
          (MvPolynomial.monomial (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F)) *
          (f.poly).coeff ((((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val)))
        = ∑ m ∈ monomialFinset D.dim D.lowerDeg,
            MvPolynomial.eval x (MvPolynomial.monomial m (1 : F)) *
              (f.poly).coeff (m) from ?_]
  · rw [← Finset.sum_subset (support_subset_monomialFinset f) ?_]
    · rw [MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [MvPolynomial.eval_monomial, one_mul, mul_comm]
      rfl
    · intro m _ hm
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  · rw [← Finset.sum_coe_sort (monomialFinset D.dim D.lowerDeg)
          (fun m => MvPolynomial.eval x (MvPolynomial.monomial m (1 : F)) *
            (f.poly).coeff (m))]
    exact Equiv.sum_comp (monomialFinset D.dim D.lowerDeg).equivFin.symm
      (fun m : ↥(monomialFinset D.dim D.lowerDeg) =>
        MvPolynomial.eval x (MvPolynomial.monomial m.val (1 : F)) *
          (f.poly).coeff (m.val))

/-- The lower-degree monomial gluing is injective once degree-one monomials are
available. This is the injectivity part of Definition 4.17 for the
paper-dimension linearization. -/
theorem linLowerGluing_injective (D : Domain F) (hs : 1 ≤ D.lowerDeg) :
    Function.Injective (linLowerGluing D) := by
  classical
  intro x x' hxx'
  funext j
  have hmem : (Finsupp.single j 1) ∈ monomialFinset D.dim D.lowerDeg := by
    rw [mem_monomialFinset, Finsupp.degree_single]
    exact hs
  set ij := (monomialFinset D.dim D.lowerDeg).equivFin ⟨Finsupp.single j 1, hmem⟩ with hij
  have hval : (((monomialFinset D.dim D.lowerDeg).equivFin.symm) ij).val = Finsupp.single j 1 := by
    rw [hij, Equiv.symm_apply_apply]
  have key : ∀ y : Fin D.dim → F, linLowerGluing D y ij = y j := by
    intro y
    rw [linLowerGluing_apply, hval, MvPolynomial.eval_monomial,
        Finsupp.prod_single_index (by simp), pow_one, one_mul]
  calc x j = linLowerGluing D x ij := (key x).symm
    _ = linLowerGluing D x' ij := congrFun hxx' ij
    _ = x' j := key x'

/-- The coordinate polynomials of the lower-degree monomial gluing have total
degree at most `s(F)`. -/
theorem linLowerGluingPoly_totalDegree_le (D : Domain F)
    (i : Fin (monomialFinset D.dim D.lowerDeg).card) :
    (MvPolynomial.monomial
        (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F)).totalDegree
      ≤ D.lowerDeg := by
  have hmem :
      (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) ∈
        monomialFinset D.dim D.lowerDeg :=
    (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).property)
  rw [mem_monomialFinset] at hmem
  exact (MvPolynomial.totalDegree_monomial_le
    (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F)).trans hmem

/-- A linear assignment on the paper linearized domain restricts to a feasible
assignment on the original domain. -/
noncomputable def linLowerRestrict {F : Type*} [Field F] [DecidableEq F] (D : Domain F)
    (g : LDF F (monomialFinset D.dim D.lowerDeg).card 1) :
    LDF F D.dim D.upperDeg :=
  (linearizationRestrict g
      (fun i => MvPolynomial.monomial
        (((monomialFinset D.dim D.lowerDeg).equivFin.symm i).val) (1 : F))
      (linLowerGluingPoly_totalDegree_le D)).ofLE D.lower_le_upper

/-- Proposition 4.20 restriction property at the paper's lower-degree
dimension. -/
theorem linLowerRestrict_eval {F : Type*} [Field F] [DecidableEq F] (D : Domain F)
    (g : LDF F (monomialFinset D.dim D.lowerDeg).card 1) (x : Fin D.dim → F) :
    (linLowerRestrict D g).eval x = g.eval (linLowerGluing D x) := by
  unfold linLowerRestrict
  rw [LDF.ofLE_eval, linearizationRestrict_eval]
  rfl

/-- Proposition 4.20, extension side: every lower-degree assignment has a
linear extension over the lower-degree monomial coordinates. -/
theorem paperLinearization_extension_property [Nontrivial F] (D : Domain F)
    (f : LDF F D.dim D.lowerDeg) :
    ∃ g : LDF F (monomialFinset D.dim D.lowerDeg).card 1,
      ∀ x : Fin D.dim → F, g.eval (linLowerGluing D x) = f.eval x :=
  ⟨linLowerEncode D f, linLowerEncode_eval D f⟩

/-- Proposition 4.20, restriction side: every linear feasible assignment on the
paper linearized domain restricts to a feasible assignment on the input domain. -/
theorem paperLinearization_restriction_property {F : Type*} [Field F] [DecidableEq F]
    (D : Domain F) (g : LDF F (monomialFinset D.dim D.lowerDeg).card 1) :
    ∃ f : LDF F D.dim D.upperDeg,
      ∀ x : Fin D.dim → F, f.eval x = g.eval (linLowerGluing D x) :=
  ⟨linLowerRestrict D g, linLowerRestrict_eval D g⟩

/-- **Proposition 4.20, the extension object.** If degree-one
monomials are present (`1 ≤ s(F)`), the lower-degree monomial gluing,
coefficient encoding, and linear restriction form a Definition 4.17 extension
in the paper's asymmetric sense. The output domain has `s(G)=r(G)=1` and
dimension equal to the number of monomials of degree at most `s(F)`. -/
noncomputable def paperLinearizationExtension {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hs : 1 ≤ D.lowerDeg) : Domain.PaperExtension F where
  dom_in := D
  dom_out :=
    { dim := (monomialFinset D.dim D.lowerDeg).card
      lowerDeg := 1
      upperDeg := 1
      param := Finset.univ
      lower_le_upper := le_refl 1
      param_nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩ }
  gluing := linLowerGluing D
  gluing_mem := fun {x} _ => Finset.mem_univ _
  gluing_injOn := (linLowerGluing_injective D hs).injOn
  encodeGood := linLowerEncode D
  encodeGood_spec := fun f {x} _ => linLowerEncode_eval D f x
  restrictFeasible := linLowerRestrict D
  restrictFeasible_spec := by
    intro g x _
    exact linLowerRestrict_eval D g x

/-- The paper linearization extension produces a full linear output domain.
After the last §4.6 extension and subsequent composition, this is the domain
whose active reads are replaced by coefficient variables. -/
@[simp] theorem paperLinearizationExtension_dom_out_param {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hs : 1 ≤ D.lowerDeg) :
    (paperLinearizationExtension D hs).dom_out.param = Finset.univ := rfl

/-- The paper linearization output domain has exactly the binomial dimension
claimed in Proposition 4.20. -/
@[simp] theorem paperLinearizationExtension_dom_out_dim {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hs : 1 ≤ D.lowerDeg) :
    (paperLinearizationExtension D hs).dom_out.dim =
      linDim D.lowerDeg D.dim := by
  change (monomialFinset D.dim D.lowerDeg).card = linDim D.lowerDeg D.dim
  exact monomialFinset_card_eq_linDim D.dim D.lowerDeg

/-- Proposition 4.20 creates enough monomial coordinates for the positive-arity
SubSp reader once the source domain contains degree-one monomials and has at
least two ambient coordinates. -/
theorem paperLinearizationExtension_dom_out_dim_ge_three {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hs : 1 ≤ D.lowerDeg) (hd : 2 ≤ D.dim) :
    3 ≤ (paperLinearizationExtension D hs).dom_out.dim := by
  rw [paperLinearizationExtension_dom_out_dim]
  exact linDim_ge_three_of_one_le_of_two_le_dim hs hd

/-- **Section 4.4 composite extension step.** The paper's
power-substitution extension followed by the paper's linearization
extension. It is the active-domain extension used at a CR stage when a
power round is immediately linearized: the input domain is glued first by
`x ↦ (x_i^{b^l})`, then by the lower-degree monomial-value map on the
power-substituted domain.

The hypotheses are the extension requirements of the two steps:

* `D.lowerDeg + 1 ≤ b^t`, so lower-degree input polynomials have base-`b`
  digit encodings after power-substitution;
* `D.dim * t * (b - 1) ≤ D.upperDeg / b^(t-1)`, so the power-substituted
  domain has a valid lower/upper degree gap;
* `1 ≤ D.dim * t * (b - 1)`, so the following linearization gluing contains
  the degree-one monomials and is injective on the glued parameter set.
-/
noncomputable def paperPowerThenLinearizationExtension {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    Domain.PaperExtension F :=
  let Epow := paperPowerSubstitutionExtension D b t hb ht_pos ht_digits hgap
  let Elin := paperLinearizationExtension Epow.dom_out hlin
  { dom_in := D
    dom_out := Elin.dom_out
    gluing := fun x => Elin.gluing (Epow.gluing x)
    gluing_mem := fun {x} hx => Elin.gluing_mem (Epow.gluing_mem hx)
    gluing_injOn := by
      intro x hx y hy hxy
      apply Epow.gluing_injOn hx hy
      apply Elin.gluing_injOn
      · exact Epow.gluing_mem hx
      · exact Epow.gluing_mem hy
      · exact hxy
    encodeGood := fun f => Elin.encodeGood (Epow.encodeGood f)
    encodeGood_spec := by
      intro f x hx
      calc
        (Elin.encodeGood (Epow.encodeGood f)).eval (Elin.gluing (Epow.gluing x))
            = (Epow.encodeGood f).eval (Epow.gluing x) := by
          exact Elin.encodeGood_spec (Epow.encodeGood f) (Epow.gluing_mem hx)
        _ = f.eval x := Epow.encodeGood_spec f hx
    restrictFeasible := fun g => Epow.restrictFeasible (Elin.restrictFeasible g)
    restrictFeasible_spec := by
      intro g x hx
      calc
        (Epow.restrictFeasible (Elin.restrictFeasible g)).eval x
            = (Elin.restrictFeasible g).eval (Epow.gluing x) := by
          exact Epow.restrictFeasible_spec (Elin.restrictFeasible g) hx
        _ = g.eval (Elin.gluing (Epow.gluing x)) := by
          exact Elin.restrictFeasible_spec g (Epow.gluing_mem hx) }

/-- The composed power-substitution-then-linearization paper extension also
has a full output parameter set. -/
@[simp] theorem paperPowerThenLinearizationExtension_dom_out_param {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    (paperPowerThenLinearizationExtension D b t hb ht_pos ht_digits hgap hlin).dom_out.param =
      Finset.univ := rfl

end

end Extensions
end
end PCP.DFKRS
