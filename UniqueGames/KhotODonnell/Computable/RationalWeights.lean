import UniqueGames.KhotODonnell.Construction.NegProbOp

/-!
# The Khot–O'Donnell edge masses, rationally

`UniqueGames.KhotODonnell.koGraph` is `noncomputable`, and one of the reasons is arithmetic rather
than choice: `Blowup.koMult P eta p = ⌊P.op.w p * 2 ^ koL P eta⌋₊` reads the real-valued weights of
a `NegProbOp`, and those weights come from `koKernel eps`, a mixture with coefficient
`koP eps = 1/3 - 2·eps/3` of two correlated-pair kernels, one of them at `ρ = -1/2`.  Reals do not
evaluate, so nothing defined from `koMult` can.

Every one of those weights is nevertheless a rational function of the instance's integer data
and of `eps`.  This file makes that explicit: it mirrors the chain of definitions

    koKernel  ⇝  koOperator  ⇝  killDiag  ⇝  koMult

in `ℚ`, and proves at each step that the `ℚ`-valued definition casts to the `ℝ`-valued one.  The
result is `koMultQ`, a computable natural number, together with `koMultQ_eq_koMult`, which says it
is the number `Blowup.koMult` computes from the real weights.

## Contents

| rational | real | agreement |
|---|---|---|
| `coordKernelQ`, `corrTransQ`, `corrKernelQ` | `coordKernel`, `corrTrans`, `corrKernel` | `*_cast` |
| `koPQ`, `koKernelQ` | `koP`, `koKernel` | `koPQ_cast`, `koKernelQ_cast` |
| `koWeightQ` | `(koOperator eps G _ _).w` | `koWeightQ_cast` |
| `koDiagMassQ` | `(koOperator eps G _ _).diagMass` | `koDiagMassQ_cast` |
| `koKilledWeightQ` | `((koOperator eps G _ _).killDiag h).w` | `koKilledWeightQ_cast` |
| `koLQ` | `Blowup.koL` | `koLQ_eq` |
| `koMultQ` | `Blowup.koMult` | `koMultQ_eq_koMult` |

together with rational forms of the facts used about the real weights: `koKernelQ_nonneg`,
`sum_sum_koKernelQ`, `koWeightQ_nonneg`, `sum_sum_koWeightQ`, and the side condition
`koDiagMassQ_lt_one_iff` / `koDiagMassQ_dupOuter_lt_one`.

## Scope

`koMultQ_eq_koMult` is stated for an arbitrary `BundledNegProbOp` whose weights are those of the
diagonal-free Khot–O'Donnell operator, read through an indexing of its vertices, with the rounding
scale supplied as a natural number.  It is then specialized three ways:

* `koMultQ_eq_koMult_ratEta` — the rounding scale computed from a rational unweighting error,
  so that the whole computation is rational;
* `koMultQ_eq_koMult_koBundled` — at `UniqueGames.KhotODonnell.koBundled`, the operator the
  explicit reduction builds;
* `koMultQ_eq_koMult_koMainBundled` — at `koMainBundled`, i.e. at the non-degenerate case of
  `koNegProbOpDef`.

It is not specialized to the operator of `koGraph`, which goes through
`UniqueGames.KhotODonnell.koNegProbOp`, defined by `Exists.choose` applied to
`exists_bundledNegProbOp_weighted_diagFree_approx_size`.  `Exists.choose` gives no definitional
equation, and its specification (zero diagonal, the size and cut bounds) does not include the
rational weight formula.  The explicit construction uses `koNegProbOpDef` in place of
`koNegProbOp`; the module `UniqueGames.KhotODonnell.Computable.Graph` builds the graph that way.

## Computability

The `ℚ`-side definitions here are computable; the `#guard`s at the end of the file evaluate them.

Two adjustments make this possible.

* `UniqueGames.KhotODonnell.permCube`, `UniqueGames.KhotODonnell.koSampleEnds` and
  `Blowup.logScale` are declared in `noncomputable section`s, so a computable definition cannot
  mention them, not even `logScale`, which is a function `ℕ → ℕ → ℕ`.  `permCubeC`,
  `koSampleEndsC` and `logScaleC` below are the same functions written outside such a section;
  each agrees with the original by `rfl`.
* `Slice.YoungBasis.Basic` declares a global `attribute [instance] Classical.propDecidable` at
  priority 1000, which would win the `DecidableEq (KOVertex G)` search inside `koWeightQ` and make
  it noncomputable.  The two `attribute` lines below lower its priority, as in
  `UniqueGames.KhotODonnell.Computable.Enum`, whose module docstring explains the situation.
-/

attribute [-instance] Classical.propDecidable
attribute [instance 10] Classical.propDecidable

namespace UniqueGames.KhotODonnell

open scoped BigOperators

open Boolean.Cube ConstantRegime

/-! ## 1. The kernel, rationally -/

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `coordKernel` over `ℚ`: keep the bit with probability `(1+r)/2`, flip it with `(1-r)/2`. -/
def coordKernelQ (r : ℚ) (a b : Bool) : ℚ := if a = b then (1 + r) / 2 else (1 - r) / 2

lemma coordKernelQ_cast (r : ℚ) (a b : Bool) :
    ((coordKernelQ r a b : ℚ) : ℝ) = coordKernel (r : ℝ) a b := by
  unfold coordKernelQ coordKernel
  split_ifs <;> push_cast <;> ring

/-- `corrTrans` over `ℚ`: the `r`-correlated transition kernel `∏ᵢ k_r(xᵢ, yᵢ)`. -/
def corrTransQ (r : ℚ) (x y : Ω ι) : ℚ := ∏ i : ι, coordKernelQ r (x i) (y i)

omit [DecidableEq ι] in
lemma corrTransQ_cast (r : ℚ) (x y : Ω ι) :
    ((corrTransQ r x y : ℚ) : ℝ) = corrTrans (r : ℝ) x y := by
  rw [corrTransQ, corrTrans, Rat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => coordKernelQ_cast r (x i) (y i)

/-- `corrKernel` over `ℚ`: the `r`-correlated pair distribution. -/
def corrKernelQ (r : ℚ) (x y : Ω ι) : ℚ :=
  (1 / (Fintype.card (Ω ι) : ℚ)) * corrTransQ r x y

lemma corrKernelQ_cast (r : ℚ) (x y : Ω ι) :
    ((corrKernelQ r x y : ℚ) : ℝ) = corrKernel (r : ℝ) x y := by
  rw [corrKernelQ, corrKernel, Rat.cast_mul, corrTransQ_cast]
  norm_num

/-- `koP` over `ℚ`. -/
def koPQ (q : ℚ) : ℚ := 1 / 3 - 2 * q / 3

lemma koPQ_cast (q : ℚ) : ((koPQ q : ℚ) : ℝ) = koP (q : ℝ) := by
  rw [koPQ, koP]
  push_cast
  ring

/-- The kernel of `-A_ε` over `ℚ`.  Same mixture as `koKernel`, same two correlations. -/
def koKernelQ (q : ℚ) (x y : Ω ι) : ℚ :=
  koPQ q * corrKernelQ 1 x y + (1 - koPQ q) * corrKernelQ (-(1 / 2)) x y

/-- The kernel is rational. -/
theorem koKernelQ_cast (q : ℚ) (x y : Ω ι) :
    ((koKernelQ q x y : ℚ) : ℝ) = koKernel (q : ℝ) x y := by
  rw [koKernelQ, koKernel, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub,
    koPQ_cast, corrKernelQ_cast, corrKernelQ_cast]
  norm_num

lemma koKernelQ_comm (q : ℚ) (x y : Ω ι) : koKernelQ q x y = koKernelQ q y x := by
  have h : ((koKernelQ q x y : ℚ) : ℝ) = ((koKernelQ q y x : ℚ) : ℝ) := by
    rw [koKernelQ_cast, koKernelQ_cast, koKernel_comm]
  exact_mod_cast h

/-- Non-negativity, rationally.  Same range of `q` as `koKernel_nonneg`. -/
lemma koKernelQ_nonneg {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (x y : Ω ι) :
    0 ≤ koKernelQ q x y := by
  have h0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h0
  have h1' : (q : ℝ) ≤ 1 / 2 := by
    have hc : ((q : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using hc
  have h : (0 : ℝ) ≤ ((koKernelQ q x y : ℚ) : ℝ) := by
    rw [koKernelQ_cast]; exact koKernel_nonneg h0' h1' x y
  exact_mod_cast h

/-- Total mass `1`, rationally. -/
lemma sum_sum_koKernelQ (q : ℚ) : ∑ x : Ω ι, ∑ y : Ω ι, koKernelQ q x y = 1 := by
  have h : ((∑ x : Ω ι, ∑ y : Ω ι, koKernelQ q x y : ℚ) : ℝ) = (1 : ℝ) := by
    push_cast
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => koKernelQ_cast q x y]
    exact sum_sum_koKernel (q : ℝ)
  exact_mod_cast h

end Kernel

/-! ## 2. The operator's edge masses, rationally

`koOperator eps G` is the pushforward of `koSampleWeight eps G` along `koSampleEnds G`, and
`koSampleWeight` is `koKernel` divided by a natural number.  So each entry is a finite sum of
rationals over a finite sum divided by a natural.

`permCube` and `koSampleEnds` are declared inside `noncomputable section`s, so a computable
definition cannot mention them; `permCubeC` and `koSampleEndsC` are the same functions, outside
such a section, each equal to the original by `rfl`. -/

section Operator

variable {R D : ℕ}

/-- `permCube`, written outside a `noncomputable section`. -/
def permCubeC (π : Equiv.Perm (Fin R)) (x : Ω (Fin R)) : Ω (Fin R) := fun i => x (π.symm i)

lemma permCubeC_eq (π : Equiv.Perm (Fin R)) (x : Ω (Fin R)) :
    permCubeC π x = permCube π x := rfl

/-- `koSampleEnds`, written outside a `noncomputable section`. -/
def koSampleEndsC (G : LongCodeOuter R D) (s : KOSample G) : KOVertex G × KOVertex G :=
  ((G.edgeVertex s.1 s.2.1.1, permCubeC (G.edgePerm s.1 s.2.1.1) s.2.2.1),
   (G.edgeVertex s.1 s.2.1.2, permCubeC (G.edgePerm s.1 s.2.1.2) s.2.2.2))

lemma koSampleEndsC_eq (G : LongCodeOuter R D) (s : KOSample G) :
    koSampleEndsC G s = koSampleEnds G s := rfl

variable (q : ℚ) (G : LongCodeOuter R D)

/-- The normalizing constant of the sample distribution: left vertices times ordered edge pairs. -/
def koNormQ : ℚ := (Fintype.card G.U : ℚ) * (Fintype.card (Fin D × Fin D) : ℚ)

lemma koNormQ_cast : ((koNormQ G : ℚ) : ℝ)
    = (Fintype.card G.U : ℝ) * (Fintype.card (Fin D × Fin D) : ℝ) := by
  rw [koNormQ]; push_cast; ring

/-- The edge mass of the Khot–O'Donnell instance, over `ℚ`.  This is
`(koOperator eps G _ _).w a b` with every real replaced by its rational counterpart. -/
def koWeightQ [DecidableEq G.V] (a b : KOVertex G) : ℚ :=
  (∑ s : KOSample G,
      if koSampleEndsC G s = (a, b) then koKernelQ q s.2.2.1 s.2.2.2 else 0) / koNormQ G

/-- The edge masses are rational. -/
theorem koWeightQ_cast [Nonempty G.U] [NeZero D] [DecidableEq G.V]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) (a b : KOVertex G) :
    ((koWeightQ q G a b : ℚ) : ℝ) = (koOperator (q : ℝ) G h0 h1).w a b := by
  rw [koOperator_w, koWeightQ, Rat.cast_div, Rat.cast_sum, koNormQ_cast, pushforward,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : koSampleEnds G s = (a, b)
  · rw [ite_eq_left h, ite_eq_left (show koSampleEndsC G s = (a, b) from h), koKernelQ_cast,
      koSampleWeight]
  · rw [ite_eq_right h, ite_eq_right (show ¬ koSampleEndsC G s = (a, b) from h)]
    simp

/-- The rational edge masses are non-negative (the rational form of `NegProbOp.w_nonneg`). -/
lemma koWeightQ_nonneg [Nonempty G.U] [NeZero D] [DecidableEq G.V]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) (a b : KOVertex G) :
    0 ≤ koWeightQ q G a b := by
  have h : (0 : ℝ) ≤ ((koWeightQ q G a b : ℚ) : ℝ) := by
    rw [koWeightQ_cast q G h0 h1]; exact (koOperator (q : ℝ) G h0 h1).w_nonneg a b
  exact_mod_cast h

/-- The rational edge masses are a probability distribution on ordered pairs (the rational form
of `NegProbOp.sum_w`). -/
lemma sum_sum_koWeightQ [Nonempty G.U] [NeZero D] [DecidableEq G.V]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) :
    ∑ a : KOVertex G, ∑ b : KOVertex G, koWeightQ q G a b = 1 := by
  have h : ((∑ a : KOVertex G, ∑ b : KOVertex G, koWeightQ q G a b : ℚ) : ℝ) = (1 : ℝ) := by
    push_cast
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      koWeightQ_cast q G h0 h1 a b]
    exact (koOperator (q : ℝ) G h0 h1).sum_w
  exact_mod_cast h

/-! ### The diagonal removal, rationally

`UniqueGames.KhotODonnell.Unweighting.DiagonalFree` builds the final operator as
`NegProbOp.killDiag` of `koOperator` on `dupOuter G m`: it zeroes the self-loops and divides by
`1 - diagMass`.  The diagonal mass is a finite sum of the same entries, so it is rational too, and
so is the quotient. -/

section DiagonalFree

variable (q : ℚ) (G : LongCodeOuter R D) [DecidableEq G.V]

/-- The total self-loop mass, over `ℚ`. -/
def koDiagMassQ : ℚ := ∑ a : KOVertex G, koWeightQ q G a a

/-- The diagonal mass is rational. -/
theorem koDiagMassQ_cast [Nonempty G.U] [NeZero D]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) :
    ((koDiagMassQ q G : ℚ) : ℝ) = (koOperator (q : ℝ) G h0 h1).diagMass := by
  rw [koDiagMassQ, Rat.cast_sum, NegProbOp.diagMass]
  exact Finset.sum_congr rfl fun a _ => koWeightQ_cast q G h0 h1 a a

/-- The side condition `diagMass < 1`, in rational form.  It is decidable on the rational side,
and `koKilledWeightQ` agrees with the diagonal-free real weights only when it holds. -/
theorem koDiagMassQ_lt_one_iff [Nonempty G.U] [NeZero D]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) :
    koDiagMassQ q G < 1 ↔ (koOperator (q : ℝ) G h0 h1).diagMass < 1 := by
  rw [← koDiagMassQ_cast q G h0 h1]
  exact_mod_cast Iff.rfl

/-- The edge masses after the diagonal removal, over `ℚ`. -/
def koKilledWeightQ (a b : KOVertex G) : ℚ :=
  if a = b then 0 else koWeightQ q G a b / (1 - koDiagMassQ q G)

/-- The diagonal-free edge masses are rational. -/
theorem koKilledWeightQ_cast [Nonempty G.U] [NeZero D]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2)
    (hd : (koOperator (q : ℝ) G h0 h1).diagMass < 1) (a b : KOVertex G) :
    ((koKilledWeightQ q G a b : ℚ) : ℝ)
      = ((koOperator (q : ℝ) G h0 h1).killDiag hd).w a b := by
  by_cases hab : a = b
  · subst hab
    rw [koKilledWeightQ, ite_eq_left rfl]
    simp [NegProbOp.w]
  · rw [koKilledWeightQ, ite_eq_right hab,
      NegProbOp.killDiag_w_of_ne _ hd hab, Rat.cast_div, koWeightQ_cast, Rat.cast_sub,
      Rat.cast_one, koDiagMassQ_cast]

omit [DecidableEq G.V] in
/-- The side condition holds on the duplicated outer game for every `q ∈ [0, 1/2]`: with at least
two copies the diagonal mass is at most `1/2`.  This is the rational form of
`diagMass_koOperator_dupOuter_lt_one`, and it makes `koKilledWeightQ` the diagonal-free weight at
the instance the reduction builds. -/
theorem koDiagMassQ_dupOuter_lt_one {m : ℕ} [Nonempty G.U] [NeZero D] [NeZero m]
    [DecidableEq (dupOuter G m).V] (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) (hm2 : 2 ≤ m) :
    koDiagMassQ q (dupOuter G m) < 1 := by
  rw [koDiagMassQ_lt_one_iff q (dupOuter G m) h0 h1]
  have h := diagMass_koOperator_dupOuter_le (m := m) G (q : ℝ) h0 h1
  have hm : (2 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hm2
  have hhalf : (1 : ℝ) / ((m : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

end DiagonalFree

/-! ## 3. Computable multiplicities

`Blowup.koMult P eta p = ⌊P.op.w p.1 p.2 · 2 ^ koL P eta⌋₊` floors a real.  `koMultQ` floors the
rational counterpart instead, which evaluates; `koMultQ_eq_koMult` says the two numbers agree. -/

section Mult

/-- `Nat.floor` commutes with the cast `ℚ → ℝ`. -/
lemma natFloor_ratCast (x : ℚ) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]

/-- `Nat.ceil` commutes with the cast `ℚ → ℝ`; the rounding scale is built from it. -/
lemma natCeil_ratCast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  rw [← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat]

/-- `Blowup.logScale`, outside a `noncomputable section`. -/
def logScaleC (n c : ℕ) : ℕ := Nat.log 2 (16 * n ^ 2 * c + 2) + 1

lemma logScaleC_eq (n c : ℕ) : logScaleC n c = Blowup.logScale n c := rfl

/-- The rounding scale at a rational unweighting error `t`, computably.  `Blowup.koL P eta` is a
natural number, but it reads `⌈1/eta⌉₊` off a real; at a rational `eta` it is this. -/
def koLQ (n : ℕ) (t : ℚ) : ℕ := logScaleC n ⌈1 / t⌉₊

lemma koLQ_eq (P : BundledNegProbOp) (t : ℚ) : koLQ P.n t = Blowup.koL P (t : ℝ) := by
  rw [koLQ, logScaleC_eq, Blowup.koL, Blowup.scaleC]
  congr 1
  rw [show ((1 : ℝ) / (t : ℝ)) = (((1 / t : ℚ)) : ℝ) by push_cast; ring, natCeil_ratCast]

variable (q : ℚ) (G : LongCodeOuter R D) [DecidableEq G.V]

/-- The blow-up multiplicity of an edge, computably.  `L` is the rounding scale
(`Blowup.koL`), which is a natural number and so needs no rationalization. -/
def koMultQ (L : ℕ) (a b : KOVertex G) : ℕ := ⌊koKilledWeightQ q G a b * 2 ^ L⌋₊

/-- The computable multiplicity is the one `Blowup.koMult` computes from the real weights.

`P` is any bundled instance whose weights are those of the diagonal-free Khot–O'Donnell operator,
read through a map `e` from its vertices; `hL` fixes the rounding scale.  See
`koMultQ_eq_koMult_koBundled` for the instance the reduction itself uses. -/
theorem koMultQ_eq_koMult [Nonempty G.U] [NeZero D]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2)
    (hd : (koOperator (q : ℝ) G h0 h1).diagMass < 1)
    (P : BundledNegProbOp) (e : Fin P.n → KOVertex G)
    (hw : ∀ i j, P.op.w i j = ((koOperator (q : ℝ) G h0 h1).killDiag hd).w (e i) (e j))
    (eta : ℝ) (L : ℕ) (hL : L = Blowup.koL P eta) (p : Fin P.n × Fin P.n) :
    koMultQ q G L (e p.1) (e p.2) = Blowup.koMult P eta p := by
  rw [Blowup.koMult, koMultQ, ← hL, ← natFloor_ratCast]
  congr 1
  push_cast
  rw [koKilledWeightQ_cast, hw]

/-- At a rational unweighting error `t` the rounding scale is `koLQ` and the multiplicity is
`koMultQ`, so `Blowup.koMult` is computed from rational data alone. -/
theorem koMultQ_eq_koMult_ratEta [Nonempty G.U] [NeZero D]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2)
    (hd : (koOperator (q : ℝ) G h0 h1).diagMass < 1)
    (P : BundledNegProbOp) (e : Fin P.n → KOVertex G)
    (hw : ∀ i j, P.op.w i j = ((koOperator (q : ℝ) G h0 h1).killDiag hd).w (e i) (e j))
    (t : ℚ) (p : Fin P.n × Fin P.n) :
    koMultQ q G (koLQ P.n t) (e p.1) (e p.2) = Blowup.koMult P (t : ℝ) p :=
  koMultQ_eq_koMult q G h0 h1 hd P e hw (t : ℝ) (koLQ P.n t) (koLQ_eq P t) p

end Mult

end Operator

/-! ### At the reduction's own instance

`UniqueGames.KhotODonnell.koKilled` is the Khot–O'Donnell operator on the duplicated outer game with
its diagonal deleted, and `koBundled` is that operator indexed by `Fin _`.  This is the
`BundledNegProbOp` the explicit reduction passes to the blow-up, so `Blowup.koMult` at it is the
quantity a machine implementation has to compute.

`koKilled` uses the classical `DecidableEq (dupOuter G m).V` of `KoDefScope`, so the statement
below is under that instance: `koMultQ` is still the computable function, but this particular
application of it is at a noncomputable instance.  The computable instantiation is the one in the
`#guard`s at the end of the file, where `G.V` has a computable `DecidableEq`. -/

open scoped KoDefScope in
/-- `koMultQ` computes `Blowup.koMult` at the reduction's own instance. -/
theorem koMultQ_eq_koMult_koBundled {R D : ℕ} (q : ℚ) (G : LongCodeOuter R D) {m : ℕ}
    [Nonempty G.U] [NeZero D] [NeZero m]
    (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1 / 2) (hm2 : 2 ≤ m)
    (eta : ℝ) (L : ℕ) (hL : L = Blowup.koL (koBundled (q : ℝ) h0 h1 G hm2) eta)
    (p : Fin (koBundled (q : ℝ) h0 h1 G hm2).n × Fin (koBundled (q : ℝ) h0 h1 G hm2).n) :
    koMultQ q (dupOuter G m) L
        ((Fintype.equivFin (KOVertex (dupOuter G m))).symm p.1)
        ((Fintype.equivFin (KOVertex (dupOuter G m))).symm p.2)
      = Blowup.koMult (koBundled (q : ℝ) h0 h1 G hm2) eta p :=
  koMultQ_eq_koMult q (dupOuter G m) h0 h1
    (diagMass_koOperator_dupOuter_lt_one (q : ℝ) h0 h1 G hm2)
    (koBundled (q : ℝ) h0 h1 G hm2)
    (fun i => (Fintype.equivFin (KOVertex (dupOuter G m))).symm i)
    (fun _ _ => rfl) eta L hL p

open scoped KoDefScope in
/-- The same at `koMainBundled`, the non-degenerate case of `koNegProbOpDef`, i.e. at the
`BundledNegProbOp` the explicit reduction blows up.  `koNegProbOpDef_eq_main` identifies
`koNegProbOpDef` with this case whenever `Gm.sA ≠ 0` and `Gm.IsUniqueGame`. -/
theorem koMultQ_eq_koMult_koMainBundled (q : ℚ) (Gm : DKKMS.WeightedBundledGame) (δ : ℝ)
    (heps : 0 < (q : ℝ)) (heps' : (q : ℝ) ≤ 1 / 100) (huniq : Gm.IsUniqueGame)
    (eta : ℝ) (L : ℕ)
    (hL : L = Blowup.koL (koMainBundled Gm δ heps heps' huniq) eta)
    (p : Fin (koMainBundled Gm δ heps heps' huniq).n
      × Fin (koMainBundled Gm δ heps heps' huniq).n) :
    koMultQ q (dupOuter (koOuterOf Gm (q : ℝ) huniq) (dupCount δ)) L
        ((Fintype.equivFin
          (KOVertex (dupOuter (koOuterOf Gm (q : ℝ) huniq) (dupCount δ)))).symm p.1)
        ((Fintype.equivFin
          (KOVertex (dupOuter (koOuterOf Gm (q : ℝ) huniq) (dupCount δ)))).symm p.2)
      = Blowup.koMult (koMainBundled Gm δ heps heps' huniq) eta p :=
  koMultQ_eq_koMult_koBundled q (koOuterOf Gm (q : ℝ) huniq) (le_of_lt heps) (by linarith)
    (two_le_dupCount δ) eta L hL p

/-! ## 4. Evaluation checks

Each `#guard` below evaluates a definition of this file; a `noncomputable` definition could not
be `#guard`ed.  Evaluated here: `koKernelQ`, `koWeightQ`, `koDiagMassQ`, `koKilledWeightQ`,
`koMultQ`, `koLQ`. -/

namespace RationalWeightsTest

/-! ### The kernel alone -/

-- Two coordinates, at `q = 1/10`: the mixture is a probability distribution.
#guard (∑ x : Ω (Fin 2), ∑ y : Ω (Fin 2), koKernelQ (1 / 10) x y) = 1

-- With one coordinate the four masses are `9/40, 11/40, 11/40, 9/40`.
#guard koKernelQ (ι := Fin 1) (1 / 10) (fun _ => true) (fun _ => true) = 9 / 40
#guard koKernelQ (ι := Fin 1) (1 / 10) (fun _ => true) (fun _ => false) = 11 / 40
#guard koKernelQ (ι := Fin 1) (1 / 10) (fun _ => false) (fun _ => true) = 11 / 40
#guard (∑ x : Ω (Fin 1), ∑ y : Ω (Fin 1), koKernelQ (1 / 10) x y) = 1

/-! ### A concrete outer game

One left vertex with one edge slot, one right vertex, one cube coordinate: the smallest instance
on which the whole chain is non-trivial.  Its graph has two vertices, `(0, false)` and `(0, true)`,
and the operator is the one-coordinate kernel itself. -/

/-- One left vertex, one right vertex, one edge slot, one cube coordinate. -/
abbrev testOuter : LongCodeOuter 1 1 where
  U := Fin 1
  V := Fin 1
  uFintype := inferInstance
  vFintype := inferInstance
  edgeVertex _ _ := 0
  edgePerm _ _ := Equiv.refl _

instance : DecidableEq testOuter.V := inferInstanceAs (DecidableEq (Fin 1))

/-- One of the two vertices of the constructed graph. -/
abbrev vT : KOVertex testOuter := (0, fun _ => true)

/-- The other vertex of the constructed graph. -/
abbrev vF : KOVertex testOuter := (0, fun _ => false)

#guard koWeightQ (1 / 10) testOuter vT vT = 9 / 40
#guard koWeightQ (1 / 10) testOuter vT vF = 11 / 40
#guard koWeightQ (1 / 10) testOuter vF vT = 11 / 40
#guard (∑ a : KOVertex testOuter, ∑ b : KOVertex testOuter,
    koWeightQ (1 / 10) testOuter a b) = 1

/-! ### The diagonal removal and the multiplicities -/

-- Two self-loops of mass `9/40` each.
#guard koDiagMassQ (1 / 10) testOuter = 9 / 20

-- After renormalizing by `1 - 9/20 = 11/20`, the two off-diagonal masses are `1/2` each.
#guard koKilledWeightQ (1 / 10) testOuter vT vF = 1 / 2
#guard koKilledWeightQ (1 / 10) testOuter vT vT = 0
#guard (∑ a : KOVertex testOuter, ∑ b : KOVertex testOuter,
    koKilledWeightQ (1 / 10) testOuter a b) = 1

-- The multiplicities: `⌊(1/2) · 2^3⌋₊ = 4`, computed with no real number.
#guard koMultQ (1 / 10) testOuter 3 vT vF = 4
#guard koMultQ (1 / 10) testOuter 3 vT vT = 0
#guard koMultQ (1 / 10) testOuter 10 vT vF = 512

-- `Nat.floor` on `ℚ` is computable, which is what makes `koMultQ` computable.
#guard (⌊(7 / 2 : ℚ)⌋₊ = 3)

-- The rounding scale at a rational unweighting error also evaluates:
-- `⌈1/(1/10)⌉₊ = 10`, and `Nat.log 2 (16·4·10 + 2) + 1 = 10`.
#guard koLQ 2 (1 / 10) = 10

end RationalWeightsTest

end UniqueGames.KhotODonnell
