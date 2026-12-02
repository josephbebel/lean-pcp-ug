import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions 7 and 22: the algebraic problems `AP` and `AP'`

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Definition 7** (the problem `AP_{m,h}`) and
**Definition 22** (the problem `AP'_{m,h}`).  The paper's claim that
the first reduces to the second (just before Definition 22) does not follow from the definitions;
the obstruction is explained below, and the claim is not stated as a theorem. The file also
defines `APPrimeInstance.SatisfiesOver`, the relaxation of `AP'` in which the assignment takes
values in an extension field `F ⊇ H`, and relates it to `AP'` itself.

## Modeling notes

* **`m, h` are explicit `ℕ` parameters**: `m` is the
  dimension `H^m`/`H^{m-1}` lives in, and `h = Fintype.card H` (recorded, when needed, as an
  ordinary hypothesis rather than baked into the structure, since neither Definition 7 nor
  Definition 22 constrains `H`'s cardinality itself — only downstream lemmas like Lemma 8 impose
  `h(n)^{m(n)-c} ≥ n` etc.).
* **`ψ : H^7 → H` a "constant degree" polynomial.** "Constant" is a statement about a *family*
  (indexed by the paper's `n`), unformalizable for one instance; we instead track the degree bound
  itself as an explicit datum `psiDeg : ℕ` together with a proof `psi.totalDegree ≤ psiDeg`.
  Downstream
  bounds that talk about "some constant depending on ψ" then refer to `psiDeg`.
* **`T` and the assignment `A`** are modeled *extensionally*, as arbitrary functions
  `(Fin m → H) → H`, exactly as the paper's own phrase "`T` is specified by a table of values"
  and "there exists an assignment `A : H^m → H`" say: both are arbitrary functions on a finite
  domain.
* **The `ρ_i` linear maps** are modeled as literal matrices via `Matrix.mulVec`, per the paper's
  own "`ρ_i`'s [are specified] by `m × m` matrices" (Definition 7) / "`ρ_i`'s by `m × (m-1)`
  matrices and `ρ` by an `m × 1` matrix" (Definition 22).
* **Definition 22's index shift.** The paper's own `m` there denotes the dimension of the
  *constraint* space `H^m`, with the *assignment* living one dimension down, on `H^{m-1}`. To keep
  every array index a genuine `Nat` (no truncated subtraction, which would silently collapse
  `H^{m-1}` to `H^0` at `m = 0`), we re-parametrize: **our `m` is the paper's `m - 1`**, i.e. the
  assignment `T`/`A` live on `H^m` and the constraint is checked on `H^{m+1}`. This is exactly
  `APPrimeInstance H m` below, with the paper's own `AP'_{m,h}` being our `APPrimeInstance H
  (m-1)` when the paper's `m ≥ 1` (always the case: Definition 22 requires `ρ_i : H^m → H^{m-1}`
  to make sense as a *linear* map into a nonzero-dimensional space in every use of the definition
  in this paper, e.g. Proposition 23's `m' = m - 2 ≥ 0`).

## Erratum: `AP'` does not reduce to `AP`

The paragraph introducing Definition 22 claims:

> "Instead of showing that SAT is reducible to `AP_{m,h}`, we shall show that SAT is reducible
> under length preserving reductions to another problem `AP'_{m,h}`. It would then follow from the
> definition of AP and AP' that SAT is reducible to `AP_{m,h}` under length preserving
> reductions."

This does **not** follow from the two definitions as stated, and no argument for it appears
anywhere else in the paper (Appendix A moves straight from Proposition 23, "SAT reduces to
`AP'_{m,h}`", to Lemma 8, "SAT reduces to `AP_{m,h}`", citing only Proposition 23). The obstruction:

Every one of `AP`'s six argument slots to `ψ` is of the form `A(ρ_i(x))` for the *same* assignment
function `A : H^m → H`, i.e. a value the (candidate) assignment itself computes at a linearly-moved
point. `AP'`'s seventh argument to `ψ` is instead the *raw* linear value `ρ(x) : H`, fed to `ψ`
without ever passing through an assignment function. These are different *shapes* of input, and
there is no assignment-independent way to convert one into the other:

* One cannot define a padded assignment `A' : H^m → H` (`m = m' + 1` in the reparametrized
  indexing above) with `A'(x̄, y) := A(x̄)` and a padded linear map `ρ_6'(x) := (ρ_1(x), 0)` (say)
  and hope `A'(ρ_6'(x)) = A(ρ_1(x))`, since the target argument slot of `AP'` needs `ρ(x)` itself,
  not `A` applied to any point — so no choice of extra `ρ_6` reproduces `ρ(x)` as `A'(ρ_6(x))`
  unless `A'` happens to satisfy `A'(z) = ` "the last coordinate of `z`" *identically on the image
  of `ρ_6`*, which is not something the reduction can force on an arbitrary assignment `A'` the
  `AP`-solver is free to choose.
* Conversely, composing `ψ` with a further polynomial that first "reads off" `ρ(x)` and discards it
  is also unavailable, since `ψ`'s seventh argument slot is exactly the one `AP` does *not* have
  (`AP` only ever supplies six `A(ρ_i(x))`-shaped arguments, not a seventh raw linear one).

So the reduction established by Definition 22 + Proposition 23 is "SAT reduces
to `AP'_{m,h}`", not to `AP_{m,h}` itself; `Lemma 8`'s stated reduction target (`AP_{m,h}`) is not
literally discharged by the appendix as written.  The downstream reduction (Lemma 10) works
directly with `APPrimeInstance`.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

/-! ## Definition 7: the problem `AP_{m,h}` -/

/-- **Definition 7**: an instance `(1^n, H, T, ψ, ρ_1, …, ρ_6)` of `AP_{m,h}`.
`H` is carried as a type parameter with `[Field H] [Fintype H]` (standing for "a field of size
`h(n)`"); see the module docstring for `psiDeg`/`psi_totalDegree_le` and the `T`/`ρ_i` conventions.
-/
structure APInstance (H : Type*) [Field H] [Fintype H] (m : ℕ) where
  /-- `T : H^m → H`, an arbitrary function ("specified by a table of values"). -/
  T : (Fin m → H) → H
  /-- The tracked degree bound on `ψ` ("`ψ` is a constant degree polynomial"; see the module
  docstring). -/
  psiDeg : ℕ
  /-- `ψ : H^7 → H`. -/
  psi : MvPolynomial (Fin 7) H
  psi_totalDegree_le : psi.totalDegree ≤ psiDeg
  /-- The six linear maps `ρ_1, …, ρ_6 : H^m → H^m`, each specified by an `m × m` matrix. -/
  rho : Fin 6 → Matrix (Fin m) (Fin m) H

namespace APInstance

variable {H : Type*} [Field H] [Fintype H] {m : ℕ} (I : APInstance H m)

omit [Field H] in
/-- The size of the domain `H^m` that `T` and any candidate assignment `A` are functions on:
`|H|^m`, i.e. the table size implicit in "`T` is specified by a table of values". -/
theorem tableSize : Fintype.card (Fin m → H) = Fintype.card H ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- The argument vector `(T(x), A(ρ_1(x)), …, A(ρ_6(x)))` fed to `ψ`. -/
def args (A : (Fin m → H) → H) (x : Fin m → H) : Fin 7 → H :=
  Fin.cons (I.T x) (fun i => A ((I.rho i).mulVec x))

/-- **Definition 7**: the assignment `A` satisfies the instance `I`, i.e. `ψ(T(x), A(ρ_1(x)), …,
A(ρ_6(x))) = 0` for every `x ∈ H^m`. -/
def Satisfies (A : (Fin m → H) → H) : Prop :=
  ∀ x : Fin m → H, MvPolynomial.eval (I.args A x) I.psi = 0

/-- **Definition 7** (decision problem): does a satisfying assignment `A` exist? -/
def Accepts : Prop :=
  ∃ A : (Fin m → H) → H, I.Satisfies A

end APInstance

/-! ## Definition 22: the problem `AP'_{m,h}`

See the module docstring for the index convention: our `m` is the paper's `m - 1`, so the
assignment lives on `H^m` and the constraint is checked on `H^{m+1}`. -/

/-- **Definition 22**: an instance `(1^n, H, T, ψ, ρ_1, …, ρ_5, ρ)` of
`AP'_{m,h}`, reindexed so the assignment domain `H^m` carries no truncated subtraction (see the
module docstring). `rho i` is `ρ_{i+1} : H^{m+1} → H^m` (`i : Fin 5`); `rhoLast` is the single row
of the linear map `ρ : H^{m+1} → H`. -/
structure APPrimeInstance (H : Type*) [Field H] [Fintype H] (m : ℕ) where
  /-- `T : H^m → H`, an arbitrary function. -/
  T : (Fin m → H) → H
  /-- The tracked degree bound on `ψ`. -/
  psiDeg : ℕ
  /-- `ψ : H^7 → H`. -/
  psi : MvPolynomial (Fin 7) H
  psi_totalDegree_le : psi.totalDegree ≤ psiDeg
  /-- The five linear maps `ρ_1, …, ρ_5 : H^{m+1} → H^m`, each specified by an `m × (m+1)` matrix.
  -/
  rho : Fin 5 → Matrix (Fin m) (Fin (m + 1)) H
  /-- The single row of the linear map `ρ : H^{m+1} → H`, specified by an `(m+1) × 1` matrix. -/
  rhoLast : Fin (m + 1) → H

namespace APPrimeInstance

variable {H : Type*} [Field H] [Fintype H] {m : ℕ} (I : APPrimeInstance H m)

/-- The linear map `ρ : H^{m+1} → H`, `ρ(x) = ∑_j rhoLast_j x_j`. -/
def rhoEval (x : Fin (m + 1) → H) : H :=
  ∑ j, I.rhoLast j * x j

/-- The argument vector `(T(ρ_1(x)), A(ρ_1(x)), …, A(ρ_5(x)), ρ(x))` fed to `ψ`. -/
def args (A : (Fin m → H) → H) (x : Fin (m + 1) → H) : Fin 7 → H :=
  Fin.cons (I.T ((I.rho 0).mulVec x))
    (Fin.snoc (fun i : Fin 5 => A ((I.rho i).mulVec x)) (I.rhoEval x))

/-- **Definition 22**: the assignment `A` satisfies the instance `I`, i.e. `ψ(T(ρ_1(x)), A(ρ_1(x)),
…, A(ρ_5(x)), ρ(x)) = 0` for every `x ∈ H^{m+1}`. -/
def Satisfies (A : (Fin m → H) → H) : Prop :=
  ∀ x : Fin (m + 1) → H, MvPolynomial.eval (I.args A x) I.psi = 0

/-- **Definition 22** (decision problem): does a satisfying assignment `A` exist? -/
def Accepts : Prop :=
  ∃ A : (Fin m → H) → H, I.Satisfies A

variable {F : Type*} [Field F]

/-- The argument vector of an `APPrime` instance evaluated by an `F`-valued assignment. -/
def argsOver (ι : H →+* F) (A : (Fin m → H) → F) (x : Fin (m + 1) → H) : Fin 7 → F :=
  Fin.cons (ι (I.T ((I.rho 0).mulVec x)))
    (Fin.snoc (fun i : Fin 5 => A ((I.rho i).mulVec x)) (ι (I.rhoEval x)))

/-- The extension-valued relaxation of `APPrimeInstance.Satisfies`: `ψ`, with coefficients mapped
by `ι`, vanishes on `argsOver ι A x` for every `x ∈ H^{m+1}`. The seventh argument is still the
embedded linear value `ι(ρ(x))`, not a value of `A`. -/
def SatisfiesOver (ι : H →+* F) (A : (Fin m → H) → F) : Prop :=
  ∀ x : Fin (m + 1) → H, MvPolynomial.eval (I.argsOver ι A x) (I.psi.map ι) = 0

/-- An extension-valued satisfying assignment for an `APPrime` instance exists. -/
def AcceptsOver (ι : H →+* F) : Prop :=
  ∃ A : (Fin m → H) → F, I.SatisfiesOver ι A

omit [Fintype H] in
/-- Evaluating a coefficient-transported polynomial at transported points. -/
theorem eval_map_comp {σ : Type*} (ι : H →+* F) (p : MvPolynomial σ H) (g : σ → H) :
    MvPolynomial.eval (fun i => ι (g i)) (p.map ι) = ι (MvPolynomial.eval g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- An `H`-valued satisfying assignment remains satisfying after transporting its values to `F`.
-/
theorem acceptsOver_of_accepts (ι : H →+* F) (h : I.Accepts) : I.AcceptsOver ι := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun y => ι (A y), fun x => ?_⟩
  have hargs : I.argsOver ι (fun y => ι (A y)) x = fun k => ι (I.args A x k) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [argsOver, APPrimeInstance.args]
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [argsOver, APPrimeInstance.args, Fin.cons_succ, Fin.snoc_last]
      | cast j => simp [argsOver, APPrimeInstance.args]
  rw [hargs]
  rw [eval_map_comp, hA x, map_zero]

/-- If every value of an extension-valued satisfying assignment lies in the embedded base field,
then it lifts to an `H`-valued AP′ satisfying assignment. -/
theorem accepts_of_satisfiesOver_of_mem_range (ι : H →+* F) (A : (Fin m → H) → F)
    (hA : I.SatisfiesOver ι A) (hmem : ∀ y, A y ∈ Set.range ι) : I.Accepts := by
  classical
  let AH : (Fin m → H) → H := fun y => Classical.choose (hmem y)
  have hAH : ∀ y, ι (AH y) = A y := fun y => Classical.choose_spec (hmem y)
  refine ⟨AH, fun x => ?_⟩
  have hargs : I.argsOver ι A x = fun k => ι (I.args AH x k) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [argsOver, APPrimeInstance.args]
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [argsOver, APPrimeInstance.args, Fin.cons_succ, Fin.snoc_last]
      | cast j => simp [argsOver, APPrimeInstance.args, hAH]
  have hzero := hA x
  rw [hargs, eval_map_comp] at hzero
  exact ι.injective (hzero.trans (map_zero ι).symm)

end APPrimeInstance

end
end
end PCP.HarshaSudan
