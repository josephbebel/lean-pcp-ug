import Mathlib.FieldTheory.Finite.Basic
import PCP.HarshaSudan.VerifierSizes
import Mathlib.Data.Matrix.Mul
import PCP.HarshaSudan.GapPCS.Basic

/-!
# Appendix B.2: the constraint circuit `C_x` of Lemma 29

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file builds the algebraic circuit behind the constraint

`C_x = (p_{m+1}(x) = 0) ∧ ⋀_{i=1}^{m+1} (p_i(x) = R_i^{p_{i-1}}(x))`

of Appendix B.2, read — as the paper instructs — as a constraint on the *single* bundled
polynomial `p : 𝔽^{m+1} → 𝔽`.

## Main definitions

* `PCP.HarshaSudan.QueryIdx`, `PCP.HarshaSudan.gapPCSQueryCount`,
  `PCP.HarshaSudan.constraintQueryPoints` — the
  `k ≈ (m+2)(h+1)` points of `𝔽^{m+1}` at which `C_x` reads `p`.
* `PCP.HarshaSudan.gapPCSConstraintCircuit` — the circuit itself, an
  `PCP.BGHSV05.AlgCircuit F (gapPCSQueryCount m h)`.
* `PCP.HarshaSudan.ConstraintHolds` — the conjunction `C_x`, phrased directly on the tuple of
  queried values.

## Main results

* `PCP.HarshaSudan.eval_gapPCSConstraintCircuit` — the circuit outputs `0` **iff** `C_x` holds.
* `PCP.HarshaSudan.size_gapPCSConstraintCircuit_le` — the size bound.

## Supporting constructions

Two circuit constructions are built here (neither is in the module
`PCP.BGHSV05.Arithmetization`):

* `PCP.HarshaSudan.powLastBin` — **binary** powering (repeated squaring with `letIn`-sharing), of
  size `O(log e)`.  `PCP.BGHSV05.AlgCircuit.powLast` is the naive chain of size `2e+1`, which is
  far too large here: the exponent used below is `q - 1` with `q = |𝔽|`.
* `PCP.HarshaSudan.polyCircuitIn` — a circuit computing an arbitrary `MvPolynomial (Fin n) F` in a
  supplied environment of subcircuits.  This is what turns the *polynomial* `ψ̂` of
  Appendix B.1 into a piece of the constraint circuit.

## Errata in Appendix B.2

1. **The conjunction is not free** (Appendix B.2: "The circuit associated with each constraint
   `C_x` checks the polynomial `p` at `k ≈ (m+2)(h+1) ≤ b` points and has size `s` which is of the
   same order as `k`").  An algebraic circuit outputs a single field element, so the `m+2`
   conjuncts of `C_x` must be combined into one equation `A(·) = 0`.  This file uses the Fermat
   indicator `1 - e^{q-1}` (`= 1` iff `e = 0`), combined multiplicatively; it costs `O(log q)`
   gates per conjunct, so the size is `O(k + m·log q + |ψ̂|)` rather than `O(k)`.  (This is
   `O(k)` in the paper's own parameter regime, since there `k ≈ m·h` and
   `log q = O(log(mh)) = O(h)`; the paper gives no construction for its general claim.)
   `size_gapPCSConstraintCircuit_le` below states this bound.
2. **`ψ̂` is a polynomial, not a circuit.**  Appendix B.1 supplies `ψ̂` as a polynomial of
   degree `c`; turning it into a subcircuit costs `O(|supp ψ̂| · c)` gates, a summand the paper's
   "size of the same order as `k`" omits.  It is a *constant* only in the paper's sense
   that `c` is constant — the support of `ψ̂` can still have up to `binom(c+7,7)` monomials.
3. Appendix B.2's `C_x` writes `p_i`/`R_i^{p_{i-1}}`, i.e. the *unbundled* polynomials, but
   then says "(This constraint is to be thought of as a constraint on the single polynomial `p`.)".
   The two readings agree only through the node identities `p_i(x) = p(f_i, x)`, which is what
   `constraintQueryPoints` implements: every occurrence of `p_i` becomes a query to `p` at a point
   whose first coordinate is `f_i`.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

open PCP.BGHSV05

noncomputable section

/-! ## Binary powering circuits -/

section Pow

variable {R : Type*} [CommRing R]

/-- Square the value computed by `c`, sharing `c` through a `letIn` so that the subcircuit is not
duplicated. -/
def sqLast {n : ℕ} (c : AlgCircuit R n) : AlgCircuit R n :=
  .letIn c (.mul (.var (Fin.last n)) (.var (Fin.last n)))

theorem eval_sqLast {n : ℕ} (c : AlgCircuit R n) (x : Fin n → R) :
    (sqLast c).eval x = c.eval x * c.eval x := by
  simp [sqLast, AlgCircuit.eval]

omit [CommRing R] in
theorem size_sqLast {n : ℕ} (c : AlgCircuit R n) : (sqLast c).size = c.size + 3 := by
  simp [sqLast, AlgCircuit.size]

/-- `powLastBin n e` computes `y ^ e`, where `y` is the last of the `n + 1` wires in scope, by
repeated squaring: size `O(log e)` (contrast `PCP.BGHSV05.AlgCircuit.powLast`, the naive chain of
size `2e + 1`). -/
def powLastBin (n : ℕ) : ℕ → AlgCircuit R (n + 1)
  | 0 => .const 1
  | (e + 1) =>
      if (e + 1) % 2 = 0 then sqLast (powLastBin n ((e + 1) / 2))
      else .mul (.var (Fin.last n)) (sqLast (powLastBin n ((e + 1) / 2)))
  decreasing_by all_goals omega

theorem eval_powLastBin (n e : ℕ) (x : Fin (n + 1) → R) :
    (powLastBin (R := R) n e).eval x = x (Fin.last n) ^ e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => simp [powLastBin, AlgCircuit.eval]
    | (e + 1) =>
      have hhalf : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by norm_num)
      have hih := ih ((e + 1) / 2) hhalf
      rw [powLastBin]
      split
      · rename_i heven
        have hk : (e + 1) / 2 + (e + 1) / 2 = e + 1 := by omega
        rw [eval_sqLast, hih, ← pow_add, hk]
      · rename_i hodd
        have hk : (e + 1) / 2 + (e + 1) / 2 + 1 = e + 1 := by omega
        have hvar : (AlgCircuit.var (Fin.last n) : AlgCircuit R (n + 1)).eval x
            = x (Fin.last n) := rfl
        rw [AlgCircuit.eval, hvar, eval_sqLast, hih, ← pow_add, ← pow_succ', hk]

theorem size_powLastBin_le (n e : ℕ) :
    (powLastBin (R := R) n e).size ≤ 5 * Nat.log 2 e + 6 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => simp [powLastBin, AlgCircuit.size]
    | (e + 1) =>
      have hhalf : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by norm_num)
      have hih := ih ((e + 1) / 2) hhalf
      have hstep : (powLastBin (R := R) n (e + 1)).size
          ≤ (powLastBin (R := R) n ((e + 1) / 2)).size + 5 := by
        rw [powLastBin]
        split <;> simp [AlgCircuit.size, size_sqLast]; omega
      by_cases h1 : e = 0
      · subst h1
        have hz : (powLastBin (R := R) n ((0 + 1) / 2)).size = 1 := by
          norm_num [powLastBin, AlgCircuit.size]
        rw [hz] at hstep
        simpa using hstep
      · have h2 : 2 ≤ e + 1 := by omega
        have hlog : Nat.log 2 ((e + 1) / 2) = Nat.log 2 (e + 1) - 1 := Nat.log_div_base 2 (e + 1)
        have hpos : 0 < Nat.log 2 (e + 1) := Nat.log_pos (by norm_num) h2
        omega

end Pow

/-! ## Circuits for multivariate polynomials -/

section PolyCircuit

variable {R : Type*} [CommRing R] {K : ℕ}

/-- `c ^ e`, computed by the naive chain (used only for the *constant* exponents occurring in a
monomial of `ψ̂`). -/
def varPowIn (c : AlgCircuit R K) : ℕ → AlgCircuit R K
  | 0 => .const 1
  | (e + 1) => .mul c (varPowIn c e)

@[simp] theorem eval_varPowIn (c : AlgCircuit R K) (e : ℕ) (x : Fin K → R) :
    (varPowIn c e).eval x = c.eval x ^ e := by
  induction e with
  | zero => simp [varPowIn, AlgCircuit.eval]
  | succ e ih => simp [varPowIn, AlgCircuit.eval, ih, pow_succ, mul_comm]

theorem size_varPowIn_le {c : AlgCircuit R K} (hc : c.size ≤ 1) (e D : ℕ) (he : e ≤ D) :
    (varPowIn c e).size ≤ 2 * D + 1 := by
  induction e generalizing D with
  | zero => simp [varPowIn, AlgCircuit.size]
  | succ e ih =>
    have hD : 1 ≤ D := by omega
    have := ih (D - 1) (by omega)
    simp only [varPowIn, AlgCircuit.size]
    omega

/-- The monomial `∏_{i ∈ l} (env i) ^ (d i)` as a circuit. -/
def monoIn {n : ℕ} (env : Fin n → AlgCircuit R K) (d : Fin n → ℕ) :
    List (Fin n) → AlgCircuit R K
  | [] => .const 1
  | i :: l => .mul (varPowIn (env i) (d i)) (monoIn env d l)

theorem eval_monoIn {n : ℕ} (env : Fin n → AlgCircuit R K) (d : Fin n → ℕ)
    (l : List (Fin n)) (x : Fin K → R) :
    (monoIn env d l).eval x = (l.map (fun i => (env i).eval x ^ d i)).prod := by
  induction l with
  | nil => simp [monoIn, AlgCircuit.eval]
  | cons i l ih => simp [monoIn, AlgCircuit.eval, ih]

theorem size_monoIn_le {n : ℕ} {env : Fin n → AlgCircuit R K} (henv : ∀ i, (env i).size ≤ 1)
    (d : Fin n → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) (l : List (Fin n)) :
    (monoIn env d l).size ≤ l.length * (2 * D + 2) + 1 := by
  induction l with
  | nil => simp [monoIn, AlgCircuit.size]
  | cons i l ih =>
    have h1 := size_varPowIn_le (henv i) (d i) D (hd i)
    simp only [monoIn, AlgCircuit.size, List.length_cons]
    have : (l.length + 1) * (2 * D + 2) = l.length * (2 * D + 2) + (2 * D + 2) := by ring
    omega

/-- `∑_{d ∈ l} coeff_d · ∏_i (env i)^{d i}` as a circuit. -/
def polyIn {n : ℕ} (p : MvPolynomial (Fin n) R) (env : Fin n → AlgCircuit R K) :
    List (Fin n →₀ ℕ) → AlgCircuit R K
  | [] => .const 0
  | d :: l =>
      .add (.mul (.const (p.coeff d)) (monoIn env (fun i => d i) (List.finRange n)))
        (polyIn p env l)

theorem eval_polyIn {n : ℕ} (p : MvPolynomial (Fin n) R) (env : Fin n → AlgCircuit R K)
    (l : List (Fin n →₀ ℕ)) (x : Fin K → R) :
    (polyIn p env l).eval x
      = (l.map (fun d => p.coeff d * ∏ i, (env i).eval x ^ d i)).sum := by
  induction l with
  | nil => simp [polyIn, AlgCircuit.eval]
  | cons d l ih =>
    simp only [polyIn, AlgCircuit.eval, ih, List.map_cons, List.sum_cons, eval_monoIn]
    rw [Fin.prod_univ_def]

theorem size_polyIn_le {n : ℕ} (p : MvPolynomial (Fin n) R) {env : Fin n → AlgCircuit R K}
    (henv : ∀ i, (env i).size ≤ 1) (D : ℕ) (l : List (Fin n →₀ ℕ))
    (hd : ∀ d ∈ l, ∀ i, d i ≤ D) :
    (polyIn p env l).size ≤ l.length * (n * (2 * D + 2) + 4) + 1 := by
  induction l with
  | nil => simp [polyIn, AlgCircuit.size]
  | cons d l ih =>
    have h1 := size_monoIn_le henv (fun i => d i) D (hd d (by simp)) (List.finRange n)
    rw [List.length_finRange] at h1
    have h2 := ih (fun e he i => hd e (by simp [he]) i)
    simp only [polyIn, AlgCircuit.size, List.length_cons]
    have : (l.length + 1) * (n * (2 * D + 2) + 4) = l.length * (n * (2 * D + 2) + 4)
        + (n * (2 * D + 2) + 4) := by ring
    omega

/-- A circuit computing the polynomial `p`, with the circuits `env i` substituted for its
variables. -/
def polyCircuitIn {n : ℕ} (p : MvPolynomial (Fin n) R) (env : Fin n → AlgCircuit R K) :
    AlgCircuit R K :=
  polyIn p env p.support.toList

theorem eval_polyCircuitIn {n : ℕ} (p : MvPolynomial (Fin n) R) (env : Fin n → AlgCircuit R K)
    (x : Fin K → R) :
    (polyCircuitIn p env).eval x = MvPolynomial.eval (fun i => (env i).eval x) p := by
  rw [polyCircuitIn, eval_polyIn, MvPolynomial.eval_eq', ← Finset.sum_map_toList]

theorem size_polyCircuitIn_le {n : ℕ} (p : MvPolynomial (Fin n) R)
    {env : Fin n → AlgCircuit R K} (henv : ∀ i, (env i).size ≤ 1) (D : ℕ)
    (hD : ∀ d ∈ p.support, ∀ i, d i ≤ D) :
    (polyCircuitIn p env).size ≤ p.support.card * (n * (2 * D + 2) + 4) + 1 := by
  have hbound := size_polyIn_le p henv D p.support.toList (by
    intro d hd i
    exact hD d (by simpa using hd) i)
  have hlen : p.support.toList.length = p.support.card := by simp
  rw [hlen] at hbound
  exact hbound

end PolyCircuit

/-! ## The query points of `C_x` -/

/-- The query slots of `C_x`, before they are linearly ordered:

* `Sum.inl i` — the node value `p_i(x) = p(f_i, x)`, for `i = 0, …, m+1`;
* `Sum.inr (Sum.inl j)` — `p_0(ρ̂_j x) = p(f_0, ρ̂_j x)`, for `j < 6` (read by `R_1`);
* `Sum.inr (Sum.inr (Sum.inl (j, l)))` — `p_{j+1}(x[j ↦ h_l]) = p(f_{j+1}, x[j ↦ h_l])`
  (read by `R_{j+2}`);
* `Sum.inr (Sum.inr (Sum.inr ()))` — one unused slot, so that the total is exactly
  `gapPCSQueryCount m h`. -/
abbrev QueryIdx (m h : ℕ) : Type := Fin (m + 2) ⊕ Fin 6 ⊕ (Fin m × Fin h) ⊕ Unit

theorem card_queryIdx (m h : ℕ) : Fintype.card (QueryIdx m h) = gapPCSQueryCount m h := by
  simp [QueryIdx, gapPCSQueryCount]
  ring

end

/-- Number the node slots first, then the six matrix images, the coordinate-update
slots in row-major order, and finally the unused slot. -/
def queryIdxEquiv (m h : ℕ) : QueryIdx m h ≃ Fin (gapPCSQueryCount m h) := by
  let e₂ : ((Fin m × Fin h) ⊕ Unit) ≃ Fin (m * h + 1) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.ofUnique Unit (Fin 1))).trans
      finSumFinEquiv
  let e₁ : (Fin 6 ⊕ ((Fin m × Fin h) ⊕ Unit)) ≃ Fin (6 + (m * h + 1)) :=
    (Equiv.sumCongr (Equiv.refl _) e₂).trans finSumFinEquiv
  let e₀ : QueryIdx m h ≃ Fin ((m + 2) + (6 + (m * h + 1))) :=
    (Equiv.sumCongr (Equiv.refl _) e₁).trans finSumFinEquiv
  exact e₀.trans (finCongr (by dsimp [gapPCSQueryCount]; omega))

@[simp] theorem queryIdxEquiv_node (m h : ℕ) (i : Fin (m + 2)) :
    (queryIdxEquiv m h (Sum.inl i)).val = i.val := by
  simp [queryIdxEquiv]

@[simp] theorem queryIdxEquiv_matrix (m h : ℕ) (j : Fin 6) :
    (queryIdxEquiv m h (Sum.inr (Sum.inl j))).val = m + 2 + j.val := by
  simp [queryIdxEquiv]

@[simp] theorem queryIdxEquiv_update (m h : ℕ) (j : Fin m) (l : Fin h) :
    (queryIdxEquiv m h (Sum.inr (Sum.inr (Sum.inl (j, l))))).val =
      m + 2 + 6 + (l.val + h * j.val) := by
  simp [queryIdxEquiv]
  omega

@[simp] theorem queryIdxEquiv_unused (m h : ℕ) :
    (queryIdxEquiv m h (Sum.inr (Sum.inr (Sum.inr ())))).val =
      m + 2 + 6 + m * h := by
  simp [queryIdxEquiv]
  omega

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The point of `𝔽^{m+1}` queried at the slot `a`.  `fs i` is the paper's
`f_i` and `hs l` the paper's `h_{l+1}`. -/
def queryPoint (m h : ℕ) (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) :
    QueryIdx m h → (Fin (m + 1) → F)
  | Sum.inl i => Fin.cons (fs i) x
  | Sum.inr (Sum.inl j) => Fin.cons (fs 0) ((rhoHat j).mulVec x)
  | Sum.inr (Sum.inr (Sum.inl (j, l))) =>
      Fin.cons (fs j.castSucc.succ) (Function.update x j (hs l))
  | Sum.inr (Sum.inr (Sum.inr _)) => Fin.cons (fs 0) x

/-- The `k = gapPCSQueryCount m h` query points `x_1^{(x)}, …, x_k^{(x)}` of the constraint `C_x`,
in the order fixed by `queryIdxEquiv`. -/
def constraintQueryPoints (m h : ℕ) (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) :
    Fin (gapPCSQueryCount m h) → (Fin (m + 1) → F) :=
  fun i => queryPoint m h fs hs rhoHat x ((queryIdxEquiv m h).symm i)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem constraintQueryPoints_apply (m h : ℕ) (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F) (a : QueryIdx m h) :
    constraintQueryPoints m h fs hs rhoHat x (queryIdxEquiv m h a)
      = queryPoint m h fs hs rhoHat x a := by
  simp [constraintQueryPoints]

/-! ## The constraint `C_x` as a condition on the queried values -/

/-- The constraint `C_x` of Appendix B.2, phrased on the tuple `w` of queried values of the
bundled polynomial `p` (so `w (Sum.inl i)` is `p_i(x)`, etc.):

`p_{m+1}(x) = 0` and, for `i = 0, …, m`, `p_{i+1}(x) = R_{i+1}^{p_i}(x)`, where `R_1` is the
`ψ̂`-rule of Appendix B.1 and `R_{j+2}` the amplification rule of Appendix B.1. -/
def ConstraintHolds (m h : ℕ) (That : MvPolynomial (Fin m) F) (psiHat : MvPolynomial (Fin 7) F)
    (x : Fin m → F) (w : QueryIdx m h → F) : Prop :=
  w (Sum.inl (Fin.last (m + 1))) = 0 ∧
    ∀ i : Fin (m + 1), w (Sum.inl i.succ) =
      Fin.cases (motive := fun _ : Fin (m + 1) => F)
        (MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x That)
            (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) psiHat)
        (fun j : Fin m =>
          ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
        i

/-! ## The circuit -/

/-- The circuit input holding the value of `p` at the query slot `a`. -/
def queryVar (m h : ℕ) (a : QueryIdx m h) : AlgCircuit F (gapPCSQueryCount m h) :=
  .var (queryIdxEquiv m h a)

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem size_queryVar (m h : ℕ) (a : QueryIdx m h) :
    (queryVar (F := F) m h a).size = 1 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_queryVar (m h : ℕ) (a : QueryIdx m h) (w : QueryIdx m h → F) :
    (queryVar m h a).eval (fun i => w ((queryIdxEquiv m h).symm i)) = w a := by
  simp [queryVar, AlgCircuit.eval]

/-- `∑_{l ∈ ls} p_{j+1}(x[j ↦ h_l]) · x_j^{l+1}`, the right-hand side of the amplification rule
`R_{j+2}` (Appendix B.1). -/
def ampSumCircuit (m h : ℕ) (x : Fin m → F) (j : Fin m) :
    List (Fin h) → AlgCircuit F (gapPCSQueryCount m h)
  | [] => .const 0
  | l :: ls =>
      .add (.mul (queryVar m h (Sum.inr (Sum.inr (Sum.inl (j, l)))))
        (.const (x j ^ ((l : ℕ) + 1)))) (ampSumCircuit m h x j ls)

omit [Fintype F] [DecidableEq F] in
theorem eval_ampSumCircuit (m h : ℕ) (x : Fin m → F) (j : Fin m) (ls : List (Fin h))
    (w : QueryIdx m h → F) :
    (ampSumCircuit m h x j ls).eval (fun i => w ((queryIdxEquiv m h).symm i))
      = (ls.map (fun l => w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))).sum := by
  induction ls with
  | nil => simp [ampSumCircuit, AlgCircuit.eval]
  | cons l ls ih => simp [ampSumCircuit, AlgCircuit.eval, ih]

omit [Fintype F] [DecidableEq F] in
theorem size_ampSumCircuit (m h : ℕ) (x : Fin m → F) (j : Fin m) (ls : List (Fin h)) :
    (ampSumCircuit m h x j ls).size = 4 * ls.length + 1 := by
  induction ls with
  | nil => simp [ampSumCircuit, AlgCircuit.size]
  | cons l ls ih =>
    simp only [ampSumCircuit, AlgCircuit.size, size_queryVar, List.length_cons, ih]
    omega

/-- `ψ̂(T̂(x), p_0(ρ̂_1 x), …, p_0(ρ̂_6 x))`, the right-hand side of `R_1` (Appendix B.1). -/
def psiCircuit (m h : ℕ) (That : MvPolynomial (Fin m) F) (psiHat : MvPolynomial (Fin 7) F)
    (x : Fin m → F) : AlgCircuit F (gapPCSQueryCount m h) :=
  polyCircuitIn psiHat
    (Fin.cons (.const (MvPolynomial.eval x That))
      (fun j : Fin 6 => queryVar m h (Sum.inr (Sum.inl j))))

omit [Fintype F] [DecidableEq F] in
theorem eval_psiCircuit (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (w : QueryIdx m h → F) :
    (psiCircuit m h That psiHat x).eval (fun i => w ((queryIdxEquiv m h).symm i))
      = MvPolynomial.eval
          (Fin.cons (MvPolynomial.eval x That)
            (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) psiHat := by
  have hfun : (fun k : Fin 7 =>
      ((Fin.cons (AlgCircuit.const (MvPolynomial.eval x That))
        (fun j : Fin 6 => queryVar m h (Sum.inr (Sum.inl j))) :
          Fin 7 → AlgCircuit F (gapPCSQueryCount m h)) k).eval
          (fun i => w ((queryIdxEquiv m h).symm i)))
      = (Fin.cons (MvPolynomial.eval x That)
          (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [AlgCircuit.eval]
    · intro j; simp
  rw [psiCircuit, eval_polyCircuitIn, hfun]

omit [Fintype F] [DecidableEq F] in
theorem size_psiCircuit_le (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (D : ℕ)
    (hD : ∀ d ∈ psiHat.support, ∀ i, d i ≤ D) :
    (psiCircuit m h That psiHat x).size ≤ psiHat.support.card * (7 * (2 * D + 2) + 4) + 1 := by
  refine size_polyCircuitIn_le psiHat (fun k => ?_) D hD
  refine Fin.cases ?_ ?_ k
  · simp [AlgCircuit.size]
  · intro j; simp

/-- The residual `p_{i+1}(x) - R_{i+1}^{p_i}(x)` of the `i`-th conjunct of `C_x`. -/
def residStep (m h : ℕ) (That : MvPolynomial (Fin m) F) (psiHat : MvPolynomial (Fin 7) F)
    (x : Fin m → F) (i : Fin (m + 1)) : AlgCircuit F (gapPCSQueryCount m h) :=
  .add (queryVar m h (Sum.inl i.succ))
    (.mul (.const (-1))
      (Fin.cases (motive := fun _ : Fin (m + 1) => AlgCircuit F (gapPCSQueryCount m h))
        (psiCircuit m h That psiHat x)
        (fun j : Fin m => ampSumCircuit m h x j (List.finRange h)) i))

/-- The `m + 2` residuals of `C_x`: `p_{m+1}(x)`, and `p_{i+1}(x) - R_{i+1}^{p_i}(x)` for
`i = 0, …, m`.  `C_x` holds exactly when all of them vanish. -/
def constraintResiduals (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) :
    List (AlgCircuit F (gapPCSQueryCount m h)) :=
  queryVar m h (Sum.inl (Fin.last (m + 1))) ::
    (List.finRange (m + 1)).map (residStep m h That psiHat x)

/-- The Fermat indicator `1 - e^{q-1}`, which is `1` if `e = 0` and `0` otherwise (see errata 1 in
the module docstring: this is the AND-gadget the paper's size claim omits). -/
def zeroIndicator (K q : ℕ) (c : AlgCircuit F K) : AlgCircuit F K :=
  .add (.const 1) (.mul (.const (-1)) (.letIn c (powLastBin K (q - 1))))

theorem eval_zeroIndicator (K : ℕ) (c : AlgCircuit F K) (x : Fin K → F) :
    (zeroIndicator K (Fintype.card F) c).eval x = if c.eval x = 0 then 1 else 0 := by
  have hq : 1 ≤ Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  simp only [zeroIndicator, AlgCircuit.eval, eval_powLastBin, Fin.snoc_last]
  by_cases hc : c.eval x = 0
  · rw [ite_eq_left hc, hc, zero_pow (by omega)]
    ring
  · rw [ite_eq_right hc, FiniteField.pow_card_sub_one_eq_one _ hc]
    ring

/-- `∏ (1 - e^{q-1})` over the residuals: `1` if all of them vanish, `0` otherwise. -/
def allZeroCircuit (K q : ℕ) : List (AlgCircuit F K) → AlgCircuit F K
  | [] => .const 1
  | c :: cs => .mul (zeroIndicator K q c) (allZeroCircuit K q cs)

theorem eval_allZeroCircuit (K : ℕ) (l : List (AlgCircuit F K)) (x : Fin K → F) :
    (allZeroCircuit K (Fintype.card F) l).eval x
      = if ∀ c ∈ l, c.eval x = 0 then 1 else 0 := by
  induction l with
  | nil => simp [allZeroCircuit, AlgCircuit.eval]
  | cons c cs ih =>
    rw [allZeroCircuit, AlgCircuit.eval, eval_zeroIndicator, ih]
    by_cases hc : c.eval x = 0 <;> by_cases hcs : ∀ e ∈ cs, e.eval x = 0 <;>
      simp [hc, hcs]

/-- **The constraint circuit `C_x`**, as an algebraic circuit on the
`gapPCSQueryCount m h` queried values of the bundled polynomial `p`. -/
def gapPCSConstraintCircuit (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) :
    AlgCircuit F (gapPCSQueryCount m h) :=
  .add (.const 1)
    (.mul (.const (-1))
      (allZeroCircuit (gapPCSQueryCount m h) (Fintype.card F)
        (constraintResiduals m h That psiHat x)))

/-! ## Correctness -/

omit [Fintype F] [DecidableEq F] in
theorem eval_residStep (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (w : QueryIdx m h → F) (i : Fin (m + 1)) :
    (residStep m h That psiHat x i).eval (fun i => w ((queryIdxEquiv m h).symm i)) = 0
      ↔ w (Sum.inl i.succ) =
        Fin.cases (motive := fun _ : Fin (m + 1) => F)
          (MvPolynomial.eval
            (Fin.cons (MvPolynomial.eval x That)
              (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) psiHat)
          (fun j : Fin m =>
            ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
          i := by
  have key : (residStep m h That psiHat x i).eval (fun i => w ((queryIdxEquiv m h).symm i))
      = w (Sum.inl i.succ) -
        Fin.cases (motive := fun _ : Fin (m + 1) => F)
          (MvPolynomial.eval
            (Fin.cons (MvPolynomial.eval x That)
              (fun j : Fin 6 => w (Sum.inr (Sum.inl j))) : Fin 7 → F) psiHat)
          (fun j : Fin m =>
            ∑ l : Fin h, w (Sum.inr (Sum.inr (Sum.inl (j, l)))) * x j ^ ((l : ℕ) + 1))
          i := by
    refine Fin.cases ?_ ?_ i
    · simp only [residStep, AlgCircuit.eval, Fin.cases_zero, eval_queryVar, eval_psiCircuit]
      ring
    · intro j
      simp only [residStep, AlgCircuit.eval, Fin.cases_succ, eval_queryVar, eval_ampSumCircuit]
      rw [← Fin.sum_univ_def]
      ring
  rw [key, sub_eq_zero]

/-- **The constraint circuit computes `C_x`**: it outputs `0` exactly when every conjunct of
`C_x` holds. -/
theorem eval_gapPCSConstraintCircuit (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (w : QueryIdx m h → F) :
    (gapPCSConstraintCircuit m h That psiHat x).eval
        (fun i => w ((queryIdxEquiv m h).symm i)) = 0
      ↔ ConstraintHolds m h That psiHat x w := by
  set val : Fin (gapPCSQueryCount m h) → F := fun i => w ((queryIdxEquiv m h).symm i) with hval
  have hall : (∀ c ∈ constraintResiduals m h That psiHat x, c.eval val = 0)
      ↔ ConstraintHolds m h That psiHat x w := by
    constructor
    · intro hc
      refine ⟨?_, fun i => ?_⟩
      · have h0 := hc (queryVar m h (Sum.inl (Fin.last (m + 1))))
          (by simp [constraintResiduals])
        simpa [hval] using h0
      · have hmem : residStep m h That psiHat x i ∈ constraintResiduals m h That psiHat x := by
          simp [constraintResiduals]
        exact (eval_residStep m h That psiHat x w i).1 (hc _ hmem)
    · rintro ⟨h0, hstep⟩ c hc
      simp only [constraintResiduals, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨i, _, rfl⟩
      · simpa [hval] using h0
      · exact (eval_residStep m h That psiHat x w i).2 (hstep i)
  rw [gapPCSConstraintCircuit, AlgCircuit.eval, AlgCircuit.eval, AlgCircuit.eval,
    AlgCircuit.eval, eval_allZeroCircuit, ← hall]
  by_cases hc : ∀ c ∈ constraintResiduals m h That psiHat x, c.eval val = 0
  · rw [ite_eq_left hc]
    simpa using hc
  · rw [ite_eq_right hc]
    simpa using hc

/-! ## Size -/

omit [Fintype F] [DecidableEq F] in
theorem size_residStep_le (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (sψ : ℕ)
    (hpsi : (psiCircuit m h That psiHat x).size ≤ sψ) (i : Fin (m + 1)) :
    (residStep m h That psiHat x i).size ≤ sψ + 4 * h + 5 := by
  refine Fin.cases ?_ ?_ i
  · simp only [residStep, AlgCircuit.size, size_queryVar, Fin.cases_zero]
    omega
  · intro j
    simp only [residStep, AlgCircuit.size, size_queryVar, Fin.cases_succ,
      size_ampSumCircuit, List.length_finRange]
    omega

omit [Fintype F] [DecidableEq F] in
theorem size_allZeroCircuit_le (K q : ℕ) (l : List (AlgCircuit F K)) (s : ℕ)
    (hs : ∀ c ∈ l, c.size ≤ s) :
    (allZeroCircuit (F := F) K q l).size ≤ l.length * (s + 5 * Nat.log 2 (q - 1) + 11) + 1 := by
  induction l with
  | nil => simp [allZeroCircuit, AlgCircuit.size]
  | cons c cs ih =>
    have h1 : (zeroIndicator (F := F) K q c).size ≤ s + 5 * Nat.log 2 (q - 1) + 10 := by
      have hc := hs c (by simp)
      have hp := size_powLastBin_le (R := F) K (q - 1)
      simp only [zeroIndicator, AlgCircuit.size]
      omega
    have h2 := ih (fun e he => hs e (by simp [he]))
    simp only [allZeroCircuit, AlgCircuit.size, List.length_cons]
    have hring : (cs.length + 1) * (s + 5 * Nat.log 2 (q - 1) + 11)
        = cs.length * (s + 5 * Nat.log 2 (q - 1) + 11) + (s + 5 * Nat.log 2 (q - 1) + 11) := by
      ring
    omega

omit [DecidableEq F] in
/-- **The size of `C_x`'s circuit**: if every exponent in every monomial of `ψ̂` is at most `D`,
the circuit has size at most `gapPCSCircuitSizeBound m h |F| sψ` with
`sψ = |supp ψ̂| · (7(2D + 2) + 4) + 1`. This is the corrected size claim of Appendix B.2 (see
errata 1 and 2 in the module docstring). -/
theorem size_gapPCSConstraintCircuit_le (m h : ℕ) (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (x : Fin m → F) (D : ℕ)
    (hD : ∀ d ∈ psiHat.support, ∀ i, d i ≤ D) :
    (gapPCSConstraintCircuit m h That psiHat x).size
      ≤ gapPCSCircuitSizeBound m h (Fintype.card F)
          (psiHat.support.card * (7 * (2 * D + 2) + 4) + 1) := by
  set sψ := psiHat.support.card * (7 * (2 * D + 2) + 4) + 1 with hsψ
  have hpsi : (psiCircuit m h That psiHat x).size ≤ sψ :=
    size_psiCircuit_le m h That psiHat x D hD
  have hres : ∀ c ∈ constraintResiduals m h That psiHat x, c.size ≤ sψ + 4 * h + 5 := by
    intro c hc
    simp only [constraintResiduals, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, _, rfl⟩
    · simp only [size_queryVar]; omega
    · exact size_residStep_le m h That psiHat x sψ hpsi i
  have hlen : (constraintResiduals m h That psiHat x).length = m + 2 := by
    simp [constraintResiduals]
  have hA := size_allZeroCircuit_le (F := F) (gapPCSQueryCount m h) (Fintype.card F)
    (constraintResiduals m h That psiHat x) (sψ + 4 * h + 5) hres
  rw [hlen] at hA
  simp only [gapPCSConstraintCircuit, AlgCircuit.size, gapPCSCircuitSizeBound]
  have hexp : (m + 2) * (sψ + 4 * h + 5 + 5 * Nat.log 2 (Fintype.card F - 1) + 11)
      = (m + 2) * (sψ + 4 * h + 5 * Nat.log 2 (Fintype.card F - 1) + 16) := by ring
  omega

end

end
end PCP.HarshaSudan
