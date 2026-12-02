import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.CardIntervalMod
import PCP.Verifier.AsymptoticScale
import PCP.Verifier.ThreeSAT
import PCP.BSVW03.ShortPCP
import PCP.GoldreichSudan.ThreeProver
import PCP.GoldreichSudan.CorollaryA4.Schedule
import PCP.MRAlmostLinear.Curve.Interpolation
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import PCP.HarshaSudan.MIPVerifier
import PCP.HarshaSudan.RandomnessObstruction

/-!
# Appendix A: the Gap Polynomial-Constraint-Satisfaction Problem

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*,
> ECCC TR02-050 (2002).

This file formalizes Appendix A: the restricted "Gap Polynomial
Constraint Satisfaction Problem" `rGapPCS` (Definition A.1), the two parameter lemmas the paper
cites from Harsha--Sudan [15] (Lemma A.2, Lemma A.3), Corollary A.4's parameter arithmetic, and
the Corollary A.4 verifier used in §4.2.

## Formalization choices

* **Algebraic circuits.** Each constraint `Aⱼ` is represented by the de-Bruijn algebraic
  circuit model `PCP.BGHSV05.AlgCircuit F k`, and the instance records that every circuit has size
  at most `s`. Constraint satisfaction is defined by evaluating this circuit on the queried
  polynomial values. This is the circuit representation read by the Harsha--Sudan MIP
  (multi-prover interactive proof system).
* **`F` a field of size `q(n)`.** `F` is an explicit type parameter of `RGapPCSInstance`, carried
  together with `[Field F] [Fintype F]`; the field `card_eq : Fintype.card F = q` records "`F` is
  a field of size `q(n)`" literally.
* **Lemma A.2's reduction / Lemma A.3's MIP.** Lemma A.2 is the corrected Harsha--Sudan
  reduction built from `PCP.HarshaSudan.exists_gapPCS_reduction`; its statement retains the
  explicit finite-field tower and every degree/size hypothesis needed by the Harsha--Sudan
  construction.
  Lemma A.3 is proved from the formalized Harsha--Sudan plane-point theorem and the restricted
  Claim-12 analysis in this file. Its corrected statement names the concrete typed
  `rGapPCSModuloVerifier`, so the paper's exact first-prover question and answer carriers are
  visible while retaining the circuit-valued `RGapPCSInstance`/`IsYes`/`IsNo` input.
  There is no notion of "probabilistic polynomial time"; Lemma A.2's "length" is read off
  as the constraint count `t`. Lemma A.3's MIP is stated *per instance* rather than as a
  single family uniform in `n`, because Definition A.1 leaves the constraint count `t` -- and
  hence the paper's own instance-size parameter `N` -- unbounded even once `d,k,s ≤ b(n)` are
  fixed, so a single randomness/answer alphabet cardinality for all instances of a given `n` is
  not available.
* **"`poly(·)`" witnesses.** `IsPolyBounded` stands in for Lemma A.2/A.3's unspecified
  polynomials `p₁, p₂, p`. Corollary A.4's own `poly(m(n))`/`poly(b(n))` are instead taken as
  arbitrary `ℕ → ℕ` functions supplied directly to `corollary_A4`.

## Main definitions

* `LiesOnVariety` -- a family of points lying on a `2`-dimensional variety of
  degree `r`.
* `RGapPCSInstance`, `RGapPCSInstance.Satisfies`, `.IsYes`, `.IsNo` --
  Definition A.1's promise problem `rGapPCS_{ε,r,m,b,q}`.

## Main results

* `lemma_A2` -- corrected explicit reduction;
  `lemma_A3` -- corrected restricted-variety verifier, proved from the
  Harsha--Sudan plane-point theorem.
* `b_ge_log`, `b_div_m_pow_ge`, `firstProverSize_lt_ell`,
  `corollaryA4_parameterArithmetic` -- the arithmetic content of
  Corollary A.4.
* `corollary_A4` (in `PCP.GoldreichSudan.CorollaryA4.Family`) -- the family assembly from
  Lemmas A.2/A.3 and the quadratic finite-field schedule.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## `2`-dimensional varieties -/

/-- A set of `k` points `x₁,…,x_k ∈ F^m` lies on a `2`-dimensional variety of degree `r` if there
is a map `Q = (Q₁,…,Q_m) : F² → F^m`, each `Qᵢ` a bivariate polynomial of total degree at most
`r`, and points `y₁,…,y_k ∈ F²`, such that `xⱼ = Q(yⱼ)` for every `j`. -/
def LiesOnVariety {F : Type*} [Field F] {k m : ℕ} (r : ℕ) (x : Fin k → (Fin m → F)) : Prop :=
  ∃ Q : Fin m → MvPolynomial (Fin 2) F, (∀ i, (Q i).totalDegree ≤ r) ∧
    ∃ y : Fin k → (Fin 2 → F), ∀ j i, MvPolynomial.eval (y j) (Q i) = x j i

/-! ## Definition A.1: `rGapPCS` -/

/-- **Definition A.1**: an `rGapPCS_{ε,r,m,b,q}` instance
`(1^n, d, k, s, F; C₁,…,C_t)`. -/
structure RGapPCSInstance (F : Type*) [Field F] [Fintype F] (r m b q : ℕ) where
  /-- Degree bound `d ≤ b(n)`. -/
  d : ℕ
  d_le : d ≤ b
  /-- Constraint arity `k ≤ b(n)`. -/
  k : ℕ
  k_le : k ≤ b
  /-- Circuit-size parameter `s ≤ b(n)`. -/
  s : ℕ
  s_le : s ≤ b
  /-- `F` has `q(n)` elements. -/
  card_eq : Fintype.card F = q
  /-- Number of constraints `t`. -/
  t : ℕ
  /-- The algebraic constraint circuits `A₁,…,A_t`. -/
  A : Fin t → PCP.BGHSV05.AlgCircuit F k
  /-- Every constraint circuit has size at most the instance's circuit-size parameter `s`. -/
  A_size_le : ∀ j, (A j).size ≤ s
  /-- The variable names `x₁⁽ʲ⁾,…,x_k⁽ʲ⁾ ∈ F^m` for each constraint `j`. -/
  x : Fin t → Fin k → (Fin m → F)
  /-- Each constraint's variable names lie on a `2`-dimensional variety of degree `r`
  (explained further in GS Appendix A). -/
  variety : ∀ j, LiesOnVariety r (x j)

namespace RGapPCSInstance

variable {F : Type*} [Field F] [Fintype F] {r m b q : ℕ}

/-- Constraint `Cⱼ` is satisfied by `p`: `Aⱼ(p(x₁⁽ʲ⁾),…,p(x_k⁽ʲ⁾)) = 0`. -/
def Satisfies (I : RGapPCSInstance F r m b q) (p : MvPolynomial (Fin m) F) (j : Fin I.t) : Prop :=
  (I.A j).eval (fun i => MvPolynomial.eval (I.x j i) p) = 0

/-- **YES-instances**: some degree-`≤ d` polynomial satisfies every
constraint. -/
def IsYes (I : RGapPCSInstance F r m b q) : Prop :=
  ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ I.d ∧ ∀ j, I.Satisfies p j

/-- Number of constraints satisfied by `p`, used to state `IsNo`. -/
def satisfiedCount (I : RGapPCSInstance F r m b q) (p : MvPolynomial (Fin m) F) : ℕ :=
  haveI := Classical.decPred (I.Satisfies p)
  (Finset.univ.filter (I.Satisfies p)).card

/-- **NO-instances**: every degree-`≤ d` polynomial satisfies at most
`ε(n) · t` constraints. -/
def IsNo (ε : ℝ) (I : RGapPCSInstance F r m b q) : Prop :=
  ∀ p : MvPolynomial (Fin m) F, p.totalDegree ≤ I.d → (I.satisfiedCount p : ℝ) ≤ ε * I.t

/-- Forget only the restricted-variety certificate, retaining the circuit constraint
family used by the concrete Harsha--Sudan verifier. -/
def toSmallGapPCS (I : RGapPCSInstance F r m b q) :
    PCP.HarshaSudan.GapPCSInstance F m I.k I.s I.t where
  A := I.A
  A_size_le := I.A_size_le
  x := I.x

end RGapPCSInstance

/-! ## `poly(·)` witnesses -/

/-- Stand-in for "`p` is a polynomial" (`ℕ → ℕ`, eventually dominated by some `C·(n+2)^k`),
used for Lemma A.2's `p₁, p₂` and Lemma A.3's `p`. -/
def IsPolyBounded (p : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n, p n ≤ C * (n + 2) ^ k

/-! ## Lemma A.2 -/

/- **Lemma A.2** (Harsha--Sudan Appendix A/B).

The underlying Harsha--Sudan reduction is `PCP.HarshaSudan.exists_gapPCS_reduction`. It provides
a concrete de-Bruijn coloring problem, routing width `n'`, block dimension `mm`, an irreducible
binary polynomial and its root order, a field tower `AdjoinRoot p → H → F`, four distinct selector
tags in `H`, `mm+4` distinct bundling tags in `F`, and the exact degree, query-count,
circuit-size, and Schwartz-threshold inequalities. For each constraint point `x : F^(mm+2)`, its
query points are the family

```text
(f_i,x),  (f_0,ρ_j x),  (f_{a+2},x[a↦h]),  (f_0,x).
```

Soundness averages over the complete constraint grid `x`, and that average is kept until
Proposition 30 applies Schwartz--Zippel.

`lemma_A2` builds one `RGapPCSInstance F r (mm+3) b |F|` with exactly `|F|^(mm+2)` constraints,
preserves SAT completeness and UNSAT `ε`-soundness, and proves that every query family lies on a
two-dimensional variety of degree at most `r`. The steps are: form the polynomial-evolution
constraints of the reduction's `ColorArithmetization` and APPrime instance; compile them into
algebraic circuits and keep the circuits and their size bounds in `RGapPCSInstance`; show that the
query points are a union of `mm+9` affine lines; Lagrange-interpolate the line origins and
directions in the first variety coordinate, with the affine line parameter as the second
coordinate; transport YES directly; and convert the uniform satisfied-fraction bound to the raw
satisfied-count inequality for NO instances.

**Correction.** The printed statement below is false as a formal statement: it quantifies over
arbitrary `q : ℕ → ℕ` and concludes that a finite field of cardinality `q n` exists (take
`q n = 6`), and it omits the positivity assumptions of the source. Moreover GS's premise
`(b/m)^m ≥ n` does not imply Harsha--Sudan's routing premise after the constant-factor shrink
required by Lemma 29; this is the invalid absorption recorded in `PCP/HarshaSudan/ERRATA.md`
E167/A7. `lemma_A2` therefore states the explicit reduction given by the cited construction, with
the finite-field tower and routing parameters as inputs, instead of producing a field from `q`.

The printed asymptotic claim is:

> There exists a constant `c` and polynomials `p₁, p₂` such that for any collection of functions
> `ε, m, r, b, q, ℓ` such that `b(n) ≥ log n`, `(b(n)/m(n))^{m(n)} ≥ n`, `r(n) ≥ c·m(n)`,
> `q(n) ≥ (b(n)/ε(n))·p₁(m(n))`, and `ℓ(n) ≥ p₂(b(n))·q(n)^{m(n)}`, SAT reduces to
> `rGapPCS_{ε,r,m,b,q}` under `ℓ(n)`-length-preserving reductions.

No claim of probabilistic-polynomial-time computability is captured. -/

/-- The affine-line selector for the Harsha--Sudan constraint queries: the bundled node line,
six transformed-point lines, and one update line for each block coordinate. -/
abbrev HSQueryLine (m : ℕ) : Type := Unit ⊕ Fin 6 ⊕ Fin m

/-- The line containing a concrete Harsha--Sudan query slot. -/
def hsQueryLine {m h : ℕ} : PCP.HarshaSudan.QueryIdx m h → HSQueryLine m
  | Sum.inl _ => Sum.inl ()
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr (Sum.inl (j, _))) => Sum.inr (Sum.inr j)
  | Sum.inr (Sum.inr (Sum.inr _)) => Sum.inl ()

/-- The affine parameter of a concrete Harsha--Sudan query on its selected line. -/
def hsQueryParam {F : Type*} [Field F] {m h : ℕ} (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (x : Fin m → F) : PCP.HarshaSudan.QueryIdx m h → F
  | Sum.inl i => fs i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl (j, l))) => hs l - x j
  | Sum.inr (Sum.inr (Sum.inr _)) => fs 0

/-- The origin of each affine line in the Harsha--Sudan query family. -/
def hsQueryLineBase {F : Type*} [Field F] (m : ℕ) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (x : Fin m → F) : HSQueryLine m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 0 x
  | Sum.inr (Sum.inl j) => Fin.cons (fs 0) ((rhoHat j).mulVec x)
  | Sum.inr (Sum.inr j) => Fin.cons (fs j.castSucc.succ) x

/-- The direction of each affine line in the Harsha--Sudan query family. -/
def hsQueryLineDirection {F : Type*} [Field F] (m : ℕ) :
    HSQueryLine m → (Fin (m + 1) → F)
  | Sum.inl _ => Fin.cons 1 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr j) => Fin.cons 0 (fun k => if k = j then 1 else 0)

/-- The exact affine-line decomposition of every query used by the Harsha--Sudan constraint
circuit. This is the first geometric step in restricting the resulting GapPCS instance. -/
theorem hsQueryPoint_eq_line {F : Type*} [Field F] (m h : ℕ)
    (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (a : PCP.HarshaSudan.QueryIdx m h) :
    PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a =
      hsQueryLineBase m fs rhoHat x (hsQueryLine a) +
        hsQueryParam fs hs x a • hsQueryLineDirection m (hsQueryLine a) := by
  funext z
  refine Fin.cases ?_ (fun k => ?_) z
  · rcases a with i | j
    · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
        hsQueryParam, hsQueryLineDirection]
    · rcases j with j | jl
      · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
          hsQueryParam, hsQueryLineDirection]
      · rcases jl with jl | u
        · rcases jl with ⟨j, l⟩
          simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
            hsQueryParam, hsQueryLineDirection]
        · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
            hsQueryParam, hsQueryLineDirection]
  · rcases a with i | j
    · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
        hsQueryParam, hsQueryLineDirection]
    · rcases j with j | jl
      · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
          hsQueryParam, hsQueryLineDirection]
      · rcases jl with jl | u
        · rcases jl with ⟨j, l⟩
          by_cases hk : k = j
          · subst k
            simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
              hsQueryParam, hsQueryLineDirection]
          · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
              hsQueryParam, hsQueryLineDirection, hk]
        · simp [PCP.HarshaSudan.queryPoint, hsQueryLineBase, hsQueryLine,
            hsQueryParam, hsQueryLineDirection]

/-- The Harsha--Sudan constraint query set lies on the two-dimensional variety
`Q(u,v) = B(u) + v D(u)`. The first coordinate injectively labels its `m+7` affine lines;
the second is the explicit line parameter from `hsQueryParam`. -/
theorem hsConstraintQueryPoints_liesOnVariety
    {F : Type*} [Field F] [Fintype F] (m h r : ℕ)
    (fs : Fin (m + 2) → F) (hs : Fin h → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (x : Fin m → F)
    (hcard : m + 7 ≤ Fintype.card F) (hr : m + 7 ≤ r) :
    LiesOnVariety r (PCP.HarshaSudan.constraintQueryPoints m h fs hs rhoHat x) := by
  have hlinecard : Fintype.card (HSQueryLine m) ≤ Fintype.card F := by
    simpa only [HSQueryLine, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] using
      (show 1 + (6 + m) ≤ Fintype.card F by omega)
  let lineTag : HSQueryLine m ↪ F :=
    (Function.Embedding.nonempty_of_card_le hlinecard).some
  let origin : Fin (m + 1) → MvPolynomial (Fin 1) F := fun i =>
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial Finset.univ lineTag
      (hsQueryLineBase m fs rhoHat x) i
  let direction : Fin (m + 1) → MvPolynomial (Fin 1) F := fun i =>
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial Finset.univ lineTag
      (hsQueryLineDirection m) i
  let Q : Fin (m + 1) → MvPolynomial (Fin 2) F := fun i =>
    MvPolynomial.rename Fin.castSucc (origin i) +
      MvPolynomial.X (Fin.last 1) * MvPolynomial.rename Fin.castSucc (direction i)
  let y : Fin (PCP.HarshaSudan.gapPCSQueryCount m h) → (Fin 2 → F) := fun j =>
    let a := (PCP.HarshaSudan.queryIdxEquiv m h).symm j
    Fin.cons (lineTag (hsQueryLine a)) (fun _ => hsQueryParam fs hs x a)
  refine ⟨Q, ?_, y, ?_⟩
  · intro i
    have ho : (origin i).totalDegree ≤ 6 + m := by
      simpa only [origin, Finset.card_univ, HSQueryLine, Fintype.card_sum,
        Fintype.card_unit, Fintype.card_fin, Nat.add_sub_cancel_left] using
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
          Finset.univ lineTag (hsQueryLineBase m fs rhoHat x) lineTag.injective.injOn i)
    have hd : (direction i).totalDegree ≤ 6 + m := by
      simpa only [direction, Finset.card_univ, HSQueryLine, Fintype.card_sum,
        Fintype.card_unit, Fintype.card_fin, Nat.add_sub_cancel_left] using
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
          Finset.univ lineTag (hsQueryLineDirection m) lineTag.injective.injOn i)
    dsimp only [Q]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_rename_le Fin.castSucc (origin i)).trans
        (ho.trans (by omega))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X (Fin.last 1) :
          MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
        simp
      have hdr : (MvPolynomial.rename Fin.castSucc (direction i)).totalDegree ≤ 6 + m :=
        (MvPolynomial.totalDegree_rename_le Fin.castSucc (direction i)).trans hd
      exact (Nat.add_le_add hx hdr).trans (by omega)
  · intro j i
    let a := (PCP.HarshaSudan.queryIdxEquiv m h).symm j
    have hbase :=
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_eval_node
        Finset.univ lineTag (hsQueryLineBase m fs rhoHat x)
        lineTag.injective.injOn (Finset.mem_univ (hsQueryLine a)) i
    have hdir :=
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_eval_node
        Finset.univ lineTag (hsQueryLineDirection m)
        lineTag.injective.injOn (Finset.mem_univ (hsQueryLine a)) i
    change MvPolynomial.eval (y j) (Q i) =
      PCP.HarshaSudan.queryPoint m h fs hs rhoHat x a i
    rw [hsQueryPoint_eq_line m h fs hs rhoHat x a]
    change MvPolynomial.eval (y j) (Q i) =
      hsQueryLineBase m fs rhoHat x (hsQueryLine a) i +
        hsQueryParam fs hs x a * hsQueryLineDirection m (hsQueryLine a) i
    simp only [Q, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    have hy0 : y j ∘ Fin.castSucc = fun _ : Fin 1 => lineTag (hsQueryLine a) := by
      funext z
      fin_cases z
      simp [y, a]
    have hy1 : y j (Fin.last 1) = hsQueryParam fs hs x a := by
      simp [y, a]
    rw [hy0, hy1]
    simp only [origin, direction]
    rw [hbase, hdir]

/-- **Corrected explicit Lemma A.2 reduction.** This retains the full parameter and finite-field
tower of `PCP.HarshaSudan.exists_gapPCS_reduction`, but returns the concrete restricted instance
rather than hiding its query family behind an existential `GapPCSInstance`. The only additional
hypothesis is the paper's geometric degree requirement `mm+9 ≤ r`. -/
theorem lemma_A2 :
    ∃ (P : PCP.HarshaSudan.DeBruijnColorProblem) (C cpsi : ℕ), 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ phi : PCP.SizedThreeSAT n,
        ∀ (n' : ℕ) (_ : NeZero n'), C * n ≤ 2 ^ n' →
          ∀ (mm : ℕ) (_ : NeZero mm), mm ∣ n' →
            ∀ p : Polynomial (ZMod 2), p.Monic → Irreducible p →
              p.natDegree = n' / mm → 5 * n' < orderOf (AdjoinRoot.root p) →
              ∀ (H : Type) [Field H] [Fintype H] [DecidableEq H],
                ∀ iotaRoot : AdjoinRoot p →+* H,
                  Fintype.card P.C₁ + Fintype.card P.C₂ ≤ Fintype.card H →
                  ∀ tag : Fin 4 → H, Function.Injective tag →
                    ∃ CA : PCP.HarshaSudan.ColorArithmetization P H, CA.deg + 4 ≤ cpsi ∧
                      ∃ TH : (Fin (mm + 1) → H) → H,
                        (PCP.sizedThreeSATSatisfiable phi ↔
                          (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
                            (iotaRoot (AdjoinRoot.root p)) (5 * n')).Accepts) ∧
                        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
                          ∀ iota : H →+* F, ∀ fs : Fin (mm + 4) → F,
                            Function.Injective fs → ∀ (b : ℕ) (epsilon : ℝ) (r : ℕ),
                              (CA.deg + 5) * (mm + 2) * Fintype.card H <
                                  Fintype.card F →
                              PCP.HarshaSudan.apPrimeBundleDegree
                                  (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
                                    (iotaRoot (AdjoinRoot.root p)) (5 * n')) ≤ b →
                              PCP.HarshaSudan.gapPCSQueryCount (mm + 2)
                                  (Fintype.card H) ≤ b →
                              PCP.HarshaSudan.apPrimeGapPCSSize iota
                                  (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
                                    (iotaRoot (AdjoinRoot.root p)) (5 * n')) ≤ b →
                              ((PCP.HarshaSudan.apPrimeUniformThreshold
                                  (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
                                    (iotaRoot (AdjoinRoot.root p)) (5 * n'))
                                  (PCP.HarshaSudan.apPrimeBundleDegree
                                    (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
                                      (iotaRoot (AdjoinRoot.root p)) (5 * n'))) : ℕ) : ℝ) /
                                  (Fintype.card F : ℝ) ≤ epsilon →
                              mm + 9 ≤ r →
                              ∃ J : RGapPCSInstance F r (mm + 3) b (Fintype.card F),
                                0 < J.d ∧
                                J.t = Fintype.card F ^ (mm + 2) ∧
                                (PCP.sizedThreeSATSatisfiable phi → J.IsYes) ∧
                                (¬ PCP.sizedThreeSATSatisfiable phi →
                                  J.IsNo epsilon) := by
  classical
  refine ⟨PCP.HarshaSudan.booleanRuleColorProblem, 40,
    4 * (Fintype.card _root_.PCP.HarshaSudan.booleanRuleColorProblem.C₁ +
      Fintype.card _root_.PCP.HarshaSudan.booleanRuleColorProblem.C₂) + 5, by norm_num, ?_⟩
  intro n hn phi n' hn' hcapacity
  intro mm hmm hdvd p hmonic hirr hpdeg hord H _ _ _ iotaRoot hcard tag htag
  let k := n' / mm
  have hmk : mm * k = n' := Nat.mul_div_cancel' hdvd
  have hk : 0 < k := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn'.out) hdvd)
    (Nat.pos_of_ne_zero hmm.out)
  letI : NeZero k := ⟨hk.ne'⟩
  letI : NeZero (mm * k) := by rw [hmk]; exact hn'
  have hcapacity' : 40 * n ≤ 2 ^ (mm * k) := by simpa [hmk] using hcapacity
  have hord' : 5 * (mm * k) < orderOf (AdjoinRoot.root p) := by
    simpa [hmk] using hord
  obtain ⟨CA, hdegCA'⟩ := PCP.HarshaSudan.exists_colorArithmetization
    PCP.HarshaSudan.booleanRuleColorProblem H hcard
  have hdegCA : CA.deg + 4 ≤
      4 * (Fintype.card _root_.PCP.HarshaSudan.booleanRuleColorProblem.C₁ +
        Fintype.card _root_.PCP.HarshaSudan.booleanRuleColorProblem.C₂) + 5 := by omega
  let T := PCP.HarshaSudan.frontierThreeSATColorTable phi (mm * k) hcapacity'
  let TH := PCP.HarshaSudan.colorAPPrimeSourceTable PCP.HarshaSudan.booleanRuleColorProblem
    none T p H iotaRoot CA
  have hrest := PCP.HarshaSudan.exists_frontierGapPCS_reduction n hn phi mm k hmm
    inferInstance inferInstance hcapacity' p hmonic hirr hpdeg hord' H iotaRoot CA tag htag
  have hsat : PCP.sizedThreeSATSatisfiable phi ↔
      (PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
        (iotaRoot (AdjoinRoot.root p)) (5 * n')).Accepts := by
    simpa [TH, T, hmk] using hrest.1
  refine ⟨CA, hdegCA, TH, hsat, ?_⟩
  intro F _ _ _ iota fs hfs b epsilon r hq hdb hkb hsb hepsilon hr
  obtain ⟨hdpos, hd, hk, hs, hyes, hno⟩ :=
    hrest.2 F iota fs (PCP.HarshaSudan.pointEquiv (mm + 2) F)
      (PCP.HarshaSudan.gridEnum iota) hfs b epsilon
      (by simpa [hmk] using hq) (by simpa [TH, hmk] using hdb) hkb
      (by simpa [TH, hmk] using hsb) (by simpa [TH, hmk] using hepsilon)
  let I := PCP.HarshaSudan.colorAPPrimeInstance TH tag CA
    (iotaRoot (AdjoinRoot.root p)) (5 * n')
  let Jsmall := PCP.HarshaSudan.apPrimeGapPCSInstance iota I fs
    (PCP.HarshaSudan.pointEquiv (mm + 2) F) (PCP.HarshaSudan.gridEnum iota)
  have hHcard : 4 ≤ Fintype.card H := by
    simpa using Fintype.card_le_of_injective tag htag
  have hproduct :
      5 * (mm + 2) * 4 ≤ (CA.deg + 5) * (mm + 2) * Fintype.card H := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hHcard
  have hlineCard : mm + 9 ≤ Fintype.card F := by
    have hlower : mm + 9 ≤ 5 * (mm + 2) * 4 := by omega
    exact (hlower.trans hproduct).trans (Nat.le_of_lt hq)
  have hvariety : ∀ j, LiesOnVariety r (Jsmall.x j) := by
    intro j
    change LiesOnVariety r
      (PCP.HarshaSudan.constraintQueryPoints (mm + 2) (PCP.HarshaSudan.gridOf iota).card fs
        (PCP.HarshaSudan.apGridEnumVal iota) (PCP.HarshaSudan.apPrimeQueryRhoHat iota I)
        ((PCP.HarshaSudan.pointEquiv (mm + 2) F).symm j))
    exact hsConstraintQueryPoints_liesOnVariety
      (mm + 2) (PCP.HarshaSudan.gridOf iota).card r fs (PCP.HarshaSudan.apGridEnumVal iota)
      (PCP.HarshaSudan.apPrimeQueryRhoHat iota I)
      ((PCP.HarshaSudan.pointEquiv (mm + 2) F).symm j)
      (by omega) (by omega)
  let J : RGapPCSInstance F r (mm + 3) b (Fintype.card F) := {
    d := PCP.HarshaSudan.apPrimeBundleDegree I
    d_le := hd
    k := PCP.HarshaSudan.gapPCSQueryCount (mm + 2) (PCP.HarshaSudan.gridOf iota).card
    k_le := hk
    s := PCP.HarshaSudan.apPrimeGapPCSSize iota I
    s_le := hs
    card_eq := rfl
    t := Fintype.card F ^ (mm + 2)
    A := Jsmall.A
    A_size_le := Jsmall.A_size_le
    x := Jsmall.x
    variety := hvariety
  }
  have hyesEquiv :
      Jsmall.IsYes (PCP.HarshaSudan.apPrimeBundleDegree I) ↔ J.IsYes := by
    rfl
  have htNat : 0 < Fintype.card F ^ (mm + 2) := by
    positivity
  have hfilter (poly : MvPolynomial (Fin (mm + 3)) F) :
      (Finset.univ.filter (Jsmall.SatisfiesAt poly)).card =
        (Finset.univ.filter (J.Satisfies poly)).card := by
    congr 1
  have hnoEquiv :
      Jsmall.IsNo (PCP.HarshaSudan.apPrimeBundleDegree I) epsilon ↔ J.IsNo epsilon := by
    constructor
    · intro hsmall poly hpoly
      have hfrac := hsmall poly hpoly
      rw [PCP.HarshaSudan.GapPCSInstance.satisfiedFraction,
        Probability.eventProb_eq_filter_card_div, Fintype.card_fin, hfilter poly] at hfrac
      have hfrac' :
          ((Finset.univ.filter (J.Satisfies poly)).card : ℝ) /
              ((Fintype.card F ^ (mm + 2) : ℕ) : ℝ) ≤ epsilon := by
        simpa only [Nat.add_assoc] using hfrac
      have ht : 0 < ((Fintype.card F ^ (mm + 2) : ℕ) : ℝ) := by
        exact_mod_cast htNat
      exact (div_le_iff₀ ht).mp hfrac'
    · intro hrestricted poly hpoly
      have hcount := hrestricted poly hpoly
      have hcount' : ((Finset.univ.filter (J.Satisfies poly)).card : ℝ) ≤
          epsilon * ((Fintype.card F ^ (mm + 2) : ℕ) : ℝ) := by
        simpa only [RGapPCSInstance.satisfiedCount, J] using hcount
      rw [PCP.HarshaSudan.GapPCSInstance.satisfiedFraction,
        Probability.eventProb_eq_filter_card_div, Fintype.card_fin, hfilter poly]
      have ht : 0 < ((Fintype.card F ^ (mm + 2) : ℕ) : ℝ) := by
        exact_mod_cast htNat
      exact (div_le_iff₀ ht).mpr hcount'
  refine ⟨J, hdpos, rfl, ?_, ?_⟩
  · exact fun hphi => hyesEquiv.mp (hyes hphi)
  · exact fun hnphi => hnoEquiv.mp (hno hnphi)

/-! ### The certified restricted-variety verifier used by corrected Lemma A.3 -/

/-- The complete Harsha--Sudan plane sample, a three-coordinate variety point, and an independent
binary constraint selector. -/
abbrev RGapPCSModuloRand (F : Type*) [Field F] (m selectorBits : ℕ) : Type _ :=
  PCP.HarshaSudan.FullMIPRand F m 3 × Fin (2 ^ selectorBits)

/-- The concrete modulo selector on a nonempty constraint family. -/
def rGapPCSModuloIndex {F : Type*} [Field F] [Fintype F] {r m b q : ℕ}
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (selectorBits : ℕ)
    (R : RGapPCSModuloRand F m selectorBits) : Fin I.t :=
  ⟨R.2.val % I.t, Nat.mod_lt _ ht⟩

/-- The number of binary selector values having one prescribed residue is the standard natural
congruence count on `[0,M)`. -/
theorem fin_filter_mod_eq_card {M t : ℕ} (j : Fin t) :
    (Finset.univ.filter (fun u : Fin M => u.val % t = j.val)).card =
      Nat.count (fun x => x ≡ j.val [MOD t]) M := by
  classical
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun u _ => u.val)
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr u.isLt,
      hu'.2.trans (Nat.mod_eq_of_lt j.isLt).symm⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    exact Fin.ext heq
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    refine ⟨⟨x, Finset.mem_range.mp hx'.1⟩, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change x % t = j.val
      have hxmod : x % t = j.val % t := hx'.2
      exact hxmod.trans (Nat.mod_eq_of_lt j.isLt)

/-- A fixed residue class modulo `t` occupies at most `M/t+1` points of `Fin M`. -/
theorem fin_mod_fibre_eventProb_le {M t : ℕ} (ht : 0 < t) (j : Fin t) :
    Probability.eventProb (fun u : Fin M => u.val % t = j.val) ≤
      ((M / t + 1 : ℕ) : ℝ) / (M : ℝ) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div, Fintype.card_fin,
    Finset.filter_congr_decidable]
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  rw [fin_filter_mod_eq_card (M := M) j, Nat.count_modEq_card M ht j.val]
  split_ifs <;> omega

/-- Exact quotient/remainder splitting of a binary selector when the modulus divides the tape
size.  The second coordinate is the constraint selected by reduction modulo the modulus. -/
def finModSplitEquiv {M t : ℕ} (hdiv : t ∣ M) :
    Fin M ≃ Fin (M / t) × Fin t :=
  (finCongr (Nat.div_mul_cancel hdiv).symm).trans finProdFinEquiv.symm

theorem finModSplitEquiv_snd {M t : ℕ} (ht : 0 < t)
    (hdiv : t ∣ M) (u : Fin M) :
    (finModSplitEquiv hdiv u).2 =
      ⟨u.val % t, Nat.mod_lt _ ht⟩ := by
  apply Fin.ext
  simp [finModSplitEquiv, finProdFinEquiv]

/-- At the A.2 specialization both the field size and constraint count are powers of two, so
the ceiling-log selector tape has exactly the requested size. -/
theorem selectorTape_eq_mul_of_powers {t q f u : ℕ}
    (hq : q = 2 ^ f) (ht : t = q ^ u) :
    2 ^ Nat.clog 2 (t * q) = t * q := by
  subst q
  subst t
  rw [← pow_succ, ← pow_mul, Nat.clog_pow 2 (f * (u + 1)) (by norm_num)]

theorem selector_dvd_tape_of_powers {t q f u : ℕ}
    (hq : q = 2 ^ f) (ht : t = q ^ u) :
    t ∣ 2 ^ Nat.clog 2 (t * q) := by
  rw [selectorTape_eq_mul_of_powers hq ht]
  exact dvd_mul_right t q

/-- A modulo-`t` selector from `Fin M` differs from the uniform distribution on any set of
constraints by at most `t/M`. The discrepancy is paid once for the whole set. -/
theorem fin_mod_mem_eventProb_le {M t : ℕ} (hM : 0 < M) (ht : 0 < t)
    (B : Finset (Fin t)) :
    Probability.eventProb (fun u : Fin M =>
        (⟨u.val % t, Nat.mod_lt _ ht⟩ : Fin t) ∈ B) ≤
      Probability.eventProb (fun j : Fin t => j ∈ B) + (t : ℝ) / (M : ℝ) := by
  classical
  have hunion :
      Probability.eventProb (fun u : Fin M =>
          (⟨u.val % t, Nat.mod_lt _ ht⟩ : Fin t) ∈ B) ≤
        ∑ j ∈ B, Probability.eventProb (fun u : Fin M => u.val % t = j.val) := by
    refine (Probability.eventProb_mono (fun u hu => ?_)).trans
      (PCP.HarshaSudan.eventProb_exists_mem_le_sum_finset B
        (fun (j : Fin t) (u : Fin M) => u.val % t = j.val))
    exact ⟨⟨u.val % t, Nat.mod_lt _ ht⟩, hu, rfl⟩
  have hsum :
      (∑ j ∈ B, Probability.eventProb (fun u : Fin M => u.val % t = j.val)) ≤
        ∑ _j ∈ B, ((M / t + 1 : ℕ) : ℝ) / (M : ℝ) :=
    Finset.sum_le_sum (fun j _ => fin_mod_fibre_eventProb_le ht j)
  have hprobB : Probability.eventProb (fun j : Fin t => j ∈ B) =
      (B.card : ℝ) / (t : ℝ) := by
    rw [Probability.eventProb_eq_filter_card_div, Fintype.card_fin,
      Finset.filter_congr_decidable]
    congr 1
    norm_cast
    simp
  have hfloor : ((M / t : ℕ) : ℝ) ≤ (M : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast ht)]
    exact_mod_cast Nat.div_mul_le_self M t
  have hBcard : (B.card : ℝ) ≤ (t : ℝ) := by
    have hcardNat := Finset.card_le_card (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_fin] at hcardNat
    exact_mod_cast hcardNat
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  calc
    Probability.eventProb (fun u : Fin M =>
        (⟨u.val % t, Nat.mod_lt _ ht⟩ : Fin t) ∈ B) ≤
      ∑ j ∈ B, Probability.eventProb (fun u : Fin M => u.val % t = j.val) := hunion
    _ ≤ ∑ _j ∈ B, ((M / t + 1 : ℕ) : ℝ) / (M : ℝ) := hsum
    _ = (B.card : ℝ) * (((M / t : ℕ) : ℝ) + 1) / (M : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (B.card : ℝ) * ((M : ℝ) / (t : ℝ) + 1) / (M : ℝ) := by
      gcongr
    _ = (B.card : ℝ) / (t : ℝ) + (B.card : ℝ) / (M : ℝ) := by
      field_simp
    _ ≤ (B.card : ℝ) / (t : ℝ) + (t : ℝ) / (M : ℝ) := by
      gcongr
    _ = Probability.eventProb (fun j : Fin t => j ∈ B) + (t : ℝ) / (M : ℝ) := by
      rw [hprobB]

/-- The certified degree-`r` bivariate map through constraint `j`'s query points. -/
noncomputable def rGapPCSBaseVariety {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t) :
    Fin m → MvPolynomial (Fin 2) F :=
  Classical.choose (I.variety j)

/-- The certified parameters at which the base variety gives the constraint query points. -/
noncomputable def rGapPCSBaseNode {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t) :
    Fin I.k → (Fin 2 → F) :=
  Classical.choose (Classical.choose_spec (I.variety j)).2

theorem rGapPCSBaseVariety_degreeLE {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t) (i : Fin m) :
    (rGapPCSBaseVariety I j i).totalDegree ≤ r :=
  (Classical.choose_spec (I.variety j)).1 i

theorem rGapPCSBaseVariety_eval_node {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (u : Fin I.k) (i : Fin m) :
    MvPolynomial.eval (rGapPCSBaseNode I j u) (rGapPCSBaseVariety I j i) = I.x j u i :=
  Classical.choose_spec (Classical.choose_spec (I.variety j)).2 u i

/-- Lift a bivariate polynomial to coordinates `1,2` of a three-variable polynomial. -/
def rGapPCSLift {F : Type*} [Field F] (P : MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.rename Fin.succ P

/-- The fixed vanishing factor `Z(t,u,v)=t-1`. -/
def rGapPCSVanishing {F : Type*} [Field F] : MvPolynomial (Fin 3) F :=
  MvPolynomial.X 0 - MvPolynomial.C 1

/-- Constraint node `(1,y_j)` in the lifted three-dimensional parameter space. -/
def rGapPCSLiftedNode {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t) (u : Fin I.k) :
    Fin 3 → F :=
  Fin.cons 1 (rGapPCSBaseNode I j u)

/-- The certified restricted variety with its anchoring coefficient exposed:
`V_alpha(t,u,v) = Q(u,v) + alpha * (t-1)`.  This is the fixed variety that remains after the
Harsha--Sudan Event-3 change of variables. -/
def rGapPCSStaticVariety {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (alpha : Fin m → F) : Fin m → MvPolynomial (Fin 3) F :=
  fun i => rGapPCSLift (rGapPCSBaseVariety I j i) +
    MvPolynomial.C (alpha i) * rGapPCSVanishing

theorem rGapPCSStaticVariety_degreeLE {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (hr : 1 ≤ r)
    (j : Fin I.t) (alpha : Fin m → F) :
    PCP.HarshaSudan.Variety.DegreeLE (rGapPCSStaticVariety I j alpha) r := by
  intro i
  unfold rGapPCSStaticVariety
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans
      (rGapPCSBaseVariety_degreeLE I j i)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simpa using hr)

/-- At a fixed off-slice parameter `z`, sending a desired point `x` to the unique coefficient
`alpha` for which `rGapPCSStaticVariety I j alpha` takes value `x` at `z` is an affine
equivalence. -/
def rGapPCSPointToAnchorEquiv {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (z : Fin 3 → F) (hoff : z 0 ≠ 1) : (Fin m → F) ≃ (Fin m → F) where
  toFun x := fun i =>
    (x i - MvPolynomial.eval z (rGapPCSLift (rGapPCSBaseVariety I j i))) / (z 0 - 1)
  invFun alpha := fun i =>
    MvPolynomial.eval z (rGapPCSLift (rGapPCSBaseVariety I j i)) +
      alpha i * (z 0 - 1)
  left_inv x := by
    funext i
    dsimp
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hoff)]
    ring
  right_inv alpha := by
    funext i
    dsimp
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hoff)]

theorem rGapPCSStaticVariety_eval_anchor {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (z : Fin 3 → F) (hoff : z 0 ≠ 1) (x : Fin m → F) :
    (fun i => MvPolynomial.eval z
      (rGapPCSStaticVariety I j (rGapPCSPointToAnchorEquiv I j z hoff x) i)) = x := by
  funext i
  simp only [rGapPCSStaticVariety, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, rGapPCSVanishing, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    rGapPCSPointToAnchorEquiv]
  change MvPolynomial.eval z (rGapPCSLift (rGapPCSBaseVariety I j i)) +
      ((x i - MvPolynomial.eval z (rGapPCSLift (rGapPCSBaseVariety I j i))) /
        (z 0 - 1)) * (z 0 - 1) = x i
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hoff)]
  ring

theorem rGapPCSStaticVariety_eval_node {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (alpha : Fin m → F) (u : Fin I.k) (i : Fin m) :
    MvPolynomial.eval (rGapPCSLiftedNode I j u) (rGapPCSStaticVariety I j alpha i) =
      I.x j u i := by
  simp [rGapPCSStaticVariety, rGapPCSLiftedNode, rGapPCSLift, rGapPCSVanishing,
    MvPolynomial.eval_rename, rGapPCSBaseVariety_eval_node]

/-- The sampled point shared by the point, plane, and restricted-variety checks. -/
def rGapPCSPoint {F : Type*} [Field F] {m selectorBits : ℕ}
    (R : RGapPCSModuloRand F m selectorBits) : Fin m → F :=
  R.1.1.1.pointAt R.1.1.2

/-- With the selector, directions, plane parameter, and variety point fixed, first translate the
plane basepoint to the tested point and then to the unique restricted-variety coefficient. -/
def rGapPCSPlaneBaseToAnchorEquiv {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (planeB planeC : Fin m → F) (u : Fin 2 → F) (z : Fin 3 → F)
    (hoff : z 0 ≠ 1) : (Fin m → F) ≃ (Fin m → F) :=
  (PCP.HarshaSudan.planeBaseToPointEquiv planeB planeC u).trans
    (rGapPCSPointToAnchorEquiv I j z hoff)

/-- All modulo-verifier randomness except the plane basepoint, in the order needed by the
Event-3 fibre argument. -/
abbrev RGapPCSModuloTail (F : Type*) [Field F] (m selectorBits : ℕ) : Type _ :=
  (Fin m → F) × (Fin m → F) × (Fin 2 → F) × (Fin 3 → F) × Fin (2 ^ selectorBits)

/-- Reassociate the random carrier as `planeBase × remainingRandomness`. -/
def rGapPCSModuloRandSplitEquiv {F : Type*} [Field F] {m selectorBits : ℕ} :
    RGapPCSModuloRand F m selectorBits ≃
      (Fin m → F) × RGapPCSModuloTail F m selectorBits where
  toFun R := (R.1.1.1.1,
    (R.1.1.1.2.1, R.1.1.1.2.2, R.1.1.2, R.1.2, R.2))
  invFun R := ((((R.1, (R.2.1, R.2.2.1)), R.2.2.2.1), R.2.2.2.2.1), R.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basepoint reindex on one fixed Event-3 fibre. It is the anchoring equivalence off the
bad slice and the plane-basepoint-to-tested-point equivalence on the bad slice.  Thus its new
first coordinate is always the independent anchor carried by the tagged variety question. -/
def rGapPCSAnchorOrIdEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (tail : RGapPCSModuloTail F m selectorBits) : (Fin m → F) ≃ (Fin m → F) :=
  if hoff : tail.2.2.2.1 0 ≠ 1 then
    rGapPCSPlaneBaseToAnchorEquiv I
      ⟨tail.2.2.2.2.val % I.t, Nat.mod_lt _ ht⟩
      tail.1 tail.2.1 tail.2.2.1 tail.2.2.2.1 hoff
  else PCP.HarshaSudan.planeBaseToPointEquiv tail.1 tail.2.1 tail.2.2.1

/-- Apply the fixed-tail anchoring equivalence without changing that tail. -/
def rGapPCSAnchorProductEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) :
    ((Fin m → F) × RGapPCSModuloTail F m selectorBits) ≃
      ((Fin m → F) × RGapPCSModuloTail F m selectorBits) where
  toFun R := (rGapPCSAnchorOrIdEquiv I ht R.2 R.1, R.2)
  invFun R := ((rGapPCSAnchorOrIdEquiv I ht R.2).symm R.1, R.2)
  left_inv R := Prod.ext
    ((rGapPCSAnchorOrIdEquiv I ht R.2).symm_apply_apply R.1) rfl
  right_inv R := Prod.ext
    ((rGapPCSAnchorOrIdEquiv I ht R.2).apply_symm_apply R.1) rfl

/-- The aggregate Harsha--Sudan Event-3 change of variables.  It replaces the plane basepoint by
the tested point on the bad slice `z₀=1`, and by the anchoring coefficient `alpha` off that
slice, leaving every other variable unchanged. -/
def rGapPCSReinterpretEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) :
    RGapPCSModuloRand F m selectorBits ≃ RGapPCSModuloRand F m selectorBits :=
  rGapPCSModuloRandSplitEquiv.trans
    ((rGapPCSAnchorProductEquiv I ht).trans rGapPCSModuloRandSplitEquiv.symm)

theorem rGapPCSPoint_reinterpret {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    rGapPCSPoint ((rGapPCSReinterpretEquiv I ht).symm R) =
      fun i => MvPolynomial.eval R.1.2
        (rGapPCSStaticVariety I (rGapPCSModuloIndex I ht selectorBits R) R.1.1.1.1 i) := by
  funext i
  simp [rGapPCSReinterpretEquiv, rGapPCSModuloRandSplitEquiv,
    rGapPCSAnchorProductEquiv, rGapPCSAnchorOrIdEquiv, hoff,
    rGapPCSPlaneBaseToAnchorEquiv, rGapPCSPointToAnchorEquiv,
    PCP.HarshaSudan.planeBaseToPointEquiv, PCP.HarshaSudan.HSPlane.pointAt,
    rGapPCSPoint, rGapPCSStaticVariety, rGapPCSVanishing, rGapPCSModuloIndex]
  ring

/-- The unique coefficient anchoring the certified lift at `rGapPCSPoint R`, meaningful when the
first variety coordinate is not `1`. -/
def rGapPCSAnchor {F : Type*} [Field F] [Fintype F] {r m b q selectorBits : ℕ}
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) : Fin m → F :=
  let j := rGapPCSModuloIndex I ht selectorBits R
  fun i => (rGapPCSPoint R i -
    MvPolynomial.eval R.1.2 (rGapPCSLift (rGapPCSBaseVariety I j i))) / (R.1.2 0 - 1)

/-- The collision-free question carrier for the restricted-variety prover.  The constraint tag
is retained even when two constraints happen to define the same polynomial tuple. -/
abbrev RGapPCSVarietyQuestion (F : Type*) (m t : ℕ) := Fin t × (Fin m → F)

/-- The anchor carried by the tagged restricted-variety question.  Off the exceptional slice it
is the unique coefficient of `Q + alpha * (t - 1)`.  On `z₀ = 1`, where that coefficient cannot
be recovered by division, it is the independently uniform sampled point. -/
def rGapPCSTaggedAnchor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) : Fin m → F :=
  if R.1.2 0 = 1 then rGapPCSPoint R else rGapPCSAnchor I ht R

/-- The restricted-variety question: a constraint and its independently uniform anchor. -/
def rGapPCSTaggedVarietyQuestion {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) : RGapPCSVarietyQuestion F m I.t :=
  (rGapPCSModuloIndex I ht selectorBits R, rGapPCSTaggedAnchor I ht R)

/-- The certified variety represented by a tagged `(constraint, anchor)` question. -/
def rGapPCSTaggedVariety {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q)
    (question : RGapPCSVarietyQuestion F m I.t) : Fin m → MvPolynomial (Fin 3) F :=
  rGapPCSStaticVariety I question.1 question.2

theorem rGapPCSTaggedAnchor_of_off {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    rGapPCSTaggedAnchor I ht R = rGapPCSAnchor I ht R := by
  simp [rGapPCSTaggedAnchor, hoff]

/-- The faithful restricted anchored variety
`V(t,u,v)=Q(u,v)+α*(t-1)` underlying GS Lemma A.3. -/
def rGapPCSModuloVariety {F : Type*} [Field F] [Fintype F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) : Fin m → MvPolynomial (Fin 3) F :=
  let j := rGapPCSModuloIndex I ht selectorBits R
  rGapPCSStaticVariety I j (rGapPCSAnchor I ht R)

theorem rGapPCSTaggedVariety_question_eq_modulo_of_off {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {r m b q selectorBits : ℕ}
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    rGapPCSTaggedVariety I (rGapPCSTaggedVarietyQuestion I ht R) =
      rGapPCSModuloVariety I ht R := by
  unfold rGapPCSTaggedVariety rGapPCSTaggedVarietyQuestion rGapPCSModuloVariety
  rw [rGapPCSTaggedAnchor_of_off I ht R hoff]

theorem rGapPCSAnchor_reinterpret {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    rGapPCSAnchor I ht ((rGapPCSReinterpretEquiv I ht).symm R) = R.1.1.1.1 := by
  funext i
  rw [rGapPCSAnchor]
  change (rGapPCSPoint ((rGapPCSReinterpretEquiv I ht).symm R) i -
      MvPolynomial.eval R.1.2
        (rGapPCSLift (rGapPCSBaseVariety I (rGapPCSModuloIndex I ht selectorBits R) i))) /
      (R.1.2 0 - 1) = R.1.1.1.1 i
  rw [rGapPCSPoint_reinterpret I ht R hoff]
  simp only [rGapPCSStaticVariety, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, rGapPCSVanishing, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hoff)]

theorem rGapPCSTaggedVarietyQuestion_reinterpret {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (R : RGapPCSModuloRand F m selectorBits) :
    rGapPCSTaggedVarietyQuestion I ht ((rGapPCSReinterpretEquiv I ht).symm R) =
      (rGapPCSModuloIndex I ht selectorBits R, R.1.1.1.1) := by
  apply Prod.ext
  · rfl
  · change rGapPCSTaggedAnchor I ht ((rGapPCSReinterpretEquiv I ht).symm R) =
      R.1.1.1.1
    have hz : ((rGapPCSReinterpretEquiv I ht).symm R).1.2 = R.1.2 := rfl
    by_cases hoff : R.1.2 0 ≠ 1
    · rw [rGapPCSTaggedAnchor, ite_eq_right (by simpa only [hz] using hoff)]
      exact rGapPCSAnchor_reinterpret I ht R hoff
    · have hbad : R.1.2 0 = 1 := not_ne_iff.mp hoff
      rw [rGapPCSTaggedAnchor, ite_eq_left (by simpa only [hz] using hbad)]
      let S := (rGapPCSReinterpretEquiv I ht).symm R
      have hbadS : S.1.2 0 = 1 := by simpa only [S, hz] using hbad
      have heq := congrArg (fun T : RGapPCSModuloRand F m selectorBits => T.1.1.1.1)
        ((rGapPCSReinterpretEquiv I ht).apply_symm_apply R)
      change (rGapPCSAnchorOrIdEquiv I ht (rGapPCSModuloRandSplitEquiv S).2)
          (rGapPCSModuloRandSplitEquiv S).1 = R.1.1.1.1 at heq
      rw [rGapPCSAnchorOrIdEquiv, dite_eq_right (by
        change ¬S.1.2 0 ≠ 1
        exact not_ne_iff.mpr hbadS)] at heq
      change rGapPCSPoint S = R.1.1.1.1 at heq
      simpa only [S] using heq

/-- The common fibre left after exposing a tagged variety question from the verifier tape. -/
abbrev RGapPCSQ2Residual (F : Type*) (m selectorBits t : ℕ) :=
  Fin (2 ^ selectorBits / t) ×
    ((Fin m → F) × ((Fin m → F) × ((Fin 2 → F) × (Fin 3 → F))))

/-- Pure product reindex exposing the selector residue and plane basepoint as the first factor. -/
def rGapPCSRawTaggedQuestionRandEquiv {F : Type*} [Field F]
    {m selectorBits t : ℕ} (hdiv : t ∣ 2 ^ selectorBits) :
    RGapPCSModuloRand F m selectorBits ≃
      RGapPCSVarietyQuestion F m t × RGapPCSQ2Residual F m selectorBits t where
  toFun R :=
    let selector := finModSplitEquiv hdiv R.2
    ((selector.2, R.1.1.1.1),
      (selector.1, (R.1.1.1.2.1, (R.1.1.1.2.2, (R.1.1.2, R.1.2)))))
  invFun R :=
    ((((R.1.2, (R.2.2.1, R.2.2.2.1)), R.2.2.2.2.1), R.2.2.2.2.2),
      (finModSplitEquiv hdiv).symm (R.2.1, R.1.1))
  left_inv R := by
    apply Prod.ext
    · rfl
    · exact (finModSplitEquiv hdiv).symm_apply_apply R.2
  right_inv R := by
    rcases R with ⟨⟨j, alpha⟩, quotient, b, c, u, z⟩
    simp only
    rw [(finModSplitEquiv hdiv).apply_symm_apply]

/-- Complete question-level reindex: first perform the anchor change of variables, then expose
the tagged question and its constant-size fibre. -/
def rGapPCSTaggedQuestionRandEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (hdiv : I.t ∣ 2 ^ selectorBits) :
    RGapPCSModuloRand F m selectorBits ≃
      RGapPCSVarietyQuestion F m I.t × RGapPCSQ2Residual F m selectorBits I.t :=
  (rGapPCSReinterpretEquiv I ht).trans (rGapPCSRawTaggedQuestionRandEquiv hdiv)

theorem rGapPCSTaggedQuestionRandEquiv_fst {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hdiv : I.t ∣ 2 ^ selectorBits)
    (R : RGapPCSModuloRand F m selectorBits) :
    (rGapPCSTaggedQuestionRandEquiv I ht hdiv R).1 =
      rGapPCSTaggedVarietyQuestion I ht R := by
  have h := rGapPCSTaggedVarietyQuestion_reinterpret I ht
    (rGapPCSReinterpretEquiv I ht R)
  rw [(rGapPCSReinterpretEquiv I ht).symm_apply_apply] at h
  exact h.symm

/-- Exact regularity of the tagged curve-query carrier.  Divisibility is necessary: without it
the modulo-selector fibres need not have equal cardinality. -/
theorem rGapPCSTaggedVarietyQuestion_uniform_of_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hdiv : I.t ∣ 2 ^ selectorBits)
    (x : RGapPCSVarietyQuestion F m I.t) :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        rGapPCSTaggedVarietyQuestion I ht R = x) =
      1 / (Fintype.card (RGapPCSVarietyQuestion F m I.t) : ℝ) := by
  classical
  let e := rGapPCSTaggedQuestionRandEquiv I ht hdiv
  let Rzero := Classical.choice
    (inferInstance : Nonempty (RGapPCSModuloRand F m selectorBits))
  letI : Nonempty (RGapPCSQ2Residual F m selectorBits I.t) := ⟨(e Rzero).2⟩
  calc
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        rGapPCSTaggedVarietyQuestion I ht R = x) =
        Probability.eventProb (fun R :
            RGapPCSVarietyQuestion F m I.t × RGapPCSQ2Residual F m selectorBits I.t =>
          rGapPCSTaggedVarietyQuestion I ht (e.symm R) = x) :=
      Probability.eventProb_equiv e _ _ (fun R => by rw [e.symm_apply_apply])
    _ = Probability.eventProb (fun R :
          RGapPCSVarietyQuestion F m I.t × RGapPCSQ2Residual F m selectorBits I.t =>
        R.1 = x) := by
      congr 1
      funext R
      rw [← rGapPCSTaggedQuestionRandEquiv_fst I ht hdiv (e.symm R),
        e.apply_symm_apply]
    _ = Probability.eventProb (fun y : RGapPCSVarietyQuestion F m I.t => y = x) :=
      PCP.HarshaSudan.eventProb_of_fst
        (A := RGapPCSVarietyQuestion F m I.t)
        (B := RGapPCSQ2Residual F m selectorBits I.t) (fun y => y = x)
    _ = 1 / (Fintype.card (RGapPCSVarietyQuestion F m I.t) : ℝ) :=
      Probability.eventProb_singleton_eq_inv_card x

/-- The unused tape after exposing the plane question. -/
abbrev RGapPCSPlaneResidual (F : Type*) (m selectorBits : ℕ) :=
  (Fin 2 → F) × ((Fin 3 → F) × Fin (2 ^ selectorBits))

/-- Reassociate the verifier tape as `plane × remaining randomness`, exposing the plane
question. -/
def rGapPCSPlaneQuestionRandEquiv {F : Type*} [Field F] {m selectorBits : ℕ} :
    RGapPCSModuloRand F m selectorBits ≃
      PCP.HarshaSudan.HSPlane F m × RGapPCSPlaneResidual F m selectorBits where
  toFun R := (R.1.1.1, (R.1.1.2, (R.1.2, R.2)))
  invFun R := (((R.1, R.2.1), R.2.2.1), R.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rGapPCSPlaneQuestion_uniform {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m selectorBits : ℕ} (x : PCP.HarshaSudan.HSPlane F m) :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.1.1 = x) =
      1 / (Fintype.card (PCP.HarshaSudan.HSPlane F m) : ℝ) := by
  classical
  let e := rGapPCSPlaneQuestionRandEquiv
    (F := F) (m := m) (selectorBits := selectorBits)
  let Rzero := Classical.choice
    (inferInstance : Nonempty (RGapPCSModuloRand F m selectorBits))
  letI : Nonempty (RGapPCSPlaneResidual F m selectorBits) := ⟨(e Rzero).2⟩
  calc
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.1.1 = x) =
        Probability.eventProb (fun R :
            PCP.HarshaSudan.HSPlane F m × RGapPCSPlaneResidual F m selectorBits =>
          (e.symm R).1.1.1 = x) :=
      Probability.eventProb_equiv e _ _ (fun R => by rw [e.symm_apply_apply])
    _ = Probability.eventProb (fun R :
          PCP.HarshaSudan.HSPlane F m × RGapPCSPlaneResidual F m selectorBits => R.1 = x) := by
      rfl
    _ = Probability.eventProb (fun plane : PCP.HarshaSudan.HSPlane F m => plane = x) :=
      PCP.HarshaSudan.eventProb_of_fst
        (A := PCP.HarshaSudan.HSPlane F m)
        (B := RGapPCSPlaneResidual F m selectorBits) (fun plane => plane = x)
    _ = 1 / (Fintype.card (PCP.HarshaSudan.HSPlane F m) : ℝ) :=
      Probability.eventProb_singleton_eq_inv_card x

/-- The unused tape after exposing the point question. -/
abbrev RGapPCSPointResidual (F : Type*) (m selectorBits : ℕ) :=
  (Fin m → F) ×
    ((Fin m → F) × ((Fin 2 → F) × ((Fin 3 → F) × Fin (2 ^ selectorBits))))

/-- Reindex the plane basepoint to the sampled point, retaining every other random coordinate. -/
def rGapPCSPointQuestionRandEquiv {F : Type*} [Field F] {m selectorBits : ℕ} :
    RGapPCSModuloRand F m selectorBits ≃
      (Fin m → F) × RGapPCSPointResidual F m selectorBits where
  toFun R :=
    (rGapPCSPoint R,
      (R.1.1.1.2.1, (R.1.1.1.2.2, (R.1.1.2, (R.1.2, R.2)))))
  invFun R :=
    (((((PCP.HarshaSudan.planeBaseToPointEquiv R.2.1 R.2.2.1 R.2.2.2.1).symm R.1,
      (R.2.1, R.2.2.1)), R.2.2.2.1), R.2.2.2.2.1), R.2.2.2.2.2)
  left_inv R := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact (PCP.HarshaSudan.planeBaseToPointEquiv
              R.1.1.1.2.1 R.1.1.1.2.2 R.1.1.2).symm_apply_apply R.1.1.1.1
          · rfl
        · rfl
      · rfl
    · rfl
  right_inv R := by
    apply Prod.ext
    · exact (PCP.HarshaSudan.planeBaseToPointEquiv
        R.2.1 R.2.2.1 R.2.2.2.1).apply_symm_apply R.1
    · rfl

theorem rGapPCSPoint_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m selectorBits : ℕ} (x : Fin m → F) :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        rGapPCSPoint R = x) =
      1 / (Fintype.card (Fin m → F) : ℝ) := by
  classical
  let e := rGapPCSPointQuestionRandEquiv
    (F := F) (m := m) (selectorBits := selectorBits)
  let Rzero := Classical.choice
    (inferInstance : Nonempty (RGapPCSModuloRand F m selectorBits))
  letI : Nonempty (RGapPCSPointResidual F m selectorBits) := ⟨(e Rzero).2⟩
  calc
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        rGapPCSPoint R = x) =
        Probability.eventProb (fun R : (Fin m → F) × RGapPCSPointResidual F m selectorBits =>
          rGapPCSPoint (e.symm R) = x) :=
      Probability.eventProb_equiv e _ _ (fun R => by rw [e.symm_apply_apply])
    _ = Probability.eventProb (fun R :
          (Fin m → F) × RGapPCSPointResidual F m selectorBits => R.1 = x) := by
      congr 1
      funext R
      rw [← show (e (e.symm R)).1 = rGapPCSPoint (e.symm R) from rfl,
        e.apply_symm_apply]
    _ = Probability.eventProb (fun point : Fin m → F => point = x) :=
      PCP.HarshaSudan.eventProb_of_fst
        (A := Fin m → F) (B := RGapPCSPointResidual F m selectorBits)
        (fun point => point = x)
    _ = 1 / (Fintype.card (Fin m → F) : ℝ) :=
      Probability.eventProb_singleton_eq_inv_card x

theorem rGapPCSModuloVariety_reinterpret {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    rGapPCSModuloVariety I ht ((rGapPCSReinterpretEquiv I ht).symm R) =
      rGapPCSStaticVariety I (rGapPCSModuloIndex I ht selectorBits R) R.1.1.1.1 := by
  unfold rGapPCSModuloVariety
  rw [show rGapPCSModuloIndex I ht selectorBits ((rGapPCSReinterpretEquiv I ht).symm R) =
      rGapPCSModuloIndex I ht selectorBits R from rfl]
  rw [rGapPCSAnchor_reinterpret I ht R hoff]

/-- **Restricted Claim-12 Event 3, one fibre.** Once the constraint and anchoring coefficient
are fixed, the certified variety and the prover's answer are fixed. A union bound over the heavy
list followed by full-field Schwartz--Zippel bounds accidental agreement at the still-random
three-coordinate parameter. -/
theorem rGapPCSStaticEvent3_fibre_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (hr : 1 ≤ r)
    (j : Fin I.t) (alpha : Fin m → F)
    (h : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (fun z : Fin 3 → F =>
        ∃ P ∈ L,
          PCP.HarshaSudan.Variety.restrict (rGapPCSStaticVariety I j alpha) P ≠ h.1 ∧
          MvPolynomial.eval z
              (PCP.HarshaSudan.Variety.restrict (rGapPCSStaticVariety I j alpha) P) =
            MvPolynomial.eval z h.1) ≤
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let V : PCP.HarshaSudan.Variety F 3 m := rGapPCSStaticVariety I j alpha
  have hVdeg : PCP.HarshaSudan.Variety.DegreeLE V r :=
    rGapPCSStaticVariety_degreeLE I hr j alpha
  have hrestrdeg : ∀ P ∈ L, (PCP.HarshaSudan.Variety.restrict V P).totalDegree ≤ r * I.d := by
    intro P hP
    refine (PCP.HarshaSudan.Variety.totalDegree_restrict_le hVdeg P).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left r (hLdeg P hP)
  refine (PCP.HarshaSudan.eventProb_exists_mem_le_sum_finset L
    (fun P z => PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
      MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P) =
        MvPolynomial.eval z h.1)).trans ?_
  have hterm : ∀ P ∈ L,
      Probability.eventProb (fun z : Fin 3 → F =>
          PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
            MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P) =
              MvPolynomial.eval z h.1) ≤
        ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    intro P hP
    by_cases hne : PCP.HarshaSudan.Variety.restrict V P = h.1
    · have hempty : (fun z : Fin 3 → F =>
          PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
            MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P) =
              MvPolynomial.eval z h.1) = fun _ => False := by
        funext z
        apply propext
        exact ⟨fun hz => hz.1 hne, False.elim⟩
      rw [hempty, Probability.eventProb_false]
      positivity
    · have hsub : PCP.HarshaSudan.Variety.restrict V P - h.1 ≠ 0 := sub_ne_zero.mpr hne
      have hsubdeg : (PCP.HarshaSudan.Variety.restrict V P - h.1).totalDegree ≤ r * I.d :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (hrestrdeg P hP)
            ((PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mp h.2))
      have hsz := PCP.mvPolynomial_zero_eventProb_le_degree_div_card
        (PCP.HarshaSudan.Variety.restrict V P - h.1) hsub hsubdeg
      refine (Probability.eventProb_mono
        (E := fun z : Fin 3 → F =>
          PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
            MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P) =
              MvPolynomial.eval z h.1)
        (F := fun z : Fin 3 → F =>
          MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P - h.1) = 0)
        (fun z hz => ?_)).trans ?_
      · simpa only [MvPolynomial.eval_sub, sub_eq_zero] using hz.2
      · exact hsz
  calc
    (∑ P ∈ L, Probability.eventProb (fun z : Fin 3 → F =>
        PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
          MvPolynomial.eval z (PCP.HarshaSudan.Variety.restrict V P) =
            MvPolynomial.eval z h.1))
        ≤ ∑ _P ∈ L, ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

theorem rGapPCSModuloVariety_eval_point {F : Type*} [Field F] [Fintype F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1) :
    (fun i => MvPolynomial.eval R.1.2 (rGapPCSModuloVariety I ht R i)) =
      rGapPCSPoint R := by
  funext i
  simp only [rGapPCSModuloVariety, rGapPCSStaticVariety, MvPolynomial.eval_add,
    MvPolynomial.eval_mul,
    MvPolynomial.eval_C, rGapPCSVanishing, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  rw [rGapPCSAnchor]
  exact add_eq_of_eq_sub' (div_mul_cancel₀ _ (sub_ne_zero.mpr hoff))

theorem rGapPCSModuloVariety_eval_node {F : Type*} [Field F] [Fintype F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (R : RGapPCSModuloRand F m selectorBits) (u : Fin I.k) (i : Fin m) :
    MvPolynomial.eval (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
        (rGapPCSModuloVariety I ht R i) =
      I.x (rGapPCSModuloIndex I ht selectorBits R) u i := by
  exact rGapPCSStaticVariety_eval_node I _ _ u i

/-- Forget the plane answer's degree certificate, obtaining the plane oracle used by the
plane-point low-degree theorem. -/
def rGapPCSPlaneOracle {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d)) : PCP.HarshaSudan.PlanesOracle F m :=
  fun plane => (fp plane).1

theorem rGapPCSPlaneOracle_degreeLE {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d)) :
    PCP.HarshaSudan.PlanesOracleDegreeLE (rGapPCSPlaneOracle fp) d := by
  intro plane
  exact (PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mp (fp plane).2

/-- **Restricted Claim-12 Event 1.** The plane-point test accepts where the point oracle agrees
with none of the heavy polynomials. -/
def rGapPCSEvent1 {F : Type*} [Field F] [Fintype F]
    {m d selectorBits : ℕ} (f : (Fin m → F) → F)
    (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) : Prop :=
  PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L R.1.1

/-- Event 1 has exactly the plane-point probability controlled by Theorem 11; the variety point
and binary selector are independent unused factors. -/
theorem rGapPCSEvent1_prob_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d selectorBits : ℕ} (f : (Fin m → F) → F)
    (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 d))
    (L : Finset (MvPolynomial (Fin m) F)) {δ : ℝ}
    (hT11 : Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) ≤ δ) :
    Probability.eventProb (rGapPCSEvent1 (selectorBits := selectorBits) f fp L) ≤ δ := by
  change Probability.eventProb (fun R : PCP.HarshaSudan.FullMIPRand F m 3 × Fin (2 ^ selectorBits) =>
    PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L R.1.1) ≤ δ
  calc
    Probability.eventProb (fun R : PCP.HarshaSudan.FullMIPRand F m 3 × Fin (2 ^ selectorBits) =>
        PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L R.1.1) =
        Probability.eventProb (fun R : PCP.HarshaSudan.FullMIPRand F m 3 =>
          PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L R.1) :=
      PCP.HarshaSudan.eventProb_of_fst
        (B := Fin (2 ^ selectorBits))
        (fun R : PCP.HarshaSudan.FullMIPRand F m 3 =>
          PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L R.1)
    _ = Probability.eventProb
          (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) :=
      PCP.HarshaSudan.eventProb_of_fst
        (B := Fin 3 → F)
        (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L)
    _ ≤ δ := hT11

/-- **Restricted Claim-12 Event 2.** Some heavy polynomial satisfies the constraint selected by
the binary modulo tape. -/
def rGapPCSEvent2 {F : Type*} [Field F] [Fintype F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) : Prop :=
  ∃ P ∈ L, I.Satisfies P (rGapPCSModuloIndex I ht selectorBits R)

/-- The union of constraint indices satisfied by at least one heavy polynomial. Forming this set
before analyzing the modulo selector ensures that the selector discrepancy is paid only once. -/
noncomputable def rGapPCSEvent2Indices {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q)
    (L : Finset (MvPolynomial (Fin m) F)) : Finset (Fin I.t) := by
  classical
  exact Finset.univ.filter (fun j => ∃ P ∈ L, I.Satisfies P j)

/-- Under the uniform constraint distribution, the Event-2 union has mass at most
`|L| * τ` on a NO instance. -/
theorem rGapPCSEvent2_uniform_le {F : Type*} [Field F] [Fintype F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (L : Finset (MvPolynomial (Fin m) F)) {τ : ℝ}
    (hno : I.IsNo τ) (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (fun j : Fin I.t => j ∈ rGapPCSEvent2Indices I L) ≤
      (L.card : ℝ) * τ := by
  classical
  have htR : (0 : ℝ) < (I.t : ℝ) := by exact_mod_cast ht
  have hterm : ∀ P ∈ L,
      Probability.eventProb (fun j : Fin I.t => I.Satisfies P j) ≤ τ := by
    intro P hP
    rw [Probability.eventProb_eq_filter_card_div, Fintype.card_fin,
      Finset.filter_congr_decidable]
    apply (div_le_iff₀ htR).2
    have hPno := hno P (hLdeg P hP)
    simpa only [RGapPCSInstance.satisfiedCount, Finset.filter_congr_decidable] using hPno
  calc
    Probability.eventProb (fun j : Fin I.t => j ∈ rGapPCSEvent2Indices I L) ≤
        Probability.eventProb (fun j : Fin I.t => ∃ P ∈ L, I.Satisfies P j) := by
      apply Probability.eventProb_mono
      intro j hj
      rw [rGapPCSEvent2Indices] at hj
      exact (Finset.mem_filter.mp hj).2
    _ ≤ ∑ P ∈ L, Probability.eventProb (fun j : Fin I.t => I.Satisfies P j) :=
      PCP.HarshaSudan.eventProb_exists_mem_le_sum_finset L
        (fun P j => I.Satisfies P j)
    _ ≤ ∑ _P ∈ L, τ := Finset.sum_le_sum hterm
    _ = (L.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Event 2 under the complete verifier tape is bounded by the uniform union mass plus the one
modulo-selector discrepancy. -/
theorem rGapPCSEvent2_prob_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (L : Finset (MvPolynomial (Fin m) F)) {τ : ℝ}
    (hno : I.IsNo τ) (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (rGapPCSEvent2 (selectorBits := selectorBits) I ht L) ≤
      (L.card : ℝ) * τ + (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by
  classical
  have hM : 0 < 2 ^ selectorBits := Nat.pow_pos (by omega)
  have hmod :
      Probability.eventProb (rGapPCSEvent2 (selectorBits := selectorBits) I ht L) ≤
        Probability.eventProb (fun j : Fin I.t => j ∈ rGapPCSEvent2Indices I L) +
          (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by
    refine Probability.eventProb_prod_le_of_right_fiber_bound _ (fun _outer => ?_)
    simpa only [rGapPCSEvent2, rGapPCSModuloIndex, rGapPCSEvent2Indices,
      Finset.mem_filter, Finset.mem_univ, true_and] using
      fin_mod_mem_eventProb_le hM ht (rGapPCSEvent2Indices I L)
  exact hmod.trans (add_le_add
    (rGapPCSEvent2_uniform_le I ht L hno hLdeg) (le_refl _))

/-- **Restricted Claim 12, Event 2.** The heavy-list bound turns the uniform term into
`4*τ/δ`, while the binary modulo discrepancy remains a single additive term. -/
theorem rGapPCSEvent2_claim12_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (L : Finset (MvPolynomial (Fin m) F)) {δ τ : ℝ}
    (hτ : 0 ≤ τ) (hno : I.IsNo τ)
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d)
    (hcard : (L.card : ℝ) ≤ 4 / δ) :
    Probability.eventProb (rGapPCSEvent2 (selectorBits := selectorBits) I ht L) ≤
      4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by
  have hmul : (L.card : ℝ) * τ ≤ (4 / δ) * τ :=
    mul_le_mul_of_nonneg_right hcard hτ
  calc
    Probability.eventProb (rGapPCSEvent2 (selectorBits := selectorBits) I ht L) ≤
        (L.card : ℝ) * τ + (I.t : ℝ) / (2 ^ selectorBits : ℕ) :=
      rGapPCSEvent2_prob_le I ht L hno hLdeg
    _ ≤ (4 / δ) * τ + (I.t : ℝ) / (2 ^ selectorBits : ℕ) :=
      add_le_add hmul (le_refl _)
    _ = 4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by ring

/-- **Restricted Claim-12 Event 3.** No heavy polynomial restricts to the variety prover's
answer, although that answer agrees at the tested point with some heavy polynomial. -/
def rGapPCSEvent3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) : Prop :=
  let V := rGapPCSModuloVariety I ht R
  let h := fv (rGapPCSTaggedVarietyQuestion I ht R)
  (∀ P ∈ L, PCP.HarshaSudan.Variety.restrict V P ≠ h.1) ∧
    ∃ P ∈ L, MvPolynomial.eval R.1.2 h.1 = MvPolynomial.eval (rGapPCSPoint R) P

/-- Event 3 after the aggregate anchoring reindex. The variety question and answer are fixed on
each fibre, while the three-coordinate evaluation point remains random. -/
def rGapPCSStaticEvent3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) : Prop :=
  let j := rGapPCSModuloIndex I ht selectorBits R
  let V := rGapPCSStaticVariety I j R.1.1.1.1
  let h := fv (j, R.1.1.1.1)
  ∃ P ∈ L, PCP.HarshaSudan.Variety.restrict V P ≠ h.1 ∧
    MvPolynomial.eval R.1.2 (PCP.HarshaSudan.Variety.restrict V P) =
      MvPolynomial.eval R.1.2 h.1

/-- Reassociate the complete restricted verifier tape so that the three-coordinate parameter is
the final, independently uniform factor. -/
def rGapPCSStaticFibreEquiv {F : Type*} [Field F] {m selectorBits : ℕ} :
    RGapPCSModuloRand F m selectorBits ≃
      (((PCP.HarshaSudan.HSPlane F m × (Fin 2 → F)) × Fin (2 ^ selectorBits)) ×
        (Fin 3 → F)) where
  toFun R := ((R.1.1, R.2), R.1.2)
  invFun R := ((R.1.1, R.2), R.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Averaging the one-fibre Schwartz theorem over all remaining verifier randomness gives the
global static Event-3 bound. -/
theorem rGapPCSStaticEvent3_prob_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (rGapPCSStaticEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hreassoc :
      Probability.eventProb (rGapPCSStaticEvent3 (selectorBits := selectorBits) I ht hr fv L) =
        Probability.eventProb (fun R :
            ((PCP.HarshaSudan.HSPlane F m × (Fin 2 → F)) × Fin (2 ^ selectorBits)) ×
              (Fin 3 → F) =>
          rGapPCSStaticEvent3 I ht hr fv L ((rGapPCSStaticFibreEquiv).symm R)) :=
    Probability.eventProb_equiv rGapPCSStaticFibreEquiv _ _
      (fun R => by rw [Equiv.symm_apply_apply])
  rw [hreassoc]
  refine Probability.eventProb_prod_le_of_right_fiber_bound _ (fun outer => ?_)
  let j : Fin I.t := ⟨outer.2.val % I.t, Nat.mod_lt _ ht⟩
  let alpha : Fin m → F := outer.1.1.1
  let h := fv (j, alpha)
  change Probability.eventProb (fun z : Fin 3 → F =>
      ∃ P ∈ L,
        PCP.HarshaSudan.Variety.restrict (rGapPCSStaticVariety I j alpha) P ≠ h.1 ∧
          MvPolynomial.eval z
              (PCP.HarshaSudan.Variety.restrict (rGapPCSStaticVariety I j alpha) P) =
            MvPolynomial.eval z h.1) ≤
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ)
  exact rGapPCSStaticEvent3_fibre_le I hr j alpha h L hLdeg

/-- The exceptional slice `z₀=1` has probability at most one field inverse. -/
theorem rGapPCS_badSlice_prob_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m selectorBits : ℕ} :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.2 0 = 1) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  have hcoord : Probability.eventProb (fun z : Fin 3 → F => z 0 = 1) =
      1 / (Fintype.card F : ℝ) := by
    calc
      Probability.eventProb (fun z : Fin 3 → F => z 0 = 1) =
          Probability.eventProb (fun z : F × ({i : Fin 3 // i ≠ 0} → F) => z.1 = 1) :=
        Probability.eventProb_equiv (Probability.functionEvalSplitEquiv 0) _ _ (fun _ => Iff.rfl)
      _ = Probability.eventProb (fun x : F => x = 1) :=
        PCP.HarshaSudan.eventProb_of_fst
          (B := ({i : Fin 3 // i ≠ 0} → F)) (fun x : F => x = 1)
      _ = 1 / (Fintype.card F : ℝ) := Probability.eventProb_singleton_eq_inv_card 1
  have hreassoc :
      Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.2 0 = 1) =
        Probability.eventProb (fun R :
            ((PCP.HarshaSudan.HSPlane F m × (Fin 2 → F)) × Fin (2 ^ selectorBits)) ×
              (Fin 3 → F) => R.2 0 = 1) :=
    Probability.eventProb_equiv rGapPCSStaticFibreEquiv _ _ (fun _ => Iff.rfl)
  rw [hreassoc]
  exact Probability.eventProb_prod_le_of_right_fiber_bound _ (fun _ => le_of_eq hcoord)

/-- Pointwise Event-3 transport off the exceptional slice `z₀ = 1`. -/
theorem rGapPCSEvent3_reinterpret_of_off {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) (hoff : R.1.2 0 ≠ 1)
    (hR : rGapPCSEvent3 I ht hr fv L ((rGapPCSReinterpretEquiv I ht).symm R)) :
    rGapPCSStaticEvent3 I ht hr fv L R := by
  obtain ⟨hall, P, hPL, heval⟩ := hR
  refine ⟨P, hPL, ?_, ?_⟩
  · rw [← rGapPCSTaggedVarietyQuestion_reinterpret I ht R]
    rw [← rGapPCSModuloVariety_reinterpret I ht R hoff]
    exact hall P hPL
  · have hz : ((rGapPCSReinterpretEquiv I ht).symm R).1.2 = R.1.2 := rfl
    rw [hz, rGapPCSTaggedVarietyQuestion_reinterpret I ht R,
      rGapPCSPoint_reinterpret I ht R hoff] at heval
    rw [PCP.HarshaSudan.Variety.eval_restrict]
    change MvPolynomial.eval
        (fun i => MvPolynomial.eval R.1.2
          (rGapPCSStaticVariety I (rGapPCSModuloIndex I ht selectorBits R)
            R.1.1.1.1 i)) P = _
    exact heval.symm

/-- The third rejection category: either the verifier lands on its deliberately accepted bad
slice, or a heavy-polynomial/variety-answer collision occurs off that slice. -/
def rGapPCSBadOrEvent3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t)
    (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits) : Prop :=
  R.1.2 0 = 1 ∨ (R.1.2 0 ≠ 1 ∧ rGapPCSEvent3 I ht hr fv L R)

/-- Off-slice collisions transport directly to the static Schwartz event, without another bad
slice charge. -/
theorem rGapPCSEvent3_offSlice_prob_le_static {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        R.1.2 0 ≠ 1 ∧ rGapPCSEvent3 I ht hr fv L R) ≤
      Probability.eventProb (rGapPCSStaticEvent3 (selectorBits := selectorBits) I ht hr fv L) := by
  classical
  have hreindex :
      Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          R.1.2 0 ≠ 1 ∧ rGapPCSEvent3 I ht hr fv L R) =
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          ((rGapPCSReinterpretEquiv I ht).symm R).1.2 0 ≠ 1 ∧
            rGapPCSEvent3 I ht hr fv L ((rGapPCSReinterpretEquiv I ht).symm R)) :=
    Probability.eventProb_equiv (rGapPCSReinterpretEquiv I ht) _ _
      (fun R => by rw [Equiv.symm_apply_apply])
  rw [hreindex]
  apply Probability.eventProb_mono
  intro R hR
  have hz : ((rGapPCSReinterpretEquiv I ht).symm R).1.2 = R.1.2 := rfl
  have hoff : R.1.2 0 ≠ 1 := by simpa only [hz] using hR.1
  exact rGapPCSEvent3_reinterpret_of_off I ht hr fv L R hoff hR.2

/-- The complete third rejection category has the one bad-slice charge plus the full-field
static Schwartz bound. -/
theorem rGapPCSBadOrEvent3_prob_le_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (rGapPCSBadOrEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      1 / (Fintype.card F : ℝ) +
        (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  calc
    Probability.eventProb (rGapPCSBadOrEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.2 0 = 1) +
          Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
            R.1.2 0 ≠ 1 ∧ rGapPCSEvent3 I ht hr fv L R) :=
      Probability.eventProb_or_le _ _
    _ ≤ 1 / (Fintype.card F : ℝ) +
          Probability.eventProb (rGapPCSStaticEvent3 I ht hr fv L) :=
      add_le_add rGapPCS_badSlice_prob_le
        (rGapPCSEvent3_offSlice_prob_le_static I ht hr fv L)
    _ ≤ 1 / (Fintype.card F : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      add_le_add (le_refl _) (rGapPCSStaticEvent3_prob_le I ht hr fv L hLdeg)

/-- The aggregate Event-3 reindex reduces the original collision event to the bad slice
`z₀=1` or the static-variety Schwartz event. -/
theorem rGapPCSEvent3_prob_le_bad_add_static {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F)) :
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.2 0 = 1) +
        Probability.eventProb (rGapPCSStaticEvent3 (selectorBits := selectorBits) I ht hr fv L) := by
  classical
  have hreindex :
      Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) =
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          rGapPCSEvent3 I ht hr fv L ((rGapPCSReinterpretEquiv I ht).symm R)) :=
    Probability.eventProb_equiv (rGapPCSReinterpretEquiv I ht) _ _
      (fun R => by rw [Equiv.symm_apply_apply])
  rw [hreindex]
  refine (Probability.eventProb_mono (fun R hR => ?_)).trans (Probability.eventProb_or_le _ _)
  by_cases hoff : R.1.2 0 = 1
  · exact Or.inl hoff
  · exact Or.inr (rGapPCSEvent3_reinterpret_of_off I ht hr fv L R hoff hR)

/-- Restricted Claim 12's Event-3 probability before replacing the full-field denominator by
the paper's off-slice denominator. -/
theorem rGapPCSEvent3_prob_le_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      1 / (Fintype.card F : ℝ) +
        (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  calc
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits => R.1.2 0 = 1) +
          Probability.eventProb (rGapPCSStaticEvent3 I ht hr fv L) :=
      rGapPCSEvent3_prob_le_bad_add_static I ht hr fv L
    _ ≤ 1 / (Fintype.card F : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      add_le_add rGapPCS_badSlice_prob_le
        (rGapPCSStaticEvent3_prob_le I ht hr fv L hLdeg)

/-- Replacing the stronger full-field Schwartz denominator by Claim 12's off-slice denominator
preserves the bad-slice term. -/
theorem rGapPCSEvent3_prob_le_offSlice {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ Fintype.card F)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d) :
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) /
          ((Fintype.card F : ℝ) - 1) +
        1 / (Fintype.card F : ℝ) := by
  have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hfrac :
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) /
          ((Fintype.card F : ℝ) - 1) := by
    gcongr
    linarith
  calc
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
        1 / (Fintype.card F : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      rGapPCSEvent3_prob_le_card I ht hr fv L hLdeg
    _ ≤ 1 / (Fintype.card F : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) /
            ((Fintype.card F : ℝ) - 1) := add_le_add (le_refl _) hfrac
    _ = (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) /
          ((Fintype.card F : ℝ) - 1) +
        1 / (Fintype.card F : ℝ) := add_comm _ _

/-- The heavy-list cardinality estimate converts the raw Event-3 union bound to Claim 12's
`4/δ` form. -/
theorem rGapPCSEvent3_heavyList_arith {l D δ den : ℝ}
    (hδ : 0 < δ) (hden : 0 < den) (hD : 0 ≤ D) (hl : l ≤ 4 / δ) :
    l * D / den ≤ 4 * D / (δ * den) := by
  rw [div_le_div_iff₀ hden (mul_pos hδ hden)]
  have h4 : l * δ ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hl (le_of_lt hδ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at hmul
  nlinarith [mul_nonneg hD (le_of_lt hden)]

/-- **Restricted Claim 12, Event 3.** After the heavy-list size bound, line/curve collisions
contribute at most `4*r*d/(δ*(q-1))`, in addition to the exceptional slice `1/q`. -/
theorem rGapPCSEvent3_claim12_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d)
    (hcard : (L.card : ℝ) ≤ 4 / δ) :
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) + 1 / (q : ℝ) := by
  have hqCard : 2 ≤ Fintype.card F := by simpa only [I.card_eq] using hq
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  calc
    Probability.eventProb (rGapPCSEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
        (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) /
            ((Fintype.card F : ℝ) - 1) +
          1 / (Fintype.card F : ℝ) :=
      rGapPCSEvent3_prob_le_offSlice I ht hr hqCard fv L hLdeg
    _ = (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / ((q : ℝ) - 1) +
          1 / (q : ℝ) := by rw [I.card_eq]
    _ ≤ 4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
          1 / (q : ℝ) :=
      add_le_add
        (rGapPCSEvent3_heavyList_arith
          (l := (L.card : ℝ)) (D := ((r * I.d : ℕ) : ℝ))
          (δ := δ) (den := (q : ℝ) - 1) hδ hden (by positivity) hcard)
        (le_refl _)

/-- **Restricted Claim 12, complete third category.** The bad slice and the off-slice collision
event together obey the same bound, with the `1/q` exceptional mass charged exactly once. -/
theorem rGapPCSBadOrEvent3_claim12_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d)
    (hcard : (L.card : ℝ) ≤ 4 / δ) :
    Probability.eventProb (rGapPCSBadOrEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
      4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) + 1 / (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hfrac :
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (q : ℝ) ≤
        (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / ((q : ℝ) - 1) := by
    gcongr
    linarith
  have hheavy :
      (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / ((q : ℝ) - 1) ≤
        4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) :=
    rGapPCSEvent3_heavyList_arith
      (l := (L.card : ℝ)) (D := ((r * I.d : ℕ) : ℝ))
      (δ := δ) (den := (q : ℝ) - 1) hδ hden (by positivity) hcard
  calc
    Probability.eventProb (rGapPCSBadOrEvent3 (selectorBits := selectorBits) I ht hr fv L) ≤
        1 / (Fintype.card F : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      rGapPCSBadOrEvent3_prob_le_card I ht hr fv L hLdeg
    _ = 1 / (q : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / (q : ℝ) := by rw [I.card_eq]
    _ ≤ 1 / (q : ℝ) +
          (L.card : ℝ) * ((r * I.d : ℕ) : ℝ) / ((q : ℝ) - 1) :=
      add_le_add (le_refl _) hfrac
    _ ≤ 1 / (q : ℝ) +
          4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) :=
      add_le_add (le_refl _) hheavy
    _ = 4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
          1 / (q : ℝ) := add_comm _ _

/-- The second half of the categorywise split in GS section 4.2.1.  If the point answer agrees
with a heavy polynomial and the variety component accepts, then either that polynomial satisfies
the sampled constraint or the complete variety-collision category occurs. -/
theorem rGapPCS_heavyAgreement_and_varietyAccept_imply_event2_or_badOrEvent3
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (f : (Fin m → F) → F)
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits)
    (hagree : ∃ P ∈ L,
      f (rGapPCSPoint R) = MvPolynomial.eval (rGapPCSPoint R) P)
    (hvariety : R.1.2 0 = 1 ∨
      (MvPolynomial.eval R.1.2 (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
          f (rGapPCSPoint R) ∧
        (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
          (fun u => MvPolynomial.eval
            (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
            (fv (rGapPCSTaggedVarietyQuestion I ht R)).1) = 0)) :
    rGapPCSEvent2 I ht L R ∨ rGapPCSBadOrEvent3 I ht hr fv L R := by
  classical
  by_cases hbad : R.1.2 0 = 1
  · exact Or.inr (Or.inl hbad)
  obtain ⟨hval, hcircuit⟩ := hvariety.resolve_left hbad
  have hoff : R.1.2 0 ≠ 1 := hbad
  by_cases hE3 : rGapPCSEvent3 I ht hr fv L R
  · exact Or.inr (Or.inr ⟨hoff, hE3⟩)
  refine Or.inl ?_
  have hhit : ∃ P ∈ L,
      MvPolynomial.eval R.1.2 (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
        MvPolynomial.eval (rGapPCSPoint R) P := by
    obtain ⟨P, hPL, hP⟩ := hagree
    exact ⟨P, hPL, hval.trans hP⟩
  have hrestr : ∃ P ∈ L,
      PCP.HarshaSudan.Variety.restrict (rGapPCSModuloVariety I ht R) P =
        (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 := by
    by_contra hcon
    push Not at hcon
    exact hE3 ⟨hcon, hhit⟩
  obtain ⟨P, hPL, hPeq⟩ := hrestr
  refine ⟨P, hPL, ?_⟩
  have hnode : ∀ u : Fin I.k,
      MvPolynomial.eval
          (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
          (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
        MvPolynomial.eval (I.x (rGapPCSModuloIndex I ht selectorBits R) u) P := by
    intro u
    rw [← hPeq, PCP.HarshaSudan.Variety.eval_restrict]
    change MvPolynomial.eval
      (fun i => MvPolynomial.eval
        (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
        (rGapPCSModuloVariety I ht R i)) P = _
    rw [show (fun i => MvPolynomial.eval
        (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
        (rGapPCSModuloVariety I ht R i)) =
      I.x (rGapPCSModuloIndex I ht selectorBits R) u from
        funext (rGapPCSModuloVariety_eval_node I ht R u)]
  simpa only [RGapPCSInstance.Satisfies, hnode] using hcircuit

/-- **Restricted Claim 12, rejection step.** If both concrete consistency checks and the circuit
check accept, then Event 1, Event 2, or the complete third category occurs. -/
theorem rGapPCS_accepting_checks_imply_event {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r)
    (f : (Fin m → F) → F)
    (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (L : Finset (MvPolynomial (Fin m) F))
    (R : RGapPCSModuloRand F m selectorBits)
    (hplane : MvPolynomial.eval R.1.1.2 (fp R.1.1.1).1 = f (rGapPCSPoint R))
    (hvariety : R.1.2 0 = 1 ∨
      (MvPolynomial.eval R.1.2 (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
          f (rGapPCSPoint R) ∧
        (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
          (fun u => MvPolynomial.eval
            (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
            (fv (rGapPCSTaggedVarietyQuestion I ht R)).1) = 0)) :
    rGapPCSEvent1 f fp L R ∨ rGapPCSEvent2 I ht L R ∨
      rGapPCSBadOrEvent3 I ht hr fv L R := by
  classical
  by_cases hE1 : rGapPCSEvent1 f fp L R
  · exact Or.inl hE1
  by_cases hbad : R.1.2 0 = 1
  · exact Or.inr (Or.inr (Or.inl hbad))
  obtain ⟨hval, hcircuit⟩ := hvariety.resolve_left hbad
  have hoff : R.1.2 0 ≠ 1 := hbad
  by_cases hE3 : rGapPCSEvent3 I ht hr fv L R
  · exact Or.inr (Or.inr (Or.inr ⟨hoff, hE3⟩))
  refine Or.inr (Or.inl ?_)
  have hfa : ∃ P ∈ L,
      f (rGapPCSPoint R) = MvPolynomial.eval (rGapPCSPoint R) P := by
    by_contra hcon
    push Not at hcon
    exact hE1 ⟨hcon, hplane⟩
  have hhit : ∃ P ∈ L,
      MvPolynomial.eval R.1.2 (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
        MvPolynomial.eval (rGapPCSPoint R) P := by
    obtain ⟨P, hPL, hP⟩ := hfa
    exact ⟨P, hPL, hval.trans hP⟩
  have hrestr : ∃ P ∈ L,
      PCP.HarshaSudan.Variety.restrict (rGapPCSModuloVariety I ht R) P =
        (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 := by
    by_contra hcon
    push Not at hcon
    exact hE3 ⟨hcon, hhit⟩
  obtain ⟨P, hPL, hPeq⟩ := hrestr
  refine ⟨P, hPL, ?_⟩
  have hnode : ∀ u : Fin I.k,
      MvPolynomial.eval
          (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
          (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
        MvPolynomial.eval (I.x (rGapPCSModuloIndex I ht selectorBits R) u) P := by
    intro u
    rw [← hPeq, PCP.HarshaSudan.Variety.eval_restrict]
    change MvPolynomial.eval
      (fun i => MvPolynomial.eval
        (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
        (rGapPCSModuloVariety I ht R i)) P = _
    rw [show (fun i => MvPolynomial.eval
        (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
        (rGapPCSModuloVariety I ht R i)) =
      I.x (rGapPCSModuloIndex I ht selectorBits R) u from
        funext (rGapPCSModuloVariety_eval_node I ht R u)]
  simpa only [RGapPCSInstance.Satisfies, hnode] using hcircuit

/-- The concrete typed three-prover verifier named by corrected Lemma A.3. Its point prover has
literal carrier `(Fin m → F) → F`; its variety prover receives a collision-free
`(constraint, anchor)` tag representing the certified degree-`r` three-variable lift and
returns a degree-`r*d` three-variable polynomial. -/
def rGapPCSModuloVerifier {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q : ℕ} (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    (selectorBits : ℕ) :
    AbstractedVerifier
      (Fin m → F)
      (PCP.HarshaSudan.HSPlane F m)
      (RGapPCSVarietyQuestion F m I.t)
      F
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d)
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))
      (RGapPCSModuloRand F m selectorBits) := by
  classical
  let componentOne : RGapPCSModuloRand F m selectorBits → F →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d) → Prop := fun R a g =>
    MvPolynomial.eval R.1.1.2 g.1 = a
  let componentTwo : RGapPCSModuloRand F m selectorBits → F →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)) → Prop := fun R a h =>
    R.1.2 0 = 1 ∨
      (MvPolynomial.eval R.1.2 h.1 = a ∧
        (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
          (fun u => MvPolynomial.eval
            (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u) h.1) = 0)
  exact
    { q := rGapPCSPoint
      q₁ := fun R => R.1.1.1
      q₂ := rGapPCSTaggedVarietyQuestion I ht
      accept := fun R a g h => componentOne R a g ∧ componentTwo R a h
      V₁ := componentOne
      V₂ := componentTwo }

theorem rGapPCSModuloVerifier_accept_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (R : RGapPCSModuloRand F m selectorBits)
    (a : F) (g : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
    (h : ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))) :
    (rGapPCSModuloVerifier I ht hr selectorBits).accept R a g h ↔
      (MvPolynomial.eval R.1.1.2 g.1 = a ∧
        (R.1.2 0 = 1 ∨
          (MvPolynomial.eval R.1.2 h.1 = a ∧
            (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
              (fun u => MvPolynomial.eval
                (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u) h.1) = 0))) := by
  rfl

/-- Claim 12 assembled for the concrete restricted verifier once Theorem 11's plane-point bound
has been specialized to the current point and plane oracles. -/
theorem rGapPCSModuloVerifier_soundness_of_T11 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ q) {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (hno : I.IsNo τ)
    (f : (Fin m → F) → F)
    (fp : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
    (fv : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))
    (hT11 : ∀ L : Finset (MvPolynomial (Fin m) F),
      PCP.HarshaSudan.IsHeavyList f I.d (δ / 2) L →
        Probability.eventProb
          (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) ≤ δ)
    (hjohnson : 16 * ((I.d : ℝ) / (q : ℝ)) ≤ δ ^ 2) :
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
      (rGapPCSModuloVerifier I ht hr selectorBits).accept R
        (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
        (fp ((rGapPCSModuloVerifier I ht hr selectorBits).q₁ R))
        (fv ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ R))) ≤
      δ + 4 * τ / δ +
        4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
        1 / (q : ℝ) + (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by
  classical
  obtain ⟨L, hL⟩ := PCP.HarshaSudan.exists_isHeavyList (m := m) f I.d (δ / 2)
  have hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d :=
    fun P hP => ((hL P).1 hP).1
  have hcard : (L.card : ℝ) ≤ 4 / δ := by
    apply PCP.HarshaSudan.claim12_heavyList_card_le f hδ
    · simpa only [I.card_eq] using hjohnson
    · exact hL
  have hunion :
      Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        (rGapPCSModuloVerifier I ht hr selectorBits).accept R
          (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
          (fp ((rGapPCSModuloVerifier I ht hr selectorBits).q₁ R))
          (fv ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ R))) ≤
        δ + (4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) +
          (4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) + 1 / (q : ℝ)) := by
    refine Probability.eventProb_union3_le_of_bounds
      (A := rGapPCSEvent1 f fp L)
      (B := rGapPCSEvent2 I ht L)
      (C := rGapPCSBadOrEvent3 I ht hr fv L)
      (δA := δ)
      (δB := 4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ))
      (δC := 4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) + 1 / (q : ℝ))
      (fun R hR => ?_) ?_ ?_ ?_
    · have hacc := (rGapPCSModuloVerifier_accept_iff I ht hr R
        (f (rGapPCSPoint R)) (fp R.1.1.1)
        (fv (rGapPCSTaggedVarietyQuestion I ht R))).mp (by
          exact hR)
      exact rGapPCS_accepting_checks_imply_event I ht hr f fp fv L R hacc.1 hacc.2
    · exact rGapPCSEvent1_prob_le f fp L (hT11 L hL)
    · exact rGapPCSEvent2_claim12_le (selectorBits := selectorBits)
        I ht L hτ hno hLdeg hcard
    · exact rGapPCSBadOrEvent3_claim12_le I ht hr hq hδ fv L hLdeg hcard
  calc
    Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
        (rGapPCSModuloVerifier I ht hr selectorBits).accept R
          (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
          (fp ((rGapPCSModuloVerifier I ht hr selectorBits).q₁ R))
          (fv ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ R))) ≤
      δ + (4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) +
        (4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) + 1 / (q : ℝ)) := hunion
    _ = δ + 4 * τ / δ +
        4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
        1 / (q : ℝ) + (I.t : ℝ) / (2 ^ selectorBits : ℕ) := by ring

/-- GS section 4.2.1 property (4), with the two category bounds still exposed.  The first
category is exactly the plane-point outside-list event.  On its complement, an accepting
variety check is covered by Event 2 or the complete line/curve-collision category. -/
theorem rGapPCSModuloVerifier_categorywise_split_of_T11
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ q) {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (hno : I.IsNo τ)
    (f : (Fin m → F) → F)
    (hT11all : ∀
      (fp : PCP.HarshaSudan.HSPlane F m →
        ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
      (L : Finset (MvPolynomial (Fin m) F)),
      PCP.HarshaSudan.IsHeavyList f I.d (δ / 2) L →
        Probability.eventProb
          (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) ≤ δ)
    (hjohnson : 16 * ((I.d : ℝ) / (q : ℝ)) ≤ δ ^ 2) :
    ∃ Q' : Set (Fin m → F),
      (∀ (fp : PCP.HarshaSudan.HSPlane F m →
          ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
        (_fv : RGapPCSVarietyQuestion F m I.t →
          ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))),
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          (rGapPCSModuloVerifier I ht hr selectorBits).q R ∈ Q' ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₁ R
              (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
              (fp ((rGapPCSModuloVerifier I ht hr selectorBits).q₁ R))) ≤ δ) ∧
      (∀ (_fp : PCP.HarshaSudan.HSPlane F m →
          ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
        (fv : RGapPCSVarietyQuestion F m I.t →
          ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))),
        Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          (rGapPCSModuloVerifier I ht hr selectorBits).q R ∉ Q' ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₂ R
              (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
              (fv ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ R))) ≤
          (4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) +
            (4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
              1 / (q : ℝ))) := by
  classical
  obtain ⟨L, hL⟩ := PCP.HarshaSudan.exists_isHeavyList (m := m) f I.d (δ / 2)
  have hLdeg : ∀ P ∈ L, P.totalDegree ≤ I.d :=
    fun P hP => ((hL P).1 hP).1
  have hcard : (L.card : ℝ) ≤ 4 / δ := by
    apply PCP.HarshaSudan.claim12_heavyList_card_le f hδ
    · simpa only [I.card_eq] using hjohnson
    · exact hL
  let Q' : Set (Fin m → F) := {x | ∀ P ∈ L,
    f x ≠ MvPolynomial.eval x P}
  refine ⟨Q', ?_, ?_⟩
  · intro fp _fv
    change Probability.eventProb (rGapPCSEvent1 f fp L) ≤ δ
    exact rGapPCSEvent1_prob_le f fp L (hT11all fp L hL)
  · intro _fp fv
    calc
      Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
          (rGapPCSModuloVerifier I ht hr selectorBits).q R ∉ Q' ∧
            (rGapPCSModuloVerifier I ht hr selectorBits).V₂ R
              (f ((rGapPCSModuloVerifier I ht hr selectorBits).q R))
              (fv ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ R))) ≤
          Probability.eventProb (fun R : RGapPCSModuloRand F m selectorBits =>
            rGapPCSEvent2 I ht L R ∨
              rGapPCSBadOrEvent3 I ht hr fv L R) := by
        apply Probability.eventProb_mono
        intro R hR
        have hagree : ∃ P ∈ L,
            f (rGapPCSPoint R) = MvPolynomial.eval (rGapPCSPoint R) P := by
          have hout := hR.1
          change ¬∀ P ∈ L,
            f (rGapPCSPoint R) ≠ MvPolynomial.eval (rGapPCSPoint R) P at hout
          push Not at hout
          exact hout
        have hvariety : R.1.2 0 = 1 ∨
            (MvPolynomial.eval R.1.2
                (fv (rGapPCSTaggedVarietyQuestion I ht R)).1 =
                f (rGapPCSPoint R) ∧
              (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
                (fun u => MvPolynomial.eval
                  (rGapPCSLiftedNode I
                    (rGapPCSModuloIndex I ht selectorBits R) u)
                  (fv (rGapPCSTaggedVarietyQuestion I ht R)).1) = 0) := by
          exact hR.2
        exact rGapPCS_heavyAgreement_and_varietyAccept_imply_event2_or_badOrEvent3
          I ht hr f fv L R hagree hvariety
      _ ≤ Probability.eventProb (rGapPCSEvent2 (selectorBits := selectorBits) I ht L) +
          Probability.eventProb (rGapPCSBadOrEvent3
            (selectorBits := selectorBits) I ht hr fv L) :=
        Probability.eventProb_or_le _ _
      _ ≤ (4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) +
          (4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
            1 / (q : ℝ)) :=
        add_le_add
          (rGapPCSEvent2_claim12_le (selectorBits := selectorBits)
            I ht L hτ hno hLdeg hcard)
          (rGapPCSBadOrEvent3_claim12_le I ht hr hq hδ fv L hLdeg hcard)

/-- The complete finite GS section 4.2.1 properties of the corrected restricted
verifier.  Exact query regularity uses the tagged curve carrier and exact selector divisibility;
the split inequalities retain the Claim-12 arithmetic until the final strict comparison. -/
theorem rGapPCSModuloVerifier_properties_of_T11
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hq : 2 ≤ q) {ε δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (hno : I.IsNo τ)
    (hdiv : I.t ∣ 2 ^ selectorBits)
    (hT11 : ∀
      (f : (Fin m → F) → F)
      (fp : PCP.HarshaSudan.HSPlane F m →
        ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
      (L : Finset (MvPolynomial (Fin m) F)),
      PCP.HarshaSudan.IsHeavyList f I.d (δ / 2) L →
        Probability.eventProb
          (PCP.HarshaSudan.outsideListAccepts f (rGapPCSPlaneOracle fp) L) ≤ δ)
    (hjohnson : 16 * ((I.d : ℝ) / (q : ℝ)) ≤ δ ^ 2)
    (hfirst : δ < ε / 2)
    (hsecond :
      (4 * τ / δ + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) +
        (4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
          1 / (q : ℝ)) < ε / 2) :
    (rGapPCSModuloVerifier I ht hr selectorBits).Properties ε := by
  classical
  refine
    { decomposes := fun _ _ _ _ => Iff.rfl
      uniform_q := ?_
      uniform_q₁ := ?_
      uniform_q₂ := ?_
      split := ?_ }
  · intro x
    exact rGapPCSPoint_uniform x
  · intro x
    exact rGapPCSPlaneQuestion_uniform x
  · intro x
    exact rGapPCSTaggedVarietyQuestion_uniform_of_dvd I ht hdiv x
  · intro f
    obtain ⟨Q', hleft, hright⟩ :=
      rGapPCSModuloVerifier_categorywise_split_of_T11
        I ht hr hq hδ hτ hno f (fun fp L hL => hT11 f fp L hL) hjohnson
    refine ⟨Q', ?_, ?_⟩
    · intro fp fv
      exact (hleft fp fv).trans_lt hfirst
    · intro fp fv
      exact (hright fp fv).trans_lt hsecond

/-- The honest strategy for the restricted verifier: answer with the polynomial itself and its
literal restrictions to the sampled plane and certified three-dimensional variety. -/
theorem rGapPCSModuloVerifier_completeness {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r m b q selectorBits : ℕ} (I : RGapPCSInstance F r m b q)
    (ht : 0 < I.t) (hr : 1 ≤ r) (hyes : I.IsYes) :
    ∃ (P : (Fin m → F) → F)
      (P₁ : PCP.HarshaSudan.HSPlane F m →
        ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
      (P₂ : RGapPCSVarietyQuestion F m I.t →
        ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))),
      ∀ ρ, (rGapPCSModuloVerifier I ht hr selectorBits).accept ρ
        (P ((rGapPCSModuloVerifier I ht hr selectorBits).q ρ))
        (P₁ ((rGapPCSModuloVerifier I ht hr selectorBits).q₁ ρ))
        (P₂ ((rGapPCSModuloVerifier I ht hr selectorBits).q₂ ρ)) := by
  classical
  obtain ⟨p, hpdeg, hpsat⟩ := hyes
  let P : (Fin m → F) → F := fun x => MvPolynomial.eval x p
  let P₁ : PCP.HarshaSudan.HSPlane F m →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d) := fun plane =>
    ⟨plane.restrict p, (PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mpr
      ((plane.totalDegree_restrict_le p).trans hpdeg)⟩
  let P₂ : RGapPCSVarietyQuestion F m I.t →
      ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)) := fun variety =>
    ⟨PCP.HarshaSudan.Variety.restrict (rGapPCSTaggedVariety I variety) p,
      (PCP.HarshaSudan.mem_degreeLEPolynomialFinset _).mpr (by
        have hV : PCP.HarshaSudan.Variety.DegreeLE (rGapPCSTaggedVariety I variety) r :=
          rGapPCSStaticVariety_degreeLE I hr variety.1 variety.2
        calc
          (PCP.HarshaSudan.Variety.restrict (rGapPCSTaggedVariety I variety) p).totalDegree
              ≤ p.totalDegree * r :=
            PCP.HarshaSudan.Variety.totalDegree_restrict_le hV p
          _ ≤ I.d * r := Nat.mul_le_mul_right r hpdeg
          _ = r * I.d := Nat.mul_comm _ _)⟩
  refine ⟨P, P₁, P₂, ?_⟩
  intro R
  apply (rGapPCSModuloVerifier_accept_iff I ht hr R _ _ _).mpr
  constructor
  · simp only [P, P₁, PCP.HarshaSudan.HSPlane.eval_restrict]
    rfl
  · by_cases hbad : R.1.2 0 = 1
    · exact Or.inl hbad
    · refine Or.inr ⟨?_, ?_⟩
      · change MvPolynomial.eval R.1.2
            (P₂ (rGapPCSTaggedVarietyQuestion I ht R)).1 =
          P (rGapPCSPoint R)
        simp only [P, P₂, PCP.HarshaSudan.Variety.eval_restrict]
        rw [rGapPCSTaggedVariety_question_eq_modulo_of_off I ht R hbad]
        change MvPolynomial.eval
          (fun i => MvPolynomial.eval R.1.2 (rGapPCSModuloVariety I ht R i)) p =
            MvPolynomial.eval (rGapPCSPoint R) p
        rw [rGapPCSModuloVariety_eval_point I ht R hbad]
      · have hnode : ∀ u : Fin I.k,
            MvPolynomial.eval
                (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
                (P₂ (rGapPCSTaggedVarietyQuestion I ht R)).1 =
              MvPolynomial.eval
                (I.x (rGapPCSModuloIndex I ht selectorBits R) u) p := by
          intro u
          simp only [P₂, PCP.HarshaSudan.Variety.eval_restrict]
          rw [rGapPCSTaggedVariety_question_eq_modulo_of_off I ht R hbad]
          change MvPolynomial.eval
              (fun i => MvPolynomial.eval
                (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
                (rGapPCSModuloVariety I ht R i)) p = _
          rw [show (fun i => MvPolynomial.eval
              (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
              (rGapPCSModuloVariety I ht R i)) =
            I.x (rGapPCSModuloIndex I ht selectorBits R) u from
              funext (rGapPCSModuloVariety_eval_node I ht R u)]
        change (I.A (rGapPCSModuloIndex I ht selectorBits R)).eval
          (fun u => MvPolynomial.eval
            (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
            (P₂ (rGapPCSTaggedVarietyQuestion I ht R)).1) = 0
        rw [show (fun u => MvPolynomial.eval
            (rGapPCSLiftedNode I (rGapPCSModuloIndex I ht selectorBits R) u)
            (P₂ (rGapPCSTaggedVarietyQuestion I ht R)).1) =
          fun u => MvPolynomial.eval
            (I.x (rGapPCSModuloIndex I ht selectorBits R) u) p from funext hnode]
        exact hpsat (rGapPCSModuloIndex I ht selectorBits R)

/-! ## Lemma A.3 -/

/-- **Corrected Lemma A.3**, cited from applying the MIP system of
Harsha--Sudan [15, Section 3.6] to restricted `GapPCS` instances.

> There exists a polynomial `p` such that if `ε, r, m, b, q` satisfy
> `q(n) ≥ poly(r(n))·(b(n)/ε(n))` then `rGapPCS_{ε,r,m,b,q}` has a `3`-prover MIP proof with
> perfect completeness, soundness `O(ε(n))`, answer length `poly(b(n))·log q(n)`, and randomness
> `O(log N + m(n)·log q(n))`, where `N` is the size of the `GapPCS` instance; furthermore the
> size of the first prover oracle is `q(n)^{m(n)}` and its answer length is `log q(n)`.

**Proof outline.** The source verifier samples the complete joint tape for its
point, plane, variety, and constraint choices, then performs the two consistency checks and the
circuit check. Claim 12 bounds the acceptance probability on a NO instance only after
that whole average; no pointwise strengthening or cancellation is used. For arbitrary positive
`t`, the corrected binary selector uses `clog₂(t*q)` bits and reduction modulo `t`. A set of
constraints of uniform mass `u` then has selected mass at most `u+t/2^selectorBits`, and the latter
term is at most `1/q`. The source also explicitly assumes `t ≤ q^(2m)` in §3.6.

Harsha--Sudan's exact auxiliary-answer bound is
`O((d * R * k^(1/R) + R)^R * log q)`. After restriction to a bivariate degree-`r` variety, the
coefficient bound depends on `d*r`; the printed GS conclusion `poly(b) * log q` therefore needs
an upper relation between `r` and `b`. The corrected statement assumes `r ≤ b` (`ERRATA.md` E44)
and keeps the conclusion `poly(b) * log q`.

The target names the concrete `rGapPCSModuloVerifier`, whose typed carriers are the literal point
space `(Fin m → F)` with field answers, planes with degree-`d` bivariate answers, and tagged
`(constraint, anchor)` questions with degree-`r*d` answers. Each tag represents the certified
variety `Q(u,v)+α(t-1)`, selected canonically from `I.variety`; no grid or generic interpolation
remains, and coincident polynomial tuples from different constraints are not merged.
Consequently the exact `q^m` first-prover size and field-element answer are properties of this
verifier itself, and no verifier is existentially chosen after inspecting the promise case.

The paper's printed asymptotic soundness does not follow literally from Claim 12 with the same
GapPCS parameter: minimizing `δ+4τ/δ` gives order `sqrt τ`, not order `τ`. The corrected statement
therefore retains Claim 12's exact finite expression, its low-degree-test field hypotheses, the
bad-slice mass `1/q`, and the exact modulo-selector bias. Corollary A.4 may subsequently rescale
its constant gap parameter, but A.3 does not hide that operation.

This is per instance because `N` (represented here by `t`) is not determined by `n`. Exact
uniform marginals and GS §4.2.1's split property are not conclusions of Lemma A.3; they are
proved separately for Corollary A.4. -/
theorem lemma_A3 :
    ∃ answerPoly : ℕ → ℕ, IsPolyBounded answerPoly ∧ (∀ u, 1 ≤ answerPoly u) ∧
      ∃ c₀ c₁ : ℕ, ∃ answerLengthConst randomnessConst : ℝ,
        0 < answerLengthConst ∧ 0 < randomnessConst ∧
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
          (r m b q : ℕ) (I : RGapPCSInstance F r m b q)
          (ht : 0 < I.t) (hr : 1 ≤ r) (hm : 1 ≤ m) (hrb : r ≤ b)
          (hq : 2 ≤ q) (hsize : I.t ≤ q ^ (2 * m)) (δ τ : ℝ),
          0 < δ → δ ≤ 1 → 0 ≤ τ → 0 < I.d →
          (c₀ : ℝ) * I.d * ((m : ℝ) / δ) ^ c₁ ≤ (q : ℝ) →
          (4 : ℝ) * (I.d + 1) ≤ (δ / 2) * q →
          ((PCP.HarshaSudan.degreeLEPolynomialFinset F m I.d).card : ℝ) *
              Real.exp (-((δ / 2) / 2 * (q : ℝ) ^ m) *
                (Real.log ((δ / 2) * q / 2) - 1)) < 1 →
          16 * ((I.d : ℝ) / q) ≤ δ ^ 2 →
          let selectorBits := Nat.clog 2 (I.t * q)
          let V := rGapPCSModuloVerifier I ht hr selectorBits
          let PlaneAnswer := ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d)
          let VarietyQuestion :=
            RGapPCSVarietyQuestion F m I.t
          let VarietyAnswer :=
            ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))
          let auxiliaryAnswerBits :=
            Nat.clog 2 (max (Fintype.card PlaneAnswer) (Fintype.card VarietyAnswer))
          let randomBits := Nat.clog 2
            (Fintype.card (RGapPCSModuloRand F m selectorBits))
          Fintype.card (Fin m → F) = q ^ m ∧
          Fintype.card F = q ∧
          I.t ≤ 2 ^ selectorBits ∧
          Fintype.card PlaneAnswer ≤ 2 ^ auxiliaryAnswerBits ∧
          Fintype.card VarietyAnswer ≤ 2 ^ auxiliaryAnswerBits ∧
          (Nat.clog 2 (Fintype.card F) : ℝ) ≤
            answerLengthConst * Real.log ((q : ℝ) + 2) ∧
          (auxiliaryAnswerBits : ℝ) ≤
            answerLengthConst * (answerPoly b : ℝ) * Real.log ((q : ℝ) + 2) ∧
          (randomBits : ℝ) ≤ randomnessConst *
            (Real.log ((I.t : ℝ) + 2) + (m : ℝ) * Real.log ((q : ℝ) + 2)) ∧
          (∀ ρ a a₁ a₂,
            V.accept ρ a a₁ a₂ ↔ (V.V₁ ρ a a₁ ∧ V.V₂ ρ a a₂)) ∧
          (I.IsYes →
            ∃ (P : (Fin m → F) → F)
              (P₁ : PCP.HarshaSudan.HSPlane F m → PlaneAnswer)
              (P₂ : VarietyQuestion → VarietyAnswer),
              ∀ ρ, V.accept ρ (P (V.q ρ)) (P₁ (V.q₁ ρ)) (P₂ (V.q₂ ρ))) ∧
          (I.IsNo τ →
            ∀ (P : (Fin m → F) → F)
              (P₁ : PCP.HarshaSudan.HSPlane F m → PlaneAnswer)
              (P₂ : VarietyQuestion → VarietyAnswer),
              Probability.eventProb (fun ρ : RGapPCSModuloRand F m selectorBits =>
                V.accept ρ (P (V.q ρ)) (P₁ (V.q₁ ρ)) (P₂ (V.q₂ ρ))) ≤
                δ + 4 * τ / δ +
                  4 * ((r * I.d : ℕ) : ℝ) / (δ * ((q : ℝ) - 1)) +
                  1 / (q : ℝ) + (I.t : ℝ) / (2 ^ selectorBits : ℕ)) := by
  let answerPoly : ℕ → ℕ := fun u => (u + 2) ^ 6
  refine ⟨answerPoly, ?_, ?_, ?_⟩
  · exact ⟨1, 6, fun n => by simp [answerPoly]⟩
  · intro u
    simp only [answerPoly]
    exact Nat.one_le_pow 6 (u + 2) (by omega)
  · obtain ⟨c₀, c₁, hc₀, hc₁, hT11⟩ := PCP.HarshaSudan.exists_planePointLowDegreeTest.{0}
    refine ⟨c₀, c₁, 3, 30, by norm_num, by norm_num, ?_⟩
    intro F _ _ _ r m b q I ht hr hm hrb hq hsize δ τ hδ hδone hτ hd
      hfield hmean hunion hjohnson
    dsimp only
    have hclogLog (x : ℕ) (hx : 2 ≤ x) :
        (Nat.clog 2 x : ℝ) ≤ 3 * Real.log ((x : ℝ) + 2) := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith
      have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
      have hceil : (Nat.clog 2 x : ℝ) < Real.logb 2 x + 1 := by
        rw [← Real.natCeil_logb_natCast]
        exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hxone)
      have hxpos : (0 : ℝ) < x := by positivity
      have hlogmono : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 2) := by
        apply Real.log_le_log hxpos
        linarith
      have hlognonneg : (0 : ℝ) ≤ Real.log (x : ℝ) := Real.log_nonneg hxone
      have hdiv : Real.log (x : ℝ) / Real.log 2 ≤
          2 * Real.log ((x : ℝ) + 2) := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith
      have hlogfour : (1 : ℝ) ≤ Real.log 4 := by
        calc
          (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
          _ = Real.log 4 := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num,
              Real.log_mul (by norm_num) (by norm_num)]
            ring
      have htarget : (1 : ℝ) ≤ Real.log ((x : ℝ) + 2) := by
        calc
          (1 : ℝ) ≤ Real.log 4 := hlogfour
          _ ≤ Real.log ((x : ℝ) + 2) := by
            apply Real.log_le_log (by norm_num)
            exact_mod_cast (show 4 ≤ x + 2 by omega)
      rw [Real.logb] at hceil
      linarith
    have hpointBits : (Nat.clog 2 (Fintype.card F) : ℝ) ≤
        3 * Real.log ((q : ℝ) + 2) := by
      simpa only [I.card_eq] using hclogLog q hq
    have hauxBits :
        (Nat.clog 2
          (max
            (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
            (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))) : ℝ) ≤
          3 * (answerPoly b : ℝ) * Real.log ((q : ℝ) + 2) := by
      have hplaneExponent : (I.d + 1) ^ 2 ≤ (b + 2) ^ 6 := by
        calc
          (I.d + 1) ^ 2 ≤ (b + 2) ^ 2 :=
            Nat.pow_le_pow_left (Nat.add_le_add I.d_le (by omega)) 2
          _ ≤ (b + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have hrd : r * I.d ≤ b * b := Nat.mul_le_mul hrb I.d_le
      have hvarietyBase : r * I.d + 1 ≤ (b + 2) ^ 2 := by
        calc
          r * I.d + 1 ≤ b * b + 1 := Nat.add_le_add_right hrd 1
          _ ≤ (b + 2) ^ 2 := by nlinarith
      have hvarietyExponent : (r * I.d + 1) ^ 3 ≤ (b + 2) ^ 6 := by
        calc
          (r * I.d + 1) ^ 3 ≤ ((b + 2) ^ 2) ^ 3 :=
            Nat.pow_le_pow_left hvarietyBase 3
          _ = (b + 2) ^ 6 := by ring
      have hplaneCard :
          Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d) ≤
            q ^ ((b + 2) ^ 6) := by
        rw [Fintype.card_coe]
        calc
          (PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d).card ≤
              Fintype.card F ^ ((I.d + 1) ^ 2) :=
            PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F 2 I.d
          _ = q ^ ((I.d + 1) ^ 2) := by rw [I.card_eq]
          _ ≤ q ^ ((b + 2) ^ 6) :=
            Nat.pow_le_pow_right (by omega) hplaneExponent
      have hvarietyCard :
          Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)) ≤
            q ^ ((b + 2) ^ 6) := by
        rw [Fintype.card_coe]
        calc
          (PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)).card ≤
              Fintype.card F ^ ((r * I.d + 1) ^ 3) :=
            PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F 3 (r * I.d)
          _ = q ^ ((r * I.d + 1) ^ 3) := by rw [I.card_eq]
          _ ≤ q ^ ((b + 2) ^ 6) :=
            Nat.pow_le_pow_right (by omega) hvarietyExponent
      have hmaxCard :
          max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))) ≤
            q ^ ((b + 2) ^ 6) := max_le hplaneCard hvarietyCard
      have hauxNat : Nat.clog 2
            (max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))) ≤
          (b + 2) ^ 6 * Nat.clog 2 q := by
        apply Nat.clog_le_of_le_pow
        calc
          max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))) ≤
            q ^ ((b + 2) ^ 6) := hmaxCard
          _ ≤ (2 ^ Nat.clog 2 q) ^ ((b + 2) ^ 6) :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) q) _
          _ = 2 ^ ((b + 2) ^ 6 * Nat.clog 2 q) := by
            rw [← pow_mul, Nat.mul_comm]
      calc
        (Nat.clog 2
            (max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)))) : ℝ) ≤
          ((b + 2) ^ 6 : ℕ) * Nat.clog 2 q := by exact_mod_cast hauxNat
        _ ≤ ((b + 2) ^ 6 : ℕ) * (3 * Real.log ((q : ℝ) + 2)) := by
          gcongr
          exact hclogLog q hq
        _ = 3 * (answerPoly b : ℝ) * Real.log ((q : ℝ) + 2) := by
          simp only [answerPoly]
          push_cast
          ring
    have hrandomBits :
        (Nat.clog 2
          (Fintype.card (RGapPCSModuloRand F m (Nat.clog 2 (I.t * q)))) : ℝ) ≤
          30 * (Real.log ((I.t : ℝ) + 2) +
            (m : ℝ) * Real.log ((q : ℝ) + 2)) := by
      have hcardRand (s : ℕ) :
          Fintype.card (RGapPCSModuloRand F m s) =
            q ^ (3 * m + 5) * 2 ^ s := by
        simp only [RGapPCSModuloRand, PCP.HarshaSudan.FullMIPRand, PCP.HarshaSudan.HSPlane,
          Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, I.card_eq]
        ring
      let cq := Nat.clog 2 q
      let ct := Nat.clog 2 I.t
      let s := Nat.clog 2 (I.t * q)
      have hs : s ≤ ct + cq := by
        apply Nat.clog_le_of_le_pow
        calc
          I.t * q ≤ 2 ^ ct * 2 ^ cq := Nat.mul_le_mul
            (Nat.le_pow_clog (by norm_num) I.t)
            (Nat.le_pow_clog (by norm_num) q)
          _ = 2 ^ (ct + cq) := (Nat.pow_add _ _ _).symm
      have hcardUpper :
          Fintype.card (RGapPCSModuloRand F m s) ≤
            2 ^ (ct + (3 * m + 6) * cq) := by
        rw [hcardRand]
        calc
          q ^ (3 * m + 5) * 2 ^ s ≤
              (2 ^ cq) ^ (3 * m + 5) * 2 ^ (ct + cq) :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) q) _)
              (Nat.pow_le_pow_right (by norm_num) hs)
          _ = 2 ^ (ct + (3 * m + 6) * cq) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
      have hbitsNat :
          Nat.clog 2 (Fintype.card (RGapPCSModuloRand F m s)) ≤
            ct + (3 * m + 6) * cq := Nat.clog_le_of_le_pow hcardUpper
      have htClog : (ct : ℝ) ≤ 3 * Real.log ((I.t : ℝ) + 2) := by
        by_cases htone : I.t = 1
        · simp [ct, htone]
          positivity
        · exact hclogLog I.t (by omega)
      have hqClog : (cq : ℝ) ≤ 3 * Real.log ((q : ℝ) + 2) :=
        hclogLog q hq
      have hcoeff : 3 * m + 6 ≤ 9 * m := by omega
      have hlogt : (0 : ℝ) ≤ Real.log ((I.t : ℝ) + 2) := by
        apply Real.log_nonneg
        have htcast : (0 : ℝ) ≤ I.t := by positivity
        linarith
      have hlogq : (0 : ℝ) ≤ Real.log ((q : ℝ) + 2) := by
        apply Real.log_nonneg
        have hqcast : (0 : ℝ) ≤ q := by positivity
        linarith
      have hcoeffR : ((3 * m + 6 : ℕ) : ℝ) ≤ ((9 * m : ℕ) : ℝ) := by
        exact_mod_cast hcoeff
      have hproduct : ((3 * m + 6 : ℕ) : ℝ) * (cq : ℝ) ≤
          ((9 * m : ℕ) : ℝ) * (3 * Real.log ((q : ℝ) + 2)) :=
        mul_le_mul hcoeffR hqClog (by positivity) (by positivity)
      change (Nat.clog 2 (Fintype.card (RGapPCSModuloRand F m s)) : ℝ) ≤ _
      calc
        (Nat.clog 2 (Fintype.card (RGapPCSModuloRand F m s)) : ℝ) ≤
            (ct : ℝ) + ((3 * m + 6) * cq : ℕ) := by exact_mod_cast hbitsNat
        _ = (ct : ℝ) + ((3 * m + 6 : ℕ) : ℝ) * (cq : ℝ) := by
          push_cast
          rfl
        _ ≤ 3 * Real.log ((I.t : ℝ) + 2) +
            ((9 * m : ℕ) : ℝ) * (3 * Real.log ((q : ℝ) + 2)) :=
          add_le_add htClog hproduct
        _ ≤ 30 * (Real.log ((I.t : ℝ) + 2) +
            (m : ℝ) * Real.log ((q : ℝ) + 2)) := by
          push_cast
          nlinarith
    have hselector : I.t ≤ 2 ^ Nat.clog 2 (I.t * q) := by
      exact (Nat.le_mul_of_pos_right I.t (by omega)).trans
        (Nat.le_pow_clog (by norm_num) (I.t * q))
    have hplaneAlphabet :
        Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d) ≤
          2 ^ Nat.clog 2
            (max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))) ) := by
      exact (le_max_left _ _).trans (Nat.le_pow_clog (by norm_num) _)
    have hvarietyAlphabet :
        Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d)) ≤
          2 ^ Nat.clog 2
            (max
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 2 I.d))
              (Fintype.card ↥(PCP.HarshaSudan.degreeLEPolynomialFinset F 3 (r * I.d))) ) := by
      exact (le_max_right _ _).trans (Nat.le_pow_clog (by norm_num) _)
    refine ⟨by simp [I.card_eq], I.card_eq, hselector, hplaneAlphabet,
      hvarietyAlphabet, hpointBits, hauxBits, hrandomBits, ?_, ?_, ?_⟩
    · intro ρ a a₁ a₂
      rfl
    · exact rGapPCSModuloVerifier_completeness I ht hr
    · intro hno P P₁ P₂
      apply rGapPCSModuloVerifier_soundness_of_T11 I ht hr hq hδ hτ hno P P₁ P₂
      · intro L hL
        exact hT11 F m I.d δ hδ hδone hd
          (by simpa only [I.card_eq] using hfield)
          (by simpa only [I.card_eq] using hmean)
          (by simpa only [I.card_eq] using hunion)
          P (rGapPCSPlaneOracle P₁) L (rGapPCSPlaneOracle_degreeLE P₁) hL
      · simpa only [I.card_eq] using hjohnson

/-! ## Corollary A.4

The paper writes `ℓ(n) = m(n)^{O(m(n)} · n^{1+O(1/m(n))}` at GS Corollary A.4 -- a missing
closing parenthesis on the exponent, evidently meaning `m(n)^{O(m(n))}`. The proof of GS
Corollary A.4 opens "Assume without loss of generality that `m(n) ≤ log n/(3 log log n)`",
an unproved reduction to that case which we carry as a hypothesis below (as the paper
itself does, deferring the "larger `m(·)`" case with "the requirements ... become weaker"). -/

/-- Corollary A.4's choice `b(n) = m(n)·n^{1/m(n)}`. -/
def corollaryB (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  (m n : ℝ) * (n : ℝ) ^ ((m n : ℝ)⁻¹)

/-- Corollary A.4's choice `q(n) = (b(n)/ε)·poly(m(n))`, with the `poly(m(n))`
witness bumped by `+1` so that `q(n) > 0` unconditionally on the witness `polyM`
(see `firstProverSize_lt_ell`). -/
def corollaryQ (m : ℕ → ℕ) (ε : ℝ) (polyM : ℕ → ℕ) (n : ℕ) : ℝ :=
  corollaryB m n / ε * ((polyM (m n) : ℝ) + 1)

/-- Corollary A.4's choice `ℓ(n) = poly(b(n))·q(n)^{m(n)}`, with the
`poly(b(n))` witness bumped by `+2` so that `q(n)^{m(n)} < ℓ(n)` unconditionally on the witness
`polyB` (see `firstProverSize_lt_ell`; a `+1` bump would only give `≤` when `polyB = 0`). -/
def corollaryEll (m : ℕ → ℕ) (ε : ℝ) (polyM polyB : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((polyB ⌈corollaryB m n⌉₊ : ℝ) + 2) * corollaryQ m ε polyM n ^ (m n)

section ArithmeticLemmas

variable {m : ℕ → ℕ} {n : ℕ}

/-- `(log n)^3 ≤ n^{1/m(n)}`, the exponentiated form of Corollary A.4's `WLOG` hypothesis
`m(n) ≤ log n/(3 log log n)`; the intermediate step of `b_ge_log`. -/
theorem rpow_inv_ge_log_pow_three (hm1 : 1 ≤ m n) (hlog : 1 ≤ Real.log n)
    (hll : 0 < Real.log (Real.log n))
    (hmn : (m n : ℝ) ≤ Real.log n / (3 * Real.log (Real.log n))) :
    Real.log n ^ 3 ≤ (n : ℝ) ^ ((m n : ℝ)⁻¹) := by
  have hmR : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le one_pos hmR
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    by_contra h
    push Not at h
    have := Real.log_nonpos (by positivity : (0 : ℝ) ≤ (n : ℝ)) h
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hc : (0 : ℝ) < 3 * Real.log (Real.log n) := by linarith
  have hstep : (m n : ℝ) * (3 * Real.log (Real.log n)) ≤ Real.log n := by
    rw [le_div_iff₀ hc] at hmn
    exact hmn
  have hinv : 3 * Real.log (Real.log n) ≤ (m n : ℝ)⁻¹ * Real.log n := by
    rw [← div_eq_inv_mul, le_div_iff₀ hmpos]
    calc 3 * Real.log (Real.log n) * (m n : ℝ)
        = (m n : ℝ) * (3 * Real.log (Real.log n)) := by ring
      _ ≤ Real.log n := hstep
  have hlogpos : (0 : ℝ) < Real.log n := by linarith
  have hlhs_pos : (0 : ℝ) < Real.log n ^ 3 := by positivity
  have hrhs_pos : (0 : ℝ) < (n : ℝ) ^ ((m n : ℝ)⁻¹) := Real.rpow_pos_of_pos hnpos _
  apply (Real.log_le_log_iff hlhs_pos hrhs_pos).mp
  rw [Real.log_pow, Real.log_rpow hnpos]
  push_cast
  linarith [hinv]

/-- `log n ≤ (log n)^3` for `log n ≥ 1`, the second (elementary) step of `b_ge_log`. -/
theorem log_le_log_pow_three (hlog : 1 ≤ Real.log n) : Real.log n ≤ Real.log n ^ 3 := by
  calc Real.log n = Real.log n ^ 1 := (pow_one _).symm
    _ ≤ Real.log n ^ 3 := by
        apply pow_le_pow_right₀ hlog
        norm_num

/-- **`b(n) ≥ log n`** (proof of Corollary A.4: "Note that this makes `b(n) ≥ log n`"), the first
side condition Lemma A.2 needs, under Corollary A.4's own "assume without loss of generality
`m(n) ≤ log n/(3 log log n)`". -/
theorem b_ge_log (hm1 : 1 ≤ m n) (hlog : 1 ≤ Real.log n) (hll : 0 < Real.log (Real.log n))
    (hmn : (m n : ℝ) ≤ Real.log n / (3 * Real.log (Real.log n))) :
    Real.log n ≤ corollaryB m n := by
  have hmR : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
  have hrpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((m n : ℝ)⁻¹) := by positivity
  have hstep : (n : ℝ) ^ ((m n : ℝ)⁻¹) ≤ corollaryB m n :=
    le_mul_of_one_le_left hrpow_nonneg hmR
  calc Real.log n ≤ Real.log n ^ 3 := log_le_log_pow_three hlog
    _ ≤ (n : ℝ) ^ ((m n : ℝ)⁻¹) := rpow_inv_ge_log_pow_three hm1 hlog hll hmn
    _ ≤ corollaryB m n := hstep

/-- **`(b(n)/m(n))^{m(n)} ≥ n`**, the second side condition Lemma A.2 needs;
in fact `corollaryB m n / m n = n^{1/m(n)}` exactly, so `(b(n)/m(n))^{m(n)} = n` on the nose. -/
theorem b_div_m_pow_ge (hm1 : 1 ≤ m n) : (n : ℝ) ≤ (corollaryB m n / m n) ^ (m n) := by
  have hmR : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le one_pos hmR
  have hmne : (m n : ℝ) ≠ 0 := hmpos.ne'
  have hdiv : corollaryB m n / (m n : ℝ) = (n : ℝ) ^ ((m n : ℝ)⁻¹) := by
    unfold corollaryB
    field_simp
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hrpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((m n : ℝ)⁻¹) := by positivity
  have heq : ((n : ℝ) ^ ((m n : ℝ)⁻¹)) ^ (m n) = (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((m n : ℝ)⁻¹)) (m n), ← Real.rpow_mul hnnonneg,
      inv_mul_cancel₀ hmne, Real.rpow_one]
  rw [hdiv, heq]

/-- **`q(n)^{m(n)} < ℓ(n)`** (proof of Corollary A.4: "the size of the first prover is
`q(n)^{m(n)} < ℓ(n)`"), the strict "first-prover-size" bound. Holds unconditionally, by
construction: `corollaryEll` bumps the `poly(b(n))` witness by `+2` precisely so that this
inequality is strict, given only that `q(n) > 0` (which needs `ε > 0`). -/
theorem firstProverSize_lt_ell (ε : ℝ) (hε : 0 < ε) (polyM polyB : ℕ → ℕ) (hm1 : 1 ≤ m n)
    (hlog : 1 ≤ Real.log n) :
    corollaryQ m ε polyM n ^ (m n) < corollaryEll m ε polyM polyB n := by
  have hmR : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1
  have hbpos : (0 : ℝ) < corollaryB m n := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by
      by_contra h
      push Not at h
      have := Real.log_nonpos (by positivity : (0 : ℝ) ≤ (n : ℝ)) h
      linarith
    unfold corollaryB
    have : (0:ℝ) < (m n : ℝ) := lt_of_lt_of_le one_pos hmR
    positivity
  have hqpos : (0 : ℝ) < corollaryQ m ε polyM n := by
    unfold corollaryQ
    positivity
  have hqpow_pos : (0 : ℝ) < corollaryQ m ε polyM n ^ (m n) := by positivity
  have hcoeff_nonneg : (0 : ℝ) ≤ (polyB ⌈corollaryB m n⌉₊ : ℝ) := by positivity
  unfold corollaryEll
  nlinarith [hqpow_pos, hcoeff_nonneg]

end ArithmeticLemmas

/-! ## The Corollary-A.4 field-tower obstruction -/

/-- The first-prover carrier forced by the explicit Lemma-A.2 field tower is already at least
quadratic in the routing capacity.  Here `h=|H|`, `q=|F|`, and `k=[F:H]`: routing gives
`C*n ≤ h^mm`, while the outer-field degree and low-degree-test headroom make `F/H` proper.
Consequently `2 ≤ k`, so `q^mm = h^(k*mm) ≥ (C*n)^2`.

This is the exact obstruction to Corollary A.4's printed linear-in-`n` first-prover bound
(`ERRATA.md` E47).  It does not use the three extra point coordinates present in the corrected A.2 instance,
so the point-question carrier is larger still. -/
theorem firstProverSize_ge_sq_of_properFieldTower
    {C n mm h q k : ℕ}
    (hcapacity : C * n ≤ h ^ mm)
    (hh : 2 ≤ h) (hq : q = h ^ k) (hproper : h < q) :
    (C * n) ^ 2 ≤ q ^ mm := by
  have hk : 2 ≤ k :=
    PCP.HarshaSudan.Obstruction.outerDegree_ge_two hh hq hproper
  have hexp : 2 * mm ≤ k * mm := Nat.mul_le_mul_right mm hk
  calc
    (C * n) ^ 2 ≤ (h ^ mm) ^ 2 := Nat.pow_le_pow_left hcapacity 2
    _ = h ^ (2 * mm) := by simp only [pow_mul, Nat.mul_comm]
    _ ≤ h ^ (k * mm) := Nat.pow_le_pow_right (by omega) hexp
    _ = (h ^ k) ^ mm := by rw [pow_mul]
    _ = q ^ mm := by rw [hq]

/-- **Corollary A.4 parameter arithmetic** (proof of Corollary A.4): the paper's
printed asymptotic calculation for `b, r, q, ℓ`: `b(n) ≥ log n`,
`(b(n)/m(n))^{m(n)} ≥ n`, `r(n) = c·m(n)`, and the strict first-prover-size bound
`q(n)^{m(n)} < ℓ(n)`.

This combines `b_ge_log`, `b_div_m_pow_ge`, `firstProverSize_lt_ell` (and the trivial `r(n) = c·
m(n)`) into the single conjunction the corollary's proof draws on. It does **not** re-derive
the corrected explicit `lemma_A2`'s field-tower/routing hypotheses or `lemma_A3`'s external MIP
conclusion. Combining them requires the explicit finite-field schedule used by `lemma_A2`,
rounding of the real-valued `b, q, ℓ` here, and one polynomial dominating the A.2 and A.3
requirements -- the paper's unstated "poly(m(n)) ... such that it satisfies the requirements in
both Lemmas A.2 and A.3". This is done in `corollary_A4`. -/
theorem corollaryA4_parameterArithmetic (m : ℕ → ℕ) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (c : ℕ) (polyM polyB : ℕ → ℕ)
    (hm1 : 1 ≤ m n) (hlog : 1 ≤ Real.log n) (hll : 0 < Real.log (Real.log n))
    (hmn : (m n : ℝ) ≤ Real.log n / (3 * Real.log (Real.log n))) :
    Real.log n ≤ corollaryB m n ∧
      (n : ℝ) ≤ (corollaryB m n / m n) ^ (m n) ∧
      (c * m n : ℝ) = (c * m n : ℝ) ∧
      corollaryQ m ε polyM n ^ (m n) < corollaryEll m ε polyM polyB n :=
  ⟨b_ge_log hm1 hlog hll hmn, b_div_m_pow_ge hm1, rfl,
    firstProverSize_lt_ell ε hε polyM polyB hm1 hlog⟩

/-- Every exact-size 3SAT instance has at least one variable and one clause.  This removes the
finite-prefix case from Corollary A.4: its A.2 construction is required only at sizes where a
formula exists. -/
theorem sizedThreeSAT_size_two_le {n : ℕ} (φ : PCP.SizedThreeSAT n) : 2 ≤ n := by
  obtain ⟨clause, clauses, hclauses⟩ : ∃ clause clauses,
      φ.1.clauses = clause :: clauses := by
    cases h : φ.1.clauses with
    | nil => exact False.elim (φ.1.clauses_nonempty h)
    | cons clause clauses => exact ⟨clause, clauses, rfl⟩
  have hvars : 0 < φ.1.numVars := by
    by_contra h
    have hzero : φ.1.numVars = 0 := by omega
    have hempty : IsEmpty (Fin φ.1.numVars) := by
      rw [hzero]
      infer_instance
    exact isEmptyElim clause.lit1.var
  rw [← φ.2]
  simp only [PCP.threeSATSize, hclauses, List.length_cons]
  omega

end
end
end PCP.GoldreichSudan
