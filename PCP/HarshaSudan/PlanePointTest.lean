import PCP.Polynomial.AffineSubstitution
import Codes.ReedMuller.ListDecodingBound
import PCP.LDT.SubspaceListDecoding
import Probability.Events.Averaging
import Probability.Events.PairwiseAgreement
import PCP.MRLowDegree.Theorems
import Probability.Events.ThresholdDensity
import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import Probability.Events.Chernoff
import PCP.LDT.Sampling
import PCP.RazSafra.Lemma4.LeadingForms
import PCP.RazSafra.LowDegreeTest
import PCP.DHK.Filler.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Probability.Average.Lemmas
import Probability.Average.Product
import Probability.Average.L2

/-!
# Harsha–Sudan §3.3 / Appendix C — the Plane-Point low-degree test

This file formalizes §3.3 and Appendix C of

> Harsha, Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

The chain is: Raz–Safra's Theorem 31, proved here from the Moshkovitz--Raz (MR) plane decoder
and sharp degree consolidation, → Lemma 32 → Lemma 33 → Theorem 11.

## Implementation notes

* **Theorem 31 is proved through Moshkovitz--Raz.**
  `exists_razSafra_planePointTest` specializes the MR plane-vs-point list decoder
  to `H = F`, canonicalizes the raw plane table, and lowers the decoder's initial
  degree `m*d` to `d` using complete-plane explanation mass. The `PCP.RazSafra`
  component is not used for this step: its line-conditioned sampler is a different
  distribution from the plane sampler here.

* **Planes are indexed by the paper's parametrisation triple** `(a, b, c)`
  (`HSPlane`), which is exactly what the verifier's `3m log q` random bits sample
  (step 1 of the MIP verifier, §3.4).  See the errata below.

## Errata in the paper

1. §3.3 vs. step 1 of the MIP verifier (§3.4).  §3.3 fixes "some canonical parametrization …
   for every plane", so `f_planes` is indexed by planes *as sets*; but the verifier
   samples `a, b, c ∈ 𝔽^m` uniformly.  With uniform `(a,b,c)` a `≈ 2/q^{m-1}`
   fraction of the samples are **degenerate** (`b, c` linearly dependent, so
   `℘_{a,b,c}` is not a 2-flat), and distinct `(b,c)` give the same point set.  The
   randomness count `3m log q` is the *parametrisation* count, not a count of
   planes.  We index by the triple; Theorem 11/31 are stated in the paper for the
   set-indexed oracle.

2. **The "point" of the plane-point test must be sampled with the plane.**
   The Plane-Point Test of §3.3 picks `x` first and then a plane through `x`; the
   MIP verifier of §3.4 instead uses `x = a`, the plane's base point.  For a *triple*-indexed
   oracle these two are **not** the same distribution-of-events, and the identity
   `E_℘[success probability of ℘] = Pr_{x,℘}[LDT accepts]` (Appendix C)
   *fails* for the base-point form.  Concrete counterexample: take `𝔽 = 𝔽₂`,
   `m = 1`, `f ≡ 0`, and `f_planes(a,b,c) := X₀` (the coordinate polynomial).  Then
   `Pr_{a,b,c}[eval 0 (f_planes ℘) = f a] = Pr[0 = 0] = 1`, while
   `E_℘[success probability of ℘] = Pr_{℘,t}[t₀ = 0] = 1/2`.
   The two agree only for a *reparametrisation-covariant* oracle, which is the
   formal content of the paper's "fix a canonical parametrization".  We therefore
   define `ldtAcceptProb` on the pair space `(℘, t)` — where `℘.pointAt t` is
   uniform and `℘` is a uniformly random plane through it — and keep the paper's
   literal base-point predicate as `ldtAccepts`.  (`ldtAccepts` and `ldtAcceptProb`
   agree only for an oracle satisfying the reparametrisation-covariance condition
   `∀ ℘ t s, eval s (fp (℘.pointAt t, ℘.2.1, ℘.2.2)) = eval (t + s) (fp ℘)`, which
   is not assumed anywhere below.)

3. Proof of Lemma 33.  Its Chebyshev display relies on the (true, but
   unstated) **pairwise independence** of the plane sampler — that for `t₁ ≠ t₂`
   the pair `(℘(t₁), ℘(t₂))` is uniform on `(𝔽^m)²` — which is what gives
   `Var_℘[γ_i] ≤ ρ_i/|𝔽|²`.  That is `planeSampler_pairwiseIndependent` below.
   Moreover the union bound `Pr[∃ i, γ_i > 7δ/8] ≤ l × 64ρ_i/(δ²|𝔽|²)` leaves `i`
   unquantified on the right-hand side; it should be `max_i ρ_i` (or a sum over `i`).

4. Proof of Lemma 32.  The display writes `δ^c/2c₃` where `δ^{c₂}/2c₃` is meant.

5. Proof of Lemma 33.  "`Pr_℘[E(℘)] = Pr_℘[Case (i)] + Pr_℘[Case (i)]`" — the second
   summand should be `Case (ii)`.  (It is also only `≤`, not `=`.)

6. Proof of Lemma 33.  "`E_℘[Success probability of ]`" is missing its argument
   (`℘`).

7. Lemma 28 (Appendix B).  Its strict `<` should be `≤`: Schwartz–Zippel gives
   `≤ d/|𝔽|`, and strictness fails for `d ≥ |𝔽|`.

8. Proof of Lemma 32 ("the value of `g` at points in `𝔽^m − S` is random").  As
   literally stated — with no lower bound on `γ` relative to `1/|𝔽|` — the step is
   **false**: for `d = 0` the degree-`≤ 0` polynomials are the constants, and *any*
   `g : 𝔽^m → 𝔽` has agreement `≥ 1/|𝔽|` with some constant by pigeonhole, so no
   `g` can have agreement `< γ/2` with all of them once `γ < 2/|𝔽|`.  The correct
   statement needs both a mean condition (`γ|𝔽| ≳ d`) and a union-bound budget over
   the `|𝔽|^{binom(m+d,m)}` degree-`≤ d` polynomials; see
   `exists_lowAgreementExtension`.
-/

namespace PCP.HarshaSudan
section

open MvPolynomial DHK

open scoped BigOperators
open Probability Codes

noncomputable section

universe u

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-! ## Planes, the planes oracle, and the test -/

/-- A plane `℘_{a,b,c}` (§3.3), as the paper's own parametrisation
triple — which is what the verifier's `3m log q` random bits sample
(step 1 of the MIP verifier, §3.4).  See erratum 1 in the module docstring. -/
abbrev HSPlane (F : Type*) (m : ℕ) : Type _ :=
  (Fin m → F) × (Fin m → F) × (Fin m → F)

/-- The point `℘_{a,b,c}(t₁,t₂) = a + t₁·b + t₂·c` of the plane `℘` at parameter
`t ∈ 𝔽²` (§3.3). -/
def HSPlane.pointAt (℘ : HSPlane F m) (t : Fin 2 → F) : Fin m → F :=
  fun i => ℘.1 i + t 0 * ℘.2.1 i + t 1 * ℘.2.2 i

omit [Fintype F] [DecidableEq F] in
@[simp] theorem HSPlane.pointAt_zero (℘ : HSPlane F m) : ℘.pointAt 0 = ℘.1 := by
  funext i; simp [HSPlane.pointAt]

/-- The auxiliary oracle `f_planes`, giving a bivariate polynomial for every plane
(the Plane-Point Test, §3.3). -/
abbrev PlanesOracle (F : Type*) [Field F] (m : ℕ) : Type _ :=
  HSPlane F m → MvPolynomial (Fin 2) F

/-- `f_planes` returns degree-`≤ d` bivariate polynomials. -/
def PlanesOracleDegreeLE (fp : PlanesOracle F m) (d : ℕ) : Prop :=
  ∀ ℘, (fp ℘).totalDegree ≤ d

/-- The Plane-Point Test at the plane's base point (the Plane-Point Test of §3.3 with
`x = a = ℘.pointAt 0`, which is what the MIP verifier of §3.4 runs). -/
def ldtAccepts (f : (Fin m → F) → F) (fp : PlanesOracle F m) (℘ : HSPlane F m) : Prop :=
  MvPolynomial.eval (0 : Fin 2 → F) (fp ℘) = f ℘.1

/-- The Plane-Point Test at a general parameter `t` on the plane: the joint sample
`(℘, t)` is the faithful reading of "pick a random point `x`, then a random plane
through `x`" (the Plane-Point Test of §3.3), since `℘.pointAt t` is uniform on `𝔽^m`.
See erratum 2. -/
def ldtAcceptsAt (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (℘ : HSPlane F m) (t : Fin 2 → F) : Prop :=
  MvPolynomial.eval t (fp ℘) = f (℘.pointAt t)

/-- `Pr_{x,℘}[LDT^{f,f_planes}(x,℘) = accept]` (§3.3). -/
def ldtAcceptProb (f : (Fin m → F) → F) (fp : PlanesOracle F m) : ℝ :=
  eventProb (fun p : HSPlane F m × (Fin 2 → F) => ldtAcceptsAt f fp p.1 p.2)

/-- The agreement of `f` with a polynomial `P` (§3.3). -/
def agreementFraction (f : (Fin m → F) → F) (P : MvPolynomial (Fin m) F) : ℝ :=
  eventProb (fun x : Fin m → F => f x = MvPolynomial.eval x P)

/-- The heavy list `{P₁, …, P_l}` of Theorem 11 / Lemma 32, passed as an
abstract `Finset` characterised by membership: this is exactly the hypothesis
`Codes.reedMuller_listDecoding_card_le_two_div` needs, and it avoids requiring a
`Fintype (MvPolynomial (Fin m) F)` instance. -/
def IsHeavyList (f : (Fin m → F) → F) (d : ℕ) (γ : ℝ)
    (L : Finset (MvPolynomial (Fin m) F)) : Prop :=
  ∀ P, P ∈ L ↔ (P.totalDegree ≤ d ∧ γ ≤ agreementFraction f P)

/-- The complete finite carrier of `m`-variate polynomials of total degree at most `d`. -/
def degreeLEPolynomialFinset (F : Type*) [Field F] [Fintype F] (m d : ℕ) :
    Finset (MvPolynomial (Fin m) F) :=
  (setOf_totalDegree_le_finite (F := F) (m := m) d).toFinset

omit [DecidableEq F] in
theorem mem_degreeLEPolynomialFinset (P : MvPolynomial (Fin m) F) :
    P ∈ degreeLEPolynomialFinset F m d ↔ P.totalDegree ≤ d := by
  classical
  simp [degreeLEPolynomialFinset, Set.Finite.mem_toFinset]

/-- There are at most `|F|^((d+1)^m)` polynomials of total degree at most `d`: their monomials
inject into the box of exponent vectors with every coordinate at most `d`, and coefficients on
that box determine the polynomial. -/
theorem degreeLEPolynomialFinset_card_le_pow_box
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    (degreeLEPolynomialFinset F m d).card ≤ Fintype.card F ^ ((d + 1) ^ m) := by
  classical
  let D := degreeLEPolynomialFinset F m d
  let S : Set (Fin m →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ d}
  have hcoord : ∀ n : S, ∀ i, n.1 i ≤ d := by
    intro n i
    have hnSum := n.2
    change (n.1.sum fun _ e => e) ≤ d at hnSum
    by_cases hi : n.1 i = 0
    · simp [hi]
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)).trans hnSum
  let toBox : S → (Fin m → Fin (d + 1)) := fun n i =>
    ⟨n.1 i, Nat.lt_succ_iff.mpr (hcoord n i)⟩
  have htoBox : Function.Injective toBox := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun h i)
  let : Finite S := Finite.of_injective toBox htoBox
  let V := MvPolynomial.restrictSupport F S
  let : Module.Finite F V :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport F S)
  let : Finite V := Module.finite_of_finite F
  let : Fintype V := Fintype.ofFinite V
  let toV : {P // P ∈ D} → V := fun P => ⟨P.1, by
    have hdeg : P.1.totalDegree ≤ d := by
      exact (mem_degreeLEPolynomialFinset P.1).1 (by simp [D])
    simpa [V, S, MvPolynomial.restrictTotalDegree] using
      (MvPolynomial.mem_restrictTotalDegree
        (σ := Fin m) (R := F) (m := d) P.1).2 hdeg⟩
  have hinj : Function.Injective toV := by
    intro P Q h
    apply Subtype.ext
    exact congrArg (fun v : V => (v.1 : MvPolynomial (Fin m) F)) h
  have hcard : D.card ≤ Fintype.card V := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective toV hinj
  have hfinrank : Module.finrank F V = Nat.card S := by
    simpa [V] using
      (Module.finrank_eq_nat_card_basis
        (MvPolynomial.basisRestrictSupport F S))
  have hScard : Nat.card S ≤ (d + 1) ^ m := by
    calc
      Nat.card S ≤ Nat.card (Fin m → Fin (d + 1)) :=
        Nat.card_le_card_of_injective toBox htoBox
      _ = (d + 1) ^ m := by
        rw [Nat.card_eq_fintype_card]
        simp
  calc
    D.card ≤ Fintype.card V := hcard
    _ = Fintype.card F ^ Module.finrank F V := Module.card_eq_pow_finrank
    _ = Fintype.card F ^ Nat.card S := by rw [hfinrank]
    _ ≤ Fintype.card F ^ ((d + 1) ^ m) :=
      Nat.pow_le_pow_right Fintype.card_pos hScard

/-- The complete finite set of degree-`≤ d` polynomials whose agreement with `f` is at least
`γ`.  Finiteness comes from the finite-dimensional space of bounded-total-degree polynomials. -/
def heavyPolynomialFinset (f : (Fin m → F) → F) (d : ℕ) (γ : ℝ) :
    Finset (MvPolynomial (Fin m) F) :=
  (degreeLEPolynomialFinset F m d).filter
    (fun P => γ ≤ agreementFraction f P)

omit [DecidableEq F] in
theorem heavyPolynomialFinset_isHeavyList (f : (Fin m → F) → F) (d : ℕ) (γ : ℝ) :
    IsHeavyList f d γ (heavyPolynomialFinset f d γ) := by
  classical
  intro P
  simp only [heavyPolynomialFinset, Finset.mem_filter]
  rw [mem_degreeLEPolynomialFinset]

/-- The event "the test accepts at a point where `f` agrees with none of the heavy
list" — the left-hand side of the displays at Theorem 11 and Lemma 32. -/
def outsideListAccepts (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) (p : HSPlane F m × (Fin 2 → F)) : Prop :=
  (∀ P ∈ L, f (p.1.pointAt p.2) ≠ MvPolynomial.eval (p.1.pointAt p.2) P) ∧
    ldtAcceptsAt f fp p.1 p.2

/-! ## Restriction of an `m`-variate polynomial to a plane -/

/-- `P|_℘` : the bivariate polynomial `(t₁,t₂) ↦ P(℘(t₁,t₂))` (§3.3). -/
def HSPlane.restrict (℘ : HSPlane F m) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval
    (fun i : Fin m => C (℘.1 i) + C (℘.2.1 i) * X 0 + C (℘.2.2 i) * X 1) P

omit [Fintype F] [DecidableEq F] in
/-- Each substituted coordinate function of a plane is affine. -/
theorem planeCoord_totalDegree_le_one (a b c : F) :
    (C a + C b * X 0 + C c * X 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
  refine le_trans (totalDegree_add _ _) ?_
  rw [max_le_iff]
  refine ⟨le_trans (totalDegree_add _ _) ?_, ?_⟩
  · rw [max_le_iff]
    refine ⟨by simp, le_trans (totalDegree_mul _ _) ?_⟩
    simp
  · refine le_trans (totalDegree_mul _ _) ?_
    simp

omit [Fintype F] [DecidableEq F] in
theorem HSPlane.totalDegree_restrict_le (℘ : HSPlane F m) (P : MvPolynomial (Fin m) F) :
    (℘.restrict P).totalDegree ≤ P.totalDegree :=
  PCP.aeval_totalDegree_le _
    (fun _ => planeCoord_totalDegree_le_one _ _ _) P

omit [Fintype F] [DecidableEq F] in
@[simp] theorem HSPlane.eval_restrict (℘ : HSPlane F m) (P : MvPolynomial (Fin m) F)
    (t : Fin 2 → F) :
    MvPolynomial.eval t (℘.restrict P) = MvPolynomial.eval (℘.pointAt t) P := by
  have h1 : MvPolynomial.eval t (℘.restrict P)
      = MvPolynomial.aeval (fun i : Fin m => MvPolynomial.aeval t
          (C (℘.1 i) + C (℘.2.1 i) * X 0 + C (℘.2.2 i) * X 1 : MvPolynomial (Fin 2) F)) P := by
    rw [HSPlane.restrict]
    rw [show (MvPolynomial.eval t)
          (MvPolynomial.aeval
            (fun i : Fin m => C (℘.1 i) + C (℘.2.1 i) * X 0 + C (℘.2.2 i) * X 1) P)
        = MvPolynomial.aeval t
          (MvPolynomial.aeval
            (fun i : Fin m => C (℘.1 i) + C (℘.2.1 i) * X 0 + C (℘.2.2 i) * X 1) P) from rfl]
    simp only [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  have h2 : (fun i : Fin m => MvPolynomial.aeval t
      (C (℘.1 i) + C (℘.2.1 i) * X 0 + C (℘.2.2 i) * X 1 : MvPolynomial (Fin 2) F))
      = ℘.pointAt t := by
    funext i
    simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      HSPlane.pointAt]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [h1, h2]
  rfl

/-! ## Success probabilities and the Fubini identity -/

/-- The success probability of a plane `℘` (Appendix C): the fraction of
points on `℘` at which `f_planes(℘)` agrees with `f`. -/
def planeSuccessProb (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (℘ : HSPlane F m) : ℝ :=
  eventProb (fun t : Fin 2 → F => MvPolynomial.eval t (fp ℘) = f (℘.pointAt t))

/-- The agreement `γ` of a *bivariate* polynomial `g` with `f` on the plane `℘`
(proof of Lemma 33). -/
def planeAgreement (f : (Fin m → F) → F) (℘ : HSPlane F m)
    (g : MvPolynomial (Fin 2) F) : ℝ :=
  eventProb (fun t : Fin 2 → F => f (℘.pointAt t) = MvPolynomial.eval t g)

/-! ## Quotienting raw frames to geometric planes

The Harsha–Sudan verifier samples raw triples `(a,b,c)`, whereas the Raz--Safra and
Moshkovitz--Raz plane oracle is indexed by geometric affine planes.  On an
independent frame, extend its degree-`d` table entry to an ambient degree-`d`
polynomial and rechart that extension on a chosen presentation of the same
geometric plane.  The finite fiber below then has a presentation of maximum
point agreement. -/

/-- The affine-plane chart represented by a raw Harsha--Sudan frame. -/
def HSPlane.affPlane (p : HSPlane F m) : PCP.RazSafra.AffPlane F m where
  base := p.1
  dir1 := p.2.1
  dir2 := p.2.2

omit [Fintype F] [DecidableEq F] in
@[simp] theorem HSPlane.affPlane_pointAt (p : HSPlane F m) (st : Fin 2 → F) :
    p.affPlane.pointAt st = p.pointAt st := by
  rfl

/-- The raw frame associated to an affine-plane chart. -/
def HSPlane.ofAffPlane (p : PCP.RazSafra.AffPlane F m) : HSPlane F m :=
  (p.base, p.dir1, p.dir2)

omit [Field F] [Fintype F] [DecidableEq F] in
@[simp] theorem HSPlane.affPlane_ofAffPlane (p : PCP.RazSafra.AffPlane F m) :
    (HSPlane.ofAffPlane p).affPlane = p := by
  cases p
  rfl

/-- A raw independent frame presenting the geometric plane `P`. -/
structure GeometricPlaneLabel (P : PCP.RazSafra.RS97PlaneSet F m) where
  frame : HSPlane F m
  independent : frame.affPlane.Indep
  points_eq : frame.affPlane.points = P.1

namespace GeometricPlaneLabel

theorem ext {P : PCP.RazSafra.RS97PlaneSet F m}
    {x y : GeometricPlaneLabel P} (h : x.frame = y.frame) : x = y := by
  cases x
  cases y
  cases h
  rfl

noncomputable instance instFintype (P : PCP.RazSafra.RS97PlaneSet F m) :
    Fintype (GeometricPlaneLabel P) := by
  classical
  let e : GeometricPlaneLabel P ↪ HSPlane F m :=
    ⟨fun x => x.frame, fun _ _ h => ext h⟩
  exact Fintype.ofInjective e e.injective

noncomputable instance instDecidableEq (P : PCP.RazSafra.RS97PlaneSet F m) :
    DecidableEq (GeometricPlaneLabel P) := by
  classical
  exact Classical.decEq _

/-- The chosen chart is itself a label in its geometric plane's fiber. -/
noncomputable def canonical (P : PCP.RazSafra.RS97PlaneSet F m) :
    GeometricPlaneLabel P where
  frame := HSPlane.ofAffPlane (P.chart : PCP.RazSafra.AffPlane F m)
  independent := by simpa using P.chart.property
  points_eq := by simpa using P.chart_points

instance instNonempty (P : PCP.RazSafra.RS97PlaneSet F m) :
    Nonempty (GeometricPlaneLabel P) :=
  ⟨canonical P⟩

/-- A degree-`d` ambient extension of the table entry on a labeled frame. -/
noncomputable def extension (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    PCP.RazSafra.RS97Encoding F m d :=
  Classical.choose
    (PCP.RazSafra.exists_rs97Encoding_restrictsToPlane_of_indep
      label.independent (hfpdeg label.frame))

theorem extension_restrictsTo (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    PCP.RazSafra.restrictsToPlane
      (label.extension fp hfpdeg : MvPolynomial (Fin m) F)
      label.frame.affPlane (fp label.frame) :=
  Classical.choose_spec
    (PCP.RazSafra.exists_rs97Encoding_restrictsToPlane_of_indep
      label.independent (hfpdeg label.frame))

/-- Rechart a labeled entry on the chosen chart of its geometric plane. -/
noncomputable def rechartedPolynomial (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) : MvPolynomial (Fin 2) F :=
  PCP.RazSafra.restrictToPlanePolynomial
    (label.extension fp hfpdeg : MvPolynomial (Fin m) F)
    (P.chart : PCP.RazSafra.AffPlane F m)

theorem rechartedPolynomial_totalDegree_le (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    (label.rechartedPolynomial fp hfpdeg).totalDegree ≤ d :=
  (PCP.RazSafra.restrictToPlanePolynomial_totalDegree_le
      (label.extension fp hfpdeg : MvPolynomial (Fin m) F)
      (P.chart : PCP.RazSafra.AffPlane F m)).trans
    (label.extension fp hfpdeg).property

/-- Point agreement of the recharted entry, measured on the geometric plane's
chosen chart. -/
noncomputable def score (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) : ℝ :=
  planeAgreement f (canonical P).frame (label.rechartedPolynomial fp hfpdeg)

/-- An independent affine chart enumerates every point of its geometric plane
exactly once. -/
theorem sum_affPlane_pointAt_eq_sum_points_of_indep
    (p : PCP.RazSafra.AffPlane F m) (hp : p.Indep)
    (w : (Fin m → F) → ℝ) :
    (∑ st : Fin 2 → F, w (p.pointAt st)) = ∑ x ∈ p.points, w x := by
  classical
  let pointAt : (Fin 2 → F) → (Fin m → F) := p.pointAt
  have hinj : Function.Injective pointAt := p.pointAt_injective_of_indep hp
  have himage : Finset.univ.image pointAt = p.points := by
    ext x
    simp [pointAt, PCP.RazSafra.AffPlane.mem_points, PCP.RazSafra.AffPlane.mem]
  calc
    (∑ st : Fin 2 → F, w (p.pointAt st)) =
        ∑ st : Fin 2 → F, w (pointAt st) := rfl
    _ = ∑ x ∈ Finset.univ.image pointAt, w x := by
      rw [Finset.sum_image]
      intro st _ su _ h
      exact hinj h
    _ = ∑ x ∈ p.points, w x := by rw [himage]

/-- Recharting an entry does not change its agreement with the point word. -/
theorem score_eq_planeAgreement (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    label.score f fp hfpdeg = planeAgreement f label.frame (fp label.frame) := by
  classical
  let G : MvPolynomial (Fin m) F :=
    (label.extension fp hfpdeg : MvPolynomial (Fin m) F)
  let w : (Fin m → F) → ℝ := fun x => propIndicator (f x = MvPolynomial.eval x G)
  have hrest := label.extension_restrictsTo fp hfpdeg
  unfold score planeAgreement eventProb Probability.avg
  change
    (∑ st : Fin 2 → F,
        propIndicator
          (f ((canonical P).frame.pointAt st) =
            MvPolynomial.eval st (label.rechartedPolynomial fp hfpdeg))) /
        Fintype.card (Fin 2 → F) =
      (∑ st : Fin 2 → F,
        propIndicator
          (f (label.frame.pointAt st) = MvPolynomial.eval st (fp label.frame))) /
        Fintype.card (Fin 2 → F)
  congr 1
  calc
    (∑ st : Fin 2 → F,
        propIndicator
          (f ((canonical P).frame.pointAt st) =
            MvPolynomial.eval st (label.rechartedPolynomial fp hfpdeg))) =
        ∑ st : Fin 2 → F, w ((P.chart : PCP.RazSafra.AffPlane F m).pointAt st) := by
          apply Finset.sum_congr rfl
          intro st _
          simp only [rechartedPolynomial,
            PCP.RazSafra.eval_restrictToPlanePolynomial]
          rfl
    _ = ∑ x ∈ (P.chart : PCP.RazSafra.AffPlane F m).points, w x :=
      sum_affPlane_pointAt_eq_sum_points_of_indep
        (P.chart : PCP.RazSafra.AffPlane F m) P.chart.property w
    _ = ∑ x ∈ label.frame.affPlane.points, w x := by
      rw [P.chart_points, label.points_eq]
    _ = ∑ st : Fin 2 → F, w (label.frame.affPlane.pointAt st) :=
      (sum_affPlane_pointAt_eq_sum_points_of_indep
        label.frame.affPlane label.independent w).symm
    _ = ∑ st : Fin 2 → F,
        propIndicator
          (f (label.frame.pointAt st) = MvPolynomial.eval st (fp label.frame)) := by
      apply Finset.sum_congr rfl
      intro st _
      have heval := hrest st
      simp only [w, G, HSPlane.affPlane_pointAt]
      rw [show label.frame.pointAt st = label.frame.affPlane.pointAt st by rfl]
      rw [heval]

/-- A raw presentation whose recharted entry maximizes agreement on `P`. -/
noncomputable def best (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    (P : PCP.RazSafra.RS97PlaneSet F m) : GeometricPlaneLabel P :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (GeometricPlaneLabel P))
      (score f fp hfpdeg) Finset.univ_nonempty)

theorem score_le_best (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    label.score f fp hfpdeg ≤ (best f fp hfpdeg P).score f fp hfpdeg := by
  exact (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (GeometricPlaneLabel P))
      (score f fp hfpdeg) Finset.univ_nonempty)).2 label (Finset.mem_univ label)

/-- The degree-`d` polynomial selected on the chosen chart of `P`. -/
noncomputable def selectedPolynomial (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    (P : PCP.RazSafra.RS97PlaneSet F m) : MvPolynomial (Fin 2) F :=
  (best f fp hfpdeg P).rechartedPolynomial fp hfpdeg

theorem selectedPolynomial_totalDegree_le (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    (P : PCP.RazSafra.RS97PlaneSet F m) :
    (selectedPolynomial f fp hfpdeg P).totalDegree ≤ d :=
  rechartedPolynomial_totalDegree_le fp hfpdeg (best f fp hfpdeg P)

/-- The selected entry dominates every raw chart in the same geometric-plane
fiber. -/
theorem planeAgreement_le_selected (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    {P : PCP.RazSafra.RS97PlaneSet F m}
    (label : GeometricPlaneLabel P) :
    planeAgreement f label.frame (fp label.frame) ≤
      planeAgreement f (canonical P).frame (selectedPolynomial f fp hfpdeg P) := by
  rw [← score_eq_planeAgreement f fp hfpdeg label]
  exact score_le_best f fp hfpdeg label

/-- Restricting one ambient polynomial through two labels of the same geometric
plane preserves its plane agreement. -/
theorem planeAgreement_restrictToPlanePolynomial_eq_of_labels
    (f : (Fin m → F) → F) {P : PCP.RazSafra.RS97PlaneSet F m}
    (G : MvPolynomial (Fin m) F)
    (left right : GeometricPlaneLabel P) :
    planeAgreement f left.frame
        (PCP.RazSafra.restrictToPlanePolynomial G left.frame.affPlane) =
      planeAgreement f right.frame
        (PCP.RazSafra.restrictToPlanePolynomial G right.frame.affPlane) := by
  classical
  let w : (Fin m → F) → ℝ := fun x => propIndicator (f x = MvPolynomial.eval x G)
  unfold planeAgreement eventProb Probability.avg
  congr 1
  calc
    (∑ st : Fin 2 → F,
        propIndicator
          (f (left.frame.pointAt st) =
            MvPolynomial.eval st
              (PCP.RazSafra.restrictToPlanePolynomial G left.frame.affPlane))) =
        ∑ st : Fin 2 → F, w (left.frame.affPlane.pointAt st) := by
      apply Finset.sum_congr rfl
      intro st _
      rw [PCP.RazSafra.eval_restrictToPlanePolynomial]
      rfl
    _ = ∑ x ∈ left.frame.affPlane.points, w x :=
      sum_affPlane_pointAt_eq_sum_points_of_indep
        left.frame.affPlane left.independent w
    _ = ∑ x ∈ right.frame.affPlane.points, w x := by
      rw [left.points_eq, right.points_eq]
    _ = ∑ st : Fin 2 → F, w (right.frame.affPlane.pointAt st) :=
      (sum_affPlane_pointAt_eq_sum_points_of_indep
        right.frame.affPlane right.independent w).symm
    _ = ∑ st : Fin 2 → F,
        propIndicator
          (f (right.frame.pointAt st) =
            MvPolynomial.eval st
              (PCP.RazSafra.restrictToPlanePolynomial G right.frame.affPlane)) := by
      apply Finset.sum_congr rfl
      intro st _
      rw [PCP.RazSafra.eval_restrictToPlanePolynomial]
      rfl

/-- The geometric plane represented by an independent raw frame. -/
def planeSetOfFrame (p : HSPlane F m) (hp : p.affPlane.Indep) :
    PCP.RazSafra.RS97PlaneSet F m :=
  ⟨p.affPlane.points, ⟨⟨p.affPlane, hp⟩, rfl⟩⟩

/-- An independent raw frame as a label of its represented plane. -/
def labelOfFrame (p : HSPlane F m) (hp : p.affPlane.Indep) :
    GeometricPlaneLabel (planeSetOfFrame p hp) :=
  ⟨p, hp, rfl⟩

/-- The ambient degree-`d` extension selected for a geometric plane. -/
noncomputable def selectedExtension (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d)
    (P : PCP.RazSafra.RS97PlaneSet F m) : PCP.RazSafra.RS97Encoding F m d :=
  (best f fp hfpdeg P).extension fp hfpdeg

/-- Rechart the selected geometric-plane polynomial on each sampled independent
frame. Degenerate frames receive the zero polynomial. -/
noncomputable def canonicalizedPlaneOracle (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d) :
    PlanesOracle F m := by
  classical
  exact fun p => if hp : p.affPlane.Indep then
    PCP.RazSafra.restrictToPlanePolynomial
      (selectedExtension f fp hfpdeg (planeSetOfFrame p hp) :
        MvPolynomial (Fin m) F)
      p.affPlane
  else 0

theorem canonicalizedPlaneOracle_degree_le (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (hfpdeg : PlanesOracleDegreeLE fp d) :
    PlanesOracleDegreeLE (canonicalizedPlaneOracle f fp hfpdeg) d := by
  classical
  intro p
  simp only [canonicalizedPlaneOracle]
  split_ifs with hp
  · exact (PCP.RazSafra.restrictToPlanePolynomial_totalDegree_le
      (selectedExtension f fp hfpdeg (planeSetOfFrame p hp) :
        MvPolynomial (Fin m) F) p.affPlane).trans
      (selectedExtension f fp hfpdeg (planeSetOfFrame p hp)).property
  · simp

/-- On every independent frame, canonicalization weakly increases plane
agreement with the point word. -/
theorem planeAgreement_le_canonicalizedPlaneOracle_of_indep
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) (p : HSPlane F m)
    (hp : p.affPlane.Indep) :
    planeAgreement f p (fp p) ≤
      planeAgreement f p (canonicalizedPlaneOracle f fp hfpdeg p) := by
  let P := planeSetOfFrame p hp
  let label : GeometricPlaneLabel P := labelOfFrame p hp
  calc
    planeAgreement f p (fp p) = planeAgreement f label.frame (fp label.frame) := rfl
    _ ≤ planeAgreement f (canonical P).frame (selectedPolynomial f fp hfpdeg P) :=
      planeAgreement_le_selected f fp hfpdeg label
    _ = planeAgreement f label.frame
        (PCP.RazSafra.restrictToPlanePolynomial
          (selectedExtension f fp hfpdeg P : MvPolynomial (Fin m) F)
          label.frame.affPlane) := by
      exact planeAgreement_restrictToPlanePolynomial_eq_of_labels
        f (selectedExtension f fp hfpdeg P : MvPolynomial (Fin m) F)
          (canonical P) label
    _ = planeAgreement f p (canonicalizedPlaneOracle f fp hfpdeg p) := by
      simp [canonicalizedPlaneOracle, hp, P, label, labelOfFrame, selectedExtension]

theorem planeSuccessProb_le_canonicalized_add_degenerate
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) (p : HSPlane F m) :
    planeSuccessProb f fp p ≤
      planeSuccessProb f (canonicalizedPlaneOracle f fp hfpdeg) p +
        propIndicator (¬ p.affPlane.Indep) := by
  classical
  by_cases hp : p.affPlane.Indep
  · have hdom := planeAgreement_le_canonicalizedPlaneOracle_of_indep
      f fp hfpdeg p hp
    have hdom' : planeSuccessProb f fp p ≤
        planeSuccessProb f (canonicalizedPlaneOracle f fp hfpdeg) p := by
      simpa only [planeSuccessProb, planeAgreement, eq_comm] using hdom
    simpa [propIndicator, hp] using hdom'
  · have hle : planeSuccessProb f fp p ≤ 1 := eventProb_le_one _
    have hnonneg : 0 ≤ planeSuccessProb f
        (canonicalizedPlaneOracle f fp hfpdeg) p := eventProb_nonneg _
    simp only [propIndicator, hp, not_false_eq_true, ite_true]
    linarith

end GeometricPlaneLabel

omit [DecidableEq F] in
/-- **Appendix C.** `E_℘[success probability of ℘] = Pr_{x,℘}[LDT accepts]`.
This is finite Fubini over the pair space; see erratum 2 for why the right-hand
side must be the pair-space probability. -/
theorem avg_planeSuccessProb_eq_ldtAcceptProb (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) :
    Probability.avg (planeSuccessProb f fp) = ldtAcceptProb f fp := by
  rw [ldtAcceptProb, eventProb_prod_eq_avg_right]
  rfl

namespace GeometricPlaneLabel

/-- Canonicalization loses at most the mass of degenerate raw frames. -/
theorem ldtAcceptProb_sub_degenerate_le_canonicalized
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) :
    ldtAcceptProb f fp - eventProb (fun p : HSPlane F m => ¬ p.affPlane.Indep) ≤
      ldtAcceptProb f (canonicalizedPlaneOracle f fp hfpdeg) := by
  have havg := Probability.avg_le_avg
    (planeSuccessProb_le_canonicalized_add_degenerate f fp hfpdeg)
  rw [Probability.avg_add, avg_planeSuccessProb_eq_ldtAcceptProb,
    avg_planeSuccessProb_eq_ldtAcceptProb] at havg
  change ldtAcceptProb f fp ≤
    ldtAcceptProb f (canonicalizedPlaneOracle f fp hfpdeg) +
      eventProb (fun p : HSPlane F m => ¬ p.affPlane.Indep) at havg
  linarith

end GeometricPlaneLabel

/-! ## The plane sampler is uniform and pairwise independent -/

section Sampler

/-- An event over a product depending only on the first coordinate has the same
probability over the marginal. -/
private theorem eventProb_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (Q : A → Prop) :
    eventProb (fun ω : A × B => Q ω.1) = eventProb Q := by
  rw [eventProb_prod_eq_avg_right]
  show Probability.avg (fun a : A => eventProb (fun _ : B => Q a))
      = Probability.avg (fun a : A => propIndicator (Q a))
  exact Probability.avg_eq_of_const (fun a => eventProb_const (Q a))

/-- The shear `(a,b,c) ↦ (a + t₁b + t₂c, b, c)` on parametrised planes. -/
def shearEquiv (t : Fin 2 → F) : HSPlane F m ≃ HSPlane F m where
  toFun ℘ := (℘.pointAt t, ℘.2.1, ℘.2.2)
  invFun ℘ := (fun i => ℘.1 i - t 0 * ℘.2.1 i - t 1 * ℘.2.2 i, ℘.2.1, ℘.2.2)
  left_inv := by
    rintro ⟨a, b, c⟩
    refine Prod.ext ?_ rfl
    funext i; simp only [HSPlane.pointAt]; ring
  right_inv := by
    rintro ⟨a, b, c⟩
    refine Prod.ext ?_ rfl
    funext i; simp only [HSPlane.pointAt]; ring

omit [DecidableEq F] in
/-- **The plane sampler is point-uniform.**  For any fixed parameter `t`, the point
`℘.pointAt t` is uniformly distributed when `℘` is a uniform parametrised plane.
This is the "`x` is uniform" half of the Plane-Point Test (§3.3). -/
theorem eventProb_pointAt (t : Fin 2 → F) (E : (Fin m → F) → Prop) :
    eventProb (fun ℘ : HSPlane F m => E (℘.pointAt t)) = eventProb E := by
  classical
  rw [eventProb_equiv (shearEquiv t) (fun ℘ : HSPlane F m => E (℘.pointAt t))
        (fun ℘ : HSPlane F m => E ℘.1) (fun ℘ => Iff.rfl)]
  exact eventProb_fst (B := (Fin m → F) × (Fin m → F)) E

namespace GeometricPlaneLabel

omit [Fintype F] [DecidableEq F] in
theorem shearEquiv_affPlane_indep_iff (p : HSPlane F m) (t : Fin 2 → F) :
    (shearEquiv t p).affPlane.Indep ↔ p.affPlane.Indep := by
  rfl

omit [Fintype F] [DecidableEq F] in
theorem shearEquiv_pointAt (p : HSPlane F m) (t s : Fin 2 → F) :
    (shearEquiv t p).pointAt s = p.pointAt (t + s) := by
  funext i
  simp [shearEquiv, HSPlane.pointAt, Pi.add_apply]
  ring

theorem shearEquiv_affPlane_points (p : HSPlane F m) (t : Fin 2 → F) :
    (shearEquiv t p).affPlane.points = p.affPlane.points := by
  classical
  ext x
  rw [PCP.RazSafra.AffPlane.mem_points, PCP.RazSafra.AffPlane.mem_points]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨t + s, ?_⟩
    simp only [HSPlane.affPlane_pointAt] at hs ⊢
    rw [← shearEquiv_pointAt p t s]
    exact hs
  · rintro ⟨u, hu⟩
    refine ⟨u - t, ?_⟩
    simp only [HSPlane.affPlane_pointAt] at hu ⊢
    rw [shearEquiv_pointAt]
    convert hu using 1
    funext i
    simp

theorem planeSetOfFrame_shearEquiv
    (p : HSPlane F m) (t : Fin 2 → F) (hp : p.affPlane.Indep) :
    planeSetOfFrame (shearEquiv t p)
        ((shearEquiv_affPlane_indep_iff p t).2 hp) =
      planeSetOfFrame p hp := by
  apply Subtype.ext
  exact shearEquiv_affPlane_points p t

/-- Selecting one polynomial per geometric plane makes the raw oracle covariant under
base-point shears. -/
theorem eval_canonicalizedPlaneOracle_shearEquiv
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (p : HSPlane F m) (t s : Fin 2 → F) :
    MvPolynomial.eval s
        (canonicalizedPlaneOracle f fp hfpdeg (shearEquiv t p)) =
      MvPolynomial.eval (t + s) (canonicalizedPlaneOracle f fp hfpdeg p) := by
  classical
  by_cases hp : p.affPlane.Indep
  · have hpshear : (shearEquiv t p).affPlane.Indep :=
      (shearEquiv_affPlane_indep_iff p t).2 hp
    simp only [canonicalizedPlaneOracle, dite_eq_left hp, dite_eq_left hpshear,
      PCP.RazSafra.eval_restrictToPlanePolynomial]
    rw [planeSetOfFrame_shearEquiv p t hp]
    simp only [HSPlane.affPlane_pointAt]
    rw [shearEquiv_pointAt]
  · have hpshear : ¬ (shearEquiv t p).affPlane.Indep := by
      exact fun h => hp ((shearEquiv_affPlane_indep_iff p t).1 h)
    simp [canonicalizedPlaneOracle, hp, hpshear]

/-- The joint-point form of the test equals the base-point form on the
canonicalized, reparametrization-covariant oracle. -/
theorem ldtAcceptProb_canonicalized_eq_base
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) :
    ldtAcceptProb f (canonicalizedPlaneOracle f fp hfpdeg) =
      eventProb (fun p : HSPlane F m =>
        ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) := by
  unfold ldtAcceptProb
  rw [eventProb_prod_eq_avg_left]
  have hfiber : ∀ t : Fin 2 → F,
      eventProb (fun p : HSPlane F m =>
        ldtAcceptsAt f (canonicalizedPlaneOracle f fp hfpdeg) p t) =
        eventProb (fun p : HSPlane F m =>
          ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) := by
    intro t
    refine eventProb_equiv (shearEquiv t)
      (fun p : HSPlane F m =>
        ldtAcceptsAt f (canonicalizedPlaneOracle f fp hfpdeg) p t)
      (fun p : HSPlane F m =>
        ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) ?_
    intro p
    unfold ldtAcceptsAt ldtAccepts
    change MvPolynomial.eval t (canonicalizedPlaneOracle f fp hfpdeg p) =
        f (p.pointAt t) ↔
      MvPolynomial.eval 0
          (canonicalizedPlaneOracle f fp hfpdeg (shearEquiv t p)) =
        f (shearEquiv t p).1
    rw [eval_canonicalizedPlaneOracle_shearEquiv f fp hfpdeg p t 0]
    simp [shearEquiv]
  rw [show (fun t : Fin 2 → F =>
      eventProb (fun p : HSPlane F m =>
        ldtAcceptsAt f (canonicalizedPlaneOracle f fp hfpdeg) p t)) =
      fun _ => eventProb (fun p : HSPlane F m =>
        ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) by
        funext t
        exact hfiber t]
  exact Probability.avg_const _

/-- The canonicalization inequality in the base-point form needed to apply the represented
Moshkovitz--Raz plane-point decoder. -/
theorem ldtAcceptProb_sub_degenerate_le_canonicalized_base
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) :
    ldtAcceptProb f fp - eventProb (fun p : HSPlane F m => ¬ p.affPlane.Indep) ≤
      eventProb (fun p : HSPlane F m =>
        ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) := by
  rw [← ldtAcceptProb_canonicalized_eq_base f fp hfpdeg]
  exact ldtAcceptProb_sub_degenerate_le_canonicalized f fp hfpdeg

/-- A Moshkovitz--Raz plane sample `(x, y₁, y₂)` with `K = F`, read as a Harsha–Sudan raw frame
`(a, b, c)`. -/
def plowDimSampleToHSPlane
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m) : HSPlane F m :=
  sample

omit [Fintype F] [DecidableEq F] in
theorem HSPlane.affPlane_indep_of_linearIndependent
    (p : HSPlane F m)
    (hlin : LinearIndependent F
      (fun i : Fin 2 => if i = 0 then p.2.1 else p.2.2)) :
    p.affPlane.Indep := by
  intro a b hcomb
  have hsum :
      ∑ i : Fin 2, (![a, b] i) •
        (if i = 0 then p.2.1 else p.2.2) = 0 := by
    funext j
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hcomb j
  have hcoeff := (Fintype.linearIndependent_iff.mp hlin) ![a, b] hsum
  exact ⟨hcoeff 0, hcoeff 1⟩

omit [Fintype F] [DecidableEq F] in
theorem plowDimSampleToHSPlane_indep_of_not_bad
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m)
    (hgood : ¬ PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := m) sample) :
    (plowDimSampleToHSPlane sample).affPlane.Indep := by
  apply HSPlane.affPlane_indep_of_linearIndependent
  exact PCP.MRLowDegree.linearIndependent_pair_of_not_manifoldDirectionPairBad
    (K := F) (F := F) (m := m) sample hgood

/-- The raw frame `(base, direction 0, direction 1)` of a two-dimensional affine flat. -/
def subfieldAffineFlatFrame
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) : HSPlane F m :=
  (s.base, s.direction 0, s.direction 1)

omit [Fintype F] [DecidableEq F] in
theorem subfieldAffineFlatFrame_indep
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) :
    (subfieldAffineFlatFrame s).affPlane.Indep := by
  apply HSPlane.affPlane_indep_of_linearIndependent
  convert s.independent using 1
  funext i j
  fin_cases i <;>
    simp [subfieldAffineFlatFrame, PCP.MRLowDegree.embeddedSubfieldVector]

omit [Fintype F] [DecidableEq F] in
theorem subfieldAffineFlatFrame_pointAt
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) (u : Fin 2 → F) :
    (subfieldAffineFlatFrame s).pointAt u = s.point u := by
  ext j
  simp [subfieldAffineFlatFrame, HSPlane.pointAt,
    PCP.MRLowDegree.SubfieldAffineFlat.point,
    PCP.MRLowDegree.SubfieldAffineFlat.directionVector,
    PCP.MRLowDegree.subfieldCoordinateCombination, Fin.sum_univ_two]
  ring

omit [DecidableEq F] in
theorem plowDimSampleToHSPlane_pointAt_surjective_of_not_bad
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F 2)
    (hgood : ¬ PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := 2) sample) :
    Function.Surjective (plowDimSampleToHSPlane sample).pointAt :=
  Finite.surjective_of_injective
    ((plowDimSampleToHSPlane sample).affPlane.pointAt_injective_of_indep
      (plowDimSampleToHSPlane_indep_of_not_bad sample hgood))

omit [Fintype F] [DecidableEq F] in
theorem liftPlanePointSample_frame_pointAt
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F 2)
    (u : Fin 2 → F) :
    (plowDimSampleToHSPlane (s.liftPlanePointSample sample)).pointAt u =
      (subfieldAffineFlatFrame s).pointAt
        ((plowDimSampleToHSPlane sample).pointAt u) := by
  ext j
  simp [plowDimSampleToHSPlane, subfieldAffineFlatFrame, HSPlane.pointAt,
    PCP.MRLowDegree.SubfieldAffineFlat.liftPlanePointSample,
    PCP.MRLowDegree.SubfieldAffineFlat.liftDirection,
    PCP.MRLowDegree.SubfieldAffineFlat.point,
    PCP.MRLowDegree.SubfieldAffineFlat.directionVector,
    PCP.MRLowDegree.subfieldCoordinateCombination, Fin.sum_univ_two]
  ring

theorem liftPlanePointSample_frame_points_eq
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F 2)
    (hgood : ¬ PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := 2) sample) :
    (plowDimSampleToHSPlane (s.liftPlanePointSample sample)).affPlane.points =
      (subfieldAffineFlatFrame s).affPlane.points := by
  classical
  have hsurj := plowDimSampleToHSPlane_pointAt_surjective_of_not_bad sample hgood
  ext z
  rw [PCP.RazSafra.AffPlane.mem_points, PCP.RazSafra.AffPlane.mem_points]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(plowDimSampleToHSPlane sample).pointAt u, ?_⟩
    simp only [HSPlane.affPlane_pointAt] at hu ⊢
    exact (liftPlanePointSample_frame_pointAt s sample u).symm.trans hu
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := hsurj v
    refine ⟨u, ?_⟩
    simp only [HSPlane.affPlane_pointAt] at hv ⊢
    calc
      (plowDimSampleToHSPlane (s.liftPlanePointSample sample)).pointAt u =
          (subfieldAffineFlatFrame s).pointAt
            ((plowDimSampleToHSPlane sample).pointAt u) :=
        liftPlanePointSample_frame_pointAt s sample u
      _ = (subfieldAffineFlatFrame s).pointAt v := congrArg _ hu
      _ = z := hv

theorem planeSetOfFrame_liftPlanePointSample_eq
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F 2)
    (hgood : ¬ PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := 2) sample) :
    planeSetOfFrame (plowDimSampleToHSPlane (s.liftPlanePointSample sample))
        (plowDimSampleToHSPlane_indep_of_not_bad
          (s.liftPlanePointSample sample)
          (fun hbad => hgood
            ((s.manifoldDirectionPairBad_liftPlanePointSample_iff sample).1 hbad))) =
      planeSetOfFrame (subfieldAffineFlatFrame s)
        (subfieldAffineFlatFrame_indep s) := by
  apply Subtype.ext
  exact liftPlanePointSample_frame_points_eq s sample hgood

omit [Fintype F] [DecidableEq F] in
theorem plowDimPlanePointQuery_eq_frame_pointAt
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m)
    (u : Fin 2 → F) :
    PCP.MRLowDegree.plowDimPlanePointQuery (K := F) (F := F) (m := m) sample u =
      (plowDimSampleToHSPlane sample).pointAt u := by
  ext j
  simp [PCP.MRLowDegree.plowDimPlanePointQuery,
    PCP.MRLowDegree.spacePointLinearCombination,
    PCP.MRLowDegree.spacePointCoordinatePlaneParam,
    PCP.MRLowDegree.spacePointBaseCoord,
    PCP.MRLowDegree.spacePointPlaneDirOne,
    PCP.MRLowDegree.spacePointPlaneDirTwo,
    PCP.MRLowDegree.ReedMuller.embeddedDirection,
    plowDimSampleToHSPlane, HSPlane.pointAt]

/-- For `K = F`, the MR represented-plane restriction is the
Harsha–Sudan affine-plane restriction. -/
theorem plowDimPlanePointGlobalRestriction_eq_restrict
    {D : ℕ}
    (hfield : ((D : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (Q : MvPolynomial (Fin m) F) (hQdeg : Q.totalDegree ≤ D)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m) :
    PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
        (K := F) (F := F) (m := m) Q sample =
      (plowDimSampleToHSPlane sample).restrict Q := by
  apply PCP.MRLowDegree.bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le
    hfield
  · exact (PCP.MRLowDegree.plowDimPlanePointGlobalRestriction_totalDegree_le
      (K := F) (F := F) (m := m) Q sample).trans hQdeg
  · exact (HSPlane.totalDegree_restrict_le
      (plowDimSampleToHSPlane sample) Q).trans hQdeg
  · intro u
    rw [PCP.MRLowDegree.eval_plowDimPlanePointGlobalRestriction_at,
      HSPlane.eval_restrict, plowDimPlanePointQuery_eq_frame_pointAt]

/-- The selected Harsha–Sudan plane table as a represented MR plane oracle. -/
noncomputable def plowDimCanonicalizedPlaneOracle
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d) :
    PCP.MRLowDegree.PlowDimPlanePointOracle F F m d where
  poly sample := canonicalizedPlaneOracle f fp hfpdeg (plowDimSampleToHSPlane sample)
  degree_le sample := canonicalizedPlaneOracle_degree_le f fp hfpdeg
    (plowDimSampleToHSPlane sample)

/-- The selected geometric-plane polynomial written in the coordinates of a
represented two-flat. -/
noncomputable def selectedFlatWitness
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) :
    MvPolynomial (Fin 2) F :=
  PCP.RazSafra.restrictToPlanePolynomial
    (selectedExtension f fp hfpdeg
      (planeSetOfFrame (subfieldAffineFlatFrame s)
        (subfieldAffineFlatFrame_indep s)) : MvPolynomial (Fin m) F)
    (subfieldAffineFlatFrame s).affPlane

theorem selectedFlatWitness_totalDegree_le
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) :
    (selectedFlatWitness f fp hfpdeg s).totalDegree ≤ d :=
  (PCP.RazSafra.restrictToPlanePolynomial_totalDegree_le
    (selectedExtension f fp hfpdeg
      (planeSetOfFrame (subfieldAffineFlatFrame s)
        (subfieldAffineFlatFrame_indep s)) : MvPolynomial (Fin m) F)
    (subfieldAffineFlatFrame s).affPlane).trans
      (selectedExtension f fp hfpdeg
        (planeSetOfFrame (subfieldAffineFlatFrame s)
          (subfieldAffineFlatFrame_indep s))).property

/-- Every represented two-flat sees one selected degree-`d` polynomial on all
of its nondegenerate raw presentations. -/
noncomputable def plowDimCanonicalizedFlatBaseWitness
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hfield : ((d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (s : PCP.MRLowDegree.SubfieldAffineFlat F F 2 m) :
    PCP.MRLowDegree.PlowDimPlaneOracleFlatIndexedBaseWitness
      (K := F) (F := F) s f (plowDimCanonicalizedPlaneOracle f fp hfpdeg) where
  witness := selectedFlatWitness f fp hfpdeg s
  degree_le := selectedFlatWitness_totalDegree_le f fp hfpdeg s
  local_eq := by
    intro sample hgood
    have hliftgood :
        ¬ PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
          (K := F) (F := F) (m := m) (s.liftPlanePointSample sample) := by
      intro hbad
      exact hgood
        ((s.manifoldDirectionPairBad_liftPlanePointSample_iff sample).1 hbad)
    have hliftindep :=
      plowDimSampleToHSPlane_indep_of_not_bad
        (s.liftPlanePointSample sample) hliftgood
    have hplane := planeSetOfFrame_liftPlanePointSample_eq s sample hgood
    have hleftdeg := canonicalizedPlaneOracle_degree_le f fp hfpdeg
      (plowDimSampleToHSPlane (s.liftPlanePointSample sample))
    have hrightdeg :
        (PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
          (K := F) (F := F) (m := 2)
          (selectedFlatWitness f fp hfpdeg s) sample).totalDegree ≤ d :=
      (PCP.MRLowDegree.plowDimPlanePointGlobalRestriction_totalDegree_le
        (K := F) (F := F) (m := 2)
        (selectedFlatWitness f fp hfpdeg s) sample).trans
          (selectedFlatWitness_totalDegree_le f fp hfpdeg s)
    change canonicalizedPlaneOracle f fp hfpdeg
        (plowDimSampleToHSPlane (s.liftPlanePointSample sample)) =
      PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
        (K := F) (F := F) (m := 2)
        (selectedFlatWitness f fp hfpdeg s) sample
    apply PCP.MRLowDegree.bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le
      hfield hleftdeg hrightdeg
    intro u
    simp only [canonicalizedPlaneOracle, dite_eq_left hliftindep]
    rw [hplane]
    rw [PCP.RazSafra.eval_restrictToPlanePolynomial]
    rw [PCP.MRLowDegree.eval_plowDimPlanePointGlobalRestriction_at]
    rw [selectedFlatWitness, PCP.RazSafra.eval_restrictToPlanePolynomial]
    apply congrArg (fun x : Fin m → F => MvPolynomial.eval x
      (selectedExtension f fp hfpdeg
        (planeSetOfFrame (subfieldAffineFlatFrame s)
          (subfieldAffineFlatFrame_indep s)) : MvPolynomial (Fin m) F))
    simp only [HSPlane.affPlane_pointAt]
    rw [liftPlanePointSample_frame_pointAt]
    rw [plowDimPlanePointQuery_eq_frame_pointAt]

/-- The canonicalized oracle is stable on every represented two-flat, for
every choice of point word. -/
theorem plowDimCanonicalizedPlaneOracle_stable
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hfield : ((d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (B : (Fin m → F) → F) :
    PCP.MRLowDegree.PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := F) (F := F) (d0 := d)
      (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
        (K := F) (F := F) (k := m)) B
      (plowDimCanonicalizedPlaneOracle f fp hfpdeg) := by
  intro t
  refine ⟨PCP.MRLowDegree.PlowDimPlaneOracleFlatIndexedBaseWitness.reword
    (plowDimCanonicalizedFlatBaseWitness f fp hfpdeg hfield
      ((PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
        (K := F) (F := F) (k := m)).relative t))⟩

/-- Direction pairs that are degenerate in the sense of
`PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad`: the first direction is zero or the
second lies in its span. -/
abbrev PlowDimBadDirectionPair (F : Type*) [Field F] (m : ℕ) :=
  {dirs : (Fin m → F) × (Fin m → F) //
    PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := m) ((0 : Fin m → F), dirs)}

noncomputable instance plowDimBadDirectionPairFintype :
    Fintype (PlowDimBadDirectionPair F m) := by
  classical
  unfold PlowDimBadDirectionPair
  infer_instance

/-- A degenerate plane sample is a degenerate direction pair together with an arbitrary base
point. -/
noncomputable def plowDimBadSampleEquiv :
    {sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m //
      PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
        (K := F) (F := F) (m := m) sample} ≃
      PlowDimBadDirectionPair F m × (Fin m → F) where
  toFun sample :=
    (⟨sample.1.2, by simpa [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad] using sample.2⟩,
      sample.1.1)
  invFun pair :=
    ⟨(pair.2, pair.1.1),
      by simpa [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad] using pair.1.2⟩
  left_inv sample := by
    apply Subtype.ext
    rfl
  right_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

/-- The plane samples split into nondegenerate samples, reparametrised as a shift class of
nondegenerate flats together with an in-plane base-point offset in `F²`, and degenerate samples
(`plowDimBadSampleEquiv`). -/
noncomputable def plowDimPlanePointSampleFiberEquiv :
    PCP.MRLowDegree.PlowDimPlanePointSample F F m ≃
      (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m ×
          (Fin 2 → F)) ⊕
        (PlowDimBadDirectionPair F m × (Fin m → F)) := by
  classical
  exact
    ((Equiv.sumCompl (fun sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m =>
        PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
          (K := F) (F := F) (m := m) sample)).symm.trans
        (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr
        (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m))
        (plowDimBadSampleEquiv (F := F) (m := m)))

theorem plowDimPlanePointSampleFiberEquiv_symm_inl
    (pair : PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m ×
      (Fin 2 → F)) :
    (plowDimPlanePointSampleFiberEquiv (F := F) (m := m)).symm (Sum.inl pair) =
      (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
        (K := F) (F := F) (q := m)).symm pair := by
  rfl

theorem plowDimPlanePointSampleFiberEquiv_symm_inr
    (pair : PlowDimBadDirectionPair F m × (Fin m → F)) :
    (plowDimPlanePointSampleFiberEquiv (F := F) (m := m)).symm (Sum.inr pair) =
      (pair.2, pair.1.1) := by
  rfl

/-- The candidate `Q` leaks at a plane sample: the oracle's answer is not the restriction of `Q`
to the sampled plane, yet it agrees with `Q` at the base point. -/
def plowDimCandidateLeak
    (A : PCP.MRLowDegree.PlowDimPlanePointOracle F F m d)
    (Q : MvPolynomial (Fin m) F)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m) : Prop :=
  ¬ A sample = PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
      (K := F) (F := F) (m := m) Q sample ∧
    MvPolynomial.eval sample.1 Q =
      MvPolynomial.eval (PCP.MRLowDegree.plowDimPlanePointParam F) (A sample)

omit [Fintype F] [DecidableEq F] in
theorem plowDimCandidateLeak_imp_flatCandidateLeak
    (A : PCP.MRLowDegree.PlowDimPlanePointOracle F F m d)
    (Q : MvPolynomial (Fin m) F)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m)
    (hleak : plowDimCandidateLeak A Q sample) :
    PCP.MRLowDegree.Section6.planeOracleFlatCandidatePointPlaneLeak
      (K := F) (F := F) (d0 := d)
      (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
        (K := F) (F := F) (k := m))
      (fun x => MvPolynomial.eval x Q) A Q sample := by
  rw [PCP.MRLowDegree.Section6.planeOracleFlatCandidatePointPlaneLeak]
  refine ⟨?_, ?_, ?_⟩
  · rw [PCP.MRLowDegree.Section6.planeOracleFlatAccept,
      PCP.MRLowDegree.plowDimPlanePointAccepts]
    right
    rw [PCP.MRLowDegree.Section6.planeOracleFlatOracle,
      PCP.MRLowDegree.PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_coordIdentity]
    simpa [PCP.MRLowDegree.Section6.planeOracleFlatWord] using hleak.2.symm
  · simp [PCP.MRLowDegree.Section6.planeOracleFlatWord]
  · rw [PCP.MRLowDegree.Section6.planeOracleFlatExplains,
      PCP.MRLowDegree.Section6.planeOracleFlatOracle,
      PCP.MRLowDegree.PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_coordIdentity]
    exact hleak.1

omit [Fintype F] [DecidableEq F] in
theorem plowDimCandidateDiscrepancy_totalDegree_le
    (hm : 1 ≤ m)
    (A : PCP.MRLowDegree.PlowDimPlanePointOracle F F m d)
    (Q : MvPolynomial (Fin m) F)
    (hQdeg : Q.totalDegree ≤ m * d)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m) :
    (PCP.MRLowDegree.Section6.planeOracleFlatCandidateDiscrepancy
      (K := F) (F := F) (d0 := d)
      (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
        (K := F) (F := F) (k := m)) A Q sample).totalDegree ≤ m * d := by
  have hd : d ≤ m * d := by
    nlinarith
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · rw [PCP.MRLowDegree.Section6.planeOracleFlatOracle,
      PCP.MRLowDegree.PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_coordIdentity]
    exact (A.degree_le sample).trans hd
  · exact
      (PCP.MRLowDegree.plowDimPlanePointGlobalRestriction_totalDegree_le
        (K := F) (F := F) (m := m) Q sample).trans hQdeg

theorem plowDimPlaneFlatNondegenerateFiber_nonempty
    (hm : 2 ≤ m) :
    Nonempty (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m) := by
  classical
  let standardSample :
      PCP.MRLowDegree.Section6.PlowDimPlaneFlatNondegenerateSample
        (K := F) (F := F) (q := m) :=
    ⟨(0, Pi.single ⟨0, by omega⟩ (1 : F),
        Pi.single ⟨1, by omega⟩ (1 : F)), by
      rw [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad]
      rintro (h | hmem)
      · have := congrFun h ⟨0, by omega⟩
        simp at this
      · rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        have h0 := congrFun ha ⟨0, by omega⟩
        have h1 := congrFun ha ⟨1, by omega⟩
        simp [Pi.smul_apply] at h0 h1⟩
  exact ⟨PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiberMk
    (K := F) (F := F) (q := m) standardSample⟩

theorem plowDimCandidateLeak_goodBranch_le
    (hm : 2 ≤ m)
    (A : PCP.MRLowDegree.PlowDimPlanePointOracle F F m d)
    (Q : MvPolynomial (Fin m) F)
    (hQdeg : Q.totalDegree ≤ m * d)
    (hstable :
      PCP.MRLowDegree.PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := F) (F := F) (d0 := d)
        (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
          (K := F) (F := F) (k := m))
        (fun x => MvPolynomial.eval x Q) A) :
    eventProb (fun pair :
        PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m ×
          (Fin 2 → F) =>
      plowDimCandidateLeak A Q
        ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m)).symm pair).1) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let : Nonempty
      (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m) :=
    plowDimPlaneFlatNondegenerateFiber_nonempty hm
  apply Probability.eventProb_prod_le_of_right_fiber_bound
  intro fiber
  let rep :=
    PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiberRep
      (K := F) (F := F) (q := m) fiber
  by_cases hleak : ∃ u : Fin 2 → F,
      plowDimCandidateLeak A Q
        ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m)).symm (fiber, u)).1
  · obtain ⟨u₀, hu₀⟩ := hleak
    let R := PCP.MRLowDegree.Section6.planeOracleFlatCandidateDiscrepancy
      (K := F) (F := F) (d0 := d)
      (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
        (K := F) (F := F) (k := m)) A Q rep.1
    have hRne : R ≠ 0 := by
      apply PCP.MRLowDegree.Section6.planeOracleFlatCandidateDiscrepancy_rep_ne_of_shift_leak
        (K := F) (F := F) (d0 := d)
        (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
          (K := F) (F := F) (k := m))
        (fun x => MvPolynomial.eval x Q) A hstable Q rep u₀
      apply plowDimCandidateLeak_imp_flatCandidateLeak A Q
        ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m)).symm (fiber, u₀)).1
      exact hu₀
    have hRdeg : R.totalDegree ≤ m * d :=
      plowDimCandidateDiscrepancy_totalDegree_le (by omega) A Q hQdeg rep.1
    have hroot : ∀ u : Fin 2 → F,
        plowDimCandidateLeak A Q
          ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
            (K := F) (F := F) (q := m)).symm (fiber, u)).1 →
          MvPolynomial.eval u R = 0 := by
      intro u hu
      apply PCP.MRLowDegree.Section6.planeOracleFlatCandidateDiscrepancy_rep_eval_coord_eq_zero
        (K := F) (F := F) (d0 := d)
        (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
          (K := F) (F := F) (k := m))
        (fun x => MvPolynomial.eval x Q) A hstable Q rep
        ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m)).symm (fiber, u)) u rfl
      apply plowDimCandidateLeak_imp_flatCandidateLeak A Q
        ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
          (K := F) (F := F) (q := m)).symm (fiber, u)).1
      exact hu
    exact
      (Probability.eventProb_mono hroot).trans
        (PCP.mvPolynomial_zero_eventProb_le_degree_div_card R hRne hRdeg)
  · have hempty : (fun u : Fin 2 → F =>
        plowDimCandidateLeak A Q
          ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
            (K := F) (F := F) (q := m)).symm (fiber, u)).1) =
        fun _ => False := by
      funext u
      apply propext
      exact ⟨fun hu => hleak ⟨u, hu⟩, False.elim⟩
    rw [hempty]
    simp
    positivity

omit [Fintype F] [DecidableEq F] in
theorem HSPlane.not_affPlane_indep_of_manifoldDirectionPairBad
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m)
    (hbad : PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := m) sample) :
    ¬ (plowDimSampleToHSPlane sample).affPlane.Indep := by
  intro hindep
  rw [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad] at hbad
  rcases hbad with hfirst | hspan
  · have hcoeff := hindep 1 0 (by
      intro i
      change 1 * sample.2.1 i + 0 * sample.2.2 i = 0
      rw [hfirst]
      simp)
    exact one_ne_zero hcoeff.1
  · rw [Submodule.mem_span_singleton] at hspan
    obtain ⟨a, ha⟩ := hspan
    have hcoeff := hindep (-a) 1 (by
      intro i
      have hi := congrFun ha i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      change (-a) * sample.2.1 i + 1 * sample.2.2 i = 0
      rw [← hi]
      ring)
    exact one_ne_zero hcoeff.2

theorem plowDimCanonicalizedPlaneOracle_eq_zero_of_bad
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m)
    (hbad : PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
      (K := F) (F := F) (m := m) sample) :
    plowDimCanonicalizedPlaneOracle f fp hfpdeg sample = 0 := by
  have hnot := HSPlane.not_affPlane_indep_of_manifoldDirectionPairBad sample hbad
  simp [plowDimCanonicalizedPlaneOracle, canonicalizedPlaneOracle, hnot]

theorem plowDimCanonicalizedCandidateLeak_badBranch_le
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (Q : MvPolynomial (Fin m) F)
    (hQdeg : Q.totalDegree ≤ m * d) :
    eventProb (fun pair : PlowDimBadDirectionPair F m × (Fin m → F) =>
      plowDimCandidateLeak (plowDimCanonicalizedPlaneOracle f fp hfpdeg) Q
        (pair.2, pair.1.1)) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let : Nonempty (PlowDimBadDirectionPair F m) :=
    ⟨⟨(0, 0), by simp [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad]⟩⟩
  apply Probability.eventProb_prod_le_of_right_fiber_bound
  intro dirs
  have hbad : ∀ x : Fin m → F,
      PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
        (K := F) (F := F) (m := m) (x, dirs.1) := by
    intro x
    simpa [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad] using dirs.2
  by_cases hQzero : Q = 0
  · have hempty : (fun x : Fin m → F =>
        plowDimCandidateLeak (plowDimCanonicalizedPlaneOracle f fp hfpdeg) Q
          (x, dirs.1)) = fun _ => False := by
      funext x
      apply propext
      constructor
      · intro hleak
        apply hleak.1
        rw [plowDimCanonicalizedPlaneOracle_eq_zero_of_bad
          f fp hfpdeg (x, dirs.1) (hbad x), hQzero]
        unfold PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
          PCP.MRLowDegree.spacePointCoordinatePlanePullback
          PCP.MRLowDegree.manifoldRestrictionPolynomial
        simp
      · exact False.elim
    rw [hempty]
    simp
    positivity
  · refine (Probability.eventProb_mono (fun x hleak => ?_)).trans
      (PCP.mvPolynomial_zero_eventProb_le_degree_div_card Q hQzero hQdeg)
    have hzero := plowDimCanonicalizedPlaneOracle_eq_zero_of_bad
      f fp hfpdeg (x, dirs.1) (hbad x)
    simpa [hzero] using hleak.2

/-- The exact point/plane Schwartz--Zippel input required by the represented
MR list-decoding system. -/
theorem plowDimCanonicalizedPlaneOracle_hSZ
    (hm : 2 ≤ m)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hfield : ((d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (Q : MvPolynomial (Fin m) F)
    (hQdeg : Q.totalDegree ≤ m * d) :
    eventProb (plowDimCandidateLeak
      (plowDimCanonicalizedPlaneOracle f fp hfpdeg) Q) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let A := plowDimCanonicalizedPlaneOracle f fp hfpdeg
  let GoodBranch :=
    PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m ×
      (Fin 2 → F)
  let BadBranch := PlowDimBadDirectionPair F m × (Fin m → F)
  let E : GoodBranch ⊕ BadBranch → Prop := fun pair =>
    plowDimCandidateLeak A Q
      ((plowDimPlanePointSampleFiberEquiv (F := F) (m := m)).symm pair)
  let : Nonempty
      (PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateFiber F F m) :=
    plowDimPlaneFlatNondegenerateFiber_nonempty hm
  let : Nonempty (PlowDimBadDirectionPair F m) :=
    ⟨⟨(0, 0), by simp [PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad]⟩⟩
  have heqLeft : (fun pair : GoodBranch => E (Sum.inl pair)) =
      fun pair : GoodBranch =>
        plowDimCandidateLeak A Q
          ((PCP.MRLowDegree.Section6.plowDimPlaneFlatNondegenerateSampleEquiv
            (K := F) (F := F) (q := m)).symm pair).1 := by
    funext pair
    simp only [E]
    rw [plowDimPlanePointSampleFiberEquiv_symm_inl]
  have hleft : eventProb (fun pair : GoodBranch => E (Sum.inl pair)) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [heqLeft]
    exact
      plowDimCandidateLeak_goodBranch_le hm A Q hQdeg
        (plowDimCanonicalizedPlaneOracle_stable f fp hfpdeg hfield
          (fun x => MvPolynomial.eval x Q))
  have heqRight : (fun pair : BadBranch => E (Sum.inr pair)) =
      fun pair : BadBranch =>
        plowDimCandidateLeak A Q (pair.2, pair.1.1) := by
    funext pair
    simp only [E]
    rw [plowDimPlanePointSampleFiberEquiv_symm_inr]
  have hright : eventProb (fun pair : BadBranch => E (Sum.inr pair)) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [heqRight]
    exact plowDimCanonicalizedCandidateLeak_badBranch_le f fp hfpdeg Q hQdeg
  have hsum : eventProb E ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hcardLeft : (0 : ℝ) < Fintype.card GoodBranch := by positivity
    have hcardRight : (0 : ℝ) < Fintype.card BadBranch := by positivity
    unfold eventProb Probability.avg at hleft hright ⊢
    rw [div_le_iff₀ hcardLeft] at hleft
    rw [div_le_iff₀ hcardRight] at hright
    rw [Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add,
      div_le_iff₀ (add_pos hcardLeft hcardRight)]
    nlinarith
  calc
    eventProb (plowDimCandidateLeak A Q) = eventProb E :=
      Probability.eventProb_equiv
        (plowDimPlanePointSampleFiberEquiv (F := F) (m := m))
        (plowDimCandidateLeak A Q) E (by intro sample; simp [E])
    _ ≤ ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := hsum

theorem plowDimCanonicalizedPlanePointSystem_hSZ
    (hm : 2 ≤ m)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hfield : ((d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ m * d →
      eventProb (fun sample :
          (PCP.MRLowDegree.planePointSystemOfOracle
            (K := F) (F := F) (m := m) (d0 := d)
            (plowDimCanonicalizedPlaneOracle f fp hfpdeg)).Ω =>
        ¬ (PCP.MRLowDegree.planePointSystemOfOracle
            (K := F) (F := F) (m := m) (d0 := d)
            (plowDimCanonicalizedPlaneOracle f fp hfpdeg)).subExplains Q sample ∧
          MvPolynomial.eval
            ((PCP.MRLowDegree.planePointSystemOfOracle
              (K := F) (F := F) (m := m) (d0 := d)
              (plowDimCanonicalizedPlaneOracle f fp hfpdeg)).pt sample) Q =
            (PCP.MRLowDegree.planePointSystemOfOracle
              (K := F) (F := F) (m := m) (d0 := d)
              (plowDimCanonicalizedPlaneOracle f fp hfpdeg)).localVal sample) ≤
        ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  intro Q hQdeg
  change eventProb (plowDimCandidateLeak
    (plowDimCanonicalizedPlaneOracle f fp hfpdeg) Q) ≤ _
  exact plowDimCanonicalizedPlaneOracle_hSZ hm f fp hfpdeg hfield Q hQdeg

/-- MR Lemma 6.1 specialized to the canonicalized Harsha–Sudan plane table. -/
theorem exists_plowDimCanonicalizedPlanePointList
    (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hcard : 281474976710656 ≤ Fintype.card F)
    (hreg : 1048576 * m * d ≤ Fintype.card F)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {δcov : ℝ}
    (hδ_lo : Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' : 2 * Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (fun g => g - (8 * (m : ℝ) - 10) *
          PCP.MRLowDegree.mrLemma9DimensionTheta F F m d)
        (δcov - Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 <
      (fun g => g - (8 * (m : ℝ) - 10) *
          PCP.MRLowDegree.mrLemma9DimensionTheta F F m d)
        (δcov - Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / ((fun g => g - (8 * (m : ℝ) - 10) *
            PCP.MRLowDegree.mrLemma9DimensionTheta F F m d)
          (δcov - Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
            Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ m * d) ∧
      (∀ Q ∈ L,
        (fun g => g - (8 * (m : ℝ) - 10) *
            PCP.MRLowDegree.mrLemma9DimensionTheta F F m d)
          (δcov - Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
            Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          agreementFraction f Q) ∧
      1 - δcov ≤ eventProb (fun sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m =>
        ¬ (MvPolynomial.eval (PCP.MRLowDegree.plowDimPlanePointParam F)
              (plowDimCanonicalizedPlaneOracle f fp hfpdeg sample) = f sample.1) ∨
          ∃ Q ∈ L,
            plowDimCanonicalizedPlaneOracle f fp hfpdeg sample =
              PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
                (K := F) (F := F) (m := m) Q sample) := by
  classical
  let A := plowDimCanonicalizedPlaneOracle f fp hfpdeg
  let 𝒮 := PCP.MRLowDegree.planePointSystemOfOracle
    (K := F) (F := F) (m := m) (d0 := d) A
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hFpos : (0 : ℕ) < Fintype.card F := Fintype.card_pos
  have hdF : ((d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
    have hlt : d < Fintype.card F := by nlinarith [hreg, hmpos, hd]
    rw [div_lt_one (by exact_mod_cast hFpos)]
    exact_mod_cast hlt
  have hd1 : 1 ≤ m * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd3 : m * d + 3 ≤ Fintype.card F := by
    nlinarith [hreg, hmpos, hd]
  have hClaim2 : PCP.MRLowDegree.PlaneOracleClaim2At
      (K := F) (F := F) m d :=
    PCP.MRLowDegree.Section9.planeOracleClaim2At_bounded_of_regime
      (K := F) (F := F) (d0 := d) (N := m) hd hcard hreg
      (fun hq => PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional hq)
      hm le_rfl
  have hStable : ∀ B : (Fin m → F) → F,
      PCP.MRLowDegree.PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := F) (F := F) (d0 := d)
        (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity
          (K := F) (F := F) (k := m)) B A := by
    intro B
    exact plowDimCanonicalizedPlaneOracle_stable f fp hfpdeg hdF B
  have hDecode : PCP.IsSubspaceDecoder 𝒮 (m * d)
      (fun g => g - (8 * (m : ℝ) - 10) *
        PCP.MRLowDegree.mrLemma9DimensionTheta F F m d) := by
    dsimp only [𝒮]
    exact PCP.MRLowDegree.isSubspaceDecoder_of_claim2
      (K := F) (F := F) (m := m) (d0 := d) A hClaim2 hStable
  have hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ m * d →
      eventProb (fun sample : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q sample ∧
          MvPolynomial.eval (𝒮.pt sample) Q = 𝒮.localVal sample) ≤
        ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    dsimp only [𝒮]
    exact plowDimCanonicalizedPlanePointSystem_hSZ hm f fp hfpdeg hdF
  obtain ⟨L, hLcard, hLdeg, hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m) 𝒮
      (d' := m * d) hd3 hd1 hmpos
      (f := fun g => g - (8 * (m : ℝ) - 10) *
        PCP.MRLowDegree.mrLemma9DimensionTheta F F m d)
      hDecode hSZ f hδ_lo hδ_hi hδ' hδ'_pos
  refine ⟨L, hLcard, hLdeg, ?_, ?_⟩
  · intro Q hQ
    simpa [agreementFraction, PCP.pointAgreementOracle] using hLheavy Q hQ
  · change 1 - δcov ≤ eventProb (fun sample : 𝒮.Ω =>
      ¬ (𝒮.localVal sample = f (𝒮.pt sample)) ∨
        ∃ Q ∈ L, 𝒮.subExplains Q sample)
    exact hLcover

end GeometricPlaneLabel

/-- Change of coordinates witnessing pairwise independence when the two parameters
differ in the first coordinate. -/
private def planePairEquiv₀ (t₁ t₂ : Fin 2 → F) (h : t₂ 0 - t₁ 0 ≠ 0) :
    HSPlane F m ≃ (Fin m → F) × ((Fin m → F) × (Fin m → F)) where
  toFun ℘ := (℘.pointAt t₁, ℘.pointAt t₂, ℘.2.2)
  invFun q :=
    (fun i => q.1 i
        - t₁ 0 * ((t₂ 0 - t₁ 0)⁻¹ * (q.2.1 i - q.1 i - (t₂ 1 - t₁ 1) * q.2.2 i))
        - t₁ 1 * q.2.2 i,
      (fun i => (t₂ 0 - t₁ 0)⁻¹ * (q.2.1 i - q.1 i - (t₂ 1 - t₁ 1) * q.2.2 i)),
      q.2.2)
  left_inv := by
    rintro ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
  right_inv := by
    rintro ⟨x, y, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring

/-- Change of coordinates witnessing pairwise independence when the two parameters
differ in the second coordinate. -/
private def planePairEquiv₁ (t₁ t₂ : Fin 2 → F) (h : t₂ 1 - t₁ 1 ≠ 0) :
    HSPlane F m ≃ (Fin m → F) × ((Fin m → F) × (Fin m → F)) where
  toFun ℘ := (℘.pointAt t₁, ℘.pointAt t₂, ℘.2.1)
  invFun q :=
    (fun i => q.1 i - t₁ 0 * q.2.2 i
        - t₁ 1 * ((t₂ 1 - t₁ 1)⁻¹ * (q.2.1 i - q.1 i - (t₂ 0 - t₁ 0) * q.2.2 i)),
      q.2.2,
      (fun i => (t₂ 1 - t₁ 1)⁻¹ * (q.2.1 i - q.1 i - (t₂ 0 - t₁ 0) * q.2.2 i)))
  left_inv := by
    rintro ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
  right_inv := by
    rintro ⟨x, y, b⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring
    · funext i; simp only [HSPlane.pointAt]; field_simp; ring

/-- **Pairwise independence of the plane sampler** (erratum 3; the unstated
hypothesis behind Lemma 33's Chebyshev display).

For `t₁ ≠ t₂` the map `℘ ↦ (℘.pointAt t₁, ℘.pointAt t₂)` is a linear surjection
with constant fibres, so the two points are independent and uniform. -/
theorem planeSampler_pairwiseIndependent (t₁ t₂ : Fin 2 → F) (ht : t₁ ≠ t₂)
    (E₁ E₂ : (Fin m → F) → Prop) :
    eventProb (fun ℘ : HSPlane F m => E₁ (℘.pointAt t₁) ∧ E₂ (℘.pointAt t₂))
      = eventProb E₁ * eventProb E₂ := by
  classical
  have hcoord : t₂ 0 - t₁ 0 ≠ 0 ∨ t₂ 1 - t₁ 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : t₁ 0 = t₂ 0 := by linear_combination -hc.1
    have h1 : t₁ 1 = t₂ 1 := by linear_combination -hc.2
    exact ht (funext fun i => by fin_cases i <;> assumption)
  have key : ∀ e : HSPlane F m ≃ (Fin m → F) × ((Fin m → F) × (Fin m → F)),
      (∀ ℘ : HSPlane F m, (e ℘).1 = ℘.pointAt t₁ ∧ (e ℘).2.1 = ℘.pointAt t₂) →
      eventProb (fun ℘ : HSPlane F m => E₁ (℘.pointAt t₁) ∧ E₂ (℘.pointAt t₂))
        = eventProb E₁ * eventProb E₂ := by
    intro e he
    rw [eventProb_equiv e (fun ℘ : HSPlane F m => E₁ (℘.pointAt t₁) ∧ E₂ (℘.pointAt t₂))
        (fun q => E₁ q.1 ∧ E₂ q.2.1) (fun ℘ => by rw [(he ℘).1, (he ℘).2])]
    rw [PCP.MRLowDegree.eventProb_prod_and_eq_mul E₁ (fun q : (Fin m → F) × (Fin m → F) => E₂ q.1),
      eventProb_fst (B := (Fin m → F)) E₂]
  rcases hcoord with h | h
  · exact key (planePairEquiv₀ t₁ t₂ h) (fun ℘ => ⟨rfl, rfl⟩)
  · exact key (planePairEquiv₁ t₁ t₂ h) (fun ℘ => ⟨rfl, rfl⟩)

/-- Pairwise independence of distinct plane parameters, in its joint-law form.
This version retains relations between the two sampled points rather than only
rectangular events. -/
theorem planeSampler_pairwiseIndependent_relation
    (t₁ t₂ : Fin 2 → F) (ht : t₁ ≠ t₂)
    (R : (Fin m → F) → (Fin m → F) → Prop) :
    eventProb (fun ℘ : HSPlane F m => R (℘.pointAt t₁) (℘.pointAt t₂)) =
      eventProb (fun q : (Fin m → F) × (Fin m → F) => R q.1 q.2) := by
  classical
  have hcoord : t₂ 0 - t₁ 0 ≠ 0 ∨ t₂ 1 - t₁ 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : t₁ 0 = t₂ 0 := by linear_combination -hc.1
    have h1 : t₁ 1 = t₂ 1 := by linear_combination -hc.2
    exact ht (funext fun i => by fin_cases i <;> assumption)
  have key : ∀ e : HSPlane F m ≃ (Fin m → F) × ((Fin m → F) × (Fin m → F)),
      (∀ ℘ : HSPlane F m, (e ℘).1 = ℘.pointAt t₁ ∧ (e ℘).2.1 = ℘.pointAt t₂) →
      eventProb (fun ℘ : HSPlane F m => R (℘.pointAt t₁) (℘.pointAt t₂)) =
        eventProb (fun q : (Fin m → F) × (Fin m → F) => R q.1 q.2) := by
    intro e he
    rw [eventProb_equiv e
      (fun ℘ : HSPlane F m => R (℘.pointAt t₁) (℘.pointAt t₂))
      (fun q => R q.1 q.2.1) (fun ℘ => by rw [(he ℘).1, (he ℘).2])]
    rw [eventProb_prod_eq_avg_right, eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext x
    exact eventProb_fst (B := (Fin m → F)) (fun y => R x y)
  rcases hcoord with h | h
  · exact key (planePairEquiv₀ t₁ t₂ h) (fun ℘ => ⟨rfl, rfl⟩)
  · exact key (planePairEquiv₁ t₁ t₂ h) (fun ℘ => ⟨rfl, rfl⟩)

end Sampler

/-! ## Degree preservation for plane-explaining candidates -/

/-- The affine line obtained from a raw plane by retaining its base and first
direction.  Exact explanation of the plane by a global polynomial makes the
restriction to this line a univariate restriction of the local bivariate
polynomial. -/
def HSPlane.firstLine (p : HSPlane F m) : PCP.RazSafra.AffLine F m where
  base := p.1
  dir := p.2.1

/-- Restrict a bivariate polynomial to its first coordinate axis. -/
noncomputable def firstCoordinateRestriction
    (p : MvPolynomial (Fin 2) F) : Polynomial F :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0) p

omit [Fintype F] [DecidableEq F] in
theorem firstCoordinateRestriction_natDegree_le
    (p : MvPolynomial (Fin 2) F) :
    (firstCoordinateRestriction p).natDegree ≤ p.totalDegree := by
  have h := MvPolynomial.aeval_natDegree_le (m := p.totalDegree) (n := 1)
    p le_rfl (fun i : Fin 2 => if i = 0 then Polynomial.X else 0) (fun i => by
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi])
  simpa [firstCoordinateRestriction, mul_one] using h

omit [Fintype F] [DecidableEq F] in
theorem HSPlane.restrictToLine_firstLine
    (p : HSPlane F m) (P : MvPolynomial (Fin m) F) :
    PCP.RazSafra.restrictToLine P p.firstLine =
      firstCoordinateRestriction (p.restrict P) := by
  unfold PCP.RazSafra.restrictToLine firstCoordinateRestriction HSPlane.restrict
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hmaps :
      p.firstLine.coordPoly =
        fun i =>
          MvPolynomial.aeval (fun j : Fin 2 =>
            if j = 0 then Polynomial.X else 0)
            (C (p.1 i) + C (p.2.1 i) * X 0 + C (p.2.2 i) * X 1) := by
    funext i
    simp [HSPlane.firstLine, PCP.RazSafra.AffLine.coordPoly]
  rw [hmaps]

/-- Reorder a raw plane frame so that its first direction is the outer
coordinate.  This makes its uniform marginal explicit. -/
def planeFirstDirectionEquiv (F : Type*) (m : ℕ) :
    HSPlane F m ≃ (Fin m → F) × ((Fin m → F) × (Fin m → F)) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ambient directions occurring as the first direction of a raw plane on
which `fp` is exactly the restriction of `P`. -/
noncomputable def explainedFirstDirections
    (fp : PlanesOracle F m) (P : MvPolynomial (Fin m) F) :
    Finset (Fin m → F) :=
  Finset.univ.filter fun b =>
    ∃ a c : Fin m → F, fp (a, b, c) = HSPlane.restrict (a, b, c) P

/-- Projecting an explained raw plane to its first direction cannot decrease
the event probability. -/
theorem explainedPlaneProbability_le_firstDirectionProbability
    (fp : PlanesOracle F m) (P : MvPolynomial (Fin m) F) :
    eventProb (fun p : HSPlane F m => fp p = p.restrict P) ≤
      eventProb (fun b : Fin m → F => b ∈ explainedFirstDirections fp P) := by
  let V := explainedFirstDirections fp P
  calc
    eventProb (fun p : HSPlane F m => fp p = p.restrict P) ≤
        eventProb (fun p : HSPlane F m => p.2.1 ∈ V) := by
      apply eventProb_mono
      intro p hp
      simp only [V, explainedFirstDirections, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨p.1, p.2.2, hp⟩
    _ = eventProb (fun b : Fin m → F => b ∈ V) := by
      rw [eventProb_equiv (planeFirstDirectionEquiv F m)
        (fun p : HSPlane F m => p.2.1 ∈ V)
        (fun q : (Fin m → F) × ((Fin m → F) × (Fin m → F)) => q.1 ∈ V)
        (fun _ => Iff.rfl)]
      rw [eventProb_prod_eq_avg_right]
      simp_rw [eventProb_const]
      rfl
    _ = eventProb (fun b : Fin m → F => b ∈ explainedFirstDirections fp P) := rfl

/-- **Degree-preserving consolidation for the plane-point test with `H = F`.**

If a candidate `P` exactly explains an `η` fraction of a degree-`≤ d` raw
plane table and `η` exceeds the Schwartz--Zippel vanishing fraction of the
leading form of `P`, then `P` itself has total degree at most `d`.

This is the sharp-degree step needed after the Moshkovitz--Raz plane decoder:
an explained plane supplies its first ambient direction, and on that line the
restriction of `P` has degree at most `d`.  A nonvanishing leading-form
direction among those explained directions therefore realizes the full degree
of `P` and forces it down to `d`. -/
theorem totalDegree_le_of_explainedPlaneProbability
    (fp : PlanesOracle F m) (P : MvPolynomial (Fin m) F) (d : ℕ) (η : ℝ)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hexplain : η ≤ eventProb (fun p : HSPlane F m => fp p = p.restrict P))
    (hlarge : (P.totalDegree : ℝ) / (Fintype.card F : ℝ) < η) :
    P.totalDegree ≤ d := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  let V := explainedFirstDirections fp P
  have hlead : homogeneousComponent P.totalDegree P ≠ 0 :=
    PCP.RazSafra.homogeneousComponent_totalDegree_ne_zero hP
  have hleaddeg :
      (homogeneousComponent P.totalDegree P).totalDegree = P.totalDegree :=
    (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P).totalDegree hlead
  have hV :
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun b : Fin m → F => b ∈ V) := by
    exact hlarge.trans_le (hexplain.trans
      (explainedPlaneProbability_le_firstDirectionProbability fp P))
  have hVlead :
      ((homogeneousComponent P.totalDegree P).totalDegree : ℝ) /
          (Fintype.card F : ℝ) <
        eventProb (fun b : Fin m → F => b ∈ V) := by
    rw [hleaddeg]
    exact hV
  obtain ⟨v, hvV, hvne⟩ :=
    PCP.RazSafra.exists_good_direction
      (homogeneousComponent P.totalDegree P) hlead V hVlead
  simp only [V, explainedFirstDirections, Finset.mem_filter,
    Finset.mem_univ, true_and] at hvV
  obtain ⟨a, c, hexplained⟩ := hvV
  let p : HSPlane F m := (a, v, c)
  have hline :
      (PCP.RazSafra.restrictToLine P p.firstLine).natDegree ≤ d := by
    rw [HSPlane.restrictToLine_firstLine, ← hexplained]
    exact (firstCoordinateRestriction_natDegree_le (fp p)).trans (hfpdeg p)
  exact PCP.RazSafra.totalDegree_le_of_good_direction_line P p.firstLine d
    (by simpa [p, HSPlane.firstLine] using hvne) hline

namespace GeometricPlaneLabel

/-- A covered canonicalized plane table has a degree-preserving heavy candidate. -/
theorem exists_degreePreservingCandidate_of_plowDimCanonicalizedCover
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    {δcov τ : ℝ} (hτ : 0 < τ)
    (L : Finset (MvPolynomial (Fin m) F))
    (hLcard : (L.card : ℝ) ≤ 2 / τ)
    (hLdeg : ∀ Q ∈ L, Q.totalDegree ≤ m * d)
    (hLheavy : ∀ Q ∈ L, τ ≤ agreementFraction f Q)
    (hcover : 1 - δcov ≤ eventProb (fun sample :
        PCP.MRLowDegree.PlowDimPlanePointSample F F m =>
      ¬ (MvPolynomial.eval (PCP.MRLowDegree.plowDimPlanePointParam F)
            (plowDimCanonicalizedPlaneOracle f fp hfpdeg sample) = f sample.1) ∨
        ∃ Q ∈ L,
          plowDimCanonicalizedPlaneOracle f fp hfpdeg sample =
            PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
              (K := F) (F := F) (m := m) Q sample))
    (hcons : δcov < eventProb (fun p : HSPlane F m =>
      ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p))
    (hfield : (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1)
    (hmass : (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
      (eventProb (fun p : HSPlane F m =>
          ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) - δcov) * τ / 2) :
    ∃ Q ∈ L, Q.totalDegree ≤ d ∧ τ ≤ agreementFraction f Q ∧
      (eventProb (fun p : HSPlane F m =>
          ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) - δcov) * τ / 2 ≤
        eventProb (fun p : HSPlane F m =>
          canonicalizedPlaneOracle f fp hfpdeg p = p.restrict Q) := by
  classical
  let A := plowDimCanonicalizedPlaneOracle f fp hfpdeg
  let C : PCP.MRLowDegree.PlowDimPlanePointSample F F m → Prop := fun sample =>
    MvPolynomial.eval (PCP.MRLowDegree.plowDimPlanePointParam F) (A sample) = f sample.1
  let E : MvPolynomial (Fin m) F →
      PCP.MRLowDegree.PlowDimPlanePointSample F F m → Prop := fun Q sample =>
    A sample = PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
      (K := F) (F := F) (m := m) Q sample
  let β := eventProb (fun p : HSPlane F m =>
    ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) - δcov
  have hβ : 0 < β := by
    dsimp only [β]
    linarith
  have hbad : eventProb (fun sample => C sample ∧ ¬ ∃ Q ∈ L, E Q sample) ≤ δcov := by
    have heq : eventProb (fun sample => ¬ C sample ∨ ∃ Q ∈ L, E Q sample) =
        1 - eventProb (fun sample => C sample ∧ ¬ ∃ Q ∈ L, E Q sample) := by
      rw [← eventProb_not_eq_one_sub (fun sample => C sample ∧ ¬ ∃ Q ∈ L, E Q sample)]
      congr 1
      funext sample
      apply propext
      constructor
      · rintro (hnC | hE)
        · exact fun h => hnC h.1
        · exact fun h => h.2 hE
      · intro h
        by_cases hC : C sample
        · exact Or.inr (by
            by_contra hnE
            exact h ⟨hC, hnE⟩)
        · exact Or.inl hC
    have hc := hcover
    change 1 - δcov ≤ eventProb (fun sample => ¬ C sample ∨ ∃ Q ∈ L, E Q sample) at hc
    rw [heq] at hc
    linarith
  have hsplit : eventProb C ≤
      eventProb (fun sample => C sample ∧ ∃ Q ∈ L, E Q sample) +
        eventProb (fun sample => C sample ∧ ¬ ∃ Q ∈ L, E Q sample) := by
    refine (eventProb_mono (E := C) (F := fun sample =>
      (C sample ∧ ∃ Q ∈ L, E Q sample) ∨
        (C sample ∧ ¬ ∃ Q ∈ L, E Q sample)) ?_).trans (eventProb_or_le _ _)
    intro sample hC
    by_cases hE : ∃ Q ∈ L, E Q sample
    · exact Or.inl ⟨hC, hE⟩
    · exact Or.inr ⟨hC, hE⟩
  have hC : eventProb C = eventProb (fun p : HSPlane F m =>
      ldtAccepts f (canonicalizedPlaneOracle f fp hfpdeg) p) := by
    rfl
  have hcovered : β ≤ eventProb (fun sample => ∃ Q ∈ L, E Q sample) := by
    have hdrop : eventProb (fun sample => C sample ∧ ∃ Q ∈ L, E Q sample) ≤
        eventProb (fun sample => ∃ Q ∈ L, E Q sample) :=
      eventProb_mono (fun _ h => h.2)
    rw [hC] at hsplit
    dsimp only [β]
    linarith
  have hunion : eventProb (fun sample => ∃ Q ∈ L, E Q sample) ≤
      ∑ Q ∈ L, eventProb (E Q) := by
    have hsub := eventProb_exists_le_sum
      (Ω := PCP.MRLowDegree.PlowDimPlanePointSample F F m) (ι := {Q // Q ∈ L})
      (fun Q sample => E (Q : MvPolynomial (Fin m) F) sample)
    have hev : eventProb (fun sample => ∃ Q : {Q // Q ∈ L},
        E (Q : MvPolynomial (Fin m) F) sample) =
        eventProb (fun sample => ∃ Q ∈ L, E Q sample) := by
      congr 1
      funext sample
      apply propext
      constructor
      · rintro ⟨⟨Q, hQ⟩, hE⟩
        exact ⟨Q, hQ, hE⟩
      · rintro ⟨Q, hQ, hE⟩
        exact ⟨⟨Q, hQ⟩, hE⟩
    rw [hev] at hsub
    refine hsub.trans (le_of_eq ?_)
    exact Finset.sum_coe_sort L (fun Q => eventProb (E Q))
  have hsum : β ≤ ∑ Q ∈ L, eventProb (E Q) := hcovered.trans hunion
  have hL : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hsum
    simp at hsum
    linarith
  have hscale : (L.card : ℝ) * (β * τ / 2) ≤ β := by
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    calc
      (L.card : ℝ) * (β * τ / 2) ≤ (2 / τ) * (β * τ / 2) := by
        gcongr
      _ = β := by field_simp
  have hconst : (∑ _Q ∈ L, β * τ / 2) ≤ ∑ Q ∈ L, eventProb (E Q) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact hscale.trans hsum
  obtain ⟨Q, hQL, hQmass⟩ := Finset.exists_le_of_sum_le hL hconst
  have hQdeg := hLdeg Q hQL
  have hrestrict : ∀ sample : PCP.MRLowDegree.PlowDimPlanePointSample F F m,
      PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
          (K := F) (F := F) (m := m) Q sample =
        (plowDimSampleToHSPlane sample).restrict Q :=
    plowDimPlanePointGlobalRestriction_eq_restrict hfield Q hQdeg
  have hEeq : eventProb (E Q) = eventProb (fun p : HSPlane F m =>
      canonicalizedPlaneOracle f fp hfpdeg p = p.restrict Q) := by
    congr 1
    funext sample
    apply propext
    change A sample = PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
        (K := F) (F := F) (m := m) Q sample ↔
      canonicalizedPlaneOracle f fp hfpdeg sample =
        (plowDimSampleToHSPlane sample).restrict Q
    dsimp only [A, plowDimCanonicalizedPlaneOracle]
    rw [hrestrict]
    rfl
  have hexplain : β * τ / 2 ≤ eventProb (fun p : HSPlane F m =>
      canonicalizedPlaneOracle f fp hfpdeg p = p.restrict Q) := by
    rw [← hEeq]
    exact hQmass
  have hQfrac : (Q.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤
      ((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    gcongr
  have hQsharp : Q.totalDegree ≤ d :=
    totalDegree_le_of_explainedPlaneProbability
      (canonicalizedPlaneOracle f fp hfpdeg) Q d (β * τ / 2)
      (canonicalizedPlaneOracle_degree_le f fp hfpdeg) hexplain
      (hQfrac.trans_lt (by simpa only [β] using hmass))
  exact ⟨Q, hQL, hQsharp, hLheavy Q hQL, by simpa only [β] using hexplain⟩

end GeometricPlaneLabel

/-! ## Degree zero and ambient dimension one -/

omit [DecidableEq F] in
/-- A most frequent field value controls both the uniform pigeonhole mass and
the collision probability of the point word. -/
theorem exists_constant_controlling_collision
    (f : (Fin m → F) → F) :
    ∃ a : F,
      1 / (Fintype.card F : ℝ) ≤ agreementFraction f (MvPolynomial.C a) ∧
      eventProb (fun p : (Fin m → F) × (Fin m → F) => f p.1 = f p.2) ≤
        agreementFraction f (MvPolynomial.C a) := by
  simpa only [agreementFraction, MvPolynomial.eval_C] using
    Probability.exists_fiber_mass_ge_collision f

/-- If the local plane polynomials are constant and the plane-point test accepts
with probability at least `δ`, some global constant has agreement at least
`δ² / (1 + 1/|F|)`. -/
theorem exists_degreeZero_planePoint_field_bound
    {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp 0)
    (hacc : δ ≤ ldtAcceptProb f fp) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 0 ∧ δ ^ 2 / (1 + 1 / (Fintype.card F : ℝ)) ≤ agreementFraction f P := by
  classical
  obtain ⟨a, hinv, hcollision⟩ := exists_constant_controlling_collision f
  let ρ := agreementFraction f (MvPolynomial.C a)
  let label : HSPlane F m → F := fun s => (fp s).coeff 0
  let A : HSPlane F m → (Fin 2 → F) → Prop := fun s t => f (s.pointAt t) = label s
  let d : ℝ := 1 / (Fintype.card F : ℝ) ^ 2
  have hfpC (s : HSPlane F m) : fp s = MvPolynomial.C (label s) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hfpdeg s))
  have hprob : eventProb (fun st : HSPlane F m × (Fin 2 → F) => A st.1 st.2) =
      ldtAcceptProb f fp := by
    unfold ldtAcceptProb
    congr 1
    funext st
    change (f (st.1.pointAt st.2) = label st.1) =
      (MvPolynomial.eval st.2 (fp st.1) = f (st.1.pointAt st.2))
    rw [hfpC, MvPolynomial.eval_C]
    exact propext eq_comm
  have hpair (t u : Fin 2 → F) (htu : t ≠ u) :
      eventProb (fun s => A s t ∧ A s u) ≤ ρ := by
    calc
      _ ≤ eventProb (fun s : HSPlane F m => f (s.pointAt t) = f (s.pointAt u)) :=
        eventProb_mono (fun _ h => h.1.trans h.2.symm)
      _ = eventProb (fun xy : (Fin m → F) × (Fin m → F) => f xy.1 = f xy.2) :=
        planeSampler_pairwiseIndependent_relation t u htu (fun x y => f x = f y)
      _ ≤ ρ := hcollision
  have hsquare := Probability.sq_eventProb_le_of_pair_bound A hpair
  dsimp only at hsquare
  rw [hprob, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hsquare
  change (ldtAcceptProb f fp) ^ 2 ≤ d * ldtAcceptProb f fp + (1 - d) * ρ at hsquare
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdρ : d ≤ (1 / (Fintype.card F : ℝ)) * ρ := calc
    d = (1 / (Fintype.card F : ℝ)) * (1 / (Fintype.card F : ℝ)) := by
      dsimp only [d]
      rw [← one_div_pow, pow_two]
    _ ≤ (1 / (Fintype.card F : ℝ)) * ρ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
  have hρ : 0 ≤ ρ := le_trans (by positivity) hinv
  have hp : ldtAcceptProb f fp ≤ 1 := eventProb_le_one _
  refine ⟨MvPolynomial.C a, by simp, (div_le_iff₀ (by positivity)).2 ?_⟩
  calc
    δ ^ 2 ≤ (ldtAcceptProb f fp) ^ 2 := by gcongr
    _ ≤ d * ldtAcceptProb f fp + (1 - d) * ρ := hsquare
    _ ≤ d + ρ := by
      have h₁ := mul_le_mul_of_nonneg_left hp hd
      have h₂ := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hd) hρ
      linarith
    _ ≤ ρ * (1 + 1 / (Fintype.card F : ℝ)) := by linarith only [hdρ]

/-- The constant case in the plane-point test's uniform agreement bound. -/
theorem exists_degreeZero_planePoint
    {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (hfpdeg : PlanesOracleDegreeLE fp 0)
    (hacc : δ ≤ ldtAcceptProb f fp) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 0 ∧ δ ^ 2 / 8 ≤ agreementFraction f P := by
  obtain ⟨P, hdeg, hbound⟩ := exists_degreeZero_planePoint_field_bound hδ f fp hfpdeg hacc
  have hcard : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hrecip : 1 / (Fintype.card F : ℝ) ≤ 1 := by
    simpa using one_div_le_one_div_of_le zero_lt_one hcard
  refine ⟨P, hdeg, le_trans ?_ hbound⟩
  exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)

/-- The affine inverse substitution that turns a bivariate plane polynomial,
with its second parameter fixed, into an ambient polynomial in dimension one. -/
noncomputable def oneDimensionalPlaneLift
    (p : HSPlane F 1) (v : F) (q : MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 1) F :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then
      C ((p.2.1 0)⁻¹) * (X 0 - C (p.1 0 + v * p.2.2 0))
    else C v) q

omit [Fintype F] [DecidableEq F] in
theorem oneDimensionalPlaneLift_totalDegree_le
    (p : HSPlane F 1) (v : F) (q : MvPolynomial (Fin 2) F) :
    (oneDimensionalPlaneLift p v q).totalDegree ≤ q.totalDegree := by
  unfold oneDimensionalPlaneLift
  apply PCP.aeval_totalDegree_le
  intro i
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    have hsub :
        (X 0 - C (p.1 0 + v * p.2.2 0) : MvPolynomial (Fin 1) F).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      rw [max_le_iff]
      exact ⟨by simp, by rw [MvPolynomial.totalDegree_C]; omega⟩
    calc
      (C ((p.2.1 0)⁻¹) *
          (X 0 - C (p.1 0 + v * p.2.2 0)) : MvPolynomial (Fin 1) F).totalDegree ≤
          (C ((p.2.1 0)⁻¹) : MvPolynomial (Fin 1) F).totalDegree +
            (X 0 - C (p.1 0 + v * p.2.2 0) : MvPolynomial (Fin 1) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) hsub
      _ = 1 := by omega
  · simp [hi]

/-- In dimension one, a nonzero first plane direction identifies the first
parameter line with the entire ambient space. -/
def oneDimensionalPlaneParamEquiv
    (p : HSPlane F 1) (v : F) (hp : p.2.1 ≠ 0) : F ≃ (Fin 1 → F) where
  toFun u := p.pointAt ![u, v]
  invFun x := (p.2.1 0)⁻¹ * (x 0 - (p.1 0 + v * p.2.2 0))
  left_inv := by
    intro u
    have hp0 : p.2.1 0 ≠ 0 := by
      intro hzero
      apply hp
      funext i
      fin_cases i
      exact hzero
    change (p.2.1 0)⁻¹ *
      (p.1 0 + u * p.2.1 0 + v * p.2.2 0 -
        (p.1 0 + v * p.2.2 0)) = u
    field_simp
    ring
  right_inv := by
    intro x
    funext i
    fin_cases i
    have hp0 : p.2.1 0 ≠ 0 := by
      intro hzero
      apply hp
      funext j
      fin_cases j
      exact hzero
    change p.1 0 +
      ((p.2.1 0)⁻¹ * (x 0 - (p.1 0 + v * p.2.2 0))) * p.2.1 0 +
        v * p.2.2 0 = x 0
    field_simp
    ring

omit [Fintype F] [DecidableEq F] in
theorem oneDimensionalPlaneLift_eval_pointAt
    (p : HSPlane F 1) (v u : F) (q : MvPolynomial (Fin 2) F)
    (hp : p.2.1 ≠ 0) :
    MvPolynomial.eval (p.pointAt ![u, v])
        (oneDimensionalPlaneLift p v q) =
      MvPolynomial.eval ![u, v] q := by
  have hp0 : p.2.1 0 ≠ 0 := by
    intro hzero
    apply hp
    funext i
    fin_cases i
    exact hzero
  have hcomp :
      MvPolynomial.eval (p.pointAt ![u, v])
          (oneDimensionalPlaneLift p v q) =
        MvPolynomial.aeval (fun i : Fin 2 =>
          MvPolynomial.aeval (p.pointAt ![u, v])
            (if i = 0 then
              C ((p.2.1 0)⁻¹) * (X 0 - C (p.1 0 + v * p.2.2 0))
            else C v : MvPolynomial (Fin 1) F)) q := by
    unfold oneDimensionalPlaneLift
    rw [show MvPolynomial.eval (p.pointAt ![u, v])
      (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then
          C ((p.2.1 0)⁻¹) * (X 0 - C (p.1 0 + v * p.2.2 0))
        else C v) q) =
      MvPolynomial.aeval (p.pointAt ![u, v])
        (MvPolynomial.aeval (fun i : Fin 2 =>
          if i = 0 then
            C ((p.2.1 0)⁻¹) * (X 0 - C (p.1 0 + v * p.2.2 0))
          else C v) q) from rfl]
    simp only [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  rw [hcomp]
  change MvPolynomial.aeval _ q = MvPolynomial.aeval ![u, v] q
  apply congrArg (fun z : Fin 2 → F => MvPolynomial.aeval z q)
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, map_mul, MvPolynomial.aeval_C, map_sub,
      MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      HSPlane.pointAt, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · have hi1 : i = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      · rfl
    subst i
    rw [ite_eq_right hi]
    simp only [MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]

omit [DecidableEq F] in
/-- A one-parameter slice of a local plane polynomial with nonzero ambient
direction becomes a global degree-preserving polynomial in dimension one. -/
theorem exists_oneDimensionalPolynomial_of_planeFirstDirection
    (f : (Fin 1 → F) → F) (fp : PlanesOracle F 1)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (p : HSPlane F 1) (v : F) (hp : p.2.1 ≠ 0) :
    ∃ P : MvPolynomial (Fin 1) F,
      P.totalDegree ≤ d ∧
      eventProb (fun u : F =>
        MvPolynomial.eval ![u, v] (fp p) = f (p.pointAt ![u, v])) ≤
          agreementFraction f P := by
  let P := oneDimensionalPlaneLift p v (fp p)
  refine ⟨P, (oneDimensionalPlaneLift_totalDegree_le p v (fp p)).trans
    (hfpdeg p), ?_⟩
  have heq :
      eventProb (fun u : F =>
        MvPolynomial.eval ![u, v] (fp p) = f (p.pointAt ![u, v])) =
        agreementFraction f P := by
    unfold agreementFraction
    apply eventProb_equiv (oneDimensionalPlaneParamEquiv p v hp)
    intro u
    change MvPolynomial.eval ![u, v] (fp p) = f (p.pointAt ![u, v]) ↔
      f (p.pointAt ![u, v]) = MvPolynomial.eval (p.pointAt ![u, v]) P
    rw [show MvPolynomial.eval (p.pointAt ![u, v]) P =
      MvPolynomial.eval ![u, v] (fp p) by
        exact oneDimensionalPlaneLift_eval_pointAt p v u (fp p) hp]
    exact eq_comm
  rw [heq]

/-- The Raz--Safra conclusion in ambient dimension one and positive degree. -/
theorem exists_oneDimensional_planePoint
    (d : ℕ) (δ : ℝ) (hd : 1 ≤ d) (hδ : 0 < δ)
    (hfield : ((((2 : ℕ) ^ 160 : ℕ) : ℝ) * d *
      ((1 : ℝ) / δ) ^ 8) ≤ (Fintype.card F : ℝ))
    (f : (Fin 1 → F) → F) (fp : PlanesOracle F 1)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hacc : δ ≤ ldtAcceptProb f fp) :
    ∃ P : MvPolynomial (Fin 1) F,
      P.totalDegree ≤ d ∧ δ ^ 2 / 8 ≤ agreementFraction f P := by
  classical
  have hδ1 : δ ≤ 1 := hacc.trans (eventProb_le_one _)
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfieldScaled : (((2 : ℕ) ^ 160 : ℕ) : ℝ) * (d : ℝ) ≤
      (Fintype.card F : ℝ) * δ ^ 8 := by
    calc
      (((2 : ℕ) ^ 160 : ℕ) : ℝ) * (d : ℝ) =
          ((((2 : ℕ) ^ 160 : ℕ) : ℝ) * (d : ℝ) *
            ((1 : ℝ) / δ) ^ 8) * δ ^ 8 := by
        field_simp
      _ ≤ (Fintype.card F : ℝ) * δ ^ 8 :=
        mul_le_mul_of_nonneg_right hfield (by positivity)
  have hδpow : δ ^ 8 ≤ δ := by
    have hδ7 : δ ^ 7 ≤ 1 := pow_le_one₀ hδ.le hδ1
    calc
      δ ^ 8 = δ * δ ^ 7 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ7 hδ.le
      _ = δ := by ring
  have htwo : (2 : ℝ) ≤ (Fintype.card F : ℝ) * δ := by
    calc
      (2 : ℝ) ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) := by norm_num
      _ ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) * (d : ℝ) := by
        nlinarith [mul_nonneg
          (show (0 : ℝ) ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) by positivity)
          (sub_nonneg.mpr hdR)]
      _ ≤ (Fintype.card F : ℝ) * δ ^ 8 := hfieldScaled
      _ ≤ (Fintype.card F : ℝ) * δ :=
        mul_le_mul_of_nonneg_left hδpow hqpos.le
  have hinv : 1 / (Fintype.card F : ℝ) ≤ δ / 2 := by
    apply (div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  let s : HSPlane F 1 → ℝ := planeSuccessProb f fp
  let G : Finset (HSPlane F 1) := Finset.univ.filter fun p => p.2.1 ≠ 0
  have hG : G.Nonempty := by
    let p : HSPlane F 1 := (0, fun _ => 1, 0)
    refine ⟨p, ?_⟩
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hp
    have h := congrFun hp 0
    simp [p] at h
  obtain ⟨p, hpG, hpmax⟩ := Finset.exists_max_image G s hG
  have hp : p.2.1 ≠ 0 := by
    simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and] using hpG
  have hbad : eventProb (fun q : HSPlane F 1 => q.2.1 = 0) =
      1 / (Fintype.card F : ℝ) := by
    rw [eventProb_equiv (planeFirstDirectionEquiv F 1)
      (fun q : HSPlane F 1 => q.2.1 = 0)
      (fun q : (Fin 1 → F) × ((Fin 1 → F) × (Fin 1 → F)) => q.1 = 0)
      (fun _ => Iff.rfl)]
    rw [eventProb_prod_eq_avg_right]
    simp_rw [eventProb_const]
    change eventProb (fun b : Fin 1 → F => b = 0) = _
    rw [eventProb_singleton_eq_inv_card]
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hsPoint : ∀ q : HSPlane F 1,
      s q ≤ s p + propIndicator (q.2.1 = 0) := by
    intro q
    by_cases hq : q.2.1 = 0
    · have hq1 : s q ≤ 1 := eventProb_le_one _
      have hp0 : 0 ≤ s p := eventProb_nonneg _
      simp only [propIndicator, hq, ite_true]
      linarith
    · have hqG : q ∈ G := by simp [G, hq]
      have hqle := hpmax q hqG
      simp only [propIndicator, hq, ite_false, add_zero]
      exact hqle
  have hsAvg := Probability.avg_le_avg hsPoint
  rw [Probability.avg_add, Probability.avg_const] at hsAvg
  change Probability.avg s ≤ s p + eventProb (fun q : HSPlane F 1 => q.2.1 = 0) at hsAvg
  have hpLower : δ - 1 / (Fintype.card F : ℝ) ≤ s p := by
    rw [← hbad]
    rw [avg_planeSuccessProb_eq_ldtAcceptProb] at hsAvg
    linarith
  let fiber : F → ℝ := fun v => eventProb (fun u : F =>
    MvPolynomial.eval ![u, v] (fp p) = f (p.pointAt ![u, v]))
  obtain ⟨v, _hv, hvmax⟩ :=
    Finset.exists_max_image Finset.univ fiber (by simp)
  have hsFiber : s p ≤ fiber v := by
    have hsEq : s p = Probability.avg fiber := by
      unfold s planeSuccessProb fiber
      rw [eventProb_equiv (PCP.RazSafra.finTwoFunEquivProd F)
        (fun t : Fin 2 → F =>
          MvPolynomial.eval t (fp p) = f (p.pointAt t))
        (fun uv : F × F =>
          MvPolynomial.eval ![uv.1, uv.2] (fp p) =
            f (p.pointAt ![uv.1, uv.2]))]
      · rw [eventProb_prod_eq_avg_left]
      · intro t
        have ht : t = ![t 0, t 1] := by
          funext i
          fin_cases i <;> rfl
        change MvPolynomial.eval t (fp p) = f (p.pointAt t) ↔
          MvPolynomial.eval ![t 0, t 1] (fp p) =
            f (p.pointAt ![t 0, t 1])
        rw [← ht]
    rw [hsEq]
    calc
      Probability.avg fiber ≤ Probability.avg (fun _w : F => fiber v) :=
        Probability.avg_le_avg (fun w => hvmax w (by simp))
      _ = fiber v := Probability.avg_const _
  obtain ⟨P, hPdeg, hPagree⟩ :=
    exists_oneDimensionalPolynomial_of_planeFirstDirection
      f fp hfpdeg p v hp
  refine ⟨P, hPdeg, ?_⟩
  apply le_trans ?_ (hsFiber.trans hPagree)
  have hδsq : δ ^ 2 ≤ δ := by
    nlinarith [mul_self_le_mul_self hδ.le hδ1]
  nlinarith

/-- The Raz--Safra field-size floor makes the MR plane-test error a small
fraction of the observed acceptance. -/
theorem mrTheorem21DeltaLowerBound_le_of_razSafraFieldSize
    {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfield : ((((2 : ℕ) ^ 160 : ℕ) : ℝ) * d *
      ((m : ℝ) / δ) ^ 8) ≤ (Fintype.card K : ℝ)) :
    PCP.MRLowDegree.mrTheorem21DeltaLowerBound K K m d ≤ δ / 65536 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmR
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hfield' : (2 : ℝ) ^ 160 * (d : ℝ) *
      ((m : ℝ) ^ 8 / δ ^ 8) ≤ (Fintype.card K : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, div_pow] using hfield
  have hscaled : (2 : ℝ) ^ 160 * (d : ℝ) * (m : ℝ) ^ 8 ≤
      (Fintype.card K : ℝ) * δ ^ 8 := by
    calc
      (2 : ℝ) ^ 160 * (d : ℝ) * (m : ℝ) ^ 8 =
          ((2 : ℝ) ^ 160 * (d : ℝ) * ((m : ℝ) ^ 8 / δ ^ 8)) * δ ^ 8 := by
            field_simp
      _ ≤ (Fintype.card K : ℝ) * δ ^ 8 :=
        mul_le_mul_of_nonneg_right hfield' (by positivity)
  have hwbase : (1 : ℝ) / (Fintype.card K : ℝ) ≤
      (δ / ((2 : ℝ) ^ 20 * (m : ℝ))) ^ 8 := by
    rw [div_pow, div_le_div_iff₀ hq (by positivity)]
    calc
      (1 : ℝ) * (((2 : ℝ) ^ 20 * (m : ℝ)) ^ 8) =
          (2 : ℝ) ^ 160 * (m : ℝ) ^ 8 := by ring
      _ ≤ (2 : ℝ) ^ 160 * (d : ℝ) * (m : ℝ) ^ 8 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hdR (show 0 ≤ (2 : ℝ) ^ 160 by positivity)
      _ ≤ (Fintype.card K : ℝ) * δ ^ 8 := hscaled
      _ = δ ^ 8 * (Fintype.card K : ℝ) := by ring
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hδ84 : δ ^ 8 ≤ δ ^ 4 := by
    calc
      δ ^ 8 = δ ^ 4 * δ ^ 4 := by ring
      _ ≤ δ ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ4 (by positivity)
      _ = δ ^ 4 := by ring
  have hubase : (m : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ)) ≤
      (δ / ((2 : ℝ) ^ 20 * (m : ℝ))) ^ 4 := by
    rw [show (m : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ)) =
      ((m : ℝ) * (d : ℝ)) / (Fintype.card K : ℝ) by ring]
    rw [div_pow, div_le_div_iff₀ hq (by positivity)]
    calc
      (m : ℝ) * (d : ℝ) * (((2 : ℝ) ^ 20 * (m : ℝ)) ^ 4) =
          (2 : ℝ) ^ 80 * (d : ℝ) * (m : ℝ) ^ 5 := by ring
      _ ≤ (2 : ℝ) ^ 160 * (d : ℝ) * (m : ℝ) ^ 8 := by
        have hm58 : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 8 :=
          pow_le_pow_right₀ hmR (by norm_num)
        have hpow : (2 : ℝ) ^ 80 ≤ (2 : ℝ) ^ 160 :=
          pow_le_pow_right₀ (by norm_num) (by decide)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg d)) hm58
          (by positivity) (by positivity)
      _ ≤ (Fintype.card K : ℝ) * δ ^ 8 := hscaled
      _ ≤ (Fintype.card K : ℝ) * δ ^ 4 :=
        mul_le_mul_of_nonneg_left hδ84 hq.le
      _ = δ ^ 4 * (Fintype.card K : ℝ) := by ring
  have hw := PCP.MRLowDegree.mrEighthRoot_le_of_le_pow_eight
    (show (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) by positivity)
    (show (0 : ℝ) ≤ δ / ((2 : ℝ) ^ 20 * (m : ℝ)) by positivity) hwbase
  have hu := PCP.MRLowDegree.mrFourthRoot_le_of_le_pow_four
    (show (0 : ℝ) ≤ (m : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ)) by positivity)
    (show (0 : ℝ) ≤ δ / ((2 : ℝ) ^ 20 * (m : ℝ)) by positivity) hubase
  have hmw : (m : ℝ) * PCP.MRLowDegree.mrEighthRoot
      (1 / (Fintype.card K : ℝ)) ≤ δ / (2 : ℝ) ^ 20 := by
    calc
      (m : ℝ) * PCP.MRLowDegree.mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤
          (m : ℝ) * (δ / ((2 : ℝ) ^ 20 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hw hmpos.le
      _ = δ / (2 : ℝ) ^ 20 := by field_simp
  have hmu : (m : ℝ) * PCP.MRLowDegree.mrFourthRoot
      ((m : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ))) ≤ δ / (2 : ℝ) ^ 20 := by
    calc
      (m : ℝ) * PCP.MRLowDegree.mrFourthRoot
          ((m : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ))) ≤
          (m : ℝ) * (δ / ((2 : ℝ) ^ 20 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hu hmpos.le
      _ = δ / (2 : ℝ) ^ 20 := by field_simp
  unfold PCP.MRLowDegree.mrTheorem21DeltaLowerBound
  linarith only [hmw, hmu, hδ.le]

/-- The MR plane decoder, canonicalization, and sharp degree consolidation
prove the Raz--Safra conclusion in ambient dimension at least two. -/
theorem exists_positiveDimensionalPositiveDegree_planePoint
    {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (m d : ℕ) (δ : ℝ) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hδ : 0 < δ)
    (hfield : ((((2 : ℕ) ^ 160 : ℕ) : ℝ) * d *
      ((m : ℝ) / δ) ^ 8) ≤ (Fintype.card K : ℝ))
    (f : (Fin m → K) → K) (fp : PlanesOracle K m)
    (hfpdeg : PlanesOracleDegreeLE fp d)
    (hacc : δ ≤ ldtAcceptProb f fp) :
    ∃ P : MvPolynomial (Fin m) K,
      P.totalDegree ≤ d ∧ δ ^ 2 / 8 ≤ agreementFraction f P := by
  classical
  have hδ1 : δ ≤ 1 := hacc.trans (eventProb_le_one _)
  have hm1 : 1 ≤ m := hm.trans' (by norm_num)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio : (m : ℝ) ≤ (m : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sub_nonneg.mpr hδ1)]
  have hratio1 : (1 : ℝ) ≤ (m : ℝ) / δ := hmR.trans hratio
  have hregR : ((1048576 * m * d : ℕ) : ℝ) ≤ (Fintype.card K : ℝ) := by
    refine le_trans ?_ hfield
    push_cast
    have hpow : (m : ℝ) ^ 1 ≤ ((m : ℝ) / δ) ^ 8 := by
      have hmPow : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ 8 :=
        pow_le_pow_right₀ hmR (by norm_num)
      have hratioPow : (m : ℝ) ^ 8 ≤ ((m : ℝ) / δ) ^ 8 :=
        pow_le_pow_left₀ (by positivity) hratio 8
      exact hmPow.trans hratioPow
    have hconst : (1048576 : ℝ) ≤ ((2 : ℕ) ^ 160 : ℕ) := by norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hconst)
      (mul_nonneg (show (0 : ℝ) ≤ d by positivity) (show (0 : ℝ) ≤ m by positivity)),
      mul_nonneg (show (0 : ℝ) ≤ d by positivity) (sub_nonneg.mpr hpow)]
  have hreg : 1048576 * m * d ≤ Fintype.card K := by exact_mod_cast hregR
  have hcardR : (281474976710656 : ℝ) ≤ (Fintype.card K : ℝ) := by
    refine le_trans ?_ hfield
    have hpow : (1 : ℝ) ≤ ((m : ℝ) / δ) ^ 8 := one_le_pow₀ hratio1
    have hconst : (281474976710656 : ℝ) ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) := by
      norm_num
    have hprod : (((2 : ℕ) ^ 160 : ℕ) : ℝ) ≤
        (((2 : ℕ) ^ 160 : ℕ) : ℝ) * d * ((m : ℝ) / δ) ^ 8 := by
      nlinarith [mul_nonneg
        (show (0 : ℝ) ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) by positivity)
        (sub_nonneg.mpr hdR),
        mul_nonneg
          (show (0 : ℝ) ≤ (((2 : ℕ) ^ 160 : ℕ) : ℝ) * d by positivity)
          (sub_nonneg.mpr hpow)]
    exact hconst.trans hprod
  have hcard : 281474976710656 ≤ Fintype.card K := by exact_mod_cast hcardR
  let Δ := PCP.MRLowDegree.mrTheorem21DeltaLowerBound K K m d
  let s := Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ))
  let loss := (8 * (m : ℝ) - 10) * PCP.MRLowDegree.mrLemma9DimensionTheta K K m d
  let τ := (fun g => g - loss) (δ / 4 - s) - s
  have hΔ : Δ ≤ δ / 65536 :=
    mrTheorem21DeltaLowerBound_le_of_razSafraFieldSize hm1 hd hδ hδ1 hfield
  have hΔ0 : 0 ≤ Δ := PCP.MRLowDegree.mrTheorem21DeltaLowerBound_nonneg K K m d
  have hΔ2 : Δ < 2 := by nlinarith
  have hsΔ : 4 * s ≤ Δ := by
    dsimp only [s, Δ]
    exact PCP.MRLowDegree.four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound
      (K := K) (F := K) (m := m) (d0 := d) (by omega) hΔ2
  have hsδ : s ≤ δ / 262144 := by nlinarith
  have hlossΔ : loss ≤ 128 * Δ := by
    dsimp only [loss]
    exact PCP.MRLowDegree.lemma9_claimTwo_loss_le_planePointSoundnessScale K K hm
  have hlossδ : loss ≤ δ / 512 := by nlinarith
  have hτlower : δ / 8 ≤ τ := by
    dsimp only [τ]
    nlinarith
  have hτ : 0 < τ := lt_of_lt_of_le (by nlinarith) hτlower
  have hδlo : s < δ / 4 := by nlinarith
  have hδhi : δ / 4 < 1 := by nlinarith
  have htwos : 2 * s ≤ τ := by nlinarith
  have hlist :=
    GeometricPlaneLabel.exists_plowDimCanonicalizedPlanePointList
      (F := K) (m := m) (d := d) hm hd hcard hreg f fp hfpdeg
      (δcov := δ / 4) (by simpa only [s] using hδlo) hδhi
      (by
        change 2 * s ≤ τ
        exact htwos)
      (by
        change 0 < τ
        exact hτ)
  obtain ⟨L, hLcard, hLdeg, hLheavy, hLcover⟩ := hlist
  change (L.card : ℝ) ≤ 2 / τ at hLcard
  change ∀ Q ∈ L, τ ≤ agreementFraction f Q at hLheavy
  change 1 - δ / 4 ≤ eventProb (fun sample :
      PCP.MRLowDegree.PlowDimPlanePointSample K K m =>
    ¬ (MvPolynomial.eval (PCP.MRLowDegree.plowDimPlanePointParam K)
          (GeometricPlaneLabel.plowDimCanonicalizedPlaneOracle f fp hfpdeg sample) =
        f sample.1) ∨
      ∃ Q ∈ L,
        GeometricPlaneLabel.plowDimCanonicalizedPlaneOracle f fp hfpdeg sample =
          PCP.MRLowDegree.plowDimPlanePointGlobalRestriction
            (K := K) (F := K) (m := m) Q sample) at hLcover
  let base := eventProb (fun p : HSPlane K m =>
    ldtAccepts f (GeometricPlaneLabel.canonicalizedPlaneOracle f fp hfpdeg) p)
  have hbadEq : eventProb (fun p : HSPlane K m => ¬ p.affPlane.Indep) =
      eventProb (fun sample : PCP.MRLowDegree.PlowDimPlanePointSample K K m =>
        PCP.MRLowDegree.ReedMuller.manifoldDirectionPairBad
          (K := K) (F := K) (m := m) sample) := by
    congr 1
    funext sample
    apply propext
    constructor
    · intro hn
      by_contra hnotbad
      exact hn (GeometricPlaneLabel.plowDimSampleToHSPlane_indep_of_not_bad
        sample hnotbad)
    · exact GeometricPlaneLabel.HSPlane.not_affPlane_indep_of_manifoldDirectionPairBad
        sample
  have hbadΔ : eventProb (fun p : HSPlane K m => ¬ p.affPlane.Indep) ≤ Δ := by
    rw [hbadEq]
    dsimp only [Δ]
    exact PCP.MRLowDegree.eventProb_manifoldDirectionPairBad_le_mrTheorem21DeltaLowerBound
      (K := K) (F := K) (m := m) (d0 := d) hm
  have hcanon := GeometricPlaneLabel.ldtAcceptProb_sub_degenerate_le_canonicalized_base
    f fp hfpdeg
  have hbase : δ - Δ ≤ base := by
    dsimp only [base]
    linarith
  have hbaseLower : δ / 2 ≤ base - δ / 4 := by nlinarith
  have hcons : δ / 4 < base := by nlinarith
  have ha0 : 0 ≤ (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ)) := by positivity
  have hsSq : s ^ 2 = (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ)) := by
    dsimp only [s]
    exact Real.sq_sqrt ha0
  have haSmall : (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ)) < δ ^ 2 / 32 := by
    rw [← hsSq]
    have hs0 : 0 ≤ s := by dsimp only [s]; positivity
    have hsSqBound : s ^ 2 ≤ (δ / 262144) ^ 2 :=
      (sq_le_sq₀ hs0 (by positivity)).2 hsδ
    nlinarith [hsSqBound, sq_pos_of_pos hδ]
  have hprod : δ ^ 2 / 32 ≤ (base - δ / 4) * τ / 2 := by
    have hbase0 : 0 ≤ base - δ / 4 :=
      (by positivity : (0 : ℝ) ≤ δ / 2).trans hbaseLower
    have hmul : (δ / 2) * (δ / 8) ≤ (base - δ / 4) * τ :=
      mul_le_mul hbaseLower hτlower (by positivity) hbase0
    calc
      δ ^ 2 / 32 = ((δ / 2) * (δ / 8)) / 2 := by ring
      _ ≤ ((base - δ / 4) * τ) / 2 :=
        div_le_div_of_nonneg_right hmul (by norm_num)
  have hmass : (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ)) <
      (base - δ / 4) * τ / 2 := haSmall.trans_le hprod
  have hmdfield : (((m * d : ℕ) : ℝ) / (Fintype.card K : ℝ)) < 1 := by
    have hδsq : δ ^ 2 ≤ (1 : ℝ) := by
      simpa using (sq_le_sq₀ hδ.le (by norm_num : (0 : ℝ) ≤ 1)).2 hδ1
    exact haSmall.trans_le ((div_le_self (sq_nonneg δ) (by norm_num)).trans hδsq)
  obtain ⟨P, _hPL, hPdeg, hPagree, _hPmass⟩ :=
    GeometricPlaneLabel.exists_degreePreservingCandidate_of_plowDimCanonicalizedCover
      (F := K) (m := m) (d := d) f fp hfpdeg hτ L hLcard hLdeg hLheavy hLcover
      (by simpa only [base] using hcons) hmdfield
      (by simpa only [base] using hmass)
  refine ⟨P, hPdeg, ?_⟩
  have hδsqδ : δ ^ 2 ≤ δ := by
    calc
      δ ^ 2 = δ * δ := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
      _ = δ := by ring
  exact ((div_le_div_of_nonneg_right hδsqδ (by norm_num)).trans hτlower).trans hPagree

/-! ## Theorem 31 (Raz–Safra) -/

/-- **Theorem 31** ([13] Raz–Safra).

The proof specializes the Moshkovitz--Raz plane-vs-point list decoder to `H = F`,
canonicalizes the raw Harsha–Sudan plane table, and applies sharp degree consolidation
to the selected explained candidate.  Degree zero and ambient dimensions zero
and one are discharged by elementary finite-probability and univariate arguments. -/
theorem exists_razSafra_planePointTest :
    ∃ c₀ c₁ c₂ c₃ : ℕ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m),
          PlanesOracleDegreeLE fp d →
          δ ≤ ldtAcceptProb f fp →
          ∃ P : MvPolynomial (Fin m) K,
            P.totalDegree ≤ d ∧ (δ ^ c₂ / (c₃ : ℝ)) ≤ agreementFraction f P := by
  refine ⟨(2 : ℕ) ^ 160, 8, 2, 8, by positivity, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro K _ _ _ m d δ hδ hfield f fp hfpdeg hacc
  by_cases hd0 : d = 0
  · subst d
    exact exists_degreeZero_planePoint hδ f fp hfpdeg hacc
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  by_cases hm0 : m = 0
  · subst m
    let z : Fin 0 → K := fun i => Fin.elim0 i
    refine ⟨MvPolynomial.C (f z), by simp, ?_⟩
    have hagree : agreementFraction f (MvPolynomial.C (f z)) = 1 := by
      unfold agreementFraction
      have hevent :
          (fun x : Fin 0 → K =>
            f x = MvPolynomial.eval x (MvPolynomial.C (f z))) =
            fun _ => True := by
        funext x
        apply propext
        simp only [MvPolynomial.eval_C, iff_true]
        rw [Subsingleton.elim x z]
      rw [hevent]
      simp [eventProb, Probability.avg]
    rw [hagree]
    have hδ1 : δ ≤ 1 := hacc.trans (eventProb_le_one _)
    have hδsq : δ ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self hδ.le hδ1]
    nlinarith
  by_cases hm1 : m = 1
  · subst m
    apply exists_oneDimensional_planePoint (F := K) d δ hd hδ (f := f) (fp := fp)
      (hfpdeg := hfpdeg) (hacc := hacc)
    simpa using hfield
  · have hm : 2 ≤ m := by omega
    exact exists_positiveDimensionalPositiveDegree_planePoint
      m d δ hm hd hδ hfield f fp hfpdeg hacc

/-! ## The random extension of `f|_S` (the proof of Lemma 32) -/

/-- A uniformly random `F`-valued function has exponentially small probability of agreeing with
a fixed target on more than a `γ/2` fraction of a masked domain.  Choosing the exponential-moment
parameter `log (γ|F|/2)` retains the q-ary `log |F|` gain needed in Appendix C. -/
theorem maskedRandomFunctionAgreementTail
    {X E : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype E] [Nonempty E] [DecidableEq E]
    (mask : X → Prop) (target : X → E) {γ : ℝ}
    (hscale : 2 < γ * (Fintype.card E : ℝ)) :
    eventProb (fun filler : X → E =>
        γ / 2 < eventProb (fun x : X => mask x ∧ filler x = target x)) ≤
      Real.exp (-(γ / 2 * (Fintype.card X : ℝ)) *
        (Real.log (γ * (Fintype.card E : ℝ) / 2) - 1)) := by
  classical
  let I : X → E → ℝ := fun x a => if mask x ∧ a = target x then 1 else 0
  let count : (X → E) → ℝ := fun filler => ∑ x : X, I x (filler x)
  let q : ℝ := Fintype.card E
  let N : ℝ := Fintype.card X
  let z : ℝ := γ * q / 2
  have hq : 0 < q := by
    simp only [q]
    exact_mod_cast Fintype.card_pos
  have hI : ∀ x a, I x a ∈ Set.Icc (0 : ℝ) 1 := by
    intro x a
    simp only [I]
    split <;> simp
  have hIavg : ∀ x, Probability.avg (I x) ≤ 1 / q := by
    intro x
    by_cases hx : mask x
    · have heq : Probability.avg (I x) = eventProb (fun a : E => a = target x) := by
        unfold I eventProb
        apply congrArg Probability.avg
        funext a
        by_cases ha : a = target x <;> simp [hx, ha]
      rw [heq, eventProb_singleton_eq_inv_card]
    · simp [I, hx, Probability.avg, hq.le]
  have hz : 1 < z := by
    simp only [z, q]
    linarith
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hmgf :
      Probability.avg (fun filler : X → E => Real.exp (Real.log z * count filler)) ≤
        Real.exp (((Real.exp (Real.log z) - 1) / q) * N) := by
    let w : X → E → ℝ := fun x a => Real.exp (Real.log z * I x a)
    have hpoint : ∀ filler : X → E,
        Real.exp (Real.log z * count filler) = ∏ x : X, w x (filler x) := by
      intro filler
      rw [show Real.log z * count filler = ∑ x : X, Real.log z * I x (filler x) by
        simp [count, Finset.mul_sum]]
      exact Real.exp_sum Finset.univ (fun x => Real.log z * I x (filler x))
    rw [show (fun filler : X → E => Real.exp (Real.log z * count filler)) =
        (fun filler : X → E => ∏ x : X, w x (filler x)) by
      funext filler
      exact hpoint filler]
    rw [Probability.avg_randomFunction_prod_eq_prod_avg w]
    calc
      (∏ x : X, Probability.avg (w x)) ≤
          ∏ _x : X, Real.exp ((Real.exp (Real.log z) - 1) / q) := by
        apply Finset.prod_le_prod₀
        · intro x _
          exact Probability.avg_nonneg fun a => Real.exp_nonneg _
        · intro x _
          have hcoord := Probability.Chernoff.avg_exp_mul_le_exp (I x) (hI x) (Real.log z)
          have hx := mul_le_mul_of_nonneg_left (hIavg x)
            (sub_nonneg.mpr (Real.one_le_exp hlog.le))
          rw [mul_one_div] at hx
          exact hcoord.trans (Real.exp_le_exp.mpr hx)
      _ = Real.exp (((Real.exp (Real.log z) - 1) / q) * N) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        simp only [N]
        ring
  have htail := Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    count (lam := Real.log z) (t := γ / 2 * N)
    (M := ((Real.exp (Real.log z) - 1) / q) * N) hlog hmgf
  have hevent :
      (fun filler : X → E =>
        γ / 2 < eventProb (fun x : X => mask x ∧ filler x = target x)) =
      (fun filler : X → E => γ / 2 * N < count filler) := by
    funext filler
    apply propext
    have hcard : (0 : ℝ) < N := by
      simp only [N]
      exact_mod_cast Fintype.card_pos
    have hprob :
        eventProb (fun x : X => mask x ∧ filler x = target x) =
          Probability.avg (fun x : X => I x (filler x)) := by
      unfold eventProb
      apply congrArg Probability.avg
      funext x
      by_cases hx : mask x ∧ filler x = target x <;> simp [I, hx]
    rw [hprob]
    unfold Probability.avg count
    rw [lt_div_iff₀ hcard]
  rw [hevent]
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hzpos : 0 < z := lt_trans (by norm_num) hz
  rw [Real.exp_log hzpos]
  have hN : 0 ≤ N := by positivity
  simp only [z, q, N] at *
  field_simp
  nlinarith

/-- The "extend `f|_S` by random values outside `S`" step of the proof of Lemma 32,
made explicit.

The paper only asserts informally that "the value of `g` at points in `𝔽^m − S` is
random" and that "a random function has agreement approximately `1/|𝔽|` with every
degree-`d` polynomial".  Rigorously this is a first-moment / union-bound existence
statement, and it needs both hypotheses below (see erratum 8: the naive
form is false at `d = 0`):

* `hmean` — the field is large enough that the target `γ/2` beats the `≈ 1/|𝔽|`
  agreement of a random value with a fixed degree-`d` polynomial;
* `hunion` — there is enough room to union bound over all
  degree-`≤ d` polynomials against the exact q-ary deviation bound. -/
theorem exists_lowAgreementExtension (S : Finset (Fin m → F)) (f : (Fin m → F) → F)
    {γ : ℝ} (_hγ : 0 < γ)
    (hmean : (4 : ℝ) * (d + 1) ≤ γ * (Fintype.card F : ℝ))
    (hunion : ((degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-(γ / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log (γ * (Fintype.card F : ℝ) / 2) - 1)) < 1) :
    ∃ g : (Fin m → F) → F, (∀ x ∈ S, g x = f x) ∧
      ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d →
        eventProb (fun x : Fin m → F => x ∉ S ∧ g x = MvPolynomial.eval x P)
          ≤ γ / 2 := by
  classical
  let D := degreeLEPolynomialFinset F m d
  let η := Real.exp (-(γ / 2 * (Fintype.card F : ℝ) ^ m) *
    (Real.log (γ * (Fintype.card F : ℝ) / 2) - 1))
  let Bad : {P // P ∈ D} → ((Fin m → F) → F) → Prop := fun P filler =>
    γ / 2 < eventProb (fun x : Fin m → F =>
      x ∉ S ∧ filler x = MvPolynomial.eval x P.1)
  have hscale : 2 < γ * (Fintype.card F : ℝ) := by
    have hd : (1 : ℝ) ≤ d + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
    nlinarith
  have hbad : ∀ P : {P // P ∈ D}, eventProb (Bad P) ≤ η := by
    intro P
    simpa [Bad, η] using maskedRandomFunctionAgreementTail
      (mask := fun x : Fin m → F => x ∉ S)
      (target := fun x => MvPolynomial.eval x P.1) hscale
  have hsum : (∑ P : {P // P ∈ D}, eventProb (Bad P)) < 1 := by
    calc
      (∑ P : {P // P ∈ D}, eventProb (Bad P)) ≤ ∑ _P : {P // P ∈ D}, η := by
        exact Finset.sum_le_sum fun P _ => hbad P
      _ = (D.card : ℝ) * η := by simp
      _ < 1 := by simpa [D, η] using hunion
  obtain ⟨filler, hfiller⟩ :=
    DHK.HadLintest.exists_forall_not_bad_of_sum_eventProb_lt_one Bad hsum
  refine ⟨fun x => if x ∈ S then f x else filler x, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro P hPdeg
    have hPD : P ∈ D := by
      simpa [D, mem_degreeLEPolynomialFinset] using hPdeg
    have hnot := hfiller ⟨P, hPD⟩
    calc
      eventProb (fun x : Fin m → F =>
          x ∉ S ∧ (if x ∈ S then f x else filler x) = MvPolynomial.eval x P) =
          eventProb (fun x : Fin m → F =>
            x ∉ S ∧ filler x = MvPolynomial.eval x P) := by
        apply congrArg eventProb
        funext x
        apply propext
        by_cases hx : x ∈ S <;> simp [hx]
      _ ≤ γ / 2 := not_lt.mp (by simpa [Bad] using hnot)

/-! ## Heavy-list size (Lemma 33's `l`) -/

/-- **The heavy list is short.**  `l ≤ 2/γ` — the list-size bound in
the proof of Lemma 33, from the Reed–Muller list-decoding counting bound
`Codes.reedMuller_listDecoding_card_le_two_div`. -/
theorem heavyList_card_le (f : (Fin m → F) → F) (γ : ℝ)
    (L : Finset (MvPolynomial (Fin m) F)) (hL : IsHeavyList f d γ L)
    (hγ : 0 < γ) (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ γ ^ 2) :
    (L.card : ℝ) ≤ 2 / γ :=
  Codes.reedMuller_listDecoding_card_le_two_div f L
    (fun Q hQ => ((hL Q).1 hQ).1) hγ hβ (fun Q hQ => ((hL Q).1 hQ).2)

/-! ## The shared "outside-list accepting mass" argument -/

/-- Sub-additivity split of an event along a predicate. -/
private theorem eventProb_le_split {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) :
    eventProb E ≤ eventProb (fun ω => A ω ∧ E ω)
      + eventProb (fun ω => ¬ A ω ∧ E ω) := by
  classical
  have h1 : eventProb E ≤ eventProb (fun ω : Ω =>
      ∃ b : Bool, (if b then A ω ∧ E ω else ¬ A ω ∧ E ω)) := by
    refine eventProb_mono (fun ω hE => ?_)
    by_cases hA : A ω
    · exact ⟨true, by simp [hA, hE]⟩
    · exact ⟨false, by simp [hA, hE]⟩
  refine h1.trans ?_
  refine (eventProb_exists_le_sum
    (fun (b : Bool) (ω : Ω) => if b then A ω ∧ E ω else ¬ A ω ∧ E ω)).trans ?_
  rw [Fintype.sum_bool]
  simp

/-- Union bound over a `Finset`-indexed family of events. -/
private theorem eventProb_exists_mem_le_sum {Ω α : Type*} [Fintype Ω]
    (L : Finset α) (E : α → Ω → Prop) :
    eventProb (fun ω : Ω => ∃ P ∈ L, E P ω) ≤ ∑ P ∈ L, eventProb (E P) := by
  classical
  have h1 : eventProb (fun ω : Ω => ∃ P ∈ L, E P ω)
      ≤ eventProb (fun ω : Ω => ∃ P : {x // x ∈ L}, E (P : α) ω) := by
    refine eventProb_mono ?_
    rintro ω ⟨P, hPL, hP⟩
    exact ⟨⟨P, hPL⟩, hP⟩
  refine h1.trans ?_
  refine (eventProb_exists_le_sum (fun (P : {x // x ∈ L}) (ω : Ω) => E (P : α) ω)).trans ?_
  exact le_of_eq (Finset.sum_coe_sort L (fun P : α => eventProb (E P)))

/-- **Markov's inequality** over a uniform finite sample space. -/
private theorem eventProb_ge_le_avg_div {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) {c : ℝ} (hc : 0 < c) :
    eventProb (fun ω => c ≤ Z ω) ≤ Probability.avg Z / c := by
  classical
  have hpoint : ∀ ω : Ω, Agreement.propIndicator (c ≤ Z ω) ≤ Z ω / c := by
    intro ω
    by_cases h : c ≤ Z ω
    · simp only [Agreement.propIndicator, h, ite_true]
      rw [le_div_iff₀ hc]
      simpa using h
    · simp only [Agreement.propIndicator, h, ite_false]
      exact div_nonneg (hZ ω) hc.le
  have h1 : Probability.avg (fun ω : Ω => Agreement.propIndicator (c ≤ Z ω))
      ≤ Probability.avg (fun ω : Ω => Z ω / c) := Probability.avg_le_avg' hpoint
  have h2 : Probability.avg (fun ω : Ω => Z ω / c) = Probability.avg Z / c := by
    unfold Probability.avg
    rw [← Finset.sum_div]
    ring
  have h3 : Probability.avg (fun ω : Ω => Agreement.propIndicator (c ≤ Z ω))
      = eventProb (fun ω => c ≤ Z ω) := rfl
  rw [← h3, ← h2]
  exact h1

/-- **The common core of Lemma 32 and Theorem 11.**

The proof of Lemma 32 and Appendix C ("Theorem 11 is obtained from Lemma 33
by mimicking the proof of Lemma 32 from Theorem 31") run *the same* argument, with
the "boost" input being Theorem 31 in one case and Lemma 33 in the other.  This
lemma isolates it: if every function that passes the test with probability `≥ δ`
has a degree-`≤ d` polynomial of agreement `≥ θ`, and `θ ≥ 3γ/2` where `γ` is the
heavy-list threshold, then the outside-list accepting mass is at most `δ`. -/
theorem outsideListAccepts_le_of_boost
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (L : Finset (MvPolynomial (Fin m) F)) {δ γ θ : ℝ}
    (hγ : 0 < γ)
    (hmean : (4 : ℝ) * (d + 1) ≤ γ * (Fintype.card F : ℝ))
    (hunion : ((degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (-(γ / 2 * (Fintype.card F : ℝ) ^ m) *
          (Real.log (γ * (Fintype.card F : ℝ) / 2) - 1)) < 1)
    (hL : IsHeavyList f d γ L)
    (hθ : 3 * γ / 2 ≤ θ)
    (hboost : ∀ g : (Fin m → F) → F, δ ≤ ldtAcceptProb g fp →
      ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧ θ ≤ agreementFraction g P) :
    eventProb (outsideListAccepts f fp L) ≤ δ := by
  classical
  by_contra hcon
  push Not at hcon
  set S : Finset (Fin m → F) :=
    Finset.univ.filter (fun x => ∀ P ∈ L, f x ≠ MvPolynomial.eval x P) with hSdef
  obtain ⟨g, hgS, hgout⟩ :=
    exists_lowAgreementExtension (d := d) S f hγ hmean hunion
  -- `g` still passes the test with probability `> δ`.
  have hpass : δ ≤ ldtAcceptProb g fp := by
    refine le_of_lt (lt_of_lt_of_le hcon ?_)
    refine eventProb_mono ?_
    rintro ⟨℘, t⟩ ⟨hbad, hacc⟩
    have hxS : ℘.pointAt t ∈ S := by
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbad
    show MvPolynomial.eval t (fp ℘) = g (℘.pointAt t)
    rw [hgS _ hxS]
    exact hacc
  obtain ⟨P, hPdeg, hPag⟩ := hboost g hpass
  -- The agreement of `g` with `P` splits into an inside-`S` and an outside-`S` part.
  have hsplit :
      agreementFraction g P
        ≤ eventProb (fun x : Fin m → F => x ∈ S ∧ g x = MvPolynomial.eval x P)
          + eventProb (fun x : Fin m → F => x ∉ S ∧ g x = MvPolynomial.eval x P) :=
    eventProb_le_split (fun x => x ∈ S) _
  have hout := hgout P hPdeg
  have hin : γ ≤ eventProb (fun x : Fin m → F => x ∈ S ∧ g x = MvPolynomial.eval x P) := by
    linarith
  -- But every point of `S` disagrees with every heavy polynomial, and `P` is heavy.
  have hfP : γ ≤ agreementFraction f P := by
    refine hin.trans (eventProb_mono ?_)
    rintro x ⟨hxS, hgx⟩
    rw [← hgS x hxS] at *
    exact hgx
  have hPL : P ∈ L := (hL P).2 ⟨hPdeg, hfP⟩
  have hzero : eventProb (fun x : Fin m → F => x ∈ S ∧ g x = MvPolynomial.eval x P)
      ≤ eventProb (fun _ : Fin m → F => False) := by
    refine eventProb_mono ?_
    rintro x ⟨hxS, hgx⟩
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    exact hxS P hPL (by rw [← hgS x (by simpa [hSdef] using hxS)]; exact hgx)
  rw [eventProb_false] at hzero
  linarith

/-! ## Lemma 32 -/

/-- **Lemma 32**.  Derived from Theorem 31 by the random
extension of `f|_S`.

The two field-size side conditions `hmean`/`hunion` are the explicit form of the
paper's implicit "the value of `g` outside `S` is random" step (erratum 8). -/
theorem lemma32 :
    ∃ c₀ c₁ c₂ c₃ : ℕ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ ^ c₂ / (2 * c₃)) * (Fintype.card K : ℝ) →
        ((degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ ^ c₂ / (2 * c₃)) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ ^ c₂ / (2 * c₃)) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PlanesOracleDegreeLE fp d →
          IsHeavyList f d (δ ^ c₂ / (2 * c₃)) L →
          eventProb (outsideListAccepts f fp L) ≤ δ := by
  obtain ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃, hRS⟩ := exists_razSafra_planePointTest.{u}
  refine ⟨c₀, c₁, c₂, c₃, hc₀, hc₁, hc₂, hc₃, ?_⟩
  intro K _ _ _ m d δ hδ hfield hmean hunion f fp L hfpdeg hL
  have hc₃R : (0 : ℝ) < c₃ := by exact_mod_cast hc₃
  have hγ : 0 < δ ^ c₂ / (2 * (c₃ : ℝ)) :=
    div_pos (pow_pos hδ _) (by linarith)
  refine outsideListAccepts_le_of_boost (d := d) (θ := δ ^ c₂ / (c₃ : ℝ))
    f fp L hγ hmean hunion hL ?_ ?_
  · -- `θ = δ^{c₂}/c₃ = 2γ ≥ 3γ/2`
    have h2 : δ ^ c₂ / (2 * (c₃ : ℝ)) * 2 = δ ^ c₂ / (c₃ : ℝ) := by
      field_simp
    nlinarith [hγ]
  · intro g hg
    exact hRS K m d δ hδ hfield g fp hfpdeg hg

/-! ## Lemma 33 -/

section Lemma33

variable (f : (Fin m → F) → F) (fp : PlanesOracle F m)

omit [DecidableEq F] in
/-- The success probability of a plane is the agreement of the oracle's own
polynomial `f_planes(℘)` with `f` along `℘`. -/
theorem planeSuccessProb_eq_planeAgreement (℘ : HSPlane F m) :
    planeSuccessProb f fp ℘ = planeAgreement f ℘ (fp ℘) := by
  unfold planeSuccessProb planeAgreement
  exact eventProb_equiv (Equiv.refl _) _ _
    (fun t => ⟨fun hh => hh.symm, fun hh => hh.symm⟩)

/-- The event `E(℘)` of the proof of Lemma 33, in the form given by
display (3): the oracle's own polynomial `f_planes(℘)` — which has degree `≤ d` —
agrees with `f` on at least a `7δ/8` fraction of the plane `℘`. -/
def goodPlane (δ : ℝ) (℘ : HSPlane F m) : Prop :=
  7 * δ / 8 ≤ planeSuccessProb f fp ℘

/-- Case (i) of the proof of Lemma 33: `g_℘` is not the restriction of any heavy
polynomial. -/
def goodPlaneCaseI (δ : ℝ) (L : Finset (MvPolynomial (Fin m) F))
    (℘ : HSPlane F m) : Prop :=
  goodPlane f fp δ ℘ ∧ ∀ P ∈ L, fp ℘ ≠ ℘.restrict P

/-- Case (ii) of the proof of Lemma 33: `g_℘` *is* the restriction of a heavy
polynomial. -/
def goodPlaneCaseII (δ : ℝ) (L : Finset (MvPolynomial (Fin m) F))
    (℘ : HSPlane F m) : Prop :=
  goodPlane f fp δ ℘ ∧ ∃ P ∈ L, fp ℘ = ℘.restrict P

/-- Proof of Lemma 33: `E(℘)` splits into the two cases. -/
theorem goodPlane_imp_caseI_or_caseII (δ : ℝ) (L : Finset (MvPolynomial (Fin m) F))
    (℘ : HSPlane F m) (h : goodPlane f fp δ ℘) :
    goodPlaneCaseI f fp δ L ℘ ∨ goodPlaneCaseII f fp δ L ℘ := by
  classical
  by_cases hmem : ∃ P ∈ L, fp ℘ = ℘.restrict P
  · exact Or.inr ⟨h, hmem⟩
  · push Not at hmem
    exact Or.inl ⟨h, hmem⟩

/-- Proof of Lemma 33 (erratum 5: the paper writes "Case (i)" twice, and the
relation is `≤`, not `=`). -/
theorem eventProb_goodPlane_le_cases (δ : ℝ) (L : Finset (MvPolynomial (Fin m) F)) :
    eventProb (goodPlane f fp δ)
      ≤ eventProb (goodPlaneCaseI f fp δ L) + eventProb (goodPlaneCaseII f fp δ L) := by
  classical
  have hsplit := eventProb_le_split
    (fun ℘ : HSPlane F m => goodPlaneCaseI f fp δ L ℘) (goodPlane f fp δ)
  have h1 : eventProb (fun ℘ : HSPlane F m =>
      goodPlaneCaseI f fp δ L ℘ ∧ goodPlane f fp δ ℘)
      ≤ eventProb (goodPlaneCaseI f fp δ L) := eventProb_mono (fun _ h => h.1)
  have h2 : eventProb (fun ℘ : HSPlane F m =>
      ¬ goodPlaneCaseI f fp δ L ℘ ∧ goodPlane f fp δ ℘)
      ≤ eventProb (goodPlaneCaseII f fp δ L) := by
    refine eventProb_mono ?_
    rintro ℘ ⟨hnot, hgood⟩
    rcases goodPlane_imp_caseI_or_caseII f fp δ L ℘ hgood with hI | hII
    · exact absurd hI hnot
    · exact hII
  linarith

omit [DecidableEq F] in
/-- **Lemma 33, display (3).**  If the test succeeds with probability at
least `δ`, then at least a `δ/8` fraction of planes are good.  This is
`Probability.eventProb_threshold_ge_avg_sub_threshold` applied to the plane success
probability, using the Fubini identity `avg_planeSuccessProb_eq_ldtAcceptProb`. -/
theorem eventProb_goodPlane_ge (δ : ℝ) (hδ : 0 ≤ δ)
    (hacc : δ ≤ ldtAcceptProb f fp) :
    δ / 8 ≤ eventProb (goodPlane f fp δ) := by
  have hle : δ - 7 * δ / 8 ≤
      eventProb (fun ℘ : HSPlane F m => 7 * δ / 8 ≤ planeSuccessProb f fp ℘) := by
    refine eventProb_threshold_ge_avg_sub_threshold
      (f := planeSuccessProb f fp) (ε := δ) (a := 7 * δ / 8) (by linarith) ?_
      (fun ℘ => eventProb_le_one _)
    rw [avg_planeSuccessProb_eq_ldtAcceptProb]
    exact hacc
  have : eventProb (fun ℘ : HSPlane F m => 7 * δ / 8 ≤ planeSuccessProb f fp ℘)
      = eventProb (goodPlane f fp δ) := rfl
  linarith [this ▸ hle]

/-! ### Case (ii) -/

omit [DecidableEq F] in
/-- **Union bound for Case (ii)** (erratum 3: the paper's display leaves `i`
unquantified on the right; the correct form is the sum over the list). -/
theorem eventProb_caseII_le_sum (δ : ℝ) (L : Finset (MvPolynomial (Fin m) F)) :
    eventProb (goodPlaneCaseII f fp δ L)
      ≤ ∑ P ∈ L, eventProb (fun ℘ : HSPlane F m =>
          7 * δ / 8 ≤ planeAgreement f ℘ (℘.restrict P)) := by
  classical
  refine le_trans (eventProb_mono ?_)
    (eventProb_exists_mem_le_sum L (fun (P : MvPolynomial (Fin m) F) (℘ : HSPlane F m) =>
      7 * δ / 8 ≤ planeAgreement f ℘ (℘.restrict P)))
  rintro ℘ ⟨hgood, P, hPL, hEq⟩
  refine ⟨P, hPL, ?_⟩
  rw [← hEq, ← planeSuccessProb_eq_planeAgreement]
  exact hgood

omit [DecidableEq F] in
/-- **Proof of Lemma 33: `E_℘[γ_i] = ρ_i`.**  The expected agreement of `P|_℘`
with `f` over a random plane is the global agreement of `P` with `f`.  This is
finite Fubini plus point-uniformity of the plane sampler (`eventProb_pointAt`);
it is the mean input to the Chebyshev step below. -/
theorem avg_planeAgreement_eq_agreementFraction (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun ℘ : HSPlane F m => planeAgreement f ℘ (℘.restrict P))
      = agreementFraction f P := by
  classical
  have h1 : Probability.avg (fun ℘ : HSPlane F m => planeAgreement f ℘ (℘.restrict P))
      = eventProb (fun p : HSPlane F m × (Fin 2 → F) =>
          f (p.1.pointAt p.2) = MvPolynomial.eval (p.1.pointAt p.2) P) := by
    rw [eventProb_prod_eq_avg_right]
    refine Probability.avg_eq_of_const (fun ℘ => ?_)
    unfold planeAgreement
    exact eventProb_equiv (Equiv.refl _) _ _ (fun t => by simp)
  rw [h1, eventProb_prod_eq_avg_left]
  have h2 : ∀ t : Fin 2 → F,
      eventProb (fun ℘ : HSPlane F m =>
          f (℘.pointAt t) = MvPolynomial.eval (℘.pointAt t) P)
        = agreementFraction f P :=
    fun t => eventProb_pointAt t (fun x => f x = MvPolynomial.eval x P)
  rw [Probability.avg_eq_of_const h2]
  simp [Probability.avg, Finset.card_univ]

/-- The variance of a finite empirical event density under pairwise-independent samples is at
most its global density divided by the number of sample coordinates.  The exact second moment
used in the proof is `μ² + (μ - μ²) / |T|`: off-diagonal pairs contribute `μ²`, while the
diagonal contributes `μ`. -/
theorem avg_eventProb_centered_sq_le_of_pairwiseIndependent
    {Ω T : Type*} [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T]
    [DecidableEq T] (A : Ω → T → Prop) (μ : ℝ)
    (hmarg : ∀ t : T, eventProb (fun ω : Ω => A ω t) = μ)
    (hpair : ∀ t₁ t₂ : T, t₁ ≠ t₂ →
      eventProb (fun ω : Ω => A ω t₁ ∧ A ω t₂) = μ ^ 2) :
    Probability.avg (fun ω : Ω => (eventProb (A ω) - μ) ^ 2)
      ≤ μ / (Fintype.card T : ℝ) := by
  classical
  let density : Ω → ℝ := fun ω => eventProb (A ω)
  have hmean : Probability.avg density = μ := by
    calc
      Probability.avg density = eventProb (fun p : Ω × T => A p.1 p.2) := by
        rw [eventProb_prod_eq_avg_right]
      _ = Probability.avg (fun t : T => eventProb (fun ω : Ω => A ω t)) := by
        rw [eventProb_prod_eq_avg_left]
      _ = μ := by
        rw [Probability.avg_eq_of_const hmarg, Probability.avg_const]
  have hsecond :
      Probability.avg (fun ω : Ω => density ω ^ 2) =
        μ ^ 2 + (μ - μ ^ 2) / (Fintype.card T : ℝ) := by
    calc
      Probability.avg (fun ω : Ω => density ω ^ 2) =
          Probability.avg (fun ω : Ω =>
            eventProb (fun p : T × T => A ω p.1 ∧ A ω p.2)) := by
        apply congrArg Probability.avg
        funext ω
        exact (PCP.MRLowDegree.eventProb_prod_same_event_and_eq_sq (A ω)).symm
      _ = eventProb (fun p : Ω × (T × T) =>
            A p.1 p.2.1 ∧ A p.1 p.2.2) := by
        rw [eventProb_prod_eq_avg_right]
      _ = Probability.avg (fun p : T × T =>
            eventProb (fun ω : Ω => A ω p.1 ∧ A ω p.2)) := by
        rw [eventProb_prod_eq_avg_left]
      _ = Probability.avg (fun p : T × T => if p.1 = p.2 then μ else μ ^ 2) := by
        apply congrArg Probability.avg
        funext p
        by_cases hp : p.1 = p.2
        · rw [hp]
          simp only [ite_true, and_self]
          exact hmarg p.2
        · simp only [hp, ↓reduceIte]
          exact hpair p.1 p.2 hp
      _ = μ ^ 2 + (μ - μ ^ 2) / (Fintype.card T : ℝ) := by
        have hdiag :
            eventProb (fun p : T × T => p.1 = p.2) =
              1 / (Fintype.card T : ℝ) := by
          simpa using PCP.MRLowDegree.eventProb_section8PairDiagonal_eq_inv_card (V := T)
        have hfun :
            (fun p : T × T => if p.1 = p.2 then μ else μ ^ 2) =
              (fun p : T × T =>
                μ ^ 2 + (μ - μ ^ 2) * (if p.1 = p.2 then 1 else 0)) := by
          funext p
          by_cases hp : p.1 = p.2 <;> simp [hp]
        rw [hfun, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
        have hprob :
            Probability.avg (fun p : T × T => if p.1 = p.2 then (1 : ℝ) else 0) =
              eventProb (fun p : T × T => p.1 = p.2) := by
          unfold eventProb
          apply congrArg Probability.avg
          funext p
          by_cases hp : p.1 = p.2 <;> simp [hp]
        rw [hprob, hdiag]
        ring
  have hvariance :
      Probability.avg (fun ω : Ω => (density ω - μ) ^ 2) =
        (μ - μ ^ 2) / (Fintype.card T : ℝ) := by
    rw [show (fun ω : Ω => (density ω - μ) ^ 2) =
        (fun ω : Ω => density ω ^ 2 + (-2 * μ) * density ω + μ ^ 2) by
      funext ω
      ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const, hmean, hsecond]
    ring
  change Probability.avg (fun ω : Ω => (density ω - μ) ^ 2) ≤ _
  rw [hvariance]
  have hcard : (0 : ℝ) < (Fintype.card T : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hμ : 0 ≤ μ := by
    rw [← hmarg (Classical.choice inferInstance)]
    exact eventProb_nonneg _
  rw [div_le_div_iff₀ hcard hcard]
  nlinarith

/-- The centered second moment of the agreement of a fixed polynomial on a random parametrised
plane is at most `ρ / |F|²`, where `ρ` is its global agreement. -/
theorem avg_planeAgreement_centered_sq_le (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun ℘ : HSPlane F m =>
        (planeAgreement f ℘ (℘.restrict P) - agreementFraction f P) ^ 2)
      ≤ agreementFraction f P / (Fintype.card F : ℝ) ^ 2 := by
  let A : HSPlane F m → (Fin 2 → F) → Prop := fun ℘ t =>
    f (℘.pointAt t) = MvPolynomial.eval (℘.pointAt t) P
  have hmarg : ∀ t : Fin 2 → F,
      eventProb (fun ℘ : HSPlane F m => A ℘ t) = agreementFraction f P := by
    intro t
    exact eventProb_pointAt t
      (fun x : Fin m → F => f x = MvPolynomial.eval x P)
  have hpair : ∀ t₁ t₂ : Fin 2 → F, t₁ ≠ t₂ →
      eventProb (fun ℘ : HSPlane F m => A ℘ t₁ ∧ A ℘ t₂) =
        agreementFraction f P ^ 2 := by
    intro t₁ t₂ ht
    rw [planeSampler_pairwiseIndependent t₁ t₂ ht
      (fun x : Fin m → F => f x = MvPolynomial.eval x P)
      (fun x : Fin m → F => f x = MvPolynomial.eval x P)]
    unfold agreementFraction
    ring
  have hvar := avg_eventProb_centered_sq_le_of_pairwiseIndependent
    A (agreementFraction f P) hmarg hpair
  have hdensity : ∀ ℘ : HSPlane F m,
      eventProb (A ℘) = planeAgreement f ℘ (℘.restrict P) := by
    intro ℘
    unfold A planeAgreement
    apply congrArg eventProb
    funext t
    exact propext (by rw [HSPlane.eval_restrict])
  simp_rw [hdensity] at hvar
  simpa using hvar

/-- **Proof of Lemma 33: the Chebyshev step.**  For a fixed degree-`≤ d`
polynomial `P` of agreement `ρ`, the plane-agreement random variable
`γ_P(℘) = planeAgreement f ℘ (P|_℘)` has `E_℘[γ_P] = ρ` (by
`eventProb_pointAt`) and, by pairwise independence of the plane sampler
(`planeSampler_pairwiseIndependent`), variance at most `ρ/|𝔽|²`; Chebyshev then
gives the displayed tail bound. -/
theorem eventProb_planeAgreement_tail (P : MvPolynomial (Fin m) F) (δ : ℝ)
    (hδ : 0 < δ) :
    eventProb (fun ℘ : HSPlane F m =>
        agreementFraction f P + δ / 8 ≤ planeAgreement f ℘ (℘.restrict P))
      ≤ 64 * agreementFraction f P / (δ ^ 2 * (Fintype.card F : ℝ) ^ 2) := by
  have hvar := avg_planeAgreement_centered_sq_le f P
  have hdev := PCP.eventProb_abs_deviation_le_of_avg_sq_le
    (Z := fun ℘ : HSPlane F m =>
      planeAgreement f ℘ (℘.restrict P) - agreementFraction f P)
    (ε := δ / 8)
    (κ := agreementFraction f P / (Fintype.card F : ℝ) ^ 2)
    (by linarith) hvar
  have hmono :
      eventProb (fun ℘ : HSPlane F m =>
          agreementFraction f P + δ / 8 ≤ planeAgreement f ℘ (℘.restrict P)) ≤
        eventProb (fun ℘ : HSPlane F m =>
          δ / 8 ≤ |planeAgreement f ℘ (℘.restrict P) - agreementFraction f P|) := by
    apply eventProb_mono
    intro ℘ h℘
    have hdiff :
        δ / 8 ≤ planeAgreement f ℘ (℘.restrict P) - agreementFraction f P := by
      linarith
    exact hdiff.trans (le_abs_self _)
  refine hmono.trans (hdev.trans_eq ?_)
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  field_simp [ne_of_gt hδ, ne_of_gt hq]
  ring

/-- Arithmetic step for the Case (ii) sum. -/
private theorem cheb_arith {ρ δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hρ : ρ < 3 * δ / 4) :
    64 * ρ / (δ ^ 2 * q ^ 2) ≤ 48 / (δ * q ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hq 2, hδ, hρ, mul_pos hδ (pow_pos hq 2)]

/-- **Proof of Lemma 33: the Case (ii) bound.**  Under the contradiction
hypothesis `ρ_i < 3δ/4` for every heavy polynomial, Case (ii) is rare. -/
theorem eventProb_caseII_le (δ : ℝ) (hδ : 0 < δ)
    (L : Finset (MvPolynomial (Fin m) F))
    (hρ : ∀ P ∈ L, agreementFraction f P < 3 * δ / 4) :
    eventProb (goodPlaneCaseII f fp δ L)
      ≤ (L.card : ℝ) * 48 / (δ * (Fintype.card F : ℝ) ^ 2) := by
  classical
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (eventProb_caseII_le_sum f fp δ L).trans ?_
  have hterm : ∀ P ∈ L, eventProb (fun ℘ : HSPlane F m =>
      7 * δ / 8 ≤ planeAgreement f ℘ (℘.restrict P))
      ≤ 48 / (δ * (Fintype.card F : ℝ) ^ 2) := by
    intro P hP
    have h1 : eventProb (fun ℘ : HSPlane F m =>
        7 * δ / 8 ≤ planeAgreement f ℘ (℘.restrict P))
        ≤ eventProb (fun ℘ : HSPlane F m =>
          agreementFraction f P + δ / 8 ≤ planeAgreement f ℘ (℘.restrict P)) := by
      refine eventProb_mono (fun ℘ h => ?_)
      have hlt := hρ P hP
      linarith
    exact (h1.trans (eventProb_planeAgreement_tail f P δ hδ)).trans
      (cheb_arith hδ hq (hρ P hP))
  calc (∑ P ∈ L, eventProb (fun ℘ : HSPlane F m =>
          7 * δ / 8 ≤ planeAgreement f ℘ (℘.restrict P)))
      ≤ ∑ _P ∈ L, 48 / (δ * (Fintype.card F : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (L.card : ℝ) * 48 / (δ * (Fintype.card F : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Case (i) -/

/-- **Proof of Lemma 33: the geometric half of the Case (i) bound.**  On a
plane where the oracle polynomial is not the restriction of any heavy polynomial,
the accepting parameters at which `f` *also* agrees with some `P|_℘` are rare:
each `P|_℘` is a degree-`≤ d` bivariate polynomial distinct from `f_planes(℘)`, so
they agree on at most a `d/|𝔽|` fraction of the plane
(`PCP.agreement_eventProb_le_of_ne`).  Hence at least
`(success probability of ℘) − l·d/|𝔽|` of the plane is outside-list accepting. -/
theorem eventProb_outsideList_on_plane_ge (dd : ℕ)
    (L : Finset (MvPolynomial (Fin m) F)) (hLdeg : ∀ P ∈ L, P.totalDegree ≤ dd)
    (hfpdeg : PlanesOracleDegreeLE fp dd) (℘ : HSPlane F m)
    (hne : ∀ P ∈ L, fp ℘ ≠ ℘.restrict P) :
    planeSuccessProb f fp ℘ - (L.card : ℝ) * dd / (Fintype.card F : ℝ)
      ≤ eventProb (fun t : Fin 2 → F => outsideListAccepts f fp L (℘, t)) := by
  classical
  set A : (Fin 2 → F) → Prop :=
    fun t => ∀ P ∈ L, f (℘.pointAt t) ≠ MvPolynomial.eval (℘.pointAt t) P with hAdef
  set E : (Fin 2 → F) → Prop :=
    fun t => MvPolynomial.eval t (fp ℘) = f (℘.pointAt t) with hEdef
  have hsplit : eventProb E
      ≤ eventProb (fun t => A t ∧ E t) + eventProb (fun t => ¬ A t ∧ E t) :=
    eventProb_le_split A E
  -- the "outside the list" part is exactly the outside-list accepting event
  have hgood : eventProb (fun t => A t ∧ E t)
      ≤ eventProb (fun t : Fin 2 → F => outsideListAccepts f fp L (℘, t)) :=
    eventProb_mono (fun _ h => h)
  -- the "agrees with some heavy polynomial" part is a Schwartz–Zippel union bound
  have hbad : eventProb (fun t => ¬ A t ∧ E t)
      ≤ (L.card : ℝ) * dd / (Fintype.card F : ℝ) := by
    have h1 : eventProb (fun t => ¬ A t ∧ E t)
        ≤ eventProb (fun t : Fin 2 → F => ∃ P ∈ L,
            MvPolynomial.eval t (℘.restrict P) = MvPolynomial.eval t (fp ℘)) := by
      refine eventProb_mono ?_
      rintro t ⟨hnA, hEt⟩
      simp only [hAdef, not_forall, not_not] at hnA
      obtain ⟨P, hPL, hPeq⟩ := hnA
      refine ⟨P, hPL, ?_⟩
      rw [HSPlane.eval_restrict, ← hPeq, ← hEt]
    refine h1.trans ?_
    refine (eventProb_exists_mem_le_sum L
      (fun (P : MvPolynomial (Fin m) F) (t : Fin 2 → F) =>
        MvPolynomial.eval t (℘.restrict P) = MvPolynomial.eval t (fp ℘))).trans ?_
    have hterm : ∀ P ∈ L, eventProb (fun t : Fin 2 → F =>
        MvPolynomial.eval t (℘.restrict P) = MvPolynomial.eval t (fp ℘))
        ≤ (dd : ℝ) / (Fintype.card F : ℝ) := by
      intro P hP
      exact PCP.agreement_eventProb_le_of_ne (fp ℘) (℘.restrict P) (hfpdeg ℘)
        ((℘.totalDegree_restrict_le P).trans (hLdeg P hP)) (Ne.symm (hne P hP))
    calc (∑ P ∈ L, eventProb (fun t : Fin 2 → F =>
            MvPolynomial.eval t (℘.restrict P) = MvPolynomial.eval t (fp ℘)))
        ≤ ∑ _P ∈ L, (dd : ℝ) / (Fintype.card F : ℝ) := Finset.sum_le_sum hterm
      _ = (L.card : ℝ) * dd / (Fintype.card F : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hsucc : planeSuccessProb f fp ℘ = eventProb E := rfl
  rw [hsucc]
  linarith

/-- **Proof of Lemma 33: the Case (i) bound.**  Markov against the Lemma 32
bound `η` on the outside-list accepting mass. -/
theorem eventProb_caseI_le (dd : ℕ) (δ η : ℝ)
    (L : Finset (MvPolynomial (Fin m) F)) (hLdeg : ∀ P ∈ L, P.totalDegree ≤ dd)
    (hfpdeg : PlanesOracleDegreeLE fp dd)
    (hpos : 0 < 7 * δ / 8 - (L.card : ℝ) * dd / (Fintype.card F : ℝ))
    (hL32 : eventProb (outsideListAccepts f fp L) ≤ η) :
    eventProb (goodPlaneCaseI f fp δ L)
      ≤ η / (7 * δ / 8 - (L.card : ℝ) * dd / (Fintype.card F : ℝ)) := by
  classical
  set ζ : ℝ := 7 * δ / 8 - (L.card : ℝ) * dd / (Fintype.card F : ℝ) with hζdef
  set Z : HSPlane F m → ℝ :=
    fun ℘ => eventProb (fun t : Fin 2 → F => outsideListAccepts f fp L (℘, t)) with hZdef
  have hmono : eventProb (goodPlaneCaseI f fp δ L)
      ≤ eventProb (fun ℘ : HSPlane F m => ζ ≤ Z ℘) := by
    refine eventProb_mono ?_
    rintro ℘ ⟨hgood, hne⟩
    have hgeo := eventProb_outsideList_on_plane_ge f fp dd L hLdeg hfpdeg ℘ hne
    have hg : 7 * δ / 8 ≤ planeSuccessProb f fp ℘ := hgood
    simp only [hζdef, hZdef]
    linarith
  refine hmono.trans ?_
  refine (eventProb_ge_le_avg_div Z (fun _ => eventProb_nonneg _) hpos).trans ?_
  have havg : Probability.avg Z = eventProb (outsideListAccepts f fp L) :=
    (eventProb_prod_eq_avg_right (outsideListAccepts f fp L)).symm
  rw [havg]
  exact div_le_div_of_nonneg_right hL32 (le_of_lt hpos)

/-! ### Assembling the contradiction (the proof of Lemma 33) -/

/-- **The core of Lemma 33**, with the paper's three field-size conditions
(end of the proof of Lemma 33) supplied as explicit numeric hypotheses instead of being
derived from `|𝔽| ≥ c·d·(m/δ)^{c'}`.

Given display (3), the Lemma 32 bound `δ²/20` on the outside-list accepting mass,
and the two case bounds each below `δ/16`, some heavy polynomial has agreement at
least `3δ/4`. -/
theorem lemma33_core (dd : ℕ) (δ γ : ℝ) (hδ : 0 < δ)
    (L : Finset (MvPolynomial (Fin m) F))
    (hL : IsHeavyList f dd γ L)
    (hfpdeg : PlanesOracleDegreeLE fp dd)
    (hacc : δ ≤ ldtAcceptProb f fp)
    (hpos : 0 < 7 * δ / 8 - (L.card : ℝ) * dd / (Fintype.card F : ℝ))
    (h32 : eventProb (outsideListAccepts f fp L) ≤ δ ^ 2 / 20)
    (hI : (δ ^ 2 / 20) / (7 * δ / 8 - (L.card : ℝ) * dd / (Fintype.card F : ℝ))
        < δ / 16)
    (hII : (L.card : ℝ) * 48 / (δ * (Fintype.card F : ℝ) ^ 2) < δ / 16) :
    ∃ P ∈ L, 3 * δ / 4 ≤ agreementFraction f P := by
  classical
  by_contra hcon
  push Not at hcon
  have hcI := eventProb_caseI_le f fp dd δ (δ ^ 2 / 20) L
    (fun P hP => ((hL P).1 hP).1) hfpdeg hpos h32
  have hcII := eventProb_caseII_le f fp δ hδ L hcon
  have hsum := eventProb_goodPlane_le_cases f fp δ L
  have hgood := eventProb_goodPlane_ge f fp δ (le_of_lt hδ) hacc
  linarith

end Lemma33

/-- The single Appendix C field-size hypothesis supplies the three scales used in Lemma 33:
the Raz--Safra field bound, the linear list-collision bound, and the quadratic Case-(ii) bound.
The constants are chosen after the four constants from `lemma32`. -/
theorem lemma33_fieldScales
    (c₀ c₁ s t : ℕ) (ht : 0 < t) :
    let A : ℕ := 2 * t * 20 ^ s
    let C : ℕ := c₀ * 20 ^ c₁ + 64 * A + 36 * A ^ 2 + 1
    let p : ℕ := 2 * c₁ + 4 * s + 2
    ∀ (m d : ℕ) (δ q : ℝ), 0 < m → 0 < d → 0 < δ → δ ≤ 1 →
      (C : ℝ) * d * ((m : ℝ) / δ) ^ p ≤ q →
      let γ := (δ ^ 2 / 20) ^ s / (2 * (t : ℝ))
      (c₀ : ℝ) * d * ((20 : ℝ) * m / δ ^ 2) ^ c₁ ≤ q ∧
      64 * d / δ ≤ γ * q ∧ 36 * d ≤ γ ^ 2 * q := by
  dsimp only
  intro m d δ q hm hd hδ hδ1 hfield
  let A : ℕ := 2 * t * 20 ^ s
  let C : ℕ := c₀ * 20 ^ c₁ + 64 * A + 36 * A ^ 2 + 1
  let p : ℕ := 2 * c₁ + 4 * s + 2
  let x : ℝ := m / δ
  let γ : ℝ := (δ ^ 2 / 20) ^ s / (2 * (t : ℝ))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hδ]
    nlinarith
  have hinv : 1 / δ ≤ x := by
    dsimp only [x]
    apply div_le_div_of_nonneg_right hm1 hδ.le
  have hγ : 0 < γ := by
    simp only [γ]
    positivity
  have hgammaA : γ * (A : ℝ) = δ ^ (2 * s) := by
    simp only [γ, A]
    norm_num [Nat.cast_mul, Nat.cast_pow]
    rw [div_pow]
    field_simp
    rw [← pow_mul]
  have hcoefRS : (c₀ : ℝ) * 20 ^ c₁ ≤ C := by
    norm_cast
    simp only [C]
    omega
  have hcoefMean : (64 : ℝ) * A ≤ C := by
    norm_cast
    simp only [C]
    omega
  have hcoefLarge : (36 : ℝ) * A ^ 2 ≤ C := by
    norm_cast
    simp only [C]
    omega
  have hfieldRS : (c₀ : ℝ) * 20 ^ c₁ * d * x ^ p ≤ q := by
    apply le_trans ?_ hfield
    simp only [p, x] at hfield ⊢
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoefRS (by positivity)) (by positivity)
  have hfieldMean : (64 : ℝ) * A * d * x ^ p ≤ q := by
    apply le_trans ?_ hfield
    simp only [p, x] at hfield ⊢
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoefMean (by positivity)) (by positivity)
  have hfieldLarge : (36 : ℝ) * A ^ 2 * d * x ^ p ≤ q := by
    apply le_trans ?_ hfield
    simp only [p, x] at hfield ⊢
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoefLarge (by positivity)) (by positivity)
  have hRS : (c₀ : ℝ) * d * ((20 : ℝ) * m / δ ^ 2) ^ c₁ ≤ q := by
    apply le_trans ?_ hfieldRS
    have hxinv : (1 / δ) ^ c₁ ≤ x ^ c₁ :=
      pow_le_pow_left₀ (by positivity) hinv c₁
    have hxp : x ^ (2 * c₁) ≤ x ^ p := by
      exact pow_le_pow_right₀ hx (by omega)
    have hid : (20 : ℝ) * m / δ ^ 2 = 20 * x * (1 / δ) := by
      rw [show x = (m : ℝ) / δ by rfl]
      field_simp
    rw [hid, mul_pow, mul_pow]
    calc
      (c₀ : ℝ) * d * (20 ^ c₁ * x ^ c₁ * (1 / δ) ^ c₁)
          ≤ (c₀ : ℝ) * d * (20 ^ c₁ * x ^ c₁ * x ^ c₁) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hxinv (by positivity)) (by positivity)
      _ = (c₀ : ℝ) * 20 ^ c₁ * d * x ^ (2 * c₁) := by
            have hxx : x ^ c₁ * x ^ c₁ = x ^ (2 * c₁) := by
              rw [← pow_add]
              congr 1
              omega
            calc
              (c₀ : ℝ) * d * (20 ^ c₁ * x ^ c₁ * x ^ c₁) =
                  (c₀ : ℝ) * d * (20 ^ c₁ * (x ^ c₁ * x ^ c₁)) := by ring
              _ = (c₀ : ℝ) * d * (20 ^ c₁ * x ^ (2 * c₁)) := by rw [hxx]
              _ = (c₀ : ℝ) * 20 ^ c₁ * d * x ^ (2 * c₁) := by ring
      _ ≤ (c₀ : ℝ) * 20 ^ c₁ * d * x ^ p := by
            exact mul_le_mul_of_nonneg_left hxp (by positivity)
  have hstrong : 64 * d / δ ≤ γ * q := by
    have hpowBase : (1 / δ) ^ (2 * s + 1) ≤ x ^ (2 * s + 1) :=
      pow_le_pow_left₀ (by positivity) hinv _
    have hpowExp : x ^ (2 * s + 1) ≤ x ^ p :=
      pow_le_pow_right₀ hx (by omega)
    have hscale : 1 / δ ≤ δ ^ (2 * s) * x ^ p := by
      have hδpow : 0 < δ ^ (2 * s) := pow_pos hδ _
      have hid : δ ^ (2 * s) * (1 / δ) ^ (2 * s + 1) = 1 / δ := by
        rw [pow_succ]
        calc
          δ ^ (2 * s) * ((1 / δ) ^ (2 * s) * (1 / δ)) =
              (δ ^ (2 * s) * (1 / δ) ^ (2 * s)) * (1 / δ) := by ring
          _ = 1 * (1 / δ) := by
            rw [show δ ^ (2 * s) * (1 / δ) ^ (2 * s) = 1 by
              rw [← mul_pow]
              field_simp
              norm_num]
          _ = 1 / δ := one_mul _
      rw [← hid]
      exact mul_le_mul_of_nonneg_left (hpowBase.trans hpowExp) hδpow.le
    calc
      64 * d / δ = 64 * d * (1 / δ) := by ring
      _ ≤ 64 * d * (δ ^ (2 * s) * x ^ p) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = γ * ((64 : ℝ) * A * d * x ^ p) := by
        rw [← hgammaA]
        ring
      _ ≤ γ * q := mul_le_mul_of_nonneg_left hfieldMean hγ.le
  have hlarge : 36 * d ≤ γ ^ 2 * q := by
    have hpowBase : (1 / δ) ^ (4 * s) ≤ x ^ (4 * s) :=
      pow_le_pow_left₀ (by positivity) hinv _
    have hpowExp : x ^ (4 * s) ≤ x ^ p :=
      pow_le_pow_right₀ hx (by omega)
    have hscale : 1 ≤ δ ^ (4 * s) * x ^ p := by
      have hδpow : 0 < δ ^ (4 * s) := pow_pos hδ _
      have hid : δ ^ (4 * s) * (1 / δ) ^ (4 * s) = 1 := by
        rw [← mul_pow]
        field_simp
        norm_num
      rw [← hid]
      exact mul_le_mul_of_nonneg_left (hpowBase.trans hpowExp) hδpow.le
    have hgammaA2 : γ ^ 2 * (A : ℝ) ^ 2 = δ ^ (4 * s) := by
      rw [← mul_pow, hgammaA, ← pow_mul]
      congr 1
      omega
    calc
      (36 : ℝ) * d = 36 * d * 1 := by ring
      _ ≤ 36 * d * (δ ^ (4 * s) * x ^ p) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = γ ^ 2 * ((36 : ℝ) * A ^ 2 * d * x ^ p) := by
        rw [← hgammaA2]
        ring
      _ ≤ γ ^ 2 * q := mul_le_mul_of_nonneg_left hfieldLarge (sq_nonneg γ)
  exact ⟨hRS, hstrong, hlarge⟩

/-- The q-ary deviation exponent cancels a coefficient carrier of size at most `q^B`.
The first scale makes `log (γq/2) - 1` dominate half of `log q`; the second
places the carrier exponent strictly below the remaining deviation exponent. -/
theorem polynomialCarrier_mul_qaryTail_lt_one
    (carrier B m : ℕ) (γ q : ℝ) (hγ : 0 < γ) (hq : 1 < q)
    (hcard : (carrier : ℝ) ≤ q ^ B)
    (hlogScale : 4 * Real.exp 2 ≤ γ ^ 2 * q)
    (hB : (B : ℝ) < γ * q ^ m / 4) :
    (carrier : ℝ) * Real.exp (-(γ / 2 * q ^ m) *
      (Real.log (γ * q / 2) - 1)) < 1 := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hγq : 0 < γ * q := mul_pos hγ hq0
  have hlpos : 0 < 4 * Real.exp 2 * q := by positivity
  have hrpos : 0 < (γ * q) ^ 2 := sq_pos_of_pos hγq
  have hmul : 4 * Real.exp 2 * q ≤ (γ * q) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlogScale hq0.le
    nlinarith
  have hlog : Real.log (4 * Real.exp 2 * q) ≤ Real.log ((γ * q) ^ 2) :=
    Real.strictMonoOn_log.monotoneOn hlpos hrpos hmul
  have hlogdom : Real.log q + 2 ≤ 2 * Real.log (γ * q / 2) := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) (Real.exp_ne_zero 2)) hq0.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_ne_zero 2),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_exp,
      Real.log_pow, Real.log_mul hγ.ne' hq0.ne'] at hlog
    rw [Real.log_div (mul_ne_zero hγ.ne' hq0.ne')
        (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_mul hγ.ne' hq0.ne']
    norm_num at hlog ⊢
    linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hqpow : q ^ B = Real.exp ((B : ℝ) * Real.log q) := by
    calc
      q ^ B = Real.exp (Real.log q) ^ B := by rw [Real.exp_log hq0]
      _ = Real.exp ((B : ℝ) * Real.log q) := (Real.exp_nat_mul _ _).symm
  rw [hqpow] at hcard
  have hexponent :
      (B : ℝ) * Real.log q +
          (-(γ / 2 * q ^ m) * (Real.log (γ * q / 2) - 1)) < 0 := by
    have hB' : (B : ℝ) * Real.log q <
        (γ * q ^ m / 4) * Real.log q :=
      mul_lt_mul_of_pos_right hB hlogq
    have hdom' : Real.log q ≤ 2 * (Real.log (γ * q / 2) - 1) := by
      linarith
    have hfac : 0 < γ * q ^ m / 4 := by positivity
    have hB'' : (B : ℝ) * Real.log q <
        (γ * q ^ m / 2) * (Real.log (γ * q / 2) - 1) := by
      calc
        (B : ℝ) * Real.log q < (γ * q ^ m / 4) * Real.log q := hB'
        _ ≤ (γ * q ^ m / 4) *
            (2 * (Real.log (γ * q / 2) - 1)) :=
          mul_le_mul_of_nonneg_left hdom' hfac.le
        _ = (γ * q ^ m / 2) * (Real.log (γ * q / 2) - 1) := by ring
    nlinarith
  calc
    (carrier : ℝ) * Real.exp (-(γ / 2 * q ^ m) *
        (Real.log (γ * q / 2) - 1))
      ≤ Real.exp ((B : ℝ) * Real.log q) *
          Real.exp (-(γ / 2 * q ^ m) *
            (Real.log (γ * q / 2) - 1)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = Real.exp ((B : ℝ) * Real.log q +
          (-(γ / 2 * q ^ m) *
            (Real.log (γ * q / 2) - 1))) := (Real.exp_add _ _).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexponent
    _ = 1 := Real.exp_zero

/-- The linear field scale and the heavy-list cardinality bound imply all three numeric
hypotheses of `lemma33_core`: positivity of the Case-(i) denominator and the strict
`δ/16` bounds for both cases. -/
theorem lemma33_caseBudgets
    (l d : ℕ) (δ γ q : ℝ) (hd : 0 < d) (hδ : 0 < δ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q)
    (hl : (l : ℝ) ≤ 2 / γ) (hstrong : 64 * d / δ ≤ γ * q) :
    0 < 7 * δ / 8 - (l : ℝ) * d / q ∧
      (δ ^ 2 / 20) / (7 * δ / 8 - (l : ℝ) * d / q) < δ / 16 ∧
      (l : ℝ) * 48 / (δ * q ^ 2) < δ / 16 := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hcollision : (l : ℝ) * d / q ≤ δ / 32 := by
    have hld := mul_le_mul_of_nonneg_right hl hd0
    apply (div_le_iff₀ hq).2
    apply le_trans hld
    rw [show (2 / γ) * d = 2 * d / γ by ring]
    apply (div_le_iff₀ hγ).2
    have hs' : 64 * d ≤ δ * (γ * q) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (div_le_iff₀ hδ).1 hstrong
    nlinarith
  have hpos : 0 < 7 * δ / 8 - (l : ℝ) * d / q := by
    nlinarith
  have hI :
      (δ ^ 2 / 20) / (7 * δ / 8 - (l : ℝ) * d / q) < δ / 16 := by
    apply (div_lt_iff₀ hpos).2
    nlinarith [sq_pos_of_pos hδ]
  have hs64 : 64 ≤ δ * γ * q := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs' : 64 * d ≤ δ * (γ * q) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (div_le_iff₀ hδ).1 hstrong
    nlinarith
  have hδq : 64 ≤ δ * q := by
    have hγδq : γ * (δ * q) ≤ δ * q :=
      mul_le_of_le_one_left (by positivity) hγ1
    nlinarith
  have hprod : 4096 ≤ δ ^ 2 * γ * q ^ 2 := by
    nlinarith [mul_le_mul hs64 hδq (by norm_num : (0 : ℝ) ≤ 64) (by positivity)]
  have hII : (l : ℝ) * 48 / (δ * q ^ 2) < δ / 16 := by
    apply (div_lt_iff₀ (mul_pos hδ (sq_pos_of_pos hq))).2
    have hl48 : (l : ℝ) * 48 ≤ 96 / γ := by
      have h : (l : ℝ) * 48 ≤ (2 / γ) * 48 :=
        mul_le_mul_of_nonneg_right hl (by norm_num)
      calc
        (l : ℝ) * 48 ≤ (2 / γ) * 48 := h
        _ = 96 / γ := by ring
    apply lt_of_le_of_lt hl48
    apply (div_lt_iff₀ hγ).2
    nlinarith
  exact ⟨hpos, hI, hII⟩

/-- **Lemma 33**.  The `3δ/4`-agreement form of Theorem 31.

All the mathematical content is in the named lemmas above; what remains is the
constant chasing.  Display (3) is `eventProb_goodPlane_ge`; the case split is
`eventProb_goodPlane_le_cases`; Case (i) is `eventProb_caseI_le` fed with
`lemma32` at `δ²/20`; Case (ii) is `eventProb_caseII_le` (modulo the Chebyshev
step `eventProb_planeAgreement_tail`); and the contradiction is `lemma33_core`. -/
theorem lemma33 :
    ∃ c c' : ℕ, 0 < c ∧ 0 < c' ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 →
        0 < d →
        (c : ℝ) * d * ((m : ℝ) / δ) ^ c' ≤ (Fintype.card K : ℝ) →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m),
          PlanesOracleDegreeLE fp d →
          δ ≤ ldtAcceptProb f fp →
          ∃ P : MvPolynomial (Fin m) K,
            P.totalDegree ≤ d ∧ 3 * δ / 4 ≤ agreementFraction f P := by
  obtain ⟨c₀, c₁, s, t, hc₀, hc₁, hs, ht, h32bound⟩ := lemma32.{u}
  let A : ℕ := 2 * t * 20 ^ s
  let C : ℕ := c₀ * 20 ^ c₁ + 64 * A + 36 * A ^ 2 + 1
  let p : ℕ := 2 * c₁ + 4 * s + 2
  refine ⟨C, p, by simp [C], by omega, ?_⟩
  intro K _ _ _ m d δ hδ hδ1 hd hfield f fp hfpdeg hacc
  by_cases hm : m = 0
  · subst m
    let z : Fin 0 → K := fun i => Fin.elim0 i
    refine ⟨MvPolynomial.C (f z), by simp, ?_⟩
    have hagree : agreementFraction f (MvPolynomial.C (f z)) = 1 := by
      unfold agreementFraction
      have hevent :
          (fun x : Fin 0 → K =>
            f x = MvPolynomial.eval x (MvPolynomial.C (f z))) =
            fun _ => True := by
        funext x
        apply propext
        simp only [MvPolynomial.eval_C, iff_true]
        rw [Subsingleton.elim x z]
      rw [hevent]
      simp [eventProb, Probability.avg]
    rw [hagree]
    linarith
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let η : ℝ := δ ^ 2 / 20
  let γ : ℝ := η ^ s / (2 * (t : ℝ))
  let q : ℝ := Fintype.card K
  let L := heavyPolynomialFinset f d γ
  have hη : 0 < η := by
    simp only [η]
    positivity
  have hγ : 0 < γ := by
    simp only [γ]
    positivity
  have hγ1 : γ ≤ 1 := by
    have hsquare : δ ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self hδ.le hδ1]
    have hη1 : η ≤ 1 := by
      simp only [η]
      nlinarith
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hpη : η ^ s ≤ 1 := by
      simpa using pow_le_one₀ hη.le hη1
    simp only [γ]
    apply (div_le_one (by positivity)).2
    nlinarith
  have hqNat : 1 < Fintype.card K := Fintype.one_lt_card
  have hq : 1 < q := by
    simp only [q]
    exact_mod_cast hqNat
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hscales := lemma33_fieldScales c₀ c₁ s t ht
    m d δ q hmpos hd hδ hδ1
  have hfield' : (C : ℝ) * d * ((m : ℝ) / δ) ^ p ≤ q := by
    simpa only [C, p, q] using hfield
  obtain ⟨hRS, hstrong, hlarge⟩ := hscales hfield'
  change 64 * d / δ ≤ γ * q at hstrong
  change 36 * d ≤ γ ^ 2 * q at hlarge
  have hfield32 :
      (c₀ : ℝ) * d * ((m : ℝ) / η) ^ c₁ ≤ q := by
    simp only [η]
    convert hRS using 1
    field_simp
  have hmean : (4 : ℝ) * (d + 1) ≤ γ * q := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hfirst : (4 : ℝ) * (d + 1) ≤ 64 * d := by nlinarith
    apply hfirst.trans
    apply le_trans ?_ hstrong
    apply (le_div_iff₀ hδ).2
    nlinarith
  have hstrong' : 64 * d ≤ γ * q := by
    apply le_trans ?_ hstrong
    apply (le_div_iff₀ hδ).2
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hbox : (((d + 1) ^ m : ℕ) : ℝ) < γ * q ^ m / 4 := by
    have hm1 : 1 ≤ m := hmpos
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hγqpos : 0 < γ * q := lt_of_lt_of_le (by positivity) hstrong'
    have hqpos : 0 < q := pos_of_mul_pos_right hγqpos hγ.le
    have hbase : (d + 1 : ℝ) < γ * q / 8 := by nlinarith
    have hpow := pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hmpos)
    have hγpow : γ ^ m ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ.le hγ1 hmpos
    have h8pow : (8 : ℝ) ≤ 8 ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hm1
    calc
      (((d + 1) ^ m : ℕ) : ℝ) = (d + 1 : ℝ) ^ m := by norm_num
      _ < (γ * q / 8) ^ m := hpow
      _ = γ ^ m * q ^ m / 8 ^ m := by rw [div_pow, mul_pow]
      _ ≤ γ * q ^ m / 8 := by
        apply div_le_div₀
        · positivity
        · exact mul_le_mul_of_nonneg_right hγpow (pow_nonneg hqpos.le _)
        · norm_num
        · exact h8pow
      _ < γ * q ^ m / 4 := by
        have hn : 0 < γ * q ^ m := mul_pos hγ (pow_pos hqpos _)
        nlinarith
  have hexpTwo : Real.exp 2 < 9 := by
    calc
      Real.exp 2 = Real.exp ((5 : ℕ) * (2 / 5 : ℝ)) := by norm_num
      _ = Real.exp (2 / 5 : ℝ) ^ (5 : ℕ) := Real.exp_nat_mul _ _
      _ ≤ (3 / 2 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by positivity) Probability.Chernoff.exp_two_fifths_le _
      _ < 9 := by norm_num
  have hlogScale : 4 * Real.exp 2 ≤ γ ^ 2 * q := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hcardNat := degreeLEPolynomialFinset_card_le_pow_box K m d
  have hcard :
      ((degreeLEPolynomialFinset K m d).card : ℝ)
        ≤ q ^ ((d + 1) ^ m) := by
    simp only [q]
    exact_mod_cast hcardNat
  have hunion :
      ((degreeLEPolynomialFinset K m d).card : ℝ) *
          Real.exp (-(γ / 2 * q ^ m) *
            (Real.log (γ * q / 2) - 1)) < 1 := by
    exact polynomialCarrier_mul_qaryTail_lt_one
      (degreeLEPolynomialFinset K m d).card ((d + 1) ^ m) m γ q
      hγ hq hcard hlogScale hbox
  have hL : IsHeavyList f d γ L := by
    simpa only [L] using heavyPolynomialFinset_isHeavyList f d γ
  have h32 :
      eventProb (outsideListAccepts f fp L) ≤ η := by
    apply h32bound K m d η hη hfield32
    · simpa only [γ, q] using hmean
    · simpa only [γ, q] using hunion
    · exact hfpdeg
    · simpa only [γ] using hL
  have hβ : 4 * ((d : ℝ) / q) ≤ γ ^ 2 := by
    rw [show 4 * ((d : ℝ) / q) = (4 * d) / q by ring]
    apply (div_le_iff₀ hq0).2
    nlinarith
  have hβK :
      4 * ((d : ℝ) / (Fintype.card K : ℝ)) ≤ γ ^ 2 := by
    simpa only [q] using hβ
  have hLcard : (L.card : ℝ) ≤ 2 / γ :=
    heavyList_card_le f γ L hL hγ hβK
  obtain ⟨hpos, hI, hII⟩ :=
    lemma33_caseBudgets L.card d δ γ q hd hδ hγ hγ1 hq0 hLcard hstrong
  obtain ⟨P, hPL, hPagree⟩ := lemma33_core f fp d δ γ hδ L hL hfpdeg hacc
    (by simpa only [q] using hpos)
    (by simpa only [η] using h32)
    (by simpa only [q] using hI)
    (by simpa only [q] using hII)
  exact ⟨P, ((hL P).1 hPL).1, hPagree⟩

/-! ## Theorem 11 -/

/-- **Theorem 11**.  Obtained from Lemma 33 "by mimicking the
proof of Lemma 32 from Theorem 31" (Appendix C) — i.e. by
`outsideListAccepts_le_of_boost` with `γ = δ/2` and `θ = 3δ/4 = 3γ/2`. -/
theorem exists_planePointLowDegreeTest :
    ∃ c₀ c₁ : ℕ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
        0 < δ → δ ≤ 1 →
        0 < d →
        (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
        (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
        ((degreeLEPolynomialFinset K m d).card : ℝ) *
            Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
              (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
        ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m)
          (L : Finset (MvPolynomial (Fin m) K)),
          PlanesOracleDegreeLE fp d →
          IsHeavyList f d (δ / 2) L →
          eventProb (outsideListAccepts f fp L) ≤ δ := by
  obtain ⟨c, c', hc, hc', h33⟩ := lemma33.{u}
  refine ⟨c, c', hc, hc', ?_⟩
  intro K _ _ _ m d δ hδ hδ1 hd hfield hmean hunion f fp L hfpdeg hL
  refine outsideListAccepts_le_of_boost (d := d) (θ := 3 * δ / 4)
    f fp L (by linarith) hmean hunion hL (by linarith) ?_
  intro g hg
  exact h33 K m d δ hδ hδ1 hd hfield g fp hfpdeg hg

end

end
end PCP.HarshaSudan
