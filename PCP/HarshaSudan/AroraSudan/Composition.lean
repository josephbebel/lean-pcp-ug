import PCP.HarshaSudan.AroraSudan.Lemma31
import PCP.HarshaSudan.AroraSafra.Verifier
import PCP.MRAlmostLinear.Curve.Interpolation
import PCP.Polynomial.SchwartzZippelGrid

/-!
# Arora–Sudan §B.2: the composed `p+3`-prover verifier

Arora–Sudan (*Improved low degree testing and its applications*), §B.2, composes the outer
verifier `V₁` with the Arora–Safra circuit verifier `V₂` and the §B.1 reconstruction procedure,
to prove Lemma 31, which is Lemma 5 of Harsha–Sudan, *Small PCPs with low query complexity*
(ECCC TR00-061). This file defines the three objects the composition is built from — `V₂`'s
specification (`CircuitVerifier`, `CircuitVerifier.Spec`), the `p+3` provers (`ComposedProvers`)
and the composed verifier's accept predicate (`composedAccept`) — and proves:

* completeness: the honest provers are accepted on every random string (`composedAccept_honest`);
* the case split of the soundness analysis and its union bound (`fiveCases_cover`,
  `eventProb_le_of_fiveCases_canonical`), and the conditioning on `V₁`'s random string
  (`composedAcceptanceProb_eq_avg`, `composedAcceptanceProb_le_of_perRandomString`);
* the estimates for cases 1, 3, 4 and 5 (`case1_le`, `case3_le`, `case4_le`, `case5_le`, with
  `decodedProver_accept_ge` for the inversion in case 5), and the root count behind case 2
  (`univariate_agree_eventProb_le`); `case2_le` itself is in
  `PCP.HarshaSudan.AroraSudan.CurveReparam`.

The estimates are combined into the soundness bound in `PCP.HarshaSudan.AroraSudan.B2`.

## Why `V₂` enters as a specification

`V₂` is used by §B.2 through exactly one line, step 6(d): "*If `V₂` accepts `(g(1), …, g(a₂))` on
input `𝒞` and random string `R₂`*".  It is never opened up: the composition sees only a query map
`F^m`-valued in `a₂` slots and a Boolean verdict on the `a₂` answers.  So `CircuitVerifier` below
records precisely that, and `CircuitVerifier.Spec` records the completeness and soundness properties
§B.2 lists for it.

`V₂` is a separate result: Arora–Sudan say "*the verifier is exactly the one given by [6]*" — it is
Arora–Safra's Theorem 3.5 verifier, recapitulated. The module
`PCP.HarshaSudan.AroraSafra.CircuitVerifier` constructs such a verifier and proves its `Spec`
(`exists_circuitVerifier_spec_tape`).

## `PCP/HarshaSudan/ERRATA.md` E214 — step 4's forced points

Step 4 generates the curve `C` with `C(a₂+1) = x₁, …, C(k) = x_p`, and
step 6(a) checks `αᵢ = g(a₂+i)`.  Those two cannot both be right.  `αᵢ` is `π'ᵢ(qᵢ, xᵢ) = fᵢ(xᵢ)`
and `g(a₂+i)` is `f_R(C(a₂+i)) = f_R(xᵢ)`, so the check demands `fᵢ(xᵢ) = f_R(xᵢ)` — whereas
clause (1) of `V₂`'s completeness property, which the honest provers are built to satisfy, says
`fᵢ(x) = f_R(ρᵢ(x))`.  The two agree only if `ρᵢ = id`, which defeats the purpose of the
projections.  The honest provers therefore do not satisfy 6(a) as written.

The fix is to read step 4 as `C(a₂+i) = ρᵢ(xᵢ)`: then
`g(a₂+i) = f_R(ρᵢ(xᵢ)) = fᵢ(xᵢ) = αᵢ`, and completeness goes through.  Nothing else changes —
the soundness case analysis only uses that the curve passes through the `p`
points at which the block oracles are read.  `composedAccept` below is stated with this reading,
and `composedAccept_honest` is the resulting completeness proof.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

section Composition

variable {F : Type} [Field F] {Stmt Q : Type*} {m d p a₂ r r₂ : ℕ}

/-! ## `V₂`: the Arora–Safra circuit verifier, as §B.2 uses it -/

/-- **The `V₂` interface** of §B.2.  On a statement (a circuit) and its own
random string, `V₂` names `a₂` points of `F^m` and then renders a Boolean verdict on the `a₂`
field values read there.  `Satisfies C P` is "*the assignment encoded by `P` satisfies `C`*". -/
structure CircuitVerifier (F : Type) [Field F] (Stmt : Type*) (m a₂ r₂ : ℕ) where
  /-- Step 3's queries `y₁, …, y_{a₂} ∈ F^m`. -/
  queries : Stmt → RandTape r₂ → Fin a₂ → (Fin m → F)
  /-- Step 6(d)'s verdict on the `a₂` answers. -/
  accept : Stmt → RandTape r₂ → (Fin a₂ → F) → Bool
  /-- The predicate `V₂`'s soundness property calls "`f_{p+1}` satisfies `𝒞`". -/
  Satisfies : Stmt → MvPolynomial (Fin m) F → Prop

/-- The `a₂` values an honest oracle `P` returns on `V₂`'s queries. -/
def CircuitVerifier.transcript (V₂ : CircuitVerifier F Stmt m a₂ r₂) (C : Stmt)
    (R : RandTape r₂) (P : MvPolynomial (Fin m) F) : Fin a₂ → F :=
  fun i => MvPolynomial.eval (V₂.queries C R i) P

/-- `V₂`'s acceptance probability against the oracle `P`. -/
def CircuitVerifier.acceptanceProb [Fintype F] (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (C : Stmt) (P : MvPolynomial (Fin m) F) : ℝ :=
  Probability.eventProb (fun R : RandTape r₂ => V₂.accept C R (V₂.transcript C R P) = true)

/-- **`V₂`'s two clauses** (completeness and soundness), in the form §B.2 uses them.

Soundness is stated only for oracles of total degree at most `d`, exactly as the paper does; its
note after the soundness property explains that this is what buys the `poly(m,d,log|𝒞|)/|F|` error
in place of Arora–Safra's own constant. -/
structure CircuitVerifier.Spec [Fintype F] (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (d : ℕ) (e₂ : ℝ) : Prop where
  /-- Completeness, clause (2): a satisfying oracle is accepted on every random string. -/
  completeness : ∀ (C : Stmt) (P : MvPolynomial (Fin m) F), V₂.Satisfies C P →
    ∀ R : RandTape r₂, V₂.accept C R (V₂.transcript C R P) = true
  /-- Soundness: a non-satisfying oracle of degree at most `d` is accepted with probability
  at most `e₂`. -/
  soundness : ∀ (C : Stmt) (P : MvPolynomial (Fin m) F), P.totalDegree ≤ d →
    ¬ V₂.Satisfies C P → V₂.acceptanceProb C P ≤ e₂

/-! ## Restriction to a line

The line oracle `π_lines` of §B.2 answers with the restriction of `f_R` to `{x + t y}`.  As
with `BlockProjection.pullback`, this is a substitution of degree-`≤ 1` polynomials, so it is
`bind₁` and its evaluation lemma is `PCP.HarshaSudan.eval_bind₁'`. -/

/-- The restriction of `P` to the line `t ↦ x + t y`, as a univariate polynomial. -/
def lineRestriction (x y : Fin m → F) (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin 1) F :=
  MvPolynomial.bind₁
    (fun s => MvPolynomial.C (x s) + MvPolynomial.C (y s) * MvPolynomial.X 0) P

@[simp] theorem eval_lineRestriction (x y : Fin m → F) (P : MvPolynomial (Fin m) F) (t : F) :
    MvPolynomial.eval (fun _ : Fin 1 => t) (lineRestriction x y P) =
      MvPolynomial.eval (fun j => x j + t * y j) P := by
  have hcoords : (fun s => MvPolynomial.eval (fun _ : Fin 1 => t)
      (MvPolynomial.C (x s) + MvPolynomial.C (y s) * MvPolynomial.X (0 : Fin 1))) =
      fun j => x j + t * y j := by
    funext s
    simp [mul_comm]
  rw [lineRestriction, PCP.HarshaSudan.eval_bind₁', hcoords]

/-! ## The curve of step 4

Step 4 picks the degree-`k` curve through `k+1` prescribed points, `k = a₂ + p`: the `a₂` query
points of `V₂` at parameters `1, …, a₂`, the `p` projected block points at `a₂+1, …, k` (`PCP/HarshaSudan/ERRATA.md`
E214), and the line point `x + t₂y` at the anchor parameter `t₁`.  The curve is
`PCP.MRAlmostLinear.ppcptoInterpolatingCurve` through those nodes. -/

/-- The `k` forced node parameters `1, …, k` of step 4. -/
def forcedCoord (F : Type) [Field F] (k : ℕ) : Fin k → F :=
  fun i => (((i : ℕ) + 1 : ℕ) : F)

/-- **The forced nodes are distinct when the characteristic exceeds `k`.**

Step 4 names the forced parameters `1, …, k`, and every curve argument below needs them
distinct; this is the hypothesis `hforced : Function.Injective (forcedCoord F k)` used
throughout.  In a field of characteristic `q > k` it holds, since `1, …, k` are then distinct
residues.

The hypothesis fails in characteristic two for `k ≥ 2`, so it excludes fields of size `2^K`.
Nothing requires such fields: the composed sample space contains the factor `|F| − k`
(`NonForcedParam`), which need not be a power of two, so the composed verifier samples its
randomness through the approximate sampler `exists_tapeSampler` in any case.  Lemma 31's field is
internal to the composition, so it may be taken to be a large prime field, where this lemma
applies. -/
theorem forcedCoord_injective_of_charP (F : Type) [Field F] (q : ℕ) [CharP F q] (k : ℕ)
    (hk : k < q) : Function.Injective (forcedCoord F k) := by
  have h : Set.InjOn (Nat.cast : ℕ → F) (Set.Iio q) := CharP.natCast_injOn_Iio F q
  intro i j hij
  have hi : ((i : ℕ) + 1) ∈ Set.Iio q := by
    have := i.isLt; simp only [Set.mem_Iio]; omega
  have hj : ((j : ℕ) + 1) ∈ Set.Iio q := by
    have := j.isLt; simp only [Set.mem_Iio]; omega
  have := h hi hj hij
  exact Fin.ext (by omega)

/-- **Step 2's `t₁ ∈ F − {1, …, a₂+p}`.**  The paper samples the anchor parameter away from the
forced nodes, so nondegeneracy of the curve's node set is built into the sample space rather than
carried as a side condition. -/
def NonForcedParam (F : Type) [Field F] (k : ℕ) : Type :=
  {t : F // ∀ i : Fin k, t ≠ forcedCoord F k i}

instance [Fintype F] [DecidableEq F] {k : ℕ} : Fintype (NonForcedParam F k) :=
  Subtype.fintype _

instance {k : ℕ} : CoeHead (NonForcedParam F k) F := ⟨Subtype.val⟩

/-- **The restricted parameter set is nonempty as soon as `|F| > k`** — step 2's `F − {1,…,k}`
is only useful if there is something left in it.  Together with `forcedCoord_injective_of_charP`
this settles both side conditions on the field: take `F` prime of size `q > k`. -/
theorem nonempty_nonForcedParam [Fintype F] [DecidableEq F] {k : ℕ}
    (hk : k < Fintype.card F) : Nonempty (NonForcedParam F k) := by
  classical
  set S : Finset F := Finset.image (forcedCoord F k) Finset.univ with hS
  have hcard : S.card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    refine lt_of_le_of_lt (Finset.card_image_le.trans ?_) hk
    simp
  obtain ⟨t, -, htS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨t, fun i hti => htS ?_⟩⟩
  rw [hS]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hti.symm⟩

/-- Step 4's node parameters: `1, …, k` for the forced points, then the anchor `t₁`. -/
def curveCoord (k : ℕ) (t₁ : F) : Fin (k + 1) → F :=
  Fin.snoc (forcedCoord F k) t₁

@[simp] theorem curveCoord_last (k : ℕ) (t₁ : F) :
    curveCoord k t₁ (Fin.last k) = t₁ := by
  simp [curveCoord]

@[simp] theorem curveCoord_castSucc (k : ℕ) (t₁ : F) (i : Fin k) :
    curveCoord k t₁ i.castSucc = forcedCoord F k i := by
  simp [curveCoord]

/-- With `t₁` sampled off the forced nodes, and the forced nodes themselves distinct, the `k+1`
node parameters are distinct — the nondegeneracy the curve needs. -/
theorem curveCoord_injOn {k : ℕ} (hforced : Function.Injective (forcedCoord F k))
    (t₁ : NonForcedParam F k) :
    Set.InjOn (curveCoord k t₁.1) (Finset.univ : Finset (Fin (k + 1))) := by
  classical
  intro a _ b _
  refine Fin.lastCases ?_ ?_ a
  · refine Fin.lastCases ?_ ?_ b
    · intro _; rfl
    · intro j hj
      rw [curveCoord_last, curveCoord_castSucc] at hj
      exact absurd hj (t₁.2 j)
  · intro i
    refine Fin.lastCases ?_ ?_ b
    · intro hi
      rw [curveCoord_castSucc, curveCoord_last] at hi
      exact absurd hi.symm (t₁.2 i)
    · intro j hij
      rw [curveCoord_castSucc, curveCoord_castSucc] at hij
      exact congrArg Fin.castSucc (hforced hij)

/-- Step 4's forced points: `V₂`'s `a₂` queries, then the `p` projected block points, then the
line point at the anchor. -/
def curvePoints (y : Fin a₂ → (Fin m → F)) (x : Fin p → (Fin m → F)) (w : Fin m → F) :
    Fin (a₂ + p + 1) → (Fin m → F) :=
  Fin.snoc (Fin.append y x) w

omit [Field F] in
theorem curvePoints_query (y : Fin a₂ → (Fin m → F)) (x : Fin p → (Fin m → F))
    (w : Fin m → F) (i : Fin a₂) :
    curvePoints y x w (Fin.castSucc (Fin.castAdd p i)) = y i := by
  rw [curvePoints, Fin.snoc_castSucc, Fin.append_left]

omit [Field F] in
theorem curvePoints_block (y : Fin a₂ → (Fin m → F)) (x : Fin p → (Fin m → F))
    (w : Fin m → F) (i : Fin p) :
    curvePoints y x w (Fin.castSucc (Fin.natAdd a₂ i)) = x i := by
  rw [curvePoints, Fin.snoc_castSucc, Fin.append_right]

omit [Field F] in
theorem curvePoints_anchor (y : Fin a₂ → (Fin m → F)) (x : Fin p → (Fin m → F))
    (w : Fin m → F) :
    curvePoints y x w (Fin.last _) = w := by
  rw [curvePoints, Fin.snoc_last]

/-! ## The `p+3` provers and the composed verifier -/

/-- **The `p+3` provers** of the composed verifier.

`curves` is indexed by the anchor parameter together with the `k+1` forced points, which is a
faithful presentation of "*a degree `k` curve through `F^m`*" once the other `k` node parameters
are fixed at `1, …, k`: a degree-`≤ k` curve is determined by its values at `k+1` distinct
parameters. -/
structure ComposedProvers (F : Type) [Field F] (Q : Type*) (m r a₂ p : ℕ) where
  /-- `π'ᵢ(qᵢ, x)`. -/
  block : Fin p → Q → (Fin m → F) → F
  /-- `π_f(R, x)`. -/
  point : RandTape r → (Fin m → F) → F
  /-- `π_planes(R, ℘)`, the plane oracle standing in for the paper's `π_lines` (the low-degree
  test is the plane–point test; see the section on case 1). -/
  planes : RandTape r → PCP.HarshaSudan.PlanesOracle F m
  /-- `π_curves(R, k, C)`.  The query is the curve **itself** — its `m` coordinate polynomials —
  and nothing else.  In particular the prover is *not* told the anchor parameter `t₁`; see the
  section on case 2. -/
  curves : RandTape r → (Fin m → MvPolynomial (Fin 1) F) → MvPolynomial (Fin 1) F

/-- The composed verifier's random string: `V₁`'s `R`, `V₂`'s `R₂`, the `p` block points, the
line `(x, y)`, and the two scalars `t₁, t₂` of step 2. -/
structure ComposedSample (F : Type) [Field F] (m r r₂ p a₂ : ℕ) where
  /-- `R ∈ {0,1}^r`, driving `V₁`. -/
  outer : RandTape r
  /-- `R₂ ∈ {0,1}^{r₂}`, driving `V₂`. -/
  inner : RandTape r₂
  /-- `x₁, …, x_p ∈ F^m`. -/
  anchors : Fin p → (Fin m → F)
  /-- The plane `℘` carrying the low-degree test. -/
  plane : PCP.HarshaSudan.HSPlane F m
  /-- The in-plane parameters of the tested point. -/
  coords : Fin 2 → F
  /-- `t₁`, the curve's anchor parameter. -/
  t₁ : F
  /-- Step 2 samples `t₁` away from the forced nodes, so the curve's node set is automatically
  nondegenerate. -/
  t₁_nonForced : ∀ i : Fin (a₂ + p), t₁ ≠ forcedCoord F (a₂ + p) i

/-- The equivalence of `ComposedSample` with the product of its components, which gives its
`Fintype` instance. -/
def composedSampleEquiv (F : Type) [Field F] (m r r₂ p a₂ : ℕ) :
    ComposedSample F m r r₂ p a₂ ≃
      RandTape r × RandTape r₂ × (Fin p → (Fin m → F)) × PCP.HarshaSudan.HSPlane F m ×
        (Fin 2 → F) × NonForcedParam F (a₂ + p) where
  toFun s := (s.outer, s.inner, s.anchors, s.plane, s.coords, ⟨s.t₁, s.t₁_nonForced⟩)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] [DecidableEq F] : Fintype (ComposedSample F m r r₂ p a₂) :=
  Fintype.ofEquiv _ (composedSampleEquiv F m r r₂ p a₂).symm

instance [Nonempty F] [Nonempty (NonForcedParam F (a₂ + p))] :
    Nonempty (ComposedSample F m r r₂ p a₂) :=
  Nonempty.map (composedSampleEquiv F m r r₂ p a₂).symm inferInstance

/-- The point the low-degree test reads, and through which the curve passes. -/
def ComposedSample.ldtPoint (s : ComposedSample F m r r₂ p a₂) : Fin m → F :=
  s.plane.pointAt s.coords

/-- Step 4's curve, as a function of the parameter. -/
def composedCurvePoints (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) : Fin (a₂ + p + 1) → (Fin m → F) :=
  curvePoints (V₂.queries (circuit s.outer) s.inner) (fun i => ρ.rho i (s.anchors i))
    s.ldtPoint

/-- Step 4's curve, presented as its `m` coordinate polynomials — the query actually put to
`π_curves`. -/
def composedCurve (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p) (circuit : RandTape r → Stmt)
    (s : ComposedSample F m r r₂ p a₂) : Fin m → MvPolynomial (Fin 1) F :=
  fun j => PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
    (Finset.univ : Finset (Fin (a₂ + p + 1))) (curveCoord (a₂ + p) s.t₁)
    (composedCurvePoints V₂ ρ circuit s) j

/-- `g`: the curve prover's answer, read at parameter `t`. -/
def curveValue (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (s : ComposedSample F m r r₂ p a₂) (t : F) : F :=
  MvPolynomial.eval (fun _ : Fin 1 => t)
    (π.curves s.outer (composedCurve V₂ ρ circuit s))

/-- `h`: the plane prover's answer, read at the in-plane parameters `t`. -/
def planeValue (π : ComposedProvers F Q m r a₂ p) (s : ComposedSample F m r r₂ p a₂)
    (t : Fin 2 → F) : F :=
  MvPolynomial.eval t (π.planes s.outer s.plane)

/-- **The composed verifier's accept predicate**, steps 6(a)--(d).

The block points are `ρᵢ(xᵢ)` rather than `xᵢ`, per `PCP/HarshaSudan/ERRATA.md` E214 above. -/
def composedAccept (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (s : ComposedSample F m r r₂ p a₂) : Prop :=
  -- 6(a): every block answer is the curve's value at its node
  (∀ i : Fin p, π.block i (question s.outer i) (s.anchors i) =
      curveValue V₂ ρ circuit π s (curveCoord (a₂ + p) s.t₁ (Fin.castSucc (Fin.natAdd a₂ i)))) ∧
    -- 6(b): the point answer is the curve's value at the anchor
    π.point s.outer s.ldtPoint = curveValue V₂ ρ circuit π s s.t₁ ∧
    -- 6(c): the point answer is the plane's value at the tested parameters — the low-degree test
    π.point s.outer s.ldtPoint = planeValue π s s.coords ∧
    -- 6(d): `V₂` accepts the curve's values at `1, …, a₂`
    V₂.accept (circuit s.outer) s.inner
      (fun i => curveValue V₂ ρ circuit π s
        (curveCoord (a₂ + p) s.t₁ (Fin.castSucc (Fin.castAdd p i)))) = true

/-! ## Completeness

"*it is clear that if `V₁` accepts with probability 1, then there exist provers … such that `V`
accepts with probability 1*".  The provers are the honest ones: a single global oracle `f_R` per
outer random string, its restrictions to the queried line and curve, and the block oracles given
by clause (1) of `V₂`'s completeness property as `fᵢ = f_R ∘ ρᵢ`. -/

/-- The honest `p+3` provers: the block oracles are the per-question degree-`d` extensions
`f_{i,qᵢ}`, and the other three all read off a single global oracle `f_R`. -/
def honestProvers (blockPoly : Fin p → Q → MvPolynomial (Fin m) F)
    (f : RandTape r → MvPolynomial (Fin m) F) (a₂ : ℕ) : ComposedProvers F Q m r a₂ p where
  block i q x := MvPolynomial.eval x (blockPoly i q)
  point R x := MvPolynomial.eval x (f R)
  planes R ℘ := ℘.restrict (f R)
  curves R c := MvPolynomial.bind₁ c (f R)

/-- The honest curve oracle answers with `f_R` along the curve. -/
theorem honestProvers_curves_eval (blockPoly : Fin p → Q → MvPolynomial (Fin m) F)
    (f : RandTape r → MvPolynomial (Fin m) F) (R : RandTape r)
    (c : Fin m → MvPolynomial (Fin 1) F) (t : F) :
    MvPolynomial.eval (fun _ : Fin 1 => t)
        ((honestProvers blockPoly f a₂).curves R c) =
      MvPolynomial.eval (fun s => MvPolynomial.eval (fun _ : Fin 1 => t) (c s)) (f R) := by
  show MvPolynomial.eval (fun _ : Fin 1 => t) (MvPolynomial.bind₁ c (f R)) = _
  rw [PCP.HarshaSudan.eval_bind₁']

/-- **Completeness of the composed verifier.**

The four hypotheses are: clause (1) of `V₂`'s completeness property (`hblock`: the block oracles
are the projections of the global one, which
`PCP.HarshaSudan.AroraSafra.BlockProjection.projected_family` shows is achievable); `V₂`'s own
completeness clause (`hV₂`); that each global oracle `f R` satisfies `circuit R` (`hsat`); and the
node parameters being distinct (`hcoord`, from step 2's `t₁ ∈ F − {1, …, k}` together with
`q > k`).

With them, all four of steps 6(a)--(d) hold on the given random string `s`, hence on every random
string, which is the paper's "accepts with probability 1". -/
theorem composedAccept_honest [Fintype F] [DecidableEq F] (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (hV₂ : ∀ (C : Stmt) (P : MvPolynomial (Fin m) F), V₂.Satisfies C P →
      ∀ R : RandTape r₂, V₂.accept C R (V₂.transcript C R P) = true)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (blockPoly : Fin p → Q → MvPolynomial (Fin m) F)
    (f : RandTape r → MvPolynomial (Fin m) F)
    (hblock : ∀ (R : RandTape r) (i : Fin p),
      blockPoly i (question R i) = ρ.pullback i (f R))
    (hsat : ∀ R : RandTape r, V₂.Satisfies (circuit R) (f R))
    (s : ComposedSample F m r r₂ p a₂)
    (hcoord : Set.InjOn (curveCoord (a₂ + p) s.t₁) (Finset.univ : Finset (Fin (a₂ + p + 1)))) :
    composedAccept V₂ ρ question circuit (honestProvers blockPoly f a₂) s := by
  classical
  -- The curve oracle's value at a node parameter is `f_R` at the corresponding forced point.
  have hnode : ∀ i : Fin (a₂ + p + 1),
      curveValue V₂ ρ circuit (honestProvers blockPoly f a₂) s
          (curveCoord (a₂ + p) s.t₁ i) =
        MvPolynomial.eval (composedCurvePoints V₂ ρ circuit s i) (f s.outer) := by
    intro i
    rw [curveValue, honestProvers_curves_eval blockPoly f s.outer
      (composedCurve V₂ ρ circuit s)]
    show MvPolynomial.eval
      (PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (a₂ + p + 1)))
        (curveCoord (a₂ + p) s.t₁) (composedCurvePoints V₂ ρ circuit s)
        (curveCoord (a₂ + p) s.t₁ i)) (f s.outer) = _
    rw [PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node
      (Finset.univ : Finset (Fin (a₂ + p + 1))) _ _ hcoord (Finset.mem_univ i)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 6(a): `αᵢ = fᵢ(xᵢ) = f_R(ρᵢ(xᵢ)) = g(a₂+i)`
    intro i
    rw [hnode (Fin.castSucc (Fin.natAdd a₂ i)), composedCurvePoints, curvePoints_block]
    show MvPolynomial.eval (s.anchors i) (blockPoly i (question s.outer i)) = _
    rw [hblock s.outer i, ρ.eval_pullback i (f s.outer) (s.anchors i)]
  · -- 6(b): `α = f_R(℘(t)) = g(t₁)`
    have hlast := hnode (Fin.last (a₂ + p))
    rw [curveCoord_last, composedCurvePoints, curvePoints_anchor] at hlast
    rw [hlast]
    rfl
  · -- 6(c): the low-degree test, `α = f_R(℘(t)) = h(t)`
    show MvPolynomial.eval s.ldtPoint (f s.outer) =
      MvPolynomial.eval s.coords (s.plane.restrict (f s.outer))
    rw [PCP.HarshaSudan.HSPlane.eval_restrict]
    rfl
  · -- 6(d): `V₂` sees its own honest transcript
    have hg : (fun i : Fin a₂ =>
        curveValue V₂ ρ circuit (honestProvers blockPoly f a₂) s
          (curveCoord (a₂ + p) s.t₁ (Fin.castSucc (Fin.castAdd p i)))) =
        V₂.transcript (circuit s.outer) s.inner (f s.outer) := by
      funext i
      rw [hnode (Fin.castSucc (Fin.castAdd p i)), composedCurvePoints, curvePoints_query]
      rfl
    show V₂.accept (circuit s.outer) s.inner _ = true
    rw [hg]
    exact hV₂ (circuit s.outer) (f s.outer) (hsat s.outer) s.inner

/-! ## Soundness

The five-case analysis.  Its statements need one thing completeness did not: the outer verdict,
since case 5 ("`C` consistent with `f^{(j)}`; `∀i ∃jᵢ` …; and `f^{(j)}` satisfies `𝒞`") is bounded
by inverting `V₁`'s own acceptance probability on the decoded provers.  `V₁`'s verdict on the `p`
answers (the predicate `acc` of `decodedProver_accept_ge`, `outerAccept` in
`composedAcceptanceProb_le`) is data of the outer MIP verifier that Lemma 31 takes as input. -/

/-- Union bound over a `Finset` of indices. -/
theorem eventProb_exists_mem_le_sum {Ω ι : Type*} [Fintype Ω] (L : Finset ι)
    (E : ι → Ω → Prop) :
    Probability.eventProb (fun ω : Ω => ∃ j ∈ L, E j ω) ≤ ∑ j ∈ L, Probability.eventProb (E j) := by
  classical
  have hsub : Probability.eventProb (fun ω : Ω => ∃ j ∈ L, E j ω) ≤
      Probability.eventProb (fun ω : Ω => ∃ j : (L : Finset ι), E (j : ι) ω) := by
    refine Probability.eventProb_mono ?_
    rintro ω ⟨j, hj, hE⟩
    exact ⟨⟨j, hj⟩, hE⟩
  refine hsub.trans ?_
  refine (Probability.eventProb_exists_le_sum (fun j : (L : Finset ι) => E (j : ι))).trans ?_
  exact le_of_eq (Finset.sum_coe_sort L (fun j => Probability.eventProb (E j)))

/-- **"Summing up over all cases"**.

Acceptance is covered by the low-degree-test case together with, for each of the `|L|` heavy
polynomials, the four remaining subcases.  The `|L| ≤ M` factor multiplying the bracket is where
`4/ρ` enters — and it multiplies *all four* summands, which is precisely what the paper's closing
line drops for the last of them (`PCP/HarshaSudan/ERRATA.md` E213). -/
theorem eventProb_le_of_fiveCases {Ω ι : Type*} [Fintype Ω]
    (Acc Bad₁ : Ω → Prop) (L : Finset ι) (Bad₂ Bad₃ Bad₄ Bad₅ : ι → Ω → Prop)
    (rho b₂ b₃ b₄ b₅ M : ℝ)
    (hcover : ∀ ω, Acc ω → Bad₁ ω ∨ ∃ j ∈ L, Bad₂ j ω ∨ Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω)
    (h₁ : Probability.eventProb Bad₁ ≤ rho)
    (h₂ : ∀ j ∈ L, Probability.eventProb (Bad₂ j) ≤ b₂)
    (h₃ : ∀ j ∈ L, Probability.eventProb (Bad₃ j) ≤ b₃)
    (h₄ : ∀ j ∈ L, Probability.eventProb (Bad₄ j) ≤ b₄)
    (h₅ : ∀ j ∈ L, Probability.eventProb (Bad₅ j) ≤ b₅)
    (hbracket : 0 ≤ b₂ + b₃ + b₄ + b₅) (hL : (L.card : ℝ) ≤ M) :
    Probability.eventProb Acc ≤ rho + M * (b₂ + b₃ + b₄ + b₅) := by
  classical
  -- each heavy index contributes at most the bracket
  have hterm : ∀ j ∈ L,
      Probability.eventProb (fun ω => Bad₂ j ω ∨ Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω) ≤
        b₂ + b₃ + b₄ + b₅ := by
    intro j hj
    refine (Probability.eventProb_or_le _ _).trans ?_
    have h345 : Probability.eventProb (fun ω => Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω) ≤ b₃ + b₄ + b₅ := by
      refine (Probability.eventProb_or_le _ _).trans ?_
      have h45 : Probability.eventProb (fun ω => Bad₄ j ω ∨ Bad₅ j ω) ≤ b₄ + b₅ :=
        (Probability.eventProb_or_le _ _).trans (add_le_add (h₄ j hj) (h₅ j hj))
      linarith [h₃ j hj, h45]
    linarith [h₂ j hj, h345]
  -- the union over the heavy list
  have hunion : Probability.eventProb
      (fun ω => ∃ j ∈ L, Bad₂ j ω ∨ Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω) ≤
      M * (b₂ + b₃ + b₄ + b₅) := by
    refine (eventProb_exists_mem_le_sum L _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hL hbracket
  calc
    Probability.eventProb Acc ≤ Probability.eventProb
        (fun ω => Bad₁ ω ∨ ∃ j ∈ L, Bad₂ j ω ∨ Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb Bad₁ +
        Probability.eventProb (fun ω => ∃ j ∈ L, Bad₂ j ω ∨ Bad₃ j ω ∨ Bad₄ j ω ∨ Bad₅ j ω) :=
      Probability.eventProb_or_le _ _
    _ ≤ rho + M * (b₂ + b₃ + b₄ + b₅) := add_le_add h₁ hunion

/-- **Where §B.2's `4/ρ` comes from.**  The soundness analysis decodes at agreement `ρ/2`, and
Proposition 4 caps a `γ`-heavy list at `2/γ`; at `γ = ρ/2` that is `4/ρ`.

This is the multiplier in `eventProb_le_of_fiveCases`, and therefore the factor
the paper's closing bound drops in front of its last summand (`PCP/HarshaSudan/ERRATA.md` E213). -/
theorem heavyList_card_le_four_div [Fintype F] [DecidableEq F]
    (f : (Fin m → F) → F) (rho : ℝ) (L : Finset (MvPolynomial (Fin m) F))
    (hL : PCP.HarshaSudan.IsHeavyList f d (rho / 2) L) (hrho : 0 < rho)
    (hβ : 4 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ (rho / 2) ^ 2) :
    (L.card : ℝ) ≤ 4 / rho := by
  have h := PCP.HarshaSudan.heavyList_card_le f (rho / 2) L hL (by linarith) hβ
  have hrw : (2 : ℝ) / (rho / 2) = 4 / rho := by
    field_simp
    norm_num
  rwa [hrw] at h

/-! ### The shape of the case analysis

The soundness analysis splits on four successively refined conditions: whether the point value
agrees with some heavy polynomial `f^{(j)}`; whether the curve is consistent with `f^{(j)}`;
whether `f^{(j)}` extends every block oracle's heavy list; and whether `f^{(j)}` satisfies `𝒞`.
That the resulting five events cover acceptance is pure logic, so it is proved once here for
arbitrary predicates rather than re-derived when they are instantiated. -/

/-- The five cases of the soundness analysis cover acceptance, whatever the four splitting
predicates are. -/
theorem fiveCases_cover {Ω ι : Type*} (Acc : Ω → Prop) (L : Finset ι)
    (Agrees Consistent Heavy Sat : ι → Ω → Prop) (ω : Ω) (hAcc : Acc ω) :
    (Acc ω ∧ ∀ j ∈ L, ¬ Agrees j ω) ∨
      ∃ j ∈ L,
        (Acc ω ∧ Agrees j ω ∧ ¬ Consistent j ω) ∨
        (Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ ¬ Heavy j ω) ∨
        (Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ Heavy j ω ∧ ¬ Sat j ω) ∨
        (Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ Heavy j ω ∧ Sat j ω) := by
  classical
  by_cases hagree : ∃ j ∈ L, Agrees j ω
  · obtain ⟨j, hjL, hj⟩ := hagree
    refine Or.inr ⟨j, hjL, ?_⟩
    by_cases hcons : Consistent j ω
    · by_cases hheavy : Heavy j ω
      · by_cases hsat : Sat j ω
        · exact Or.inr (Or.inr (Or.inr ⟨hAcc, hj, hcons, hheavy, hsat⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hAcc, hj, hcons, hheavy, hsat⟩))
      · exact Or.inr (Or.inl ⟨hAcc, hj, hcons, hheavy⟩)
    · exact Or.inl ⟨hAcc, hj, hcons⟩
  · refine Or.inl ⟨hAcc, ?_⟩
    intro j hjL hj
    exact hagree ⟨j, hjL, hj⟩

/-- **The five-case bound in canonical form.**  Combines `fiveCases_cover` with
`eventProb_le_of_fiveCases`, so that instantiating §B.2 needs only the five probability
estimates — no separate coverage argument. -/
theorem eventProb_le_of_fiveCases_canonical {Ω ι : Type*} [Fintype Ω]
    (Acc : Ω → Prop) (L : Finset ι) (Agrees Consistent Heavy Sat : ι → Ω → Prop)
    (rho b₂ b₃ b₄ b₅ M : ℝ)
    (h₁ : Probability.eventProb (fun ω => Acc ω ∧ ∀ j ∈ L, ¬ Agrees j ω) ≤ rho)
    (h₂ : ∀ j ∈ L,
      Probability.eventProb (fun ω => Acc ω ∧ Agrees j ω ∧ ¬ Consistent j ω) ≤ b₂)
    (h₃ : ∀ j ∈ L,
      Probability.eventProb (fun ω => Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ ¬ Heavy j ω) ≤ b₃)
    (h₄ : ∀ j ∈ L,
      Probability.eventProb (fun ω => Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ Heavy j ω ∧ ¬ Sat j ω) ≤ b₄)
    (h₅ : ∀ j ∈ L,
      Probability.eventProb (fun ω => Acc ω ∧ Agrees j ω ∧ Consistent j ω ∧ Heavy j ω ∧ Sat j ω) ≤ b₅)
    (hbracket : 0 ≤ b₂ + b₃ + b₄ + b₅) (hL : (L.card : ℝ) ≤ M) :
    Probability.eventProb Acc ≤ rho + M * (b₂ + b₃ + b₄ + b₅) :=
  eventProb_le_of_fiveCases Acc (fun ω => Acc ω ∧ ∀ j ∈ L, ¬ Agrees j ω) L _ _ _ _
    rho b₂ b₃ b₄ b₅ M
    (fun ω hAcc => fiveCases_cover Acc L Agrees Consistent Heavy Sat ω hAcc)
    h₁ h₂ h₃ h₄ h₅ hbracket hL

/-- `V`'s acceptance probability over its whole random string. -/
def composedAcceptanceProb [Fintype F] [DecidableEq F] (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) : ℝ :=
  Probability.eventProb (fun s : ComposedSample F m r r₂ p a₂ =>
    composedAccept V₂ ρ question circuit π s)
/-! ### Conditioning on `V₁`'s random string

The soundness analysis begins "*Fix a random string `R`*", and everything after — the heavy lists,
the five cases — lives inside that conditioning, because the heavy lists are those of the oracles
`π'ᵢ(qᵢ, ·)` and `π_f(R, ·)`, which depend on `R`.  So the composed sample must be split. -/

/-- `V`'s random string apart from `V₁`'s own. -/
structure InnerSample (F : Type) [Field F] (m r₂ p a₂ : ℕ) where
  /-- `R₂`, driving `V₂`. -/
  inner : RandTape r₂
  /-- `x₁, …, x_p`. -/
  anchors : Fin p → (Fin m → F)
  /-- The plane carrying the low-degree test. -/
  plane : PCP.HarshaSudan.HSPlane F m
  /-- The in-plane parameters of the tested point. -/
  coords : Fin 2 → F
  /-- The curve's anchor parameter. -/
  t₁ : F
  /-- Step 2's exclusion, carried with the sample. -/
  t₁_nonForced : ∀ i : Fin (a₂ + p), t₁ ≠ forcedCoord F (a₂ + p) i

/-- The equivalence of `InnerSample` with the product of its components, which gives its
`Fintype` instance. -/
def innerSampleEquiv (F : Type) [Field F] (m r₂ p a₂ : ℕ) :
    InnerSample F m r₂ p a₂ ≃
      RandTape r₂ × (Fin p → (Fin m → F)) × PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) ×
        NonForcedParam F (a₂ + p) where
  toFun t := (t.inner, t.anchors, t.plane, t.coords, ⟨t.t₁, t.t₁_nonForced⟩)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] [DecidableEq F] : Fintype (InnerSample F m r₂ p a₂) :=
  Fintype.ofEquiv _ (innerSampleEquiv F m r₂ p a₂).symm

/-- Reassemble a full sample from `V₁`'s random string and the rest. -/
def InnerSample.toComposed (t : InnerSample F m r₂ p a₂) (R : RandTape r) :
    ComposedSample F m r r₂ p a₂ :=
  ⟨R, t.inner, t.anchors, t.plane, t.coords, t.t₁, t.t₁_nonForced⟩

/-- The split of a composed sample into the rest and `V₁`'s random string. -/
def composedSampleSplit (F : Type) [Field F] (m r r₂ p a₂ : ℕ) :
    ComposedSample F m r r₂ p a₂ ≃ InnerSample F m r₂ p a₂ × RandTape r where
  toFun s := (⟨s.inner, s.anchors, s.plane, s.coords, s.t₁, s.t₁_nonForced⟩, s.outer)
  invFun z := z.1.toComposed z.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`V`'s acceptance probability, conditioned on `V₁`'s random string** — the "*fix a random
string `R`*" and the "*taking expectations over all `R`*" of the soundness analysis. -/
theorem composedAcceptanceProb_eq_avg [Fintype F] [DecidableEq F] (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) :
    composedAcceptanceProb V₂ ρ question circuit π =
      Probability.avg (fun R : RandTape r =>
        Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
          composedAccept V₂ ρ question circuit π (t.toComposed R))) := by
  classical
  rw [composedAcceptanceProb,
    Probability.eventProb_equiv (composedSampleSplit F m r r₂ p a₂)
      (fun s => composedAccept V₂ ρ question circuit π s)
      (fun z : InnerSample F m r₂ p a₂ × RandTape r =>
        composedAccept V₂ ρ question circuit π (z.1.toComposed z.2))
      (fun _ => Iff.rfl)]
  exact Probability.eventProb_prod_eq_avg_left _

/-- **"Taking expectations over all `R`"**.

The per-`R` bound `hperR` averages to the global one.  Only the last summand depends on `R` — it
is `e_R`, `V₁`'s acceptance probability on the decoded provers for that string — so averaging
replaces `e_R` by its mean, which `hmean` bounds by `e`.

The per-`R` hypothesis `hperR` is what the five case estimates prove.  They are assembled in
`PCP.HarshaSudan.AroraSudan.B2`, where `composedAcceptanceProb_le` gives the global bound under
its hypotheses on the inner verifier, the low-degree test, the decoding and the arithmetization. -/
theorem composedAcceptanceProb_le_of_perRandomString [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (rho kd qk e₂ e : ℝ) (eR : RandTape r → ℝ)
    (hperR : ∀ R : RandTape r,
      Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
        composedAccept V₂ ρ question circuit π (t.toComposed R)) ≤
        rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + eR R * (2 / rho ^ 2) ^ p))
    (hmean : Probability.avg eR ≤ e) (hfactor : 0 ≤ 4 / rho * (2 / rho ^ 2) ^ p) :
    composedAcceptanceProb V₂ ρ question circuit π ≤
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + e * (2 / rho ^ 2) ^ p) := by
  classical
  rw [composedAcceptanceProb_eq_avg]
  -- the per-`R` bound, rearranged so that `R` occurs in exactly one linear summand
  have hrewrite : ∀ R : RandTape r,
      rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂ + eR R * (2 / rho ^ 2) ^ p) =
        (rho + (4 / rho) * (kd / qk + rho ^ 2 + e₂)) +
          (4 / rho * (2 / rho ^ 2) ^ p) * eR R := by
    intro R; ring
  refine (Probability.avg_le_avg (fun R => (hperR R).trans_eq (hrewrite R))).trans ?_
  rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
  have := mul_le_mul_of_nonneg_left hmean hfactor
  nlinarith [this]


/-! ## Case 4: `V₂` rejects a non-satisfying oracle

The fourth case of the soundness analysis — "*`C` consistent with `f^{(j)}` and `f^{(j)}` does not
satisfy `𝒞`: the probability of acceptance by `V₂` is upper bounded by `e₂`*".

It needs nothing beyond the definitions above: if the curve oracle is `f^{(j)}` along the curve,
then the `a₂` values step 6(d) hands `V₂` are exactly `V₂`'s own honest transcript for `f^{(j)}`,
so `CircuitVerifier.Spec.soundness` applies verbatim.

Two general facts are needed:

* **marginalization** — 6(d)'s event depends on the sample only through `R₂`, so its probability
  is computed on `RandTape r₂` alone (`eventProb_inner`);
* **nondegeneracy** — reading the curve at its nodes needs the `k+1` node parameters to be
  distinct, which is step 2's "`t₁ ∈ F − {1, …, a₂+p}`" together with `q > k`.  The case lemmas
  include `NonDegenerate` in their events; `PCP.HarshaSudan.AroraSudan.B2` removes it with
  `curveCoord_injOn`.  (The parenthetical in step 4 appears to dispose of the degenerate case by
  accepting outright, but the sentence is garbled in the source, so it is not used here.) -/

/-- Marginalization onto the second factor of a product. -/
theorem eventProb_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] (Q : B → Prop) :
    Probability.eventProb (fun z : A × B => Q z.2) = Probability.eventProb Q := by
  classical
  rw [Probability.eventProb_prod_eq_avg_left (fun z : A × B => Q z.2)]
  have hconst : ∀ b : B, Probability.eventProb (fun _ : A => Q b) = Probability.propIndicator (Q b) :=
    fun b => Probability.eventProb_const (Q b)
  simp only [hconst]
  simp [Probability.eventProb, Probability.propIndicator]

/-- `InnerSample` with `R₂` isolated as the second factor. -/
def innerSampleSplitEquiv (F : Type) [Field F] (m r₂ p a₂ : ℕ) :
    InnerSample F m r₂ p a₂ ≃
      ((Fin p → (Fin m → F)) × PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) ×
        NonForcedParam F (a₂ + p)) × RandTape r₂ where
  toFun t := ((t.anchors, t.plane, t.coords, ⟨t.t₁, t.t₁_nonForced⟩), t.inner)
  invFun z := ⟨z.2, z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An event depending on the sample only through `V₂`'s random string has its probability
computed on `V₂`'s random string alone. -/
theorem eventProb_inner [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] (Q : RandTape r₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ => Q t.inner) = Probability.eventProb Q := by
  classical
  rw [Probability.eventProb_equiv (innerSampleSplitEquiv F m r₂ p a₂)
    (fun t : InnerSample F m r₂ p a₂ => Q t.inner)
    (fun z : ((Fin p → (Fin m → F)) × PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) ×
      NonForcedParam F (a₂ + p)) × RandTape r₂ => Q z.2)
    (fun _ => Iff.rfl)]
  exact eventProb_snd Q

/-- Step 2's "`t₁ ∈ F − {1, …, a₂+p}`", in the form the curve needs it: the `k+1` node
parameters are pairwise distinct, so the interpolating curve is determined by its node values. -/
def NonDegenerate (a₂ p : ℕ) (t : InnerSample F m r₂ p a₂) : Prop :=
  Set.InjOn (curveCoord (a₂ + p) t.t₁) (Finset.univ : Finset (Fin (a₂ + p + 1)))

/-- The soundness analysis's "`C` consistent with `f^{(j)}`": the curve oracle answers `f^{(j)}`
along the curve. -/
def CurveConsistent (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r) (j : MvPolynomial (Fin m) F)
    (t : InnerSample F m r₂ p a₂) : Prop :=
  ∀ u : F, curveValue V₂ ρ circuit π (t.toComposed R) u =
    MvPolynomial.eval
      (PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (a₂ + p + 1)))
        (curveCoord (a₂ + p) t.t₁)
        (composedCurvePoints V₂ ρ circuit (t.toComposed R)) u) j

/-- On a consistent, nondegenerate curve, the `a₂` values step 6(d) hands `V₂` are exactly
`V₂`'s honest transcript for `f^{(j)}`. -/
theorem curveValue_eq_transcript (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (circuit : RandTape r → Stmt) (π : ComposedProvers F Q m r a₂ p)
    (R : RandTape r) (j : MvPolynomial (Fin m) F) (t : InnerSample F m r₂ p a₂)
    (hcons : CurveConsistent V₂ ρ circuit π R j t) (hnd : NonDegenerate a₂ p t) :
    (fun i : Fin a₂ => curveValue V₂ ρ circuit π (t.toComposed R)
        (curveCoord (a₂ + p) (t.toComposed R).t₁ (Fin.castSucc (Fin.castAdd p i)))) =
      V₂.transcript (circuit R) t.inner j := by
  classical
  funext i
  rw [show (t.toComposed R).t₁ = t.t₁ from rfl, hcons,
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node
      (Finset.univ : Finset (Fin (a₂ + p + 1))) _ _ hnd (Finset.mem_univ _),
    composedCurvePoints, curvePoints_query]
  rfl

/-- **Case 4 of the soundness analysis**: if the curve is consistent with a polynomial `f^{(j)}` of
total degree at most `d` that does not satisfy `𝒞`, the composed verifier accepts with probability
at most `e₂` (on a nondegenerate curve).

`Rest` stands for the other case conditions; the bound does not use them. -/
theorem case4_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] {e₂ : ℝ}
    (V₂ : CircuitVerifier F Stmt m a₂ r₂) (hV₂ : V₂.Spec d e₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (hdeg : j.totalDegree ≤ d)
    (hsat : ¬ V₂.Satisfies (circuit R) j) (Rest : InnerSample F m r₂ p a₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        CurveConsistent V₂ ρ circuit π R j t ∧ NonDegenerate a₂ p t ∧ Rest t) ≤ e₂ := by
  classical
  have hsub : ∀ t : InnerSample F m r₂ p a₂,
      (composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        CurveConsistent V₂ ρ circuit π R j t ∧ NonDegenerate a₂ p t ∧ Rest t) →
      V₂.accept (circuit R) t.inner (V₂.transcript (circuit R) t.inner j) = true := by
    rintro t ⟨hAcc, hcons, hnd, -⟩
    have h6d := hAcc.2.2.2
    rwa [curveValue_eq_transcript V₂ ρ circuit π R j t hcons hnd] at h6d
  refine (Probability.eventProb_mono hsub).trans ?_
  rw [eventProb_inner
    (fun R₂ : RandTape r₂ => V₂.accept (circuit R) R₂ (V₂.transcript (circuit R) R₂ j) = true)]
  exact hV₂.soundness (circuit R) j hdeg hsat

/-! ## Case 3: a block oracle unexplained by `f^{(j)}`

The third case of the soundness analysis — "*`C` consistent with `f^{(j)}` and there exists an `i`
such that `f^{(j)}` is not an extension of any `f_i^{(jᵢ)}`: the acceptance probability is bounded
by the probability that `f^{(j)}(xᵢ) = fᵢ(xᵢ)`, which is at most `ρ²`*".

On a consistent nondegenerate curve, step 6(a) forces `fᵢ(xᵢ) = f^{(j)}(ρᵢ(xᵢ))`, and
`BlockProjection.eval_pullback` rewrites the right-hand side as `(f^{(j)} ∘ ρᵢ)(xᵢ)`.  That is an
event in the single uniform point `xᵢ` alone, so its probability is by definition the agreement
fraction of `fᵢ` with `ρᵢ*f^{(j)}` — which is below `ρ²` precisely because `ρᵢ*f^{(j)}` is off
`fᵢ`'s `ρ²`-heavy list. -/

omit [Field F] in
/-- Marginalization onto the first factor of a product. -/
theorem eventProb_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (Q : A → Prop) :
    Probability.eventProb (fun z : A × B => Q z.1) = Probability.eventProb Q := by
  classical
  rw [Probability.eventProb_equiv (Equiv.prodComm A B) (fun z : A × B => Q z.1)
    (fun z : B × A => Q z.2) (fun _ => Iff.rfl)]
  exact eventProb_snd Q

omit [Field F] in
/-- Marginalization onto one coordinate of a uniform tuple. -/
theorem eventProb_pi_apply {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (i : ι) (E : X → Prop) :
    Probability.eventProb (fun f : ι → X => E (f i)) = Probability.eventProb E := by
  classical
  rw [Probability.eventProb_equiv (Equiv.funSplitAt i X) (fun f : ι → X => E (f i))
    (fun z : X × ({j : ι // j ≠ i} → X) => E z.1) (fun _ => Iff.rfl)]
  exact eventProb_fst E

/-- `InnerSample` with the block points isolated as the second factor. -/
def innerSampleAnchorsEquiv (F : Type) [Field F] (m r₂ p a₂ : ℕ) :
    InnerSample F m r₂ p a₂ ≃
      (RandTape r₂ × PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) × NonForcedParam F (a₂ + p)) ×
        (Fin p → (Fin m → F)) where
  toFun t := ((t.inner, t.plane, t.coords, ⟨t.t₁, t.t₁_nonForced⟩), t.anchors)
  invFun z := ⟨z.1.1, z.2, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An event depending on the sample only through the block points. -/
theorem eventProb_anchors [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] (E : (Fin p → (Fin m → F)) → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ => E t.anchors) = Probability.eventProb E := by
  classical
  rw [Probability.eventProb_equiv (innerSampleAnchorsEquiv F m r₂ p a₂)
    (fun t : InnerSample F m r₂ p a₂ => E t.anchors)
    (fun z : (RandTape r₂ × PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) ×
      NonForcedParam F (a₂ + p)) × (Fin p → (Fin m → F)) => E z.2)
    (fun _ => Iff.rfl)]
  exact eventProb_snd E

/-- An event depending on the sample only through the `i`-th block point `xᵢ`, which is uniform
on `F^m`. -/
theorem eventProb_anchor [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))] (i : Fin p) (E : (Fin m → F) → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ => E (t.anchors i)) = Probability.eventProb E :=
  (eventProb_anchors  (fun a => E (a i))).trans (eventProb_pi_apply i E)

/-- On a consistent nondegenerate curve, the curve's value at the `i`-th block node is
`f^{(j)}` pulled back along `ρᵢ` and evaluated at `xᵢ`. -/
theorem curveValue_eq_pullback (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (circuit : RandTape r → Stmt) (π : ComposedProvers F Q m r a₂ p)
    (R : RandTape r) (j : MvPolynomial (Fin m) F) (t : InnerSample F m r₂ p a₂)
    (hcons : CurveConsistent V₂ ρ circuit π R j t) (hnd : NonDegenerate a₂ p t) (i : Fin p) :
    curveValue V₂ ρ circuit π (t.toComposed R)
        (curveCoord (a₂ + p) (t.toComposed R).t₁ (Fin.castSucc (Fin.natAdd a₂ i))) =
      MvPolynomial.eval (t.anchors i) (ρ.pullback i j) := by
  classical
  rw [show (t.toComposed R).t₁ = t.t₁ from rfl, hcons,
    PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node
      (Finset.univ : Finset (Fin (a₂ + p + 1))) _ _ hnd (Finset.mem_univ _),
    composedCurvePoints, curvePoints_block]
  exact (ρ.eval_pullback i j (t.anchors i)).symm

/-- Off the heavy list, the agreement fraction is below the heaviness threshold. -/
theorem agreementFraction_le_of_notMem_heavyList [Fintype F] [DecidableEq F]
    {f : (Fin m → F) → F} {γ : ℝ} {L : Finset (MvPolynomial (Fin m) F)}
    (hL : PCP.HarshaSudan.IsHeavyList f d γ L) {P : MvPolynomial (Fin m) F}
    (hdeg : P.totalDegree ≤ d) (hP : P ∉ L) :
    PCP.HarshaSudan.agreementFraction f P ≤ γ := by
  have hiff := hL P
  have hnot : ¬ (P.totalDegree ≤ d ∧ γ ≤ PCP.HarshaSudan.agreementFraction f P) := fun h => hP (hiff.2 h)
  have : ¬ (γ ≤ PCP.HarshaSudan.agreementFraction f P) := fun h => hnot ⟨hdeg, h⟩
  linarith [not_le.mp this]

/-- **Case 3 of the soundness analysis**: if `f^{(j)}` pulled back along `ρᵢ` is off the
`ρ²`-heavy list of the `i`-th block oracle, the composed verifier accepts with probability at
most `ρ²`. -/
theorem case3_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (i : Fin p) (rho : ℝ)
    (hagree : PCP.HarshaSudan.agreementFraction (π.block i (question R i)) (ρ.pullback i j) ≤ rho ^ 2)
    (Rest : InnerSample F m r₂ p a₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        CurveConsistent V₂ ρ circuit π R j t ∧ NonDegenerate a₂ p t ∧ Rest t) ≤ rho ^ 2 := by
  classical
  have hsub : ∀ t : InnerSample F m r₂ p a₂,
      (composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        CurveConsistent V₂ ρ circuit π R j t ∧ NonDegenerate a₂ p t ∧ Rest t) →
      π.block i (question R i) (t.anchors i) =
        MvPolynomial.eval (t.anchors i) (ρ.pullback i j) := by
    rintro t ⟨hAcc, hcons, hnd, -⟩
    have h6a := hAcc.1 i
    rwa [curveValue_eq_pullback V₂ ρ circuit π R j t hcons hnd i] at h6a
  refine (Probability.eventProb_mono hsub).trans ?_
  rw [eventProb_anchor  i
    (fun x => π.block i (question R i) x = MvPolynomial.eval x (ρ.pullback i j))]
  exact hagree

/-! ## Case 5: all checks pass

The fifth case of the soundness analysis — "*`C` consistent with `f^{(j)}`; `∀i ∃jᵢ` s.t. `f^{(j)}`
extends `f_i^{(jᵢ)}`; and `f^{(j)}` satisfies `𝒞`.  In this case `π₁, …, π_p` cause `V₁` to accept
with probability at least `(ρ²)^p`.  Inverting this probability we find that this case occurs with
probability at most `(2/ρ²)^p e_R`*".

"Inverting" hides where the randomness is.  The two conditions that name this case — `f^{(j)}`
heavy for every block oracle, and `f^{(j)}` satisfying `𝒞` — depend only on `R` and `j`, not on
the inner sample `t`.  So either they fail, and the case event is empty; or they hold, and they
force a lower bound on `e_R`, against which the trivial bound `Pr ≤ 1` already suffices.  That is
`case5_le`.

The lower bound itself is `decodedProver_accept_ge`: the decoded prover picks a uniform element
of each heavy list, and one particular tuple of picks — namely `(ρᵢ*f^{(j)})ᵢ` — already makes
`V₁` accept, so the acceptance probability is at least `∏ᵢ 1/|Lᵢ| ≥ (ρ²/2)^p` by Proposition 4.

**`PCP/HarshaSudan/ERRATA.md` E215.**  The paper writes that lower bound as `(ρ²)^p`.  It is
`(ρ²/2)^p`: the decoder picks uniformly from a list of size up to `2/ρ²`, so each coordinate
contributes `1/|Lᵢ| ≥ ρ²/2`, not `ρ²`.  The next clause of the paper inverts to `(2/ρ²)^p e_R`,
which is the inverse of `(ρ²/2)^p` and not of `(ρ²)^p`, so the bound carried forward is correct
and nothing downstream changes. -/

omit [Field F] in
/-- A single sample point of a finite uniform space has probability at least `1/|Ω|`. -/
theorem eventProb_ge_inv_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (ω₀ : Ω) (h : E ω₀) :
    1 / (Fintype.card Ω : ℝ) ≤ Probability.eventProb E := by
  classical
  have hsum : (1 : ℝ) ≤ ∑ ω : Ω, (if E ω then (1 : ℝ) else 0) := by
    have hnonneg : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ (if E ω then (1 : ℝ) else 0) := by
      intro ω _
      by_cases hE : E ω <;> simp [hE]
    have := Finset.single_le_sum (f := fun ω : Ω => if E ω then (1 : ℝ) else 0)
      hnonneg (Finset.mem_univ ω₀)
    simpa [h] using this
  have hcardpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have hpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨ω₀⟩
    exact_mod_cast hpos
  change 1 / (Fintype.card Ω : ℝ) ≤ Probability.avg (fun ω : Ω => if E ω then (1 : ℝ) else 0)
  unfold Probability.avg
  gcongr

/-- The decoder's choice space has `∏ᵢ |Lᵢ|` points. -/
theorem card_heavyChoices (L : Fin p → Finset (MvPolynomial (Fin m) F)) :
    (Fintype.card ((i : Fin p) → {x // x ∈ L i}) : ℝ) = ∏ i : Fin p, ((L i).card : ℝ) := by
  classical
  have hnat : Fintype.card ((i : Fin p) → {x // x ∈ L i}) = ∏ i : Fin p, (L i).card := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => Fintype.card_coe (L i)
  rw [hnat, Nat.cast_prod]

/-- **The lower bound behind the fifth case** (`PCP/HarshaSudan/ERRATA.md` E215: `(ρ²/2)^p`, not `(ρ²)^p`).

The decoded prover picks a uniform element of each block oracle's heavy list.  One particular
tuple of picks — the one this case names — already makes `V₁` accept, so the acceptance
probability is at least `∏ᵢ 1/|Lᵢ|`, and each `|Lᵢ| ≤ 2/ρ²` by Proposition 4. -/
theorem decodedProver_accept_ge {A : Type*}
    (L : Fin p → Finset (MvPolynomial (Fin m) F))
    (decode : Fin p → MvPolynomial (Fin m) F → A) (acc : (Fin p → A) → Bool)
    (good : Fin p → MvPolynomial (Fin m) F) (hgood : ∀ i, good i ∈ L i)
    (hacc : acc (fun i => decode i (good i)) = true)
    (rho : ℝ) (hrho : 0 < rho) (hcard : ∀ i, ((L i).card : ℝ) ≤ 2 / rho ^ 2) :
    (rho ^ 2 / 2) ^ p ≤
      Probability.eventProb (fun c : (i : Fin p) → {x // x ∈ L i} =>
        acc (fun i => decode i (c i)) = true) := by
  classical
  have hbound := eventProb_ge_inv_card
    (fun c : (i : Fin p) → {x // x ∈ L i} => acc (fun i => decode i (c i)) = true)
    (fun i => ⟨good i, hgood i⟩) (by simpa using hacc)
  refine le_trans ?_ hbound
  -- `1/|choices| = ∏ 1/|Lᵢ| ≥ (ρ²/2)^p`
  rw [card_heavyChoices L]
  have hprod : ∏ _i : Fin p, (2 / rho ^ 2 : ℝ) = (2 / rho ^ 2) ^ p := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let c : NNReal := ⟨2 / rho ^ 2, (div_pos (by norm_num) (pow_pos hrho 2)).le⟩
  have hc (i : Fin p) : ((L i).card : NNReal) ≤ c := by exact_mod_cast hcard i
  have hleNN : ∏ i : Fin p, ((L i).card : NNReal) ≤ c ^ p := by
    calc
      ∏ i : Fin p, ((L i).card : NNReal) ≤ ∏ _i : Fin p, c :=
        Finset.prod_le_prod (s := Finset.univ) fun i _ => hc i
      _ = c ^ p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle : ∏ i : Fin p, ((L i).card : ℝ) ≤ (2 / rho ^ 2) ^ p := by
    exact_mod_cast hleNN
  have hpos : (0 : ℝ) < (2 / rho ^ 2) ^ p :=
    pow_pos (div_pos (by norm_num) (pow_pos hrho 2)) p
  have hrewrite : (rho ^ 2 / 2) ^ p = 1 / (2 / rho ^ 2) ^ p := by
    rw [one_div, ← inv_pow, inv_div]
  rw [hrewrite]
  -- every heavy list is nonempty, since `good i` lies in it
  have hcardpos : (0 : ℝ) < ∏ i : Fin p, ((L i).card : ℝ) := by
    refine Finset.prod_pos fun i _ => ?_
    have hne : 0 < (L i).card := Finset.card_pos.mpr ⟨good i, hgood i⟩
    exact_mod_cast hne
  exact one_div_le_one_div_of_le hcardpos hle

/-- **Case 5 of the soundness analysis**: the case's own two conditions are independent of
the inner sample, so either the event is empty or they force `e_R ≥ (ρ²/2)^p`, against which the
trivial bound suffices.  This is exactly what the paper's "inverting this probability" does. -/
theorem case5_le [Fintype F] [DecidableEq F] [Nonempty F]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (rho eR : ℝ) (hrho : 0 < rho) (heR : 0 ≤ eR) (Heavy Sat : Prop)
    (hinvert : Heavy → Sat → (rho ^ 2 / 2) ^ p ≤ eR)
    (Rest : InnerSample F m r₂ p a₂ → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Heavy ∧ Sat ∧ Rest t) ≤
      (2 / rho ^ 2) ^ p * eR := by
  classical
  by_cases h : Heavy ∧ Sat
  · -- the conditions hold: they invert to a lower bound on `e_R`
    have hlow := hinvert h.1 h.2
    have hpos : (0 : ℝ) < (2 / rho ^ 2) ^ p :=
      pow_pos (div_pos (by norm_num) (pow_pos hrho 2)) p
    have hone : (2 / rho ^ 2) ^ p * (rho ^ 2 / 2) ^ p = 1 := by
      rw [← mul_pow]
      have : (2 / rho ^ 2) * (rho ^ 2 / 2) = 1 := by
        field_simp
      rw [this, one_pow]
    have hge : (1 : ℝ) ≤ (2 / rho ^ 2) ^ p * eR := by
      calc (1 : ℝ) = (2 / rho ^ 2) ^ p * (rho ^ 2 / 2) ^ p := hone.symm
        _ ≤ (2 / rho ^ 2) ^ p * eR := mul_le_mul_of_nonneg_left hlow hpos.le
    exact (Probability.eventProb_le_one _).trans hge
  · -- the conditions fail: the event is empty
    have hempty : ∀ t : InnerSample F m r₂ p a₂,
        (composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Heavy ∧ Sat ∧ Rest t) →
        False := by
      rintro t ⟨-, hH, hS, -⟩
      exact h ⟨hH, hS⟩
    have hzero : Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
        composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Heavy ∧ Sat ∧ Rest t) = 0 := by
      have := Probability.eventProb_mono hempty
      have hnn := Probability.eventProb_nonneg (fun t : InnerSample F m r₂ p a₂ =>
        composedAccept V₂ ρ question circuit π (t.toComposed R) ∧ Heavy ∧ Sat ∧ Rest t)
      have hf : Probability.eventProb (fun _ : InnerSample F m r₂ p a₂ => False) = 0 := Probability.eventProb_false
      linarith [this, hnn, hf.le, hf.ge]
    rw [hzero]
    exact mul_nonneg (pow_nonneg (div_nonneg (by norm_num) (sq_nonneg rho)) p) heR

/-- **Case 5's two halves, chained.**  Proves `case5_le`'s `hinvert` from
`decodedProver_accept_ge`, with `e_R` instantiated as the decoded prover's acceptance
probability — which is what the paper means by `e_R`.

The one input is `harith`: that `V₁` accepts the answers decoded
from `f^{(j)}`.  That is precisely the content of "*`f^{(j)}` satisfies `𝒞`" — `𝒞` *is* `V₁`'s
decision predicate, arithmetized (step 1, "generate questions `q₁, …, q_p` and circuit
`𝒞` … according to the verifier `V₁`").  Supplying it means relating `CircuitVerifier.Satisfies`
to the outer verdict, which is a property of `V₁`'s arithmetization rather than of this argument
(see `exists_cubeCircuit_block_harith`). -/
theorem invert_of_heavy_and_sat {A : Type*}
    (L : Fin p → Finset (MvPolynomial (Fin m) F))
    (decode : Fin p → MvPolynomial (Fin m) F → A) (acc : (Fin p → A) → Bool)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p) (j : MvPolynomial (Fin m) F)
    (rho : ℝ) (hrho : 0 < rho) (hcard : ∀ i, ((L i).card : ℝ) ≤ 2 / rho ^ 2)
    (hheavy : ∀ i, ρ.pullback i j ∈ L i)
    (harith : acc (fun i => decode i (ρ.pullback i j)) = true) :
    (rho ^ 2 / 2) ^ p ≤
      Probability.eventProb (fun c : (i : Fin p) → {x // x ∈ L i} =>
        acc (fun i => decode i (c i)) = true) :=
  decodedProver_accept_ge L decode acc (fun i => ρ.pullback i j) hheavy harith rho hrho hcard

/-! ## Case 1: the low-degree test off the heavy list

The first case of the soundness analysis — "*`f(x+t₁y) ≠ f^{(j)}(x+t₁y)` for any `j`: in this case
the low degree test accepts with probability at most `ρ`, provided `q ≥ c₀((d+1)/ρ)^{c₁}`, where
`c₀, c₁` are as given by Theorem 17*".

Step 6(c) is that low-degree test: it checks the point oracle against the plane oracle's
polynomial at the sampled parameters.  So the case event is contained in
`PCP.HarshaSudan.outsideListAccepts` — "the point is off every heavy polynomial, and the test
accepts anyway" — and its probability is Theorem 17's conclusion verbatim.

`hldt` is that conclusion.  It is supplied by `Certificate.exists_planePointCertificate`, i.e. by
Harsha–Sudan Theorem 11 and the Johnson bound — the same low-degree test `lemma4` uses, which is
why Appendix B is run here against the plane–point test rather than Arora–Sudan's line–point
Theorem 1. -/

/-- `InnerSample` with the plane and its parameters isolated as the second factor. -/
def innerSamplePlaneEquiv (F : Type) [Field F] (m r₂ p a₂ : ℕ) :
    InnerSample F m r₂ p a₂ ≃
      (RandTape r₂ × (Fin p → (Fin m → F)) × NonForcedParam F (a₂ + p)) ×
        (PCP.HarshaSudan.HSPlane F m × (Fin 2 → F)) where
  toFun t := ((t.inner, t.anchors, ⟨t.t₁, t.t₁_nonForced⟩), (t.plane, t.coords))
  invFun z := ⟨z.1.1, z.1.2.1, z.2.1, z.2.2, z.1.2.2.1, z.1.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An event depending on the sample only through the plane and its parameters — which are
jointly uniform, so this is the plane–point test's own sample space. -/
theorem eventProb_plane [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (E : PCP.HarshaSudan.HSPlane F m × (Fin 2 → F) → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ => E (t.plane, t.coords)) =
      Probability.eventProb E := by
  classical
  rw [Probability.eventProb_equiv (innerSamplePlaneEquiv F m r₂ p a₂)
    (fun t : InnerSample F m r₂ p a₂ => E (t.plane, t.coords))
    (fun z : (RandTape r₂ × (Fin p → (Fin m → F)) × NonForcedParam F (a₂ + p)) ×
      (PCP.HarshaSudan.HSPlane F m × (Fin 2 → F)) => E z.2)
    (fun _ => Iff.rfl)]
  exact eventProb_snd E

/-- **Case 1 of the soundness analysis**: when the tested point is explained by no polynomial of
the list `L`, acceptance is contained in the plane–point test's off-list acceptance event, so its
probability is at most `δ` whenever Theorem 17's bound `hldt` holds with `δ`. -/
theorem case1_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (L : Finset (MvPolynomial (Fin m) F)) (delta : ℝ)
    (hldt : Probability.eventProb
      (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) L) ≤ delta) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
      composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        ∀ j ∈ L, ¬ (π.point R (t.toComposed R).ldtPoint =
          MvPolynomial.eval ((t.toComposed R).ldtPoint) j)) ≤ delta := by
  classical
  have hsub : ∀ t : InnerSample F m r₂ p a₂,
      (composedAccept V₂ ρ question circuit π (t.toComposed R) ∧
        ∀ j ∈ L, ¬ (π.point R (t.toComposed R).ldtPoint =
          MvPolynomial.eval ((t.toComposed R).ldtPoint) j)) →
      PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) L (t.plane, t.coords) := by
    rintro t ⟨hAcc, hoff⟩
    exact ⟨hoff, hAcc.2.2.1.symm⟩
  refine (Probability.eventProb_mono hsub).trans ?_
  rw [eventProb_plane  (p := p)
    (PCP.HarshaSudan.outsideListAccepts (π.point R) (π.planes R) L)]
  exact hldt

/-! ## Case 2: the curve inconsistent with `f^{(j)}`

The second case of the soundness analysis — "*`C` not consistent with `f^{(j)}`: the acceptance
probability is upper bounded by the probability that `C(t₁) = f^{(j)}(x+t₁y)`, which is at most
`kd/(|F|−k)`*".

**A modelling requirement this case forces.**  For the bound to be true at all, `π_curves` must be
queried on the curve alone.  If the prover also saw the anchor parameter `t₁`, then step 6(b)
would be trivially satisfiable: knowing `t₁` and `C`, a prover can answer with any polynomial
taking the value `f^{(j)}(C(t₁))` at `t₁`, and no root count applies.  The paper is explicit that
the query is `(R, k, C)`, and `curves` takes the curve's `m` coordinate polynomials and nothing
else.

**What is proved here** is the root count: for a fixed curve and prover answer, two distinct
univariate polynomials of degree at most `kd` agree at a uniform parameter with probability at
most `kd/q`.

The conditioning step is proved in `PCP.HarshaSudan.AroraSudan.CurveReparam`. The curve `C`
still depends on `t₁` — `t₁` is the node at which `C` is pinned to the tested point — so `t₁`
cannot simply be treated as free with `C` held fixed, which is what the paper does without
comment.  The fix is a change of variables: with the forced points fixed, the map `(t₁, w) ↦ C`
sending a parameter and a point to the curve through the forced points with `C(t₁) = w` has fibres
`{(t, C(t)) : t not forced}`, all of size `q − k`; and `w = ℘(coords)` is uniform for uniform `℘`
by `PCP.HarshaSudan.eventProb_pointAt`.  So conditioned on `C`, the parameter `t₁` is uniform on
the non-forced values, and the root count applies.

The identity at the heart of that change of variables is
`ppcptoInterpolatingCoordinatePolynomial_reparam`: the curve pinned to `w` at `t₁` is the curve
pinned at a second non-forced parameter `t₀` to its own value there.  So the curve can be
reparameterized by that value `v`, in which presentation it does not depend on `t₁` at all.

The averaging step uses the fact that `w ↦ Φ(t₁,w)(t₀)` is a bijection of `F^m` for each `t₁`,
which `PCP.MRAlmostLinear.PpcptoRandomCurve.ppcptoAnchorCurve_eq_smul_add_indexed` gives (its
scaling factor is a Lagrange basis value at a non-forced parameter, hence nonzero, and
`avg_randomAnchorCurve_eq` states this as an averaging identity) — followed by the Fubini swap
that puts `v` outside and `t₁` inside, and then `univariate_agree_eventProb_le` at fixed `v`.
The theorem `case2_le` combines these steps; its hypotheses are injectivity of the forced
coordinates and the degree bounds on the curve answers and the candidate polynomial. -/

/-- `F` as the one-coordinate grid over the full field, which is the sample space
`PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid` is stated on. -/
def fieldGridEquiv (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    F ≃ (Fin 1 → ((Finset.univ : Finset F) : Type _)) :=
  (Equiv.subtypeUnivEquiv (fun x : F => Finset.mem_univ x)).symm.trans
    (Equiv.funUnique (Fin 1) _).symm

/-- **The root count behind case 2.**  Two distinct univariate polynomials of degree at most `D`
agree at a uniformly random point of `F` with probability at most `D/|F|`.

At `D = kd` this is case 2's bound, for a parameter uniform on all of `F`; the paper's
`kd/(|F|−k)` is the same count for `t₁` uniform off the `k` forced nodes. -/
theorem univariate_agree_eventProb_le [Fintype F] [DecidableEq F] {D : ℕ}
    (g h : MvPolynomial (Fin 1) F) (hne : g ≠ h)
    (hg : g.totalDegree ≤ D) (hh : h.totalDegree ≤ D) :
    Probability.eventProb (fun t : F => MvPolynomial.eval (fun _ : Fin 1 => t) g =
        MvPolynomial.eval (fun _ : Fin 1 => t) h) ≤
      (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hgrid := PCP.mvPolynomial_agree_eventProb_le_degree_div_card_grid
    (K := F) (n := 1) (d := D) (Finset.univ : Finset F) Finset.univ_nonempty g h hne hg hh
  rw [Finset.card_univ] at hgrid
  refine le_trans (le_of_eq ?_) hgrid
  refine Probability.eventProb_equiv (fieldGridEquiv F) _ _ ?_
  intro t
  rfl

end Composition

end

end AroraSudan
end
end PCP.HarshaSudan
