import Hardness.HastadKhot.Basic.Test
import Hardness.HastadKhot.Folding

/-!
# Soundness of the basic test: the Fourier expansion

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, §3.1,
Lemma 3.2 (soundness of the basic test).

The paper's soundness argument for the basic test starts by fixing `U`, `W`, `f'` and `g'` and
computing

```
E_{f,g} [ B(h) B(g) A(f) ]  =  ∑_β  B̂_β²  Â_{π₂(β)}  χ_β(f' ∧ g')
```

(the display `(equ1)` of Håstad–Khot, after using `χ_{α₁}χ_{α₂} = χ_{α₁ Δ α₂}`, the projection
lemma `χ_β(f ∘ π) = χ_{π₂(β)}(f)` of §2.3, and the fact `E_f[χ_α(f)] = [α = ∅]`).  This file
proves that identity (`basicTest_inner_expansion`) from an orthogonality-collapse lemma, and then
the remaining steps of the argument at a fixed pair `(U, W)`: the relation `Pr[accept] = (1 + δ)/2`
(`acceptProb_eq`), the `g'` and `f'` averages, and the bound `(eq pi sum)` on the bias
(`abs_bias_le`, and `abs_bias_le_folded_two_pow` for folded tables).

## Encoding, and why `L`, `R`, `π` are abstract

`L` and `R` are the two *assignment spaces*: in the paper's notation `L = {−1,1}^U` and
`R = {−1,1}^W`.  A table is then `A : BoolCube L → Bool`, a `±1` value for every query function
`f : L → {−1,1}`, and characters are indexed by `Finset L`, `Finset R`, i.e. by *sets of
assignments*, as in the paper.  The projection is an arbitrary map `π : R → L`.

Both abstractions generalise the paper's setting: put `L := BoolCube U`, `R := BoolCube W` and
`π := proj ι` for an inclusion `ι : U → W`, and every statement below reads as in Håstad–Khot.
They make the analysis composable with a `Games.ProjectionGame`, whose answer spaces are
arbitrary finite types and whose projection `G.proj x y : B → A` is an arbitrary function.  In
particular, in `Hardness.HastadKhot.TwoProver` the projection is not a coordinate restriction:
`P₁`'s answer is first repaired into a clause-satisfying assignment.  No step of the argument uses
anything about `π` beyond its being a function.

The paper's `±1` product is `BoolCube.mul` (pointwise `xor`) and its `∧` is `andCube` (pointwise
`&&`), because `Boolean.Cube.sgn true = −1`, i.e. logical `true` is `−1`.
-/

namespace Hardness.HastadKhot

open PCP
open scoped BigOperators

noncomputable section

/-! ## An orthogonality collapse -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Orthogonality collapse.**  Averaging a `κ`-indexed combination of characters `χ_{p k}`
against a full Fourier expansion `∑_T d_T χ_T` picks out `d` at the sets `p k`:

`E_x[ (∑_k e_k χ_{p k}(x)) (∑_T d_T χ_T(x)) ] = ∑_k e_k d_{p k}`.

This is the fact `E[χ_α] = [α = ∅]` in the form the soundness analysis uses: it is applied once
with `p = id` (to average over `g`) and once with `p = π₂` (to average over `f`).  The map `p`
need not be injective. -/
theorem avg_sum_chi_mul_sum_chi {κ : Type*} [Fintype κ]
    (e : κ → ℝ) (p : κ → Finset ι) (d : Finset ι → ℝ) :
    Boolean.Cube.avg (ι := ι) (fun x : BoolCube ι =>
        (∑ k : κ, e k * Boolean.Cube.χ (p k) x) * ∑ T : Finset ι, d T * Boolean.Cube.χ T x)
      = ∑ k : κ, e k * d (p k) := by
  classical
  have hpt : ∀ x : BoolCube ι,
      ((∑ k : κ, e k * Boolean.Cube.χ (p k) x) * ∑ T : Finset ι, d T * Boolean.Cube.χ T x)
        = ∑ k : κ, ∑ T : Finset ι, (e k * d T) * (Boolean.Cube.χ (p k) x * Boolean.Cube.χ T x) := by
    intro x
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpt]
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  have hinner : ∀ T : Finset ι,
      Boolean.Cube.avg (ι := ι) (fun x : BoolCube ι => (e k * d T) * (Boolean.Cube.χ (p k) x * Boolean.Cube.χ T x))
        = (e k * d T) * (if p k = T then 1 else 0) := by
    intro T
    rw [PCP.Hastad.Fourier.cube_avg_const_mul, Boolean.Cube.χ_orthonormal]
  simp_rw [hinner]
  simp

/-- The `p = id` case of `avg_sum_chi_mul_sum_chi`: two Fourier expansions on the same cube pair
up coefficientwise. -/
theorem avg_sum_chi_mul_sum_chi_id (e d : Finset ι → ℝ) :
    Boolean.Cube.avg (ι := ι) (fun x : BoolCube ι =>
        (∑ S : Finset ι, e S * Boolean.Cube.χ S x) * ∑ T : Finset ι, d T * Boolean.Cube.χ T x)
      = ∑ S : Finset ι, e S * d S :=
  avg_sum_chi_mul_sum_chi e id d

end

/-! ## The third query as a cube product -/

section ThirdQuery

open PCP

noncomputable section

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Pointwise logical AND of two cube points.  In the paper's `±1` notation (`−1` = true) this is
the function `a ∧ b = (1 + a + b − ab)/2`. -/
def andCube {δ : Type*} (x y : BoolCube δ) : BoolCube δ := fun a => x a && y a

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The verifier's third query, written as a product of cube points:
`h = g · (f ∘ π) · (g' ∧ (f' ∘ π))`. -/
theorem thirdQuery_eq_mul (π : R → L) (f f' : L → Bool) (g g' : R → Bool) :
    thirdQuery π f f' g g'
      = BoolCube.mul g (BoolCube.mul (BoolCube.pullback π f)
          (andCube g' (BoolCube.pullback π f'))) := rfl

omit [Fintype R] [DecidableEq R] in
/-- **The character of the third query factors** (the projection lemma `χ_β(f ∘ π) = χ_{π₂(β)}(f)`
plus multiplicativity):

`χ_β(h) = χ_β(g) · χ_{π₂(β)}(f) · χ_β(g' ∧ f')`. -/
theorem chi_thirdQuery (π : R → L) (β : Finset R)
    (f f' : L → Bool) (g g' : R → Bool) :
    Boolean.Cube.χ β (thirdQuery π f f' g g')
      = Boolean.Cube.χ β g * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f
          * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')) := by
  rw [thirdQuery_eq_mul, PCP.Hastad.Fourier.chi_mul_cube, PCP.Hastad.Fourier.chi_mul_cube,
    PCP.Hastad.Fourier.chi_pullback_parityImage]
  ring

/-! ## The inner expansion `(equ1)` -/

/-- **Håstad–Khot, display `(equ1)` of the proof of Lemma 3.2.**

With `L`, `R`, `f'` and `g'` fixed, averaging the test's `±1` product over the two uniformly
random query functions `f` and `g` collapses onto the diagonal:

`E_{f,g}[ B(h) B(g) A(f) ] = ∑_β B̂_β² Â_{π₂(β)} χ_β(g' ∧ f')`.

The proof is the paper's: expand all three tables in the Fourier basis, factor `χ_β(h)` by
multiplicativity and the projection lemma (`chi_thirdQuery`), and then apply the orthogonality
collapse `avg_sum_chi_mul_sum_chi` twice: once in `g`, forcing `β₁ = β₂`, and once in `f`, forcing
`α = π₂(β₁)`. -/
theorem basicTest_inner_expansion (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f' : L → Bool) (g' : R → Bool) :
    Boolean.Cube.avg (ι := L) (fun f : BoolCube L =>
        Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
          BoolCube.signEval B (thirdQuery π f f' g g') * BoolCube.signEval B g
            * BoolCube.signEval A f))
      = ∑ β : Finset R,
          Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
            * Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)
            * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')) := by
  classical
  set c : BoolCube R := andCube g' (BoolCube.pullback π f') with hc
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval B) with hb
  set a : Finset L → ℝ := Boolean.Cube.fhat (BoolCube.signEval A) with ha
  have hBexp : ∀ x : BoolCube R,
      BoolCube.signEval B x = ∑ T : Finset R, b T * Boolean.Cube.χ T x :=
    fun x => congrFun (Boolean.Cube.fourier_expand (BoolCube.signEval B)) x
  have hAexp : ∀ x : BoolCube L,
      BoolCube.signEval A x = ∑ T : Finset L, a T * Boolean.Cube.χ T x :=
    fun x => congrFun (Boolean.Cube.fourier_expand (BoolCube.signEval A)) x
  -- Average over `g`: the orthogonality collapse forces `β₁ = β₂`.
  have hg : ∀ f : BoolCube L,
      Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
          BoolCube.signEval B (thirdQuery π f f' g g') * BoolCube.signEval B g
            * BoolCube.signEval A f)
        = (∑ β : Finset R,
            (b β ^ 2 * Boolean.Cube.χ β c) * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f)
          * BoolCube.signEval A f := by
    intro f
    rw [PCP.Hastad.Fourier.cube_avg_mul_const]
    congr 1
    have hstep : ∀ g : BoolCube R,
        BoolCube.signEval B (thirdQuery π f f' g g') * BoolCube.signEval B g
          = (∑ β : Finset R,
              (b β * Boolean.Cube.χ β c * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f)
                * Boolean.Cube.χ β g)
            * ∑ T : Finset R, b T * Boolean.Cube.χ T g := by
      intro g
      rw [hBexp (thirdQuery π f f' g g'), hBexp g]
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [chi_thirdQuery]
      ring
    simp_rw [hstep]
    rw [avg_sum_chi_mul_sum_chi_id]
    exact Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hg]
  -- Average over `f`: the second collapse forces `α = π₂(β)`.
  simp_rw [hAexp]
  rw [avg_sum_chi_mul_sum_chi]
  exact Finset.sum_congr rfl fun β _ => by ring

/-! ## Acceptance as a `±1` product -/

/-- The `±1` quantity whose expectation is the paper's `δ`:
`B(h) B(g) A(f) (B(g') ∧ A(f'))`. -/
def testProduct (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : L → Bool) (g g' : R → Bool) : ℝ :=
  BoolCube.signEval B (thirdQuery π f f' g g') * BoolCube.signEval B g
    * BoolCube.signEval A f * Boolean.Cube.sgn (B g' && A f')

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- Acceptance of the basic test is decidable: it is an equation between two `Bool`s. -/
instance instDecidableBasicTestAccepts (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : L → Bool) (g g' : R → Bool) :
    Decidable (BasicTestAccepts π A B f f' g g') :=
  decidable_of_iff
    (B (thirdQuery π f f' g g') = xor (B g) (xor (A f) (B g' && A f'))) Iff.rfl

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The test accepts exactly when the `±1` product is `1`; this is the paper's
"`(1 + B(h)B(g)A(f)(B(g') ∧ A(f')))/2` is `1` if the test accepts and `0` otherwise". -/
theorem basicTestAccepts_iff_testProduct (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : L → Bool) (g g' : R → Bool) :
    BasicTestAccepts π A B f f' g g' ↔ testProduct π A B f f' g g' = 1 := by
  unfold BasicTestAccepts testProduct BoolCube.signEval
  cases hbh : B (thirdQuery π f f' g g') <;> cases hbg : B g <;> cases haf : A f <;>
    cases hand : (B g' && A f') <;> norm_num [hand]

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The `±1` product takes only the values `1` and `−1`. -/
theorem testProduct_eq_one_or_neg_one (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : L → Bool) (g g' : R → Bool) :
    testProduct π A B f f' g g' = 1 ∨ testProduct π A B f f' g g' = -1 := by
  unfold testProduct BoolCube.signEval
  cases hbh : B (thirdQuery π f f' g g') <;> cases hbg : B g <;> cases haf : A f <;>
    cases hand : (B g' && A f') <;> norm_num

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The acceptance indicator of the test equals `(1 + testProduct)/2`. -/
theorem indicator_eq_half_add (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f f' : L → Bool) (g g' : R → Bool) :
    (if BasicTestAccepts π A B f f' g g' then (1 : ℝ) else 0)
      = (1 + testProduct π A B f f' g g') / 2 := by
  by_cases hacc : BasicTestAccepts π A B f f' g g'
  · rw [(basicTestAccepts_iff_testProduct π A B f f' g g').mp hacc]
    simp only [hacc, ite_true]
    norm_num
  · simp only [hacc, ite_false]
    have h1 : testProduct π A B f f' g g' ≠ 1 := fun h =>
      hacc ((basicTestAccepts_iff_testProduct π A B f f' g g').mpr h)
    rcases testProduct_eq_one_or_neg_one π A B f f' g g' with h | h
    · exact absurd h h1
    · rw [h]; norm_num

/-! ## The acceptance probability -/

/-- The acceptance probability of the basic test at a fixed pair `(L, R)`, over the uniform choice
of the four query functions `f, f', g, g'`. -/
def acceptProb (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) : ℝ := by
  classical
  exact
    Boolean.Cube.avg (ι := L) fun f' : BoolCube L =>
      Boolean.Cube.avg (ι := R) fun g' : BoolCube R =>
        Boolean.Cube.avg (ι := L) fun f : BoolCube L =>
          Boolean.Cube.avg (ι := R) fun g : BoolCube R =>
            if BasicTestAccepts π A B f f' g g' then (1 : ℝ) else 0

/-- The paper's `δ`: the expectation of the `±1` product over all four query functions. -/
def bias (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) : ℝ :=
  Boolean.Cube.avg (ι := L) fun f' : BoolCube L =>
    Boolean.Cube.avg (ι := R) fun g' : BoolCube R =>
      Boolean.Cube.avg (ι := L) fun f : BoolCube L =>
        Boolean.Cube.avg (ι := R) fun g : BoolCube R =>
          testProduct π A B f f' g g'

theorem cube_avg_half_add {δ : Type*} [Fintype δ] [DecidableEq δ] (F : BoolCube δ → ℝ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => (1 + F x) / 2)
      = (1 + Boolean.Cube.avg (ι := δ) F) / 2 := by
  have hrw : (fun x : BoolCube δ => (1 + F x) / 2)
      = fun x : BoolCube δ => (2⁻¹ : ℝ) * F x + (2⁻¹ : ℝ) := by
    funext x; ring
  rw [hrw, Boolean.Cube.avg_linear, PCP.Hastad.Fourier.cube_avg_const]
  ring

/-- **Håstad–Khot, display `(eq extra accept)`.**  Acceptance probability and bias are related
by `Pr[accept] = (1 + δ)/2`. -/
theorem acceptProb_eq (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) :
    acceptProb π A B = (1 + bias π A B) / 2 := by
  classical
  unfold acceptProb bias
  simp_rw [indicator_eq_half_add, cube_avg_half_add]

/-- **The bias in Fourier form** — the paper's expression just after `(equ1)`:

`δ = E_{f',g'} [ (∑_β B̂_β² Â_{π₂(β)} χ_β(g' ∧ f')) · (B(g') ∧ A(f')) ]`. -/
theorem bias_eq_beta_sum (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) :
    bias π A B
      = Boolean.Cube.avg (ι := L) fun f' : BoolCube L =>
          Boolean.Cube.avg (ι := R) fun g' : BoolCube R =>
            (∑ β : Finset R,
                Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
                  * Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)
                  * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')))
              * Boolean.Cube.sgn (B g' && A f') := by
  unfold bias testProduct
  refine congrArg (Boolean.Cube.avg (ι := L)) (funext fun f' => ?_)
  refine congrArg (Boolean.Cube.avg (ι := R)) (funext fun g' => ?_)
  rw [← basicTest_inner_expansion π A B f' g']
  simp_rw [PCP.Hastad.Fourier.cube_avg_mul_const]

/-! ## The average over `f'` and `g'` — `(equ2)` and `(eq 4 terms)` -/

/-- The paper's `β' = {y ∈ β : f'(π(y)) is true}`: the part of `β` that the AND with `f' ∘ π`
does not erase. -/
def restrictSet (π : R → L) (f' : L → Bool) (β : Finset R) :
    Finset R :=
  β.filter fun y => f' (π y) = true

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- **Restriction identity.**  `χ_β(g' ∧ (f' ∘ π)) = χ_{β'}(g')`: the coordinates of `β` on which
`f' ∘ π` is false contribute a factor `1`. -/
theorem chi_andCube_pullback (π : R → L) (β : Finset R)
    (f' : L → Bool) (g' : R → Bool) :
    Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f'))
      = Boolean.Cube.χ (restrictSet π f' β) g' := by
  classical
  unfold Boolean.Cube.χ restrictSet andCube BoolCube.pullback
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun y _ => ?_
  cases hf : f' (π y) <;> simp

section CubeHelpers

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- The fact `E[χ_S] = [S = ∅]` for a uniformly random cube point. -/
theorem avg_chi_eq_ite (S : Finset δ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => Boolean.Cube.χ S x) = if S = ∅ then 1 else 0 := by
  by_cases h : S = ∅
  · subst h
    simpa using avg_chi_empty (α := δ)
  · simp only [h, ite_false]
    exact avg_chi_eq_zero_of_nonempty (Finset.nonempty_of_ne_empty h)

/-- `E[χ_S · B] = B̂_S` — the definition of a Fourier coefficient, with the factors in the order
the analysis produces them. -/
theorem avg_chi_mul_signEval (T : BoolCube δ → Bool) (S : Finset δ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => Boolean.Cube.χ S x * BoolCube.signEval T x)
      = Boolean.Cube.fhat (BoolCube.signEval T) S := by
  rw [← PCP.Hastad.Fourier.cube_avg_mul_chi_eq_fhat]
  exact congrArg (Boolean.Cube.avg (ι := δ)) (funext fun x => mul_comm _ _)

/-- Uniform cube average commutes with a `Finset`-indexed sum. -/
theorem cube_avg_finset_sum {κ : Type*} (s : Finset κ) (F : κ → BoolCube δ → ℝ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => ∑ k ∈ s, F k x)
      = ∑ k ∈ s, Boolean.Cube.avg (ι := δ) (F k) := by
  unfold Boolean.Cube.avg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- `E_x[ ∏_{a ∈ T} (1 + sgn(x_a)) ] = 1`: expanding the product over subsets of `T`, only the
empty character has nonzero mean. -/
theorem avg_prod_one_add_sgn (T : Finset δ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => ∏ a ∈ T, (1 + Boolean.Cube.sgn (x a))) = 1 := by
  classical
  have hexp : ∀ x : BoolCube δ,
      (∏ a ∈ T, (1 + Boolean.Cube.sgn (x a))) = ∑ S ∈ T.powerset, Boolean.Cube.χ S x := by
    intro x
    exact (Boolean.Cube.sum_powerset_prod T fun i => Boolean.Cube.sgn (x i)).symm
  simp_rw [hexp]
  rw [cube_avg_finset_sum]
  have hterm : ∀ S ∈ T.powerset,
      Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => Boolean.Cube.χ S x) = if S = ∅ then (1 : ℝ) else 0 :=
    fun S _ => avg_chi_eq_ite S
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T.powerset (∅ : Finset δ) fun _ => (1 : ℝ)]
  simp

/-- The indicator of "`x` is false everywhere on `T`", written as a product. -/
theorem indicator_all_false_eq_prod (T : Finset δ) (x : BoolCube δ) :
    (if ∀ a ∈ T, x a = false then (1 : ℝ) else 0)
      = ∏ a ∈ T, ((1 + Boolean.Cube.sgn (x a)) / 2) := by
  classical
  by_cases h : ∀ a ∈ T, x a = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    symm
    refine Finset.prod_eq_one fun a ha => ?_
    rw [h a ha]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [not_forall] at h
    obtain ⟨a, haT, hax⟩ := h
    have hax' : x a = true := by
      cases hxa : x a
      · exact absurd hxa hax
      · rfl
    symm
    refine Finset.prod_eq_zero haT ?_
    rw [hax']
    norm_num

/-- **The `2^{−|T|}` counting step.**  The probability that a uniformly random point of the cube is
false on every coordinate of `T` is `2^{−|T|}`. -/
theorem avg_indicator_all_false (T : Finset δ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => if ∀ a ∈ T, x a = false then (1 : ℝ) else 0)
      = (1 / 2) ^ T.card := by
  classical
  simp_rw [indicator_all_false_eq_prod]
  have hsplit : ∀ x : BoolCube δ,
      (∏ a ∈ T, ((1 + Boolean.Cube.sgn (x a)) / 2))
        = (1 / 2) ^ T.card * ∏ a ∈ T, (1 + Boolean.Cube.sgn (x a)) := by
    intro x
    rw [Finset.prod_div_distrib, Finset.prod_const, one_div, inv_pow]
    ring
  simp_rw [hsplit]
  rw [PCP.Hastad.Fourier.cube_avg_const_mul, avg_prod_one_add_sgn, mul_one]

/-- The indicator of "`x` agrees with `v` on `T`", written as a product. -/
theorem indicator_agree_eq_prod (T : Finset δ) (v x : BoolCube δ) :
    (if ∀ a ∈ T, x a = v a then (1 : ℝ) else 0)
      = ∏ a ∈ T, ((1 + Boolean.Cube.sgn (x a) * Boolean.Cube.sgn (v a)) / 2) := by
  classical
  by_cases h : ∀ a ∈ T, x a = v a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    symm
    refine Finset.prod_eq_one fun a ha => ?_
    rw [h a ha]
    cases v a <;> norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [not_forall] at h
    obtain ⟨a, haT, hax⟩ := h
    symm
    refine Finset.prod_eq_zero haT ?_
    cases hx : x a <;> cases hv : v a <;> simp_all

/-- **The `2^{−|T|}` counting step, general form.**  The probability that a uniformly random point
of the cube agrees with a prescribed `v` on every coordinate of `T` is `2^{−|T|}`. -/
theorem avg_indicator_agree (T : Finset δ) (v : BoolCube δ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => if ∀ a ∈ T, x a = v a then (1 : ℝ) else 0)
      = (1 / 2) ^ T.card := by
  classical
  simp_rw [indicator_agree_eq_prod]
  have hsplit : ∀ x : BoolCube δ,
      (∏ a ∈ T, ((1 + Boolean.Cube.sgn (x a) * Boolean.Cube.sgn (v a)) / 2))
        = (1 / 2) ^ T.card * ∑ S ∈ T.powerset, Boolean.Cube.χ S x * Boolean.Cube.χ S v := by
    intro x
    have hprod : (∏ a ∈ T, (1 + Boolean.Cube.sgn (x a) * Boolean.Cube.sgn (v a)))
        = ∑ S ∈ T.powerset, Boolean.Cube.χ S x * Boolean.Cube.χ S v := by
      rw [← Boolean.Cube.sum_powerset_prod T fun a => Boolean.Cube.sgn (x a) * Boolean.Cube.sgn (v a)]
      refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.prod_mul_distrib
    rw [Finset.prod_div_distrib, Finset.prod_const, hprod, one_div, inv_pow]
    ring
  simp_rw [hsplit]
  rw [PCP.Hastad.Fourier.cube_avg_const_mul, cube_avg_finset_sum]
  have hterm : ∀ S ∈ T.powerset,
      Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => Boolean.Cube.χ S x * Boolean.Cube.χ S v)
        = (if S = ∅ then (1 : ℝ) else 0) * Boolean.Cube.χ S v := by
    intro S _
    rw [PCP.Hastad.Fourier.cube_avg_mul_const, avg_chi_eq_ite]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_congr rfl (g := fun S => if S = ∅ then Boolean.Cube.χ S v else 0)
    (fun S _ => by split_ifs <;> ring)]
  rw [Finset.sum_ite_eq' T.powerset (∅ : Finset δ) fun S => Boolean.Cube.χ S v]
  simp [Boolean.Cube.χ]

/-- Uniform cube averages are additive. -/
theorem cube_avg_add (F G : BoolCube δ → ℝ) :
    Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => F x + G x)
      = Boolean.Cube.avg (ι := δ) F + Boolean.Cube.avg (ι := δ) G := by
  have h := Boolean.Cube.avg_linear (ι := δ) 1 F G
  simpa using h

/-- `|E[F]| ≤ E[|F|]`. -/
theorem abs_cube_avg_le (F : BoolCube δ → ℝ) :
    |Boolean.Cube.avg (ι := δ) F| ≤ Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => |F x|) := by
  have hneg : Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => -|F x|)
      = -Boolean.Cube.avg (ι := δ) (fun x : BoolCube δ => |F x|) := by
    have h := Boolean.Cube.avg_linear (ι := δ) (-1) (fun x : BoolCube δ => |F x|)
      (fun _ => (0 : ℝ))
    simpa [PCP.Hastad.Fourier.cube_avg_const] using h
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← hneg]
    exact Boolean.Cube.avg_le_avg fun x => neg_abs_le (F x)
  · exact Boolean.Cube.avg_le_avg fun x => le_abs_self (F x)

omit [Fintype δ] [DecidableEq δ] in
/-- A sign-valued table has absolute value `1`. -/
theorem abs_signEval (T : BoolCube δ → Bool) (x : BoolCube δ) :
    |BoolCube.signEval T x| = 1 := by
  unfold BoolCube.signEval
  cases T x <;> norm_num

end CubeHelpers

/-- The paper's `a ∧ b = (1 + a + b − ab)/2` in the `±1` encoding (`−1` is true). -/
theorem sgn_and (p q : Bool) :
    Boolean.Cube.sgn (p && q) = (1 + Boolean.Cube.sgn p + Boolean.Cube.sgn q - Boolean.Cube.sgn p * Boolean.Cube.sgn q) / 2 := by
  cases p <;> cases q <;> norm_num

omit [Fintype L] [DecidableEq L] in
/-- **Håstad–Khot, display `(eq 4 terms)`, evaluated.**  For a fixed `β` and a fixed `f'`, the
average over `g'` of `χ_β(g' ∧ f') (B(g') ∧ A(f'))` is

`( (1 + A(f')) [β' = ∅] + (1 − A(f')) B̂_{β'} ) / 2`,

where `β' = restrictSet π f' β`.  The four terms of `(eq 4 terms)` are the four summands here:
the first and third are `[β' = ∅]` by `avg_chi_eq_ite`, the second and fourth are `B̂_{β'}` by the
definition of a Fourier coefficient. -/
theorem avg_gprime_term (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f' : L → Bool) (β : Finset R) :
    Boolean.Cube.avg (ι := R) (fun g' : BoolCube R =>
        Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')) * Boolean.Cube.sgn (B g' && A f'))
      = ((1 + BoolCube.signEval A f') * (if restrictSet π f' β = ∅ then 1 else 0)
          + (1 - BoolCube.signEval A f')
              * Boolean.Cube.fhat (BoolCube.signEval B) (restrictSet π f' β)) / 2 := by
  classical
  set β' : Finset R := restrictSet π f' β with hβ'
  set a' : ℝ := BoolCube.signEval A f' with ha'
  have hpt : ∀ g' : BoolCube R,
      Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')) * Boolean.Cube.sgn (B g' && A f')
        = (2⁻¹ * (1 + a')) * Boolean.Cube.χ β' g'
            + (2⁻¹ * (1 - a')) * (Boolean.Cube.χ β' g' * BoolCube.signEval B g') := by
    intro g'
    rw [chi_andCube_pullback, sgn_and]
    show _ = (2⁻¹ * (1 + Boolean.Cube.sgn (A f'))) * Boolean.Cube.χ β' g'
      + (2⁻¹ * (1 - Boolean.Cube.sgn (A f'))) * (Boolean.Cube.χ β' g' * Boolean.Cube.sgn (B g'))
    ring
  simp_rw [hpt]
  rw [Boolean.Cube.avg_linear, PCP.Hastad.Fourier.cube_avg_const_mul, avg_chi_eq_ite, avg_chi_mul_signEval]
  ring

/-- **The bias after the `g'` average** — the paper's `(eq 4 terms)` summed over `β`:

`δ = E_{f'} ∑_β B̂_β² Â_{π₂(β)} · ( (1 + A(f')) [β' = ∅] + (1 − A(f')) B̂_{β'} ) / 2`. -/
theorem bias_eq_restrictSet_sum (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) :
    bias π A B
      = Boolean.Cube.avg (ι := L) fun f' : BoolCube L =>
          ∑ β : Finset R,
            (Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
                * Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β))
              * (((1 + BoolCube.signEval A f') * (if restrictSet π f' β = ∅ then 1 else 0)
                    + (1 - BoolCube.signEval A f')
                        * Boolean.Cube.fhat (BoolCube.signEval B) (restrictSet π f' β)) / 2) := by
  classical
  rw [bias_eq_beta_sum]
  refine congrArg (Boolean.Cube.avg (ι := L)) (funext fun f' => ?_)
  have hpt : ∀ g' : BoolCube R,
      (∑ β : Finset R,
          Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
            * Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)
            * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f')))
        * Boolean.Cube.sgn (B g' && A f')
      = ∑ β : Finset R,
          (Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
              * Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β))
            * (Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f'))
                * Boolean.Cube.sgn (B g' && A f')) := by
    intro g'
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hpt]
  rw [PCP.Hastad.Fourier.cube_avg_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [PCP.Hastad.Fourier.cube_avg_const_mul, avg_gprime_term]

/-! ## The `f'` average: the two counting steps -/

/-- The paper's `π(β)`: the *image* of `β` under the projection.  (Not to be confused with the
parity image `π₂(β)`.) -/
def projImage (π : R → L) (β : Finset R) : Finset L :=
  β.image π

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- `β'` is empty exactly when `f'` is false on all of `π(β)`. -/
theorem restrictSet_eq_empty_iff (π : R → L) (f' : L → Bool)
    (β : Finset R) :
    restrictSet π f' β = ∅ ↔ ∀ a ∈ projImage π β, f' a = false := by
  classical
  constructor
  · intro h a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    cases hf : f' (π y) with
    | false => rfl
    | true =>
        exfalso
        have hmem : y ∈ restrictSet π f' β := by
          rw [restrictSet, Finset.mem_filter]
          exact ⟨hy, hf⟩
        rw [h] at hmem
        exact absurd hmem (Finset.notMem_empty y)
  · intro h
    rw [restrictSet, Finset.filter_eq_empty_iff]
    intro y hy
    have hfy : f' (π y) = false :=
      h (π y) (Finset.mem_image_of_mem π hy)
    simp [hfy]

omit [Fintype R] in
/-- **Håstad–Khot: "the probability, over the choice of `f'`, that `β'` is empty is
`2^{−|π(β)|}`".** -/
theorem avg_restrictSet_empty (π : R → L) (β : Finset R) :
    Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
        if restrictSet π f' β = ∅ then (1 : ℝ) else 0)
      = (1 / 2) ^ (projImage π β).card := by
  classical
  have hpt : ∀ f' : BoolCube L,
      (if restrictSet π f' β = ∅ then (1 : ℝ) else 0)
        = if ∀ a ∈ projImage π β, f' a = false then (1 : ℝ) else 0 :=
    fun f' => if_congr (restrictSet_eq_empty_iff π f' β) rfl rfl
  simp_rw [hpt]
  exact avg_indicator_all_false (projImage π β)

/-- The paper's `β ∩ π⁻¹(α)`. -/
def selSet (π : R → L) (β : Finset R) (α : Finset L) :
    Finset R :=
  β.filter fun y => π y ∈ α

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- `β'` depends on `f'` only through `α = {x ∈ π(β) : f'(x) is true}`, and then `β' = β ∩ π⁻¹(α)`.
-/
theorem restrictSet_eq_selSet (π : R → L) (f' : L → Bool)
    (β : Finset R) :
    restrictSet π f' β
      = selSet π β ((projImage π β).filter fun x => f' x = true) := by
  classical
  unfold restrictSet selSet
  refine Finset.filter_congr fun y hy => ?_
  have hmem : π y ∈ projImage π β := Finset.mem_image_of_mem π hy
  simp [Finset.mem_filter, hmem]

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- On subsets of `π(β)`, the assignment `α ↦ β ∩ π⁻¹(α)` is injective. -/
theorem selSet_injOn (π : R → L) (β : Finset R) :
    Set.InjOn (selSet π β) ((projImage π β).powerset : Set (Finset L)) := by
  classical
  intro α₁ h₁ α₂ h₂ heq
  have hsub : ∀ (γ₁ γ₂ : Finset L), γ₁ ⊆ projImage π β →
      selSet π β γ₁ = selSet π β γ₂ → γ₁ ⊆ γ₂ := by
    intro γ₁ γ₂ hγ₁ hsel x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hγ₁ hx)
    have hy1 : y ∈ selSet π β γ₁ := by
      rw [selSet, Finset.mem_filter]
      exact ⟨hy, by rw [hyx]; exact hx⟩
    rw [hsel, selSet, Finset.mem_filter] at hy1
    rw [← hyx]
    exact hy1.2
  have hs₁ : α₁ ⊆ projImage π β := Finset.mem_powerset.mp h₁
  have hs₂ : α₂ ⊆ projImage π β := Finset.mem_powerset.mp h₂
  exact Finset.Subset.antisymm (hsub α₁ α₂ hs₁ heq) (hsub α₂ α₁ hs₂ heq.symm)

omit [Fintype L] in
/-- **Parseval on the selected sets**: since `α ↦ β ∩ π⁻¹(α)` is injective on the subsets of
`π(β)`, the corresponding Fourier weights sum to at most `1`. -/
theorem sum_sq_fhat_selSet_le_one (π : R → L) (B : BoolCube R → Bool)
    (β : Finset R) :
    (∑ α ∈ (projImage π β).powerset,
        Boolean.Cube.fhat (BoolCube.signEval B) (selSet π β α) ^ 2) ≤ 1 := by
  classical
  have himg : (∑ α ∈ (projImage π β).powerset,
      Boolean.Cube.fhat (BoolCube.signEval B) (selSet π β α) ^ 2)
      = ∑ S ∈ (projImage π β).powerset.image (selSet π β),
          Boolean.Cube.fhat (BoolCube.signEval B) S ^ 2 := by
    rw [Finset.sum_image]
    intro α₁ h₁ α₂ h₂ heq
    exact selSet_injOn π β (by simpa using h₁) (by simpa using h₂) heq
  rw [himg, ← PCP.Hastad.Fourier.signEval_parseval (α := R) B]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro S _ _
  exact sq_nonneg _

/-- The elementary identity `2^{−k} √(2^k) = √(2^{−k})`. -/
theorem half_pow_mul_sqrt_two_pow (k : ℕ) :
    (1 / 2 : ℝ) ^ k * Real.sqrt (2 ^ k) = Real.sqrt ((1 / 2 : ℝ) ^ k) := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ k) ^ 2 = 2 ^ k := Real.sq_sqrt hpos.le
  have hspos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr hpos
  have hhalf : Real.sqrt ((1 / 2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ((1 / 2 : ℝ) ^ k) * 2 ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [this, Real.sqrt_one]
  have hgoal : ((1 / 2 : ℝ) ^ k * Real.sqrt (2 ^ k)) * Real.sqrt ((2 : ℝ) ^ k)
      = Real.sqrt ((1 / 2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) := by
    rw [hhalf]
    calc ((1 / 2 : ℝ) ^ k * Real.sqrt (2 ^ k)) * Real.sqrt ((2 : ℝ) ^ k)
        = (1 / 2 : ℝ) ^ k * (Real.sqrt ((2 : ℝ) ^ k) ^ 2) := by ring
      _ = (1 / 2 : ℝ) ^ k * 2 ^ k := by rw [hsq]
      _ = 1 := by rw [← mul_pow]; norm_num
  exact mul_right_cancel₀ (ne_of_gt hspos) hgoal

/-- **Håstad–Khot, display `(eq cs standard)`.**  The Cauchy–Schwarz step: on average over `f'`,
the Fourier coefficient at the restricted set `β'` is at most `2^{−|π(β)|/2}` in absolute value.

The paper's argument, followed here: `β'` depends on `f'` only through
`α = {x ∈ π(β) : f'(x) is true}`, namely `β' = β ∩ π⁻¹(α)`, and `α` is uniform on the subsets of
`π(β)`, so the average equals `2^{−|π(β)|} ∑_{α ⊆ π(β)} |B̂_{β ∩ π⁻¹(α)}|`.  Cauchy–Schwarz bounds
that by `2^{−|π(β)|/2} (∑_{α ⊆ π(β)} B̂²_{β ∩ π⁻¹(α)})^{1/2}`, and the sets `β ∩ π⁻¹(α)` are
pairwise distinct, so Parseval bounds the inner sum by `1`. -/
theorem avg_abs_fhat_restrictSet_le (π : R → L) (B : BoolCube R → Bool)
    (β : Finset R) :
    Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
        |Boolean.Cube.fhat (BoolCube.signEval B) (restrictSet π f' β)|)
      ≤ Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card) := by
  classical
  set T : Finset L := projImage π β with hT
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval B) with hb
  -- Decompose the integrand over the possible values of `α`.
  have hpt : ∀ f' : BoolCube L,
      |b (restrictSet π f' β)|
        = ∑ α ∈ T.powerset,
            |b (selSet π β α)|
              * (if ∀ x ∈ T, f' x = decide (x ∈ α) then (1 : ℝ) else 0) := by
    intro f'
    have hmem : T.filter (fun x => f' x = true) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (T.filter fun x => f' x = true)]
    · have hcond : ∀ x ∈ T, f' x = decide (x ∈ T.filter fun x => f' x = true) := by
        intro x hx
        cases hfx : f' x <;> simp [Finset.mem_filter, hx, hfx]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), mul_one, restrictSet_eq_selSet]
    · intro α hα hne
      have hfalse : ¬ ∀ x ∈ T, f' x = decide (x ∈ α) := by
        intro hcond
        apply hne
        have hsub : α ⊆ T := Finset.mem_powerset.mp hα
        ext x
        constructor
        · intro hx
          have hxT : x ∈ T := hsub hx
          rw [Finset.mem_filter]
          refine ⟨hxT, ?_⟩
          rw [hcond x hxT]
          simp [hx]
        · intro hx
          rw [Finset.mem_filter] at hx
          have := hcond x hx.1
          rw [hx.2] at this
          simpa using this.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse), mul_zero]
    · intro hnot
      exact absurd hmem hnot
  simp_rw [hpt]
  rw [cube_avg_finset_sum]
  have hterm : ∀ α ∈ T.powerset,
      Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
          |b (selSet π β α)| * (if ∀ x ∈ T, f' x = decide (x ∈ α) then (1 : ℝ) else 0))
        = |b (selSet π β α)| * (1 / 2 : ℝ) ^ T.card := by
    intro α _
    rw [PCP.Hastad.Fourier.cube_avg_const_mul]
    congr 1
    exact avg_indicator_agree T (fun x => decide (x ∈ α))
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Cauchy–Schwarz plus Parseval.
  have hcs : (∑ α ∈ T.powerset, |b (selSet π β α)|) ≤ Real.sqrt (2 ^ T.card) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq T.powerset
      (fun α => |b (selSet π β α)|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, sq_abs] at hsq
    have hcard : (T.powerset.card : ℝ) = 2 ^ T.card := by
      rw [Finset.card_powerset]
      norm_num
    have hpar : (∑ α ∈ T.powerset, b (selSet π β α) ^ 2) ≤ 1 :=
      sum_sq_fhat_selSet_le_one π B β
    have hbound : (∑ α ∈ T.powerset, |b (selSet π β α)|) ^ 2 ≤ 2 ^ T.card := by
      refine hsq.trans ?_
      rw [hcard]
      calc (∑ α ∈ T.powerset, b (selSet π β α) ^ 2) * 2 ^ T.card
          ≤ 1 * 2 ^ T.card := by
            refine mul_le_mul_of_nonneg_right hpar (by positivity)
        _ = 2 ^ T.card := by ring
    have hnn : 0 ≤ ∑ α ∈ T.powerset, |b (selSet π β α)| :=
      Finset.sum_nonneg fun α _ => abs_nonneg _
    have := Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_sq hnn] at this
  calc (∑ α ∈ T.powerset, |b (selSet π β α)|) * (1 / 2 : ℝ) ^ T.card
      ≤ Real.sqrt (2 ^ T.card) * (1 / 2 : ℝ) ^ T.card := by
        exact mul_le_mul_of_nonneg_right hcs (by positivity)
    _ = (1 / 2 : ℝ) ^ T.card * Real.sqrt (2 ^ T.card) := by ring
    _ = Real.sqrt ((1 / 2 : ℝ) ^ T.card) := half_pow_mul_sqrt_two_pow T.card

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The pointwise bound behind `(eq pi sum)`: with `a' = ±1`, `0 ≤ I ≤ 1`,

`|((1 + a') I + (1 − a') q)/2| ≤ I + |q|`. -/
theorem abs_four_term_le {a' I q : ℝ} (ha' : |a'| = 1) (hI0 : 0 ≤ I) :
    |((1 + a') * I + (1 - a') * q) / 2| ≤ I + |q| := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha' with h | h
  · subst h
    have : ((1 + (1 : ℝ)) * I + (1 - 1) * q) / 2 = I := by ring
    rw [this, abs_of_nonneg hI0]
    have := abs_nonneg q
    linarith
  · subst h
    have : ((1 + (-1 : ℝ)) * I + (1 - -1) * q) / 2 = q := by ring
    rw [this]
    linarith

/-- **Håstad–Khot, display `(eq pi sum)`, at a fixed `(L, R)`.**  The bias of the basic test is
bounded by

`∑_β B̂_β² |Â_{π₂(β)}| (2^{−|π(β)|} + 2^{−|π(β)|/2})`.

This is the paper's upper bound on the left-hand side of `(eq extra accept)` before the average
over `L` and `R` is taken.  It combines `bias_eq_restrictSet_sum` with the two counting steps
`avg_restrictSet_empty` and `avg_abs_fhat_restrictSet_le`. -/
theorem abs_bias_le (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) :
    |bias π A B|
      ≤ ∑ β : Finset R,
          Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
            * |Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)|
            * ((1 / 2 : ℝ) ^ (projImage π β).card
                + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) := by
  classical
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval B) with hb
  set a : Finset L → ℝ := Boolean.Cube.fhat (BoolCube.signEval A) with ha
  set c : Finset R → ℝ :=
    fun β => b β ^ 2 * a (PCP.Fourier.parityImage π β) with hc
  set D : Finset R → BoolCube L → ℝ :=
    fun β f' => ((1 + BoolCube.signEval A f') * (if restrictSet π f' β = ∅ then 1 else 0)
      + (1 - BoolCube.signEval A f') * b (restrictSet π f' β)) / 2 with hD
  -- the pointwise bound on one term
  have hDbound : ∀ (β : Finset R) (f' : BoolCube L),
      |D β f'| ≤ (if restrictSet π f' β = ∅ then (1 : ℝ) else 0)
        + |b (restrictSet π f' β)| := by
    intro β f'
    refine abs_four_term_le (abs_signEval A f') ?_
    split_ifs <;> norm_num
  -- the average of one term
  have hterm : ∀ β : Finset R,
      Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |D β f'|)
        ≤ (1 / 2 : ℝ) ^ (projImage π β).card
            + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card) := by
    intro β
    have hmono := Boolean.Cube.avg_le_avg (ι := L) (hDbound β)
    refine hmono.trans ?_
    rw [cube_avg_add, avg_restrictSet_empty]
    exact add_le_add le_rfl (avg_abs_fhat_restrictSet_le π B β)
  rw [bias_eq_restrictSet_sum]
  calc
    |Boolean.Cube.avg (ι := L) fun f' : BoolCube L =>
        ∑ β : Finset R, c β * D β f'|
        ≤ Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
            |∑ β : Finset R, c β * D β f'|) := abs_cube_avg_le _
    _ ≤ Boolean.Cube.avg (ι := L) (fun f' : BoolCube L =>
            ∑ β : Finset R, |c β| * |D β f'|) := by
          refine Boolean.Cube.avg_le_avg fun f' => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun β _ => le_of_eq (abs_mul _ _)
    _ = ∑ β : Finset R,
            Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |c β| * |D β f'|) :=
          PCP.Hastad.Fourier.cube_avg_sum _
    _ = ∑ β : Finset R,
            |c β| * Boolean.Cube.avg (ι := L) (fun f' : BoolCube L => |D β f'|) := by
          exact Finset.sum_congr rfl fun β _ => PCP.Hastad.Fourier.cube_avg_const_mul _ _
    _ ≤ ∑ β : Finset R,
            |c β| * ((1 / 2 : ℝ) ^ (projImage π β).card
              + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) := by
          refine Finset.sum_le_sum fun β _ => ?_
          exact mul_le_mul_of_nonneg_left (hterm β) (abs_nonneg _)
    _ = ∑ β : Finset R,
            b β ^ 2 * |a (PCP.Fourier.parityImage π β)|
              * ((1 / 2 : ℝ) ^ (projImage π β).card
                + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          congr 1
          rw [hc]
          rw [abs_mul, abs_of_nonneg (sq_nonneg (b β))]

/-- **The first half of Lemma 3.2 of Håstad–Khot, at a fixed pair `(L, R)`.**

If the verifier accepts with probability `(1 + δ)/2`, then

`δ ≤ ∑_β B̂_β² |Â_{π₂(β)}| (2^{−|π(β)|} + 2^{−|π(β)|/2})`,

which is Håstad–Khot's `(eq extra accept)` combined with `(eq pi sum)`.  The remaining steps of
the paper's proof (discarding the `β` with `|β| ≥ S_δ` using `E_U[|π(β)|⁻¹] ≤ |β|^{-c}`, Håstad's
Lemma 6.9, and reading off the prover strategy) take place after the average over `L` and `R`; they
are carried out in the module `Hardness.HastadKhot.Basic.Soundness`. -/
theorem le_sum_of_acceptProb (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    {δ : ℝ} (h : acceptProb π A B = (1 + δ) / 2) :
    δ ≤ ∑ β : Finset R,
        Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
          * |Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)|
          * ((1 / 2 : ℝ) ^ (projImage π β).card
              + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) := by
  have hbias : bias π A B = δ := by
    rw [acceptProb_eq] at h
    linarith
  calc δ = bias π A B := hbias.symm
    _ ≤ |bias π A B| := le_abs_self _
    _ ≤ _ := abs_bias_le π A B

/-! ## The folded-table corollary

For arbitrary tables, `abs_bias_le` above says nothing: the `β = ∅` term alone contributes
`B̂_∅² · |Â_∅| · (1 + 1)`, which for `A = B ≡ 1` is exactly `2`, so the right-hand side is
`≥ 2 > 1 ≥ |δ|` and the inequality is implied by `|δ| ≤ 1`.

The verifier may assume the tables are folded over true (Håstad–Khot §2.3, and the paragraph
introducing `A_U`, `B_W` in §3), and then `B̂_∅ = 0` (`folded_fhat_empty_eq_zero`; the paper's
lemma that a folded table has Fourier weight only on sets of odd size).  The `β = ∅` term drops
and every surviving `β` is nonempty, which is what the prover-strategy step needs: `P₁`'s strategy
is "pick `β` with probability `B̂_β²`, answer with a uniformly random `y ∈ β`", and that is only
defined for `β ≠ ∅`. -/

/-- The sum in `abs_bias_le` restricted to nonempty `β`, the only sets on which a folded `B` has
Fourier weight. -/
def foldedBetaSum (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool) : ℝ := by
  classical
  exact
    ∑ β ∈ Finset.univ.filter (fun β : Finset R => β.Nonempty),
      Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
        * |Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)|
        * ((1 / 2 : ℝ) ^ (projImage π β).card
            + Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card))

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- A nonempty `β` has nonempty projection, so `|π(β)| ≥ 1`. -/
theorem one_le_card_projImage (π : R → L) {β : Finset R} (hβ : β.Nonempty) :
    1 ≤ (projImage π β).card := by
  classical
  obtain ⟨y, hy⟩ := hβ
  exact Finset.card_pos.mpr ⟨π y, Finset.mem_image_of_mem π hy⟩

/-- **The folded form of `(eq pi sum)`.**  For a table `B` folded over true, only the nonempty
Fourier sets contribute to the bound of `abs_bias_le`. -/
theorem abs_bias_le_folded (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (hB : BoolCube.Folded B) :
    |bias π A B| ≤ foldedBetaSum π A B := by
  classical
  refine (abs_bias_le π A B).trans (le_of_eq ?_)
  symm
  unfold foldedBetaSum
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro β _ hβ
  have hempty : β = ∅ := by
    by_contra hne
    exact hβ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ β, Finset.nonempty_iff_ne_empty.mpr hne⟩)
  subst hempty
  rw [folded_fhat_empty_eq_zero hB]
  ring

/-- **The folded form of the soundness inequality.**  If the basic test accepts the folded pair
`(A, B)` with probability `(1 + δ)/2`, then `δ` is at most the *nonempty-`β`* sum.

Unlike `le_sum_of_acceptProb`, this is not implied by `|δ| ≤ 1`: every term now has
`|π(β)| ≥ 1` (`one_le_card_projImage`), so the geometric factors are `≤ 1/2 + 2^{-1/2} < 1.208`
rather than `= 2`, and the sum ranges only over `β` from which `P₁` can draw an answer. -/
theorem le_foldedBetaSum_of_acceptProb (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (hB : BoolCube.Folded B) {δ : ℝ} (h : acceptProb π A B = (1 + δ) / 2) :
    δ ≤ foldedBetaSum π A B := by
  have hbias : bias π A B = δ := by
    rw [acceptProb_eq] at h
    linarith
  calc δ = bias π A B := hbias.symm
    _ ≤ |bias π A B| := le_abs_self _
    _ ≤ _ := abs_bias_le_folded π A B hB

/-! ### The paper's `2^{1 − |π(β)|/2}` form -/

/-- `t ≤ √t` for `0 ≤ t ≤ 1`. -/
theorem self_le_sqrt_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ Real.sqrt t := by
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have hs1 : Real.sqrt t ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt ht1
  nlinarith [Real.sqrt_nonneg t]

/-- The geometric factor `2^{−k} + 2^{−k/2}` of `(eq pi sum)` is at most the paper's
`2^{1 − k/2}`. -/
theorem geom_factor_le (k : ℕ) :
    (1 / 2 : ℝ) ^ k + Real.sqrt ((1 / 2 : ℝ) ^ k)
      ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ k) := by
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := self_le_sqrt_of_le_one h0 h1
  linarith

/-- **`(eq pi sum)` in the paper's stated form**, for folded `B`:
`|δ| ≤ ∑_{β ≠ ∅} B̂_β² |Â_{π₂(β)}| · 2^{1 − |π(β)|/2}`. -/
theorem abs_bias_le_folded_two_pow (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (hB : BoolCube.Folded B) :
    |bias π A B|
      ≤ ∑ β ∈ Finset.univ.filter (fun β : Finset R => β.Nonempty),
          Boolean.Cube.fhat (BoolCube.signEval B) β ^ 2
            * |Boolean.Cube.fhat (BoolCube.signEval A) (PCP.Fourier.parityImage π β)|
            * (2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage π β).card)) := by
  classical
  refine (abs_bias_le_folded π A B hB).trans ?_
  unfold foldedBetaSum
  refine Finset.sum_le_sum fun β _ => ?_
  refine mul_le_mul_of_nonneg_left (geom_factor_le _) ?_
  exact mul_nonneg (sq_nonneg _) (abs_nonneg _)

end

end ThirdQuery

end Hardness.HastadKhot
