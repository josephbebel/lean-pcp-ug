import Slice.SymmetricGroup.PBiased.Lift
import Slice.SymmetricGroup.NormalizedRepresentation

/-!
# Claim 6.10: the fourth moment of the p-biased lift

Source: Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*, §6.4,
Claim 6.10, which bounds the fourth moment of `f = Σ a_{I,J} 1_{π(I) = J}` on `S_n` by that of
the p-biased lift `g` of `|a|` to the Boolean cube on the `n × n` matrix coordinates.  Both sides
are compared with a sum over configurations: `E_x[g⁴]` from below (the lower half) and `E_π[f⁴]`
from above (the upper half).

The main result is the lower half of the claim (`symmetricGroupPBiasedLift_fourth_moment_ge`,
and `symmetricGroupPBiasedLift_fourth_moment_ge_one_div` at `p = 1/n`).  The paper's estimate is

```text
E_x[g(x)^4] ≥ (1-o(1)) · Σ_{(I_r,J_r) ∈ H} n^{-|I_1 ∪ ⋯ ∪ I_4|} · |a_{I_1,J_1}| ⋯ |a_{I_4,J_4}|,
```

where `H` collects the configurations in which every element of `I_1 ∪ ⋯ ∪ I_4` occurs in at
least two of the `I_r`.

The proof follows the paper, with one simplification.  The paper writes the one-coordinate
moments as `E[χ³] = (1+o(1))σ^{-1}`, `E[χ⁴] = (1+o(1))σ^{-2}` and then needs the counting
identity `4d - h₃ - 2h₄ = 2|∪ I_i|` to convert `σ^{4d-h₃-2h₄}` into `σ^{2|∪I_i|}`.  Working
with the *uncentered* products `∏_l (x_{(I_l,J_l)} - p)` instead of the normalized characters
`χ`, the `σ^{4d}` prefactor never appears: the fourth moment factors as `∏_q μ_{m(q)}` over
matrix coordinates `q`, with `μ_m` the `m`-th central moment of a p-biased bit, and each of
`μ₂, μ₃, μ₄` carries exactly one factor `σ² = p(1-p)`.  So the identity `4d - h₃ - 2h₄ = 2M`
is absorbed into `∏_{q ∈ supp} (μ_{m(q)}/σ²)`, one factor per coordinate of the support.

The file also proves ingredients of the upper half of Claim 6.10, which is assembled in
`Slice.SymmetricGroup.PBiased.LowerMoment`: the expansion of the fourth moment on `S_n` over
configurations, the exact count `(n - M)!` of permutations compatible with a configuration, an
estimate of `(n - m)!/n!` against `n^{-m}`, the degree-one case (where the coefficient array is a
matrix with zero row and column sums), and a crude bound for `n` in a bounded range.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-! ## Central moments of a single p-biased bit -/

/-- The `m`-th central moment `E[(x - p)^m]` of a single p-biased `{0,1}` coordinate. -/
def pBiasedCentralMoment (p : ℝ) (m : ℕ) : ℝ :=
  ∑ b : Bool, (if b then p else 1 - p) * (((if b then (1 : ℝ) else 0) - p) ^ m)

theorem pBiasedCentralMoment_eq (p : ℝ) (m : ℕ) :
    pBiasedCentralMoment p m = p * (1 - p) ^ m + (1 - p) * (-p) ^ m := by
  simp [pBiasedCentralMoment]

@[simp] theorem pBiasedCentralMoment_zero (p : ℝ) : pBiasedCentralMoment p 0 = 1 := by
  rw [pBiasedCentralMoment_eq]; ring

@[simp] theorem pBiasedCentralMoment_one (p : ℝ) : pBiasedCentralMoment p 1 = 0 := by
  rw [pBiasedCentralMoment_eq]; ring

theorem pBiasedCentralMoment_two (p : ℝ) :
    pBiasedCentralMoment p 2 = p * (1 - p) := by
  rw [pBiasedCentralMoment_eq]; ring

theorem pBiasedCentralMoment_three (p : ℝ) :
    pBiasedCentralMoment p 3 = p * (1 - p) * (1 - 2 * p) := by
  rw [pBiasedCentralMoment_eq]; ring

theorem pBiasedCentralMoment_four (p : ℝ) :
    pBiasedCentralMoment p 4 = p * (1 - p) * ((1 - p) ^ 3 + p ^ 3) := by
  rw [pBiasedCentralMoment_eq]; ring

/-- The paper's `σ² · (1 - 3p)`: the uniform lower bound for the central moments of orders
`2, 3, 4`, which is what replaces the counting identity `4d - h₃ - 2h₄ = 2|∪ I_i|`. -/
def pBiasedMomentFloor (p : ℝ) : ℝ := p * (1 - p) * (1 - 3 * p)

theorem pBiasedMomentFloor_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp3 : 3 * p ≤ 1) :
    0 ≤ pBiasedMomentFloor p := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  have h3 : (0 : ℝ) ≤ 1 - 3 * p := by linarith
  exact mul_nonneg (mul_nonneg hp0 h1) h3

/-- Every central moment of order at most `4` is nonnegative once `p ≤ 1/2`.  This is the
paper's "all summands in the above formula are non-negative". -/
theorem pBiasedCentralMoment_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1)
    {m : ℕ} (hm : m ≤ 4) : 0 ≤ pBiasedCentralMoment p m := by
  have h1 : (0 : ℝ) ≤ 1 - p := by linarith
  interval_cases m
  · simp
  · simp
  · rw [pBiasedCentralMoment_two]; positivity
  · rw [pBiasedCentralMoment_three]
    have : (0 : ℝ) ≤ 1 - 2 * p := by linarith
    positivity
  · rw [pBiasedCentralMoment_four]
    have : (0 : ℝ) ≤ (1 - p) ^ 3 + p ^ 3 := by positivity
    positivity

/-- Central moments of order `2 ≤ m ≤ 4` are at least `σ²(1-3p)`. -/
theorem pBiasedMomentFloor_le {p : ℝ} (hp0 : 0 ≤ p) (hp3 : 3 * p ≤ 1)
    {m : ℕ} (h2 : 2 ≤ m) (h4 : m ≤ 4) :
    pBiasedMomentFloor p ≤ pBiasedCentralMoment p m := by
  have hs : (0 : ℝ) ≤ p * (1 - p) := by nlinarith
  have hsp : (0 : ℝ) ≤ p * (1 - p) * p := mul_nonneg hs hp0
  have hsq : (0 : ℝ) ≤ p * (1 - p) * p ^ 2 := mul_nonneg hs (sq_nonneg p)
  interval_cases m
  · rw [pBiasedCentralMoment_two, pBiasedMomentFloor]; nlinarith
  · rw [pBiasedCentralMoment_three, pBiasedMomentFloor]; nlinarith
  · rw [pBiasedCentralMoment_four, pBiasedMomentFloor]; nlinarith

/-! ## The product-measure moment formula -/

/-- The centered value of the cube coordinate `q` at the point `x`. -/
def cubeCentered {N : ℕ} (p : ℝ) (x : Fin N → Bool) (q : Fin N) : ℝ :=
  (if x q then (1 : ℝ) else 0) - p

/-- **Independence of the coordinates.**  Under the p-biased product measure the expectation
of a product of powers of centered coordinates factors into single-coordinate central
moments.  This is the paper's "direct computation". -/
theorem sum_cubeWeight_mul_prod_cubeCentered_pow (N : ℕ) (p : ℝ) (m : Fin N → ℕ) :
    (∑ x : Fin N → Bool, Boolean.MultilinearPoly.cubeWeight N p x *
        ∏ q : Fin N, cubeCentered p x q ^ m q)
      = ∏ q : Fin N, pBiasedCentralMoment p (m q) := by
  classical
  have h : ∀ x : Fin N → Bool,
      Boolean.MultilinearPoly.cubeWeight N p x * ∏ q : Fin N, cubeCentered p x q ^ m q
        = ∏ q : Fin N,
            (fun (q : Fin N) (b : Bool) =>
              (if b then p else 1 - p) * (((if b then (1 : ℝ) else 0) - p) ^ m q)) q (x q) := by
    intro x
    rw [Boolean.MultilinearPoly.cubeWeight, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [h]
  rw [← Fintype.piFinset_univ,
    Finset.sum_prod_piFinset (ι := Fin N) (univ : Finset Bool)
      (fun (q : Fin N) (b : Bool) =>
        (if b then p else 1 - p) * (((if b then (1 : ℝ) else 0) - p) ^ m q))]
  rfl

/-! ## Rewriting an indexed product as a product over coordinate multiplicities -/

/-- A product indexed by an arbitrary finite family of cube coordinates equals the product of
the coordinate values raised to their multiplicities. -/
theorem prod_eq_prod_pow_multiplicity {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin N) (F : Fin N → ℝ) :
    (∏ i : ι, F (v i)) = ∏ q : Fin N, F q ^ #{i | v i = q} := by
  classical
  rw [← Finset.prod_fiberwise (univ : Finset ι) v (fun i => F (v i))]
  refine Finset.prod_congr rfl ?_
  intro q _
  rw [Finset.prod_congr rfl (g := fun _ => F q) ?_, Finset.prod_const]
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-! ## Fourth-moment configurations

A configuration is the paper's `(I_1,…,I_4,J_1,…,J_4)`. -/

/-- A quadruple of source/target tuple pairs, i.e. one term of the expansion of the fourth
power of the lift. -/
abbrev PairConfig (d n : ℕ) : Type :=
  Fin 4 → OrderedTuple d n × OrderedTuple d n

/-- The matrix coordinate `(I_r)_l → (J_r)_l` used by the `l`-th factor of the `r`-th term. -/
def pairConfigCoord {d n : ℕ} (c : PairConfig d n) (rl : Fin 4 × Fin d) : Fin (n * n) :=
  pairCoordinate ((c rl.1).1.1 rl.2) ((c rl.1).2.1 rl.2)

/-- How many of the `4 · d` slots of a configuration carry the matrix coordinate `q`. -/
def pairConfigMult {d n : ℕ} (c : PairConfig d n) (q : Fin (n * n)) : ℕ :=
  #{rl : Fin 4 × Fin d | pairConfigCoord c rl = q}

/-- The union `S(I_1,J_1) ∪ ⋯ ∪ S(I_4,J_4)` of the matrix supports of a configuration. -/
def pairConfigSupport {d n : ℕ} (c : PairConfig d n) : Finset (Fin (n * n)) :=
  {q | pairConfigMult c q ≠ 0}

theorem mem_pairConfigSupport {d n : ℕ} (c : PairConfig d n) (q : Fin (n * n)) :
    q ∈ pairConfigSupport c ↔ pairConfigMult c q ≠ 0 := by
  simp [pairConfigSupport]

/-- Within one of the four terms the `d` coordinates are distinct, so every matrix coordinate
occurs at most once per term and hence at most `4` times overall. -/
theorem pairConfigMult_le_four {d n : ℕ} (c : PairConfig d n) (q : Fin (n * n)) :
    pairConfigMult c q ≤ 4 := by
  classical
  have h : #{rl : Fin 4 × Fin d | pairConfigCoord c rl = q} ≤
      #(univ : Finset (Fin 4)) := by
    refine Finset.card_le_card_of_injOn (fun rl => rl.1) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hx' : pairConfigCoord c x = q :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' : pairConfigCoord c y = q :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hfst : x.1 = y.1 := hxy
    have h1 : pairCoordinate ((c x.1).1.1 x.2) ((c x.1).2.1 x.2) = q := hx'
    have h2 : pairCoordinate ((c y.1).1.1 y.2) ((c y.1).2.1 y.2) = q := hy'
    have key : pairCoordinate ((c x.1).1.1 x.2) ((c x.1).2.1 x.2)
        = pairCoordinate ((c x.1).1.1 y.2) ((c x.1).2.1 y.2) := by
      rw [h1, ← h2, hfst]
    exact Prod.ext_iff.mpr
      ⟨hfst, pairCoordinate_tuple_injective (c x.1).1 (c x.1).2 key⟩
  simpa [pairConfigMult] using h

/-! ## Expanding the fourth moment -/

/-- The fourth power of a finite sum, expanded over quadruples of indices. -/
theorem sum_pow_four_eq_sum_pi {U : Type*} [Fintype U] [DecidableEq U] (z : U → ℝ) :
    (∑ u : U, z u) ^ 4 = ∑ c : Fin 4 → U, ∏ r : Fin 4, z (c r) := by
  classical
  have h := Finset.prod_univ_sum (ι := Fin 4) (κ := fun _ : Fin 4 => U)
    (fun _ => (univ : Finset U)) (fun _ u => z u)
  rw [Fintype.piFinset_univ] at h
  simpa using h

/-- **The expansion of `E_x[g(x)^4]`**: the p-biased fourth moment of the lift equals the sum
over configurations `c` of `∏_r a_{I_r,J_r}` times the product of the central moments
`μ_{m(q)}` of the coordinates.  This is an exact identity, valid for any coefficient array. -/
theorem sum_cubeWeight_mul_symmetricGroupPBiasedLift_pow_four
    {d n : ℕ} (p : ℝ) (a : CoefficientArray d n) :
    (∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) p x *
        symmetricGroupPBiasedLift p a x ^ 4)
      = ∑ c : PairConfig d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
  classical
  set U := OrderedTuple d n × OrderedTuple d n with hU
  have hlift : ∀ x : Fin (n * n) → Bool,
      symmetricGroupPBiasedLift p a x =
        ∑ u : U, a u.1 u.2 *
          ∏ l : Fin d, cubeCentered p x (pairCoordinate (u.1.1 l) (u.2.1 l)) := by
    intro x
    rw [Fintype.sum_prod_type]
    rfl
  have hterm : ∀ (x : Fin (n * n) → Bool) (c : PairConfig d n),
      (∏ r : Fin 4, a (c r).1 (c r).2 *
          ∏ l : Fin d, cubeCentered p x (pairCoordinate ((c r).1.1 l) ((c r).2.1 l)))
        = (∏ r : Fin 4, a (c r).1 (c r).2) *
            ∏ q : Fin (n * n), cubeCentered p x q ^ pairConfigMult c q := by
    intro x c
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Fintype.prod_prod_type
      (f := fun rl : Fin 4 × Fin d =>
        cubeCentered p x (pairCoordinate ((c rl.1).1.1 rl.2) ((c rl.1).2.1 rl.2)))]
    exact prod_eq_prod_pow_multiplicity (pairConfigCoord c) (cubeCentered p x)
  calc (∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) p x *
        symmetricGroupPBiasedLift p a x ^ 4)
      = ∑ x : Fin (n * n) → Bool, ∑ c : PairConfig d n,
          (∏ r : Fin 4, a (c r).1 (c r).2) *
            (Boolean.MultilinearPoly.cubeWeight (n * n) p x *
              ∏ q : Fin (n * n), cubeCentered p x q ^ pairConfigMult c q) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [hlift x, sum_pow_four_eq_sum_pi, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [hterm x c]
        ring
    _ = ∑ c : PairConfig d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) p x *
            ∏ q : Fin (n * n), cubeCentered p x q ^ pairConfigMult c q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun c _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ c : PairConfig d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [sum_cubeWeight_mul_prod_cubeCentered_pow]

/-! ## The paper's family `H` and the lower bound -/

/-- **The paper's `H`**: the configurations in which no matrix coordinate is used
by exactly one of the four factors.  For a *consistent* configuration this is literally the
paper's condition that every element of `I_1 ∪ ⋯ ∪ I_4` occurs in at least two of the `I_r`;
here it is imposed directly on the matrix coordinates, which makes `H` slightly larger and
therefore makes the lower bound below slightly stronger. -/
def pairConfigNoSingleton (d n : ℕ) : Finset (PairConfig d n) :=
  {c | ∀ q : Fin (n * n), pairConfigMult c q ≠ 1}

theorem mem_pairConfigNoSingleton {d n : ℕ} {c : PairConfig d n} :
    c ∈ pairConfigNoSingleton d n ↔ ∀ q : Fin (n * n), pairConfigMult c q ≠ 1 := by
  simp [pairConfigNoSingleton]

/-- The support of a configuration has at most `4d` coordinates. -/
theorem card_pairConfigSupport_le {d n : ℕ} (c : PairConfig d n) :
    #(pairConfigSupport c) ≤ 4 * d := by
  classical
  have hsub : pairConfigSupport c ⊆ Finset.univ.image (pairConfigCoord c) := by
    intro q hq
    have h : pairConfigMult c q ≠ 0 := (mem_pairConfigSupport c q).1 hq
    obtain ⟨rl, hrl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    exact Finset.mem_image.2 ⟨rl, Finset.mem_univ _, (Finset.mem_filter.1 hrl).2⟩
  calc #(pairConfigSupport c) ≤ #(Finset.univ.image (pairConfigCoord c)) :=
        Finset.card_le_card hsub
    _ ≤ #(univ : Finset (Fin 4 × Fin d)) := Finset.card_image_le
    _ = 4 * d := by simp

/-- All summands of the expansion are nonnegative once the coefficients are (the paper's
"all summands in the above formula are non-negative"). -/
theorem prod_pBiasedCentralMoment_nonneg {d n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1)
    (c : PairConfig d n) :
    0 ≤ ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) :=
  Finset.prod_nonneg fun q _ =>
    pBiasedCentralMoment_nonneg hp0 hp2 (pairConfigMult_le_four c q)

/-- On a configuration of `H`, every coordinate of the support has multiplicity `2, 3` or `4`,
so the moment product is at least `(σ²(1-3p))^{|support|}`.  This is the step for which the
paper needs the counting identity `4d - h₃ - 2h₄ = 2|∪ I_i|`; here it is one factor of `σ²` per
support coordinate. -/
theorem pow_card_pairConfigSupport_le_prod {d n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp3 : 3 * p ≤ 1)
    {c : PairConfig d n} (hc : ∀ q : Fin (n * n), pairConfigMult c q ≠ 1) :
    pBiasedMomentFloor p ^ #(pairConfigSupport c)
      ≤ ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
  classical
  have hsplit : (∏ q ∈ pairConfigSupport c, pBiasedCentralMoment p (pairConfigMult c q))
      = ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro q _ hq
    have h0 : pairConfigMult c q = 0 := by
      by_contra h
      exact hq ((mem_pairConfigSupport c q).2 h)
    rw [h0, pBiasedCentralMoment_zero]
  rw [← hsplit, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun q _ => pBiasedMomentFloor_nonneg hp0 hp3) ?_
  intro q hq
  have h0 : pairConfigMult c q ≠ 0 := (mem_pairConfigSupport c q).1 hq
  have h1 := hc q
  have h2 : 2 ≤ pairConfigMult c q := by omega
  exact pBiasedMomentFloor_le hp0 hp3 h2 (pairConfigMult_le_four c q)

/-- **Claim 6.10, lower half**:

```text
E_x[g(x)^4] ≥ Σ_{(I_r,J_r) ∈ H} (p(1-p)(1-3p))^{|S(I_1,J_1) ∪ ⋯ ∪ S(I_4,J_4)|} ∏_r |a_{I_r,J_r}|.
```

The coefficients are assumed nonnegative — this is the paper's `g`, whose coefficients are the
absolute values `|a_{I,J}|`.  No normalizing relation is used: the lower
half of Claim 6.10 holds for an arbitrary nonnegative coefficient array. -/
theorem symmetricGroupPBiasedLift_fourth_moment_ge
    {d n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp3 : 3 * p ≤ 1)
    (a : CoefficientArray d n) (ha : ∀ S T, 0 ≤ a S T) :
    (∑ c ∈ pairConfigNoSingleton d n,
        pBiasedMomentFloor p ^ #(pairConfigSupport c) * ∏ r : Fin 4, a (c r).1 (c r).2)
      ≤ ∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) p x *
          symmetricGroupPBiasedLift p a x ^ 4 := by
  classical
  have hp2 : 2 * p ≤ 1 := by linarith
  rw [sum_cubeWeight_mul_symmetricGroupPBiasedLift_pow_four]
  have hcoef : ∀ c : PairConfig d n, 0 ≤ ∏ r : Fin 4, a (c r).1 (c r).2 :=
    fun c => Finset.prod_nonneg fun r _ => ha _ _
  calc (∑ c ∈ pairConfigNoSingleton d n,
        pBiasedMomentFloor p ^ #(pairConfigSupport c) * ∏ r : Fin 4, a (c r).1 (c r).2)
      ≤ ∑ c ∈ pairConfigNoSingleton d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
        refine Finset.sum_le_sum ?_
        intro c hc
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_card_pairConfigSupport_le_prod hp0 hp3 (mem_pairConfigNoSingleton.1 hc))
          (hcoef c)
    _ ≤ ∑ c : PairConfig d n, (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro c _ _
        exact mul_nonneg (hcoef c) (prod_pBiasedCentralMoment_nonneg hp0 hp2 c)

/-! ## Specializing to `p = 1/n` -/

/-- The paper's shrinkage factor `((1-1/n)(1-3/n))` relating `σ²(1-3p)` to `1/n` at `p = 1/n`. -/
def pBiasedFloorRatio (n : ℕ) : ℝ := (1 - 1 / (n : ℝ)) * (1 - 3 / (n : ℝ))

theorem one_div_nat_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity

theorem three_one_div_nat_le_one {n : ℕ} (hn : 3 ≤ n) : 3 * (1 / (n : ℝ)) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_one_div, div_le_one hn0]
  linarith

theorem pBiasedFloorRatio_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ pBiasedFloorRatio n := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) ≤ 1 - 1 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
  have h2 : (0 : ℝ) ≤ 1 - 3 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
  exact mul_nonneg h1 h2

theorem pBiasedFloorRatio_le_one {n : ℕ} (hn : 3 ≤ n) : pBiasedFloorRatio n ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ 3 / (n : ℝ) := by positivity
  have hb1 : (3 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
  unfold pBiasedFloorRatio
  nlinarith

theorem pBiasedMomentFloor_one_div (n : ℕ) :
    pBiasedMomentFloor (1 / (n : ℝ)) = pBiasedFloorRatio n * (1 / (n : ℝ)) := by
  unfold pBiasedMomentFloor pBiasedFloorRatio
  ring

/-- Comparing the paper's weight `n^{-|∪ I_i|}` with the exact moment floor `σ²(1-3p)` at
`p = 1/n`, uniformly over configurations: the loss is at most `((1-1/n)(1-3/n))^{4d}`. -/
theorem floorRatio_pow_mul_inv_le_pBiasedMomentFloor_pow
    {d n : ℕ} (hn : 3 ≤ n) (c : PairConfig d n) :
    pBiasedFloorRatio n ^ (4 * d) * ((n : ℝ) ^ #(pairConfigSupport c))⁻¹
      ≤ pBiasedMomentFloor (1 / (n : ℝ)) ^ #(pairConfigSupport c) := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hb0 := pBiasedFloorRatio_nonneg hn
  have hb1 := pBiasedFloorRatio_le_one hn
  have hpow : pBiasedFloorRatio n ^ (4 * d)
      ≤ pBiasedFloorRatio n ^ #(pairConfigSupport c) :=
    pow_le_pow_of_le_one hb0 hb1 (card_pairConfigSupport_le c)
  have hinv : (0 : ℝ) ≤ ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ := by positivity
  have hsplit : pBiasedMomentFloor (1 / (n : ℝ)) ^ #(pairConfigSupport c)
      = pBiasedFloorRatio n ^ #(pairConfigSupport c) *
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ := by
    rw [pBiasedMomentFloor_one_div, mul_pow, one_div, inv_pow]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hpow hinv

/-- **Claim 6.10, lower half at `p = 1/n`**, in the paper's own normalization
`n^{-|I_1 ∪ ⋯ ∪ I_4|}`.  The paper's `(1-o(1))` is here the explicit factor
`((1-1/n)(1-3/n))^{4d}`. -/
theorem symmetricGroupPBiasedLift_fourth_moment_ge_one_div
    {d n : ℕ} (hn : 3 ≤ n) (a : CoefficientArray d n) (ha : ∀ S T, 0 ≤ a S T) :
    pBiasedFloorRatio n ^ (4 * d) *
        (∑ c ∈ pairConfigNoSingleton d n,
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, a (c r).1 (c r).2)
      ≤ ∑ x : Fin (n * n) → Bool,
          Boolean.MultilinearPoly.cubeWeight (n * n) (1 / (n : ℝ)) x *
            symmetricGroupPBiasedLift (1 / (n : ℝ)) a x ^ 4 := by
  classical
  refine le_trans ?_
    (symmetricGroupPBiasedLift_fourth_moment_ge (one_div_nat_nonneg n)
      (three_one_div_nat_le_one hn) a ha)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro c _
  have hcoef : 0 ≤ ∏ r : Fin 4, a (c r).1 (c r).2 :=
    Finset.prod_nonneg fun r _ => ha _ _
  have h := floorRatio_pow_mul_inv_le_pBiasedMomentFloor_pow (d := d) hn c
  calc pBiasedFloorRatio n ^ (4 * d) *
        (((n : ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, a (c r).1 (c r).2)
      = (pBiasedFloorRatio n ^ (4 * d) * ((n : ℝ) ^ #(pairConfigSupport c))⁻¹) *
          ∏ r : Fin 4, a (c r).1 (c r).2 := by ring
    _ ≤ pBiasedMomentFloor (1 / (n : ℝ)) ^ #(pairConfigSupport c) *
          ∏ r : Fin 4, a (c r).1 (c r).2 := mul_le_mul_of_nonneg_right h hcoef

/-! ## Ingredients of the upper half -/

/-! ### Expanding the fourth moment on `S_n` -/

/-- The first step in the upper half of Claim 6.10: the fourth moment of the permutation
representation `f = Σ a_{I,J} 1_{π(I) = J}` expands over configurations as
`Σ_c ∏_r a_{I_r,J_r} · #{π : π(I_r) = J_r for all r}`, with the inner permutation sum left
unevaluated. -/
theorem sum_perm_coeffRepresentation_pow_four_eq_pairConfig
    {d n : ℕ} (a : CoefficientArray d n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4)
      = ∑ c : PairConfig d n,
          (∏ r : Fin 4, a (c r).1 (c r).2) *
            ∑ π : Equiv.Perm (Fin n),
              ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π := by
  classical
  set U := OrderedTuple d n × OrderedTuple d n with hU
  have hrep : ∀ π : Equiv.Perm (Fin n),
      coefficientRepresentation a π = ∑ u : U, a u.1 u.2 * permMonomial u.1 u.2 π := by
    intro π
    simp only [coefficientRepresentation]
    rw [Fintype.sum_prod_type]
  calc
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) =
        ∑ π : Equiv.Perm (Fin n),
          (∑ u : U, a u.1 u.2 * permMonomial u.1 u.2 π) ^ 4 := by
      refine Finset.sum_congr rfl ?_
      intro π _
      rw [hrep]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ c : Fin 4 → U,
          ∏ r : Fin 4, (a (c r).1 (c r).2 * permMonomial (c r).1 (c r).2 π) := by
      refine Finset.sum_congr rfl ?_
      intro π _
      exact sum_pow_four_eq_sum_pi
        (fun u : U => a u.1 u.2 * permMonomial u.1 u.2 π)
    _ = ∑ c : Fin 4 → U, ∑ π : Equiv.Perm (Fin n),
          ∏ r : Fin 4, (a (c r).1 (c r).2 * permMonomial (c r).1 (c r).2 π) := by
      rw [Finset.sum_comm]
    _ = ∑ c : PairConfig d n,
          (∏ r : Fin 4, a (c r).1 (c r).2) *
            ∑ π : Equiv.Perm (Fin n),
              ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π := by
      refine Finset.sum_congr rfl ?_
      intro c _
      simp_rw [Finset.prod_mul_distrib]
      rw [← Finset.mul_sum]

/-! ### Counting compatible permutation extensions -/

/-- The fiber of permutations extending a prescribed bijection between two subsets. -/
def permExtensionFiber {α : Type*} [Fintype α]
    (s t : Set α) (e₀ : s ≃ t) :=
  {e : Equiv.Perm α // ∀ x : s, e x = e₀ x}

/-- The number of permutations extending a fixed bijection `s ≃ t` is `|sᶜ|!`: the permutation
is arbitrary on the complement. -/
theorem card_permExtensionFiber {α : Type*} [Fintype α]
    (s t : Set α) (e₀ : s ≃ t) :
    Nat.card (permExtensionFiber s t e₀) = Nat.factorial (Nat.card (sᶜ : Set α)) := by
  classical
  let : Finite (permExtensionFiber s t e₀) :=
    Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype (permExtensionFiber s t e₀) := Fintype.ofFinite _
  let : Fintype (sᶜ : Set α) := Fintype.ofFinite _
  let : Fintype (tᶜ : Set α) := Fintype.ofFinite _
  let e : permExtensionFiber s t e₀ ≃ ((sᶜ : Set α) ≃ (tᶜ : Set α)) :=
    Equiv.Set.compl e₀
  let eExt : permExtensionFiber s t e₀ :=
    ⟨e₀.extendSubtype, by
      intro x
      exact Equiv.extendSubtype_apply_of_mem e₀ x x.property⟩
  let eComp : (sᶜ : Set α) ≃ (tᶜ : Set α) := e eExt
  calc
    Nat.card (permExtensionFiber s t e₀) =
        Fintype.card (permExtensionFiber s t e₀) := Nat.card_eq_fintype_card
    _ = Fintype.card ((sᶜ : Set α) ≃ (tᶜ : Set α)) := Fintype.card_congr e
    _ = Nat.factorial (Fintype.card (sᶜ : Set α)) := Fintype.card_equiv eComp
    _ = Nat.factorial (Nat.card (sᶜ : Set α)) := by rw [Nat.card_eq_fintype_card]

/-! ### Compatible configurations and their permutation count -/

/-- The source value carried by one slot of a four-factor configuration. -/
def pairConfigSource {d n : ℕ} (c : PairConfig d n) (rl : Fin 4 × Fin d) : Fin n :=
  (c rl.1).1.1 rl.2

/-- The target value carried by one slot of a four-factor configuration. -/
def pairConfigTarget {d n : ℕ} (c : PairConfig d n) (rl : Fin 4 × Fin d) : Fin n :=
  (c rl.1).2.1 rl.2

/-- A configuration is compatible when its source slots and target slots have the same equality
relation.  Equivalently, the four partial maps together define one bijection between their
source and target ranges. -/
def pairConfigCompatible {d n : ℕ} (c : PairConfig d n) : Prop :=
  ∀ x y, pairConfigSource c x = pairConfigSource c y ↔
    pairConfigTarget c x = pairConfigTarget c y

/-- The bijection between the source and target ranges induced by a compatible configuration. -/
def pairConfigRangeEquiv {d n : ℕ} (c : PairConfig d n) (h : pairConfigCompatible c) :
    Set.range (pairConfigSource c) ≃ Set.range (pairConfigTarget c) := by
  let f : Set.range (pairConfigSource c) → Set.range (pairConfigTarget c) := fun x =>
    ⟨pairConfigTarget c x.property.choose, ⟨x.property.choose, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    have ht : pairConfigTarget c x.property.choose = pairConfigTarget c y.property.choose :=
      congrArg Subtype.val hxy
    have hs : pairConfigSource c x.property.choose = pairConfigSource c y.property.choose :=
      (h _ _).2 ht
    exact x.property.choose_spec.symm.trans (hs.trans y.property.choose_spec)
  · intro y
    obtain ⟨a, ha⟩ := y.property
    let x : Set.range (pairConfigSource c) :=
      ⟨pairConfigSource c a, ⟨a, rfl⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hs : pairConfigSource c x.property.choose = pairConfigSource c a := by
      exact x.property.choose_spec.trans rfl
    have ht : pairConfigTarget c x.property.choose = pairConfigTarget c a :=
      (h _ _).1 hs
    exact ht.trans ha

theorem pairConfigRangeEquiv_apply_slot {d n : ℕ} (c : PairConfig d n)
    (h : pairConfigCompatible c) (rl : Fin 4 × Fin d) :
    pairConfigRangeEquiv c h ⟨pairConfigSource c rl, ⟨rl, rfl⟩⟩ =
      ⟨pairConfigTarget c rl, ⟨rl, rfl⟩⟩ := by
  apply Subtype.ext
  unfold pairConfigRangeEquiv
  dsimp
  have hs : pairConfigSource c (Classical.choose
      (show ∃ a, pairConfigSource c a = pairConfigSource c rl from ⟨rl, rfl⟩)) =
      pairConfigSource c rl :=
    Classical.choose_spec
      (show ∃ a, pairConfigSource c a = pairConfigSource c rl from ⟨rl, rfl⟩)
  have ht : pairConfigTarget c (Classical.choose
      (show ∃ a, pairConfigSource c a = pairConfigSource c rl from ⟨rl, rfl⟩)) =
      pairConfigTarget c rl :=
    (h _ _).1 hs
  exact ht

theorem pairConfigExtension_iff {d n : ℕ} (c : PairConfig d n)
    (h : pairConfigCompatible c) (π : Equiv.Perm (Fin n)) :
    (∀ rl, π (pairConfigSource c rl) = pairConfigTarget c rl) ↔
      (∀ x : Set.range (pairConfigSource c),
        π x = pairConfigRangeEquiv c h x) := by
  constructor
  · intro hp x
    obtain ⟨rl, hx⟩ := x.property
    have hx' :
        (⟨pairConfigSource c rl, ⟨rl, rfl⟩⟩ : Set.range (pairConfigSource c)) = x :=
      Subtype.ext hx
    rw [← hx', pairConfigRangeEquiv_apply_slot]
    exact hp rl
  · intro he rl
    have hx := he ⟨pairConfigSource c rl, ⟨rl, rfl⟩⟩
    rw [pairConfigRangeEquiv_apply_slot] at hx
    exact hx

theorem prod_permMonomial_pairConfig_eq_indicator {d n : ℕ} (c : PairConfig d n)
    (π : Equiv.Perm (Fin n)) :
    (∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) =
      if ∀ rl, π (pairConfigSource c rl) = pairConfigTarget c rl then 1 else 0 := by
  classical
  by_cases hp : ∀ rl, π (pairConfigSource c rl) = pairConfigTarget c rl
  · have hr : ∀ r : Fin 4, ∀ a : Fin d,
        π ((c r).1.1 a) = (c r).2.1 a := by
      intro r a
      exact hp (r, a)
    simp [permMonomial, pairConfigSource, pairConfigTarget, hr]
  · have hex : ∃ r : Fin 4, ¬(∀ a : Fin d,
        π ((c r).1.1 a) = (c r).2.1 a) := by
      by_contra hnone
      apply hp
      intro rl
      have hall : ∀ r : Fin 4, ∀ a : Fin d,
          π ((c r).1.1 a) = (c r).2.1 a := by
        intro r
        by_contra hbad
        exact hnone ⟨r, hbad⟩
      exact hall rl.1 rl.2
    obtain ⟨r, hr⟩ := hex
    rw [ite_eq_right hp]
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    simp [permMonomial, hr]

/-- For a compatible configuration, the number of permutations `π` with `π(I_r) = J_r` for all
`r` is `(n - |I_1 ∪ ⋯ ∪ I_4|)!`.  This is equation (i) of the paper's proof of the upper half,
before the reduction for coordinates occurring once. -/
theorem sum_permMonomial_pairConfig_of_compatible {d n : ℕ} (c : PairConfig d n)
    (h : pairConfigCompatible c) :
    (∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) =
      (Nat.factorial (Nat.card (Set.compl (Set.range (pairConfigSource c)))) : ℝ) := by
  classical
  let e₀ := pairConfigRangeEquiv c h
  let fiber := permExtensionFiber (Set.range (pairConfigSource c))
    (Set.range (pairConfigTarget c)) e₀
  let : Finite fiber := by
    dsimp [fiber]
    exact Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h'
      exact Subtype.ext h')
  let : Fintype fiber := Fintype.ofFinite _
  let pcond : Equiv.Perm (Fin n) → Prop :=
    fun π => ∀ rl, π (pairConfigSource c rl) = pairConfigTarget c rl
  have hprod : ∀ π : Equiv.Perm (Fin n),
      (∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) =
        if pcond π then 1 else 0 := by
    intro π
    simpa only [pcond] using prod_permMonomial_pairConfig_eq_indicator c π
  have hiff : ∀ π : Equiv.Perm (Fin n),
      pcond π ↔ ∀ x : Set.range (pairConfigSource c), π x = e₀ x := by
    intro π
    exact pairConfigExtension_iff c h π
  let eFiber : fiber ≃ {π : Equiv.Perm (Fin n) // pcond π} :=
    { toFun := fun π => ⟨π.1, (hiff π.1).2 π.2⟩
      invFun := fun π => ⟨π.1, (hiff π.1).1 π.2⟩
      left_inv := by intro π; rfl
      right_inv := by intro π; rfl }
  calc
    (∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) =
        ∑ π : Equiv.Perm (Fin n), if pcond π then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro π _
          exact hprod π
    _ = (Fintype.card {π : Equiv.Perm (Fin n) // pcond π} : ℝ) := by
      rw [Finset.sum_boole]
      norm_cast
      simp [Fintype.card_subtype]
    _ = (Nat.card fiber : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eFiber]
    _ = (Nat.factorial (Nat.card (Set.compl (Set.range (pairConfigSource c)))) : ℝ) := by
      have hcard := card_permExtensionFiber
        (Set.range (pairConfigSource c)) (Set.range (pairConfigTarget c)) e₀
      simpa [fiber, Set.compl] using congrArg (fun k : ℕ => (k : ℝ)) hcard

theorem sum_permMonomial_pairConfig_of_not_compatible {d n : ℕ} (c : PairConfig d n)
    (h : ¬ pairConfigCompatible c) :
    (∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) = 0 := by
  classical
  have hno : ∀ π : Equiv.Perm (Fin n),
      ¬(∀ rl, π (pairConfigSource c rl) = pairConfigTarget c rl) := by
    intro π hp
    apply h
    intro x y
    constructor
    · intro hs
      calc
        pairConfigTarget c x = π (pairConfigSource c x) := (hp x).symm
        _ = π (pairConfigSource c y) := by rw [hs]
        _ = pairConfigTarget c y := hp y
    · intro ht
      apply π.injective
      calc
        π (pairConfigSource c x) = pairConfigTarget c x := hp x
        _ = pairConfigTarget c y := ht
        _ = π (pairConfigSource c y) := (hp y).symm
  have hzero : ∀ π : Equiv.Perm (Fin n),
      (∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) = 0 := by
    intro π
    rw [prod_permMonomial_pairConfig_eq_indicator]
    rw [ite_eq_right (hno π)]
  exact Finset.sum_eq_zero (fun π _ => hzero π)

theorem pairConfigSupport_eq_image {d n : ℕ} (c : PairConfig d n) :
    pairConfigSupport c =
      (Finset.univ : Finset (Fin 4 × Fin d)).image (pairConfigCoord c) := by
  ext q
  simp [pairConfigSupport, pairConfigMult]

/-- For a compatible configuration, the source values in `I_1 ∪ ⋯ ∪ I_4` correspond bijectively to
the support coordinates. -/
def pairConfigSourceSupportEquiv {d n : ℕ} (c : PairConfig d n)
    (h : pairConfigCompatible c) :
    Set.range (pairConfigSource c) ≃ {q // q ∈ pairConfigSupport c} := by
  let f : Set.range (pairConfigSource c) → {q // q ∈ pairConfigSupport c} := fun x =>
    ⟨pairConfigCoord c x.property.choose, by
      rw [pairConfigSupport_eq_image]
      simp⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    have hpair :
        pairCoordinate (pairConfigSource c x.property.choose)
            (pairConfigTarget c x.property.choose) =
          pairCoordinate (pairConfigSource c y.property.choose)
            (pairConfigTarget c y.property.choose) := by
      exact congrArg Subtype.val hxy
    have hprod :
        (pairConfigSource c x.property.choose, pairConfigTarget c x.property.choose) =
          (pairConfigSource c y.property.choose, pairConfigTarget c y.property.choose) :=
      (finProdFinEquiv (m := n) (n := n)).injective hpair
    exact x.property.choose_spec.symm.trans
      ((congrArg Prod.fst hprod).trans y.property.choose_spec)
  · intro q
    have hqmem : (q : Fin (n * n)) ∈
        (Finset.univ : Finset (Fin 4 × Fin d)).image (pairConfigCoord c) := by
      rw [← pairConfigSupport_eq_image]
      exact q.property
    obtain ⟨rl, -, hq⟩ := Finset.mem_image.mp hqmem
    let x : Set.range (pairConfigSource c) :=
      ⟨pairConfigSource c rl, ⟨rl, rfl⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hs : pairConfigSource c x.property.choose = pairConfigSource c rl := by
      exact x.property.choose_spec.trans rfl
    have ht : pairConfigTarget c x.property.choose = pairConfigTarget c rl :=
      (h _ _).1 hs
    have hpair : pairConfigCoord c x.property.choose = pairConfigCoord c rl := by
      change pairCoordinate (pairConfigSource c x.property.choose)
          (pairConfigTarget c x.property.choose) =
        pairCoordinate (pairConfigSource c rl) (pairConfigTarget c rl)
      rw [ht, hs]
    exact hpair.trans hq

theorem card_pairConfigSourceRange_eq_support {d n : ℕ} (c : PairConfig d n)
    (h : pairConfigCompatible c) :
    Nat.card (Set.range (pairConfigSource c)) = #(pairConfigSupport c) := by
  classical
  let e := pairConfigSourceSupportEquiv c h
  let : Fintype (Set.range (pairConfigSource c)) := Fintype.ofFinite _
  let : Fintype {q // q ∈ pairConfigSupport c} := Fintype.ofFinite _
  calc
    Nat.card (Set.range (pairConfigSource c)) =
        Fintype.card (Set.range (pairConfigSource c)) := Nat.card_eq_fintype_card
    _ = Fintype.card {q // q ∈ pairConfigSupport c} := Fintype.card_congr e
    _ = #(pairConfigSupport c) := by simp

/-- After normalization by `|S_n| = n!`, a compatible configuration contributes the factorial
ratio `(n-M)!/n!`, where `M` is the size of its support (equivalently of `I_1 ∪ ⋯ ∪ I_4`). -/
theorem permMonomialAverage_pairConfig_of_compatible {d n : ℕ}
    (c : PairConfig d n) (h : pairConfigCompatible c) :
    (∑ π : Equiv.Perm (Fin n),
        ∏ r : Fin 4, permMonomial (c r).1 (c r).2 π) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (Nat.factorial (n - #(pairConfigSupport c)) : ℝ) /
        (Nat.factorial n : ℝ) := by
  classical
  let : Fintype (Set.range (pairConfigSource c)) := Fintype.ofFinite _
  let : Fintype (Set.compl (Set.range (pairConfigSource c))) := Fintype.ofFinite _
  have hcomp : Nat.card (Set.compl (Set.range (pairConfigSource c))) =
      n - Nat.card (Set.range (pairConfigSource c)) := by
    have hcomp' := Set.ncard_compl (Set.range (pairConfigSource c))
    have hsets : Set.compl (Set.range (pairConfigSource c)) =
        (Set.range (pairConfigSource c))ᶜ := by
      rfl
    rw [hsets]
    exact hcomp'.trans (by simp [Fintype.card_fin])
  have hsupp := card_pairConfigSourceRange_eq_support c h
  rw [sum_permMonomial_pairConfig_of_compatible c h, hcomp, hsupp]
  simp [Fintype.card_perm, Fintype.card_fin]

/-- A finite geometric estimate used in the paper's `1/n_M = (1+o(1)) n^{-M}` step. -/
theorem one_add_pow_le_linear {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + ((2 : ℝ) ^ m - 1) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      calc
        (1 + x) ^ m * (1 + x) ≤
            (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ 1 + ((2 : ℝ) ^ (m + 1) - 1) * x := by
          have hcoef : 0 ≤ (2 : ℝ) ^ m - 1 := by
            have htwo : (1 : ℝ) ≤ 2 ^ m := by
              exact pow_le_pow_right₀ (by norm_num) (Nat.zero_le m)
            linarith
          have hx2 : x ^ 2 ≤ x := by nlinarith
          rw [pow_succ]
          nlinarith

/-- The estimate after the exact permutation count in the upper half: uniformly for
`m ≤ 4d` and `n ≥ 3`, the factorial ratio `(n-m)!/n!` is at most `n^{-m}` times an explicit
`1 + O_d(1/n)` factor. -/
theorem factorialRatio_le_one_add_div (d n m : ℕ) (hn : 3 ≤ n) (hm : m ≤ 4 * d) :
    (Nat.factorial (n - m) : ℝ) / (Nat.factorial n : ℝ) ≤
      (1 + (((8 * d : ℕ) : ℝ) ^ (4 * d + 1) +
        ((8 * d : ℕ) : ℝ) * (2 : ℝ) ^ (4 * d)) / (n : ℝ)) /
        (n : ℝ) ^ m := by
  let K : ℝ := ((8 * d : ℕ) : ℝ) ^ (4 * d + 1) +
    ((8 * d : ℕ) : ℝ) * (2 : ℝ) ^ (4 * d)
  change (Nat.factorial (n - m) : ℝ) / (Nat.factorial n : ℝ) ≤
    (1 + K / (n : ℝ)) / (n : ℝ) ^ m
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have hfacpos : (0 : ℝ) < Nat.factorial n := by
    exact_mod_cast Nat.factorial_pos n
  have hpowpos : 0 < (n : ℝ) ^ m := by positivity
  by_cases hm0 : m = 0
  · have hK0 : 0 ≤ K := by positivity
    simp [hm0, hfacpos.ne']
    positivity
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hsmall : n ≤ 2 * m
  · have hdpos : 0 < d := by omega
    have hNle : (n : ℝ) ≤ ((8 * d : ℕ) : ℝ) := by
      have hnat : n ≤ 8 * d := le_trans hsmall (by omega)
      exact_mod_cast hnat
    have hB1 : (1 : ℝ) ≤ ((8 * d : ℕ) : ℝ) := by
      have hd1 : 1 ≤ d := by omega
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      norm_num
      nlinarith
    have hpowbase : (n : ℝ) ^ (m + 1) ≤ ((8 * d : ℕ) : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hNle _
    have hexp : m + 1 ≤ 4 * d + 1 := by omega
    have hpowexp : ((8 * d : ℕ) : ℝ) ^ (m + 1) ≤
        ((8 * d : ℕ) : ℝ) ^ (4 * d + 1) :=
      pow_le_pow_right₀ hB1 hexp
    have hpowK : (n : ℝ) ^ (m + 1) ≤ K := by
      calc
        (n : ℝ) ^ (m + 1) ≤ ((8 * d : ℕ) : ℝ) ^ (m + 1) := hpowbase
        _ ≤ ((8 * d : ℕ) : ℝ) ^ (4 * d + 1) := hpowexp
        _ ≤ K := by
          dsimp [K]
          exact le_add_of_nonneg_right (by positivity)
    have hpow_small : (n : ℝ) ^ m ≤ K / (n : ℝ) := by
      rw [le_div_iff₀ hn0]
      simpa [pow_succ, mul_comm] using hpowK
    have hfac : (Nat.factorial (n - m) : ℝ) ≤ Nat.factorial n := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le n m)
    have hratio : (Nat.factorial (n - m) : ℝ) / Nat.factorial n ≤ 1 := by
      rw [div_le_iff₀ hfacpos]
      simpa using hfac
    have hbound :
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
          1 + K / (n : ℝ) := by
      calc
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
            1 * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (n : ℝ) ^ m := by ring
        _ ≤ K / (n : ℝ) := hpow_small
        _ ≤ 1 + K / (n : ℝ) := by linarith
    calc
      (Nat.factorial (n - m) : ℝ) / Nat.factorial n =
          (((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m) /
            (n : ℝ) ^ m := by field_simp
      _ ≤ (1 + K / (n : ℝ)) / (n : ℝ) ^ m :=
        (div_le_div_iff_of_pos_right hpowpos).2 hbound
  · have hlarge : 2 * m < n := by omega
    have hmle : m ≤ n := by omega
    have hfac_nat := Nat.factorial_mul_pow_le_factorial (m := n - m) (n := m)
    rw [Nat.sub_add_cancel hmle] at hfac_nat
    have hfac_lower :
        (Nat.factorial (n - m) : ℝ) * ((n - m + 1 : ℕ) : ℝ) ^ m ≤
          (Nat.factorial n : ℝ) := by
      exact_mod_cast hfac_nat
    let A : ℝ := ((n - m + 1 : ℕ) : ℝ)
    have hApos : 0 < A := by
      dsimp [A]
      positivity
    have hratio_le :
        (Nat.factorial (n - m) : ℝ) / Nat.factorial n ≤ 1 / A ^ m := by
      apply (div_le_iff₀ hfacpos).2
      have hdiv : (Nat.factorial (n - m) : ℝ) ≤
          (Nat.factorial n : ℝ) / A ^ m :=
        (le_div_iff₀ (by positivity : 0 < A ^ m)).2 (by simpa [A] using hfac_lower)
      calc
        (Nat.factorial (n - m) : ℝ) ≤ (Nat.factorial n : ℝ) / A ^ m := hdiv
        _ = (1 / A ^ m) * (Nat.factorial n : ℝ) := by ring
    have hratio_pow :
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
          ((n : ℝ) / A) ^ m := by
      calc
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
            (1 / A ^ m) * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ = ((n : ℝ) / A) ^ m := by
          rw [div_pow]
          field_simp
    have hlargeR : 2 * (m : ℝ) < n := by exact_mod_cast hlarge
    have hdiff : 0 ≤ (n : ℝ) * ((m : ℝ) + 1) -
        2 * (m : ℝ) * ((m : ℝ) - 1) := by
      have hmul := mul_lt_mul_of_pos_right hlargeR (by positivity : 0 < (m : ℝ) + 1)
      nlinarith
    have hbase : (n : ℝ) / A ≤ 1 + 2 * (m : ℝ) / n := by
      apply (div_le_iff₀ hApos).2
      have hAeq : A = (n : ℝ) - (m : ℝ) + 1 := by
        dsimp [A]
        rw [Nat.cast_add, Nat.cast_sub hmle]
        norm_num
      rw [hAeq]
      field_simp [ne_of_gt hn0]
      nlinarith [hdiff]
    have hx0 : 0 ≤ 2 * (m : ℝ) / n := by positivity
    have hx1 : 2 * (m : ℝ) / n ≤ 1 := by
      rw [div_le_iff₀ hn0]
      nlinarith
    have hpow : ((n : ℝ) / A) ^ m ≤
        1 + ((2 : ℝ) ^ m - 1) * (2 * (m : ℝ) / n) := by
      exact (pow_le_pow_left₀ (by positivity) hbase m).trans
        (one_add_pow_le_linear hx0 hx1 m)
    have h2pow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (4 * d) :=
      pow_le_pow_right₀ (by norm_num) hm
    have hcoef : 0 ≤ (2 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) ≤ 2 ^ m := by
        exact pow_le_pow_right₀ (by norm_num) (Nat.zero_le m)
      linarith
    have hcoef_le : (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ (4 * d) := by
      linarith
    have h2m : 2 * (m : ℝ) ≤ (8 * d : ℕ) := by
      have hnat : 2 * m ≤ 8 * d := by omega
      exact_mod_cast hnat
    have hKlarge : 2 * (m : ℝ) * ((2 : ℝ) ^ m - 1) ≤
        ((8 * d : ℕ) : ℝ) * (2 : ℝ) ^ (4 * d) := by
      have hmul := mul_le_mul h2m hcoef_le hcoef (by positivity)
      nlinarith
    have hKbound : 2 * (m : ℝ) * ((2 : ℝ) ^ m - 1) ≤ K := by
      calc
        2 * (m : ℝ) * ((2 : ℝ) ^ m - 1) ≤
            ((8 * d : ℕ) : ℝ) * (2 : ℝ) ^ (4 * d) := hKlarge
        _ ≤ K := by
          dsimp [K]
          exact le_add_of_nonneg_left (by positivity)
    have hbound :
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
          1 + K / (n : ℝ) := by
      calc
        ((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m ≤
            ((n : ℝ) / A) ^ m := hratio_pow
        _ ≤ 1 + ((2 : ℝ) ^ m - 1) * (2 * (m : ℝ) / n) := hpow
        _ = 1 + (2 * (m : ℝ) * ((2 : ℝ) ^ m - 1)) / n := by ring
        _ ≤ 1 + K / n := by gcongr
    calc
      (Nat.factorial (n - m) : ℝ) / Nat.factorial n =
          (((Nat.factorial (n - m) : ℝ) / Nat.factorial n) * (n : ℝ) ^ m) /
            (n : ℝ) ^ m := by field_simp
      _ ≤ (1 + K / (n : ℝ)) / (n : ℝ) ^ m :=
        (div_le_div_iff_of_pos_right hpowpos).2 hbound

/-! ## Degree one: the coefficient array as a matrix

At degree one an ordered `1`-tuple is a single element of `Fin n`, so a coefficient array is the
matrix `A i j = a (singleton i) (singleton j)`.  For a normalized array this matrix has zero row
and column sums (`target_sum_zero_degreeOne`, `source_sum_zero_degreeOne`); these identities drive
the cancellations in the degree-one fourth-moment expansion below.
-/

/-- At degree one, an ordered `1`-tuple is a single element of `Fin n`. -/
def degreeOneSingletonEquiv {n : ℕ} : Fin n ≃ OrderedTuple 1 n where
  toFun := orderedTupleSingleton
  invFun := fun S => S.1 0
  left_inv := by
    intro i
    rfl
  right_inv := by
    intro S
    apply Subtype.ext
    funext x
    have hx : x = 0 := Fin.eq_zero x
    rw [hx]
    rfl

/-- With an empty source tuple, every coordinate of `Fin n` is unused. -/
def degreeOneEmptySubtypeEquiv {n : ℕ} (empty : OrderedTuple 0 n) :
    {i : Fin n // i ∉ Finset.univ.image empty.1} ≃ Fin n where
  toFun := fun i => i.1
  invFun := fun i => ⟨i, by
    intro hi
    obtain ⟨x, hx⟩ := Finset.mem_image.mp hi
    exact Fin.elim0 x⟩
  left_inv := by intro i; apply Subtype.ext; rfl
  right_inv := by intro i; rfl

lemma coefficientRepresentation_degreeOne (n : ℕ) (a : CoefficientArray 1 n)
    (π : Equiv.Perm (Fin n)) :
    coefficientRepresentation a π =
      ∑ i : Fin n, a (orderedTupleSingleton i) (orderedTupleSingleton (π i)) := by
  unfold coefficientRepresentation
  rw [Fintype.sum_equiv degreeOneSingletonEquiv.symm (fun S =>
    ∑ T : OrderedTuple 1 n, a S T * permMonomial S T π)
    (fun i => ∑ T : OrderedTuple 1 n,
      a (orderedTupleSingleton i) T * permMonomial (orderedTupleSingleton i) T π)
    (by
      intro S
      have hS : orderedTupleSingleton (degreeOneSingletonEquiv.symm S) = S :=
        degreeOneSingletonEquiv.apply_symm_apply S
      rw [hS])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_equiv degreeOneSingletonEquiv.symm (fun T =>
    a (orderedTupleSingleton i) T * permMonomial (orderedTupleSingleton i) T π)
    (fun j => a (orderedTupleSingleton i) (orderedTupleSingleton j) *
      permMonomial (orderedTupleSingleton i) (orderedTupleSingleton j) π)
    (by
      intro T
      have hT : orderedTupleSingleton (degreeOneSingletonEquiv.symm T) = T :=
        degreeOneSingletonEquiv.apply_symm_apply T
      rw [hT])]
  rw [Finset.sum_eq_single (π i)]
  · simp [permMonomial, orderedTupleSingleton]
  · intro b hb hbi
    simp [permMonomial, orderedTupleSingleton, Ne.symm hbi]
  · intro hmem
    simp at hmem

lemma source_sum_zero_degreeOne {n : ℕ} (a : CoefficientArray 1 n)
    (ha : IsNormalizedRepresentation a) (j : Fin n) :
    ∑ i : Fin n, a (orderedTupleSingleton i) (orderedTupleSingleton j) = 0 := by
  let empty : OrderedTuple 0 n :=
    ⟨fun i => Fin.elim0 i, by intro i j h; exact Fin.elim0 i⟩
  have h' := sum_cons_eq_zero_of_isSourceNormalized ha.source empty
    (orderedTupleSingleton j)
  rw [Fintype.sum_equiv (degreeOneEmptySubtypeEquiv empty)
    (fun i : {i : Fin n // i ∉ Finset.univ.image empty.1} =>
      a (orderedTupleCons empty i) (orderedTupleSingleton j))
    (fun i : Fin n => a (orderedTupleSingleton i) (orderedTupleSingleton j))
    (by
      intro i
      have hi : orderedTupleCons empty i = orderedTupleSingleton i.1 := by
        apply Subtype.ext
        funext x
        have hx : x = 0 := Fin.eq_zero x
        rw [hx]
        rfl
      simpa [degreeOneEmptySubtypeEquiv] using
        congrArg (fun S => a S (orderedTupleSingleton j)) hi)] at h'
  exact h'

lemma target_sum_zero_degreeOne {n : ℕ} (a : CoefficientArray 1 n)
    (ha : IsNormalizedRepresentation a) (i : Fin n) :
    ∑ j : Fin n, a (orderedTupleSingleton i) (orderedTupleSingleton j) = 0 := by
  let empty : OrderedTuple 0 n :=
    ⟨fun i => Fin.elim0 i, by intro i j h; exact Fin.elim0 i⟩
  have h' := sum_cons_target_eq_zero_of_isTargetNormalized ha.target
    (orderedTupleSingleton i) empty
  rw [Fintype.sum_equiv (degreeOneEmptySubtypeEquiv empty)
    (fun j : {j : Fin n // j ∉ Finset.univ.image empty.1} =>
      a (orderedTupleSingleton i) (orderedTupleCons empty j))
    (fun j : Fin n => a (orderedTupleSingleton i) (orderedTupleSingleton j))
    (by
      intro j
      have hj : orderedTupleCons empty j = orderedTupleSingleton j.1 := by
        apply Subtype.ext
        funext x
        have hx : x = 0 := Fin.eq_zero x
        rw [hx]
        rfl
      simpa [degreeOneEmptySubtypeEquiv] using
        congrArg (fun T => a (orderedTupleSingleton i) T) hj)] at h'
  exact h'

/-! ## Permutations restricted to an injective tuple of rows

For distinct source rows `I`, the map `π ↦ (π (I r))_r` sends `S_n` onto the injective tuples,
with every fibre of size `|range Iᶜ|!` (`card_permRestriction_fiber`).  So a sum over
permutations of a product indexed by the rows becomes a sum over injective target tuples
(`sum_perm_prod_of_injective_row`), keeping the coefficient product intact.
-/

/-- Injective `k`-tuples in `Fin n`. -/
def InjectiveTuple (k n : ℕ) := {J : Fin k → Fin n // Function.Injective J}

instance finiteInjectiveTuple (k n : ℕ) : Finite (InjectiveTuple k n) :=
  Finite.of_injective (fun J => J.1) (by
    intro J J' h
    exact Subtype.ext h)

noncomputable instance fintypeInjectiveTuple (k n : ℕ) : Fintype (InjectiveTuple k n) :=
  Fintype.ofFinite _

/-- The injective tuple `(π (I r))_r` of images of the distinct rows `I` under `π`. -/
def permRestriction {k n : ℕ} (I : Fin k → Fin n)
    (hI : Function.Injective I) (π : Equiv.Perm (Fin n)) : InjectiveTuple k n :=
  ⟨fun r => π (I r), fun _ _ h => hI (π.injective h)⟩

/-- The bijection `range I ≃ range J` sending `I r` to `J r`, for injective `I` and `J`. -/
def rangeEquivOfInjective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} (I : Fin k → α) (J : Fin k → β)
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    Set.range I ≃ Set.range J := by
  let f : Set.range I → Set.range J := fun x =>
    ⟨J x.property.choose, ⟨x.property.choose, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    have ht : J x.property.choose = J y.property.choose := congrArg Subtype.val hxy
    have hs : x.property.choose = y.property.choose := hJ ht
    exact x.property.choose_spec.symm.trans (congrArg I hs |>.trans y.property.choose_spec)
  · intro y
    obtain ⟨r, hr⟩ := y.property
    let x : Set.range I := ⟨I r, ⟨r, rfl⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    have hs : I x.property.choose = I r := x.property.choose_spec
    have hr' : x.property.choose = r := hI hs
    dsimp [f, x]
    rw [hr']
    exact hr

lemma rangeEquivOfInjective_apply {k : ℕ} (I : Fin k → Fin n) (J : Fin k → Fin n)
    (hI : Function.Injective I) (hJ : Function.Injective J) (r : Fin k) :
    rangeEquivOfInjective I J hI hJ ⟨I r, ⟨r, rfl⟩⟩ =
      ⟨J r, ⟨r, rfl⟩⟩ := by
  apply Subtype.ext
  unfold rangeEquivOfInjective
  dsimp
  change J (Classical.choose _) = J r
  have hchoose :
      Classical.choose (show ∃ a, I a = I r from ⟨r, rfl⟩) = r := by
    apply hI
    exact Classical.choose_spec (show ∃ a, I a = I r from ⟨r, rfl⟩)
  simpa using congrArg J hchoose

lemma permRestriction_extension_iff {k n : ℕ} (I : Fin k → Fin n)
    (hI : Function.Injective I) (J : InjectiveTuple k n) (π : Equiv.Perm (Fin n)) :
    (∀ r, π (I r) = J.1 r) ↔
      (∀ x : Set.range I,
        π x = rangeEquivOfInjective I J.1 hI J.2 x) := by
  constructor
  · intro hp x
    obtain ⟨r, hr⟩ := x.property
    have hx : (⟨I r, ⟨r, rfl⟩⟩ : Set.range I) = x := Subtype.ext hr
    rw [← hx, rangeEquivOfInjective_apply]
    exact hp r
  · intro he r
    have hx := he ⟨I r, ⟨r, rfl⟩⟩
    rw [rangeEquivOfInjective_apply] at hx
    exact hx

lemma card_permRestriction_fiber {k n : ℕ} (I : Fin k → Fin n)
    (hI : Function.Injective I) (J : InjectiveTuple k n) :
    Nat.card {π : Equiv.Perm (Fin n) //
      permRestriction I hI π = J} =
      Nat.factorial (Nat.card (Set.compl (Set.range I))) := by
  classical
  let e₀ := rangeEquivOfInjective I J.1 hI J.2
  let fiber := permExtensionFiber (Set.range I) (Set.range J.1) e₀
  let restrFiber := {π : Equiv.Perm (Fin n) //
    permRestriction I hI π = J}
  let : Finite fiber := by
    dsimp [fiber]
    exact Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype fiber := Fintype.ofFinite _
  let : Finite restrFiber := by
    exact Finite.of_injective (fun e => e.1) (by
      intro e₁ e₂ h
      exact Subtype.ext h)
  let : Fintype restrFiber := Fintype.ofFinite _
  have hiff : ∀ π : Equiv.Perm (Fin n),
      (∀ x : Set.range I, π x = e₀ x) ↔
        (∀ r, π (I r) = J.1 r) := by
    intro π
    exact (permRestriction_extension_iff I hI J π).symm
  let eFiber : fiber ≃ restrFiber :=
    { toFun := fun π => ⟨π.1, by
        apply Subtype.ext
        funext r
        have h := (hiff π.1).1 π.2
        exact h r
        ⟩
      invFun := fun π => ⟨π.1, by
        have hp : ∀ r, π.1 (I r) = J.1 r := by
          intro r
          exact congrArg (fun K : InjectiveTuple k n => K.1 r) π.2
        exact (hiff π.1).2 hp
        ⟩
      left_inv := by intro π; rfl
      right_inv := by intro π; rfl }
  calc
    Nat.card restrFiber = Fintype.card restrFiber := Nat.card_eq_fintype_card
    _ = Fintype.card fiber := Fintype.card_congr eFiber.symm
    _ = Nat.card fiber := Nat.card_eq_fintype_card.symm
    _ = Nat.factorial (Nat.card (Set.compl (Set.range I))) := by
      exact card_permExtensionFiber (Set.range I) (Set.range J.1) e₀

lemma sum_perm_prod_of_injective_row {k n : ℕ} (I : Fin k → Fin n)
    (hI : Function.Injective I) (g : Fin k → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), ∏ r : Fin k, g r (π (I r))) =
      (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
        ∑ J : InjectiveTuple k n, ∏ r : Fin k, g r (J.1 r) := by
  classical
  let G : InjectiveTuple k n → ℝ := fun J => ∏ r : Fin k, g r (J.1 r)
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin n))),
      permRestriction I hI π ∈ (univ : Finset (InjectiveTuple k n)) :=
    fun π _ => mem_univ _
  calc
    (∑ π : Equiv.Perm (Fin n), ∏ r : Fin k, g r (π (I r))) =
        ∑ π : Equiv.Perm (Fin n), G (permRestriction I hI π) := by
      apply Finset.sum_congr rfl
      intro π hπ
      rfl
    _ = ∑ J : InjectiveTuple k n,
        ∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) =>
          permRestriction I hI π = J)), G J := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun π => G (permRestriction I hI π))]
      apply Finset.sum_congr rfl
      intro J hJ
      apply Finset.sum_congr rfl
      intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
    _ = ∑ J : InjectiveTuple k n,
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) * G J := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hcard :
          (univ.filter (fun π : Equiv.Perm (Fin n) =>
            permRestriction I hI π = J)).card =
            Nat.card {π : Equiv.Perm (Fin n) //
              permRestriction I hI π = J} := by
        rw [Nat.card_eq_fintype_card]
        symm
        exact Fintype.card_subtype _
      rw [Finset.sum_const, nsmul_eq_mul, hcard,
        card_permRestriction_fiber I hI J]
    _ = (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
        ∑ J : InjectiveTuple k n, G J := by
      exact (Finset.mul_sum (univ : Finset (InjectiveTuple k n)) G
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ)).symm

/-! ## Degree-one collision patterns

The terms of the degree-one fourth moment are grouped by the equality pattern of their four rows.
This section evaluates the permutation sums for the patterns `3+1`, `2+2`, `2+1+1` and all
distinct as sums over injective target tuples.  For `3+1` the row and column zero-sum identities
reduce the sum to the fourth mass `Σ_{i,k} A_{ik}^4` (`sum_row_three_one_target_cancel`).
-/

/-- Injective pairs in `Fin n` as pairs of distinct elements. -/
def injectiveTwoEquiv {n : ℕ} : InjectiveTuple 2 n ≃
    {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun := fun J => ⟨(J.1 0, J.1 1), by
    intro h
    have hbad : (0 : Fin 2) = 1 := J.2 h
    omega
  ⟩
  invFun := fun p => ⟨![p.1.1, p.1.2], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (p.2 hxy)
    · exact False.elim (p.2 hxy.symm)
    · rfl
  ⟩
  left_inv := by
    intro J
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    rfl

lemma sum_injective_two {n : ℕ} (f g : Fin n → ℝ) :
    (∑ J : InjectiveTuple 2 n, f (J.1 0) * g (J.1 1)) =
      ∑ i : Fin n, f i * ∑ j ∈ (univ.erase i), g j := by
  classical
  have hsub :
      (∑ J : InjectiveTuple 2 n, f (J.1 0) * g (J.1 1)) =
        ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, f p.1.1 * g p.1.2 := by
    rw [Fintype.sum_equiv injectiveTwoEquiv]
    intro J
    rfl
  rw [hsub]
  rw [← Finset.sum_subtype (s := (univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 ≠ p.2)) (by simp) (fun p : Fin n × Fin n => f p.1 * g p.2)]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_ite]
  rw [Finset.sum_const_zero, add_zero]
  have hne :
      (∑ j ∈ (univ : Finset (Fin n)).filter (fun j => i ≠ j),
        f i * g j) =
        f i * ∑ j ∈ (univ.erase i), g j := by
    have hfilter :
        (univ.filter (fun j : Fin n => i ≠ j)) = (univ.erase i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · intro h
        exact ⟨Ne.symm h, trivial⟩
      · intro h
        exact Ne.symm h.1
    rw [hfilter, ← Finset.mul_sum]
  exact hne

lemma injectiveTwo_vector {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Function.Injective (![i, j] : Fin 2 → Fin n) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim (hij hxy)
  · exact False.elim (hij hxy.symm)
  · rfl

lemma sum_perm_two_cross {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 3 * A j (π j)) =
      (Nat.factorial (Nat.card (Set.compl
        (Set.range (![i, j] : Fin 2 → Fin n)))) : ℝ) *
        ∑ k : Fin n, A i k ^ 3 *
          ∑ l ∈ (univ.erase k), A j l := by
  let I : Fin 2 → Fin n := ![i, j]
  let g : Fin 2 → Fin n → ℝ :=
    ![fun k => A i k ^ 3, fun l => A j l]
  have hI : Function.Injective I := injectiveTwo_vector hij
  have h := sum_perm_prod_of_injective_row I hI g
  have h2 :
      (∑ π : Equiv.Perm (Fin n), A i (π (I 0)) ^ 3 * A j (π (I 1))) =
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ J : InjectiveTuple 2 n,
            A i (J.1 0) ^ 3 * A j (J.1 1) := by
    simpa [g, Fin.prod_univ_succ] using h
  have hsum := sum_injective_two (n := n)
    (fun k : Fin n => A i k ^ 3) (fun l : Fin n => A j l)
  rw [hsum] at h2
  simpa [I] using h2

lemma sum_row_three_one_target_cancel {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0)
    (hcol : ∀ j, ∑ i : Fin n, A i j = 0) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l) =
      ∑ i : Fin n, ∑ k : Fin n, A i k ^ 4 := by
  have hinner : ∀ i j : Fin n,
      (∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l) =
        -(∑ k : Fin n, A i k ^ 3 * A j k) := by
    intro i j
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [sum_erase_eq_sub (s := univ) (a := k) (mem_univ k), hrow j]
    ring
  have hfixed : ∀ i : Fin n,
      (∑ j ∈ (univ.erase i), -(∑ k : Fin n, A i k ^ 3 * A j k)) =
        ∑ k : Fin n, A i k ^ 4 := by
    intro i
    calc
      (∑ j ∈ (univ.erase i), -(∑ k : Fin n, A i k ^ 3 * A j k)) =
          -(∑ j ∈ (univ.erase i), ∑ k : Fin n, A i k ^ 3 * A j k) := by
            rw [Finset.sum_neg_distrib]
      _ = -(∑ k : Fin n, ∑ j ∈ (univ.erase i),
          A i k ^ 3 * A j k) := by
            rw [Finset.sum_comm]
      _ = -(∑ k : Fin n, A i k ^ 3 * ∑ j ∈ (univ.erase i), A j k) := by
            simp_rw [← Finset.mul_sum]
      _ = -(∑ k : Fin n, A i k ^ 3 * (-A i k)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [sum_erase_eq_sub (s := univ) (a := i) (mem_univ i), hcol k]
            ring
      _ = ∑ k : Fin n, A i k ^ 4 := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            ring
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          -(∑ k : Fin n, A i k ^ 3 * A j k) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hinner i j
    _ = ∑ i : Fin n, ∑ k : Fin n, A i k ^ 4 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hfixed i

lemma card_compl_range_injective_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Nat.card (Set.compl (Set.range (![i, j] : Fin 2 → Fin n))) = n - 2 := by
  let I : Fin 2 → Fin n := ![i, j]
  have hI : Function.Injective I := injectiveTwo_vector hij
  have hcomp := Set.ncard_compl (Set.range I)
  have hsets : Set.compl (Set.range I) = (Set.range I)ᶜ := by
    rfl
  have hrange : (Set.range I).ncard = 2 := by
    rw [Set.ncard_range_of_injective hI]
    simp
  rw [hsets]
  rw [Nat.card_coe_set_eq]
  rw [hrange] at hcomp
  simpa only [Nat.card_fin] using hcomp

lemma sum_perm_three_one_target {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 3 * A j (π j)) =
      (Nat.factorial (n - 2) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l := by
  have hpair : ∀ (i j : Fin n), i ≠ j →
      (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 3 * A j (π j)) =
        (Nat.factorial (n - 2) : ℝ) *
          ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l := by
    intro i j hij
    rw [sum_perm_two_cross A i j hij, card_compl_range_injective_two hij]
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 3 * A j (π j)) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          (Nat.factorial (n - 2) : ℝ) *
            (∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpair i j ((mem_erase.mp hj).1.symm)
    _ = (Nat.factorial (n - 2) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l := by
      calc
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            (Nat.factorial (n - 2) : ℝ) *
              (∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l)) =
            ∑ i : Fin n, (Nat.factorial (n - 2) : ℝ) *
              ∑ j ∈ (univ.erase i),
                (∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = (Nat.factorial (n - 2) : ℝ) *
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ k : Fin n, A i k ^ 3 * ∑ l ∈ (univ.erase k), A j l := by
          rw [← Finset.mul_sum]

lemma sum_perm_three_one_eq_factorial_mul_fourth
    {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0)
    (hcol : ∀ j, ∑ i : Fin n, A i j = 0) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 3 * A j (π j)) =
      (Nat.factorial (n - 2) : ℝ) *
        ∑ i : Fin n, ∑ k : Fin n, A i k ^ 4 := by
  rw [sum_perm_three_one_target,
    sum_row_three_one_target_cancel A hrow hcol]

lemma sum_perm_two_square_cross {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) ^ 2) =
      (Nat.factorial (Nat.card (Set.compl
        (Set.range (![i, j] : Fin 2 → Fin n)))) : ℝ) *
        ∑ k : Fin n, A i k ^ 2 *
          ∑ l ∈ (univ.erase k), A j l ^ 2 := by
  let I : Fin 2 → Fin n := ![i, j]
  let g : Fin 2 → Fin n → ℝ :=
    ![fun k => A i k ^ 2, fun l => A j l ^ 2]
  have hI : Function.Injective I := injectiveTwo_vector hij
  have h := sum_perm_prod_of_injective_row I hI g
  have h2 :
      (∑ π : Equiv.Perm (Fin n), A i (π (I 0)) ^ 2 * A j (π (I 1)) ^ 2) =
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ J : InjectiveTuple 2 n,
            A i (J.1 0) ^ 2 * A j (J.1 1) ^ 2 := by
    simpa [g, Fin.prod_univ_succ] using h
  have hsum := sum_injective_two (n := n)
    (fun k : Fin n => A i k ^ 2) (fun l : Fin n => A j l ^ 2)
  rw [hsum] at h2
  simpa [I] using h2

lemma sum_perm_two_square_target {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) ^ 2) =
      (Nat.factorial (n - 2) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2 := by
  have hpair : ∀ (i j : Fin n), i ≠ j →
      (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) ^ 2) =
        (Nat.factorial (n - 2) : ℝ) *
          ∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2 := by
    intro i j hij
    rw [sum_perm_two_square_cross A i j hij, card_compl_range_injective_two hij]
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) ^ 2) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          (Nat.factorial (n - 2) : ℝ) *
            (∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpair i j ((mem_erase.mp hj).1.symm)
    _ = (Nat.factorial (n - 2) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2 := by
      calc
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            (Nat.factorial (n - 2) : ℝ) *
              (∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2)) =
            ∑ i : Fin n, (Nat.factorial (n - 2) : ℝ) *
              ∑ j ∈ (univ.erase i),
                (∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = (Nat.factorial (n - 2) : ℝ) *
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ k : Fin n, A i k ^ 2 * ∑ l ∈ (univ.erase k), A j l ^ 2 := by
          rw [← Finset.mul_sum]

/-- Injective triples in `Fin n` as triples of pairwise distinct elements. -/
def injectiveThreeEquiv {n : ℕ} : InjectiveTuple 3 n ≃
    {p : Fin n × (Fin n × Fin n) //
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} where
  toFun := fun J => ⟨(J.1 0, (J.1 1, J.1 2)), by
    have h01 : J.1 0 ≠ J.1 1 := by
      intro h
      have hbad : (0 : Fin 3) = 1 := J.2 h
      omega
    have h02 : J.1 0 ≠ J.1 2 := by
      intro h
      have hbad : (0 : Fin 3) = 2 := J.2 h
      omega
    have h12 : J.1 1 ≠ J.1 2 := by
      intro h
      have hbad : (1 : Fin 3) = 2 := J.2 h
      omega
    exact ⟨h01, h02, h12⟩
  ⟩
  invFun := fun p => ⟨![p.1.1, p.1.2.1, p.1.2.2], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact False.elim (p.2.1 hxy)
    · exact False.elim (p.2.2.1 hxy)
    · exact False.elim (p.2.1 hxy.symm)
    · rfl
    · exact False.elim (p.2.2.2 hxy)
    · exact False.elim (p.2.2.1 hxy.symm)
    · exact False.elim (p.2.2.2 hxy.symm)
    · rfl
  ⟩
  left_inv := by
    intro J
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i, j, k⟩, h⟩
    rfl

lemma sum_injective_three {n : ℕ} (f g h : Fin n → ℝ) :
    (∑ J : InjectiveTuple 3 n, f (J.1 0) * g (J.1 1) * h (J.1 2)) =
      ∑ i : Fin n, f i *
        ∑ j ∈ (univ.erase i), g j *
          ∑ k ∈ (univ.erase i).erase j, h k := by
  classical
  have hsub :
      (∑ J : InjectiveTuple 3 n, f (J.1 0) * g (J.1 1) * h (J.1 2)) =
        ∑ p : {p : Fin n × (Fin n × Fin n) //
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2},
          f p.1.1 * g p.1.2.1 * h p.1.2.2 := by
    rw [Fintype.sum_equiv injectiveThreeEquiv]
    intro J
    rfl
  rw [hsub]
  rw [← Finset.sum_subtype (s :=
    (univ : Finset (Fin n × (Fin n × Fin n))).filter
      (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)) (by simp)
    (fun p : Fin n × (Fin n × Fin n) => f p.1 * g p.2.1 * h p.2.2)]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_prod_type]
  have hpoint : ∀ j : Fin n,
      (∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * g j * h k else 0) =
        if i ≠ j then f i * g j * ∑ k ∈ (univ.erase i).erase j, h k else 0 := by
    intro j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
      rw [Finset.sum_ite]
      rw [Finset.sum_const_zero, add_zero]
      have hfilter :
          (univ.filter (fun k : Fin n => i ≠ k ∧ j ≠ k)) =
            (univ.erase i).erase j := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · intro hk
          exact ⟨hk.2.symm, ⟨hk.1.symm, trivial⟩⟩
        · intro hk
          exact ⟨hk.2.1.symm, hk.1.symm⟩
      rw [hfilter, ← Finset.mul_sum]
  simp_rw [hpoint]
  rw [Finset.sum_ite]
  try simp only [Finset.mem_univ, true_and]
  rw [Finset.sum_const_zero, add_zero]
  have hfilter :
      (univ.filter (fun j : Fin n => i ≠ j)) = (univ.erase i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro h
      exact ⟨h.symm, trivial⟩
    · intro h
      exact h.1.symm
  rw [hfilter]
  have hassoc : ∀ x : Fin n,
      f i * g x * (∑ k ∈ (univ.erase i).erase x, h k) =
        f i * (g x * ∑ k ∈ (univ.erase i).erase x, h k) := by
    intro x
    ring
  simp_rw [hassoc]
  rw [← Finset.mul_sum]

/-- Injective quadruples in `Fin n` as quadruples of pairwise distinct elements. -/
def injectiveFourEquiv {n : ℕ} : InjectiveTuple 4 n ≃
    {p : Fin n × (Fin n × (Fin n × Fin n)) //
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2} where
  toFun := fun J => ⟨(J.1 0, (J.1 1, (J.1 2, J.1 3))), by
    have h01 : J.1 0 ≠ J.1 1 := by
      intro h
      have hbad : (0 : Fin 4) = 1 := J.2 h
      omega
    have h02 : J.1 0 ≠ J.1 2 := by
      intro h
      have hbad : (0 : Fin 4) = 2 := J.2 h
      omega
    have h03 : J.1 0 ≠ J.1 3 := by
      intro h
      have hbad : (0 : Fin 4) = 3 := J.2 h
      omega
    have h12 : J.1 1 ≠ J.1 2 := by
      intro h
      have hbad : (1 : Fin 4) = 2 := J.2 h
      omega
    have h13 : J.1 1 ≠ J.1 3 := by
      intro h
      have hbad : (1 : Fin 4) = 3 := J.2 h
      omega
    have h23 : J.1 2 ≠ J.1 3 := by
      intro h
      have hbad : (2 : Fin 4) = 3 := J.2 h
      omega
    exact ⟨h01, h02, h03, h12, h13, h23⟩
  ⟩
  invFun := fun p => ⟨![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · simpa using p.2.1 hxy
    · simpa using p.2.2.1 hxy
    · simpa using p.2.2.2.1 hxy
    · simpa using p.2.1 hxy.symm
    · rfl
    · simpa using p.2.2.2.2.1 hxy
    · simpa using p.2.2.2.2.2.1 hxy
    · simpa using p.2.2.1 hxy.symm
    · simpa using p.2.2.2.2.1 hxy.symm
    · rfl
    · simpa using p.2.2.2.2.2.2 hxy
    · simpa using p.2.2.2.1 hxy.symm
    · simpa using p.2.2.2.2.2.1 hxy.symm
    · simpa using p.2.2.2.2.2.2 hxy.symm
    · rfl
  ⟩
  left_inv := by
    intro J
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i, j, k, l⟩, h⟩
    rfl

lemma sum_injective_four {n : ℕ} (f g h k : Fin n → ℝ) :
    (∑ J : InjectiveTuple 4 n,
      f (J.1 0) * g (J.1 1) * h (J.1 2) * k (J.1 3)) =
      ∑ i : Fin n, f i *
        ∑ j ∈ (univ.erase i), g j *
          ∑ l ∈ (univ.erase i).erase j, h l *
            ∑ m ∈ ((univ.erase i).erase j).erase l, k m := by
  classical
  have hsub :
      (∑ J : InjectiveTuple 4 n,
        f (J.1 0) * g (J.1 1) * h (J.1 2) * k (J.1 3)) =
        ∑ p : {p : Fin n × (Fin n × (Fin n × Fin n)) //
          p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
          p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2},
          f p.1.1 * g p.1.2.1 * h p.1.2.2.1 * k p.1.2.2.2 := by
    rw [Fintype.sum_equiv injectiveFourEquiv]
    intro J
    rfl
  rw [hsub]
  rw [← Finset.sum_subtype (s :=
    (univ : Finset (Fin n × (Fin n × (Fin n × Fin n)))).filter
      (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
        p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2)) (by simp)
    (fun p : Fin n × (Fin n × (Fin n × Fin n)) =>
      f p.1 * g p.2.1 * h p.2.2.1 * k p.2.2.2)]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Fintype.sum_prod_type]
  have hpoint2 : ∀ j l : Fin n,
      (∑ m : Fin n,
        if i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m then
          f i * g j * h l * k m else 0) =
        if i ≠ j ∧ i ≠ l ∧ j ≠ l then
          f i * g j * h l * ∑ m ∈ ((univ.erase i).erase j).erase l, k m
        else 0 := by
    intro j l
    by_cases hij : i = j
    · subst j
      simp
    · by_cases hil : i = l
      · subst l
        simp
      · by_cases hjl : j = l
        · subst l
          simp
        · simp [hij, hil, hjl]
          rw [Finset.sum_ite]
          rw [Finset.sum_const_zero, add_zero]
          have hfilter :
              (univ.filter (fun m : Fin n =>
                i ≠ m ∧ j ≠ m ∧ l ≠ m)) =
                ((univ.erase i).erase j).erase l := by
            ext m
            simp only [mem_filter, mem_univ, true_and, mem_erase]
            constructor
            · intro hm
              exact ⟨hm.2.2.symm, ⟨hm.2.1.symm, ⟨hm.1.symm, trivial⟩⟩⟩
            · intro hm
              exact ⟨hm.2.2.1.symm, hm.2.1.symm, hm.1.symm⟩
          rw [hfilter, ← Finset.mul_sum]
  simp_rw [hpoint2]
  simp_rw [Finset.sum_ite]
  try simp only [Finset.mem_univ, true_and]
  simp only [Finset.sum_const_zero, add_zero]
  have houter : ∀ x : Fin n,
      (∑ x_1 ∈ (univ : Finset (Fin n)).filter
        (fun x_1 => i ≠ x ∧ i ≠ x_1 ∧ x ≠ x_1),
        f i * g x * h x_1 *
          ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) =
        if i ≠ x then
          ∑ x_1 ∈ (univ : Finset (Fin n)).filter
            (fun x_1 => i ≠ x_1 ∧ x ≠ x_1),
            f i * g x * h x_1 *
              ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m
        else 0 := by
    intro x
    by_cases hix : i = x
    · subst x
      simp
    · simp [hix]
  simp_rw [houter]
  rw [Finset.sum_ite]
  try simp only [Finset.mem_univ, true_and]
  rw [Finset.sum_const_zero, add_zero]
  have hfilterj :
      (univ.filter (fun j : Fin n => i ≠ j)) = (univ.erase i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro h
      exact ⟨h.symm, trivial⟩
    · intro h
      exact h.1.symm
  rw [hfilterj]
  have hfilterl : ∀ j : Fin n,
      (univ.filter (fun l : Fin n => i ≠ l ∧ j ≠ l)) =
        (univ.erase i).erase j := by
    intro j
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro h
      exact ⟨h.2.symm, ⟨h.1.symm, trivial⟩⟩
    · intro h
      exact ⟨h.2.1.symm, h.1.symm⟩
  simp_rw [hfilterl]
  calc
    (∑ x ∈ univ.erase i,
        ∑ x_1 ∈ (univ.erase i).erase x,
          f i * g x * h x_1 *
            ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) =
      ∑ x ∈ univ.erase i,
        f i * (g x *
          ∑ x_1 ∈ (univ.erase i).erase x,
            h x_1 * ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ x_1 ∈ (univ.erase i).erase x,
            f i * g x * h x_1 *
              ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) =
            ∑ x_1 ∈ (univ.erase i).erase x,
              (f i * g x) * (h x_1 *
                ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) := by
          apply Finset.sum_congr rfl
          intro x_1 hx_1
          ring
        _ = (f i * g x) *
            ∑ x_1 ∈ (univ.erase i).erase x,
              h x_1 * ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m := by
          symm
          exact Finset.mul_sum ((univ.erase i).erase x)
            (fun x_1 => h x_1 *
              ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) (f i * g x)
        _ = f i * (g x *
            ∑ x_1 ∈ (univ.erase i).erase x,
              h x_1 * ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) := by
          ring
    _ = f i * ∑ x ∈ univ.erase i,
        g x * ∑ x_1 ∈ (univ.erase i).erase x,
          h x_1 * ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m := by
      symm
      exact Finset.mul_sum (univ.erase i)
        (fun x => g x *
          ∑ x_1 ∈ (univ.erase i).erase x,
            h x_1 * ∑ m ∈ ((univ.erase i).erase x).erase x_1, k m) (f i)

lemma injectiveFour_vector {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Function.Injective (![i, j, k, l] : Fin 4 → Fin n) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim (hij hxy)
  · exact False.elim (hik hxy)
  · exact False.elim (hil hxy)
  · exact False.elim (hij hxy.symm)
  · rfl
  · exact False.elim (hjk hxy)
  · exact False.elim (hjl hxy)
  · exact False.elim (hik hxy.symm)
  · exact False.elim (hjk hxy.symm)
  · rfl
  · exact False.elim (hkl hxy)
  · exact False.elim (hil hxy.symm)
  · exact False.elim (hjl hxy.symm)
  · exact False.elim (hkl hxy.symm)
  · rfl

lemma sum_perm_four_distinct {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j k l : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∑ π : Equiv.Perm (Fin n),
      A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
      (Nat.factorial (Nat.card (Set.compl
        (Set.range (![i, j, k, l] : Fin 4 → Fin n)))) : ℝ) *
        ∑ J : InjectiveTuple 4 n,
          A i (J.1 0) * A j (J.1 1) * A k (J.1 2) * A l (J.1 3) := by
  let I : Fin 4 → Fin n := ![i, j, k, l]
  let g : Fin 4 → Fin n → ℝ :=
    ![fun x => A i x, fun y => A j y, fun z => A k z, fun w => A l w]
  have hI : Function.Injective I := injectiveFour_vector hij hik hil hjk hjl hkl
  have h := sum_perm_prod_of_injective_row I hI g
  have h2 :
      (∑ π : Equiv.Perm (Fin n),
        A i (π (I 0)) * A j (π (I 1)) * A k (π (I 2)) * A l (π (I 3))) =
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ J : InjectiveTuple 4 n,
            A i (J.1 0) * A j (J.1 1) * A k (J.1 2) * A l (J.1 3) := by
    simpa [g, Fin.prod_univ_succ, mul_assoc] using h
  simpa [I] using h2

lemma card_compl_range_injective_four {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Nat.card (Set.compl (Set.range (![i, j, k, l] : Fin 4 → Fin n))) = n - 4 := by
  let I : Fin 4 → Fin n := ![i, j, k, l]
  have hI : Function.Injective I := injectiveFour_vector hij hik hil hjk hjl hkl
  have hcomp := Set.ncard_compl (Set.range I)
  have hsets : Set.compl (Set.range I) = (Set.range I)ᶜ := by
    rfl
  have hrange : (Set.range I).ncard = 4 := by
    rw [Set.ncard_range_of_injective hI]
    simp
  rw [hsets]
  rw [Nat.card_coe_set_eq]
  rw [hrange] at hcomp
  simpa only [Nat.card_fin] using hcomp

lemma sum_perm_four_distinct_target {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k,
          ∑ π : Equiv.Perm (Fin n),
            A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
      (Nat.factorial (n - 4) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ x : Fin n, A i x *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z *
                    ∑ w ∈ ((univ.erase x).erase y).erase z, A l w := by
  have hpair : ∀ (i j k l : Fin n), i ≠ j → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → k ≠ l →
      (∑ π : Equiv.Perm (Fin n),
        A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
        (Nat.factorial (n - 4) : ℝ) *
          (∑ x : Fin n, A i x *
            ∑ y ∈ (univ.erase x), A j y *
              ∑ z ∈ (univ.erase x).erase y, A k z *
                ∑ w ∈ ((univ.erase x).erase y).erase z, A l w) := by
    intro i j k l hij hik hil hjk hjl hkl
    have hmix := sum_perm_four_distinct A i j k l hij hik hil hjk hjl hkl
    rw [card_compl_range_injective_four hij hik hil hjk hjl hkl] at hmix
    have hsum := sum_injective_four (n := n)
      (fun x : Fin n => A i x) (fun y : Fin n => A j y)
      (fun z : Fin n => A k z) (fun w : Fin n => A l w)
    rw [hsum] at hmix
    simpa [mul_assoc] using hmix
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ∑ π : Equiv.Perm (Fin n),
              A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              (Nat.factorial (n - 4) : ℝ) *
                (∑ x : Fin n, A i x *
                  ∑ y ∈ (univ.erase x), A j y *
                    ∑ z ∈ (univ.erase x).erase y, A k z *
                      ∑ w ∈ ((univ.erase x).erase y).erase z, A l w) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      exact hpair i j k l ((mem_erase.mp hj).1.symm)
        ((mem_erase.mp (mem_erase.mp hk).2).1.symm)
        ((mem_erase.mp (mem_erase.mp (mem_erase.mp hl).2).2).1.symm)
        ((mem_erase.mp hk).1.symm)
        ((mem_erase.mp (mem_erase.mp hl).2).1.symm)
        ((mem_erase.mp hl).1.symm)
    _ = (Nat.factorial (n - 4) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ x : Fin n, A i x *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z *
                    ∑ w ∈ ((univ.erase x).erase y).erase z, A l w := by
      calc
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                (Nat.factorial (n - 4) : ℝ) *
                  (∑ x : Fin n, A i x *
                    ∑ y ∈ (univ.erase x), A j y *
                      ∑ z ∈ (univ.erase x).erase y, A k z *
                        ∑ w ∈ ((univ.erase x).erase y).erase z, A l w)) =
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ k ∈ (univ.erase i).erase j,
                (Nat.factorial (n - 4) : ℝ) *
                  ∑ l ∈ ((univ.erase i).erase j).erase k,
                    (∑ x : Fin n, A i x *
                      ∑ y ∈ (univ.erase x), A j y *
                        ∑ z ∈ (univ.erase x).erase y, A k z *
                          ∑ w ∈ ((univ.erase x).erase y).erase z, A l w) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              (Nat.factorial (n - 4) : ℝ) *
                ∑ k ∈ (univ.erase i).erase j,
                  ∑ l ∈ ((univ.erase i).erase j).erase k,
                    (∑ x : Fin n, A i x *
                      ∑ y ∈ (univ.erase x), A j y *
                        ∑ z ∈ (univ.erase x).erase y, A k z *
                          ∑ w ∈ ((univ.erase x).erase y).erase z, A l w) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.mul_sum]
        _ = ∑ i : Fin n, (Nat.factorial (n - 4) : ℝ) *
              ∑ j ∈ (univ.erase i),
                ∑ k ∈ (univ.erase i).erase j,
                  ∑ l ∈ ((univ.erase i).erase j).erase k,
                    (∑ x : Fin n, A i x *
                      ∑ y ∈ (univ.erase x), A j y *
                        ∑ z ∈ (univ.erase x).erase y, A k z *
                          ∑ w ∈ ((univ.erase x).erase y).erase z, A l w) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = (Nat.factorial (n - 4) : ℝ) *
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ k ∈ (univ.erase i).erase j,
                ∑ l ∈ ((univ.erase i).erase j).erase k,
                  ∑ x : Fin n, A i x *
                    ∑ y ∈ (univ.erase x), A j y *
                      ∑ z ∈ (univ.erase x).erase y, A k z *
                        ∑ w ∈ ((univ.erase x).erase y).erase z, A l w := by
          rw [← Finset.mul_sum]

lemma injectiveThree_vector {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (![i, j, k] : Fin 3 → Fin n) := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim (hij hxy)
  · exact False.elim (hik hxy)
  · exact False.elim (hij hxy.symm)
  · rfl
  · exact False.elim (hjk hxy)
  · exact False.elim (hik hxy.symm)
  · exact False.elim (hjk hxy.symm)
  · rfl

lemma sum_perm_three_mixed {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) * A k (π k)) =
      (Nat.factorial (Nat.card (Set.compl
        (Set.range (![i, j, k] : Fin 3 → Fin n)))) : ℝ) *
        ∑ J : InjectiveTuple 3 n,
          A i (J.1 0) ^ 2 * A j (J.1 1) * A k (J.1 2) := by
  let I : Fin 3 → Fin n := ![i, j, k]
  let g : Fin 3 → Fin n → ℝ :=
    ![fun x => A i x ^ 2, fun y => A j y, fun z => A k z]
  have hI : Function.Injective I := injectiveThree_vector hij hik hjk
  have h := sum_perm_prod_of_injective_row I hI g
  have h2 :
      (∑ π : Equiv.Perm (Fin n),
        A i (π (I 0)) ^ 2 * A j (π (I 1)) * A k (π (I 2))) =
        (Nat.factorial (Nat.card (Set.compl (Set.range I))) : ℝ) *
          ∑ J : InjectiveTuple 3 n,
            A i (J.1 0) ^ 2 * A j (J.1 1) * A k (J.1 2) := by
    simpa [g, Fin.prod_univ_succ, mul_assoc] using h
  simpa [I] using h2

lemma card_compl_range_injective_three {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card (Set.compl (Set.range (![i, j, k] : Fin 3 → Fin n))) = n - 3 := by
  let I : Fin 3 → Fin n := ![i, j, k]
  have hI : Function.Injective I := injectiveThree_vector hij hik hjk
  have hcomp := Set.ncard_compl (Set.range I)
  have hsets : Set.compl (Set.range I) = (Set.range I)ᶜ := by
    rfl
  have hrange : (Set.range I).ncard = 3 := by
    rw [Set.ncard_range_of_injective hI]
    simp
  rw [hsets]
  rw [Nat.card_coe_set_eq]
  rw [hrange] at hcomp
  simpa only [Nat.card_fin] using hcomp

lemma sum_perm_three_mixed_target {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) * A k (π k)) =
      (Nat.factorial (n - 3) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ x : Fin n, A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A j y *
                ∑ z ∈ (univ.erase x).erase y, A k z := by
  have hpair : ∀ (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
      (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) * A k (π k)) =
        (Nat.factorial (n - 3) : ℝ) *
          (∑ x : Fin n, A i x ^ 2 *
            ∑ y ∈ (univ.erase x), A j y *
              ∑ z ∈ (univ.erase x).erase y, A k z) := by
    intro i j k hij hik hjk
    have hmix := sum_perm_three_mixed A i j k hij hik hjk
    rw [card_compl_range_injective_three hij hik hjk] at hmix
    have hsum := sum_injective_three (n := n)
      (fun x : Fin n => A i x ^ 2) (fun y : Fin n => A j y) (fun z : Fin n => A k z)
    rw [hsum] at hmix
    simpa [mul_assoc] using hmix
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 2 * A j (π j) * A k (π k)) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            (Nat.factorial (n - 3) : ℝ) *
              (∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      exact hpair i j k ((mem_erase.mp hj).1.symm)
        ((mem_erase.mp (mem_erase.mp hk).2).1.symm)
        ((mem_erase.mp hk).1.symm)
    _ = (Nat.factorial (n - 3) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ x : Fin n, A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A j y *
                ∑ z ∈ (univ.erase x).erase y, A k z := by
      calc
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              (Nat.factorial (n - 3) : ℝ) *
                (∑ x : Fin n, A i x ^ 2 *
                  ∑ y ∈ (univ.erase x), A j y *
                    ∑ z ∈ (univ.erase x).erase y, A k z)) =
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              (Nat.factorial (n - 3) : ℝ) *
                ∑ k ∈ (univ.erase i).erase j,
                  (∑ x : Fin n, A i x ^ 2 *
                    ∑ y ∈ (univ.erase x), A j y *
                      ∑ z ∈ (univ.erase x).erase y, A k z) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.mul_sum]
        _ = ∑ i : Fin n, (Nat.factorial (n - 3) : ℝ) *
              ∑ j ∈ (univ.erase i),
                ∑ k ∈ (univ.erase i).erase j,
                  (∑ x : Fin n, A i x ^ 2 *
                    ∑ y ∈ (univ.erase x), A j y *
                      ∑ z ∈ (univ.erase x).erase y, A k z) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = (Nat.factorial (n - 3) : ℝ) *
            ∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ k ∈ (univ.erase i).erase j,
                ∑ x : Fin n, A i x ^ 2 *
                  ∑ y ∈ (univ.erase x), A j y *
                    ∑ z ∈ (univ.erase x).erase y, A k z := by
          rw [← Finset.mul_sum]

/-! ## The degree-one row partition

The sum over four rows `(i₀, i₁, i₂, i₃)` is split by their equality pattern, and the
degree-one fourth moment is written accordingly
(`sum_perm_coeffRepresentation_degreeOne_row_partition`). -/

namespace DegreeOneRowPartition

lemma sum_univ_eq_add_erase {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → ℝ) (a : β) :
    (∑ x : β, f x) = f a + ∑ x ∈ (Finset.univ.erase a), f x := by
  rw [Finset.sum_erase_eq_sub (s := (Finset.univ : Finset β)) (a := a)
    (Finset.mem_univ a)]
  ring

lemma sum_univ_eq_two_add_erase {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → ℝ) {a b : β} (hab : a ≠ b) :
    (∑ x : β, f x) = f a + f b +
      ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
  rw [Finset.sum_erase_eq_sub (s := Finset.univ.erase a) (a := b)
      (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_eq_sub (s := (Finset.univ : Finset β)) (a := a)
      (Finset.mem_univ a)]
  ring

lemma sum_finset_eq_add_erase {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → ℝ) {a : β} (ha : a ∈ s) :
    (∑ x ∈ s, f x) = f a + ∑ x ∈ s.erase a, f x := by
  rw [Finset.sum_erase_eq_sub (s := s) (a := a) ha]
  ring

lemma sum_four_slots_partition {β : Type*} [Fintype β] [DecidableEq β]
    (F : β → β → β → β → ℝ) :
    (∑ i0 : β, ∑ i1 : β, ∑ i2 : β, ∑ i3 : β, F i0 i1 i2 i3) =
      ∑ i : β,
        (F i i i i +
          ∑ j ∈ (univ.erase i), F i i i j +
          ∑ j ∈ (univ.erase i),
            (F i i j i + F i i j j +
              ∑ k ∈ (univ.erase i).erase j, F i i j k) +
          ∑ j ∈ (univ.erase i),
            (F i j i i + F i j i j +
              ∑ k ∈ (univ.erase i).erase j, F i j i k +
              F i j j i + F i j j j +
              ∑ k ∈ (univ.erase i).erase j, F i j j k +
              ∑ k ∈ (univ.erase i).erase j,
                (F i j k i + F i j k j + F i j k k +
                  ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l))) := by
  classical
  have hlast : ∀ (i j k : β), i ≠ j → i ≠ k → j ≠ k →
      (∑ l : β, F i j k l) =
        F i j k i + F i j k j + F i j k k +
          ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l := by
    intro i j k hij hik hjk
    rw [sum_univ_eq_two_add_erase (a := i) (b := j)
      (fun l : β => F i j k l) hij]
    rw [sum_finset_eq_add_erase ((univ.erase i).erase j)
      (fun l : β => F i j k l)
      (mem_erase.2 ⟨hjk.symm, mem_erase.2 ⟨hik.symm, mem_univ _⟩⟩)]
    ring
  have hpair : ∀ (i : β),
      (∑ k : β, ∑ l : β, F i i k l) =
        F i i i i + ∑ l ∈ univ.erase i, F i i i l +
          ∑ k ∈ univ.erase i,
            (F i i k i + F i i k k +
              ∑ l ∈ (univ.erase i).erase k, F i i k l) := by
    intro i
    rw [sum_univ_eq_add_erase (fun k : β => ∑ l : β, F i i k l) i]
    rw [sum_univ_eq_add_erase (fun l : β => F i i i l) i]
    apply congrArg (fun z => F i i i i + ∑ l ∈ univ.erase i, F i i i l + z)
    apply Finset.sum_congr rfl
    intro k hk
    rw [sum_univ_eq_two_add_erase (a := i) (b := k)
      (fun l : β => F i i k l) (mem_erase.mp hk).1.symm]
  have hbranch : ∀ (i j : β) (hij : i ≠ j),
      (∑ k : β, ∑ l : β, F i j k l) =
        (F i j i i + F i j i j +
          ∑ l ∈ (univ.erase i).erase j, F i j i l) +
        (F i j j i + F i j j j +
          ∑ l ∈ (univ.erase i).erase j, F i j j l) +
        ∑ k ∈ (univ.erase i).erase j,
          (F i j k i + F i j k j + F i j k k +
            ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l) := by
    intro i j hij
    have hji : j ≠ i := hij.symm
    rw [sum_univ_eq_add_erase (fun k : β => ∑ l : β, F i j k l) i]
    rw [sum_univ_eq_two_add_erase (a := i) (b := j)
      (fun l : β => F i j i l) hij]
    rw [sum_finset_eq_add_erase (univ.erase i)
      (fun k : β => ∑ l : β, F i j k l)
      (mem_erase.2 ⟨hji, mem_univ _⟩)]
    rw [sum_univ_eq_two_add_erase (a := i) (b := j)
      (fun l : β => F i j j l) hij]
    have hres :
        (∑ k ∈ (univ.erase i).erase j, ∑ l : β, F i j k l) =
          ∑ k ∈ (univ.erase i).erase j,
            (F i j k i + F i j k j + F i j k k +
              ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hki : i ≠ k := (mem_erase.mp (mem_erase.mp hk).2).1.symm
      have hkj : j ≠ k := (mem_erase.mp hk).1.symm
      exact hlast i j k hij hki hkj
    rw [hres]
    ring
  apply Finset.sum_congr rfl
  intro i hi
  rw [sum_univ_eq_add_erase (fun j : β => ∑ k : β, ∑ l : β, F i j k l) i]
  rw [hpair i]
  apply congrArg (fun z =>
    (F i i i i + ∑ j ∈ univ.erase i, F i i i j +
      ∑ j ∈ univ.erase i,
        (F i i j i + F i i j j +
          ∑ k ∈ (univ.erase i).erase j, F i i j k)) + z)
  apply Finset.sum_congr rfl
  intro j hj
  convert hbranch i j (mem_erase.mp hj).1.symm using 1 ; ring

/-- Functions on `Fin 4` as quadruples. -/
def fourFunctionEquiv {β : Type*} : (Fin 4 → β) ≃ (β × β × β × β) where
  toFun := fun f => (f 0, f 1, f 2, f 3)
  invFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv := by
    intro f
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨a, b, c, d⟩
    rfl

/-- The degree-one fourth moment on `S_n`, with the sum over the four rows split by their
equality pattern. -/
lemma sum_perm_coeffRepresentation_degreeOne_row_partition (n : ℕ)
    (a : CoefficientArray 1 n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) =
      let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
        ∑ π : Equiv.Perm (Fin n),
          ∏ r : Fin 4,
            a (orderedTupleSingleton (![i0, i1, i2, i3] r))
              (orderedTupleSingleton (π (![i0, i1, i2, i3] r)))
      ∑ i : Fin n,
        (F i i i i +
          ∑ j ∈ (univ.erase i), F i i i j +
          ∑ j ∈ (univ.erase i),
            (F i i j i + F i i j j +
              ∑ k ∈ (univ.erase i).erase j, F i i j k) +
          ∑ j ∈ (univ.erase i),
            (F i j i i + F i j i j +
              ∑ k ∈ (univ.erase i).erase j, F i j i k +
              F i j j i + F i j j j +
              ∑ k ∈ (univ.erase i).erase j, F i j j k +
              ∑ k ∈ (univ.erase i).erase j,
                (F i j k i + F i j k j + F i j k k +
                  ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l))) := by
  classical
  let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
    ∑ π : Equiv.Perm (Fin n),
      ∏ r : Fin 4,
        a (orderedTupleSingleton (![i0, i1, i2, i3] r))
          (orderedTupleSingleton (π (![i0, i1, i2, i3] r)))
  change (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) =
    ∑ i : Fin n,
      (F i i i i +
        ∑ j ∈ (univ.erase i), F i i i j +
        ∑ j ∈ (univ.erase i),
          (F i i j i + F i i j j +
            ∑ k ∈ (univ.erase i).erase j, F i i j k) +
        ∑ j ∈ (univ.erase i),
          (F i j i i + F i j i j +
            ∑ k ∈ (univ.erase i).erase j, F i j i k +
            F i j j i + F i j j j +
            ∑ k ∈ (univ.erase i).erase j, F i j j k +
            ∑ k ∈ (univ.erase i).erase j,
              (F i j k i + F i j k j + F i j k k +
                ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l)))
  calc
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) =
        ∑ π : Equiv.Perm (Fin n),
          (∑ i : Fin n,
            a (orderedTupleSingleton i)
              (orderedTupleSingleton (π i))) ^ 4 := by
      refine Finset.sum_congr rfl ?_
      intro π hπ
      rw [coefficientRepresentation_degreeOne]
    _ = ∑ π : Equiv.Perm (Fin n),
          ∑ c : Fin 4 → Fin n,
            ∏ r : Fin 4,
              a (orderedTupleSingleton (c r))
                (orderedTupleSingleton (π (c r))) := by
      refine Finset.sum_congr rfl ?_
      intro π hπ
      rw [sum_pow_four_eq_sum_pi]
    _ = ∑ c : Fin 4 → Fin n, ∑ π : Equiv.Perm (Fin n),
          ∏ r : Fin 4,
            a (orderedTupleSingleton (c r))
              (orderedTupleSingleton (π (c r))) := by
      rw [Finset.sum_comm]
    _ = ∑ c : (Fin n × Fin n × Fin n × Fin n),
          F c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      rw [Fintype.sum_equiv fourFunctionEquiv]
      intro c
      simp only [fourFunctionEquiv]
      have hc : c = ![c 0, c 1, c 2, c 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hc]
      rfl
    _ = _ := by
      simpa only [Fintype.sum_prod_type, Prod.fst, Prod.snd] using
        (sum_four_slots_partition F)

end DegreeOneRowPartition

/-! ## The degree-one all-distinct pattern

Sums over distinct elements of a zero-sum function, used for the terms whose four rows are
distinct.  The four row/column slots stay signed until the zero-sum identities have been applied.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sum_erase_two_eq_neg {f : α → ℝ} (hf : ∑ x : α, f x = 0)
    {a b : α} (hab : a ≠ b) :
    ∑ x ∈ (univ.erase a).erase b, f x = -(f a + f b) := by
  rw [sum_erase_eq_sub (s := univ.erase a) (a := b)
      (mem_erase.2 ⟨hab.symm, mem_univ _⟩),
    sum_erase_eq_sub (s := univ) (a := a) (mem_univ a)]
  rw [hf]
  ring

lemma sum_erase_three_eq_neg {f : α → ℝ} (hf : ∑ x : α, f x = 0)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x ∈ ((univ.erase a).erase b).erase c, f x = -(f a + f b + f c) := by
  have hbc' : b ∈ univ.erase a := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  have hc' : c ∈ (univ.erase a).erase b :=
    mem_erase.2 ⟨hbc.symm, mem_erase.2 ⟨hac.symm, mem_univ _⟩⟩
  rw [sum_erase_eq_sub (s := (univ.erase a).erase b) (a := c) hc',
    sum_erase_eq_sub (s := univ.erase a) (a := b) hbc',
    sum_erase_eq_sub (s := univ) (a := a) (mem_univ a)]
  rw [hf]
  ring

/-! ## The degree-one `2+1+1` pattern

The terms whose rows take the pattern `(i, i, j, k)`: after reindexing the targets, a signed
zero-sum cancellation is applied before the remaining collision terms are bounded by the fourth
mass.
-/

lemma mixed_fixed_target_cancel {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0)
    (hcol : ∀ j, ∑ i : Fin n, A i j = 0)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ k ∈ (univ.erase i).erase j,
      ∑ x : Fin n, A i x ^ 2 *
        ∑ y ∈ (univ.erase x), A j y *
          ∑ z ∈ (univ.erase x).erase y, A k z) =
      ∑ x : Fin n, ∑ y ∈ (univ.erase x),
        A i x ^ 2 * A j y * (A i x + A j x + A i y + A j y) := by
  have hcolX : ∀ x : Fin n,
      (∑ k ∈ (univ.erase i).erase j, A k x) = -(A i x + A j x) := by
    intro x
    exact sum_erase_two_eq_neg (hcol x) hij
  have hrowZ : ∀ k x y : Fin n, y ∈ (univ.erase x) →
      (∑ z ∈ (univ.erase x).erase y, A k z) = -(A k x + A k y) := by
    intro k x y hy
    exact sum_erase_two_eq_neg (hrow k) ((mem_erase.mp hy).1.symm)
  have hK : ∀ x y : Fin n, y ∈ (univ.erase x) →
      (∑ k ∈ (univ.erase i).erase j,
        A i x ^ 2 * A j y * (-(A k x + A k y))) =
        A i x ^ 2 * A j y * (A i x + A j x + A i y + A j y) := by
    intro x y hy
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      hcolX x, hcolX y]
    ring
  have hswap :
      (∑ k ∈ (univ.erase i).erase j,
        ∑ x : Fin n, A i x ^ 2 *
          ∑ y ∈ (univ.erase x), A j y *
            ∑ z ∈ (univ.erase x).erase y, A k z) =
        ∑ x : Fin n, ∑ y ∈ (univ.erase x),
          ∑ k ∈ (univ.erase i).erase j,
            A i x ^ 2 * A j y * (-(A k x + A k y)) := by
    calc
      (∑ k ∈ (univ.erase i).erase j,
          ∑ x : Fin n, A i x ^ 2 *
            ∑ y ∈ (univ.erase x), A j y *
              ∑ z ∈ (univ.erase x).erase y, A k z) =
          ∑ k ∈ (univ.erase i).erase j,
            ∑ x : Fin n, A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A j y *
                (-(A k x + A k y)) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro x hx
        apply congrArg (fun z => A i x ^ 2 * z)
        apply Finset.sum_congr rfl
        intro y hy
        rw [hrowZ k x y hy]
      _ = ∑ x : Fin n, ∑ k ∈ (univ.erase i).erase j,
            A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A j y * (-(A k x + A k y)) := by
        rw [Finset.sum_comm]
      _ = ∑ x : Fin n, ∑ y ∈ (univ.erase x),
            ∑ k ∈ (univ.erase i).erase j,
              A i x ^ 2 * A j y * (-(A k x + A k y)) := by
        apply Finset.sum_congr rfl
        intro x hx
        calc
          (∑ k ∈ (univ.erase i).erase j,
            A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y * (-(A k x + A k y))) =
              ∑ k ∈ (univ.erase i).erase j,
                ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * (A j y * (-(A k x + A k y))) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [← Finset.mul_sum]
          _ = ∑ y ∈ (univ.erase x),
              ∑ k ∈ (univ.erase i).erase j,
                A i x ^ 2 * (A j y * (-(A k x + A k y))) := by
            rw [Finset.sum_comm]
          _ = ∑ y ∈ (univ.erase x),
              ∑ k ∈ (univ.erase i).erase j,
                A i x ^ 2 * A j y * (-(A k x + A k y)) := by
            apply Finset.sum_congr rfl
            intro y hy
            ring_nf
          _ = _ := rfl
  rw [hswap]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  exact hK x y hy

lemma sum_mixed_target_cancel {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j : Fin n, A i j = 0)
    (hcol : ∀ j, ∑ i : Fin n, A i j = 0) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ x : Fin n, A i x ^ 2 *
          ∑ y ∈ (univ.erase x), A j y *
            ∑ z ∈ (univ.erase x).erase y, A k z) =
      (∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) -
        (∑ i : Fin n, ∑ k ∈ (univ.erase i),
          ∑ x : Fin n, A i x ^ 2 * A k x ^ 2) -
        (∑ i : Fin n, ∑ x : Fin n, A i x ^ 2 *
          ∑ y ∈ (univ.erase x), A i y ^ 2) +
        (∑ i : Fin n, ∑ k ∈ (univ.erase i),
          ∑ x : Fin n, A i x ^ 2 *
            ∑ y ∈ (univ.erase x), A k y ^ 2) := by
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ x : Fin n, A i x ^ 2 *
          ∑ y ∈ (univ.erase x), A j y *
            ∑ z ∈ (univ.erase x).erase y, A k z) =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ x : Fin n, ∑ y ∈ (univ.erase x),
            A i x ^ 2 * A j y * (A i x + A j x + A i y + A j y) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [mixed_fixed_target_cancel A hrow hcol ((mem_erase.mp hj).1.symm)]
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hrowErase : ∀ r x : Fin n,
          (∑ y ∈ (univ.erase x), A r y) = -A r x := by
        intro r x
        rw [sum_erase_eq_sub (s := univ) (a := x) (mem_univ x), hrow r]
        ring
      have hcolErase : ∀ r x : Fin n,
          (∑ j ∈ (univ.erase r), A j x) = -A r x := by
        intro r x
        rw [sum_erase_eq_sub (s := univ) (a := r) (mem_univ r), hcol x]
        ring
      have hinner : ∀ i x : Fin n,
          (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x), A j y) = A i x := by
        intro i x
        calc
          (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x), A j y) =
              ∑ j ∈ (univ.erase i), -(A j x) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hrowErase j x
          _ = -(∑ j ∈ (univ.erase i), A j x) := by
            rw [Finset.sum_neg_distrib]
          _ = -(-A i x) := by
            rw [hcolErase i x]
          _ = A i x := by ring
      have h1 :
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A i x) =
            ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
        calc
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A i x) =
              ∑ i : Fin n, ∑ x : Fin n,
                ∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * A j y * A i x := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                (A i x ^ 2 * A i x) *
                  (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x), A j y) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            calc
              (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                A i x ^ 2 * A j y * A i x) =
                  ∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                    (A i x ^ 2 * A i x) * A j y := by
                apply Finset.sum_congr rfl
                intro j hj
                apply Finset.sum_congr rfl
                intro y hy
                ring
              _ = ∑ j ∈ (univ.erase i),
                  (A i x ^ 2 * A i x) *
                    ∑ y ∈ (univ.erase x), A j y := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [← Finset.mul_sum]
              _ = (A i x ^ 2 * A i x) *
                  (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x), A j y) := by
                rw [← Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            rw [hinner]
            ring
      have h2 :
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A j x) =
            -(∑ i : Fin n, ∑ k ∈ (univ.erase i),
              ∑ x : Fin n, A i x ^ 2 * A k x ^ 2) := by
        calc
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A j x) =
              ∑ i : Fin n, ∑ x : Fin n,
                ∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * A j y * A j x := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                A i x ^ 2 *
                  ∑ j ∈ (univ.erase i),
                    (A j x * ∑ y ∈ (univ.erase x), A j y) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            calc
              (∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                A i x ^ 2 * A j y * A j x) =
                  ∑ j ∈ (univ.erase i),
                    A i x ^ 2 * (A j x *
                      ∑ y ∈ (univ.erase x), A j y) := by
                apply Finset.sum_congr rfl
                intro j hj
                calc
                  (∑ y ∈ (univ.erase x), A i x ^ 2 * A j y * A j x) =
                      ∑ y ∈ (univ.erase x), A i x ^ 2 * (A j x * A j y) := by
                    apply Finset.sum_congr rfl
                    intro y hy
                    ring
                  _ = A i x ^ 2 * (A j x *
                      ∑ y ∈ (univ.erase x), A j y) := by
                    rw [← Finset.mul_sum]
                    apply congrArg (fun t => A i x ^ 2 * t)
                    rw [← Finset.mul_sum]
              _ = A i x ^ 2 *
                  ∑ j ∈ (univ.erase i), (A j x *
                    ∑ y ∈ (univ.erase x), A j y) := by
                rw [← Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                A i x ^ 2 *
                  ∑ j ∈ (univ.erase i), (A j x * (-A j x)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            apply congrArg (fun t => A i x ^ 2 * t)
            apply Finset.sum_congr rfl
            intro j hj
            rw [hrowErase j x]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                -(∑ j ∈ (univ.erase i), A i x ^ 2 * A j x ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            rw [← Finset.sum_neg_distrib]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = -(∑ i : Fin n, ∑ x : Fin n,
                ∑ j ∈ (univ.erase i), A i x ^ 2 * A j x ^ 2) := by
            calc
              (∑ i : Fin n, ∑ x : Fin n,
                -(∑ j ∈ (univ.erase i), A i x ^ 2 * A j x ^ 2)) =
                  ∑ i : Fin n, -(∑ x : Fin n,
                    ∑ j ∈ (univ.erase i), A i x ^ 2 * A j x ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_neg_distrib]
              _ = -(∑ i : Fin n, ∑ x : Fin n,
                    ∑ j ∈ (univ.erase i), A i x ^ 2 * A j x ^ 2) := by
                rw [Finset.sum_neg_distrib]
          _ = -(∑ i : Fin n, ∑ k ∈ (univ.erase i),
                ∑ x : Fin n, A i x ^ 2 * A k x ^ 2) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      have h3 :
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A i y) =
            -(∑ i : Fin n, ∑ x : Fin n, A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A i y ^ 2) := by
        calc
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A i y) =
              ∑ i : Fin n, ∑ x : Fin n,
                ∑ j ∈ (univ.erase i), ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * A j y * A i y := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * A i y *
                    ∑ j ∈ (univ.erase i), A j y := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            calc
              (∑ j ∈ (univ.erase i), A i x ^ 2 * A j y * A i y) =
                  ∑ j ∈ (univ.erase i),
                    (A i x ^ 2 * A i y) * A j y := by
                apply Finset.sum_congr rfl
                intro j hj
                ring
              _ = A i x ^ 2 * A i y *
                  ∑ j ∈ (univ.erase i), A j y := by
                rw [← Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                ∑ y ∈ (univ.erase x),
                  A i x ^ 2 * A i y * (-A i y) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [hcolErase i y]
          _ = ∑ i : Fin n, ∑ x : Fin n,
                -(A i x ^ 2 *
                  ∑ y ∈ (univ.erase x), A i y ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro x hx
            calc
              (∑ y ∈ (univ.erase x), A i x ^ 2 * A i y * (-A i y)) =
                  ∑ y ∈ (univ.erase x), -(A i x ^ 2 * A i y ^ 2) := by
                apply Finset.sum_congr rfl
                intro y hy
                ring
              _ = -(A i x ^ 2 *
                  ∑ y ∈ (univ.erase x), A i y ^ 2) := by
                rw [Finset.sum_neg_distrib]
                rw [← Finset.mul_sum]
          _ = -(∑ i : Fin n, ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A i y ^ 2) := by
            calc
              (∑ i : Fin n, ∑ x : Fin n,
                -(A i x ^ 2 * ∑ y ∈ (univ.erase x), A i y ^ 2)) =
                  ∑ i : Fin n, -(∑ x : Fin n,
                    A i x ^ 2 * ∑ y ∈ (univ.erase x), A i y ^ 2) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_neg_distrib]
              _ = -(∑ i : Fin n, ∑ x : Fin n, A i x ^ 2 *
                    ∑ y ∈ (univ.erase x), A i y ^ 2) := by
                rw [Finset.sum_neg_distrib]
      have h4 :
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A j y) =
            (∑ i : Fin n, ∑ k ∈ (univ.erase i),
              ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A k y ^ 2) := by
        calc
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ y ∈ (univ.erase x),
              A i x ^ 2 * A j y * A j y) =
              ∑ i : Fin n, ∑ j ∈ (univ.erase i),
                ∑ x : Fin n, A i x ^ 2 *
                  ∑ y ∈ (univ.erase x), A j y ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro x hx
            calc
              (∑ y ∈ (univ.erase x), A i x ^ 2 * A j y * A j y) =
                  ∑ y ∈ (univ.erase x), A i x ^ 2 * A j y ^ 2 := by
                apply Finset.sum_congr rfl
                intro y hy
                ring
              _ = A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 := by
                rw [← Finset.mul_sum]
          _ = (∑ i : Fin n, ∑ k ∈ (univ.erase i),
              ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A k y ^ 2) := by
            rfl
      rw [h1, h2, h3, h4]
      ring

/-- The sum `Σ f₀(x₀) f₁(x₁) f₂(x₂) f₃(x₃)` over pairwise distinct `x₀, x₁, x₂, x₃`. -/
def distinct4Sum (f0 f1 f2 f3 : α → ℝ) : ℝ :=
  ∑ x0 : α, f0 x0 *
    ∑ x1 ∈ univ.erase x0, f1 x1 *
      ∑ x2 ∈ (univ.erase x0).erase x1, f2 x2 *
        ∑ x3 ∈ ((univ.erase x0).erase x1).erase x2, f3 x3

lemma distinct4Sum_eq_pairings
    {f0 f1 f2 f3 : α → ℝ}
    (h0 : ∑ x : α, f0 x = 0) (h1 : ∑ x : α, f1 x = 0)
    (h2 : ∑ x : α, f2 x = 0) (h3 : ∑ x : α, f3 x = 0) :
    distinct4Sum f0 f1 f2 f3 =
    (∑ x : α, f0 x * f1 x) * (∑ y : α, f2 y * f3 y) +
      (∑ x : α, f0 x * f2 x) * (∑ y : α, f1 y * f3 y) +
      (∑ x : α, f0 x * f3 x) * (∑ y : α, f1 y * f2 y) -
      6 * ∑ x : α, f0 x * f1 x * f2 x * f3 x := by
  unfold distinct4Sum
  have hinner : ∀ (x0 : α) (x1 : α), x1 ∈ univ.erase x0 →
      ∀ (x2 : α), x2 ∈ (univ.erase x0).erase x1 →
        (∑ x3 ∈ ((univ.erase x0).erase x1).erase x2, f3 x3) =
          -(f3 x0 + f3 x1 + f3 x2) := by
    intro x0 x1 hx1 x2 hx2
    have hx10 : x1 ≠ x0 := (mem_erase.mp hx1).1
    have hx21 : x2 ≠ x1 := (mem_erase.mp hx2).1
    have hx20 : x2 ≠ x0 := (mem_erase.mp (mem_erase.mp hx2).2).1
    exact sum_erase_three_eq_neg h3 hx10.symm hx20.symm hx21.symm
  have hstep :
      (∑ x0 : α, f0 x0 *
        ∑ x1 ∈ univ.erase x0, f1 x1 *
          ∑ x2 ∈ (univ.erase x0).erase x1, f2 x2 *
            ∑ x3 ∈ ((univ.erase x0).erase x1).erase x2, f3 x3) =
      ∑ x0 : α, f0 x0 *
        ∑ x1 ∈ univ.erase x0, f1 x1 *
          ∑ x2 ∈ (univ.erase x0).erase x1, f2 x2 *
            (-(f3 x0 + f3 x1 + f3 x2)) := by
    apply Finset.sum_congr rfl
    intro x0 hx0
    apply congrArg (fun z => f0 x0 * z)
    apply Finset.sum_congr rfl
    intro x1 hx1
    apply congrArg (fun z => f1 x1 * z)
    apply Finset.sum_congr rfl
    intro x2 hx2
    rw [hinner x0 x1 hx1 x2 hx2]
  rw [hstep]
  have hinner2 : ∀ (x0 : α) (x1 : α), x1 ∈ univ.erase x0 →
      (∑ x2 ∈ (univ.erase x0).erase x1,
        f2 x2 * -(f3 x0 + f3 x1 + f3 x2)) =
        (f2 x0 + f2 x1) * (f3 x0 + f3 x1) -
          (∑ x : α, f2 x * f3 x) + f2 x0 * f3 x0 + f2 x1 * f3 x1 := by
    intro x0 x1 hx1
    have hx10 : x1 ≠ x0 := (mem_erase.mp hx1).1
    have hsum2 := sum_erase_two_eq_neg h2 hx10.symm
    have hsum23 :
        (∑ x2 ∈ (univ.erase x0).erase x1, f2 x2 * f3 x2) =
          (∑ x : α, f2 x * f3 x) - f2 x0 * f3 x0 - f2 x1 * f3 x1 := by
      rw [sum_erase_eq_sub (s := univ.erase x0) (a := x1)
          (mem_erase.2 ⟨hx10, mem_univ _⟩),
        sum_erase_eq_sub (s := univ) (a := x0) (mem_univ x0)]
    have hpoint : ∀ x2 : α,
        f2 x2 * -(f3 x0 + f3 x1 + f3 x2) =
          -(f3 x0 + f3 x1) * f2 x2 - f2 x2 * f3 x2 := by
      intro x2
      ring
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum2, hsum23]
    ring
  have hstep2 :
      (∑ x0 : α, f0 x0 *
        ∑ x1 ∈ univ.erase x0, f1 x1 *
          ∑ x2 ∈ (univ.erase x0).erase x1,
            f2 x2 * -(f3 x0 + f3 x1 + f3 x2)) =
      ∑ x0 : α, f0 x0 *
        ∑ x1 ∈ univ.erase x0, f1 x1 *
          ((f2 x0 + f2 x1) * (f3 x0 + f3 x1) -
            (∑ x : α, f2 x * f3 x) + f2 x0 * f3 x0 + f2 x1 * f3 x1) := by
    apply Finset.sum_congr rfl
    intro x0 hx0
    apply congrArg (fun z => f0 x0 * z)
    apply Finset.sum_congr rfl
    intro x1 hx1
    apply congrArg (fun z => f1 x1 * z)
    rw [hinner2 x0 x1 hx1]
  rw [hstep2]
  have hinner3 : ∀ (x0 : α),
      (∑ x1 ∈ univ.erase x0, f1 x1 *
        ((f2 x0 + f2 x1) * (f3 x0 + f3 x1) -
          (∑ x : α, f2 x * f3 x) + f2 x0 * f3 x0 + f2 x1 * f3 x1)) =
        f2 x0 * (∑ x : α, f1 x * f3 x) +
          f3 x0 * (∑ x : α, f1 x * f2 x) +
          f1 x0 * (∑ x : α, f2 x * f3 x) -
          6 * f1 x0 * f2 x0 * f3 x0 +
          2 * ∑ x : α, f1 x * f2 x * f3 x := by
    intro x0
    have hsum1 : (∑ x1 ∈ univ.erase x0, f1 x1) = -f1 x0 := by
      rw [sum_erase_eq_sub (s := univ) (a := x0) (mem_univ x0), h1]
      ring
    have hsum13 :
        (∑ x1 ∈ univ.erase x0, f1 x1 * f3 x1) =
          (∑ x : α, f1 x * f3 x) - f1 x0 * f3 x0 := by
      rw [sum_erase_eq_sub (s := univ) (a := x0) (mem_univ x0)]
    have hsum12 :
        (∑ x1 ∈ univ.erase x0, f1 x1 * f2 x1) =
          (∑ x : α, f1 x * f2 x) - f1 x0 * f2 x0 := by
      rw [sum_erase_eq_sub (s := univ) (a := x0) (mem_univ x0)]
    have hsum123 :
        (∑ x1 ∈ univ.erase x0, f1 x1 * f2 x1 * f3 x1) =
          (∑ x : α, f1 x * f2 x * f3 x) - f1 x0 * f2 x0 * f3 x0 := by
      rw [sum_erase_eq_sub (s := univ) (a := x0) (mem_univ x0)]
    have hpoint : ∀ x1 : α,
        f1 x1 *
            ((f2 x0 + f2 x1) * (f3 x0 + f3 x1) -
              (∑ x : α, f2 x * f3 x) + f2 x0 * f3 x0 + f2 x1 * f3 x1) =
          (2 * f2 x0 * f3 x0 - (∑ x : α, f2 x * f3 x)) * f1 x1 +
            f2 x0 * (f1 x1 * f3 x1) +
            f3 x0 * (f1 x1 * f2 x1) +
            2 * (f1 x1 * f2 x1 * f3 x1) := by
      intro x1
      ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum1, hsum13, hsum12, hsum123]
    ring
  have hstep3 :
      (∑ x0 : α, f0 x0 *
        ∑ x1 ∈ univ.erase x0, f1 x1 *
          ((f2 x0 + f2 x1) * (f3 x0 + f3 x1) -
            (∑ x : α, f2 x * f3 x) + f2 x0 * f3 x0 + f2 x1 * f3 x1)) =
      ∑ x0 : α, f0 x0 *
        (f2 x0 * (∑ x : α, f1 x * f3 x) +
          f3 x0 * (∑ x : α, f1 x * f2 x) +
          f1 x0 * (∑ x : α, f2 x * f3 x) -
          6 * f1 x0 * f2 x0 * f3 x0 +
          2 * ∑ x : α, f1 x * f2 x * f3 x) := by
    apply Finset.sum_congr rfl
    intro x0 hx0
    apply congrArg (fun z => f0 x0 * z)
    rw [hinner3 x0]
  rw [hstep3]
  have hpointFinal : ∀ x0 : α,
      f0 x0 *
        (f2 x0 * (∑ x : α, f1 x * f3 x) +
          f3 x0 * (∑ x : α, f1 x * f2 x) +
          f1 x0 * (∑ x : α, f2 x * f3 x) -
          6 * f1 x0 * f2 x0 * f3 x0 +
          2 * ∑ x : α, f1 x * f2 x * f3 x) =
        f0 x0 * f2 x0 * (∑ x : α, f1 x * f3 x) +
          f0 x0 * f3 x0 * (∑ x : α, f1 x * f2 x) +
          f0 x0 * f1 x0 * (∑ x : α, f2 x * f3 x) -
          6 * f0 x0 * f1 x0 * f2 x0 * f3 x0 +
          2 * f0 x0 * (∑ x : α, f1 x * f2 x * f3 x) := by
    intro x0
    ring
  simp_rw [hpointFinal]
  rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ x : α,
        (f0 x * f2 x * (∑ y : α, f1 y * f3 y) +
          f0 x * f3 x * (∑ y : α, f1 y * f2 y) +
          f0 x * f1 x * (∑ y : α, f2 y * f3 y) -
          6 * f0 x * f1 x * f2 x * f3 x)) =
        (∑ x : α, f0 x * f2 x * (∑ y : α, f1 y * f3 y)) +
          (∑ x : α, f0 x * f3 x * (∑ y : α, f1 y * f2 y)) +
          (∑ x : α, f0 x * f1 x * (∑ y : α, f2 y * f3 y)) -
          (∑ x : α, 6 * f0 x * f1 x * f2 x * f3 x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hfirst]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hfour :
      (∑ x : α, 6 * f0 x * f1 x * f2 x * f3 x) =
        6 * ∑ x : α, f0 x * f1 x * f2 x * f3 x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hzero :
      (∑ x : α, 2 * f0 x * (∑ y : α, f1 y * f2 y * f3 y)) = 0 := by
    calc
      (∑ x : α, 2 * f0 x * (∑ y : α, f1 y * f2 y * f3 y)) =
          ∑ x : α, (2 * (∑ y : α, f1 y * f2 y * f3 y)) * f0 x := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (2 * (∑ y : α, f1 y * f2 y * f3 y)) * (∑ x : α, f0 x) := by
            exact (Finset.mul_sum (univ : Finset α)
              (fun x : α => f0 x)
              (2 * (∑ y : α, f1 y * f2 y * f3 y))).symm
      _ = 0 := by rw [h0]; ring
  rw [hfour, hzero]
  ring

lemma distinctCorrelationAggregate_eq_trace {α : Type*} [Fintype α] [DecidableEq α]
    (C : α → α → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hzero : ∀ i, ∑ j : α, C i j = 0) :
    (∑ i : α, ∑ j ∈ (univ.erase i),
      C i j * ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C k l) =
      (∑ i : α, C i i) ^ 2 - 4 * ∑ i : α, C i i ^ 2 +
        2 * ∑ i : α, ∑ j ∈ (univ.erase i), C i j ^ 2 := by
  have hinner : ∀ i j : α, j ∈ (univ.erase i) →
      (∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C k l) =
        2 * C i i + 2 * C j j + 2 * C i j - ∑ k : α, C k k := by
    intro i j hijmem
    have hij : i ≠ j := (mem_erase.mp hijmem).1.symm
    have hinnerK : ∀ k : α, k ∈ (univ.erase i).erase j →
        (∑ l ∈ ((univ.erase i).erase j).erase k, C k l) =
          -(C k i + C k j + C k k) := by
      intro k hkmem
      have hik : i ≠ k :=
        (mem_erase.mp (mem_erase.mp hkmem).2).1.symm
      have hjk : j ≠ k := (mem_erase.mp hkmem).1.symm
      exact sum_erase_three_eq_neg (f := fun l => C k l) (hzero k) hij hik hjk
    have hsumki :
        (∑ k ∈ (univ.erase i).erase j, C k i) = -(C i i + C j i) := by
      calc
        (∑ k ∈ (univ.erase i).erase j, C k i) =
            ∑ k ∈ (univ.erase i).erase j, C i k := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hsym]
        _ = -(C i i + C i j) :=
          sum_erase_two_eq_neg (f := fun k => C i k) (hzero i) hij
        _ = -(C i i + C j i) := by rw [hsym i j]
    have hsumkj :
        (∑ k ∈ (univ.erase i).erase j, C k j) = -(C i j + C j j) := by
      calc
        (∑ k ∈ (univ.erase i).erase j, C k j) =
            ∑ k ∈ (univ.erase i).erase j, C j k := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hsym]
        _ = -(C j j + C j i) := by
          simpa [add_comm] using
            (sum_erase_two_eq_neg (f := fun k => C j k) (a := i) (b := j)
              (hzero j) hij)
        _ = -(C i j + C j j) := by rw [hsym j i]; ring
    have hsumkk :
        (∑ k ∈ (univ.erase i).erase j, C k k) =
          (∑ k : α, C k k) - C i i - C j j := by
      rw [sum_erase_eq_sub (s := univ.erase i) (a := j)
          (mem_erase.2 ⟨hij.symm, mem_univ _⟩),
        sum_erase_eq_sub (s := univ) (a := i) (mem_univ i)]
    calc
      (∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, C k l) =
          ∑ k ∈ (univ.erase i).erase j,
            -(C k i + C k j + C k k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hinnerK k hk
      _ = -(∑ k ∈ (univ.erase i).erase j, C k i) -
            (∑ k ∈ (univ.erase i).erase j, C k j) -
            ∑ k ∈ (univ.erase i).erase j, C k k := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      _ = 2 * C i i + 2 * C j j + 2 * C i j - ∑ k : α, C k k := by
        rw [hsumki, hsumkj, hsumkk, hsym j i]
        ring
  have hstep :
      (∑ i : α, ∑ j ∈ (univ.erase i),
        C i j * ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, C k l) =
        ∑ i : α, ∑ j ∈ (univ.erase i),
          C i j * (2 * C i i + 2 * C j j + 2 * C i j - ∑ k : α, C k k) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hinner i j hj]
  rw [hstep]
  have hrow : ∀ i : α,
      (∑ j ∈ (univ.erase i), C i j) = -C i i := by
    intro i
    rw [sum_erase_eq_sub (s := univ) (a := i) (mem_univ i), hzero i]
    ring
  have hoff_swap : ∀ f : α → α → ℝ,
      (∑ i : α, ∑ j ∈ (univ.erase i), f i j) =
        ∑ i : α, ∑ j ∈ (univ.erase i), f j i := by
    intro f
    calc
      (∑ i : α, ∑ j ∈ (univ.erase i), f i j) =
          ∑ i : α, ((∑ j : α, f i j) - f i i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [sum_erase_eq_sub (s := univ) (a := i) (mem_univ i)]
      _ = (∑ i : α, ∑ j : α, f i j) - ∑ i : α, f i i := by
        rw [Finset.sum_sub_distrib]
      _ = (∑ j : α, ∑ i : α, f i j) - ∑ i : α, f i i := by
        rw [Finset.sum_comm]
      _ = ∑ i : α, ((∑ j : α, f j i) - f i i) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ i : α, ∑ j ∈ (univ.erase i), f j i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [sum_erase_eq_sub (s := univ) (a := i) (mem_univ i)]
  have hA :
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C i i) =
        -(∑ i : α, C i i ^ 2) := by
    calc
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C i i) =
          ∑ i : α, C i i * ∑ j ∈ (univ.erase i), C i j := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          (∑ j ∈ (univ.erase i), C i j * C i i) =
              ∑ j ∈ (univ.erase i), C i i * C i j := by
                apply Finset.sum_congr rfl
                intro j hj
                ring
          _ = C i i * ∑ j ∈ (univ.erase i), C i j :=
            (Finset.mul_sum (univ.erase i) (fun j => C i j) (C i i)).symm
      _ = ∑ i : α, C i i * (-C i i) := by simp_rw [hrow]
      _ = -(∑ i : α, C i i ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hB :
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C j j) =
        -(∑ i : α, C i i ^ 2) := by
    calc
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C j j) =
          ∑ i : α, ∑ j ∈ (univ.erase i), C j i * C i i := by
        have hswap := hoff_swap (fun i j => C i j * C j j)
        calc
          (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C j j) =
              ∑ i : α, ∑ j ∈ (univ.erase i),
                (fun i j => C i j * C j j) i j := rfl
          _ = ∑ i : α, ∑ j ∈ (univ.erase i),
                (fun i j => C i j * C j j) j i := hswap
          _ = ∑ i : α, ∑ j ∈ (univ.erase i), C j i * C i i := by rfl
      _ = ∑ i : α, ∑ j ∈ (univ.erase i), C i j * C i i := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hsym j i]
      _ = -(∑ i : α, C i i ^ 2) := hA
  have hD :
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j) =
        -(∑ i : α, C i i) := by
    calc
      (∑ i : α, ∑ j ∈ (univ.erase i), C i j) =
          ∑ i : α, -C i i := by simp_rw [hrow]
      _ = -(∑ i : α, C i i) := by rw [Finset.sum_neg_distrib]
  have hexpand :
      (∑ i : α, ∑ j ∈ (univ.erase i),
        C i j * (2 * C i i + 2 * C j j + 2 * C i j - ∑ k : α, C k k)) =
        2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C i i) +
            2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C j j) +
          2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j ^ 2) -
          (∑ k : α, C k k) *
            (∑ i : α, ∑ j ∈ (univ.erase i), C i j) := by
    have hsum_mul (a : ℝ) (f : α → α → ℝ) :
        (∑ i : α, ∑ j ∈ (univ.erase i), a * f i j) =
          a * (∑ i : α, ∑ j ∈ (univ.erase i), f i j) := by
      calc
        (∑ i : α, ∑ j ∈ (univ.erase i), a * f i j) =
            ∑ i : α, a * (∑ j ∈ (univ.erase i), f i j) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (Finset.mul_sum (univ.erase i) (fun j => f i j) a).symm
        _ = a * (∑ i : α, ∑ j ∈ (univ.erase i), f i j) :=
          (Finset.mul_sum univ (fun i => ∑ j ∈ (univ.erase i), f i j) a).symm
    calc
      (∑ i : α, ∑ j ∈ (univ.erase i),
          C i j * (2 * C i i + 2 * C j j + 2 * C i j - ∑ k : α, C k k)) =
          ∑ i : α, ∑ j ∈ (univ.erase i),
            (2 * (C i j * C i i) + 2 * (C i j * C j j) +
              2 * (C i j * C i j) - (∑ k : α, C k k) * C i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C i i) +
          2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j * C j j) +
          2 * (∑ i : α, ∑ j ∈ (univ.erase i), C i j ^ 2) -
          (∑ k : α, C k k) *
            (∑ i : α, ∑ j ∈ (univ.erase i), C i j) := by
        have hscalar :
            (∑ i : α, ∑ j ∈ (univ.erase i),
                (∑ k : α, C k k) * C i j) =
              (∑ k : α, C k k) *
                (∑ i : α, ∑ j ∈ (univ.erase i), C i j) := by
          calc
            (∑ i : α, ∑ j ∈ (univ.erase i),
                (∑ k : α, C k k) * C i j) =
                ∑ i : α, (∑ k : α, C k k) *
                  (∑ j ∈ (univ.erase i), C i j) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact (Finset.mul_sum (univ.erase i) (fun j => C i j)
                (∑ k : α, C k k)).symm
            _ = (∑ k : α, C k k) *
                (∑ i : α, ∑ j ∈ (univ.erase i), C i j) :=
              (Finset.mul_sum univ
                (fun i => ∑ j ∈ (univ.erase i), C i j)
                (∑ k : α, C k k)).symm
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hsum_mul 2 (fun i j => C i j * C i i),
          hsum_mul 2 (fun i j => C i j * C j j),
          hsum_mul 2 (fun i j => C i j * C i j), hscalar]
        ring_nf
  rw [hexpand, hA, hB, hD]
  ring

lemma sum_perm_four_distinct_pairings {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ x : Fin n, A i x = 0) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k,
          ∑ π : Equiv.Perm (Fin n),
            A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
      (Nat.factorial (n - 4) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ((∑ x : Fin n, A i x * A j x) *
                  (∑ y : Fin n, A k y * A l y) +
                (∑ x : Fin n, A i x * A k x) *
                  (∑ y : Fin n, A j y * A l y) +
                (∑ x : Fin n, A i x * A l x) *
                  (∑ y : Fin n, A j y * A k y) -
                6 * ∑ x : Fin n, A i x * A j x * A k x * A l x) := by
  calc
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ∑ π : Equiv.Perm (Fin n),
              A i (π i) * A j (π j) * A k (π k) * A l (π l)) =
        (Nat.factorial (n - 4) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                ∑ x : Fin n, A i x *
                  ∑ y ∈ (univ.erase x), A j y *
                    ∑ z ∈ (univ.erase x).erase y, A k z *
                      ∑ w ∈ ((univ.erase x).erase y).erase z, A l w :=
      sum_perm_four_distinct_target A
    _ = (Nat.factorial (n - 4) : ℝ) *
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ((∑ x : Fin n, A i x * A j x) *
                  (∑ y : Fin n, A k y * A l y) +
                (∑ x : Fin n, A i x * A k x) *
                  (∑ y : Fin n, A j y * A l y) +
                (∑ x : Fin n, A i x * A l x) *
                  (∑ y : Fin n, A j y * A k y) -
                6 * ∑ x : Fin n, A i x * A j x * A k x * A l x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      have hpair := distinct4Sum_eq_pairings
        (f0 := fun x : Fin n => A i x)
        (f1 := fun x : Fin n => A j x)
        (f2 := fun x : Fin n => A k x)
        (f3 := fun x : Fin n => A l x)
        (hrow i) (hrow j) (hrow k) (hrow l)
      simpa [distinct4Sum] using hpair

lemma rowSquare_le_fourthMass {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ x : Fin n, A i x ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Fin n))) (f := fun x : Fin n => A i x ^ 2)
  calc
    (∑ x : Fin n, A i x ^ 2) ^ 2 ≤
        (n : ℝ) * ∑ x : Fin n, (A i x ^ 2) ^ 2 := by
      simpa using h
    _ = (n : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      ring

lemma totalSquare_le_nsq_fourthMass {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ x : Fin n, A i x ^ 2) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Fin n)))
    (f := fun i : Fin n => ∑ x : Fin n, A i x ^ 2)
  have hrows :
      (∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2) ≤
        (n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    calc
      (∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2) ≤
          ∑ i : Fin n, (n : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
        apply Finset.sum_le_sum
        intro i hi
        exact rowSquare_le_fourthMass A i
      _ = (n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
        rw [Finset.mul_sum]
  calc
    (∑ i : Fin n, ∑ x : Fin n, A i x ^ 2) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2 := by
      simpa using h
    _ ≤ (n : ℝ) * ((n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) :=
      mul_le_mul_of_nonneg_left hrows (by positivity)
    _ = (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by ring

lemma correlation_sq_le_rowEnergy_product {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j : Fin n) :
    (∑ x : Fin n, A i x * A j x) ^ 2 ≤
      (∑ x : Fin n, A i x ^ 2) * ∑ x : Fin n, A j x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
    (fun x : Fin n => A i x) (fun x : Fin n => A j x)
  simpa [pow_two] using h

lemma correlation_sq_sum_le_nsq_fourthMass {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      (∑ x : Fin n, A i x * A j x) ^ 2) ≤
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
  let q : Fin n → ℝ := fun i => ∑ x : Fin n, A i x ^ 2
  have hpoint : ∀ i j : Fin n,
      (∑ x : Fin n, A i x * A j x) ^ 2 ≤ q i * q j := by
    intro i j
    simpa [q] using correlation_sq_le_rowEnergy_product A i j
  have hfactor :
      (∑ i : Fin n, ∑ j : Fin n, q i * q j) = (∑ i : Fin n, q i) ^ 2 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, q i * q j) =
          ∑ i : Fin n, q i * ∑ j : Fin n, q j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.mul_sum (univ : Finset (Fin n)) (fun j : Fin n => q j)
          (q i)).symm
      _ = ∑ i : Fin n, (∑ j : Fin n, q j) * q i := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ j : Fin n, q j) * (∑ i : Fin n, q i) :=
        (Finset.mul_sum (univ : Finset (Fin n)) (fun i : Fin n => q i)
          (∑ j : Fin n, q j)).symm
      _ = (∑ i : Fin n, q i) * (∑ j : Fin n, q j) := by ring
      _ = (∑ i : Fin n, q i) ^ 2 := by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (∑ x : Fin n, A i x * A j x) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, q i * q j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hpoint i j
    _ = (∑ i : Fin n, q i) ^ 2 := hfactor
    _ ≤ (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
      simpa [q] using totalSquare_le_nsq_fourthMass A

lemma distinctCorrelationAggregate_abs_le_fourthMass {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        (∑ x : Fin n, A i x * A j x) *
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ y : Fin n, A k y * A l y| ≤
      (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
  let C : Fin n → Fin n → ℝ := fun i j => ∑ x : Fin n, A i x * A j x
  have hsym : ∀ i j : Fin n, C i j = C j i := by
    intro i j
    dsimp [C]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hzero : ∀ i : Fin n, ∑ j : Fin n, C i j = 0 := by
    intro i
    dsimp [C]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x hx
    rw [← Finset.mul_sum, hcol x]
    ring
  have hdiagpoint : ∀ i : Fin n,
      C i i = ∑ x : Fin n, A i x ^ 2 := by
    intro i
    dsimp [C]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have htrace :
      (∑ i : Fin n, C i i) ^ 2 ≤
        (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    rw [show (∑ i : Fin n, C i i) =
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 2 by
          apply Finset.sum_congr rfl
          intro i hi
          exact hdiagpoint i]
    exact totalSquare_le_nsq_fourthMass A
  have hdiag :
      ∑ i : Fin n, C i i ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    calc
      (∑ i : Fin n, C i i ^ 2) =
          ∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hdiagpoint i]
      _ ≤ ∑ i : Fin n, (n : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
        apply Finset.sum_le_sum
        intro i hi
        exact rowSquare_le_fourthMass A i
      _ = (n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
        rw [Finset.mul_sum]
  have hoff :
      ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2 ≤
        (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, C i j ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by
          intro j hj hnot
          exact sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
        simpa [C] using correlation_sq_sum_le_nsq_fourthMass A
  have hidentity := distinctCorrelationAggregate_eq_trace C hsym hzero
  have hB0 : 0 ≤ (∑ i : Fin n, C i i) ^ 2 := sq_nonneg _
  have hD0 : 0 ≤ ∑ i : Fin n, C i i ^ 2 :=
    Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hO0 : 0 ≤ ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2 := by
    positivity
  have htriangle :
      |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2 +
          2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2| ≤
        (∑ i : Fin n, C i i) ^ 2 + 4 * ∑ i : Fin n, C i i ^ 2 +
          2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2 := by
    calc
      |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2 +
          2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2| ≤
          |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2| +
            |2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2| :=
        abs_add_le _ _
      _ ≤ (|(∑ i : Fin n, C i i) ^ 2| + |4 * ∑ i : Fin n, C i i ^ 2|) +
            |2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2| := by
        have hsub :
            |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2| ≤
              |(∑ i : Fin n, C i i) ^ 2| + |4 * ∑ i : Fin n, C i i ^ 2| := by
          calc
            |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2| ≤
                |(∑ i : Fin n, C i i) ^ 2 - 0| +
                  |0 - 4 * ∑ i : Fin n, C i i ^ 2| :=
              abs_sub_le ((∑ i : Fin n, C i i) ^ 2) 0
                (4 * ∑ i : Fin n, C i i ^ 2)
            _ = |(∑ i : Fin n, C i i) ^ 2| +
                |4 * ∑ i : Fin n, C i i ^ 2| := by
              rw [sub_zero, zero_sub, abs_neg]
        exact add_le_add hsub (le_refl _)
      _ = (∑ i : Fin n, C i i) ^ 2 + 4 * ∑ i : Fin n, C i i ^ 2 +
            2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2 := by
        rw [abs_of_nonneg hB0, abs_of_nonneg (mul_nonneg (by norm_num) hD0),
          abs_of_nonneg (mul_nonneg (by norm_num) hO0)]
  calc
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        (∑ x : Fin n, A i x * A j x) *
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ y : Fin n, A k y * A l y| =
        |(∑ i : Fin n, C i i) ^ 2 - 4 * ∑ i : Fin n, C i i ^ 2 +
            2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2| := by
      simpa [C] using congrArg (fun z : ℝ => |z|) hidentity
    _ ≤ (∑ i : Fin n, C i i) ^ 2 + 4 * ∑ i : Fin n, C i i ^ 2 +
          2 * ∑ i : Fin n, ∑ j ∈ (univ.erase i), C i j ^ 2 := htriangle
    _ ≤ (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 +
          4 * ((n : ℝ) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
          2 * ((n : ℝ) ^ 2 * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := by
      gcongr
    _ = (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by ring

lemma doubleErase_swap {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, f j i := by
  calc
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
        ∑ i ∈ s, ((∑ j ∈ s, f i j) - f i i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sum_erase_eq_sub (s := s) (a := i) hi]
    _ = (∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ j ∈ s, ∑ i ∈ s, f i j) - ∑ i ∈ s, f i i := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ s, ((∑ j ∈ s, f j i) - f i i) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i, f j i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [sum_erase_eq_sub (s := s) (a := i) hi]

lemma pairingTwo_eq_pairingOne {n : ℕ} (C : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i k * C j l) =
      ∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, C i j * C k l := by
  have herase : ∀ (s : Finset (Fin n)) (j k : Fin n),
      (s.erase j).erase k = (s.erase k).erase j := by
    intro s j k
    ext x
    simp [and_left_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hswap := doubleErase_swap (s := (univ.erase i))
    (f := fun j k => C i k *
      ∑ l ∈ ((univ.erase i).erase j).erase k, C j l)
  calc
    (∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i k * C j l) =
        ∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
          C i k * ∑ l ∈ ((univ.erase i).erase j).erase k, C j l := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_sum]
    _ = ∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
          (fun j k => C i k *
            ∑ l ∈ ((univ.erase i).erase j).erase k, C j l) j k := by rfl
    _ = ∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
          (fun j k => C i k *
            ∑ l ∈ ((univ.erase i).erase j).erase k, C j l) k j := hswap
    _ = ∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
          C i j * ∑ l ∈ ((univ.erase i).erase j).erase k, C k l := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [herase]
    _ = ∑ j ∈ (univ.erase i), ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, C i j * C k l := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]

lemma pairingThree_eq_pairingTwo {n : ℕ} (C : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i l * C j k) =
      ∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, C i k * C j l := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hswap := doubleErase_swap (s := (univ.erase i).erase j)
    (f := fun k l => C i l * C j k)
  exact hswap

lemma rawDistinct_eq_distinct4Sum {α : Type*} [Fintype α] [DecidableEq α]
    (f0 f1 f2 f3 : α → ℝ) :
    (∑ i : α, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k,
          f0 i * f1 j * f2 k * f3 l) =
      distinct4Sum f0 f1 f2 f3 := by
  unfold distinct4Sum
  calc
    (∑ i : α, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            f0 i * f1 j * f2 k * f3 l) =
        ∑ i : α, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            f0 i * f1 j * f2 k *
              ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.mul_sum]
    _ = ∑ i : α, ∑ j ∈ (univ.erase i),
          f0 i * f1 j *
            ∑ k ∈ (univ.erase i).erase j,
              f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (∑ k ∈ (univ.erase i).erase j,
            f0 i * f1 j * f2 k *
              ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l) =
            ∑ k ∈ (univ.erase i).erase j,
              (f0 i * f1 j) *
                (f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = f0 i * f1 j *
              ∑ k ∈ (univ.erase i).erase j,
                f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l := by
          rw [← Finset.mul_sum]
    _ = ∑ i : α, f0 i *
          ∑ j ∈ (univ.erase i),
            f1 j * ∑ k ∈ (univ.erase i).erase j,
              f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        (∑ j ∈ (univ.erase i), f0 i * f1 j *
            ∑ k ∈ (univ.erase i).erase j,
              f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l) =
            ∑ j ∈ (univ.erase i), f0 i *
              (f1 j * ∑ k ∈ (univ.erase i).erase j,
                f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = f0 i * ∑ j ∈ (univ.erase i),
              f1 j * ∑ k ∈ (univ.erase i).erase j,
                f2 k * ∑ l ∈ ((univ.erase i).erase j).erase k, f3 l := by
          rw [← Finset.mul_sum]

lemma distinctDiagonal_abs_le_fourthMass {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ∑ x : Fin n, A i x * A j x * A k x * A l x| ≤
      (3 * (n : ℝ) + 6) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
  have hreorder :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ x : Fin n, A i x * A j x * A k x * A l x) =
        ∑ x : Fin n, ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              A i x * A j x * A k x * A l x := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ x : Fin n, A i x * A j x * A k x * A l x) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ x : Fin n, ∑ l ∈ ((univ.erase i).erase j).erase k,
                A i x * A j x * A k x * A l x := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                A i x * A j x * A k x * A l x := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ x : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                A i x * A j x * A k x * A l x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ x : Fin n, ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                A i x * A j x * A k x * A l x := by
        rw [Finset.sum_comm]
  have hcolSquare : ∀ x : Fin n,
      (∑ i : Fin n, A i x ^ 2) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, A i x ^ 4 := by
    intro x
    have h := sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset (Fin n))) (f := fun i : Fin n => A i x ^ 2)
    calc
      (∑ i : Fin n, A i x ^ 2) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, (A i x ^ 2) ^ 2 := by
        simpa using h
      _ = (n : ℝ) * ∑ i : Fin n, A i x ^ 4 := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hformula :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              ∑ x : Fin n, A i x * A j x * A k x * A l x) =
        ∑ x : Fin n,
          (3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
            6 * ∑ i : Fin n, A i x ^ 4) := by
    rw [hreorder]
    apply Finset.sum_congr rfl
    intro x hx
    have hpair := distinct4Sum_eq_pairings
      (f0 := fun i : Fin n => A i x)
      (f1 := fun i : Fin n => A i x)
      (f2 := fun i : Fin n => A i x)
      (f3 := fun i : Fin n => A i x)
      (hcol x) (hcol x) (hcol x) (hcol x)
    have hsq :
        (∑ i : Fin n, A i x * A i x) = ∑ i : Fin n, A i x ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hfour :
        (∑ i : Fin n, A i x * A i x * A i x * A i x) =
          ∑ i : Fin n, A i x ^ 4 := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              A i x * A j x * A k x * A l x) =
          distinct4Sum (fun i : Fin n => A i x) (fun i => A i x)
            (fun i => A i x) (fun i => A i x) := by
        exact rawDistinct_eq_distinct4Sum _ _ _ _
      _ = (∑ i : Fin n, A i x * A i x) *
            (∑ i : Fin n, A i x * A i x) +
          (∑ i : Fin n, A i x * A i x) *
            (∑ i : Fin n, A i x * A i x) +
          (∑ i : Fin n, A i x * A i x) *
            (∑ i : Fin n, A i x * A i x) -
          6 * ∑ i : Fin n, A i x * A i x * A i x * A i x := hpair
      _ = 3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
          6 * ∑ i : Fin n, A i x ^ 4 := by
        rw [hsq, hfour]
        ring
  have hpoint : ∀ x : Fin n,
      |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
          6 * ∑ i : Fin n, A i x ^ 4| ≤
        3 * (n : ℝ) * ∑ i : Fin n, A i x ^ 4 +
          6 * ∑ i : Fin n, A i x ^ 4 := by
    intro x
    have hsq0 : 0 ≤ (∑ i : Fin n, A i x ^ 2) ^ 2 := sq_nonneg _
    have hfour0 : 0 ≤ ∑ i : Fin n, A i x ^ 4 := by positivity
    have hsub :
        |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
            6 * ∑ i : Fin n, A i x ^ 4| ≤
          |3 * (∑ i : Fin n, A i x ^ 2) ^ 2| +
            |6 * ∑ i : Fin n, A i x ^ 4| := by
      calc
        |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
            6 * ∑ i : Fin n, A i x ^ 4| ≤
            |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 - 0| +
              |0 - 6 * ∑ i : Fin n, A i x ^ 4| :=
          abs_sub_le (3 * (∑ i : Fin n, A i x ^ 2) ^ 2) 0
            (6 * ∑ i : Fin n, A i x ^ 4)
        _ = |3 * (∑ i : Fin n, A i x ^ 2) ^ 2| +
              |6 * ∑ i : Fin n, A i x ^ 4| := by
          rw [sub_zero, zero_sub, abs_neg]
    calc
      |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
          6 * ∑ i : Fin n, A i x ^ 4| ≤
          |3 * (∑ i : Fin n, A i x ^ 2) ^ 2| +
            |6 * ∑ i : Fin n, A i x ^ 4| := hsub
      _ = 3 * (∑ i : Fin n, A i x ^ 2) ^ 2 +
          6 * ∑ i : Fin n, A i x ^ 4 := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hsq0),
          abs_of_nonneg (mul_nonneg (by norm_num) hfour0)]
      _ ≤ 3 * ((n : ℝ) * ∑ i : Fin n, A i x ^ 4) +
          6 * ∑ i : Fin n, A i x ^ 4 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hcolSquare x) (by norm_num))
          (le_refl _)
      _ = 3 * (n : ℝ) * ∑ i : Fin n, A i x ^ 4 +
          6 * ∑ i : Fin n, A i x ^ 4 := by ring
  calc
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ∑ x : Fin n, A i x * A j x * A k x * A l x| =
        |∑ x : Fin n,
          (3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
            6 * ∑ i : Fin n, A i x ^ 4)| := by rw [hformula]
    _ ≤ ∑ x : Fin n,
          |3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
            6 * ∑ i : Fin n, A i x ^ 4| :=
      Finset.abs_sum_le_sum_abs
        (fun x : Fin n => 3 * (∑ i : Fin n, A i x ^ 2) ^ 2 -
          6 * ∑ i : Fin n, A i x ^ 4) (univ : Finset (Fin n))
    _ ≤ ∑ x : Fin n,
          (3 * (n : ℝ) * ∑ i : Fin n, A i x ^ 4 +
            6 * ∑ i : Fin n, A i x ^ 4) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hpoint x
    _ = (3 * (n : ℝ) + 6) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      ring

/-- For a matrix with zero column sums, the pairing expression to which the all-distinct pattern
of the degree-one fourth moment reduces (`distinct4Sum_eq_pairings`) is bounded in absolute value
by `(9n² + 30n + 36) Σ_{i,x} A_{ix}^4`. -/
lemma distinctPairings_abs_le_fourthMass {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ((∑ x : Fin n, A i x * A j x) *
                (∑ y : Fin n, A k y * A l y) +
              (∑ x : Fin n, A i x * A k x) *
                (∑ y : Fin n, A j y * A l y) +
              (∑ x : Fin n, A i x * A l x) *
                (∑ y : Fin n, A j y * A k y) -
              6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)| ≤
      (9 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 36) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
  let C : Fin n → Fin n → ℝ := fun i j => ∑ x : Fin n, A i x * A j x
  let P1 : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i j * C k l
  let P2 : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i k * C j l
  let P3 : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, C i l * C j k
  let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k,
          ∑ x : Fin n, A i x * A j x * A k x * A l x
  have hP1 : |P1| ≤
      (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    have hP1eq : P1 =
        ∑ i : Fin n, ∑ j ∈ (univ.erase i),
          C i j * ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k, C k l := by
      dsimp [P1]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k, C i j * C k l) =
            ∑ k ∈ (univ.erase i).erase j,
              C i j * ∑ l ∈ ((univ.erase i).erase j).erase k, C k l := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Finset.mul_sum]
        _ = C i j * ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k, C k l := by
          rw [← Finset.mul_sum]
    rw [hP1eq]
    simpa [C] using distinctCorrelationAggregate_abs_le_fourthMass A hcol
  have hP2 : |P2| ≤
      (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    dsimp [P2]
    rw [pairingTwo_eq_pairingOne C]
    exact hP1
  have hP3 : |P3| ≤
      (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    dsimp [P3]
    rw [pairingThree_eq_pairingTwo C, pairingTwo_eq_pairingOne C]
    exact hP1
  have hD : |D| ≤
      (3 * (n : ℝ) + 6) * ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by
    simpa [D] using distinctDiagonal_abs_le_fourthMass A hcol
  have hexpand :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ((∑ x : Fin n, A i x * A j x) *
                (∑ y : Fin n, A k y * A l y) +
              (∑ x : Fin n, A i x * A k x) *
                (∑ y : Fin n, A j y * A l y) +
              (∑ x : Fin n, A i x * A l x) *
                (∑ y : Fin n, A j y * A k y) -
              6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)) =
        P1 + P2 + P3 - 6 * D := by
    have h1 :
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              (∑ x : Fin n, A i x * A j x) *
                (∑ y : Fin n, A k y * A l y)) = P1 := by
      rfl
    have h2 :
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              (∑ x : Fin n, A i x * A k x) *
                (∑ y : Fin n, A j y * A l y)) = P2 := by
      rfl
    have h3 :
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              (∑ x : Fin n, A i x * A l x) *
                (∑ y : Fin n, A j y * A k y)) = P3 := by
      rfl
    have h4 :
        (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k,
              6 * ∑ x : Fin n, A i x * A j x * A k x * A l x) = 6 * D := by
      dsimp [D]
      simp only [Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3, h4]
  have htriangle : |P1 + P2 + P3 - 6 * D| ≤
      |P1| + |P2| + |P3| + |6 * D| := by
    calc
      |P1 + P2 + P3 - 6 * D| ≤ |P1 + P2 + P3| + |6 * D| := by
        have hsub := abs_sub_le (P1 + P2 + P3) 0 (6 * D)
        simpa [sub_zero, zero_sub, abs_neg] using hsub
      _ ≤ (|P1| + |P2| + |P3|) + |6 * D| := by
        calc
          |P1 + P2 + P3| + |6 * D| = |(P1 + P2) + P3| + |6 * D| := by rfl
          _ ≤ (|P1 + P2| + |P3|) + |6 * D| := by
            exact add_le_add (abs_add_le (P1 + P2) P3) (le_refl _)
          _ ≤ ((|P1| + |P2|) + |P3|) + |6 * D| := by
            exact add_le_add
              (add_le_add (abs_add_le P1 P2) (le_refl _)) (le_refl _)
          _ = (|P1| + |P2| + |P3|) + |6 * D| := by ring
  have hmajor : |P1 + P2 + P3 - 6 * D| ≤
      3 * ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
      6 * ((3 * (n : ℝ) + 6) *
        ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := by
    calc
      |P1 + P2 + P3 - 6 * D| ≤
          |P1| + |P2| + |P3| + |6 * D| := htriangle
      _ = |P1| + |P2| + |P3| + 6 * |D| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      _ ≤ 3 * ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
            ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
          6 * ((3 * (n : ℝ) + 6) *
            ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := by
        have hp : |P1| + |P2| + |P3| ≤
            3 * ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
              ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := by
          calc
            |P1| + |P2| + |P3| ≤
                (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
                    ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 +
                  ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
                    ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
                  ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
                    ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) :=
              add_le_add (add_le_add hP1 hP2) hP3
            _ = 3 * ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
                ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := by ring
        have hd : 6 * |D| ≤
            6 * ((3 * (n : ℝ) + 6) *
              ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
        exact add_le_add hp hd
  calc
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k,
            ((∑ x : Fin n, A i x * A j x) *
                (∑ y : Fin n, A k y * A l y) +
              (∑ x : Fin n, A i x * A k x) *
                (∑ y : Fin n, A j y * A l y) +
              (∑ x : Fin n, A i x * A l x) *
                (∑ y : Fin n, A j y * A k y) -
              6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)| =
        |P1 + P2 + P3 - 6 * D| := by rw [hexpand]
    _ ≤ 3 * ((3 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
        6 * ((3 * (n : ℝ) + 6) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) := hmajor
    _ = (9 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 36) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 := by ring

/-! The upper half of Claim 6.10 in general degree (`claim_g_uppers_f`) is assembled in
`Slice.SymmetricGroup.PBiased.LowerMoment`, where the bound for configurations with coordinates
occurring once, `exists_intermediate_singleton_pattern_sum_le`, is still a `sorry`
(`TODO(compatibility-domination-intermediate-support)`).  The paper's singleton-elimination step
does not prove it as printed (`Slice/SymmetricGroup/ERRATA.md` E229): replacing a source index by
`i_s` and a target index by `j_t` does not force `s = t`, so the substituted configurations need
not be consistent, and their signed aggregate has to be bounded by the no-singleton sum
directly. -/

/-! ### Degree-one configurations in `H`

At degree one a configuration in `H` has one of two multiplicity patterns: all four slots use the
same coordinate, or the four slots split into two pairs on two distinct coordinates.  The second
pattern has three labelled pairings, and all three are kept, since they give the leading
coefficient in the degree-one comparison.
-/
namespace DegreeOneHCarrier

/-- The degree-one configuration that uses the matrix coordinate `q` in all four slots. -/
def allEqualConfig {n : ℕ} (q : Fin n × Fin n) : PairConfig 1 n :=
  fun _ => (orderedTupleSingleton q.1, orderedTupleSingleton q.2)

lemma allEqualConfig_coord {n : ℕ} (q : Fin n × Fin n) (rl : Fin 4 × Fin 1) :
    pairConfigCoord (allEqualConfig q) rl = pairCoordinate q.1 q.2 := by
  rcases rl with ⟨r, l⟩
  have hl : l = 0 := Fin.eq_zero l
  subst l
  simp [allEqualConfig, pairConfigCoord, orderedTupleSingleton]

lemma allEqualConfig_mult_eq_four {n : ℕ} (q : Fin n × Fin n) :
    pairConfigMult (allEqualConfig q) (pairCoordinate q.1 q.2) = 4 := by
  classical
  simp [pairConfigMult, allEqualConfig_coord]

lemma allEqualConfig_mult_ne {n : ℕ} (q : Fin n × Fin n) (q' : Fin (n * n))
    (h : q' ≠ pairCoordinate q.1 q.2) :
    pairConfigMult (allEqualConfig q) q' = 0 := by
  classical
  simp [pairConfigMult, allEqualConfig_coord, Ne.symm h]

lemma allEqualConfig_mem_H {n : ℕ} (q : Fin n × Fin n) :
    allEqualConfig q ∈ pairConfigNoSingleton 1 n := by
  rw [mem_pairConfigNoSingleton]
  intro q' hq'
  by_cases h : q' = pairCoordinate q.1 q.2
  · subst q'
    rw [allEqualConfig_mult_eq_four] at hq'
    norm_num at hq'
  · rw [allEqualConfig_mult_ne q q' h] at hq'
    norm_num at hq'

lemma allEqualConfig_support_card {n : ℕ} (q : Fin n × Fin n) :
    #(pairConfigSupport (allEqualConfig q)) = 1 := by
  have hsupp : pairConfigSupport (allEqualConfig q) =
      {pairCoordinate q.1 q.2} := by
    ext q'
    simp only [pairConfigSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    by_cases h : q' = pairCoordinate q.1 q.2
    · subst q'
      rw [allEqualConfig_mult_eq_four]
      norm_num
    · rw [allEqualConfig_mult_ne q q' h]
      simp [h]
  rw [hsupp]
  simp

/-- The degree-one source/target pair `({q.1}, {q.2})`. -/
def onePair {n : ℕ} (q : Fin n × Fin n) :
    OrderedTuple 1 n × OrderedTuple 1 n :=
  (orderedTupleSingleton q.1, orderedTupleSingleton q.2)

/-- The degree-one configuration with coordinate `q` in slot `0` and slot `t + 1`, and
coordinate `q'` in the other two slots. -/
def twoTwoConfig {n : ℕ} (t : Fin 3) (q q' : Fin n × Fin n) : PairConfig 1 n :=
  ![onePair q,
    if t = 0 then onePair q else onePair q',
    if t = 1 then onePair q else onePair q',
    if t = 2 then onePair q else onePair q']

lemma twoTwoConfig_coord {n : ℕ} (t : Fin 3) (q q' : Fin n × Fin n)
    (rl : Fin 4 × Fin 1) :
    pairConfigCoord (twoTwoConfig t q q') rl =
      if rl.1 = 0 ∨ rl.1 = Fin.succ t then pairCoordinate q.1 q.2
      else pairCoordinate q'.1 q'.2 := by
  rcases rl with ⟨r, l⟩
  have hl : l = 0 := Fin.eq_zero l
  subst l
  fin_cases t <;> fin_cases r <;>
    simp [twoTwoConfig, onePair, pairConfigCoord, orderedTupleSingleton]

lemma twoTwoConfig_filter_q {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) :
    Finset.univ.filter (fun rl : Fin 4 × Fin 1 =>
      pairConfigCoord (twoTwoConfig t q q') rl = pairCoordinate q.1 q.2) =
      ({((0 : Fin 4), (0 : Fin 1)), (Fin.succ t, (0 : Fin 1))} :
        Finset (Fin 4 × Fin 1)) := by
  ext rl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rcases rl with ⟨r, l⟩
  have hl : l = 0 := Fin.eq_zero l
  subst l
  rw [twoTwoConfig_coord]
  fin_cases t <;> fin_cases r <;> simp [Ne.symm h]

lemma twoTwoConfig_filter_q' {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) :
    Finset.univ.filter (fun rl : Fin 4 × Fin 1 =>
      pairConfigCoord (twoTwoConfig t q q') rl = pairCoordinate q'.1 q'.2) =
      (Finset.univ.erase ((0 : Fin 4), (0 : Fin 1))).erase
        (Fin.succ t, (0 : Fin 1)) := by
  ext rl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rcases rl with ⟨r, l⟩
  have hl : l = 0 := Fin.eq_zero l
  subst l
  rw [twoTwoConfig_coord]
  fin_cases t <;> fin_cases r <;> simp [h]

lemma twoTwoConfig_filter_other {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (q0 : Fin (n * n)) (h0 : q0 ≠ pairCoordinate q.1 q.2)
    (h1 : q0 ≠ pairCoordinate q'.1 q'.2) :
    Finset.univ.filter (fun rl : Fin 4 × Fin 1 =>
      pairConfigCoord (twoTwoConfig t q q') rl = q0) =
      (∅ : Finset (Fin 4 × Fin 1)) := by
  ext rl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases rl with ⟨r, l⟩
  have hl : l = 0 := Fin.eq_zero l
  subst l
  rw [twoTwoConfig_coord]
  fin_cases t <;> fin_cases r <;> simp [Ne.symm h0, Ne.symm h1]

lemma twoTwoConfig_mult {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) (q0 : Fin (n * n)) :
    pairConfigMult (twoTwoConfig t q q') q0 =
      if q0 = pairCoordinate q.1 q.2 then 2
      else if q0 = pairCoordinate q'.1 q'.2 then 2 else 0 := by
  by_cases h0 : q0 = pairCoordinate q.1 q.2
  · subst q0
    rw [ite_eq_left rfl]
    unfold pairConfigMult
    rw [twoTwoConfig_filter_q h]
    have hne : ((0 : Fin 4), (0 : Fin 1)) ≠ (Fin.succ t, (0 : Fin 1)) := by
      intro hst
      have hst' : (0 : Fin 4) = Fin.succ t := congrArg Prod.fst hst
      exact (Fin.succ_ne_zero t) hst'.symm
    simp [hne]
  · by_cases h1 : q0 = pairCoordinate q'.1 q'.2
    · subst q0
      have h1' : pairCoordinate q'.1 q'.2 ≠ pairCoordinate q.1 q.2 := Ne.symm h
      simp only [ite_eq_right h1']
      unfold pairConfigMult
      change (Finset.univ.filter (fun rl : Fin 4 × Fin 1 =>
        pairConfigCoord (twoTwoConfig t q q') rl = pairCoordinate q'.1 q'.2)).card = 2
      rw [twoTwoConfig_filter_q' h]
      have hne : ((0 : Fin 4), (0 : Fin 1)) ≠ (Fin.succ t, (0 : Fin 1)) := by
        intro hst
        have hst' : (0 : Fin 4) = Fin.succ t := congrArg Prod.fst hst
        exact (Fin.succ_ne_zero t) hst'.symm
      simp
    · unfold pairConfigMult
      simp only [ite_eq_right h0, ite_eq_right h1]
      rw [twoTwoConfig_filter_other q0 h0 h1]
      simp

lemma twoTwoConfig_mem_H {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) :
    twoTwoConfig t q q' ∈ pairConfigNoSingleton 1 n := by
  rw [mem_pairConfigNoSingleton]
  intro q0 hq0
  rw [twoTwoConfig_mult h q0] at hq0
  by_cases h0 : q0 = pairCoordinate q.1 q.2
  · subst q0
    norm_num at hq0
  · by_cases h1 : q0 = pairCoordinate q'.1 q'.2
    · subst q0
      norm_num at hq0
    · simp [h0, h1] at hq0

lemma twoTwoConfig_support_card {n : ℕ} {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) :
    #(pairConfigSupport (twoTwoConfig t q q')) = 2 := by
  have hsupp : pairConfigSupport (twoTwoConfig t q q') =
      {pairCoordinate q.1 q.2, pairCoordinate q'.1 q'.2} := by
    ext q0
    rw [mem_pairConfigSupport, twoTwoConfig_mult h q0]
    by_cases h0 : q0 = pairCoordinate q.1 q.2
    · subst q0
      simp [h]
    · by_cases h1 : q0 = pairCoordinate q'.1 q'.2
      · subst q0
        simp
      · simp [h0, h1]
  rw [hsupp]
  simp [h]

lemma allEqualConfig_weight {n : ℕ} (A : Fin n → Fin n → ℝ) (q : Fin n × Fin n) :
    ((n : ℝ) ^ #(pairConfigSupport (allEqualConfig q)))⁻¹ *
        ∏ r : Fin 4, |A ((allEqualConfig q r).1.1 0) ((allEqualConfig q r).2.1 0)| =
      (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4 := by
  rw [allEqualConfig_support_card]
  simp [allEqualConfig, orderedTupleSingleton]

lemma twoTwoConfig_weight {n : ℕ} (A : Fin n → Fin n → ℝ)
    {t : Fin 3} {q q' : Fin n × Fin n}
    (h : pairCoordinate q.1 q.2 ≠ pairCoordinate q'.1 q'.2) :
    ((n : ℝ) ^ #(pairConfigSupport (twoTwoConfig t q q')))⁻¹ *
        ∏ r : Fin 4, |A ((twoTwoConfig t q q' r).1.1 0)
          ((twoTwoConfig t q q' r).2.1 0)| =
      ((n : ℝ)⁻¹)^2 * |A q.1 q.2| ^ 2 * |A q'.1 q'.2| ^ 2 := by
  rw [twoTwoConfig_support_card h]
  fin_cases t <;>
    simp [twoTwoConfig, onePair, orderedTupleSingleton, Fin.prod_univ_succ]
  all_goals rw [← sq_abs (A q.1 q.2), ← sq_abs (A q'.1 q'.2)]
  all_goals ring_nf
  all_goals simp [sq_abs]

/-- Ordered pairs of matrix coordinates `(q, q')` with `q ≠ q'`. -/
def degreeOnePairDistinct (n : ℕ) :=
  {x : (Fin n × Fin n) × (Fin n × Fin n) //
    pairCoordinate x.1.1 x.1.2 ≠ pairCoordinate x.2.1 x.2.2}

instance degreeOnePairDistinct_finite {n : ℕ} : Finite (degreeOnePairDistinct n) :=
  Finite.of_injective (fun x : degreeOnePairDistinct n => x.1) Subtype.val_injective

instance degreeOnePairDistinct_fintype {n : ℕ} : Fintype (degreeOnePairDistinct n) :=
  Fintype.ofFinite _

lemma twoTwoConfig_injective {n : ℕ} :
    Function.Injective (fun x : Fin 3 × degreeOnePairDistinct n =>
      twoTwoConfig x.1 x.2.1.1 x.2.1.2) := by
  rintro ⟨t, ⟨⟨q, s⟩, h⟩⟩ ⟨t', ⟨⟨q2, s2⟩, h'⟩⟩ hcfg
  have hcoord := congrArg
    (fun c => pairConfigCoord c ((0 : Fin 4), (0 : Fin 1))) hcfg
  have hcoord' : pairCoordinate q.1 q.2 = pairCoordinate q2.1 q2.2 := by
    simpa [twoTwoConfig, onePair, pairConfigCoord, orderedTupleSingleton] using hcoord
  have hpair : (q.1, q.2) = (q2.1, q2.2) :=
    (finProdFinEquiv (m := n) (n := n)).injective hcoord'
  have hq : q = q2 := Prod.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  subst q2
  have htt : t = t' := by
    by_contra hne
    have hne' : Fin.succ t ≠ Fin.succ t' := by
      intro hst
      apply hne
      apply Fin.ext
      have hval : t.val + 1 = t'.val + 1 := by
        simpa using congrArg Fin.val hst
      omega
    have hslot := congrArg
      (fun c => pairConfigCoord c (Fin.succ t, (0 : Fin 1))) hcfg
    rw [twoTwoConfig_coord, twoTwoConfig_coord] at hslot
    simp [hne', h'] at hslot
  subst t'
  fin_cases t
  · have hslot := congrArg
      (fun c => pairConfigCoord c ((2 : Fin 4), (0 : Fin 1))) hcfg
    have hslot' : pairCoordinate s.1 s.2 = pairCoordinate s2.1 s2.2 := by
      simpa [twoTwoConfig, onePair, pairConfigCoord, orderedTupleSingleton] using hslot
    have hpair' : (s.1, s.2) = (s2.1, s2.2) :=
      (finProdFinEquiv (m := n) (n := n)).injective hslot'
    have hs : s = s2 := Prod.ext (congrArg Prod.fst hpair') (congrArg Prod.snd hpair')
    subst s2
    rfl
  · have hslot := congrArg
      (fun c => pairConfigCoord c ((1 : Fin 4), (0 : Fin 1))) hcfg
    have hslot' : pairCoordinate s.1 s.2 = pairCoordinate s2.1 s2.2 := by
      simpa [twoTwoConfig, onePair, pairConfigCoord, orderedTupleSingleton] using hslot
    have hpair' : (s.1, s.2) = (s2.1, s2.2) :=
      (finProdFinEquiv (m := n) (n := n)).injective hslot'
    have hs : s = s2 := Prod.ext (congrArg Prod.fst hpair') (congrArg Prod.snd hpair')
    subst s2
    rfl
  · have hslot := congrArg
      (fun c => pairConfigCoord c ((1 : Fin 4), (0 : Fin 1))) hcfg
    have hslot' : pairCoordinate s.1 s.2 = pairCoordinate s2.1 s2.2 := by
      simpa [twoTwoConfig, onePair, pairConfigCoord, orderedTupleSingleton] using hslot
    have hpair' : (s.1, s.2) = (s2.1, s2.2) :=
      (finProdFinEquiv (m := n) (n := n)).injective hslot'
    have hs : s = s2 := Prod.ext (congrArg Prod.fst hpair') (congrArg Prod.snd hpair')
    subst s2
    rfl

lemma allEqualConfig_injective {n : ℕ} :
    Function.Injective (allEqualConfig : (Fin n × Fin n) → PairConfig 1 n) := by
  intro q q' hcfg
  have hcoord := congrArg
    (fun c => pairConfigCoord c ((0 : Fin 4), (0 : Fin 1))) hcfg
  have hcoord' : pairCoordinate q.1 q.2 = pairCoordinate q'.1 q'.2 := by
    simpa [allEqualConfig, pairConfigCoord, orderedTupleSingleton] using hcoord
  have hpair : (q.1, q.2) = (q'.1, q'.2) :=
    (finProdFinEquiv (m := n) (n := n)).injective hcoord'
  exact Prod.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

/-- The injective parametrization of the degree-one configurations in `H`: `allEqualConfig q`,
or `twoTwoConfig t q q'` with `q ≠ q'`. -/
def degreeOneHCarrierMap {n : ℕ} :
    Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n) → PairConfig 1 n
  | Sum.inl q => allEqualConfig q
  | Sum.inr x => twoTwoConfig x.1 x.2.1.1 x.2.1.2

lemma degreeOneHCarrierMap_injective {n : ℕ} :
    Function.Injective (@degreeOneHCarrierMap n) := by
  intro x y hxy
  cases x with
  | inl q =>
      cases y with
      | inl q' =>
          exact congrArg Sum.inl (allEqualConfig_injective hxy)
      | inr z =>
          have hcard := congrArg (fun c => #(pairConfigSupport c)) hxy
          change #(pairConfigSupport (allEqualConfig q)) =
            #(pairConfigSupport (twoTwoConfig z.1 z.2.1.1 z.2.1.2)) at hcard
          rw [allEqualConfig_support_card, twoTwoConfig_support_card z.2.2] at hcard
          norm_num at hcard
  | inr z =>
      cases y with
      | inl q =>
          have hcard := congrArg (fun c => #(pairConfigSupport c)) hxy
          change #(pairConfigSupport (twoTwoConfig z.1 z.2.1.1 z.2.1.2)) =
            #(pairConfigSupport (allEqualConfig q)) at hcard
          rw [twoTwoConfig_support_card z.2.2, allEqualConfig_support_card] at hcard
          norm_num at hcard
      | inr z' =>
          exact congrArg Sum.inr (twoTwoConfig_injective hxy)

/-- The weight `n^{-|supp c|} ∏_r |A_{I_r,J_r}|` of a degree-one configuration in the no-singleton
sum. -/
def degreeOneHWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (c : PairConfig 1 n) : ℝ :=
  ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ *
    ∏ r : Fin 4, |A ((c r).1.1 0) ((c r).2.1 0)|

lemma degreeOneHWeight_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ)
    (c : PairConfig 1 n) : 0 ≤ degreeOneHWeight A c := by
  unfold degreeOneHWeight
  positivity

lemma degreeOneHCarrierMap_mem {n : ℕ} :
    ∀ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
      degreeOneHCarrierMap x ∈ pairConfigNoSingleton 1 n := by
  intro x
  cases x with
  | inl q =>
      simpa [degreeOneHCarrierMap] using (allEqualConfig_mem_H q)
  | inr z =>
      simpa [degreeOneHCarrierMap] using (twoTwoConfig_mem_H z.2.2)

lemma degreeOneHCarrier_sum_le {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHWeight A (degreeOneHCarrierMap x)) ≤
      ∑ c ∈ pairConfigNoSingleton 1 n, degreeOneHWeight A c := by
  classical
  let φ := @degreeOneHCarrierMap n
  have hφ : Function.Injective φ := degreeOneHCarrierMap_injective
  have hsub : (Finset.univ.image φ : Finset (PairConfig 1 n)) ⊆
      pairConfigNoSingleton 1 n := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, -, rfl⟩
    exact degreeOneHCarrierMap_mem x
  have himage :
      (∑ c ∈ (Finset.univ.image φ : Finset (PairConfig 1 n)), degreeOneHWeight A c) =
        ∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
          degreeOneHWeight A (φ x) := by
    rw [Finset.sum_image hφ.injOn]
  calc
    (∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHWeight A (degreeOneHCarrierMap x)) =
        ∑ c ∈ (Finset.univ.image φ : Finset (PairConfig 1 n)), degreeOneHWeight A c := by
          simpa [φ] using himage.symm
    _ ≤ ∑ c ∈ pairConfigNoSingleton 1 n, degreeOneHWeight A c := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro c hc hnot
      exact degreeOneHWeight_nonneg A c

/-- The degree-one configurations of `H` contribute
`Σ_q n^{-1} |A_q|^4 + 3 Σ_{q ≠ q'} n^{-2} |A_q|^2 |A_{q'}|^2` to the no-singleton sum. -/
lemma degreeOneHCarrier_sum_formula {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHWeight A (degreeOneHCarrierMap x)) =
      (∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4) +
        ∑ _ : Fin 3, ∑ z : degreeOnePairDistinct n,
          ((n : ℝ)⁻¹)^2 * |A z.1.1.1 z.1.1.2| ^ 2 *
            |A z.1.2.1 z.1.2.2| ^ 2 := by
  classical
  rw [Fintype.sum_sum_type]
  have hprod :
      (∑ x : Fin 3 × degreeOnePairDistinct n,
          degreeOneHWeight A (degreeOneHCarrierMap (Sum.inr x))) =
        ∑ t : Fin 3, ∑ z : degreeOnePairDistinct n,
          degreeOneHWeight A (degreeOneHCarrierMap (Sum.inr (t, z))) := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro q hq
    simpa [degreeOneHCarrierMap, degreeOneHWeight] using (allEqualConfig_weight A q)
  · apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro z hz
    simpa [degreeOneHCarrierMap, degreeOneHWeight] using (twoTwoConfig_weight A z.2)

end DegreeOneHCarrier

theorem pairConfigMult_constant {d n : ℕ} (I J : OrderedTuple d n) (q : Fin (n * n)) :
  pairConfigMult (fun _ : Fin 4 => (I, J)) q =
    4 * #{l : Fin d | pairCoordinate (I.1 l) (J.1 l) = q} := by
  classical
  rcases I with ⟨I, hI⟩
  rcases J with ⟨J, hJ⟩
  have h : (univ.filter (fun x : Fin 4 × Fin d =>
      pairConfigCoord (fun _ : Fin 4 => (⟨I, hI⟩, ⟨J, hJ⟩)) x = q)) =
      (univ : Finset (Fin 4)) ×ˢ (univ.filter (fun l : Fin d =>
        pairCoordinate (I l) (J l) = q)) := by
    ext x
    simp [pairConfigCoord]
    exact (Finset.mem_filter.trans (and_iff_right (mem_univ x)))
  exact (congrArg Finset.card h).trans (by rw [card_product]; simp)

theorem constantPairConfig_mem_noSingleton {d n : ℕ} (I J : OrderedTuple d n) :
  (fun _ : Fin 4 => (I, J)) ∈ pairConfigNoSingleton d n := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro q
  rw [pairConfigMult_constant]
  omega

theorem pairConfigSupport_constant_card {d n : ℕ} (I J : OrderedTuple d n) :
  #(pairConfigSupport (fun _ : Fin 4 => (I, J))) = d := by
  classical
  have h : pairConfigSupport (fun _ : Fin 4 => (I, J)) = orderedTuplePairSupport I J := by
    rw [pairConfigSupport_eq_image]
    ext q
    simp only [mem_image, mem_univ, true_and, orderedTuplePairSupport, pairConfigCoord]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨l, hl⟩
      exact ⟨(0, l), hl⟩
  exact (congrArg Finset.card h).trans (orderedTuplePairSupport_card I J)

/-- The constant configurations `(I, J)` repeated four times already give
`n^{-d} Σ_{I,J} |a_{I,J}|^4 ≤ Σ_{c ∈ H} n^{-|supp c|} ∏_r |a_{I_r,J_r}|`. -/
theorem diagonalSum_le_pairConfigNoSingleton_sum {d n : ℕ} (a : CoefficientArray d n) :
  ((n : ℝ) ^ d)⁻¹ * ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2| ^ 4 ≤
  ∑ c ∈ pairConfigNoSingleton d n,
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let f : OrderedTuple d n × OrderedTuple d n → PairConfig d n := fun x _ => x
  let w : PairConfig d n → ℝ := fun c =>
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hf : Function.Injective f := by
    intro x y h
    exact congrFun h 0
  have hsub : univ.image f ⊆ pairConfigNoSingleton d n := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := mem_image.mp hc
    exact constantPairConfig_mem_noSingleton x.1 x.2
  have heq : ((n : ℝ) ^ d)⁻¹ * ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2| ^ 4 =
      ∑ c ∈ univ.image f, w c := by
    rw [sum_image hf.injOn, mul_sum]
    apply sum_congr rfl
    intro x hx
    dsimp [w, f]
    rw [pairConfigSupport_constant_card]
    simp
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg hsub (by
    intro c _ _
    dsimp [w]
    positivity)

theorem coefficientRepresentation_pow_four_le_finiteHolder {d n : ℕ}
    (a : CoefficientArray d n) (π : Equiv.Perm (Fin n)) :
  coefficientRepresentation a π ^ 4 ≤
    (Fintype.card (OrderedTuple d n × OrderedTuple d n) : ℝ) ^ 3 *
      ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2| ^ 4 := by
  classical
  let b : OrderedTuple d n × OrderedTuple d n → ℝ :=
    fun x => a x.1 x.2 * permMonomial x.1 x.2 π
  have hrep : coefficientRepresentation a π = ∑ x, b x := by
    exact (Fintype.sum_prod_type b).symm
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow univ b (p := 4) (by norm_num)
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat, card_univ] at hsum
  have hcoeff : ∑ x, |b x| ^ 4 ≤ ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2| ^ 4 := by
    apply sum_le_sum
    intro x hx
    dsimp [b]
    unfold permMonomial
    split_ifs <;> simp
  rw [hrep]
  calc
    (∑ x, b x) ^ 4 = |∑ x, b x| ^ 4 := by
      calc
        _ = ((∑ x, b x) ^ 2) ^ 2 := by ring
        _ = (|∑ x, b x| ^ 2) ^ 2 := congrArg (fun z : ℝ => z ^ 2) (sq_abs _).symm
        _ = _ := by ring
    _ ≤ (∑ x, |b x|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs b univ) 4
    _ ≤ _ := hsum.trans (mul_le_mul_of_nonneg_left hcoeff (by positivity))

/-- For `n > 0`, pointwise `f(π)^4 ≤ n^{7d} Σ_{c ∈ H} n^{-|supp c|} ∏_r |a_{I_r,J_r}|`, from
Hölder's inequality and `diagonalSum_le_pairConfigNoSingleton_sum`. -/
theorem coefficientRepresentation_pow_four_le_power_mul_noSingleton_sum {d n : ℕ}
    (hn : 0 < n) (a : CoefficientArray d n) (π : Equiv.Perm (Fin n)) :
  coefficientRepresentation a π ^ 4 ≤
  (n : ℝ) ^ (7 * d) * ∑ c ∈ pairConfigNoSingleton d n,
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let H : ℝ := ∑ c ∈ pairConfigNoSingleton d n,
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  let S : ℝ := ∑ x : OrderedTuple d n × OrderedTuple d n, |a x.1 x.2| ^ 4
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hnR : (0: ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (OrderedTuple d n) ≤ n ^ d := by
    have h := Fintype.card_le_of_injective
      (fun x : OrderedTuple d n => x.1) (fun x y h => Subtype.ext h)
    simp only [Fintype.card_fun, Fintype.card_fin] at h
    exact h
  have hcardR : (Fintype.card (OrderedTuple d n × OrderedTuple d n) : ℝ) ≤ (n: ℝ) ^ (2 * d) := by
    have h := Nat.mul_self_le_mul_self hcard
    rw [← pow_add, ← two_mul] at h
    have h' : Fintype.card (OrderedTuple d n × OrderedTuple d n) ≤ n ^ (2 * d) := by
      rw [Fintype.card_prod]
      exact h
    exact_mod_cast h'
  have hdiag : S ≤ (n: ℝ) ^ d * H := by
    have h := diagonalSum_le_pairConfigNoSingleton_sum a
    change ((n: ℝ) ^ d)⁻¹ * S ≤ H at h
    have h' := mul_le_mul_of_nonneg_left h (le_of_lt (pow_pos hnR d))
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos hnR d)), one_mul] at h'
  calc
    _ ≤ (Fintype.card (OrderedTuple d n × OrderedTuple d n) : ℝ) ^ 3 * S :=
      coefficientRepresentation_pow_four_le_finiteHolder a π
    _ ≤ ((n: ℝ) ^ (2 * d)) ^ 3 * S :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcardR 3) hS
    _ ≤ ((n: ℝ) ^ (2 * d)) ^ 3 * ((n: ℝ) ^ d * H) :=
      mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      omega

/-- A crude form of the upper half for `n` in a bounded range: for `0 < n ≤ N`, the average
fourth moment of the permutation representation is at most `1 + N^{7d+1}/n` times the
no-singleton sum `Σ_{c ∈ H} n^{-|supp c|} ∏_r |a_{I_r,J_r}|`. -/
theorem permFourthMoment_le_noSingleton_sum_finiteRange {d n N : ℕ} (hn : 0 < n) (hnN : n ≤ N)
      (a : CoefficientArray d n) :
  (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
  (1 + (N : ℝ) ^ (7 * d + 1) / n) * ∑ c ∈ pairConfigNoSingleton d n,
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  classical
  let H : ℝ := ∑ c ∈ pairConfigNoSingleton d n,
    ((n: ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hnR : (0: ℝ) < n := by exact_mod_cast hn
  have hN : (n: ℝ) ≤ N := by exact_mod_cast hnN
  have hfactor : (n: ℝ) ^ (7 * d) ≤ 1 + (N: ℝ) ^ (7 * d + 1) / n := by
    have hpow := pow_le_pow_left₀ (le_of_lt hnR) hN (7 * d + 1)
    have hdiv : (n: ℝ) ^ (7 * d) ≤ (N: ℝ) ^ (7 * d + 1) / n := by
      apply (le_div_iff₀ hnR).mpr
      rw [← pow_succ]
      exact hpow
    linarith
  have havg : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ (n: ℝ) ^ (7 * d) * H := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin n), (n: ℝ) ^ (7 * d) * H :=
        sum_le_sum (fun π _ => coefficientRepresentation_pow_four_le_power_mul_noSingleton_sum hn a π)
      _ = _ := by simp [mul_comm]
  exact havg.trans (mul_le_mul_of_nonneg_right hfactor hH)
end

end Slice.SymmetricGroup
