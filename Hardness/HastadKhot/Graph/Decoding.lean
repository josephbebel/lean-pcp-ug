import Hardness.HastadKhot.Graph.SymmDiff
import Hardness.HastadKhot.Basic.EdgeDists
import Hardness.HastadKhot.Iterated.Fixing

/-!
# `P₂`'s decoding in Håstad–Khot §3.2.2, and the strategy it yields

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2, the paragraph beginning "Strategies for the provers can now
be defined as follows".

The decoding of §3.2.2 differs on `P₂`'s side from the one in the proof of Lemma 3.2 (soundness of
the basic test).  `P₁` is unchanged: on `W` he picks `β` with probability `B̂_β²` and answers a
uniformly random `y ∈ β`, which is `PCP.Hastad.Fourier.decodedLabelDist`.  `P₂`, on `U`, instead

* picks `d − 1` further sets `W_2, …, W_d` from the conditional distribution of `W` given `U`;
* picks `β_l` with probability `B̂_{l,β_l}²`, `l = 2, …, d`;
* picks `α` with probability `Â_α²` when `d` is odd, and takes `α = ∅` when `d` is even;
* answers a uniformly random element of `α ⊕ ⊕_{l=2}^d π₂(β_l)`.

Two facts make this work, and both are proved here:

* the answer set is **nonempty** — its cardinality is odd, by `odd_card_parityUnion_iff`,
  `odd_card_parityImage_iff` and folding of `A_U` and the `B_{W_l}`;
* on the **resonant** seeds — those with `α ⊕ ⊕_{l ≥ 2} π₂(β_l) = π₂(β_1)`, which by
  `parityUnion_cons_parityUnion_cons` is exactly `α = ⊕_{l=1}^d π₂(β_l)` — `P₂`'s answer set is
  `π₂(β_1)`, so the pair `(P₁, P₂)` succeeds with probability at least `|β_1|⁻¹`
  (`PCP.Hastad.Fourier.projectionHitFraction_parityImage_ge_inv_card`).

The paper bounds the success probability below (separately for even and odd `d`) by
`∑ Â²_{⊕_l π₂(β_l)} ∏_l B̂²_{l,β_l} (∑_l |β_l|)^{-1}`.  What is proved here is the *stronger*
`|β_1|^{-1}` in place of `(∑_l |β_l|)^{-1}`, which is what the decoding actually gives — `P₁`
answers inside `β_1` and `P₂` inside `π₂(β_1)` — and which is what makes the final constant
independent of `d`, hence of the number of iterations `k`.  With the paper's `∑_l |β_l|` the
truncation would have to keep *all* `d` of the `β_l` small, and `d` is not bounded by an absolute
constant (`Hardness/HastadKhot/ERRATA.md` E124).
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators
open Probability

noncomputable section

/-- **`P₂`'s extra randomness in §3.2.2**: the `d − 1 = n` further sets `W_l`, the Fourier sets
`β_l` he picks inside them, and the set `α`. -/
abbrev BipSeed (Y B A : Type*) (n : ℕ) : Type _ := (Fin n → Y) × (Fin n → Finset B) × Finset A

section Bip

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-! ## `P₂`'s conditional draw of a further `W`

The `W_l` of the iterated test are drawn independently from the conditional distribution of `W`
given `U`, which is `iterQ`; `condY` is that conditional distribution, made total by an arbitrary
choice at the (probability-zero) questions `U` of marginal `0`. -/

/-- The conditional distribution of `W` given `U = x`. -/
def condY (G : ProjectionGame X Y A B) [Nonempty Y] (x : X) (y : Y) : ℝ :=
  if qMargin G x = 0 then (if y = Classical.arbitrary Y then 1 else 0)
  else (G.q.p (x, y) : ℝ) / qMargin G x

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
theorem condY_nonneg (G : ProjectionGame X Y A B) [Nonempty Y] (x : X) (y : Y) :
    0 ≤ condY G x y := by
  unfold condY
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exact div_nonneg (G.q.p (x, y)).coe_nonneg (qMargin_nonneg G x)

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
theorem sum_condY (G : ProjectionGame X Y A B) [Nonempty Y] (x : X) :
    (∑ y : Y, condY G x y) = 1 := by
  classical
  unfold condY
  by_cases h : qMargin G x = 0
  · simp [h]
  · simp only [h, ite_false]
    rw [← Finset.sum_div]
    exact div_self h

/-! ## `P₂`'s weight on `α`

For odd `d` this is `Â_α²`; for even `d` the analysis does not produce an `A`-factor at all and
`P₂` uses `α = ∅`.  Writing both as one weight lets the paper's even and odd cases be handled by a
single argument; the parity statement `alphaWeight_odd_card_iff` is what makes `P₂`'s answer set
nonempty in both. -/

/-- `P₂`'s distribution on `α`: `Â_α²` for odd `d`, the point mass at `∅` for even `d`. -/
def alphaWeight (f : BoolCube A → Bool) (d : ℕ) (α : Finset A) : ℝ :=
  if Odd d then Boolean.Cube.fhat (BoolCube.signEval f) α ^ 2 else (if α = ∅ then 1 else 0)

theorem alphaWeight_nonneg (f : BoolCube A → Bool) (d : ℕ) (α : Finset A) :
    0 ≤ alphaWeight f d α := by
  unfold alphaWeight
  split_ifs <;> positivity

theorem sum_alphaWeight (f : BoolCube A → Bool) (d : ℕ) :
    (∑ α : Finset A, alphaWeight f d α) = 1 := by
  classical
  unfold alphaWeight
  by_cases h : Odd d
  · simp only [h, ite_true]
    exact PCP.Hastad.Fourier.signEval_parseval (α := A) f
  · simp only [h, ite_false]
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset A) (fun _ => (1 : ℝ))]
    simp

/-- **The parity of `α`.**  Whenever `P₂` can pick `α` at all, `|α| ≡ d (mod 2)`: for odd `d` this
is folding of `A_U` (`folded_fhat_eq_zero_of_even`), for even `d` it is `α = ∅`. -/
theorem alphaWeight_odd_card_iff {f : BoolCube A → Bool} (hf : BoolCube.Folded f) (d : ℕ)
    {α : Finset A} (h : alphaWeight f d α ≠ 0) : Odd α.card ↔ Odd d := by
  classical
  unfold alphaWeight at h
  by_cases hd : Odd d
  · rw [ite_eq_left hd] at h
    have hne : Boolean.Cube.fhat (BoolCube.signEval f) α ≠ 0 := by
      intro h0; exact h (by rw [h0]; ring)
    constructor
    · intro _; exact hd
    · intro _
      by_contra hc
      exact hne (folded_fhat_eq_zero_of_even hf (Nat.not_odd_iff_even.mp hc))
  · rw [ite_eq_right hd] at h
    have hα : α = ∅ := by
      by_contra hc
      rw [ite_eq_right hc] at h
      exact h rfl
    rw [hα]
    simp [hd]

/-! ## `P₂`'s seed and answer set -/

/-- The probability with which `P₂`, on question `x`, draws the seed `γ`. -/
def bipSeedWeight (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) (x : X) (γ : BipSeed Y B A n) : ℝ :=
  (∏ l : Fin n, condY G x (γ.1 l))
    * (∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (γ.1 l))) (γ.2.1 l) ^ 2)
    * alphaWeight (P.left x) (n + 1) γ.2.2

/-- **`P₂`'s answer set**: `α ⊕ ⊕_{l ≥ 2} π₂(β_l)`, written as the parity union of the family
`Fin.cons α (π₂ ∘ β)`. -/
def bipTarget (G : ProjectionGame X Y A B)
    (n : ℕ) (x : X) (γ : BipSeed Y B A n) : Finset A :=
  parityUnion (Fin.cons γ.2.2
    (fun l : Fin n => PCP.Fourier.parityImage (G.proj x (γ.1 l)) (γ.2.1 l))
      : Fin (n + 1) → Finset A)

omit [DecidableEq X] in
theorem bipSeedWeight_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (γ : BipSeed Y B A n) :
    0 ≤ bipSeedWeight G P n x γ := by
  unfold bipSeedWeight
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun l _ => condY_nonneg G x (γ.1 l))
    (Finset.prod_nonneg fun l _ => sq_nonneg _)) (alphaWeight_nonneg _ _ _)

omit [DecidableEq X] in
/-- **`P₂`'s seed weights are a probability distribution.**  The three factors are independent: the
`W_l` are drawn from `condY`, the `β_l` carry Parseval mass, and `α` carries `alphaWeight`. -/
theorem sum_bipSeedWeight (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) :
    (∑ γ : BipSeed Y B A n, bipSeedWeight G P n x γ) = 1 := by
  classical
  unfold bipSeedWeight
  rw [Fintype.sum_prod_type]
  have hin : ∀ yv : Fin n → Y,
      (∑ z : (Fin n → Finset B) × Finset A,
        (∏ l : Fin n, condY G x (yv l))
          * (∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (z.1 l) ^ 2)
          * alphaWeight (P.left x) (n + 1) z.2)
        = ∏ l : Fin n, condY G x (yv l) := by
    intro yv
    rw [Fintype.sum_prod_type]
    have hβ : ∀ βv : Fin n → Finset B,
        (∑ α : Finset A, (∏ l : Fin n, condY G x (yv l))
            * (∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
            * alphaWeight (P.left x) (n + 1) α)
          = (∏ l : Fin n, condY G x (yv l))
            * ∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2 := by
      intro βv
      rw [← Finset.mul_sum, sum_alphaWeight, mul_one]
    rw [Finset.sum_congr rfl fun βv _ => hβ βv, ← Finset.mul_sum,
      sum_pi_prod_gen (fun l : Fin n => fun β : Finset B =>
        Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) β ^ 2)]
    rw [Finset.prod_congr rfl fun l _ =>
      PCP.Hastad.Fourier.signEval_parseval (α := B) (P.right (yv l))]
    simp
  rw [Finset.sum_congr rfl fun yv _ => hin yv,
    sum_pi_prod_gen (fun _ : Fin n => fun y : Y => condY G x y)]
  rw [Finset.prod_congr rfl fun l _ => sum_condY G x]
  simp

omit [DecidableEq X] in
/-- **`P₂`'s answer set is nonempty.**  Its cardinality is `|α| + ∑_{l ≥ 2} |π₂(β_l)|`, which is
`≡ d + (d − 1) ≡ 1 (mod 2)`: `|α| ≡ d` by `alphaWeight_odd_card_iff` and each `|π₂(β_l)|` is odd by
folding of `B_{W_l}` (`folded_fhat_eq_zero_of_even`) together with `odd_card_parityImage_iff`. -/
theorem odd_card_bipTarget (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) {γ : BipSeed Y B A n}
    (hγ : bipSeedWeight G P n x γ ≠ 0) : Odd (bipTarget G n x γ).card := by
  classical
  set T : Fin (n + 1) → Finset A := Fin.cons γ.2.2
    (fun l : Fin n => PCP.Fourier.parityImage (G.proj x (γ.1 l)) (γ.2.1 l)) with hT
  have hβodd : ∀ l : Fin n,
      Odd (PCP.Fourier.parityImage (G.proj x (γ.1 l)) (γ.2.1 l)).card := by
    intro l
    rw [odd_card_parityImage_iff]
    by_contra hc
    have hz : Boolean.Cube.fhat (BoolCube.signEval (P.right (γ.1 l))) (γ.2.1 l) = 0 :=
      folded_fhat_eq_zero_of_even (hright (γ.1 l)) (Nat.not_odd_iff_even.mp hc)
    refine hγ ?_
    unfold bipSeedWeight
    have : (∏ m : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (γ.1 m))) (γ.2.1 m) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hz]; ring)
    rw [this]; ring
  have hα : Odd γ.2.2.card ↔ Odd (n + 1) := by
    refine alphaWeight_odd_card_iff (hleft x) (n + 1) ?_
    intro h0
    exact hγ (by unfold bipSeedWeight; rw [h0]; ring)
  have hrest : Odd (∑ l : Fin n,
      (PCP.Fourier.parityImage (G.proj x (γ.1 l)) (γ.2.1 l)).card) ↔ Odd n := by
    rw [odd_sum_of_forall_odd _ hβodd, Fintype.card_fin]
  have hsplit : (∑ i : Fin (n + 1), (T i).card)
      = γ.2.2.card + ∑ l : Fin n,
          (PCP.Fourier.parityImage (G.proj x (γ.1 l)) (γ.2.1 l)).card := by
    rw [hT, Fin.sum_univ_succ]
    simp
  have hgoal : Odd (∑ i : Fin (n + 1), (T i).card) := by
    rw [hsplit]
    simp only [Nat.odd_iff] at hα hrest ⊢
    omega
  unfold bipTarget
  rw [← hT, odd_card_parityUnion_iff]
  exact hgoal

omit [DecidableEq X] in
theorem bipTarget_nonempty (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) {γ : BipSeed Y B A n}
    (hγ : bipSeedWeight G P n x γ ≠ 0) : (bipTarget G n x γ).Nonempty := by
  refine Finset.card_pos.mp ?_
  have h := odd_card_bipTarget G P hleft hright n x hγ
  rw [Nat.odd_iff] at h
  omega

/-! ## `P₂`'s answer distribution -/

/-- The mass `P₂` puts on the label `a`: draw a seed and answer uniformly inside its target set. -/
def bipLeftMass (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) (x : X) (a : A) : ℝ := by
  classical
  exact ∑ γ : BipSeed Y B A n, bipSeedWeight G P n x γ *
    (if a ∈ bipTarget G n x γ then ((bipTarget G n x γ).card : ℝ)⁻¹ else 0)

omit [DecidableEq X] in
theorem bipLeftMass_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (a : A) : 0 ≤ bipLeftMass G P n x a := by
  classical
  unfold bipLeftMass
  refine Finset.sum_nonneg fun γ _ => mul_nonneg (bipSeedWeight_nonneg G P n x γ) ?_
  split_ifs
  · positivity
  · exact le_refl 0

omit [DecidableEq X] in
theorem sum_bipLeftMass (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) :
    (∑ a : A, bipLeftMass G P n x a) = 1 := by
  classical
  unfold bipLeftMass
  rw [Finset.sum_comm]
  have hterm : ∀ γ : BipSeed Y B A n,
      (∑ a : A, bipSeedWeight G P n x γ *
        (if a ∈ bipTarget G n x γ then ((bipTarget G n x γ).card : ℝ)⁻¹ else 0))
        = bipSeedWeight G P n x γ := by
    intro γ
    rw [← Finset.mul_sum]
    by_cases hγ : bipSeedWeight G P n x γ = 0
    · rw [hγ, zero_mul]
    · have hne := bipTarget_nonempty G P hleft hright n x hγ
      have hcard : ((bipTarget G n x γ).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr hne
      have : (∑ a : A, if a ∈ bipTarget G n x γ then
            ((bipTarget G n x γ).card : ℝ)⁻¹ else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        field_simp
      rw [this, mul_one]
  rw [Finset.sum_congr rfl fun γ _ => hterm γ]
  exact sum_bipSeedWeight G P n x

/-- **`P₂`'s answer distribution of §3.2.2.** -/
def bipLeftDist (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (n : ℕ) (x : X) : FDist A where
  p := fun a => NNReal.mk (bipLeftMass G P n x a) (bipLeftMass_nonneg G P n x a)
  mass_one := by
    rw [← NNReal.coe_inj, NNReal.coe_sum]
    exact sum_bipLeftMass G P hleft hright n x

omit [DecidableEq X] in
@[simp]
theorem bipLeftDist_apply (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) (a : A) :
    ((bipLeftDist G P hleft hright n x).p a : ℝ) = bipLeftMass G P n x a := rfl

/-! ## The fixed-edge lower bound

The paper's lower bounds on the success probability of the strategy (even and odd `d`), in the
sharper `|β_1|^{-1}` form. -/

/-- Dropping the terms outside the image of an injection can only decrease a sum of nonnegative
terms. -/
theorem sum_le_sum_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → κ)
    (he : Function.Injective e) (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ i : ι, f (e i)) ≤ ∑ k : κ, f k := by
  classical
  calc (∑ i : ι, f (e i)) = ∑ k ∈ (Finset.univ : Finset ι).image e, f k :=
        (Finset.sum_image fun a _ b _ h => he h).symm
    _ ≤ ∑ k : κ, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hf k

/-- **The resonant seed** attached to `(W_l, β_l)_{l ≥ 2}` and to a `β` on the distinguished `W`:
the unique `α` for which `P₂`'s answer set is `π₂(β)`. -/
def resSeed (G : ProjectionGame X Y A B) (n : ℕ) (x : X) (y : Y) (β : Finset B)
    (z : (Fin n → Y) × (Fin n → Finset B)) : BipSeed Y B A n :=
  (z.1, z.2, parityUnion (Fin.cons (PCP.Fourier.parityImage (G.proj x y) β)
    (fun l : Fin n => PCP.Fourier.parityImage (G.proj x (z.1 l)) (z.2 l))
      : Fin (n + 1) → Finset A))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] in
theorem resSeed_injective (G : ProjectionGame X Y A B) (n : ℕ) (x : X) (y : Y) (β : Finset B) :
    Function.Injective (resSeed G n x y β) := by
  intro z z' h
  have h1 : z.1 = z'.1 := congrArg (fun γ : BipSeed Y B A n => γ.1) h
  have h2 : z.2 = z'.2 := congrArg (fun γ : BipSeed Y B A n => γ.2.1) h
  exact Prod.ext h1 h2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq B] in
/-- **On a resonant seed `P₂`'s answer set is exactly `π₂(β)`.**  This is
`parityUnion_cons_parityUnion_cons`. -/
theorem bipTarget_resSeed (G : ProjectionGame X Y A B)
    (n : ℕ) (x : X) (y : Y) (β : Finset B) (z : (Fin n → Y) × (Fin n → Finset B)) :
    bipTarget G n x (resSeed G n x y β z) = PCP.Fourier.parityImage (G.proj x y) β := by
  unfold bipTarget resSeed
  exact parityUnion_cons_parityUnion_cons _ _

/-- **The resonant mass** `∑_{β_2 … β_d} Â²_{⊕_l π₂(β_l)} ∏_{l ≥ 2} B̂²_{l,β_l}`, averaged over
`P₂`'s draw of `W_2, …, W_d` — the weight that the paper's success-probability lower bounds attach
to `β_1 = β`. -/
def bipResWeight (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) (x : X) (y : Y) (β : Finset B) : ℝ :=
  ∑ z : (Fin n → Y) × (Fin n → Finset B), bipSeedWeight G P n x (resSeed G n x y β z)

omit [DecidableEq X] in
theorem bipResWeight_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (y : Y) (β : Finset B) :
    0 ≤ bipResWeight G P n x y β :=
  Finset.sum_nonneg fun _ _ => bipSeedWeight_nonneg G P n x _

omit [DecidableEq X] in
theorem bipResWeight_le_one (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (y : Y) (β : Finset B) :
    bipResWeight G P n x y β ≤ 1 := by
  unfold bipResWeight
  calc (∑ z : (Fin n → Y) × (Fin n → Finset B), bipSeedWeight G P n x (resSeed G n x y β z))
      ≤ ∑ γ : BipSeed Y B A n, bipSeedWeight G P n x γ :=
        sum_le_sum_comp_injective _ (resSeed_injective G n x y β) _
          (bipSeedWeight_nonneg G P n x)
    _ = 1 := sum_bipSeedWeight G P n x

/-- **The fixed-edge lower bound of §3.2.2**: the sum over odd `β` of `B̂_β²` times the resonant
mass `bipResWeight` times `|β|⁻¹`. -/
def bipEdgeSum (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) (x : X) (y : Y) : ℝ :=
  ∑ β : Finset B, if Odd β.card then
    Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β / (β.card : ℝ)
  else 0

omit [DecidableEq X] in
theorem bipEdgeSum_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (y : Y) : 0 ≤ bipEdgeSum G P n x y := by
  unfold bipEdgeSum
  refine Finset.sum_nonneg fun β _ => ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (bipResWeight_nonneg G P n x y β))
      (by positivity)
  · exact le_refl 0

/-! ### Expanding the decoded edge probability -/

omit [DecidableEq X] in
/-- **The decoded edge probability, expanded over the two set choices.**  This is
`PCP.Hastad.Fourier.decodedEdgeSatisfaction_eq_fourierSetSum` with `P₂`'s Fourier decoding replaced by the
seed decoding of §3.2.2. -/
theorem bipEdgeProb_eq (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) (y : Y) :
    ((bipLeftDist G P hleft hright n x).prod
        (PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y))).prob
        (fun ab : A × B => ab.1 = G.proj x y ab.2)
      = ∑ β : Finset B, ∑ γ : BipSeed Y B A n,
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipSeedWeight G P n x γ
            * PCP.Hastad.Fourier.projectionHitFraction (G.proj x y) (bipTarget G n x γ) β := by
  classical
  rw [prob_pair_eq_sum G (bipLeftDist G P hleft hright n)
    (fun y => PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y)) x y]
  have hstep : ∀ b : B,
      ((PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y)).p b : ℝ) *
          ((bipLeftDist G P hleft hright n x).p (G.proj x y b) : ℝ)
        = ∑ β : Finset B, ∑ γ : BipSeed Y B A n,
            (if b ∈ β then Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 / (β.card : ℝ) else 0) *
              (bipSeedWeight G P n x γ *
                (if G.proj x y b ∈ bipTarget G n x γ then
                  ((bipTarget G n x γ).card : ℝ)⁻¹ else 0)) := by
    intro b
    rw [PCP.Hastad.Fourier.decodedLabelDist_apply, bipLeftDist_apply]
    unfold PCP.Hastad.Fourier.decodedLabelMass bipLeftMass
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun b _ => hstep b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hpt : ∀ b : B,
      (if b ∈ β then Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 / (β.card : ℝ) else 0) *
          (bipSeedWeight G P n x γ *
            (if G.proj x y b ∈ bipTarget G n x γ then
              ((bipTarget G n x γ).card : ℝ)⁻¹ else 0))
        = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipSeedWeight G P n x γ *
            (if b ∈ β then
              (if G.proj x y b ∈ bipTarget G n x γ then
                (1 / ((bipTarget G n x γ).card : ℝ)) * (1 / (β.card : ℝ)) else 0)
              else 0) := by
    intro b
    split_ifs <;> field_simp <;> ring
  rw [Finset.sum_congr rfl fun b _ => hpt b, ← Finset.mul_sum]
  congr 1
  unfold PCP.Hastad.Fourier.projectionHitFraction
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun b _ => rfl
  ext b
  simp

omit [DecidableEq X] in
/-- **The paper's success-probability lower bound, sharpened.**  The decoded pair of answers of
§3.2.2 succeeds at the question pair `(x, y)` with probability at least `bipEdgeSum`. -/
theorem bipEdgeSum_le_prob (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) (x : X) (y : Y) :
    bipEdgeSum G P n x y
      ≤ ((bipLeftDist G P hleft hright n x).prod
          (PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y))).prob
          (fun ab : A × B => ab.1 = G.proj x y ab.2) := by
  classical
  rw [bipEdgeProb_eq G P hleft hright n x y]
  unfold bipEdgeSum
  refine Finset.sum_le_sum fun β _ => ?_
  by_cases hodd : Odd β.card
  · rw [ite_eq_left hodd]
    have hcard : (0 : ℝ) < (β.card : ℝ) := by
      have : 0 < β.card := by
        rcases Nat.odd_iff.mp hodd with h
        omega
      exact_mod_cast this
    -- keep only the resonant seeds
    have hres : (∑ z : (Fin n → Y) × (Fin n → Finset B),
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            bipSeedWeight G P n x (resSeed G n x y β z) *
            PCP.Hastad.Fourier.projectionHitFraction (G.proj x y)
              (bipTarget G n x (resSeed G n x y β z)) β)
        ≤ ∑ γ : BipSeed Y B A n,
            Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipSeedWeight G P n x γ
              * PCP.Hastad.Fourier.projectionHitFraction (G.proj x y) (bipTarget G n x γ) β :=
      sum_le_sum_comp_injective _ (resSeed_injective G n x y β) _ fun γ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (bipSeedWeight_nonneg G P n x γ))
          (PCP.Hastad.Fourier.projectionHitFraction_nonneg _ _ _)
    refine le_trans ?_ hres
    have hhit : (1 : ℝ) / (β.card : ℝ)
        ≤ PCP.Hastad.Fourier.projectionHitFraction (G.proj x y)
            (PCP.Fourier.parityImage (G.proj x y) β) β :=
      PCP.Hastad.Fourier.projectionHitFraction_parityImage_ge_inv_card (G.proj x y) β hodd
    have hterm : ∀ z : (Fin n → Y) × (Fin n → Finset B),
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            bipSeedWeight G P n x (resSeed G n x y β z) / (β.card : ℝ)
          ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipSeedWeight G P n x (resSeed G n x y β z) *
              PCP.Hastad.Fourier.projectionHitFraction (G.proj x y)
                (bipTarget G n x (resSeed G n x y β z)) β := by
      intro z
      rw [bipTarget_resSeed G n x y β z]
      have hc : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
          bipSeedWeight G P n x (resSeed G n x y β z) :=
        mul_nonneg (sq_nonneg _) (bipSeedWeight_nonneg G P n x _)
      calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipSeedWeight G P n x (resSeed G n x y β z) / (β.card : ℝ)
          = (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipSeedWeight G P n x (resSeed G n x y β z)) * (1 / (β.card : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hhit hc
    calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            / (β.card : ℝ)
        = ∑ z : (Fin n → Y) × (Fin n → Finset B),
            Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipSeedWeight G P n x (resSeed G n x y β z) / (β.card : ℝ) := by
          unfold bipResWeight
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hterm z
  · rw [ite_eq_right hodd]
    have hz : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0 :=
      folded_fhat_eq_zero_of_even (hright y) (Nat.not_odd_iff_even.mp hodd)
    have : ∀ γ : BipSeed Y B A n,
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipSeedWeight G P n x γ
          * PCP.Hastad.Fourier.projectionHitFraction (G.proj x y) (bipTarget G n x γ) β = 0 := by
      intro γ; rw [hz]; ring
    rw [Finset.sum_congr rfl fun γ _ => this γ, Finset.sum_const_zero]

/-! ## The global decoded sum, and the strategy it produces -/

/-- **The decoded success probability of §3.2.2**, averaged over the question pair. -/
def bipDecodedSum (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * bipEdgeSum G P n xy.1 xy.2

omit [DecidableEq X] in
theorem bipDecodedSum_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) : 0 ≤ bipDecodedSum G P n :=
  Finset.sum_nonneg fun xy _ => mul_nonneg (q_nonneg G xy) (bipEdgeSum_nonneg G P n xy.1 xy.2)

omit [DecidableEq X] in
theorem bipDecodedSum_le_edgeDistSum (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hleft : ∀ x, BoolCube.Folded (P.left x))
    (hright : ∀ y, BoolCube.Folded (P.right y)) (n : ℕ) :
    bipDecodedSum G P n
      ≤ edgeDistSum G (bipLeftDist G P hleft hright n)
          (fun y => PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y)) := by
  unfold bipDecodedSum edgeDistSum
  refine Finset.sum_le_sum fun xy _ => ?_
  exact mul_le_mul_of_nonneg_left (bipEdgeSum_le_prob G P hleft hright n xy.1 xy.2)
    (q_nonneg G xy)

/-- **The extraction of §3.2.2's strategy.**  This is where the *randomized* half of the strategy
matters: unlike §3.2.1, `P₂` here samples `d − 1` further sets `W_l` as part of his answer, so the
decoded strategy is randomized and `randomized_strategies_do_not_help` — in the form
`exists_strategy_edgeDistSum_le` — is what converts it into a deterministic one. -/
theorem exists_strategy_bipDecodedSum_le (G : ProjectionGame X Y A B) [Nonempty Y]
    [Nonempty A] [Nonempty B] (P : PCP.Hastad.InnerProof G)
    (hleft : ∀ x, BoolCube.Folded (P.left x)) (hright : ∀ y, BoolCube.Folded (P.right y))
    (n : ℕ) : ∃ σ : Strategy X Y A B, bipDecodedSum G P n ≤ G.winProb σ := by
  obtain ⟨σ, hσ⟩ := exists_strategy_edgeDistSum_le G (bipLeftDist G P hleft hright n)
    (fun y => PCP.Hastad.Fourier.decodedLabelDist (P.right y) (hright y))
  exact ⟨σ, le_trans (bipDecodedSum_le_edgeDistSum G P hleft hright n) hσ⟩

/-! ## The paper's upper estimate for `|T_{2d}|`, and its truncation

The paper's upper estimate for `|T_{2d}|` (separately for even and odd `d`) carries the geometric
factor `2^{−|α'|/2}` with `α' = ∪_{l=1}^d π(β_l)`.  Since `π(β_1) ⊆ α'`, that factor is at most
`2^{−|π(β_1)|/2}`, and the weaker bound is all the remaining argument uses; `bipTermSum` is the
paper's estimate with the geometric factor weakened in this way, so that it has *exactly* the shape
of the basic test's bias bound (summand `betaTerm`) with `|Â_{π₂β}|` replaced by the resonant mass
`bipResWeight`. -/

/-- **The paper's upper estimate for `|T_{2d}|`**, with the geometric factor of the distinguished
column only. -/
def bipTermSum (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n : ℕ) : ℝ :=
  ∑ xy : X × Y, (G.q.p xy : ℝ) * ∑ β : Finset B,
    Boolean.Cube.fhat (BoolCube.signEval (P.right xy.2)) β ^ 2 * bipResWeight G P n xy.1 xy.2 β
      * geomFactor G xy.1 xy.2 β

/-- The part of `bipTermSum` discarded because `|β| ≥ S`. -/
def bipBigSum (G : ProjectionGame X Y A B) [Nonempty Y] (P : PCP.Hastad.InnerProof G)
    (n S : ℕ) : ℝ := by
  classical
  exact ∑ xy : X × Y, (G.q.p xy : ℝ) * ∑ β ∈ bigBetas (B := B) S,
    Boolean.Cube.fhat (BoolCube.signEval (P.right xy.2)) β ^ 2 * bipResWeight G P n xy.1 xy.2 β
      * geomFactor G xy.1 xy.2 β

omit [DecidableEq X] in
/-- **The truncation, one `β` at a time.**  Below the cut the geometric factor is at most `2` and
`S/|β| ≥ 1`, so the summand of `bipTermSum` is at most `2S` times the summand of `bipEdgeSum`. -/
theorem bipTerm_le_card_mul (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hright : ∀ y, BoolCube.Folded (P.right y)) (n S : ℕ)
    (x : X) (y : Y) {β : Finset B} (hcard : β.card ≤ S) :
    Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
        * geomFactor G x y β
      ≤ 2 * (S : ℝ) *
        (if Odd β.card then
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            / (β.card : ℝ)
        else 0) := by
  classical
  by_cases hodd : Odd β.card
  · rw [ite_eq_left hodd]
    have hpos : 0 < β.card := by
      have := Nat.odd_iff.mp hodd
      omega
    have hk : (0 : ℝ) < (β.card : ℝ) := by exact_mod_cast hpos
    have hkS : (β.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcard
    have hcoef : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
        bipResWeight G P n x y β :=
      mul_nonneg (sq_nonneg _) (bipResWeight_nonneg G P n x y β)
    have hgeo : geomFactor G x y β ≤ 2 := geom_factor_le_two _
    calc Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β
        ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β * 2 :=
          mul_le_mul_of_nonneg_left hgeo hcoef
      _ ≤ 2 * (S : ℝ) * (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            bipResWeight G P n x y β / (β.card : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hk]
          nlinarith
  · rw [ite_eq_right hodd]
    have hz : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0 :=
      folded_fhat_eq_zero_of_even (hright y) (Nat.not_odd_iff_even.mp hodd)
    rw [hz]
    simp

omit [DecidableEq X] in
/-- **The truncation at one question pair.** -/
theorem bipEdgeTerm_le (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hright : ∀ y, BoolCube.Folded (P.right y)) (n S : ℕ)
    (x : X) (y : Y) :
    (∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
        bipResWeight G P n x y β * geomFactor G x y β)
      ≤ (∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
          bipResWeight G P n x y β * geomFactor G x y β)
        + 2 * (S : ℝ) * bipEdgeSum G P n x y := by
  classical
  have hsplit : (∑ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
        bipResWeight G P n x y β * geomFactor G x y β)
      = (∑ β ∈ Finset.univ.filter (fun β : Finset B => S ≤ β.card),
            Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipResWeight G P n x y β * geomFactor G x y β)
        + ∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
            Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              bipResWeight G P n x y β * geomFactor G x y β :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hsmall : (∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
          bipResWeight G P n x y β * geomFactor G x y β)
      ≤ 2 * (S : ℝ) * bipEdgeSum G P n x y := by
    have hstep : (∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
            bipResWeight G P n x y β * geomFactor G x y β)
        ≤ ∑ β ∈ Finset.univ.filter (fun β : Finset B => ¬ S ≤ β.card),
            2 * (S : ℝ) * (if Odd β.card then
              Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
                / (β.card : ℝ) else 0) := by
      refine Finset.sum_le_sum fun β hβ => ?_
      have hlt : ¬ S ≤ β.card := (Finset.mem_filter.mp hβ).2
      exact bipTerm_le_card_mul G P hright n S x y (le_of_lt (not_le.mp hlt))
    refine le_trans hstep ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold bipEdgeSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun β _ _ => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (bipResWeight_nonneg G P n x y β))
        (by positivity)
    · exact le_refl 0
  rw [hsplit]
  have hbig : (∑ β ∈ Finset.univ.filter (fun β : Finset B => S ≤ β.card),
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
          bipResWeight G P n x y β * geomFactor G x y β)
      = ∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
          bipResWeight G P n x y β * geomFactor G x y β := by
    unfold bigBetas
    rfl
  rw [hbig]
  linarith

omit [DecidableEq X] in
/-- **The truncation, averaged over the question pair.** -/
theorem bipTermSum_le (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (hright : ∀ y, BoolCube.Folded (P.right y)) (n S : ℕ) :
    bipTermSum G P n ≤ bipBigSum G P n S + 2 * (S : ℝ) * bipDecodedSum G P n := by
  classical
  unfold bipTermSum bipBigSum bipDecodedSum
  calc (∑ xy : X × Y, (G.q.p xy : ℝ) * ∑ β : Finset B,
          Boolean.Cube.fhat (BoolCube.signEval (P.right xy.2)) β ^ 2 *
            bipResWeight G P n xy.1 xy.2 β * geomFactor G xy.1 xy.2 β)
      ≤ ∑ xy : X × Y, (G.q.p xy : ℝ) *
          ((∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right xy.2)) β ^ 2 *
              bipResWeight G P n xy.1 xy.2 β * geomFactor G xy.1 xy.2 β)
            + 2 * (S : ℝ) * bipEdgeSum G P n xy.1 xy.2) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        exact mul_le_mul_of_nonneg_left (bipEdgeTerm_le G P hright n S xy.1 xy.2)
          (q_nonneg G xy)
    _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun xy _ => by ring

/-! ### The discarded tail

The aggregation is the one of `outerBigBetaSum_le_of_edge`: the only properties of the weight
attached to the left table that it uses are `0 ≤ bipResWeight ≤ 1` (which is Parseval, here in the
form `sum_bipSeedWeight`) and `∑_β B̂_β² = 1`. -/

omit [DecidableEq X] in
theorem sum_x_bipBigTerm_le (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n S : ℕ) (y : Y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ β : Finset B, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ≠ 0 → S ≤ β.card →
      (∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β)
        ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ)) :
    (∑ x : X, (G.q.p (x, y) : ℝ) * ∑ β ∈ bigBetas (B := B) S,
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
          * geomFactor G x y β)
      ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ) := by
  classical
  have hQ : (0 : ℝ) ≤ ∑ x : X, (G.q.p (x, y) : ℝ) :=
    Finset.sum_nonneg fun x _ => q_nonneg G (x, y)
  have hcQ : (0 : ℝ) ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ) := mul_nonneg hc hQ
  have hswap : (∑ x : X, (G.q.p (x, y) : ℝ) * ∑ β ∈ bigBetas (B := B) S,
        Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
          * geomFactor G x y β)
      = ∑ β ∈ bigBetas (B := B) S, ∑ x : X, (G.q.p (x, y) : ℝ) *
          (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hterm : ∀ β ∈ bigBetas (B := B) S,
      (∑ x : X, (G.q.p (x, y) : ℝ) *
          (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β))
        ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := by
    intro β hβ
    by_cases hz : Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β = 0
    · have hzero : ∀ x : X, (G.q.p (x, y) : ℝ) *
          (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β) = 0 := by
        intro x; rw [hz]; ring
      rw [Finset.sum_congr rfl fun x _ => hzero x, Finset.sum_const_zero, hz]
      simp
    · have hcard : S ≤ β.card := by simpa [bigBetas, Finset.mem_filter] using hβ
      have hstep : ∀ x : X, (G.q.p (x, y) : ℝ) *
          (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β)
          ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              ((G.q.p (x, y) : ℝ) * geomFactor G x y β) := by
        intro x
        have hR := bipResWeight_le_one G P n x y β
        have hg := geomFactor_nonneg G x y β
        have hq := q_nonneg G (x, y)
        have hcoef : (0 : ℝ) ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
            * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg hq hg)
        calc (G.q.p (x, y) : ℝ) *
              (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
                * geomFactor G x y β)
            = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
                * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) * bipResWeight G P n x y β := by
              ring
          _ ≤ Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
                * ((G.q.p (x, y) : ℝ) * geomFactor G x y β) * 1 :=
              mul_le_mul_of_nonneg_left hR hcoef
          _ = _ := by ring
      calc (∑ x : X, (G.q.p (x, y) : ℝ) *
              (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
                * geomFactor G x y β))
          ≤ ∑ x : X, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              ((G.q.p (x, y) : ℝ) * geomFactor G x y β) := Finset.sum_le_sum fun x _ => hstep x
        _ = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 *
              ∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (h β hz hcard) (sq_nonneg _)
  rw [hswap]
  calc (∑ β ∈ bigBetas (B := B) S, ∑ x : X, (G.q.p (x, y) : ℝ) *
          (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β))
      ≤ ∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
          * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ β ∈ bigBetas (B := B) S, Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2)
          * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (c * ∑ x : X, (G.q.p (x, y) : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_bigBetas_fhat_sq_le_one G P y S) hcQ
    _ = _ := one_mul _

omit [DecidableEq X] in
/-- **The discarded tail, aggregated** — the analogue of `outerBigBetaSum_le_of_edge` for the
resonant weight of §3.2.2.  The hypothesis is *identical*, so the same instance of Håstad's
Lemma 6.9 discharges it. -/
theorem bipBigSum_le_of_edge (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n S : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (y : Y) (β : Finset B), Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ≠ 0 →
      S ≤ β.card →
      (∑ x : X, (G.q.p (x, y) : ℝ) * geomFactor G x y β)
        ≤ c * ∑ x : X, (G.q.p (x, y) : ℝ)) :
    bipBigSum G P n S ≤ c := by
  classical
  have hswap : bipBigSum G P n S
      = ∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) * ∑ β ∈ bigBetas (B := B) S,
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β := by
    unfold bipBigSum
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hswap]
  calc (∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) * ∑ β ∈ bigBetas (B := B) S,
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β)
      ≤ ∑ y : Y, c * ∑ x : X, (G.q.p (x, y) : ℝ) :=
        Finset.sum_le_sum fun y _ => sum_x_bipBigTerm_le G P n S y hc (h y)
    _ = c * ∑ y : Y, ∑ x : X, (G.q.p (x, y) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ = c := by rw [sum_y_sum_x_q_eq_one, mul_one]

end Bip

end

end Hardness.HastadKhot
