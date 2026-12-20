import UniqueGames.DKKMS.Completeness.Counting
import UniqueGames.DKKMS.ListDecoding.FlagSampling

/-!
# The covering property (Section 4.4 of DKKMS)

Section 4.4 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, defines two distributions and states two lemmas about them.

> **Definition (covering distributions).**  Let `U ∈ 𝒰` and let `ℓ ≥ 1`.  Let `𝓛, 𝓛'` be
> distributions over `ℓ`-dimensional subspaces of `X_U` sampled as follows.
> * `𝓛`: choose a uniformly random `ℓ`-dimensional subspace of `X_U`.
> * `𝓛'`: choose a random `V ⊆ U` as in the edge distribution of `G_unfolded`, and then choose a
>   uniformly random `ℓ`-dimensional subspace of `X_V`.
>
> **Lemma (normal covering).**  Suppose `2^ℓ β ≤ 1/8`.  Then
> `SD(𝓛, 𝓛') ≤ β √k · 2^{ℓ+4}`.
>
> **Lemma (conditional covering).**  Let `0 ≤ q ≤ ℓ-1`.  Let `𝓛_Q, 𝓛'_Q` be `𝓛, 𝓛'`
> conditioned on `Q ⊆ L`.  Suppose `2^ℓ β ≤ 1/8`.  Then for at least a `1 - √β k^{1/4}` fraction
> of `Q`, `SD(𝓛_Q, 𝓛'_Q) ≤ √β k^{1/4} · 2^{ℓ+5}`.  Such `Q` are called *smooth*.

The paper states both lemmas "as described in [KMS, Lemmas 4.6, 4.7]" (Khot–Minzer–Safra,
*On Independent Sets, 2-to-2 Games and Grassmann Graphs*).  The normal covering bound
(`statDist_coveringDist_le`) is proved here by an exact subspace-level second-moment
calculation.  The conditional bound (`card_smooth_ge`) is derived from it: finite conditional
total variation costs a factor of at most two on average, and Markov gives the stated smooth
fraction.

The file also contains:

* `statDist`, with nonnegativity, symmetry, vanishing on the diagonal, and the transfer bound
  `|E_p f - E_q f| ≤ 2M · SD(p,q)`, which is how Section 5.2 uses statistical distance (to move an
  event from `𝓛'` to `𝓛`);
* `uniformCoordDist`, `uniformVarDist` and `coveringDist`, the latter two being `𝓛` and `𝓛'`,
  together with the proof that they are probability distributions.  For `𝓛'` this takes a short
  argument: it is a `β`-weighted mixture, and the mixture is normalized because each component
  is (which needs the zoom window `Gr(X_V, ℓ)` to be nonempty, i.e. `ℓ ≤ |V|`) *and* because the
  invalid restrictions have weight zero;
* `condDist`, conditioning on a `Finset` of outcomes, with the same normalization statement;
* `sum_mul_statDist_condDist_le` and `avgOn_conditional_statDist_le`, the conditional total
  variation and Grassmann-incidence disintegration steps that prove `card_smooth_ge`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann


open scoped BigOperators

/-! ## Statistical distance -/

/-- The statistical distance (total variation distance) between two weightings of a finite type,
`SD(p,q) = ½ Σ_x |p x - q x|`. -/
def statDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

theorem statDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ statDist p q := by
  rw [statDist]
  positivity

theorem statDist_comm {α : Type*} [Fintype α] (p q : α → ℝ) : statDist p q = statDist q p := by
  rw [statDist, statDist]
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

@[simp] theorem statDist_self {α : Type*} [Fintype α] (p : α → ℝ) : statDist p p = 0 := by
  rw [statDist]
  simp

/-- **Finite TV-to-second-moment reduction on a common support.**  If two finite weightings
agree off `S`, their statistical distance is at most one half of the square root of `|S|` times
their squared `L²` discrepancy on `S`.

This is the Cauchy–Schwarz step in the proof of `statDist_coveringDist_le`: there
`S = Gr(X_U, ell)`, the first weighting is uniform on `S`, and what remains is the
likelihood-ratio second moment of `coveringDist`. -/
theorem statDist_le_sqrt_card_mul_sum_sq_of_eq_off
    {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (p q : α → ℝ)
    (hoff : ∀ x, x ∉ S → p x = q x) :
    statDist p q ≤
      Real.sqrt ((S.card : ℝ) * ∑ x ∈ S, (p x - q x) ^ 2) / 2 := by
  have hsupport :
      ∑ x : α, |p x - q x| = ∑ x ∈ S, |p x - q x| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    rw [hoff x hx, sub_self, abs_zero]
  have hnonneg : 0 ≤ ∑ x ∈ S, |p x - q x| :=
    Finset.sum_nonneg fun x _ => abs_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun _x => (1 : ℝ)) (fun x => |p x - q x|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsqrt :
      ∑ x ∈ S, |p x - q x| ≤
        Real.sqrt ((S.card : ℝ) * ∑ x ∈ S, (p x - q x) ^ 2) := by
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hcs
  rw [statDist, hsupport]
  linarith

/-- **Balanced Gaussian-binomial comparison.**  If
`n + s = a + b + t`, with `s ≤ a ≤ b`, then

`[n choose ell]₂ [s choose ell]₂
  ≤ 2^{t(ell+1)} [a choose ell]₂ [b choose ell]₂`.

For `t = 0` this is the log-concavity of the Gaussian binomial as the ambient
dimension varies: moving one dimension from the larger endpoint to the smaller
one can only increase the product.  The proof derives that one-step comparison
from the exact dual incidence identity.  The `t` unmatched dimensions are then
removed using the codimension bound `grCard_le_pow_mul_grCard_sub`.

In `statDist_coveringDist_le`, `n` is the full variable dimension, `s` is the
intersection of two restriction spaces, `a,b` are their dimensions, and `t` is
the number of variables missed by their union. -/
theorem grCard_mul_grCard_le_pow_mul {ell n s a b t : ℕ} (hell : ell ≤ s)
    (hsa : s ≤ a) (hab : a ≤ b) (hsum : n + s = a + b + t) :
    (grCard n ell : ℝ) * grCard s ell ≤
      2 ^ (t * (ell + 1)) * grCard a ell * grCard b ell := by
  have hratio : ∀ a b : ℕ, ell + 1 ≤ b → b ≤ a + 1 →
      (grCard (a + 1) ell : ℝ) * grCard (b - 1) ell ≤
        grCard a ell * grCard b ell := by
    intro a b hellb hba
    have hA := congrArg (fun m : ℕ => (m : ℝ))
      (grCard_mul_pow_sub_one_dual ell (a + 1))
    have hB := congrArg (fun m : ℕ => (m : ℝ))
      (grCard_mul_pow_sub_one_dual ell b)
    push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (a + 1 - ell)),
      Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (b - ell)),
      Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (a + 1)),
      Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ b)] at hA hB
    have hdenA : (0 : ℝ) < 2 ^ (a + 1 - ell) - 1 := by
      have : 1 < (2 : ℝ) ^ (a + 1 - ell) := by
        apply one_lt_pow₀ (by norm_num)
        omega
      linarith
    have hdenB : (0 : ℝ) < 2 ^ (b - ell) - 1 := by
      have : 1 < (2 : ℝ) ^ (b - ell) := by
        apply one_lt_pow₀ (by norm_num)
        omega
      linarith
    have harith :
        ((2 : ℝ) ^ (a + 1) - 1) * (2 ^ (b - ell) - 1) ≤
          (2 ^ b - 1) * (2 ^ (a + 1 - ell) - 1) := by
      have hsplitA : (2 : ℝ) ^ (a + 1) = 2 ^ ell * 2 ^ (a + 1 - ell) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplitB : (2 : ℝ) ^ b = 2 ^ ell * 2 ^ (b - ell) := by
        rw [← pow_add]
        congr 1
        omega
      have hmono : (2 : ℝ) ^ (b - ell) ≤ 2 ^ (a + 1 - ell) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpowell : (1 : ℝ) ≤ 2 ^ ell := one_le_pow₀ (by norm_num)
      rw [hsplitA, hsplitB]
      nlinarith
    have hquot :
        ((2 : ℝ) ^ (a + 1) - 1) / (2 ^ (a + 1 - ell) - 1) ≤
          (2 ^ b - 1) / (2 ^ (b - ell) - 1) :=
      (div_le_div_iff₀ hdenA hdenB).2 harith
    have hAe :
        (grCard (a + 1) ell : ℝ) =
          ((2 : ℝ) ^ (a + 1) - 1) / (2 ^ (a + 1 - ell) - 1) * grCard a ell := by
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hdenA.ne').2 hA
    have hBe :
        (grCard b ell : ℝ) =
          ((2 : ℝ) ^ b - 1) / (2 ^ (b - ell) - 1) * grCard (b - 1) ell := by
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hdenB.ne').2 hB
    rw [hAe, hBe]
    have hnonneg : (0 : ℝ) ≤ grCard a ell * grCard (b - 1) ell := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hquot hnonneg]
  have houter : ∀ d s n : ℕ, ell ≤ s → s + 2 * d ≤ n →
      (grCard n ell : ℝ) * grCard s ell ≤
        grCard (n - d) ell * grCard (s + d) ell := by
    intro d
    induction d with
    | zero => intro s n _ _; simp
    | succ d ih =>
        intro s n hells hd
        have hn : 1 ≤ n := by omega
        have hstep :
            (grCard n ell : ℝ) * grCard s ell ≤
              grCard (n - 1) ell * grCard (s + 1) ell := by
          have hlocal := hratio (n - 1) (s + 1) (by omega) (by omega)
          simpa [Nat.sub_add_cancel hn, Nat.add_sub_cancel] using hlocal
        have hd' : s + 1 + 2 * d ≤ n - 1 := by omega
        have hih := ih (s + 1) (n - 1) (by omega) hd'
        have hsub : n - 1 - d = n - (d + 1) := by omega
        have hadd : s + 1 + d = s + (d + 1) := by omega
        rw [hsub, hadd] at hih
        exact hstep.trans hih
  have htn : t + ell ≤ n := by omega
  have hcodimN := grCard_le_pow_mul_grCard_sub ell t n htn
  have hcodim : (grCard n ell : ℝ) ≤
      2 ^ (t * (ell + 1)) * grCard (n - t) ell := by
    exact_mod_cast hcodimN
  have hbalanced := houter (a - s) s (n - t) hell (by omega)
  have hleft : n - t - (a - s) = b := by omega
  have hright : s + (a - s) = a := by omega
  rw [hleft, hright] at hbalanced
  calc
    (grCard n ell : ℝ) * grCard s ell
        ≤ (2 ^ (t * (ell + 1)) * grCard (n - t) ell) * grCard s ell :=
          mul_le_mul_of_nonneg_right hcodim (by positivity)
    _ = 2 ^ (t * (ell + 1)) *
          (grCard (n - t) ell * grCard s ell) := by ring
    _ ≤ 2 ^ (t * (ell + 1)) * (grCard b ell * grCard a ell) :=
          mul_le_mul_of_nonneg_left hbalanced (by positivity)
    _ = 2 ^ (t * (ell + 1)) * grCard a ell * grCard b ell := by ring

/-- **The transfer bound.**  Two distributions at statistical distance `SD` assign expectations
differing by at most `2M · SD` to any integrand bounded by `M`.

This is how the soundness analysis uses `statDist`: one computes against the uniform
distribution `𝓛` and pays for the error once. -/
theorem abs_wexp_sub_wexp_le {α : Type*} [Fintype α] (p q f : α → ℝ) {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    |wexp Finset.univ p f - wexp Finset.univ q f| ≤ 2 * M * statDist p q := by
  have hsub : wexp Finset.univ p f - wexp Finset.univ q f = ∑ x, (p x - q x) * f x := by
    rw [wexp, wexp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  calc |wexp Finset.univ p f - wexp Finset.univ q f|
      = |∑ x, (p x - q x) * f x| := by rw [hsub]
    _ ≤ ∑ x, |(p x - q x) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x - q x| * M := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = 2 * M * statDist p q := by
        rw [← Finset.sum_mul, statDist]
        ring

/-! ## Conditioning -/

open Classical in
/-- The distribution `p` conditioned on the event `S`.  When `p` gives `S` mass zero this returns
the zero function, which is the usual junk-value convention. -/
def condDist {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (S : Finset α) : α → ℝ :=
  fun x => if x ∈ S then p x / (∑ y ∈ S, p y) else 0

open Boolean
open Classical in
/-- Conditioning normalizes, as soon as the conditioning event has positive mass. -/
theorem sum_condDist {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (S : Finset α)
    (hS : ∑ y ∈ S, p y ≠ 0) : ∑ x, condDist p S x = 1 := by
  classical
  simp only [condDist]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hS]

/-- **Conditioning cannot create more total variation than its fiber carries.**  The mass that
`p` assigns to `S`, multiplied by the statistical distance between the two conditional laws, is
bounded by the unnormalized `L¹` discrepancy on `S`.  This includes the case where `q` assigns
zero mass to `S`, using `condDist`'s zero-function convention.

This is the conditional total variation step in the Markov proof of `card_smooth_ge`. -/
theorem sum_mul_statDist_condDist_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (S : Finset α)
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hpmass : 0 < ∑ x ∈ S, p x) :
    (∑ x ∈ S, p x) * statDist (condDist p S) (condDist q S)
      ≤ ∑ x ∈ S, |p x - q x| := by
  classical
  let a := ∑ x ∈ S, p x
  let b := ∑ x ∈ S, q x
  have ha : 0 < a := hpmass
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x hx => hq x hx
  have habs : |a - b| ≤ ∑ x ∈ S, |p x - q x| := by
    rw [show a - b = ∑ x ∈ S, (p x - q x) by
      simp only [a, b, Finset.sum_sub_distrib]]
    exact Finset.abs_sum_le_sum_abs _ _
  by_cases hb : b = 0
  · have hq0 : ∀ x ∈ S, q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hq).1 hb
    have hcondq : condDist q S = 0 := by
      funext x
      by_cases hx : x ∈ S <;> simp [condDist, hx, hq0]
    rw [statDist, hcondq]
    have hsum : ∑ x, |condDist p S x| = 1 := by
      rw [show (∑ x, |condDist p S x|) = ∑ x, condDist p S x by
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_of_nonneg]
        simp only [condDist]
        split
        · exact div_nonneg (hp x ‹x ∈ S›) ha.le
        · exact le_rfl]
      exact sum_condDist p S ha.ne'
    simp only [Pi.zero_apply, sub_zero, hsum]
    have hrhs : ∑ x ∈ S, |p x - q x| = a := by
      calc
        ∑ x ∈ S, |p x - q x| = ∑ x ∈ S, p x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hq0 x hx, sub_zero, abs_of_nonneg (hp x hx)]
        _ = a := rfl
    rw [hrhs]
    linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    have hpoint : ∀ x ∈ S,
        a * |p x / a - q x / b| ≤ |p x - q x| + q x * |1 - a / b| := by
      intro x hx
      calc
        a * |p x / a - q x / b| = |a * (p x / a - q x / b)| := by
          rw [abs_mul, abs_of_nonneg ha.le]
        _ = |(p x - q x) + q x * (1 - a / b)| := by
              congr 1
              field_simp
              ring
        _ ≤ |p x - q x| + |q x * (1 - a / b)| := abs_add_le _ _
        _ = |p x - q x| + q x * |1 - a / b| := by
              rw [abs_mul, abs_of_nonneg (hq x hx)]
    rw [statDist]
    have hsupport : ∑ x, |condDist p S x - condDist q S x|
        = ∑ x ∈ S, |p x / a - q x / b| := by
      calc
        ∑ x, |condDist p S x - condDist q S x|
            = ∑ x, if x ∈ S then |p x / a - q x / b| else 0 := by
                apply Finset.sum_congr rfl
                intro x _
                by_cases hx : x ∈ S <;> simp [condDist, hx, a, b]
        _ = ∑ x ∈ S, |p x / a - q x / b| := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsupport]
    have hsum := Finset.sum_le_sum fun x (hx : x ∈ S) => hpoint x hx
    rw [← Finset.mul_sum] at hsum
    have hright : ∑ x ∈ S, (|p x - q x| + q x * |1 - a / b|)
        = (∑ x ∈ S, |p x - q x|) + b * |1 - a / b| := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hright] at hsum
    have hbabs : b * |1 - a / b| = |a - b| := by
      calc
        b * |1 - a / b| = |b * (1 - a / b)| := by
          rw [abs_mul, abs_of_nonneg hbpos.le]
        _ = |b - a| := by
          congr 1
          field_simp
        _ = |a - b| := abs_sub_comm _ _
    rw [hbabs] at hsum
    dsimp [a] at ha ⊢
    nlinarith

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## The two covering distributions -/

open Boolean Grassmann
open Classical in
/-- The uniform distribution on `Gr(X_V, m)`, as a weighting of all of `Gr(X, m)`. -/
def uniformCoordDist (m : ℕ) (V : Finset ι) : GrVertex m (Space ι) → ℝ :=
  fun L => if L ∈ zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace V)
    then ((zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ)⁻¹ else 0

open Boolean Grassmann
omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem uniformCoordDist_nonneg (m : ℕ) (V : Finset ι) (L : GrVertex m (Space ι)) :
    0 ≤ uniformCoordDist m V L := by
  simp only [uniformCoordDist]
  split
  · positivity
  · exact le_rfl

open Boolean
omit [DecidableEq ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem sum_uniformCoordDist {m : ℕ} {V : Finset ι}
    (h : (zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace V)).Nonempty) :
    ∑ L, uniformCoordDist m V L = 1 := by
  classical
  have hcard : ((zoom m (⊥ : Submodule F2 (Space ι)) (coordSpace V)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h)
  simp only [uniformCoordDist]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

open Grassmann Boolean
open Classical in
/-- **`𝓛`.**  The uniform distribution on `Gr(X_U, ℓ)`. -/
def uniformVarDist (inst : ThreeLin ι E) (m : ℕ) (U : Finset E) : GrVertex m (Space ι) → ℝ :=
  fun L => if L ∈ zoom m (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
    then ((zoom m (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card : ℝ)⁻¹ else 0

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `𝓛` is the special case of `uniformCoordDist` at the variable set of `U`. -/
theorem uniformVarDist_eq (m : ℕ) (U : Finset E) :
    uniformVarDist inst m U = uniformCoordDist m (U.biUnion inst.vars) := by
  funext L
  simp only [uniformVarDist, uniformCoordDist, inst.varSpace_eq_coordSpace U]

open Grassmann Boolean
open Classical in
/-- **`𝓛'`.**  Draw the variable set `V` by the `β`-biased restriction step of the edge
distribution (`restrictionWeight`), then a uniform `ℓ`-dimensional subspace of `X_V`.  As a
weighting this is the `β`-mixture of the `uniformCoordDist`s. -/
def coveringDist (inst : ThreeLin ι E) (β : ℝ) (m : ℕ) (U : Finset E) :
    GrVertex m (Space ι) → ℝ :=
  fun L => wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
    uniformCoordDist m (restrictVars inst U (toRestriction U p)) L

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem coveringDist_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (m : ℕ) (U : Finset E)
    (L : GrVertex m (Space ι)) : 0 ≤ coveringDist inst β m U L :=
  (isProbWeight_restrictionWeight h0 h1 U).wexp_nonneg fun _ _ =>
    uniformCoordDist_nonneg _ _ L

variable [Fintype E]

omit [Fintype (Space ι)] in
/-- **`𝓛'` is a probability distribution.**  Two things have to happen: each component
`uniformCoordDist m V` must be normalized, which needs `Gr(X_V, m)` nonempty, i.e. `m ≤ |V|`; and
the components that are *not* normalized — the invalid restrictions, for which `V` can be too
small — must carry weight zero, which they do. -/
theorem sum_coveringDist {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {m k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hm : m ≤ k) :
    ∑ L, coveringDist inst β m U L = 1 := by
  classical
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hswap : ∑ L, coveringDist inst β m U L
      = wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
          ∑ L, uniformCoordDist m (restrictVars inst U (toRestriction U p)) L := by
    simp only [coveringDist, wexp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, wexp_congr_of_ne_zero _ _ _ (fun _ => (1 : ℝ)) ?_]
  · exact (isProbWeight_restrictionWeight h0 h1 U).wexp_const 1
  · intro p _ hw
    have hvalid : inst.ValidRestriction U (toRestriction U p) :=
      validRestriction_of_restrictionWeight_ne_zero hw
    refine sum_uniformCoordDist (zoom_coordSpace_nonempty (m := m) ?_)
    have := le_card_restrictVars hlegit hvalid
    omega

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] [Fintype E] in
/-- **Product moment for the number of singled-out equations.**  Under the restriction weight,
each equation is singled out with total mass `β`, independently of the other equations.  Hence
the probability-generating function of their count is `(1 + β (z - 1))^|U|`. -/
theorem sum_restrictionWeight_pow_nonNone (β z : ℝ) (U : Finset E) :
    ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
        z ^ ((U.filter fun e => toRestriction U p e ≠ none).card) =
      (1 + β * (z - 1)) ^ U.card := by
  classical
  have hlocal : ∀ e : E,
      ∑ o : Option ι, stepWeight inst β e o * (if o ≠ none then z else 1) =
        1 + β * (z - 1) := by
    intro e
    have hpick : ∑ i : ι, stepWeight inst β e (some i) = β := by
      have hs := sum_stepWeight inst β e
      rw [Fintype.sum_option, stepWeight_none] at hs
      linarith
    rw [Fintype.sum_option]
    have hsome : ∑ i : ι, stepWeight inst β e (some i) *
        (if some i ≠ none then z else 1) = β * z := by
      simp only [Option.some_ne_none, ne_eq, not_false_eq_true, ite_true]
      rw [← Finset.sum_mul, hpick]
    rw [hsome]
    simp only [stepWeight_none, ne_eq, not_true_eq_false, ite_false, mul_one]
    ring
  have key := Finset.prod_sum
    (s := U) (t := fun _ : E => (Finset.univ : Finset (Option ι)))
    (f := fun (e : E) (o : Option ι) =>
      stepWeight inst β e o * (if o ≠ none then z else 1))
  have hL :
      (∏ e ∈ U, ∑ o : Option ι,
        stepWeight inst β e o * (if o ≠ none then z else 1)) =
        (1 + β * (z - 1)) ^ U.card := by
    rw [Finset.prod_congr rfl fun e _ => hlocal e, Finset.prod_const]
  have hR : ∀ p : ∀ e ∈ U, Option ι,
      (∏ x ∈ U.attach,
        stepWeight inst β x.1 (p x.1 x.2) *
          (if p x.1 x.2 ≠ none then z else 1)) =
        restrictionWeight inst β U p *
          z ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
    intro p
    rw [Finset.prod_mul_distrib]
    congr 1
    calc
      (∏ x ∈ U.attach, if p x.1 x.2 ≠ none then z else 1) =
          ∏ x ∈ U.attach, if toRestriction U p x.1 ≠ none then z else 1 := by
            apply Finset.prod_congr rfl
            intro x _
            rw [toRestriction_mem x.2]
      _ = ∏ e ∈ U, if toRestriction U p e ≠ none then z else 1 :=
        Finset.prod_attach U (fun e => if toRestriction U p e ≠ none then z else 1)
      _ = z ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
        rw [← Finset.prod_filter]
        simp
  rw [← hL, key]
  exact Finset.sum_congr rfl fun p _ => (hR p).symm

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] [Fintype E] in
/-- **Product moment for a pair of restrictions.**  Two independent restrictions both single
out a variable at a fixed equation with mass `β²`.  Consequently the number of coordinates at
which both do so has generating function `(1 + β² (z - 1))^|U|`. -/
theorem sum_pair_restrictionWeight_pow_both_nonNone (β z : ℝ) (U : Finset E) :
    ∑ p ∈ restrictionFinset inst U, ∑ q ∈ restrictionFinset inst U,
      restrictionWeight inst β U p * restrictionWeight inst β U q *
        z ^ ((U.filter fun e =>
          toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) =
      (1 + β ^ 2 * (z - 1)) ^ U.card := by
  classical
  let y := 1 + β * (z - 1)
  have hlocal : ∀ e : E, ∀ o : Option ι,
      ∑ v : Option ι, stepWeight inst β e v *
          (if o ≠ none ∧ v ≠ none then z else 1) =
        if o ≠ none then y else 1 := by
    intro e o
    by_cases ho : o = none
    · subst o
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, mul_one]
      exact sum_stepWeight inst β e
    · have hpick : ∑ i : ι, stepWeight inst β e (some i) = β := by
        have hs := sum_stepWeight inst β e
        rw [Fintype.sum_option, stepWeight_none] at hs
        linarith
      rw [Fintype.sum_option]
      have hsome : ∑ i : ι, stepWeight inst β e (some i) *
          (if o ≠ none ∧ some i ≠ none then z else 1) = β * z := by
        simp only [ho, ne_eq, not_false_eq_true, Option.some_ne_none, and_self, ite_true]
        rw [← Finset.sum_mul, hpick]
      rw [hsome]
      simp only [stepWeight_none, ne_eq, not_true_eq_false, and_false, ite_false, mul_one,
        ite_eq_left ho]
      dsimp [y]
      ring
  have hinner : ∀ p : ∀ e ∈ U, Option ι,
      ∑ q ∈ restrictionFinset inst U, restrictionWeight inst β U q *
          z ^ ((U.filter fun e =>
            toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) =
        y ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
    intro p
    have key := Finset.prod_sum
      (s := U) (t := fun _ : E => (Finset.univ : Finset (Option ι)))
      (f := fun (e : E) (o : Option ι) =>
        stepWeight inst β e o *
          (if toRestriction U p e ≠ none ∧ o ≠ none then z else 1))
    have hL :
        (∏ e ∈ U, ∑ o : Option ι,
          stepWeight inst β e o *
            (if toRestriction U p e ≠ none ∧ o ≠ none then z else 1)) =
          y ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
      calc
        (∏ e ∈ U, ∑ o : Option ι,
            stepWeight inst β e o *
              (if toRestriction U p e ≠ none ∧ o ≠ none then z else 1)) =
            ∏ e ∈ U, if toRestriction U p e ≠ none then y else 1 := by
              apply Finset.prod_congr rfl
              intro e _
              rw [hlocal e (toRestriction U p e)]
        _ = y ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
              rw [← Finset.prod_filter]
              simp
    have hR : ∀ q : ∀ e ∈ U, Option ι,
        (∏ x ∈ U.attach,
          stepWeight inst β x.1 (q x.1 x.2) *
            (if toRestriction U p x.1 ≠ none ∧ q x.1 x.2 ≠ none then z else 1)) =
          restrictionWeight inst β U q *
            z ^ ((U.filter fun e =>
              toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) := by
      intro q
      rw [Finset.prod_mul_distrib]
      congr 1
      calc
        (∏ x ∈ U.attach,
            if toRestriction U p x.1 ≠ none ∧ q x.1 x.2 ≠ none then z else 1) =
            ∏ x ∈ U.attach,
              if toRestriction U p x.1 ≠ none ∧ toRestriction U q x.1 ≠ none
                then z else 1 := by
                  apply Finset.prod_congr rfl
                  intro x _
                  have hq : toRestriction U q x.1 = q x.1 x.2 := toRestriction_mem x.2
                  rw [hq]
        _ = ∏ e ∈ U,
              if toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none
                then z else 1 :=
          Finset.prod_attach U (fun e =>
            if toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none then z else 1)
        _ = z ^ ((U.filter fun e =>
            toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) := by
              rw [← Finset.prod_filter]
              simp
    rw [← hL, key]
    exact Finset.sum_congr rfl fun q _ => (hR q).symm
  calc
    ∑ p ∈ restrictionFinset inst U, ∑ q ∈ restrictionFinset inst U,
        restrictionWeight inst β U p * restrictionWeight inst β U q *
          z ^ ((U.filter fun e =>
            toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) =
      ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p *
        y ^ ((U.filter fun e => toRestriction U p e ≠ none).card) := by
          apply Finset.sum_congr rfl
          intro p _
          calc
            ∑ q ∈ restrictionFinset inst U,
                restrictionWeight inst β U p * restrictionWeight inst β U q *
                  z ^ ((U.filter fun e =>
                    toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) =
              restrictionWeight inst β U p *
                ∑ q ∈ restrictionFinset inst U, restrictionWeight inst β U q *
                  z ^ ((U.filter fun e =>
                    toRestriction U p e ≠ none ∧ toRestriction U q e ≠ none).card) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro q _
                      ring
            _ = _ := by rw [hinner p]
    _ = (1 + β * (y - 1)) ^ U.card :=
      sum_restrictionWeight_pow_nonNone (inst := inst) β y U
    _ = (1 + β ^ 2 * (z - 1)) ^ U.card := by
          congr 1
          dsimp [y]
          ring

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
    [Fintype E] in
/-- **Two restrictions can jointly drop at most two variables per jointly singled-out
equation.**  If either restriction keeps an equation whole, its three variables occur in the
union.  If both single out variables, at least one of the equation's three variables still
occurs, so at most two are missing.  Summing this local statement over `U` gives the bound. -/
theorem card_missing_union_restrictVars_le {U : Finset E} {c d : Restriction ι E}
    (hc : inst.ValidRestriction U c) (hd : inst.ValidRestriction U d) :
    ((U.biUnion inst.vars) \ (restrictVars inst U c ∪ restrictVars inst U d)).card ≤
      2 * (U.filter fun e => c e ≠ none ∧ d e ≠ none).card := by
  classical
  let M := fun e : E => inst.vars e \ (keptVars inst c e ∪ keptVars inst d e)
  have hsubset :
      (U.biUnion inst.vars) \ (restrictVars inst U c ∪ restrictVars inst U d) ⊆
        U.biUnion M := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union] at hi
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.1 hi.1
    refine Finset.mem_biUnion.2 ⟨e, he, ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨hie, ?_⟩
    rintro (hic | hid)
    · exact hi.2 (Or.inl (mem_restrictVars.2 ⟨e, he, hic⟩))
    · exact hi.2 (Or.inr (mem_restrictVars.2 ⟨e, he, hid⟩))
  have hlocal : ∀ e ∈ U,
      (M e).card ≤ if c e ≠ none ∧ d e ≠ none then 2 else 0 := by
    intro e he
    rcases hce : c e with _ | i
    · simp [M, keptVars_none hce]
    · rcases hde : d e with _ | j
      · simp [M, keptVars_none hde]
      · have hi : i ∈ inst.vars e := hc e he i hce
        have hj : j ∈ inst.vars e := hd e he j hde
        have hsub : ({i} ∪ {j} : Finset ι) ⊆ inst.vars e := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hi
          · exact hj
        have hpos : 1 ≤ ({i} ∪ {j} : Finset ι).card :=
          Finset.card_pos.2 (by simp)
        rw [ite_eq_left (by simp)]
        dsimp [M]
        rw [keptVars_some hce, keptVars_some hde,
          Finset.card_sdiff_of_subset hsub, inst.card_vars e]
        omega
  calc
    ((U.biUnion inst.vars) \ (restrictVars inst U c ∪ restrictVars inst U d)).card ≤
        (U.biUnion M).card := Finset.card_le_card hsubset
    _ ≤ ∑ e ∈ U, (M e).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ U, if c e ≠ none ∧ d e ≠ none then 2 else 0 :=
      Finset.sum_le_sum hlocal
    _ = 2 * (U.filter fun e => c e ≠ none ∧ d e ≠ none).card := by
      rw [← Finset.sum_filter]
      simp
      ring

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **Average conditional statistical distance.**  Expose a uniform `q`-space inside a sampled
`ell`-space.  Averaged over the uniform `q`-space marginal, conditioning the uniform and covering
laws increases their statistical distance by at most a factor of two.

This is the finite disintegration step between the normal covering bound
`statDist_coveringDist_le` and the Markov inequality in `card_smooth_ge`. -/
theorem avgOn_conditional_statDist_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {k q : ℕ} {U : Finset E} (hU : U ∈ legitTuples inst k) (hq : q ≤ ell)
    (hellk : ell ≤ k) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)) (fun Q =>
      statDist
        (condDist (uniformVarDist inst ell U)
          (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
        (condDist (coveringDist inst β ell U)
          (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U))))
      ≤ 2 * statDist (uniformVarDist inst ell U) (coveringDist inst β ell U) := by
  classical
  let W := inst.varSpace U
  let Qs := zoom q (⊥ : Submodule F2 (Space ι)) W
  let Ls := zoom ell (⊥ : Submodule F2 (Space ι)) W
  let p := uniformVarDist inst ell U
  let r := coveringDist inst β ell U
  let g : ℝ := grCard ell q
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim : ell ≤ Module.finrank F2 W := by
    dsimp [W]
    rw [finrank_varSpace hlegit, hcard]
    omega
  have hqdim : q ≤ Module.finrank F2 W := hq.trans hdim
  have hQsne : Qs.Nonempty := zoom_nonempty bot_le (by simp) hqdim
  have hLsne : Ls.Nonempty := zoom_nonempty bot_le (by simp) hdim
  have hApos : (0 : ℝ) < Qs.card := by exact_mod_cast Finset.card_pos.2 hQsne
  have hCpos : (0 : ℝ) < Ls.card := by exact_mod_cast Finset.card_pos.2 hLsne
  have hqfin : q ≤ Module.finrank F2 (Fin ell → F2) := by simpa using hq
  let : Nonempty (GrVertex q (Fin ell → F2)) := grVertex_nonempty hqfin
  have hgpos : 0 < g := by
    dsimp [g, grCard]
    exact_mod_cast Nat.card_pos
  have hp_nonneg : ∀ L, 0 ≤ p L := by
    intro L
    dsimp [p]
    rw [uniformVarDist_eq]
    exact uniformCoordDist_nonneg _ _ L
  have hr_nonneg : ∀ L, 0 ≤ r L := coveringDist_nonneg h0 h1 ell U
  have hlocal : ∀ Q ∈ Qs,
      g / (Qs.card : ℝ) *
          statDist
            (condDist p (zoom ell (Q : Submodule F2 (Space ι)) W))
            (condDist r (zoom ell (Q : Submodule F2 (Space ι)) W))
        ≤ ∑ L ∈ zoom ell (Q : Submodule F2 (Space ι)) W, |p L - r L| := by
    intro Q hQ
    let S := zoom ell (Q : Submodule F2 (Space ι)) W
    have hQW : (Q : Submodule F2 (Space ι)) ≤ W := (mem_zoom.1 hQ).2
    have hQrank : Module.finrank F2 (Q : Submodule F2 (Space ι)) ≤ ell := by
      rw [Q.2]
      exact hq
    have hSne : S.Nonempty := zoom_nonempty hQW hQrank hdim
    have hmass_raw : ∑ L ∈ S, p L = (S.card : ℝ) * (Ls.card : ℝ)⁻¹ := by
      calc
        ∑ L ∈ S, p L = ∑ _L ∈ S, (Ls.card : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro L hL
          dsimp [p]
          rw [uniformVarDist]
          have hmem : L ∈ zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U) :=
            mem_zoom.2 ⟨bot_le, by simpa [W] using (mem_zoom.1 hL).2⟩
          rw [ite_eq_left hmem]
        _ = (S.card : ℝ) * (Ls.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hinc := card_zoom_bot_mul_card_zoom hQW Q.2 hq
    have hmass : ∑ L ∈ S, p L = g / (Qs.card : ℝ) := by
      rw [hmass_raw]
      have hinc' : (Qs.card : ℝ) * (S.card : ℝ) = g * (Ls.card : ℝ) := hinc
      rw [eq_div_iff hApos.ne']
      field_simp
      linarith [hinc']
    have hmasspos : 0 < ∑ L ∈ S, p L := by
      rw [hmass]
      positivity
    rw [← hmass]
    exact sum_mul_statDist_condDist_le p r S
      (fun L _ => hp_nonneg L) (fun L _ => hr_nonneg L) hmasspos
  have hsum := Finset.sum_le_sum fun Q (hQ : Q ∈ Qs) => hlocal Q hQ
  rw [← Finset.mul_sum] at hsum
  have hflag := sum_zoom_flag W q ell (fun L => |p L - r L|)
  rw [hflag] at hsum
  have hmain : (∑ Q ∈ Qs,
        statDist
          (condDist p (zoom ell (Q : Submodule F2 (Space ι)) W))
          (condDist r (zoom ell (Q : Submodule F2 (Space ι)) W))) / (Qs.card : ℝ)
      ≤ ∑ L ∈ Ls, |p L - r L| := by
    apply (mul_le_mul_iff_of_pos_left hgpos).mp
    calc
      g * ((∑ Q ∈ Qs,
          statDist
            (condDist p (zoom ell (Q : Submodule F2 (Space ι)) W))
            (condDist r (zoom ell (Q : Submodule F2 (Space ι)) W))) / (Qs.card : ℝ))
          = g / (Qs.card : ℝ) * ∑ Q ∈ Qs,
              statDist
                (condDist p (zoom ell (Q : Submodule F2 (Space ι)) W))
                (condDist r (zoom ell (Q : Submodule F2 (Space ι)) W)) := by ring
      _ ≤ g * ∑ L ∈ Ls, |p L - r L| := hsum
  have hp_out : ∀ L ∉ Ls, p L = 0 := by
    intro L hL
    dsimp [p]
    rw [uniformVarDist]
    exact ite_eq_right (by simpa [Ls, W] using hL)
  have hr_out : ∀ L ∉ Ls, r L = 0 := by
    intro L hL
    dsimp [r]
    rw [coveringDist, wexp, Finset.sum_eq_zero]
    intro c _
    by_cases hc : restrictionWeight inst β U c = 0
    · simp [hc]
    · have hvalid := validRestriction_of_restrictionWeight_ne_zero hc
      have hcoord : coordSpace (restrictVars inst U (toRestriction U c)) ≤ W := by
        simpa [W] using coordSpace_restrictVars_le hvalid
      have hnot : L ∉ zoom ell (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrictVars inst U (toRestriction U c))) := by
        intro hmem
        exact hL (by
          dsimp [Ls]
          exact mem_zoom.2 ⟨bot_le, (mem_zoom.1 hmem).2.trans hcoord⟩)
      rw [uniformCoordDist, ite_eq_right hnot, mul_zero]
  have hsupport : ∑ L ∈ Ls, |p L - r L| = ∑ L, |p L - r L| := by
    exact Finset.sum_subset (Finset.subset_univ Ls) fun L _ hL => by
      rw [hp_out L hL, hr_out L hL, sub_self, abs_zero]
  rw [hsupport] at hmain
  change Probability.avgOn Qs (fun Q =>
      statDist
        (condDist p (zoom ell (Q : Submodule F2 (Space ι)) W))
        (condDist r (zoom ell (Q : Submodule F2 (Space ι)) W)))
      ≤ 2 * statDist p r
  unfold Probability.avgOn
  rw [dite_eq_right (by exact_mod_cast hApos.ne')]
  rw [statDist]
  nlinarith

/-! ## The covering bounds

Both are quoted by the paper from Khot–Minzer–Safra.  The first is proved below by an exact second
moment that keeps the restriction-dependent Grassmannian normalization; the second follows from
the first by the paper's Markov argument. -/

omit [Fintype (Space ι)] in
/-- **Normal covering lemma (DKKMS Section 4.4).**  Under `2^ℓ β ≤ 1/8`, `1 ≤ ℓ ≤ k` and
`0 ≤ β`, the two covering distributions `uniformVarDist` and `coveringDist` are
`β √k 2^{ℓ+4}`-close in statistical distance.

This is Khot–Minzer–Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs*, Lemma 4.6
(proved in their Section 8), quoted by DKKMS and not reproved there.

The KMS proof replaces a uniform `ell`-space by an ordered independent generating tuple, drops
the independence conditioning, factors the resulting tuple distribution over the `k` equations,
and invokes the one-block Hellinger calculation of Khot–Safra, Lemma 3.1.  Transcribing it would
require justifying the conditioning step: in `coveringDist` the restriction is sampled first and
the tuple is then conditioned to be independent inside its restriction space, whose dimension
depends on that restriction.  The proof here works with subspaces instead.  It expands the
subspace likelihood-ratio second moment exactly, uses Gaussian-binomial log-concavity
(`grCard_mul_grCard_le_pow_mul`) to charge only variables missing from the union of two
restrictions, and factors the resulting product moment over the equations. -/
theorem statDist_coveringDist_le {β : ℝ} (h0 : 0 ≤ β) {k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8) :
    statDist (uniformVarDist inst ell U) (coveringDist inst β ell U)
      ≤ β * Real.sqrt k * 2 ^ (ell + 4) := by
  classical
  let S := zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
  let p := uniformVarDist inst ell U
  let r := coveringDist inst β ell U
  have hoff : ∀ L, L ∉ S → p L = r L := by
    intro L hL
    have hp : p L = 0 := by
      dsimp [p]
      rw [uniformVarDist]
      exact ite_eq_right (by simpa [S] using hL)
    have hr : r L = 0 := by
      dsimp [r]
      rw [coveringDist, wexp, Finset.sum_eq_zero]
      intro c _
      by_cases hc : restrictionWeight inst β U c = 0
      · simp [hc]
      · have hvalid := validRestriction_of_restrictionWeight_ne_zero hc
        have hcoord : coordSpace (restrictVars inst U (toRestriction U c)) ≤ inst.varSpace U :=
          coordSpace_restrictVars_le hvalid
        have hnot : L ∉ zoom ell (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrictVars inst U (toRestriction U c))) := by
          intro hmem
          exact hL (by
            dsimp [S]
            exact mem_zoom.2 ⟨bot_le, (mem_zoom.1 hmem).2.trans hcoord⟩)
        rw [uniformCoordDist, ite_eq_right hnot, mul_zero]
    rw [hp, hr]
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim : ell ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [finrank_varSpace hlegit, hcard]
    omega
  have hSne : S.Nonempty := by
    dsimp [S]
    exact zoom_nonempty bot_le (by simp) hdim
  have hp_on : ∀ L ∈ S, p L = (S.card : ℝ)⁻¹ := by
    intro L hL
    dsimp [p]
    rw [uniformVarDist, ite_eq_left (by simpa [S] using hL)]
  have hβ1 : β ≤ 1 := by
    have hpow : (1 : ℝ) ≤ 2 ^ ell := one_le_pow₀ (by norm_num)
    nlinarith
  have hr_out : ∀ L ∉ S, r L = 0 := by
    intro L hL
    rw [← hoff L hL]
    dsimp [p]
    rw [uniformVarDist, ite_eq_right (by simpa [S] using hL)]
  have hsumr : ∑ L ∈ S, r L = 1 := by
    calc
      ∑ L ∈ S, r L = ∑ L, r L :=
        Finset.sum_subset (Finset.subset_univ S) fun L _ hL => hr_out L hL
      _ = 1 := sum_coveringDist h0 hβ1 hU hellk
  let C := restrictionFinset inst U
  let w := restrictionWeight inst β U
  let u := fun c : (∀ e ∈ U, Option ι) =>
    uniformCoordDist ell (restrictVars inst U (toRestriction U c))
  let Z := fun c : (∀ e ∈ U, Option ι) =>
    zoom ell (⊥ : Submodule F2 (Space ι))
      (coordSpace (restrictVars inst U (toRestriction U c)))
  let V := fun c : (∀ e ∈ U, Option ι) =>
    restrictVars inst U (toRestriction U c)
  let W := fun c : (∀ e ∈ U, Option ι) =>
    coordSpace (V c)
  have hr_expand : ∀ L, r L = ∑ c ∈ C, w c * u c L := by
    intro L
    rfl
  have hsecond :
      ∑ L ∈ S, (r L) ^ 2 =
        ∑ c ∈ C, ∑ d ∈ C, w c * w d * ∑ L ∈ S, u c L * u d L := by
    simp_rw [hr_expand, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    calc
      ∑ L ∈ S, w c * u c L * (w d * u d L) =
          ∑ L ∈ S, (w c * w d) * (u c L * u d L) := by
            apply Finset.sum_congr rfl
            intro L _
            ring
      _ = w c * w d * ∑ L ∈ S, u c L * u d L := by
            rw [Finset.mul_sum]
  have hZsub : ∀ {c}, w c ≠ 0 → Z c ⊆ S := by
    intro c hc L hL
    have hvalid : inst.ValidRestriction U (toRestriction U c) :=
      validRestriction_of_restrictionWeight_ne_zero hc
    have hcoord : coordSpace (restrictVars inst U (toRestriction U c)) ≤ inst.varSpace U :=
      coordSpace_restrictVars_le hvalid
    dsimp [Z] at hL
    dsimp [S]
    exact mem_zoom.2 ⟨bot_le, (mem_zoom.1 hL).2.trans hcoord⟩
  have hinner : ∀ {c d}, w c ≠ 0 → w d ≠ 0 →
      ∑ L ∈ S, u c L * u d L =
        (((Z c ∩ Z d).card : ℝ) * ((Z c).card : ℝ)⁻¹ * ((Z d).card : ℝ)⁻¹) := by
    intro c d hc hd
    change ∑ L ∈ S,
        (if L ∈ Z c then ((Z c).card : ℝ)⁻¹ else 0) *
          (if L ∈ Z d then ((Z d).card : ℝ)⁻¹ else 0) = _
    calc
      ∑ L ∈ S,
          (if L ∈ Z c then ((Z c).card : ℝ)⁻¹ else 0) *
            (if L ∈ Z d then ((Z d).card : ℝ)⁻¹ else 0) =
          ∑ L ∈ Z c ∩ Z d,
            (if L ∈ Z c then ((Z c).card : ℝ)⁻¹ else 0) *
              (if L ∈ Z d then ((Z d).card : ℝ)⁻¹ else 0) := by
            symm
            apply Finset.sum_subset
              (show Z c ∩ Z d ⊆ S from fun L hL => hZsub hc (Finset.mem_inter.1 hL).1)
            intro L _ hL
            by_cases hLc : L ∈ Z c
            · have hLd : L ∉ Z d := fun hLd => hL (Finset.mem_inter.2 ⟨hLc, hLd⟩)
              rw [ite_eq_left hLc, ite_eq_right hLd, mul_zero]
            · rw [ite_eq_right hLc, zero_mul]
      _ = ∑ _L ∈ Z c ∩ Z d, ((Z c).card : ℝ)⁻¹ * ((Z d).card : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl
            intro L hL
            rw [ite_eq_left (Finset.mem_inter.1 hL).1, ite_eq_left (Finset.mem_inter.1 hL).2]
      _ = ((Z c ∩ Z d).card : ℝ) * ((Z c).card : ℝ)⁻¹ * ((Z d).card : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have hsecond_card :
      ∑ c ∈ C, ∑ d ∈ C, w c * w d * ∑ L ∈ S, u c L * u d L =
        ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          (((Z c ∩ Z d).card : ℝ) * ((Z c).card : ℝ)⁻¹ * ((Z d).card : ℝ)⁻¹) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : w c = 0
    · simp [hc]
    · apply Finset.sum_congr rfl
      intro d _
      by_cases hd : w d = 0
      · simp [hd]
      · rw [hinner hc hd]
  have hZcard : ∀ c, (Z c).card = grCard (Module.finrank F2 (W c)) ell := by
    intro c
    dsimp [Z, W]
    exact card_zoom_bot _ _
  have hZinter : ∀ c d, Z c ∩ Z d =
      zoom ell (⊥ : Submodule F2 (Space ι)) (W c ⊓ W d) := by
    intro c d
    change
      zoom ell (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrictVars inst U (toRestriction U c))) ∩
        zoom ell (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrictVars inst U (toRestriction U d))) =
      zoom ell (⊥ : Submodule F2 (Space ι))
        (coordSpace (restrictVars inst U (toRestriction U c)) ⊓
          coordSpace (restrictVars inst U (toRestriction U d)))
    ext L
    rw [Finset.mem_inter, mem_zoom, mem_zoom, mem_zoom]
    constructor
    · intro hL
      exact ⟨bot_le, le_inf hL.1.2 hL.2.2⟩
    · intro hL
      exact ⟨⟨bot_le, hL.2.trans inf_le_left⟩, ⟨bot_le, hL.2.trans inf_le_right⟩⟩
  have hZintercard : ∀ c d,
      (Z c ∩ Z d).card = grCard (Module.finrank F2 ↥(W c ⊓ W d)) ell := by
    intro c d
    rw [hZinter]
    exact card_zoom_bot _ _
  have hsecond_grCard :
      ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          (((Z c ∩ Z d).card : ℝ) * ((Z c).card : ℝ)⁻¹ * ((Z d).card : ℝ)⁻¹) =
        ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((grCard (Module.finrank F2 ↥(W c ⊓ W d)) ell : ℝ) *
            (grCard (Module.finrank F2 (W c)) ell : ℝ)⁻¹ *
            (grCard (Module.finrank F2 (W d)) ell : ℝ)⁻¹) := by
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [hZintercard, hZcard, hZcard]
  have hWinf : ∀ c d, W c ⊓ W d = coordSpace (V c ∩ V d) := by
    intro c d
    dsimp [W]
    ext x
    rw [Submodule.mem_inf, mem_coordSpace, mem_coordSpace, mem_coordSpace]
    constructor
    · intro hx i hi
      by_cases hiV : i ∈ V c
      · exact hx.2 i (fun hid => hi (Finset.mem_inter.2 ⟨hiV, hid⟩))
      · exact hx.1 i hiV
    · intro hx
      constructor
      · intro i hi
        exact hx i (fun hmem => hi (Finset.mem_inter.1 hmem).1)
      · intro i hi
        exact hx i (fun hmem => hi (Finset.mem_inter.1 hmem).2)
  have hWcard : ∀ c, Module.finrank F2 (W c) = (V c).card := by
    intro c
    dsimp [W]
    exact finrank_coordSpace _
  have hWinfcard : ∀ c d, Module.finrank F2 ↥(W c ⊓ W d) = (V c ∩ V d).card := by
    intro c d
    rw [hWinf]
    exact finrank_coordSpace _
  have hsecond_vars :
      ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((grCard (Module.finrank F2 ↥(W c ⊓ W d)) ell : ℝ) *
            (grCard (Module.finrank F2 (W c)) ell : ℝ)⁻¹ *
            (grCard (Module.finrank F2 (W d)) ell : ℝ)⁻¹) =
        ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((grCard (V c ∩ V d).card ell : ℝ) *
            (grCard (V c).card ell : ℝ)⁻¹ *
            (grCard (V d).card ell : ℝ)⁻¹) := by
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [hWinfcard, hWcard, hWcard]
  let A := U.biUnion inst.vars
  let B := fun c d : (∀ e ∈ U, Option ι) =>
    U.filter fun e => toRestriction U c e ≠ none ∧ toRestriction U d e ≠ none
  let T := fun c d : (∀ e ∈ U, Option ι) => A \ (V c ∪ V d)
  have hAcard : A.card = 3 * k := by
    dsimp [A]
    rw [card_biUnion_vars hlegit, hcard]
  have hScard : S.card = grCard A.card ell := by
    calc
      S.card = grCard (Module.finrank F2 (inst.varSpace U)) ell := by
        dsimp [S]
        exact card_zoom_bot _ _
      _ = grCard A.card ell := by
        rw [finrank_varSpace hlegit, ← card_biUnion_vars hlegit]
  have hpair : ∀ {c d}, w c ≠ 0 → w d ≠ 0 →
      (S.card : ℝ) *
          ((grCard (V c ∩ V d).card ell : ℝ) *
            (grCard (V c).card ell : ℝ)⁻¹ *
            (grCard (V d).card ell : ℝ)⁻¹) ≤
        (2 : ℝ) ^ (2 * (ell + 1) * (B c d).card) := by
    intro c d hc hd
    have hvalidc : inst.ValidRestriction U (toRestriction U c) :=
      validRestriction_of_restrictionWeight_ne_zero hc
    have hvalidd : inst.ValidRestriction U (toRestriction U d) :=
      validRestriction_of_restrictionWeight_ne_zero hd
    have hVc : V c ⊆ A := by
      dsimp [V, A]
      exact restrictVars_subset hvalidc
    have hVd : V d ⊆ A := by
      dsimp [V, A]
      exact restrictVars_subset hvalidd
    have hTcard : A.card + (V c ∩ V d).card =
        (V c).card + (V d).card + (T c d).card := by
      have hunion : V c ∪ V d ⊆ A := Finset.union_subset hVc hVd
      have hdiff := Finset.card_sdiff_add_card_eq_card hunion
      have hinter := Finset.card_inter_add_card_union (V c) (V d)
      dsimp [T]
      omega
    have hTle : (T c d).card ≤ 2 * (B c d).card := by
      simpa [T, B, A, V] using
        card_missing_union_restrictVars_le (inst := inst) hvalidc hvalidd
    by_cases hs : ell ≤ (V c ∩ V d).card
    · have hsa : (V c ∩ V d).card ≤ (V c).card :=
        Finset.card_le_card Finset.inter_subset_left
      have hsb : (V c ∩ V d).card ≤ (V d).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hGa : (0 : ℝ) < grCard (V c).card ell := by
        let : Nonempty (GrVertex ell (Fin (V c).card → F2)) :=
          grVertex_nonempty (by simpa using hsa.trans' hs)
        dsimp [grCard]
        exact_mod_cast Nat.card_pos
      have hGb : (0 : ℝ) < grCard (V d).card ell := by
        let : Nonempty (GrVertex ell (Fin (V d).card → F2)) :=
          grVertex_nonempty (by simpa using hsb.trans' hs)
        dsimp [grCard]
        exact_mod_cast Nat.card_pos
      have hfour :
          (grCard A.card ell : ℝ) * grCard (V c ∩ V d).card ell ≤
            2 ^ ((T c d).card * (ell + 1)) *
              grCard (V c).card ell * grCard (V d).card ell := by
        by_cases hab : (V c).card ≤ (V d).card
        · exact grCard_mul_grCard_le_pow_mul hs hsa hab hTcard
        · have hswap := grCard_mul_grCard_le_pow_mul hs hsb (le_of_not_ge hab)
            (by omega : A.card + (V c ∩ V d).card =
              (V d).card + (V c).card + (T c d).card)
          nlinarith
      have hratio :
          (grCard A.card ell : ℝ) *
              ((grCard (V c ∩ V d).card ell : ℝ) *
                (grCard (V c).card ell : ℝ)⁻¹ *
                (grCard (V d).card ell : ℝ)⁻¹) ≤
            2 ^ ((T c d).card * (ell + 1)) := by
        calc
          (grCard A.card ell : ℝ) *
              ((grCard (V c ∩ V d).card ell : ℝ) *
                (grCard (V c).card ell : ℝ)⁻¹ *
                (grCard (V d).card ell : ℝ)⁻¹) =
            ((grCard A.card ell : ℝ) * grCard (V c ∩ V d).card ell) /
              ((grCard (V c).card ell : ℝ) * grCard (V d).card ell) := by
                field_simp
          _ ≤ 2 ^ ((T c d).card * (ell + 1)) := by
            apply (div_le_iff₀ (mul_pos hGa hGb)).2
            nlinarith [hfour]
      rw [hScard]
      refine hratio.trans ?_
      apply pow_le_pow_right₀ (by norm_num)
      calc
        (T c d).card * (ell + 1) ≤ (2 * (B c d).card) * (ell + 1) :=
          Nat.mul_le_mul_right _ hTle
        _ = 2 * (ell + 1) * (B c d).card := by ring
    · have hzero : grCard (V c ∩ V d).card ell = 0 := by
        let : IsEmpty (GrVertex ell (Fin (V c ∩ V d).card → F2)) := ⟨fun L => by
          have hle := Submodule.finrank_le
            (L : Submodule F2 (Fin (V c ∩ V d).card → F2))
          rw [L.2, Module.finrank_fin_fun] at hle
          omega⟩
        rw [grCard]
        exact Nat.card_of_isEmpty
      simp [hzero]
  have hmoment :
      (S.card : ℝ) * ∑ L ∈ S, (p L - r L) ^ 2 =
        (S.card : ℝ) * ∑ L ∈ S, (r L) ^ 2 - 1 := by
    calc
      (S.card : ℝ) * ∑ L ∈ S, (p L - r L) ^ 2 =
          (S.card : ℝ) * ∑ L ∈ S, ((S.card : ℝ)⁻¹ - r L) ^ 2 := by
            congr 1
            apply Finset.sum_congr rfl
            intro L hL
            rw [hp_on L hL]
      _ = (S.card : ℝ) * ∑ L ∈ S, (r L) ^ 2 - 1 := by
            have hN : (S.card : ℝ) ≠ 0 := by
              exact_mod_cast Finset.card_ne_zero.mpr hSne
            simp_rw [sub_sq]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsumr]
            field_simp
            ring
  let z : ℝ := 2 ^ (2 * (ell + 1))
  have hz1 : (1 : ℝ) ≤ z := by
    dsimp [z]
    exact one_le_pow₀ (by norm_num)
  have hsecond_bound :
      (S.card : ℝ) * ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((grCard (V c ∩ V d).card ell : ℝ) *
            (grCard (V c).card ell : ℝ)⁻¹ *
            (grCard (V d).card ell : ℝ)⁻¹) ≤
        (1 + β ^ 2 * (z - 1)) ^ k := by
    calc
      (S.card : ℝ) * ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((grCard (V c ∩ V d).card ell : ℝ) *
            (grCard (V c).card ell : ℝ)⁻¹ *
            (grCard (V d).card ell : ℝ)⁻¹) =
        ∑ c ∈ C, ∑ d ∈ C, w c * w d *
          ((S.card : ℝ) *
            ((grCard (V c ∩ V d).card ell : ℝ) *
              (grCard (V c).card ell : ℝ)⁻¹ *
              (grCard (V d).card ell : ℝ)⁻¹)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro c _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro d _
                ring
      _ ≤ ∑ c ∈ C, ∑ d ∈ C, w c * w d * z ^ (B c d).card := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : w c = 0
        · simp [hc]
        · apply Finset.sum_le_sum
          intro d _
          by_cases hd : w d = 0
          · simp [hd]
          · have hw0 : 0 ≤ w c * w d := mul_nonneg
              (restrictionWeight_nonneg h0 hβ1 U c)
              (restrictionWeight_nonneg h0 hβ1 U d)
            refine mul_le_mul_of_nonneg_left ?_ hw0
            calc
              (S.card : ℝ) *
                  ((grCard (V c ∩ V d).card ell : ℝ) *
                    (grCard (V c).card ell : ℝ)⁻¹ *
                    (grCard (V d).card ell : ℝ)⁻¹) ≤
                (2 : ℝ) ^ (2 * (ell + 1) * (B c d).card) := hpair hc hd
              _ = z ^ (B c d).card := by
                dsimp [z]
                rw [← pow_mul]
      _ = (1 + β ^ 2 * (z - 1)) ^ k := by
        dsimp [C, w, B]
        rw [sum_pair_restrictionWeight_pow_both_nonNone (inst := inst) β z U, hcard]
  have hsump : ∑ L, p L = 1 := by
    dsimp [p]
    rw [uniformVarDist_eq]
    apply sum_uniformCoordDist
    simpa [S, inst.varSpace_eq_coordSpace U] using hSne
  have htv : statDist p r ≤ 1 := by
    have hp0 : ∀ L, 0 ≤ p L := by
      intro L
      dsimp [p]
      rw [uniformVarDist_eq]
      exact uniformCoordDist_nonneg _ _ L
    have hr0 : ∀ L, 0 ≤ r L := coveringDist_nonneg h0 hβ1 ell U
    rw [statDist]
    calc
      (∑ L, |p L - r L|) / 2 ≤ (∑ L, (p L + r L)) / 2 := by
        gcongr with L
        exact abs_sub_le_iff.2 ⟨by nlinarith [hp0 L, hr0 L], by nlinarith [hp0 L, hr0 L]⟩
      _ = 1 := by
        rw [Finset.sum_add_distrib, hsump, sum_coveringDist h0 hβ1 hU hellk]
        norm_num
  let P : ℝ := 2 ^ (ell + 4)
  by_cases hlarge : 1 ≤ β * Real.sqrt k * P
  · simpa [P] using htv.trans hlarge
  · have hRlt : β * Real.sqrt k * P < 1 := lt_of_not_ge hlarge
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsqrtk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
    have hR0 : 0 ≤ β * Real.sqrt k * P := by positivity
    have hRsq : (β * Real.sqrt k * P) ^ 2 < 1 := by nlinarith
    have hPz : P ^ 2 = 64 * z := by
      dsimp [P, z]
      rw [show ell + 4 = (ell + 1) + 3 by omega, pow_add,
        show 2 * (ell + 1) = (ell + 1) + (ell + 1) by ring, pow_add]
      norm_num
      ring
    let x := β ^ 2 * (z - 1)
    have hx0 : 0 ≤ x := by
      dsimp [x]
      positivity
    have hxle : x ≤ β ^ 2 * z := by
      dsimp [x]
      nlinarith [sq_nonneg β]
    have hRsq_eq : (β * Real.sqrt k * P) ^ 2 = β ^ 2 * k * P ^ 2 := by
      rw [mul_pow, mul_pow, hsqrtk]
    have hsmall : 2 * (k : ℝ) * x ≤ 1 := by
      rw [hRsq_eq] at hRsq
      have hzP : 2 * z ≤ P ^ 2 := by
        rw [hPz]
        nlinarith [show 0 ≤ z by positivity]
      have hβz : 2 * (k : ℝ) * (β ^ 2 * z) ≤ β ^ 2 * k * P ^ 2 := by
        calc
          2 * (k : ℝ) * (β ^ 2 * z) = (β ^ 2 * k) * (2 * z) := by ring
          _ ≤ (β ^ 2 * k) * P ^ 2 :=
            mul_le_mul_of_nonneg_left hzP (mul_nonneg (sq_nonneg β) hk0)
      calc
        2 * (k : ℝ) * x ≤ 2 * (k : ℝ) * (β ^ 2 * z) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
        _ ≤ β ^ 2 * k * P ^ 2 := hβz
        _ ≤ 1 := hRsq.le
    have hpow : (1 + x) ^ k ≤ 1 + 2 * (k : ℝ) * x :=
      one_add_pow_le (x := x) hx0 k hsmall
    have hmoment_bound :
        (S.card : ℝ) * ∑ c ∈ C, ∑ d ∈ C, w c * w d *
            ((grCard (V c ∩ V d).card ell : ℝ) *
              (grCard (V c).card ell : ℝ)⁻¹ *
              (grCard (V d).card ell : ℝ)⁻¹) - 1 ≤
          2 * (k : ℝ) * x := by
      change _ ≤ (1 + x) ^ k at hsecond_bound
      calc
        _ ≤ (1 + x) ^ k - 1 := sub_le_sub_right hsecond_bound 1
        _ ≤ 2 * (k : ℝ) * x := by
          have h := sub_le_sub_right hpow 1
          convert h using 1; ring
    refine (statDist_le_sqrt_card_mul_sum_sq_of_eq_off S p r hoff).trans ?_
    rw [hmoment, hsecond, hsecond_card, hsecond_grCard, hsecond_vars]
    have hroot :
        Real.sqrt
            ((S.card : ℝ) * ∑ c ∈ C, ∑ d ∈ C, w c * w d *
                ((grCard (V c ∩ V d).card ell : ℝ) *
                  (grCard (V c).card ell : ℝ)⁻¹ *
                  (grCard (V d).card ell : ℝ)⁻¹) - 1) ≤
          2 * (β * Real.sqrt k * P) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have htarget : 2 * (k : ℝ) * x ≤ (2 * (β * Real.sqrt k * P)) ^ 2 := by
          have hxz : 2 * (k : ℝ) * x ≤ 2 * (k : ℝ) * (β ^ 2 * z) := by
            exact mul_le_mul_of_nonneg_left hxle (by positivity)
          have hn : 0 ≤ β ^ 2 * (k : ℝ) * z :=
            mul_nonneg (mul_nonneg (sq_nonneg β) hk0) (le_trans zero_le_one hz1)
          calc
            2 * (k : ℝ) * x ≤ 2 * (k : ℝ) * (β ^ 2 * z) := hxz
            _ = 2 * (β ^ 2 * (k : ℝ) * z) := by ring
            _ ≤ 256 * (β ^ 2 * (k : ℝ) * z) :=
              mul_le_mul_of_nonneg_right (by norm_num) hn
            _ = (2 * (β * Real.sqrt k * P)) ^ 2 := by
              rw [mul_pow, hRsq_eq, hPz]
              ring
        exact hmoment_bound.trans htarget
    change _ / 2 ≤ β * Real.sqrt k * P
    have hhalve : ∀ a b : ℝ, a ≤ 2 * b → a / 2 ≤ b := by
      intro a b hab
      linarith only [hab]
    set_option maxHeartbeats 800000 in
      exact hhalve _ _ hroot

open Grassmann Boolean
open Classical in
/-- A zoom-in `Q` is *smooth* when conditioning both distributions on `Q ⊆ L` leaves them
`√β k^{1/4} 2^{ℓ+5}`-close.  By `card_smooth_ge`, almost every `Q` is smooth. -/
def Smooth (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) (U : Finset E) {q : ℕ}
    (Q : GrVertex q (Space ι)) : Prop :=
  statDist
      (condDist (uniformVarDist inst ell U)
        (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
      (condDist (coveringDist inst β ell U)
        (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
    ≤ Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **Conditional covering lemma (DKKMS Section 4.4).**  Under `2^ℓ β ≤ 1/8`, `0 ≤ β`,
`q ≤ ℓ - 1` and `1 ≤ ℓ ≤ k`, at least a `1 - √β k^{1/4}` fraction of the zoom-ins
`Q ∈ Gr(X_U, q)` are smooth.

The proof combines `avgOn_conditional_statDist_le` (the average conditional distance over the
uniform `Q`-marginal is at most twice the unconditioned one) with `statDist_coveringDist_le`,
and applies Markov at threshold `√β · k^(1/4) · 2^(ell+5)`, which leaves a bad fraction at most
`√β · k^(1/4)`. -/
theorem card_smooth_ge {β : ℝ} (h0 : 0 ≤ β) {k q : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hq : q ≤ ell - 1) (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hβ : (2 : ℝ) ^ ell * β ≤ 1 / 8) :
    (1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4))
        * ((zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card : ℝ)
      ≤ (((zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).filter
            (Smooth inst β ell k U)).card : ℝ) := by
  classical
  let Qs := zoom q (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
  let f := fun Q : GrVertex q (Space ι) =>
    statDist
      (condDist (uniformVarDist inst ell U)
        (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
      (condDist (coveringDist inst β ell U)
        (zoom ell (Q : Submodule F2 (Space ι)) (inst.varSpace U)))
  let a := Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)
  let z := (2 : ℝ) ^ (ell + 5)
  have hqell : q ≤ ell := by omega
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hdim : q ≤ Module.finrank F2 (inst.varSpace U) := by
    rw [finrank_varSpace hlegit, hcard]
    omega
  have hQsne : Qs.Nonempty := zoom_nonempty bot_le (by simp) hdim
  have hApos : (0 : ℝ) < Qs.card := by exact_mod_cast Finset.card_pos.2 hQsne
  have hk : 1 ≤ k := hell.trans hellk
  have hpow : (1 : ℝ) ≤ 2 ^ ell := one_le_pow₀ (by norm_num)
  have hβ1 : β ≤ 1 := by
    have hβmul : β ≤ (2 : ℝ) ^ ell * β := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow h0
    linarith
  have havg := avgOn_conditional_statDist_le (inst := inst) (ell := ell)
    h0 hβ1 hU hqell hellk
  change Probability.avgOn Qs f ≤
    2 * statDist (uniformVarDist inst ell U) (coveringDist inst β ell U) at havg
  have hSD := statDist_coveringDist_le (inst := inst) (ell := ell) h0 hU hell hellk hβ
  have havgBound : Probability.avgOn Qs f ≤ β * Real.sqrt k * z := by
    calc
      Probability.avgOn Qs f
          ≤ 2 * statDist (uniformVarDist inst ell U) (coveringDist inst β ell U) := havg
      _ ≤ 2 * (β * Real.sqrt k * 2 ^ (ell + 4)) :=
        mul_le_mul_of_nonneg_left hSD (by norm_num)
      _ = β * Real.sqrt k * z := by
        dsimp [z]
        rw [show ell + 5 = (ell + 4) + 1 by omega, pow_succ]
        ring
  have hf0 : ∀ Q, 0 ≤ f Q := fun Q => statDist_nonneg _ _
  by_cases hβ0 : β = 0
  · subst β
    have havg0 : Probability.avgOn Qs f = 0 := by
      apply le_antisymm
      · simpa using havgBound
      · exact Probability.avgOn_nonneg_of_nonneg Qs f fun Q _ => hf0 Q
    have hsum0 : ∑ Q ∈ Qs, f Q = 0 := by
      unfold Probability.avgOn at havg0
      rw [dite_eq_right (by exact_mod_cast hApos.ne')] at havg0
      exact (div_eq_zero_iff.mp havg0).resolve_right (by exact_mod_cast hApos.ne')
    have hfzero : ∀ Q ∈ Qs, f Q = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun Q _ => hf0 Q).mp hsum0
    have hall : ∀ Q ∈ Qs, Smooth inst 0 ell k U Q := by
      intro Q hQ
      change f Q ≤ Real.sqrt 0 * (k : ℝ) ^ ((1 : ℝ) / 4) * 2 ^ (ell + 5)
      rw [hfzero Q hQ]
      positivity
    rw [Finset.filter_eq_self.2 hall]
    simp [Qs]
  · have hβpos : 0 < β := lt_of_le_of_ne h0 (Ne.symm hβ0)
    have hapos : 0 < a := by
      dsimp [a]
      positivity
    have hzpos : 0 < z := by dsimp [z]; positivity
    have hasq : a ^ 2 = β * Real.sqrt k := by
      dsimp [a]
      rw [mul_pow, Real.sq_sqrt h0]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    let bad := Qs.filter fun Q => ¬ Smooth inst β ell k U Q
    have hbadpoint : ∀ Q ∈ bad, a * z ≤ f Q := by
      intro Q hQ
      have hn := (Finset.mem_filter.1 hQ).2
      have hlt : a * z < f Q := by
        exact not_le.1 (by simpa [Smooth, f, a, z] using hn)
      exact hlt.le
    have hbadSum : (bad.card : ℝ) * (a * z) ≤ ∑ Q ∈ bad, f Q := by
      calc
        (bad.card : ℝ) * (a * z) = ∑ _Q ∈ bad, a * z := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Q ∈ bad, f Q := Finset.sum_le_sum fun Q hQ => hbadpoint Q hQ
    have hbadSubset : bad ⊆ Qs := Finset.filter_subset _ _
    have hbadAll : ∑ Q ∈ bad, f Q ≤ ∑ Q ∈ Qs, f Q :=
      Finset.sum_le_sum_of_subset_of_nonneg hbadSubset fun Q _ _ => hf0 Q
    have hsumAll : ∑ Q ∈ Qs, f Q ≤ (β * Real.sqrt k * z) * (Qs.card : ℝ) := by
      unfold Probability.avgOn at havgBound
      rw [dite_eq_right (by exact_mod_cast hApos.ne')] at havgBound
      exact (div_le_iff₀ hApos).1 havgBound
    have hraw : (bad.card : ℝ) * (a * z)
        ≤ (a ^ 2 * z) * (Qs.card : ℝ) := by
      calc
        (bad.card : ℝ) * (a * z) ≤ ∑ Q ∈ bad, f Q := hbadSum
        _ ≤ ∑ Q ∈ Qs, f Q := hbadAll
        _ ≤ (β * Real.sqrt k * z) * (Qs.card : ℝ) := hsumAll
        _ = (a ^ 2 * z) * (Qs.card : ℝ) := by rw [hasq]
    have hcancelz : (bad.card : ℝ) * a ≤ a ^ 2 * (Qs.card : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hzpos).mp
      nlinarith [hraw]
    have hbadCard : (bad.card : ℝ) ≤ a * (Qs.card : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hapos).mp
      nlinarith [hcancelz]
    have hparts := Finset.card_filter_add_card_filter_not
      (s := Qs) (p := Smooth inst β ell k U)
    have hpartsR :
        (((Qs.filter (Smooth inst β ell k U)).card : ℕ) : ℝ) + (bad.card : ℝ)
          = (Qs.card : ℝ) := by
      exact_mod_cast hparts
    change (1 - a) * (Qs.card : ℝ)
      ≤ ((Qs.filter (Smooth inst β ell k U)).card : ℝ)
    nlinarith

end ThreeLin

end UniqueGames.DKKMS
