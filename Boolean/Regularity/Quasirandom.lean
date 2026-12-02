import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt

/-!
# Quasirandom bipartite patterns of prescribed density

This file constructs an *explicit* family of `0/1` bipartite patterns of prescribed density that
are close to the constant pattern in **cut norm**, on a vertex set of size `(2 ^ r) ^ L`. The
unweighting step behind `UniqueGames.KhotODonnell.exists_bundledGraph_of_diagFree` uses the
polynomial-size variant `Boolean.Regularity.QuasirandomField`, whose construction follows this
one with the `L` blocks replaced by a single finite field.

## The construction

Index each side of the bipartition by

* `Block r := Fin r → Bool` — one block of `r` bits, and
* `Blob L r := Fin L → Block r` — a vertex of the blow-up, `L` blocks.

so that each side has `K = (2 ^ r) ^ L` vertices.  The pattern is built from the Walsh kernel

    pairSign a b = ∏ i, (if a i && b i then -1 else 1)

on one block, and its `L`-fold products `ker S a b = ∏ j ∈ S, pairSign (a j) (b j)`.  The vector of
signs `bits a b : Fin L → Bool` records the sign of `pairSign (a j) (b j)` for each `j`, and for a
set `D` of sign patterns the bipartite pattern is

    ind D a b = if bits a b ∈ D then 1 else 0,

which has density `D.card / 2 ^ L` — a density realizable to accuracy `2 ^ (-L)`.

## The main results

* `sq_bilinear_ker_le` — the cut-norm decay for a single nonempty character:
  `(∑ a, ∑ b, x a * y b * ker S a b) ^ 2 ≤ ((2 ^ r : ℝ) ^ L) ^ 4 / 2 ^ r` for `|x| , |y| ≤ 1`.
* `abs_sum_ind_sub_density_le` — the cut-norm statement for `ind D`:
  `|(∑ a, ∑ b, x a * y b * ind D a b) - (D.card / 2 ^ L) * (∑ a, x a) * (∑ b, y b)|`
  `≤ (2 ^ L : ℝ) * ((2 ^ r : ℝ) ^ L) ^ 2 / Real.sqrt (2 ^ r)`.
* `abs_card_ind_sub_le` — the `x = y = 1` specialization, controlling the number of edges.

Everything here is elementary: orthogonality of Walsh characters, Cauchy–Schwarz, and a counting
bound.  No probabilistic argument is needed.
-/

namespace Boolean.Quasirandom

open scoped BigOperators

noncomputable section

/-- One block of `r` bits. -/
abbrev Block (r : ℕ) := Fin r → Bool

/-- A vertex of the blow-up: `L` blocks of `r` bits.  There are `(2 ^ r) ^ L` of them. -/
abbrev Blob (L r : ℕ) := Fin L → Block r

/-- The number of vertices on each side, as a real number. -/
def blobCard (L r : ℕ) : ℝ := ((2 : ℝ) ^ r) ^ L

lemma blobCard_pos (L r : ℕ) : 0 < blobCard L r := by
  unfold blobCard; positivity

lemma blobCard_nonneg (L r : ℕ) : 0 ≤ blobCard L r := (blobCard_pos L r).le

@[simp] lemma card_blob (L r : ℕ) : Fintype.card (Blob L r) = (2 ^ r) ^ L := by
  simp

@[simp] lemma card_block (r : ℕ) : Fintype.card (Block r) = 2 ^ r := by
  simp

/-! ## A coordinatewise factorisation of sums over a function type -/

/-- Sums over a function type of a coordinatewise product factorise. -/
lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    (g : ι → κ → ℝ) :
    ∑ a : ι → κ, ∏ i, g i (a i) = ∏ i, ∑ c : κ, g i c := by
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset κ)) g, Fintype.piFinset_univ]

/-! ## The one-block Walsh kernel -/

/-- The Walsh kernel on one block: `-1` to the number of coordinates where both bits are set. -/
def pairSign {r : ℕ} (a b : Block r) : ℝ := ∏ i, (if a i && b i then (-1 : ℝ) else 1)

lemma pairSign_symm {r : ℕ} (a b : Block r) : pairSign a b = pairSign b a := by
  simp only [pairSign]
  exact Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]

lemma pairSign_mul_self {r : ℕ} (a b : Block r) : pairSign a b * pairSign a b = 1 := by
  rw [pairSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split <;> norm_num

lemma pairSign_eq_one_or {r : ℕ} (a b : Block r) : pairSign a b = 1 ∨ pairSign a b = -1 :=
  mul_self_eq_one_iff.mp (pairSign_mul_self a b)

lemma abs_pairSign {r : ℕ} (a b : Block r) : |pairSign a b| = 1 := by
  rcases pairSign_eq_one_or a b with h | h <;> rw [h] <;> norm_num

lemma pairSign_ne_zero {r : ℕ} (a b : Block r) : pairSign a b ≠ 0 := by
  rcases pairSign_eq_one_or a b with h | h <;> rw [h] <;> norm_num

/-- The two-point sum defining orthogonality, one coordinate at a time. -/
lemma sum_bool_pairSign_factor (p q : Bool) :
    ∑ v : Bool, ((if v && p then (-1 : ℝ) else 1) * (if v && q then (-1 : ℝ) else 1))
      = 2 * (if p = q then 1 else 0) := by
  cases p <;> cases q <;> norm_num

/-- **Orthogonality of the one-block Walsh kernels.** -/
lemma sum_pairSign_mul {r : ℕ} (b b' : Block r) :
    ∑ a : Block r, pairSign a b * pairSign a b' = 2 ^ r * (if b = b' then 1 else 0) := by
  classical
  have hstep : ∀ a : Block r, pairSign a b * pairSign a b'
      = ∏ i, ((if a i && b i then (-1 : ℝ) else 1) * (if a i && b' i then (-1 : ℝ) else 1)) := by
    intro a; rw [pairSign, pairSign, ← Finset.prod_mul_distrib]
  simp only [hstep]
  rw [sum_pi_prod (fun i v => (if v && b i then (-1 : ℝ) else 1) * (if v && b' i then (-1 : ℝ) else 1))]
  have : ∀ i : Fin r,
      (∑ v : Bool, ((if v && b i then (-1 : ℝ) else 1) * (if v && b' i then (-1 : ℝ) else 1)))
        = 2 * (if b i = b' i then 1 else 0) := fun i => sum_bool_pairSign_factor _ _
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_boole]
  simp [funext_iff]

/-! ## The `L`-fold kernel -/

/-- The Walsh character of a set `S` of block indices. -/
def ker {L r : ℕ} (S : Finset (Fin L)) (a b : Blob L r) : ℝ := ∏ j ∈ S, pairSign (a j) (b j)

@[simp] lemma ker_empty {L r : ℕ} (a b : Blob L r) : ker ∅ a b = 1 := by simp [ker]

lemma abs_ker {L r : ℕ} (S : Finset (Fin L)) (a b : Blob L r) : |ker S a b| = 1 := by
  rw [ker, Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ => abs_pairSign _ _

lemma ker_le_one {L r : ℕ} (S : Finset (Fin L)) (a b : Blob L r) : ker S a b ≤ 1 :=
  (le_abs_self _).trans (abs_ker S a b).le

/-- Rewriting a product of two characters as a single coordinatewise product over all of `Fin L`. -/
lemma ker_mul_ker_eq_prod {L r : ℕ} (S : Finset (Fin L)) (a b b' : Blob L r) :
    ker S a b * ker S a b'
      = ∏ j, (if j ∈ S then pairSign (a j) (b j) * pairSign (a j) (b' j) else 1) := by
  classical
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, ker, ker]

/-- **Orthogonality of the `L`-fold Walsh characters.** -/
lemma sum_ker_mul {L r : ℕ} (S : Finset (Fin L)) (b b' : Blob L r) :
    ∑ a : Blob L r, ker S a b * ker S a b'
      = blobCard L r * (if ∀ j ∈ S, b j = b' j then 1 else 0) := by
  classical
  simp only [ker_mul_ker_eq_prod]
  rw [sum_pi_prod (fun j c => if j ∈ S then pairSign c (b j) * pairSign c (b' j) else 1)]
  have hfac : ∀ j : Fin L,
      (∑ c : Block r, if j ∈ S then pairSign c (b j) * pairSign c (b' j) else 1)
        = (2 : ℝ) ^ r * (if j ∈ S then (if b j = b' j then 1 else 0) else 1) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ite_true]
      exact sum_pairSign_mul (b j) (b' j)
    · simp [hj]
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
  simp [blobCard]

/-! ## The fibre bound

For a fixed `b`, the elements `b'` agreeing with it on `S` are those free off `S`; there are
`(2 ^ r) ^ (L - S.card)` of them, at most `blobCard L r / 2 ^ r` when `S` is nonempty.
-/

lemma sum_const_blob (L r : ℕ) (c : ℝ) : ∑ _a : Blob L r, c = blobCard L r * c := by
  rw [Finset.sum_const, Finset.card_univ, card_blob, nsmul_eq_mul]
  norm_num [blobCard]

/-- The number of `b'` agreeing with `b` on `S`, written as a coordinatewise product. -/
lemma sum_agree_indicator_eq {L r : ℕ} (S : Finset (Fin L)) (b : Blob L r) :
    ∑ b' : Blob L r, (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
      = ∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r) := by
  classical
  have hrw : ∀ b' : Blob L r, (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
      = ∏ j, (if j ∈ S then (if b j = b' j then (1 : ℝ) else 0) else 1) := by
    intro b'
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    congr 1
  simp only [hrw]
  rw [sum_pi_prod (fun j c => if j ∈ S then (if b j = c then (1 : ℝ) else 0) else 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S <;> simp [hj]

/-- With `S` nonempty the fibre weight loses a factor `2 ^ r`. -/
lemma prod_agree_weight_le {L r : ℕ} {S : Finset (Fin L)} (hS : S.Nonempty) :
    (2 : ℝ) ^ r * ∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r) ≤ blobCard L r := by
  classical
  obtain ⟨j0, hj0⟩ := hS
  set f : Fin L → ℝ := fun j => if j ∈ S then (1 : ℝ) else 2 ^ r with hf
  have hj0f : f j0 = 1 := by simp [hf, hj0]
  have hsplit : ∏ j, f j = ∏ j ∈ Finset.univ.erase j0, f j := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j0), hj0f, one_mul]
  have hone : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hle : ∏ j ∈ Finset.univ.erase j0, f j
      ≤ ∏ _j ∈ Finset.univ.erase j0, ((2 : ℝ) ^ r) := by
    refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · simp only [hf]; split <;> positivity
    · simp only [hf]; split
      · exact hone
      · exact le_rfl
  have hcard : (Finset.univ.erase j0).card + 1 = L := by
    rw [Finset.card_erase_add_one (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
  calc (2 : ℝ) ^ r * ∏ j, f j = (2 : ℝ) ^ r * ∏ j ∈ Finset.univ.erase j0, f j := by rw [hsplit]
    _ ≤ (2 : ℝ) ^ r * ∏ _j ∈ Finset.univ.erase j0, ((2 : ℝ) ^ r) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((2 : ℝ) ^ r) ^ ((Finset.univ.erase j0).card + 1) := by
        rw [Finset.prod_const, pow_succ]; ring
    _ = blobCard L r := by rw [hcard]; rfl

/-- **The fibre bound.**  This is the only combinatorial input to `sq_bilinear_ker_le`. -/
lemma sum_sum_agree_le {L r : ℕ} {S : Finset (Fin L)} (hS : S.Nonempty) (y : Blob L r → ℝ)
    (hy : ∀ b, |y b| ≤ 1) :
    ∑ b : Blob L r, ∑ b' : Blob L r,
        y b * y b' * (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
      ≤ blobCard L r ^ 2 / 2 ^ r := by
  classical
  have hpt : ∀ b b' : Blob L r,
      y b * y b' * (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
        ≤ (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0) := by
    intro b b'
    have h1 : y b * y b' ≤ 1 := by
      calc y b * y b' ≤ |y b * y b'| := le_abs_self _
        _ = |y b| * |y b'| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (hy b) (hy b') (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : (0 : ℝ) ≤ (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0) := by positivity
    nlinarith
  have hstep : ∑ b : Blob L r, ∑ b' : Blob L r,
      y b * y b' * (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
        ≤ ∑ b : Blob L r, ∑ b' : Blob L r, (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => hpt b b'
  refine hstep.trans ?_
  have hcount : ∑ b : Blob L r, ∑ b' : Blob L r,
      (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
        = blobCard L r * ∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r) := by
    rw [← sum_const_blob L r (∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r))]
    exact Finset.sum_congr rfl fun b _ => sum_agree_indicator_eq S b
  rw [hcount]
  have hkey := prod_agree_weight_le (L := L) (r := r) hS
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  rw [le_div_iff₀ hpos]
  calc blobCard L r * (∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r)) * 2 ^ r
      = blobCard L r * ((2 : ℝ) ^ r * ∏ j, (if j ∈ S then (1 : ℝ) else 2 ^ r)) := by ring
    _ ≤ blobCard L r * blobCard L r :=
        mul_le_mul_of_nonneg_left hkey (blobCard_nonneg L r)
    _ = blobCard L r ^ 2 := by ring

/-! ## The main cut-norm bound for a single character -/

lemma sq_sum_ker_eq {L r : ℕ} (S : Finset (Fin L)) (y : Blob L r → ℝ) (a : Blob L r) :
    (∑ b, y b * ker S a b) ^ 2
      = ∑ b : Blob L r, ∑ b' : Blob L r, y b * y b' * (ker S a b * ker S a b') := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

lemma sum_sq_sum_ker {L r : ℕ} (S : Finset (Fin L)) (y : Blob L r → ℝ) :
    ∑ a : Blob L r, (∑ b, y b * ker S a b) ^ 2
      = blobCard L r * ∑ b : Blob L r, ∑ b' : Blob L r,
          y b * y b' * (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0) := by
  classical
  simp only [sq_sum_ker_eq]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [← Finset.mul_sum, sum_ker_mul]
  ring

lemma sum_sq_le_blobCard {L r : ℕ} (x : Blob L r → ℝ) (hx : ∀ a, |x a| ≤ 1) :
    ∑ a : Blob L r, x a ^ 2 ≤ blobCard L r := by
  calc ∑ a : Blob L r, x a ^ 2 ≤ ∑ _a : Blob L r, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hx a)
    _ = blobCard L r := by rw [sum_const_blob]; ring

lemma sum_sq_sum_ker_le {L r : ℕ} {S : Finset (Fin L)} (hS : S.Nonempty) (y : Blob L r → ℝ)
    (hy : ∀ b, |y b| ≤ 1) :
    ∑ a : Blob L r, (∑ b, y b * ker S a b) ^ 2 ≤ blobCard L r ^ 3 / 2 ^ r := by
  rw [sum_sq_sum_ker]
  have h := sum_sum_agree_le hS y hy
  calc blobCard L r * ∑ b : Blob L r, ∑ b' : Blob L r,
        y b * y b' * (if ∀ j ∈ S, b j = b' j then (1 : ℝ) else 0)
      ≤ blobCard L r * (blobCard L r ^ 2 / 2 ^ r) :=
        mul_le_mul_of_nonneg_left h (blobCard_nonneg L r)
    _ = blobCard L r ^ 3 / 2 ^ r := by ring

/-- **The cut-norm decay of a single nonempty Walsh character.** -/
theorem sq_bilinear_ker_le {L r : ℕ} {S : Finset (Fin L)} (hS : S.Nonempty)
    (x y : Blob L r → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    (∑ a, ∑ b, x a * y b * ker S a b) ^ 2 ≤ ((2 ^ r : ℝ) ^ L) ^ 4 / 2 ^ r := by
  have hrw : ∀ a : Blob L r, ∑ b, x a * y b * ker S a b = x a * ∑ b, y b * ker S a b := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hgoal : (∑ a, ∑ b, x a * y b * ker S a b)
      = ∑ a : Blob L r, x a * (∑ b, y b * ker S a b) := Finset.sum_congr rfl fun a _ => hrw a
  rw [hgoal]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun a => ∑ b, y b * ker S a b)
  refine hCS.trans ?_
  have hA : ∑ a : Blob L r, x a ^ 2 ≤ blobCard L r := sum_sq_le_blobCard x hx
  have hAnn : (0 : ℝ) ≤ ∑ a : Blob L r, x a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hB : ∑ a : Blob L r, (∑ b, y b * ker S a b) ^ 2 ≤ blobCard L r ^ 3 / 2 ^ r :=
    sum_sq_sum_ker_le hS y hy
  have hBnn : (0 : ℝ) ≤ ∑ a : Blob L r, (∑ b, y b * ker S a b) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  calc (∑ a : Blob L r, x a ^ 2) * ∑ a : Blob L r, (∑ b, y b * ker S a b) ^ 2
      ≤ blobCard L r * (blobCard L r ^ 3 / 2 ^ r) :=
        mul_le_mul hA hB hBnn (blobCard_nonneg L r)
    _ = ((2 ^ r : ℝ) ^ L) ^ 4 / 2 ^ r := by rw [blobCard]; ring

/-! ## Prescribed density from a set of sign patterns -/

/-- The vector of signs of the `L` one-block kernels. -/
def bits {L r : ℕ} (a b : Blob L r) : Fin L → Bool :=
  fun j => decide (pairSign (a j) (b j) < 0)

/-- The bipartite pattern cut out by a set `D` of sign patterns.  Its density is `D.card / 2 ^ L`
up to the error controlled by `abs_card_ind_sub_le`. -/
def ind {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) : ℝ :=
  if bits a b ∈ D then 1 else 0

lemma ind_eq_zero_or_one {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) :
    ind D a b = 0 ∨ ind D a b = 1 := by
  unfold ind; split
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma ind_nonneg {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) : 0 ≤ ind D a b := by
  rcases ind_eq_zero_or_one D a b with h | h <;> simp [h]

lemma ind_le_one {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) : ind D a b ≤ 1 := by
  rcases ind_eq_zero_or_one D a b with h | h <;> simp [h]

lemma bits_symm {L r : ℕ} (a b : Blob L r) : bits a b = bits b a := by
  funext j; rw [bits, bits, pairSign_symm]

/-- The pattern is symmetric, so it also describes a graph on a single blob. -/
lemma ind_symm {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) :
    ind D a b = ind D b a := by
  rw [ind, ind, bits_symm]

/-- **Every density of the form `m / 2 ^ L` is realizable.** -/
lemma exists_card_eq (L : ℕ) {m : ℕ} (hm : m ≤ 2 ^ L) :
    ∃ D : Finset (Fin L → Bool), D.card = m := by
  have hcard : ((Finset.univ : Finset (Fin L → Bool))).card = 2 ^ L := by
    simp [Finset.card_univ]
  obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L → Bool)))
    (n := m) (by rw [hcard]; exact hm)
  exact ⟨D, hD⟩

/-- The `±1` coding of a sign pattern. -/
def eps {L : ℕ} (z : Fin L → Bool) (j : Fin L) : ℝ := if z j then -1 else 1

lemma abs_eps {L : ℕ} (z : Fin L → Bool) (j : Fin L) : |eps z j| = 1 := by
  unfold eps; split <;> norm_num

lemma abs_prod_eps {L : ℕ} (z : Fin L → Bool) (S : Finset (Fin L)) :
    |∏ j ∈ S, eps z j| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ => abs_eps z j

lemma bits_of_pairSign_eq_one {L r : ℕ} {a b : Blob L r} {j : Fin L}
    (h : pairSign (a j) (b j) = 1) : bits a b j = false := by
  simp [bits, h]

lemma bits_of_pairSign_eq_neg_one {L r : ℕ} {a b : Blob L r} {j : Fin L}
    (h : pairSign (a j) (b j) = -1) : bits a b j = true := by
  simp [bits, h]

/-- The one-coordinate identity behind the expansion: `(1 + ε·s)/2` is the equality indicator. -/
lemma half_one_add_eps_mul_pairSign {L r : ℕ} (z : Fin L → Bool) (a b : Blob L r) (j : Fin L) :
    (1 + eps z j * pairSign (a j) (b j)) / 2 = if bits a b j = z j then (1 : ℝ) else 0 := by
  rcases pairSign_eq_one_or (a j) (b j) with h | h
  · rw [h, bits_of_pairSign_eq_one h]
    unfold eps
    cases hz : z j <;> norm_num
  · rw [h, bits_of_pairSign_eq_neg_one h]
    unfold eps
    cases hz : z j <;> norm_num

lemma prod_half_eq_indicator {L r : ℕ} (z : Fin L → Bool) (a b : Blob L r) :
    ∏ j, ((1 + eps z j * pairSign (a j) (b j)) / 2) = if bits a b = z then (1 : ℝ) else 0 := by
  rw [Finset.prod_congr rfl fun j _ => half_one_add_eps_mul_pairSign z a b j, Finset.prod_boole]
  simp [funext_iff]

/-- Expanding the product over subsets turns it into a Walsh expansion. -/
lemma prod_one_add_eps_ker {L r : ℕ} (z : Fin L → Bool) (a b : Blob L r) :
    ∏ j, (1 + eps z j * pairSign (a j) (b j))
      = ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker S a b := by
  classical
  have h1 : ∀ j : Fin L, (1 : ℝ) + eps z j * pairSign (a j) (b j)
      = eps z j * pairSign (a j) (b j) + 1 := fun _ => by ring
  rw [Finset.prod_congr rfl fun j _ => h1 j,
    Finset.prod_add (fun j => eps z j * pairSign (a j) (b j)) (fun _ => (1 : ℝ)) Finset.univ,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  rfl

/-- **The pointwise Walsh expansion of a single sign-pattern indicator.** -/
lemma indicator_eq_expansion {L r : ℕ} (z : Fin L → Bool) (a b : Blob L r) :
    (if bits a b = z then (1 : ℝ) else 0)
      = (2 ^ L : ℝ)⁻¹ * ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker S a b := by
  rw [← prod_half_eq_indicator z a b, ← prod_one_add_eps_ker z a b, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The pointwise Walsh expansion of `ind D`.** -/
lemma ind_eq_expansion {L r : ℕ} (D : Finset (Fin L → Bool)) (a b : Blob L r) :
    ind D a b
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker S a b := by
  classical
  have h : ind D a b = ∑ z ∈ D, (if bits a b = z then (1 : ℝ) else 0) := by
    rw [Finset.sum_ite_eq]; rfl
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => indicator_eq_expansion z a b

/-! ## The bilinear form and its linearity -/

/-- The bilinear form whose smallness is the cut-norm statement. -/
def bilForm {L r : ℕ} (x y : Blob L r → ℝ) (f : Blob L r → Blob L r → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * y b * f a b

lemma bilForm_smul {L r : ℕ} (x y : Blob L r → ℝ) (c : ℝ) (f : Blob L r → Blob L r → ℝ) :
    bilForm x y (fun a b => c * f a b) = c * bilForm x y f := by
  simp only [bilForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma bilForm_sum {L r : ℕ} {ι : Type*} (x y : Blob L r → ℝ) (s : Finset ι)
    (f : ι → Blob L r → Blob L r → ℝ) :
    bilForm x y (fun a b => ∑ i ∈ s, f i a b) = ∑ i ∈ s, bilForm x y (f i) := by
  simp only [bilForm]
  have h : ∀ a b : Blob L r, x a * y b * (∑ i ∈ s, f i a b)
      = ∑ i ∈ s, x a * y b * f i a b := fun a b => by rw [Finset.mul_sum]
  simp only [h]
  have h2 : ∀ a : Blob L r, (∑ b : Blob L r, ∑ i ∈ s, x a * y b * f i a b)
      = ∑ i ∈ s, ∑ b : Blob L r, x a * y b * f i a b := fun _ => Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

lemma bilForm_one {L r : ℕ} (x y : Blob L r → ℝ) :
    bilForm x y (fun _ _ => (1 : ℝ)) = (∑ a, x a) * (∑ b, y b) := by
  simp only [bilForm, mul_one]
  rw [Finset.sum_mul_sum]

/-- The Walsh expansion of the bilinear form of `ind D`. -/
lemma bilForm_ind {L r : ℕ} (D : Finset (Fin L → Bool)) (x y : Blob L r → ℝ) :
    bilForm x y (ind D)
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S : Finset (Fin L),
          (∏ j ∈ S, eps z j) * bilForm x y (ker S) := by
  classical
  have hfun : (ind D : Blob L r → Blob L r → ℝ) = fun a b => (2 ^ L : ℝ)⁻¹ *
      ∑ z ∈ D, ∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * ker S a b := by
    funext a b; exact ind_eq_expansion D a b
  rw [hfun, bilForm_smul, bilForm_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bilForm_sum]
  exact Finset.sum_congr rfl fun S _ => bilForm_smul x y _ (ker S)

/-! ## The cut-norm bound for `ind D` -/

/-- `sq_bilinear_ker_le` in unsquared form. -/
lemma abs_bilForm_ker_le {L r : ℕ} {S : Finset (Fin L)} (hS : S.Nonempty)
    (x y : Blob L r → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    |bilForm x y (ker S)| ≤ (((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r) := by
  have hT : (bilForm x y (ker S)) ^ 2 ≤ (((2 : ℝ) ^ r) ^ L) ^ 4 / (2 : ℝ) ^ r :=
    sq_bilinear_ker_le hS x y hx hy
  have hsq : Real.sqrt ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ r := Real.sq_sqrt (by positivity)
  have hC : ((((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r)) ^ 2
      = (((2 : ℝ) ^ r) ^ L) ^ 4 / (2 : ℝ) ^ r := by
    rw [div_pow, hsq]; ring
  have h2 := Real.sqrt_le_sqrt (hT.trans_eq hC.symm)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r) by
      positivity)] at h2

/-- Every nonempty-character contribution attached to a single sign pattern `z` is small. -/
lemma abs_sum_erase_le {L r : ℕ} (x y : Blob L r → ℝ) (hx : ∀ a, |x a| ≤ 1)
    (hy : ∀ b, |y b| ≤ 1) (z : Fin L → Bool) :
    |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)), (∏ j ∈ S, eps z j) * bilForm x y (ker S)|
      ≤ (2 : ℝ) ^ L * ((((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r)) := by
  classical
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
      |(∏ j ∈ S, eps z j) * bilForm x y (ker S)|
        ≤ (((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r) := by
    intro S hSmem
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hSmem)
    rw [abs_mul, abs_prod_eps, one_mul]
    exact abs_bilForm_ker_le hSne x y hx hy
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (∅ : Finset (Fin L))).card : ℝ) ≤ 2 ^ L := by
    have h : (Finset.univ.erase (∅ : Finset (Fin L))).card ≤ 2 ^ L := by
      calc (Finset.univ.erase (∅ : Finset (Fin L))).card
          ≤ (Finset.univ : Finset (Finset (Fin L))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = 2 ^ L := by simp [Finset.card_univ, Fintype.card_finset]
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The Walsh expansion of `bilForm x y (ind D)` with the constant (`S = ∅`) term split off. -/
lemma bilForm_ind_split {L r : ℕ} (D : Finset (Fin L → Bool)) (x y : Blob L r → ℝ) :
    bilForm x y (ind D)
      = (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)
        + (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
            (∏ j ∈ S, eps z j) * bilForm x y (ker S) := by
  classical
  have hker0 : (ker (∅ : Finset (Fin L)) : Blob L r → Blob L r → ℝ) = fun _ _ => (1 : ℝ) := by
    funext a b; exact ker_empty a b
  have hsplit : ∀ z : Fin L → Bool,
      (∑ S : Finset (Fin L), (∏ j ∈ S, eps z j) * bilForm x y (ker S))
        = (∑ a, x a) * (∑ b, y b)
          + ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
              (∏ j ∈ S, eps z j) * bilForm x y (ker S) := by
    intro z
    rw [← Finset.add_sum_erase Finset.univ
      (fun S => (∏ j ∈ S, eps z j) * bilForm x y (ker S)) (Finset.mem_univ (∅ : Finset (Fin L)))]
    congr 1
    rw [hker0, bilForm_one, Finset.prod_empty, one_mul]
  rw [bilForm_ind, Finset.sum_congr rfl fun z _ => hsplit z, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_add]
  ring

/-- **The main cut-norm statement.**  The `0/1` pattern `ind D` on `Blob L r × Blob L r` is, in cut
norm, within `2 ^ L * ((2 ^ r) ^ L) ^ 2 / √(2 ^ r)` of the constant pattern of density
`D.card / 2 ^ L`.  Since `(2 ^ r) ^ L` is the number of vertices on each side, the error is
`o(K ^ 2)` for fixed `L` as `r → ∞`. -/
theorem abs_sum_ind_sub_density_le {L r : ℕ} (D : Finset (Fin L → Bool))
    (x y : Blob L r → ℝ) (hx : ∀ a, |x a| ≤ 1) (hy : ∀ b, |y b| ≤ 1) :
    |(∑ a, ∑ b, x a * y b * ind D a b)
        - (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)|
      ≤ (2 ^ L : ℝ) * ((2 ^ r : ℝ) ^ L) ^ 2 / Real.sqrt (2 ^ r) := by
  classical
  have hexp : (∑ a, ∑ b, x a * y b * ind D a b)
      - (D.card / (2 ^ L : ℝ)) * (∑ a, x a) * (∑ b, y b)
      = (2 ^ L : ℝ)⁻¹ * ∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
          (∏ j ∈ S, eps z j) * bilForm x y (ker S) := by
    have h := bilForm_ind_split D x y
    have h2 : bilForm x y (ind D) = ∑ a, ∑ b, x a * y b * ind D a b := rfl
    rw [h2] at h
    linarith
  rw [hexp, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 ^ L : ℝ)⁻¹ by positivity)]
  have hR : |∑ z ∈ D, ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin L)),
      (∏ j ∈ S, eps z j) * bilForm x y (ker S)|
      ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L * ((((2 : ℝ) ^ r) ^ L) ^ 2 / Real.sqrt ((2 : ℝ) ^ r))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => abs_sum_erase_le x y hx hy z).trans ?_
    rw [nsmul_eq_mul]
    have hDcard : (D.card : ℝ) ≤ 2 ^ L := by
      have h : D.card ≤ 2 ^ L := by
        calc D.card ≤ (Finset.univ : Finset (Fin L → Bool)).card := Finset.card_le_univ D
          _ = 2 ^ L := by simp [Finset.card_univ]
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right hDcard (by positivity)
  refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  field_simp
  ring_nf
  rfl

/-- **The edge-count specialization** (`x = y = 1`): the number of ones in the pattern is
`D.card / 2 ^ L` times `K ^ 2`, up to the same error. -/
theorem abs_card_ind_sub_le {L r : ℕ} (D : Finset (Fin L → Bool)) :
    |(∑ a : Blob L r, ∑ b : Blob L r, ind D a b)
        - (D.card / (2 ^ L : ℝ)) * ((2 ^ r : ℝ) ^ L) ^ 2|
      ≤ (2 ^ L : ℝ) * ((2 ^ r : ℝ) ^ L) ^ 2 / Real.sqrt (2 ^ r) := by
  have h := abs_sum_ind_sub_density_le (L := L) (r := r) D (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num)
  have hone : (∑ _a : Blob L r, (1 : ℝ)) = ((2 : ℝ) ^ r) ^ L := by
    rw [sum_const_blob, mul_one]; rfl
  simp only [one_mul, hone] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ring

end

end Boolean.Quasirandom
