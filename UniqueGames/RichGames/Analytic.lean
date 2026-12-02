import Slice.SymmetricGroup.Hypercontractivity
import UniqueGames.RichGames.Counting
import UniqueGames.RichGames.Influence
import UniqueGames.RichGames.StirlingRatio
import UniqueGames.RichGames.Transport
import UniqueGames.LongCodeMOO.Zeta.Truncation

/-!
# The analytic inputs of TR19-141, §§2–4

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141.

The hard direction of Theorem 1.8 (Rich 2-to-1 ⟹ UGC) is a long-code reduction whose soundness
analysis uses three new results of the paper.  This file states them, with their supporting
definitions:

| Paper | Lean |
|---|---|
| pull-back `π⁻¹(x)` (§3) | `pullback`, `pullback_apply`, `subcode_dictator` |
| Lemma 1.10 (relaxed sub-code covering) | `subcode_dictator`, `pullback_count_eq_two_mul` |
| Definition 4.1, the pull-back distribution `ν_{2n,m}` | `pullbackDist` |
| **Lemma A.5**, `ν_{2n,m}` on a colour class | `pullbackCount_mul_card_symbolClass` |
| `ν_{2n,m}` in closed form | `pullbackDist_eq_factorial_ratio` |
| **Lemma A.4**, the multinomial ratio | `factorialRatio_le_of_balanced` (via module `UniqueGames.RichGames.StirlingRatio`) |
| **Lemma 4.2**, `ν_{2n,m}` on roughly balanced points | `pullbackDist_le_uniform` |
| **Lemma 4.4** | `expectation_pullbackDist_le` |
| **Lemma 2.4** | `sum_sq_unitShift_eq` (module `UniqueGames.RichGames.Influence`) |
| **Lemma 4.6** (with Remarks 4.3, 4.5) | `influence_restrict_le` (module `UniqueGames.RichGames.Section4.RestrictInfluence`) |
| Definitions 2.7–2.11, Theorems 2.9 and 2.13 | modules `Slice.SymmetricGroup.Hypercontractivity`, `Slice.SymmetricGroup.Theorem29` |
| **Lemma 3.2** | `mainAnalyticLemma_noInfluential` (module `UniqueGames.RichGames.MainAnalytic`) |
| **Lemma 3.1**, the Main Analytic Lemma | `mainAnalyticLemma` (module `UniqueGames.RichGames.MainAnalytic`) |

The combinatorial substrate of Lemma 4.2 (colour classes and their multinomial count) is in
`UniqueGames.RichGames.Counting`; the Stirling estimate is in `UniqueGames.RichGames.StirlingRatio`.

The `[m]`-ary domain `[m]^N` and its analysis come from the shared long-code library:
`LongCodePoint m N = Fin N → ZMod m` (`UniqueGames.LongCode.Basic`),
`longCodeLowDegreeInfluence` for `I_i^{≤d}` (`UniqueGames.LongCode.Influence`), and
`longCodeHighDegreeFourierMass` for `‖f^{>d}‖₂²` (`UniqueGames.LongCodeMOO.Zeta.Truncation`).

## Hypercontractivity on `S_n`

§2.2 is formalized in `Slice.SymmetricGroup.Hypercontractivity` and
`Slice.SymmetricGroup.Theorem29`, where Theorem 2.13 is derived from Theorem 2.9 by the
paper's lifting argument.  Theorem 2.9 is TR19-141's reference [10], Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*, an external result; see those modules for what of it
is formalized.
-/

namespace UniqueGames.RichGames

open Finset
open scoped Nat
open scoped BigOperators

noncomputable section

/-! ## The pull-back and the restriction (TR19-141 §3)

For a 2-to-1 map `π : [2n] → [n]` and `x ∈ [m]^n`, the pull-back is `π⁻¹(x)_i = x_{π(i)}`, and the
restriction of `f : [m]^{2n} → ℝ` is `f|_π(x) = f(π⁻¹(x))`. -/

/-- **The pull-back** `π⁻¹(x)` of TR19-141 §3: `π⁻¹(x)_i = x_{π(i)}`. -/
def pullback {m N n : ℕ} [NeZero m] (π : Fin N → Fin n) (x : LongCodePoint m n) :
    LongCodePoint m N := fun i => x (π i)

@[simp]
theorem pullback_apply {m N n : ℕ} [NeZero m] (π : Fin N → Fin n) (x : LongCodePoint m n)
    (i : Fin N) : pullback π x i = x (π i) := rfl

/-- **The core of Lemma 1.10** (TR19-141 §1.3): the long code of `v` is a sub-code of the
long code of `u`.  `Dict_{i₀}(π⁻¹(x)) = Dict_{j₀}(x)` whenever `π(i₀) = j₀`.

This is *the* reason richness helps: the pull-back lets the verifier read a symbol of `v`'s
(virtual) long code off `u`'s long code. -/
theorem subcode_dictator {m N n : ℕ} [NeZero m] (π : Fin N → Fin n) (x : LongCodePoint m n)
    {i₀ : Fin N} {j₀ : Fin n} (h : π i₀ = j₀) : pullback π x i₀ = x j₀ := by
  rw [pullback_apply, h]

/-- **The restriction** `f|_π : [m]^n → ℝ` of TR19-141 §3. -/
def restrict {m n : ℕ} [NeZero m] (f : LongCodeRealFunc m (2 * n))
    (π : TwoToOne (Fin (2 * n)) (Fin n)) : LongCodeRealFunc m n :=
  fun x => f (pullback π.1 x)

/-! ## The pull-back distribution `ν_{2n,m}` (TR19-141 Definition 4.1) -/

/-- **`ν_{2n,m}`** (TR19-141 Definition 4.1): sample `π ∈ S_{2n,n}` and `x ∈ [m]^n` uniformly
and output `z = π⁻¹(x)`.  Written as the counting probability of that event. -/
def pullbackDist (m n : ℕ) [NeZero m] (z : LongCodePoint m (2 * n)) : ℝ :=
  ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      pullback p.1.1 p.2 = z).card : ℝ)
    / ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * (Fintype.card (LongCodePoint m n) : ℝ))

/-- **Every symbol occurs an even number of times in a pull-back.**  This is the first sentence of
the proof of TR19-141 Lemma 4.2, and the reason `ν_{2n,m}` is statistically *far* from
uniform on `[m]^{2n}`: it is supported on the points whose every symbol multiplicity is even.

The fibre of `π` over each `j` has exactly two elements. -/
theorem pullback_count_eq_two_mul {m n : ℕ} [NeZero m]
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (x : LongCodePoint m n) (s : ZMod m) :
    (univ.filter fun i : Fin (2 * n) => pullback π.1 x i = s).card
      = 2 * (univ.filter fun j : Fin n => x j = s).card := by
  classical
  have hmaps : ∀ i ∈ (univ.filter fun i : Fin (2 * n) => pullback π.1 x i = s),
      π.1 i ∈ (univ.filter fun j : Fin n => x j = s) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ j ∈ (univ.filter fun j : Fin n => x j = s),
      ((univ.filter fun i : Fin (2 * n) => pullback π.1 x i = s).filter
        fun i => π.1 i = j).card = 2 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hset : ((univ.filter fun i : Fin (2 * n) => pullback π.1 x i = s).filter
        fun i => π.1 i = j) = univ.filter fun i : Fin (2 * n) => π.1 i = j := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨-, h⟩
        refine ⟨⟨Finset.mem_univ _, ?_⟩, h⟩
        show x (π.1 i) = s
        rw [h]; exact hj.2
    rw [hset]
    exact π.2 j
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### The exact value of `ν_{2n,m}` (TR19-141 Lemma A.5)

The pull-back distribution is *constant on colour classes*, and its value there is a ratio of two
multinomial coefficients.  This is proved here by double counting, rather than by the paper's
count of perfect matchings inside each colour class. -/

/-- The numerator of `pullbackDist`: the number of pairs `(π, x)` with `π⁻¹(x) = z`. -/
def pullbackCount (m n : ℕ) [NeZero m] (z : LongCodePoint m (2 * n)) : ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      pullback p.1.1 p.2 = z).card

theorem pullbackDist_eq_count (m n : ℕ) [NeZero m] (z : LongCodePoint m (2 * n)) :
    pullbackDist m n z = (pullbackCount m n z : ℝ)
      / ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * (Fintype.card (LongCodePoint m n) : ℝ)) := rfl

/-- `pullback_count_eq_two_mul`, restated with `symbolCount`. -/
theorem symbolCount_pullback {m n : ℕ} [NeZero m] (π : TwoToOne (Fin (2 * n)) (Fin n))
    (x : LongCodePoint m n) (s : ZMod m) :
    symbolCount (pullback π.1 x) s = 2 * symbolCount x s :=
  pullback_count_eq_two_mul π x s

/-- Permuting the coordinates of `z` does not change how many pairs pull back to it. -/
theorem pullbackCount_comp_perm {m n : ℕ} [NeZero m] (σ : Equiv.Perm (Fin (2 * n)))
    (z : LongCodePoint m (2 * n)) :
    pullbackCount m n (fun i => z (σ i)) = pullbackCount m n z := by
  classical
  refine Finset.card_bij'
    (fun p _ => (⟨p.1.1 ∘ σ.symm, isDToOne_comp σ.symm.bijective p.1.2⟩, p.2))
    (fun p _ => (⟨p.1.1 ∘ σ, isDToOne_comp σ.bijective p.1.2⟩, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨π, x⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    funext i
    have := congrFun hp.2 (σ.symm i)
    simpa [pullback] using this
  · rintro ⟨π, x⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    funext i
    have := congrFun hp.2 (σ i)
    simpa [pullback] using this
  · rintro ⟨π, x⟩ _
    simp [Function.comp_assoc]
  · rintro ⟨π, x⟩ _
    simp [Function.comp_assoc]

/-- **`ν_{2n,m}` is constant on colour classes.** -/
theorem pullbackCount_eq_of_symbolCount_eq {m n : ℕ} [NeZero m]
    (z z' : LongCodePoint m (2 * n)) (h : ∀ s, symbolCount z s = symbolCount z' s) :
    pullbackCount m n z = pullbackCount m n z' := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_of_symbolCount_eq h
  have hz : (fun i => z' (σ i)) = z := funext hσ
  rw [← hz, pullbackCount_comp_perm]

/-- The pairs `(π, x)` whose pull-back has multiplicity vector `A`. -/
def pullbackClassCount (m n : ℕ) [NeZero m] (A : ZMod m → ℕ) : ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      ∀ s, symbolCount (pullback p.1.1 p.2) s = A s).card

/-- Counting the pairs `(π, x)` by `π`: for each `π` the admissible `x` form the colour class of
`A/2` in `[m]^n`. -/
theorem pullbackClassCount_eq_card_mul {m n : ℕ} [NeZero m] (A B : ZMod m → ℕ)
    (hAB : ∀ s, A s = 2 * B s) :
    pullbackClassCount m n A
      = Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) * (symbolClass m n B).card := by
  classical
  rw [pullbackClassCount, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      (∑ x : LongCodePoint m n,
          if ∀ s, symbolCount (pullback (π, (0 : LongCodePoint m n)).1.1 x) s = A s then 1 else 0)
        = (symbolClass m n B).card := by
    intro π
    rw [symbolClass, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (∀ s, symbolCount (pullback π.1 x) s = A s) ↔ (∀ s, symbolCount x s = B s) := by
      constructor
      · intro h s
        have h2 := h s
        rw [symbolCount_pullback, hAB s] at h2
        omega
      · intro h s
        rw [symbolCount_pullback, h s, hAB s]
    simp only [hiff]
  rw [Finset.sum_congr rfl fun π _ => hinner π, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Counting the same pairs by their pull-back: every point of the colour class is hit equally
often. -/
theorem pullbackClassCount_eq_mul_pullbackCount {m n : ℕ} [NeZero m]
    (z : LongCodePoint m (2 * n)) :
    pullbackClassCount m n (symbolCount z)
      = (symbolClass m (2 * n) (symbolCount z)).card * pullbackCount m n z := by
  classical
  have hmaps : ∀ p ∈ (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      ∀ s, symbolCount (pullback p.1.1 p.2) s = symbolCount z s),
      pullback p.1.1 p.2 ∈ symbolClass m (2 * n) (symbolCount z) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact mem_symbolClass.2 hp.2
  rw [pullbackClassCount, Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ z' ∈ symbolClass m (2 * n) (symbolCount z),
      ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          ∀ s, symbolCount (pullback p.1.1 p.2) s = symbolCount z s).filter
        fun p => pullback p.1.1 p.2 = z').card = pullbackCount m n z := by
    intro z' hz'
    have hz'c : ∀ s, symbolCount z' s = symbolCount z s := mem_symbolClass.1 hz'
    have hset : ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
        ∀ s, symbolCount (pullback p.1.1 p.2) s = symbolCount z s).filter
          fun p => pullback p.1.1 p.2 = z')
        = univ.filter fun p => pullback p.1.1 p.2 = z' := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, -⟩, h⟩; exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨-, h⟩
        exact ⟨⟨Finset.mem_univ _, fun s => by rw [h]; exact hz'c s⟩, h⟩
    rw [hset]
    exact pullbackCount_eq_of_symbolCount_eq z' z hz'c
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- **TR19-141 Lemma A.5, in the form Lemma 4.2 uses it.**  The pull-back count of `z` times
the size of its colour class is the number of 2-to-1 maps times the size of the *halved* colour
class in `[m]^n`. -/
theorem pullbackCount_mul_card_symbolClass {m n : ℕ} [NeZero m] (z : LongCodePoint m (2 * n))
    (B : ZMod m → ℕ) (hB : ∀ s, symbolCount z s = 2 * B s) :
    pullbackCount m n z * (symbolClass m (2 * n) (symbolCount z)).card
      = Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) * (symbolClass m n B).card := by
  rw [← pullbackClassCount_eq_card_mul (symbolCount z) B hB,
    pullbackClassCount_eq_mul_pullbackCount z, mul_comm]

/-! ### `ν_{2n,m}` in closed form -/

theorem card_longCodePoint (m n : ℕ) [NeZero m] :
    Fintype.card (LongCodePoint m n) = m ^ n := by
  classical
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Off the even-multiplicity support, `ν_{2n,m}` vanishes: the first sentence of the proof of
TR19-141 Lemma 4.2. -/
theorem pullbackCount_eq_zero_of_odd {m n : ℕ} [NeZero m] (z : LongCodePoint m (2 * n))
    (s : ZMod m) (hs : ¬ 2 ∣ symbolCount z s) : pullbackCount m n z = 0 := by
  classical
  rw [pullbackCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨π, x⟩ hp
  rw [Finset.mem_filter] at hp
  exact hs ⟨symbolCount x s, by rw [← hp.2]; exact symbolCount_pullback π x s⟩

theorem pullbackDist_eq_zero_of_odd {m n : ℕ} [NeZero m] (z : LongCodePoint m (2 * n))
    (s : ZMod m) (hs : ¬ 2 ∣ symbolCount z s) : pullbackDist m n z = 0 := by
  rw [pullbackDist_eq_count, pullbackCount_eq_zero_of_odd z s hs]
  simp

/-- The size of a colour class, as a real number: `N! / ∏_s A_s!`. -/
theorem card_symbolClass_eq_div {m N : ℕ} [NeZero m] (A : ZMod m → ℕ)
    (hA : ∑ s : ZMod m, A s = N) :
    ((symbolClass m N A).card : ℝ) = (N ! : ℝ) / ∏ s : ZMod m, ((A s)! : ℝ) := by
  have hpos : (0 : ℝ) < ∏ s : ZMod m, ((A s)! : ℝ) :=
    Finset.prod_pos fun s _ => by exact_mod_cast (A s).factorial_pos
  rw [eq_div_iff (ne_of_gt hpos)]
  have := card_symbolClass_mul_prod_factorial (m := m) N A hA
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) this

/-- `ν_{2n,m}(z)` as a ratio of colour-class sizes. -/
theorem pullbackDist_eq_card_ratio {m n : ℕ} [NeZero m] (z : LongCodePoint m (2 * n))
    (B : ZMod m → ℕ) (hB : ∀ s, symbolCount z s = 2 * B s) :
    pullbackDist m n z
      = ((symbolClass m n B).card : ℝ)
          / (((symbolClass m (2 * n) (symbolCount z)).card : ℝ) * (m : ℝ) ^ n) := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc₁ : (0 : ℝ) < ((symbolClass m (2 * n) (symbolCount z)).card : ℝ) := by
    have : z ∈ symbolClass m (2 * n) (symbolCount z) := mem_symbolClass.2 fun s => rfl
    exact_mod_cast Finset.card_pos.2 ⟨z, this⟩
  have hm : (0 : ℝ) < (m : ℝ) ^ n := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hkey := pullbackCount_mul_card_symbolClass z B hB
  have hkeyR : (pullbackCount m n z : ℝ) * ((symbolClass m (2 * n) (symbolCount z)).card : ℝ)
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * ((symbolClass m n B).card : ℝ) := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hkey
  rw [pullbackDist_eq_count, card_longCodePoint]
  push_cast
  rw [div_eq_div_iff (mul_pos hS hm).ne' (mul_pos hc₁ hm).ne']
  linear_combination ((m : ℝ) ^ n) * hkeyR

/-- **`ν_{2n,m}(z)` in closed form** (the displayed formula in the proof of TR19-141
Lemma 4.2, combined with Lemma A.5).  With `a_s = 2 b_s` the multiplicities of `z`,
`ν(z) = m^{-n} · (n! ∏_s (2b_s)!) / ((2n)! ∏_s b_s!)`. -/
theorem pullbackDist_eq_factorial_ratio {m n : ℕ} [NeZero m] (z : LongCodePoint m (2 * n))
    (B : ZMod m → ℕ) (hB : ∀ s, symbolCount z s = 2 * B s) :
    pullbackDist m n z
      = ((n ! : ℝ) * ∏ s : ZMod m, (((2 * B s))! : ℝ))
          / (((2 * n)! : ℝ) * ∏ s : ZMod m, ((B s)! : ℝ)) / (m : ℝ) ^ n := by
  classical
  have hsumA : ∑ s : ZMod m, symbolCount z s = 2 * n := sum_symbolCount z
  have hsumB : ∑ s : ZMod m, B s = n := by
    have : ∑ s : ZMod m, 2 * B s = 2 * n := by
      rw [← hsumA]; exact Finset.sum_congr rfl fun s _ => (hB s).symm
    rw [← Finset.mul_sum] at this
    omega
  have hA2 : ∑ s : ZMod m, 2 * B s = 2 * n := by rw [← Finset.mul_sum, hsumB]
  have hAeq : (fun s => symbolCount z s) = fun s => 2 * B s := funext hB
  have h1 : ((symbolClass m n B).card : ℝ) = (n ! : ℝ) / ∏ s : ZMod m, ((B s)! : ℝ) :=
    card_symbolClass_eq_div B hsumB
  have h2 : ((symbolClass m (2 * n) (symbolCount z)).card : ℝ)
      = ((2 * n)! : ℝ) / ∏ s : ZMod m, (((2 * B s))! : ℝ) := by
    rw [show (symbolCount z) = fun s => 2 * B s from hAeq]
    exact card_symbolClass_eq_div (fun s => 2 * B s) hA2
  have hpB : (0 : ℝ) < ∏ s : ZMod m, ((B s)! : ℝ) :=
    Finset.prod_pos fun s _ => by exact_mod_cast (B s).factorial_pos
  have hpA : (0 : ℝ) < ∏ s : ZMod m, (((2 * B s))! : ℝ) :=
    Finset.prod_pos fun s _ => by exact_mod_cast (2 * B s).factorial_pos
  have hfn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  have hf2n : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast (2 * n).factorial_pos
  rw [pullbackDist_eq_card_ratio z B hB, h1, h2]
  field_simp

/-- **`K`-roughly balanced points** (TR19-141 Lemma 4.2): every symbol occurs
`2n/m ± √(K log m · n/m)` times. -/
def IsRoughlyBalanced (m n : ℕ) [NeZero m] (K : ℝ) (z : LongCodePoint m (2 * n)) : Prop :=
  ∀ s : ZMod m,
    |((univ.filter fun i : Fin (2 * n) => z i = s).card : ℝ) - 2 * n / m|
      ≤ Real.sqrt (K * Real.log m * (n / m))

theorem isRoughlyBalanced_iff {m n : ℕ} [NeZero m] {K : ℝ} {z : LongCodePoint m (2 * n)} :
    IsRoughlyBalanced m n K z ↔
      ∀ s : ZMod m, |(symbolCount z s : ℝ) - 2 * n / m|
        ≤ Real.sqrt (K * Real.log m * (n / m)) := Iff.rfl

/-- Doubling every coordinate embeds the colour class of `b` in `[m]^n` into the colour class of
`2b` in `[m]^{2n}`. -/
theorem card_symbolClass_le_card_symbolClass_two_mul {m n : ℕ} [NeZero m] (B : ZMod m → ℕ) :
    (symbolClass m n B).card ≤ (symbolClass m (2 * n) fun s => 2 * B s).card := by
  classical
  obtain ⟨π⟩ := (inferInstance : Nonempty (TwoToOne (Fin (2 * n)) (Fin n)))
  have hsurj : Function.Surjective π.1 := by
    intro j
    have hne : (univ.filter fun i : Fin (2 * n) => π.1 i = j).Nonempty := by
      rw [← Finset.card_pos, π.2 j]; norm_num
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  refine Finset.card_le_card_of_injOn (fun x => pullback π.1 x) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, mem_symbolClass] at hx ⊢
    intro s
    rw [symbolCount_pullback, hx s]
  · intro x _ y _ hxy
    funext j
    obtain ⟨i, rfl⟩ := hsurj j
    exact congrFun hxy i

/-- The multinomial ratio of TR19-141 Lemma 4.2 is at most `1`: `ν_{2n,m}` never exceeds the
uniform measure by more than the size of the colour class.  (Used for the small-`n` regime, where
the Stirling estimate of Lemma A.4 has nothing to say.) -/
theorem factorialRatio_le_one {m : ℕ} [NeZero m] (n : ℕ) (B : ZMod m → ℕ)
    (hB : ∑ s : ZMod m, B s = n) :
    ((n ! : ℝ) * ∏ s : ZMod m, (((2 * B s))! : ℝ))
        / (((2 * n)! : ℝ) * ∏ s : ZMod m, ((B s)! : ℝ)) ≤ 1 := by
  classical
  have hA2 : ∑ s : ZMod m, 2 * B s = 2 * n := by rw [← Finset.mul_sum, hB]
  have h1 : ((symbolClass m n B).card : ℝ) = (n ! : ℝ) / ∏ s : ZMod m, ((B s)! : ℝ) :=
    card_symbolClass_eq_div B hB
  have h2 : ((symbolClass m (2 * n) fun s => 2 * B s).card : ℝ)
      = ((2 * n)! : ℝ) / ∏ s : ZMod m, (((2 * B s))! : ℝ) :=
    card_symbolClass_eq_div (fun s => 2 * B s) hA2
  have hpB : (0 : ℝ) < ∏ s : ZMod m, ((B s)! : ℝ) :=
    Finset.prod_pos fun s _ => by exact_mod_cast (B s).factorial_pos
  have hpA : (0 : ℝ) < ∏ s : ZMod m, (((2 * B s))! : ℝ) :=
    Finset.prod_pos fun s _ => by exact_mod_cast (2 * B s).factorial_pos
  have hfn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  have hf2n : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast (2 * n).factorial_pos
  have hle : ((symbolClass m n B).card : ℝ)
      ≤ ((symbolClass m (2 * n) fun s => 2 * B s).card : ℝ) := by
    exact_mod_cast card_symbolClass_le_card_symbolClass_two_mul (m := m) (n := n) B
  rw [h1, h2] at hle
  rw [div_le_one (by positivity)]
  exact (div_le_div_iff₀ hpB hpA).1 hle

/-- A balanced multiplicity vector with a *zero* entry forces `n` to be bounded by the constant
`K m log m / 4`: this is the regime in which the Stirling estimate has nothing to say, and where
`factorialRatio_le_one` takes over. -/
theorem le_of_balanced_of_eq_zero {m : ℕ} [NeZero m] {K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    {B : ZMod m → ℕ} (hn : 1 ≤ n) {s : ZMod m} (hs : B s = 0)
    (hbal : |2 * (B s : ℝ) - 2 * n / m| ≤ Real.sqrt (K * Real.log m * (n / m))) :
    4 * (n : ℝ) ≤ K * Real.log m * m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le one_pos hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hu : (0 : ℝ) < (n : ℝ) / m := div_pos hn0 hm0
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  have harg : (0 : ℝ) ≤ K * Real.log m * ((n : ℝ) / m) := by positivity
  have habs : 2 * ((n : ℝ) / m) ≤ Real.sqrt (K * Real.log m * ((n : ℝ) / m)) := by
    have h0 : 2 * (B s : ℝ) - 2 * n / m = -(2 * ((n : ℝ) / m)) := by
      rw [hs]; push_cast; ring
    rw [h0, abs_neg, abs_of_nonneg (by positivity)] at hbal
    exact hbal
  have hsq := Real.sq_sqrt harg
  have hsqrt_nonneg := Real.sqrt_nonneg (K * Real.log m * ((n : ℝ) / m))
  have hstep : (2 * ((n : ℝ) / m)) ^ 2 ≤ K * Real.log m * ((n : ℝ) / m) := by
    nlinarith [habs, hsq, hsqrt_nonneg, hu]
  have h4u : 4 * ((n : ℝ) / m) ≤ K * Real.log m := by nlinarith [hstep, hu]
  have := mul_le_mul_of_nonneg_right h4u (le_of_lt hm0)
  calc 4 * (n : ℝ) = 4 * ((n : ℝ) / m) * m := by field_simp
    _ ≤ K * Real.log m * m := this

/-- **TR19-141 Lemma A.4**, in the shape the proof of Lemma 4.2 uses it: for multiplicities
`b_s` that are within `√(K log m · n/m)/2` of `n/m`, the ratio of the two multinomial
coefficients

`(n choose b_0,…,b_{m-1}) / (2n choose 2b_0,…,2b_{m-1}) = n! ∏ (2b_s)! / ((2n)! ∏ b_s!)`

is at most `C(K, m) · m^{-n}`.

The constant is uniform in `n`: the paper's "for large enough `n`" is absorbed by enlarging `C`,
since for `n` below the threshold `K m log m / 4` the ratio is at most `1 ≤ C m^{-n}` once
`C ≥ m^{n₀}` (`factorialRatio_le_one`, `le_of_balanced_of_eq_zero`).

The two analytic ingredients, Stirling's formula and convexity, are `factorialRatio_le_prod` and
`prod_pow_le_exp` of `UniqueGames.RichGames.StirlingRatio`. -/
theorem factorialRatio_le_of_balanced (m : ℕ) [NeZero m] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ B : ZMod m → ℕ, ∑ s : ZMod m, B s = n →
      (∀ s : ZMod m, |2 * (B s : ℝ) - 2 * n / m| ≤ Real.sqrt (K * Real.log m * (n / m))) →
      ((n ! : ℝ) * ∏ s : ZMod m, (((2 * B s))! : ℝ))
          / (((2 * n)! : ℝ) * ∏ s : ZMod m, ((B s)! : ℝ))
        ≤ C * (m : ℝ) ^ (-(n : ℤ)) := by
  classical
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le one_pos hm1
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hcard : Fintype.card (ZMod m) = m := ZMod.card m
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (K * Real.log m * m / 4)
  refine ⟨max (Real.exp 1 ^ (m + 1) * 2 ^ m * Real.exp ((m : ℝ) * K * Real.log m / 4))
    ((m : ℝ) ^ N₀), lt_max_of_lt_left (by positivity), ?_⟩
  intro n B hsum hbal
  have hzpow : (m : ℝ) ^ (-(n : ℤ)) = 1 / (m : ℝ) ^ n := by
    rw [zpow_neg, ← zpow_natCast (m : ℝ) n]
    rw [one_div]
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  by_cases hz : ∃ s : ZMod m, B s = 0
  · -- Small `n`: the ratio is at most `1`, and `m^n ≤ m^{N₀} ≤ C`.
    obtain ⟨s, hs⟩ := hz
    have hnN : n ≤ N₀ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Nat.zero_le _
      · have h4 := le_of_balanced_of_eq_zero (le_of_lt hK) hn hs (hbal s)
        have : (n : ℝ) ≤ (N₀ : ℝ) := by linarith
        exact_mod_cast this
    have hpow : (m : ℝ) ^ n ≤ (m : ℝ) ^ N₀ := pow_le_pow_right₀ hm1 hnN
    refine (factorialRatio_le_one n B hsum).trans ?_
    rw [hzpow]
    have hmax : (m : ℝ) ^ N₀ ≤ max (Real.exp 1 ^ (m + 1) * 2 ^ m
        * Real.exp ((m : ℝ) * K * Real.log m / 4)) ((m : ℝ) ^ N₀) := le_max_right _ _
    calc (1 : ℝ) = (m : ℝ) ^ n / (m : ℝ) ^ n := by field_simp
      _ ≤ max (Real.exp 1 ^ (m + 1) * 2 ^ m * Real.exp ((m : ℝ) * K * Real.log m / 4))
            ((m : ℝ) ^ N₀) * (1 / (m : ℝ) ^ n) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hpow.trans hmax) (by positivity)
  · -- The main regime.
    push Not at hz
    have hb : ∀ s : ZMod m, 1 ≤ B s := fun s => Nat.one_le_iff_ne_zero.2 (hz s)
    have hn : 1 ≤ n := by
      by_contra hcon
      have hn0 : n = 0 := by omega
      have : ∑ s : ZMod m, B s = 0 := by rw [hsum, hn0]
      have hpos : 0 < ∑ s : ZMod m, B s := by
        obtain ⟨s⟩ : Nonempty (ZMod m) := inferInstance
        exact lt_of_lt_of_le (hb s) (Finset.single_le_sum (f := B)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ s))
      omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hstir := factorialRatio_le_prod B n hn hb hsum
    rw [hcard] at hstir
    have hent := prod_pow_le_exp B n hn hsum
    rw [hcard] at hent
    -- the balance hypothesis controls the exponent
    have harg : (0 : ℝ) ≤ K * Real.log m * ((n : ℝ) / m) := by positivity
    have hsq : ∀ s : ZMod m, ((B s : ℝ) - (n : ℝ) / m) ^ 2
        ≤ K * Real.log m * ((n : ℝ) / m) / 4 := by
      intro s
      have h := hbal s
      have h2 : |2 * ((B s : ℝ) - (n : ℝ) / m)| ≤ Real.sqrt (K * Real.log m * ((n : ℝ) / m)) := by
        have heq : 2 * ((B s : ℝ) - (n : ℝ) / m) = 2 * (B s : ℝ) - 2 * n / m := by ring
        rw [heq]
        exact h
      have h3 : (2 * ((B s : ℝ) - (n : ℝ) / m)) ^ 2 ≤ K * Real.log m * ((n : ℝ) / m) := by
        have hs2 := Real.sq_sqrt harg
        have habs2 := sq_abs (2 * ((B s : ℝ) - (n : ℝ) / m))
        nlinarith [h2, abs_nonneg (2 * ((B s : ℝ) - (n : ℝ) / m)),
          Real.sqrt_nonneg (K * Real.log m * ((n : ℝ) / m))]
      nlinarith [h3]
    have hsum2 : ∑ s : ZMod m, ((B s : ℝ) - (n : ℝ) / m) ^ 2
        ≤ (m : ℝ) * (K * Real.log m * ((n : ℝ) / m) / 4) := by
      calc ∑ s : ZMod m, ((B s : ℝ) - (n : ℝ) / m) ^ 2
          ≤ ∑ _s : ZMod m, K * Real.log m * ((n : ℝ) / m) / 4 :=
            Finset.sum_le_sum fun s _ => hsq s
        _ = (m : ℝ) * (K * Real.log m * ((n : ℝ) / m) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hexp : ((m : ℝ) / (n : ℝ)) * ∑ s : ZMod m, ((B s : ℝ) - (n : ℝ) / m) ^ 2
        ≤ (m : ℝ) * K * Real.log m / 4 := by
      calc ((m : ℝ) / (n : ℝ)) * ∑ s : ZMod m, ((B s : ℝ) - (n : ℝ) / m) ^ 2
          ≤ ((m : ℝ) / (n : ℝ)) * ((m : ℝ) * (K * Real.log m * ((n : ℝ) / m) / 4)) := by
            exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = (m : ℝ) * K * Real.log m / 4 := by
            field_simp
            try ring
    have hPn : (∏ s : ZMod m, (B s : ℝ) ^ (B s)) / (n : ℝ) ^ n
        ≤ Real.exp ((m : ℝ) * K * Real.log m / 4) / (m : ℝ) ^ n := by
      rw [le_div_iff₀ hmn]
      have h1 : (∏ s : ZMod m, (B s : ℝ) ^ (B s)) / (n : ℝ) ^ n * (m : ℝ) ^ n
          = (∏ s : ZMod m, (B s : ℝ) ^ (B s)) * (m : ℝ) ^ n / (n : ℝ) ^ n := by ring
      rw [h1]
      exact hent.trans (Real.exp_le_exp.2 hexp)
    rw [hzpow]
    calc ((n ! : ℝ) * ∏ s : ZMod m, (((2 * B s))! : ℝ))
          / (((2 * n)! : ℝ) * ∏ s : ZMod m, ((B s)! : ℝ))
        ≤ (Real.exp 1 ^ (m + 1) * 2 ^ m) * (∏ s : ZMod m, (B s : ℝ) ^ (B s)) / (n : ℝ) ^ n :=
          hstir
      _ = (Real.exp 1 ^ (m + 1) * 2 ^ m)
            * ((∏ s : ZMod m, (B s : ℝ) ^ (B s)) / (n : ℝ) ^ n) := by ring
      _ ≤ (Real.exp 1 ^ (m + 1) * 2 ^ m)
            * (Real.exp ((m : ℝ) * K * Real.log m / 4) / (m : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hPn (by positivity)
      _ = (Real.exp 1 ^ (m + 1) * 2 ^ m * Real.exp ((m : ℝ) * K * Real.log m / 4))
            * (1 / (m : ℝ) ^ n) := by ring
      _ ≤ max (Real.exp 1 ^ (m + 1) * 2 ^ m * Real.exp ((m : ℝ) * K * Real.log m / 4))
            ((m : ℝ) ^ N₀) * (1 / (m : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **TR19-141 Lemma 4.2.**  On a `K`-roughly balanced point, the pull-back distribution is
at most a constant (depending only on `K` and `m`) times the uniform distribution.

This is what makes the relaxed sub-code covering property of Lemma 1.10 usable.

The combinatorial content — that `ν_{2n,m}` is supported on even multiplicities and is there a
ratio of two multinomial coefficients — is proved above (`pullbackDist_eq_zero_of_odd`,
`pullbackDist_eq_factorial_ratio`); the arithmetic estimate is
`factorialRatio_le_of_balanced`. -/
theorem pullbackDist_le_uniform (m : ℕ) [NeZero m] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z : LongCodePoint m (2 * n),
      IsRoughlyBalanced m n K z → pullbackDist m n z ≤ C * (m : ℝ) ^ (-(2 * n : ℤ)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := factorialRatio_le_of_balanced m K hK
  refine ⟨C, hC, ?_⟩
  intro n z hz
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hev : ∀ s : ZMod m, 2 ∣ symbolCount z s
  · refine ?_
    set B : ZMod m → ℕ := fun s => symbolCount z s / 2 with hBdef
    have hB : ∀ s, symbolCount z s = 2 * B s := by
      intro s
      obtain ⟨k, hk⟩ := hev s
      simp [hBdef, hk]
    have hsumB : ∑ s : ZMod m, B s = n := by
      have h2 : ∑ s : ZMod m, 2 * B s = 2 * n := by
        rw [← sum_symbolCount z]
        exact Finset.sum_congr rfl fun s _ => (hB s).symm
      rw [← Finset.mul_sum] at h2
      omega
    have hbal : ∀ s : ZMod m,
        |2 * (B s : ℝ) - 2 * n / m| ≤ Real.sqrt (K * Real.log m * (n / m)) := by
      intro s
      have h1 := isRoughlyBalanced_iff.1 hz s
      have h2 : ((symbolCount z s : ℕ) : ℝ) = 2 * (B s : ℝ) := by
        rw [hB s]; push_cast; ring
      rwa [h2] at h1
    have hratio := hbound n B hsumB hbal
    have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
    rw [pullbackDist_eq_factorial_ratio z B hB, div_le_iff₀ hmn]
    have hsplit : C * (m : ℝ) ^ (-(2 * n : ℤ)) * (m : ℝ) ^ n = C * (m : ℝ) ^ (-(n : ℤ)) := by
      rw [mul_assoc, ← zpow_natCast (m : ℝ) n, ← zpow_add₀ hm0.ne']
      congr 2
      ring
    rw [hsplit]
    exact hratio
  · push Not at hev
    obtain ⟨s, hs⟩ := hev
    rw [pullbackDist_eq_zero_of_odd z s hs]
    have : (0 : ℝ) < (m : ℝ) ^ (-(2 * n : ℤ)) := zpow_pos hm0 _
    nlinarith

/-! ### From `ν_{2n,m}` to influences (TR19-141 Lemmas 4.4 and 4.6) -/

/-- **TR19-141 Lemma 4.4.**  For a non-negative `h` supported on the `K`-roughly balanced
points, the `ν_{2n,m}`-expectation of `h` is at most `C(K, m)` times its uniform expectation.

The paper calls this an immediate consequence of Lemma 4.2, and so it is: the constant is the same
one. -/
theorem expectation_pullbackDist_le (m : ℕ) [NeZero m] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ h : LongCodeRealFunc m (2 * n),
      (∀ z, 0 ≤ h z) → (∀ z, ¬ IsRoughlyBalanced m n K z → h z = 0) →
      (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * h z)
        ≤ C * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
  classical
  obtain ⟨C, hC, hb⟩ := pullbackDist_le_uniform m K hK
  refine ⟨C, hC, ?_⟩
  intro n h hpos hsupp
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have key : ∀ z : LongCodePoint m (2 * n),
      pullbackDist m n z * h z ≤ (C * (m : ℝ) ^ (-(2 * n : ℤ))) * h z := by
    intro z
    by_cases hz : IsRoughlyBalanced m n K z
    · exact mul_le_mul_of_nonneg_right (hb n z hz) (hpos z)
    · rw [hsupp z hz, mul_zero, mul_zero]
  have hzpow : (m : ℝ) ^ (-(2 * n : ℤ)) = 1 / (m : ℝ) ^ (2 * n) := by
    rw [zpow_neg, ← zpow_natCast (m : ℝ) (2 * n)]
    push_cast
    rw [one_div]
  calc (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * h z)
      ≤ ∑ z : LongCodePoint m (2 * n), (C * (m : ℝ) ^ (-(2 * n : ℤ))) * h z :=
        Finset.sum_le_sum fun z _ => key z
    _ = C * (m : ℝ) ^ (-(2 * n : ℤ)) * ∑ z : LongCodePoint m (2 * n), h z := by
        rw [← Finset.mul_sum]
    _ = C * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
        rw [hzpow]; ring



/-! ## The Main Analytic Lemma (TR19-141 §3) -/

/-- The fraction of 2-to-1 maps `π` for which the restriction `f|_π` has an influential coordinate
`j` none of whose two `f`-preimages is degree-`d` influential. -/
def badRestrictionFraction {m : ℕ} [NeZero m] (n : ℕ) (d : ℕ) (δ τ : ℝ)
    (f : LongCodeRealFunc m (2 * n)) : ℝ :=
  ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
        ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
    / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)

/-- `badRestrictionFraction` is monotone in the influence threshold `τ`: lowering `τ` shrinks the
set of `π` that count as bad. -/
theorem badRestrictionFraction_mono {m : ℕ} [NeZero m] (n : ℕ) (d : ℕ) (δ : ℝ) {τ τ' : ℝ}
    (hτ : τ ≤ τ') (f : LongCodeRealFunc m (2 * n)) :
    badRestrictionFraction n d δ τ f ≤ badRestrictionFraction n d δ τ' f := by
  classical
  have hS : (0 : ℝ) ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hS
  have hsub : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ)
      ⊆ univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ' := by
    intro π hπ
    obtain ⟨j, hj, hi⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, hj, fun i h => (hi i h).trans hτ⟩⟩
  exact_mod_cast Finset.card_le_card hsub

-- Lemmas 3.1 and 3.2 are stated and proved in `UniqueGames.RichGames.MainAnalytic`.

end

end UniqueGames.RichGames
