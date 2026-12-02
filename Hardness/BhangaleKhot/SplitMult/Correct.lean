import Hardness.BhangaleKhot.SplitMult.Defs
import Hardness.BhangaleKhot.Soundness

/-!
# Correctness of the encoded Bhangale–Khot split `bkSplitMult`

For an encoded `2`-to-`1` XOR game (`XorPairShape Q ell`) the computable split
`bkSplitMult Q` of `Hardness.BhangaleKhot.SplitMult.Defs` is

* a Unique Game (`bkSplitMult_isUniqueGame`);
* strongly complete at half the mass: `StrongYesA Q δ` gives strong value `≥ (1 - δ)/2`
  (`bkSplitMult_completeness`);
* sound up to a factor `2`: every assignment of the split is matched by an assignment of `Q`
  with at least half its value (`bkSplitMult_soundness`).

The last section packages these as maps between promise problems: `bkSplitMult_yes` sends
`SplitSrcYes ell δ` to `UGStrongYes δ`, and `bkSplitMult_no` sends `SplitSrcNo ell γ` to `UGNo γ`.

This is the encoded analogue of the split game `Hardness.BhangaleKhot.splitGame` and of its
completeness and soundness (modules `Hardness.BhangaleKhot.Completeness` and
`Hardness.BhangaleKhot.Soundness`).  The bit-level facts (`par_ins`, `del_ins`, `ins_par_del`,
`ins_lt`, `par_xor`, `par_comm`, `card_par_true`) are proved in general first.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS

open scoped BigOperators

/-! ## Parity -/

theorem parAux_zero_right (f x : ℕ) : parAux f x 0 = false := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    unfold parAux
    split_ifs
    · rfl
    · simp [ih]

theorem parAux_zero_left (f σ : ℕ) : parAux f 0 σ = false := by
  cases f <;> simp [parAux]

theorem lt_two_pow_div_two {x f : ℕ} (h : x < 2 ^ (f + 1)) : x / 2 < 2 ^ f := by
  rw [pow_succ] at h
  omega

/-- Linearity of the parity in the second argument. -/
theorem parAux_xor (f x σ τ : ℕ) :
    parAux f x (σ ^^^ τ) = xor (parAux f x σ) (parAux f x τ) := by
  induction f generalizing x σ τ with
  | zero => rfl
  | succ f ih =>
    unfold parAux
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, if_neg hx, if_neg hx, Nat.xor_div_two, ih, Nat.xor_mod_two_eq]
      have hσ := Nat.mod_two_eq_zero_or_one σ
      have hτ := Nat.mod_two_eq_zero_or_one τ
      have hx2 := Nat.mod_two_eq_zero_or_one x
      rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;> rcases hx2 with hx2 | hx2 <;>
        simp [hσ, hτ, hx2, Nat.add_mod]

/-- Flipping a clear bit `p` of `σ` flips the parity by bit `p` of `x`. -/
theorem parAux_add_two_pow (f x σ p : ℕ) (hx : x < 2 ^ f) (hσ : σ.testBit p = false) :
    parAux f x (σ + 2 ^ p) = xor (parAux f x σ) (x.testBit p) := by
  induction f generalizing x σ p with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    simp [parAux, Nat.zero_testBit]
  | succ f ih =>
    unfold parAux
    by_cases hx0 : x = 0
    · simp [hx0, Nat.zero_testBit]
    · rw [if_neg hx0, if_neg hx0]
      cases p with
      | zero =>
        rw [Nat.testBit_zero] at hσ
        have hσ2 : σ % 2 = 0 := by simpa using hσ
        have h1 : (σ + 2 ^ 0) / 2 = σ / 2 := by omega
        have h2 : (σ + 2 ^ 0) % 2 = 1 := by omega
        rw [h1, h2, Nat.testBit_zero, hσ2]
        cases parAux f (x / 2) (σ / 2) <;> simp
      | succ q =>
        have h1 : (σ + 2 ^ (q + 1)) / 2 = σ / 2 + 2 ^ q := by rw [pow_succ]; omega
        have h2 : (σ + 2 ^ (q + 1)) % 2 = σ % 2 := by rw [pow_succ]; omega
        rw [Nat.testBit_succ] at hσ ⊢
        rw [h1, h2, ih (x / 2) (σ / 2) q (lt_two_pow_div_two hx) hσ, Bool.xor_assoc]

/-- Symmetry of the parity, fuel-independently. -/
theorem parAux_comm (f g x σ : ℕ) (hx : x < 2 ^ f) (hσ : σ < 2 ^ g) :
    parAux f x σ = parAux g σ x := by
  induction f generalizing g x σ with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    rw [parAux_zero_right, parAux_zero_left]
  | succ f ih =>
    by_cases hx0 : x = 0
    · subst hx0; rw [parAux_zero_right, parAux_zero_left]
    by_cases hσ0 : σ = 0
    · subst hσ0; rw [parAux_zero_right, parAux_zero_left]
    cases g with
    | zero => exact absurd (by simpa using hσ) hσ0
    | succ g =>
      unfold parAux
      rw [if_neg hx0, if_neg hσ0, ih g (x / 2) (σ / 2) (lt_two_pow_div_two hx)
        (lt_two_pow_div_two hσ)]
      simp only [and_comm]

theorem par_xor (x σ τ : ℕ) : par x (σ ^^^ τ) = xor (par x σ) (par x τ) :=
  parAux_xor _ _ _ _

theorem par_comm (x σ : ℕ) : par x σ = par σ x :=
  parAux_comm _ _ _ _ Nat.lt_two_pow_self Nat.lt_two_pow_self

@[simp] theorem par_zero_left (σ : ℕ) : par 0 σ = false := rfl

theorem par_add_two_pow {x σ p : ℕ} (hσ : σ.testBit p = false) :
    par x (σ + 2 ^ p) = xor (par x σ) (x.testBit p) :=
  parAux_add_two_pow _ _ _ _ Nat.lt_two_pow_self hσ

/-! ## The lowest set bit -/

theorem testBit_lowBitAux (f x : ℕ) (hx : x ≠ 0) (hf : x ≤ f) :
    x.testBit (lowBitAux f x) = true := by
  induction f generalizing x with
  | zero => omega
  | succ f ih =>
    unfold lowBitAux
    rw [if_neg hx]
    split_ifs with h
    · rw [Nat.testBit_zero]; simpa using h
    · rw [Nat.testBit_succ]
      exact ih (x / 2) (by omega) (by omega)

theorem testBit_lowBit {x : ℕ} (hx : x ≠ 0) : x.testBit (lowBit x) = true :=
  testBit_lowBitAux x x hx le_rfl

theorem lowBit_zero : lowBit 0 = 0 := rfl

theorem lowBit_lt {x ell : ℕ} (hx : x < 2 ^ ell) (hell : 1 ≤ ell) : lowBit x < ell := by
  by_cases h0 : x = 0
  · subst h0; rw [lowBit_zero]; omega
  · have h := Nat.ge_two_pow_of_testBit (testBit_lowBit h0)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h hx)

/-! ## Inserting and deleting a bit -/

theorem insZero_eq (p i : ℕ) : insZero p i = i / 2 ^ p * (2 * 2 ^ p) + i % 2 ^ p := by
  rw [insZero, pow_succ, mul_comm (2 ^ p) 2]

theorem delBit_eq (p σ : ℕ) : delBit p σ = σ / (2 * 2 ^ p) * 2 ^ p + σ % 2 ^ p := by
  rw [delBit, pow_succ, mul_comm (2 ^ p) 2]

/-- `(a * P + r) / P = a` and `% P = r` for `r < P`. -/
theorem mul_add_div_mod {a r P : ℕ} (hr : r < P) : (a * P + r) / P = a ∧ (a * P + r) % P = r := by
  have hP : 0 < P := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem testBit_insZero (p i : ℕ) : (insZero p i).testBit p = false := by
  have hP : 0 < 2 ^ p := by positivity
  rw [Nat.testBit_eq_decide_div_mod_eq, insZero_eq]
  have h : i / 2 ^ p * (2 * 2 ^ p) + i % 2 ^ p = (i / 2 ^ p * 2) * 2 ^ p + i % 2 ^ p := by ring
  rw [h, (mul_add_div_mod (Nat.mod_lt i hP)).1]
  simp

theorem delBit_insZero_add (p i c : ℕ) (hc : c = 0 ∨ c = 2 ^ p) :
    delBit p (insZero p i + c) = i := by
  have hP : 0 < 2 ^ p := by positivity
  have hr := Nat.mod_lt i hP
  have hrc : i % 2 ^ p + c < 2 * 2 ^ p := by omega
  rw [delBit_eq, insZero_eq, add_assoc, (mul_add_div_mod hrc).1]
  have h : i / 2 ^ p * (2 * 2 ^ p) + (i % 2 ^ p + c) = (i / 2 ^ p * 2 + c / 2 ^ p) * 2 ^ p
      + i % 2 ^ p := by
    rcases hc with rfl | rfl
    · simp; ring
    · rw [Nat.div_self hP]; ring
  rw [h, (mul_add_div_mod hr).2]
  exact Nat.div_add_mod' i (2 ^ p)

theorem insZero_delBit (p σ : ℕ) :
    insZero p (delBit p σ) + (if σ.testBit p then 2 ^ p else 0) = σ := by
  have hP : 0 < 2 ^ p := by positivity
  have hr := Nat.mod_lt σ hP
  have e1 : (σ / (2 * 2 ^ p) * 2 ^ p + σ % 2 ^ p) / 2 ^ p = σ / (2 * 2 ^ p) :=
    (mul_add_div_mod hr).1
  have e2 : (σ / (2 * 2 ^ p) * 2 ^ p + σ % 2 ^ p) % 2 ^ p = σ % 2 ^ p :=
    (mul_add_div_mod hr).2
  rw [insZero_eq, delBit_eq, e1, e2, Nat.testBit_eq_decide_div_mod_eq]
  have hm : σ % (2 ^ p * 2) = σ % 2 ^ p + 2 ^ p * (σ / 2 ^ p % 2) := Nat.mod_mul
  have hd := Nat.div_add_mod σ (2 * 2 ^ p)
  rw [mul_comm (2 ^ p) 2] at hm
  rcases Nat.mod_two_eq_zero_or_one (σ / 2 ^ p) with hb | hb
  · rw [hb] at hm; simp only [hb]; simp; nlinarith
  · rw [hb] at hm; simp only [hb]; simp; nlinarith

/-- Bit `p` of `ins x b i`, `p = lowBit x`, is the flip bit. -/
theorem ins_eq (x : ℕ) (b : Bool) (i : ℕ) :
    ins x b i = insZero (lowBit x) i +
      (if xor b (par x (insZero (lowBit x) i)) then 2 ^ lowBit x else 0) := rfl

/-- **`par x (ins x b i) = b`** for `x ≠ 0`. -/
theorem par_ins {x : ℕ} (hx : x ≠ 0) (b : Bool) (i : ℕ) : par x (ins x b i) = b := by
  rw [ins_eq]
  split_ifs with h
  · rw [par_add_two_pow (testBit_insZero _ _), testBit_lowBit hx]
    revert h
    cases b <;> cases par x (insZero (lowBit x) i) <;> simp
  · rw [add_zero]
    revert h
    cases b <;> cases par x (insZero (lowBit x) i) <;> simp

/-- **`del x (ins x b i) = i`.** -/
theorem del_ins (x : ℕ) (b : Bool) (i : ℕ) : del x (ins x b i) = i := by
  rw [ins_eq, del]
  apply delBit_insZero_add
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **`ins x (par x σ) (del x σ) = σ`** for `x ≠ 0`. -/
theorem ins_par_del {x : ℕ} (hx : x ≠ 0) (σ : ℕ) : ins x (par x σ) (del x σ) = σ := by
  set p := lowBit x
  have hσ := insZero_delBit p σ
  have hpar : par x σ = xor (par x (insZero p (delBit p σ))) (σ.testBit p) := by
    conv_lhs => rw [← hσ]
    split_ifs with h
    · rw [par_add_two_pow (testBit_insZero _ _), testBit_lowBit hx, h]
    · rw [add_zero]; simp [Bool.not_eq_true] at h; rw [h]; simp
  rw [ins_eq, del]
  change insZero p (delBit p σ) + (if xor (par x σ) (par x (insZero p (delBit p σ))) then
    2 ^ p else 0) = σ
  have hx' : xor (par x σ) (par x (insZero p (delBit p σ))) = σ.testBit p := by
    rw [hpar]; cases par x (insZero p (delBit p σ)) <;> cases σ.testBit p <;> rfl
  rw [hx']
  exact hσ

/-- A bound for the bit-insertion arithmetic. -/
theorem lt_of_div_lt {A P R r : ℕ} (hA : A < R) (hr : r < P) : A * P + r < R * P := by
  have h : (A + 1) * P ≤ R * P := Nat.mul_le_mul_right _ hA
  nlinarith

theorem two_pow_split {p ell : ℕ} (hp : p < ell) :
    2 ^ ell = 2 ^ (ell - 1 - p) * (2 * 2 ^ p) ∧ 2 ^ (ell - 1) = 2 ^ (ell - 1 - p) * 2 ^ p := by
  constructor
  · rw [← pow_succ', ← pow_add]; congr 1; omega
  · rw [← pow_add]; congr 1; omega

/-- **`ins x b i < 2^ℓ`** for `x < 2^ℓ`, `i < 2^(ℓ-1)`. -/
theorem ins_lt {x ell : ℕ} (hx : x < 2 ^ ell) (hell : 1 ≤ ell) (b : Bool) {i : ℕ}
    (hi : i < 2 ^ (ell - 1)) : ins x b i < 2 ^ ell := by
  have hp := lowBit_lt hx hell
  rw [ins_eq]
  set p := lowBit x
  obtain ⟨h1, h2⟩ := two_pow_split hp
  have hP : 0 < 2 ^ p := by positivity
  have hA : i / 2 ^ p < 2 ^ (ell - 1 - p) := by
    rw [Nat.div_lt_iff_lt_mul hP, ← h2]; exact hi
  have hr := Nat.mod_lt i hP
  have hc : (if xor b (par x (insZero p i)) then 2 ^ p else 0) ≤ 2 ^ p := by
    split_ifs <;> omega
  have hz := insZero_eq p i
  rw [h1]
  have := lt_of_div_lt (P := 2 * 2 ^ p) hA (show i % 2 ^ p + 2 ^ p < 2 * 2 ^ p by omega)
  omega

/-- **`del x σ < 2^(ℓ-1)`** for `x, σ < 2^ℓ`. -/
theorem del_lt {x ell : ℕ} (hx : x < 2 ^ ell) (hell : 1 ≤ ell) {σ : ℕ} (hσ : σ < 2 ^ ell) :
    del x σ < 2 ^ (ell - 1) := by
  have hp := lowBit_lt hx hell
  set p := lowBit x
  obtain ⟨h1, h2⟩ := two_pow_split hp
  have hP : 0 < 2 ^ p := by positivity
  have hA : σ / (2 * 2 ^ p) < 2 ^ (ell - 1 - p) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← h1]; exact hσ
  rw [del, delBit_eq, h2]
  exact lt_of_div_lt hA (Nat.mod_lt σ hP)

/-- **Exactly half the copies separate**: `#{x < 2^ℓ : par x τ} = 2^(ℓ-1)` for `0 ≠ τ < 2^ℓ`. -/
theorem card_par_true {τ ell : ℕ} (hτ0 : τ ≠ 0) (hτ : τ < 2 ^ ell) (hell : 1 ≤ ell) :
    ((Finset.range (2 ^ ell)).filter (fun x => par x τ = true)).card = 2 ^ (ell - 1) := by
  rw [← Finset.card_range (2 ^ (ell - 1))]
  symm
  refine Finset.card_nbij' (ins τ true) (del τ) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨ins_lt hτ hell true hi, by rw [par_comm, par_ins hτ0]⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    exact del_lt hτ hell hx.1
  · intro i _
    exact del_ins _ _ _
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have h := ins_par_del hτ0 x
    rw [← par_comm, hx.2] at h
    exact h

/-! ## The XOR shape -/

theorem two_pow_eq_two_mul {ell : ℕ} (hell : 1 ≤ ell) : 2 ^ ell = 2 * 2 ^ (ell - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem nat_xor_ne_self {a τ : ℕ} (hτ : τ ≠ 0) : a ≠ a ^^^ τ := by
  intro h
  have : a ^^^ a = a ^^^ (a ^^^ τ) := by rw [← h]
  rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact hτ this.symm

section Shape

variable {Q : MultWeightedGame} {ell : ℕ}

/-- The constraint map of an XOR-shaped edge is onto: its fibres have at most two points and
`|Σ_A| = 2 |Σ_B|`. -/
theorem shape_surjective (hsA : Q.sA = 2 ^ ell) (hsB : Q.sB = 2 ^ (ell - 1)) (hell : 1 ≤ ell)
    (f : Fin Q.sA → Fin Q.sB) (τ : ℕ) (hτ : τ < Q.sA)
    (hfib : ∀ σ σ' : Fin Q.sA, (f σ = f σ' ↔ (σ'.val = σ.val ∨ σ'.val = σ.val ^^^ τ))) :
    Function.Surjective f := by
  classical
  have hcard : ∀ j ∈ Finset.univ.image f,
      (Finset.univ.filter (fun σ => f σ = j)).card ≤ 2 := by
    intro j hj
    obtain ⟨σ1, -, rfl⟩ := Finset.mem_image.1 hj
    have hlt : σ1.val ^^^ τ < Q.sA := lt_of_lt_of_eq
      (Nat.xor_lt_two_pow (lt_of_lt_of_eq σ1.2 hsA) (lt_of_lt_of_eq hτ hsA)) hsA.symm
    calc _ ≤ ({σ1, ⟨σ1.val ^^^ τ, hlt⟩} : Finset (Fin Q.sA)).card := by
          refine Finset.card_le_card fun y hy => ?_
          rw [Finset.mem_filter] at hy
          rcases (hfib σ1 y).1 hy.2.symm with h | h
          · exact Finset.mem_insert.2 (Or.inl (Fin.ext h))
          · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h)))
      _ ≤ 2 := Finset.card_le_two
  have h1 := Finset.card_le_mul_card_image Finset.univ 2 hcard
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hc : Q.sA = 2 * Q.sB := by rw [hsA, hsB, two_pow_eq_two_mul hell]
  have h2 : (Finset.univ.image f).card = Fintype.card (Fin Q.sB) := by
    have := Finset.card_le_univ (Finset.univ.image f)
    rw [Fintype.card_fin] at this ⊢
    omega
  have h3 := Finset.eq_univ_of_card _ h2
  intro j
  have hj : j ∈ Finset.univ.image f := h3 ▸ Finset.mem_univ j
  obtain ⟨σ, -, hσ⟩ := Finset.mem_image.1 hj
  exact ⟨σ, hσ⟩

/-- **`pairDiff` recovers the shape's `τ`.** -/
theorem pairDiff_eq (hsA : Q.sA = 2 ^ ell) (hsB : Q.sB = 2 ^ (ell - 1)) (hell : 1 ≤ ell)
    (e : Fin Q.nE) (f : Fin Q.sA → Fin Q.sB) (hacc : ∀ σ j, Q.acc e σ j = true ↔ f σ = j)
    (τ : ℕ) (hτ0 : τ ≠ 0) (hτ : τ < Q.sA)
    (hfib : ∀ σ σ' : Fin Q.sA, (f σ = f σ' ↔ (σ'.val = σ.val ∨ σ'.val = σ.val ^^^ τ))) :
    pairDiff Q e = τ := by
  classical
  have hsB0 : 0 < Q.sB := by rw [hsB]; positivity
  obtain ⟨σ0, hσ0⟩ := shape_surjective hsA hsB hell f τ hτ hfib ⟨0, hsB0⟩
  have hlt : σ0.val ^^^ τ < Q.sA := lt_of_lt_of_eq
    (Nat.xor_lt_two_pow (lt_of_lt_of_eq σ0.2 hsA) (lt_of_lt_of_eq hτ hsA)) hsA.symm
  set L := (List.range Q.sA).filter (fun σ => accNat Q e σ 0) with hL
  have hmem : ∀ y, y ∈ L ↔ y = σ0.val ∨ y = σ0.val ^^^ τ := by
    intro y
    rw [hL, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hy, hacc'⟩
      unfold accNat at hacc'
      rw [dif_pos hy, dif_pos hsB0, hacc, ← hσ0] at hacc'
      exact (hfib σ0 ⟨y, hy⟩).1 hacc'.symm
    · intro hy
      have hy' : y < Q.sA := by rcases hy with rfl | rfl; exacts [σ0.2, hlt]
      refine ⟨hy', ?_⟩
      unfold accNat
      rw [dif_pos hy', dif_pos hsB0, hacc, ← hσ0]
      exact ((hfib σ0 ⟨y, hy'⟩).2 hy).symm
  have hnd : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hne := nat_xor_ne_self (a := σ0.val) hτ0
  have hlen : L.length = 2 := by
    have hfs : L.toFinset = {σ0.val, σ0.val ^^^ τ} := by
      ext y; rw [List.mem_toFinset, hmem]; simp
    rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_pair hne]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
  have ha := (hmem a).1 (by rw [hab]; simp)
  have hb := (hmem b).1 (by rw [hab]; simp)
  have hnab : a ≠ b := by
    have := hab ▸ hnd
    simpa using this
  have hpd : pairDiff Q e = a ^^^ b := by
    unfold pairDiff
    rw [← hL, hab]
  rw [hpd]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hnab
  · rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · exact absurd rfl hnab

/-- Unpacked shape data at one edge, with `pairDiff Q e = τ`. -/
theorem shape_edge (h : XorPairShape Q ell) (e : Fin Q.nE) :
    ∃ f : Fin Q.sA → Fin Q.sB, (∀ σ j, Q.acc e σ j = true ↔ f σ = j) ∧
      pairDiff Q e ≠ 0 ∧ pairDiff Q e < Q.sA ∧
      ∀ σ σ' : Fin Q.sA, (f σ = f σ' ↔ (σ'.val = σ.val ∨ σ'.val = σ.val ^^^ pairDiff Q e)) := by
  obtain ⟨hell, hsA, hsB, hE⟩ := h
  obtain ⟨f, hacc, τ, hτ0, hτ, hfib⟩ := hE e
  have hpd := pairDiff_eq hsA hsB hell e f hacc τ hτ0 hτ hfib
  exact ⟨f, hacc, hpd ▸ hτ0, hpd ▸ hτ, hpd ▸ hfib⟩

/-- **Exactly `2^(ℓ-1)` copies separate each edge.** -/
theorem card_sep (h : XorPairShape Q ell) (e : Fin Q.nE) :
    ∑ x : Fin Q.sA, (if sep Q e x then 1 else 0 : ℕ) = 2 ^ (ell - 1) := by
  classical
  obtain ⟨f, -, hτ0, hτ, -⟩ := shape_edge h e
  obtain ⟨hell, hsA, -, -⟩ := h
  rw [Fin.sum_univ_eq_sum_range (fun x => if sep Q e x then 1 else 0) Q.sA, ← Finset.card_filter,
    hsA]
  exact card_par_true hτ0 (hsA ▸ hτ) hell

theorem sep_ne_zero {Q : MultWeightedGame} {e : Fin Q.nE} {x : ℕ} (hs : sep Q e x = true) :
    x ≠ 0 := by
  rintro rfl; simp [sep] at hs

end Shape

/-! ## Copy indices -/

theorem copyIdx_decomp {s a x : ℕ} (b : Bool) (hx : x < s) :
    copyIdx s a x b / (2 * s) = a ∧ copyIdx s a x b % (2 * s) / 2 = x ∧
      bOf (copyIdx s a x b) = b := by
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have hr : 2 * x + b.toNat < 2 * s := by omega
  have hk : copyIdx s a x b = a * (2 * s) + (2 * x + b.toNat) := by unfold copyIdx; ring
  rw [hk, (mul_add_div_mod hr).1, (mul_add_div_mod hr).2]
  refine ⟨rfl, by omega, ?_⟩
  unfold bOf
  have h2 : a * (2 * s) = 2 * (a * s) := by ring
  rw [h2]
  cases b <;> simp

theorem copyIdx_recompose (s k : ℕ) : copyIdx s (k / (2 * s)) (k % (2 * s) / 2) (bOf k) = k := by
  unfold copyIdx bOf
  have hm : k % (2 * s) % 2 = k % 2 := Nat.mod_mod_of_dvd k (dvd_mul_right 2 s)
  have hd := Nat.div_add_mod' k (2 * s)
  have hb : (decide (k % 2 = 1)).toNat = k % 2 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  rw [hb]
  omega

/-- Copies `(a, x, b)` of `Fin n` with `x < s`, indexed as `a * (2 s) + 2 x + b`. -/
def copyEquiv (n s : ℕ) : Fin n × Fin s × Bool ≃ Fin (n * (2 * s)) where
  toFun p := ⟨copyIdx s p.1 p.2.1 p.2.2, copyIdx_lt p.1.2 p.2.1.2⟩
  invFun k := (⟨k / (2 * s), (Nat.div_lt_iff_lt_mul (two_mul_pos_of_lt k.2)).2 k.2⟩,
    ⟨xOf s k, xOf_lt s k (two_mul_pos_of_lt k.2)⟩, bOf k)
  left_inv p := by
    obtain ⟨a, x, b⟩ := p
    obtain ⟨h1, h2, h3⟩ := copyIdx_decomp (a := a.val) b x.2
    ext <;> simp [xOf, h1, h2, h3]
  right_inv k := Fin.ext (copyIdx_recompose s k)

@[simp] theorem copyEquiv_val (n s : ℕ) (p : Fin n × Fin s × Bool) :
    (copyEquiv n s p : ℕ) = copyIdx s p.1 p.2.1 p.2.2 := rfl

/-- The split edges `(e, x, b)`. -/
def edgeEquiv (Q : MultWeightedGame) : Fin Q.nE × Fin Q.sA × Bool ≃ Fin (nE' Q) :=
  copyEquiv Q.nE Q.sA

/-- The split vertices `(a, x, b)`. -/
def vertEquiv (Q : MultWeightedGame) : Fin Q.nA × Fin Q.sA × Bool ≃ Fin (nA' Q) :=
  copyEquiv Q.nA Q.sA

/-- The left endpoint of an edge of `Q`, as a vertex. -/
def aOf (Q : MultWeightedGame) (e : Fin Q.nE) : Fin Q.nA := ⟨Q.leftIdx e, Q.leftIdx_lt e⟩

/-- The right endpoint of an edge of `Q`, as a vertex. -/
def bvOf (Q : MultWeightedGame) (e : Fin Q.nE) : Fin Q.nB := ⟨Q.rightIdx e, Q.rightIdx_lt e⟩

section Copies

variable (Q : MultWeightedGame) (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool)

theorem edgeOf_edgeEquiv : edgeOf Q (edgeEquiv Q (e, x, b)) = e :=
  Fin.ext (copyIdx_decomp (a := e.val) b x.2).1

theorem xOf_edgeEquiv : xOf Q.sA (edgeEquiv Q (e, x, b)) = x :=
  (copyIdx_decomp (a := e.val) b x.2).2.1

theorem bOf_edgeEquiv : bOf (edgeEquiv Q (e, x, b)) = b :=
  (copyIdx_decomp (a := e.val) b x.2).2.2

theorem mult'_edgeEquiv :
    mult' Q (edgeEquiv Q (e, x, b)) = Q.mult e * (if sep Q e x then 1 else 0) := by
  unfold mult'; rw [edgeOf_edgeEquiv, xOf_edgeEquiv]

theorem leftIdx'_edgeEquiv :
    leftIdx' Q (edgeEquiv Q (e, x, b)) = (vertEquiv Q (aOf Q e, x, b) : ℕ) := by
  unfold leftIdx'; rw [edgeOf_edgeEquiv, xOf_edgeEquiv, bOf_edgeEquiv]; rfl

theorem rightIdx'_edgeEquiv : rightIdx' Q (edgeEquiv Q (e, x, b)) = Q.rightIdx e := by
  unfold rightIdx'; rw [edgeOf_edgeEquiv]

theorem acc'_edgeEquiv (i j : Fin Q.sB) :
    acc' Q (edgeEquiv Q (e, x, b)) i j =
      if sep Q e x then accNat Q e (ins x b i) j else decide (i.val = j.val) := by
  unfold acc'; rw [edgeOf_edgeEquiv, xOf_edgeEquiv, bOf_edgeEquiv]

end Copies

theorem lt_of_accNat {Q : MultWeightedGame} {e : Fin Q.nE} {σ j : ℕ}
    (h : accNat Q e σ j = true) : σ < Q.sA := by
  unfold accNat at h
  by_contra hσ
  rw [dif_neg hσ] at h
  exact Bool.false_ne_true h

/-! ## Total mass -/

section Total

variable {Q : MultWeightedGame} {ell : ℕ}

theorem sum_split_eq {M : Type*} [AddCommMonoid M] (Q : MultWeightedGame) (F : Fin (nE' Q) → M) :
    ∑ k, F k = ∑ e : Fin Q.nE, ∑ x : Fin Q.sA, ∑ b : Bool, F (edgeEquiv Q (e, x, b)) := by
  rw [← (edgeEquiv Q).sum_comp]
  simp only [Fintype.sum_prod_type]

/-- **Total split mass**: `∑ mult' = 2^ℓ ∑ mult`. -/
theorem total'_eq (h : XorPairShape Q ell) :
    ∑ k, mult' Q k = 2 ^ ell * ∑ e, Q.mult e := by
  rw [sum_split_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc ∑ x : Fin Q.sA, ∑ b : Bool, mult' Q (edgeEquiv Q (e, x, b))
      = ∑ x : Fin Q.sA, 2 * Q.mult e * (if sep Q e x then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mult'_edgeEquiv, Fintype.sum_bool]
        ring
    _ = 2 * Q.mult e * ∑ x : Fin Q.sA, (if sep Q e x then 1 else 0) := by
        rw [Finset.mul_sum]
    _ = 2 ^ ell * Q.mult e := by
        rw [card_sep h e, two_pow_eq_two_mul h.1]; ring

theorem total'_pos (h : XorPairShape Q ell) : 0 < ∑ k, mult' Q k := by
  rw [total'_eq h]
  exact Nat.mul_pos (by positivity) Q.total_pos

theorem bkSplitMult_eq (h : XorPairShape Q ell) : bkSplitMult Q = splitCore Q (total'_pos h) := by
  unfold bkSplitMult
  rw [dif_pos (total'_pos h)]

end Total

/-! ## The split is a Unique Game -/

section Unique

variable {Q : MultWeightedGame} {ell : ℕ}

theorem splitCore_isUniqueGame (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k) :
    (splitCore Q hpos).toWeighted.IsUniqueGame := by
  intro k _
  obtain ⟨⟨e, x, b⟩, rfl⟩ := (edgeEquiv Q).surjective k
  obtain ⟨f, hacc, -, -, hfib⟩ := shape_edge h e
  obtain ⟨hell, hsA, hsB, -⟩ := h
  by_cases hs : sep Q e x = true
  · have hx0 : (x : ℕ) ≠ 0 := sep_ne_zero hs
    have hins : ∀ i : Fin Q.sB, ins x b i < Q.sA := fun i => lt_of_lt_of_eq
      (ins_lt (lt_of_lt_of_eq x.2 hsA) hell b (lt_of_lt_of_eq i.2 hsB)) hsA.symm
    let F : Fin Q.sB → Fin Q.sB := fun i => f ⟨ins x b i, hins i⟩
    have hinj : Function.Injective F := by
      intro i i' hii
      rcases (hfib _ _).1 hii with h1 | h1
      · have := congrArg (del x) h1
        rw [del_ins, del_ins] at this
        exact Fin.ext this.symm
      · have := congrArg (par x) h1
        rw [par_xor, par_ins hx0, par_ins hx0] at this
        have hs' : par x (pairDiff Q e) = true := hs
        rw [hs'] at this
        cases b <;> simp at this
    have hbij := Finite.injective_iff_bijective.1 hinj
    refine ⟨F, fun (σ : Fin Q.sB) (σ' : Fin Q.sB) => ?_, fun σ' => ?_⟩
    · show acc' Q (edgeEquiv Q (e, x, b)) σ σ' = true ↔ _
      rw [acc'_edgeEquiv, if_pos hs, accNat_of_lt (hins σ), hacc]
      rfl
    · rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun u v => Subtype.ext (hinj (u.2.trans v.2.symm))⟩, ?_⟩
      obtain ⟨σ, hσ⟩ := hbij.2 σ'
      exact ⟨⟨σ, hσ⟩⟩
  · refine ⟨(id : Fin Q.sB → Fin Q.sB), fun (σ : Fin Q.sB) (σ' : Fin Q.sB) => ?_,
      fun σ' => ?_⟩
    · show acc' Q (edgeEquiv Q (e, x, b)) σ σ' = true ↔ _
      rw [acc'_edgeEquiv, if_neg hs]
      simp only [decide_eq_true_eq, id]
      exact Fin.val_inj
    · rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun u v => Subtype.ext (u.2.trans v.2.symm)⟩, ⟨⟨σ', rfl⟩⟩⟩

/-- **The split of an XOR-shaped game is a Unique Game.** -/
theorem bkSplitMult_isUniqueGame (h : XorPairShape Q ell) :
    (bkSplitMult Q).toWeighted.IsUniqueGame := by
  rw [bkSplitMult_eq h]
  exact splitCore_isUniqueGame h _

end Unique

/-! ## The split game's weights, endpoints and constraints at a copy -/

/- The split game's sizes are `nA' Q`, `Q.sB`, … only after unfolding `splitCore` and
`toWeighted`, which `rw` does not do when checking its motive.  So every rewriting lemma below is
stated for plain label functions `Fin (nA' Q) → Fin Q.sB`, and transferred to assignments by
`exact`/`show` (default transparency). -/

theorem two_pow_eq_two_mul_real {ell : ℕ} (hell : 1 ≤ ell) :
    (2 : ℝ) ^ ell = 2 * 2 ^ (ell - 1) := by
  rw [← pow_succ']; congr 1; omega

section Game

variable {Q : MultWeightedGame} {ell : ℕ}

/-- The total mass of `Q`, as a real. -/
abbrev massR (Q : MultWeightedGame) : ℝ := ((∑ e, Q.mult e : ℕ) : ℝ)

theorem massR_pos (Q : MultWeightedGame) : 0 < massR Q := by
  have := Q.total_pos
  unfold massR
  exact_mod_cast this

theorem card_sep_real (h : XorPairShape Q ell) (e : Fin Q.nE) :
    ∑ x : Fin Q.sA, (if sep Q e x then (1 : ℝ) else 0) = 2 ^ (ell - 1) := by
  have := card_sep h e
  have h' : ((∑ x : Fin Q.sA, (if sep Q e x then 1 else 0 : ℕ) : ℕ) : ℝ) = 2 ^ (ell - 1) := by
    rw [this]; push_cast; rfl
  rw [← h']
  push_cast
  rfl

theorem weight_edgeEquiv (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k) (e : Fin Q.nE)
    (x : Fin Q.sA) (b : Bool) :
    (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) =
      (Q.mult e : ℝ) * (if sep Q e x then 1 else 0) / (2 ^ ell * massR Q) := by
  show (mult' Q (edgeEquiv Q (e, x, b)) : ℝ) / ((∑ k', mult' Q k' : ℕ) : ℝ) = _
  rw [mult'_edgeEquiv, total'_eq h]
  push_cast
  rfl

theorem left_edgeEquiv (hpos : 0 < ∑ k, mult' Q k) (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool) :
    (splitCore Q hpos).toWeighted.game.left (edgeEquiv Q (e, x, b)) = vertEquiv Q (aOf Q e, x, b) :=
  Fin.ext (leftIdx'_edgeEquiv Q e x b)

theorem right_edgeEquiv (hpos : 0 < ∑ k, mult' Q k) (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool) :
    (splitCore Q hpos).toWeighted.game.right (edgeEquiv Q (e, x, b)) = bvOf Q e :=
  Fin.ext (rightIdx'_edgeEquiv Q e x b)

theorem acc'_edgeEquiv_labels (LA : Fin (nA' Q) → Fin Q.sB) (LB : Fin Q.nB → Fin Q.sB)
    (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool) (hs : sep Q e x = true) :
    acc' Q (edgeEquiv Q (e, x, b))
        (LA ⟨leftIdx' Q (edgeEquiv Q (e, x, b)), leftIdx'_lt Q _⟩)
        (LB ⟨rightIdx' Q (edgeEquiv Q (e, x, b)), Q.rightIdx_lt _⟩) =
      accNat Q e (ins x b (LA (vertEquiv Q (aOf Q e, x, b)))) (LB (bvOf Q e)) := by
  have h1 : (⟨leftIdx' Q (edgeEquiv Q (e, x, b)), leftIdx'_lt Q _⟩ : Fin (nA' Q)) =
      vertEquiv Q (aOf Q e, x, b) := Fin.ext (leftIdx'_edgeEquiv Q e x b)
  have h2 : (⟨rightIdx' Q (edgeEquiv Q (e, x, b)), Q.rightIdx_lt _⟩ : Fin Q.nB) = bvOf Q e :=
    Fin.ext (rightIdx'_edgeEquiv Q e x b)
  rw [h1, h2, acc'_edgeEquiv, if_pos hs]

theorem satisfies_edgeEquiv (hpos : 0 < ∑ k, mult' Q k)
    (c : (splitCore Q hpos).toWeighted.game.Assignment) (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool)
    (hs : sep Q e x = true) :
    (splitCore Q hpos).toWeighted.game.Satisfies c (edgeEquiv Q (e, x, b)) ↔
      accNat Q e (ins x b (c.labelA (vertEquiv Q (aOf Q e, x, b))))
        (c.labelB (bvOf Q e)) = true := by
  exact iff_of_eq (congrArg (· = true) (acc'_edgeEquiv_labels c.labelA c.labelB e x b hs))

theorem pos_of_weight_pos (hpos : 0 < ∑ k, mult' Q k) (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool)
    (hw : 0 < (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b))) :
    0 < Q.mult e ∧ sep Q e x = true := by
  have hm : 0 < mult' Q (edgeEquiv Q (e, x, b)) := by
    by_contra h0
    have h0' : mult' Q (edgeEquiv Q (e, x, b)) = 0 := by omega
    have : (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) = 0 := by
      show (mult' Q (edgeEquiv Q (e, x, b)) : ℝ) / _ = 0
      rw [h0']; simp
    linarith
  rw [mult'_edgeEquiv] at hm
  by_cases hs : sep Q e x = true
  · rw [if_pos hs] at hm; exact ⟨by omega, hs⟩
  · rw [if_neg hs] at hm; omega

end Game

/-! ## Completeness -/

section Completeness

variable {Q : MultWeightedGame} {ell : ℕ}

/-- The completeness labels of the copies: copy `(a, x, b)` gets `del x (labA a)`. -/
def complLabel (Q : MultWeightedGame) (labA : Fin Q.nA → Fin Q.sA)
    (labB : Fin Q.nB → Fin Q.sB) (k' : Fin (nA' Q)) : Fin Q.sB :=
  if hd : del ((vertEquiv Q).symm k').2.1 (labA ((vertEquiv Q).symm k').1) < Q.sB then
    ⟨_, hd⟩
  else labB ⟨0, Q.nB_pos⟩

/-- The completeness assignment: copy `(a, x, b)` gets `del x (labA a)`, the `B` side `labB`. -/
def complAssign (Q : MultWeightedGame) (hpos : 0 < ∑ k, mult' Q k) (labA : Fin Q.nA → Fin Q.sA)
    (labB : Fin Q.nB → Fin Q.sB) : (splitCore Q hpos).toWeighted.game.Assignment where
  labelA := complLabel Q labA labB
  labelB := labB

theorem complLabel_vertEquiv (labA : Fin Q.nA → Fin Q.sA)
    (labB : Fin Q.nB → Fin Q.sB) (a : Fin Q.nA) (x : Fin Q.sA) (b : Bool)
    (hd : del x (labA a) < Q.sB) :
    (complLabel Q labA labB (vertEquiv Q (a, x, b)) : ℕ) = del x (labA a) := by
  unfold complLabel
  simp only [Equiv.symm_apply_apply]
  rw [dif_pos hd]

/-- **A good copy is fully satisfied.** -/
theorem fullySat_complAssign (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k)
    (labA : Fin Q.nA → Fin Q.sA) (labB : Fin Q.nB → Fin Q.sB) (RA : Finset (Fin Q.nA))
    (hsat : ∀ e, 0 < Q.mult e → aOf Q e ∉ RA → Q.acc e (labA (aOf Q e)) (labB (bvOf Q e)) = true)
    (e : Fin Q.nE) (x : Fin Q.sA) (b : Bool) (hRA : aOf Q e ∉ RA)
    (hb : par x (labA (aOf Q e)) = b) :
    WeightedGame.FullySat (splitCore Q hpos).toWeighted.game (complAssign Q hpos labA labB)
      ((splitCore Q hpos).toWeighted.game.left (edgeEquiv Q (e, x, b))) := by
  obtain ⟨hell, hsA, hsB, -⟩ := h
  intro k _ hl hw
  obtain ⟨⟨e2, x2, b2⟩, rfl⟩ := (edgeEquiv Q).surjective k
  rw [left_edgeEquiv, left_edgeEquiv] at hl
  have hinj := (vertEquiv Q).injective hl
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨ha, rfl, rfl⟩ := hinj
  obtain ⟨hm, hs⟩ := pos_of_weight_pos hpos e2 x2 b2 hw
  rw [satisfies_edgeEquiv hpos _ e2 x2 b2 hs]
  have hx0 : (x2 : ℕ) ≠ 0 := sep_ne_zero hs
  have hd : del x2 (labA (aOf Q e)) < Q.sB := lt_of_lt_of_eq
    (del_lt (lt_of_lt_of_eq x2.2 hsA) hell (lt_of_lt_of_eq (labA (aOf Q e)).2 hsA)) hsB.symm
  have hlab := complLabel_vertEquiv labA labB (aOf Q e) x2 b2 hd
  show accNat Q e2 (ins x2 b2 (complLabel Q labA labB (vertEquiv Q (aOf Q e2, x2, b2))))
    (labB (bvOf Q e2)) = true
  rw [ha, hlab, ← hb, ins_par_del hx0, accNat_of_lt (labA (aOf Q e)).2]
  have := hsat e2 hm (ha ▸ hRA)
  rw [ha] at this
  exact this

theorem sum_bool_good (A : Prop) [Decidable A] (β : Bool) :
    ∑ b : Bool, (if A ∧ β = b then (1 : ℝ) else 0) = if A then 1 else 0 := by
  by_cases hA : A <;> cases β <;> simp [hA]

theorem mul_ite_not_eq_sub' (w : ℝ) (p : Prop) [Decidable p] :
    w * (if ¬ p then (1 : ℝ) else 0) = w - (if p then w else 0) := by
  split_ifs <;> simp_all

theorem half_mass_bound {M S δ : ℝ} (hM : 0 < M) (hS : S ≤ δ * M) :
    (1 - δ) / 2 ≤ (M - S) / (2 * M) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- **Completeness of the split game.** -/
theorem splitCore_completeness (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k) {δ : ℝ}
    (hy : StrongYesA Q δ) :
    ∃ c, (1 - δ) / 2 ≤ WeightedGame.strongValue (splitCore Q hpos).toWeighted.game c := by
  classical
  obtain ⟨labA, labB, RA, hmass, hsat⟩ := hy
  refine ⟨complAssign Q hpos labA labB, ?_⟩
  set M := massR Q
  have hM := massR_pos Q
  set m : Fin Q.nE → ℝ := fun e => (Q.mult e : ℝ)
  -- per edge of `Q`, the good copies carry `m e [a_e ∉ RA] / (2 M)`
  have hedge : ∀ e : Fin Q.nE, ∑ x : Fin Q.sA, ∑ b : Bool,
      (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) *
        (if aOf Q e ∉ RA ∧ par x (labA (aOf Q e)) = b then (1 : ℝ) else 0)
      = m e * (if aOf Q e ∉ RA then 1 else 0) / (2 * M) := by
    intro e
    simp only [weight_edgeEquiv h hpos]
    have h1 : ∀ x : Fin Q.sA, ∑ b : Bool,
        (Q.mult e : ℝ) * (if sep Q e x then 1 else 0) / (2 ^ ell * M) *
          (if aOf Q e ∉ RA ∧ par x (labA (aOf Q e)) = b then (1 : ℝ) else 0)
        = (Q.mult e : ℝ) * (if aOf Q e ∉ RA then 1 else 0) / (2 ^ ell * M) *
          (if sep Q e x then 1 else 0) := by
      intro x
      rw [← Finset.mul_sum, sum_bool_good]
      ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, card_sep_real h e,
      two_pow_eq_two_mul_real h.1]
    field_simp
    simp only [m]
    ring
  have hge : ∑ e : Fin Q.nE, ∑ x : Fin Q.sA, ∑ b : Bool,
      (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) *
        (if aOf Q e ∉ RA ∧ par x (labA (aOf Q e)) = b then (1 : ℝ) else 0)
      ≤ WeightedGame.strongValue (splitCore Q hpos).toWeighted.game
          (complAssign Q hpos labA labB) := by
    unfold WeightedGame.strongValue wexp
    show _ ≤ ∑ k : Fin (nE' Q), (splitCore Q hpos).toWeighted.game.weight k *
      (if WeightedGame.FullySat (splitCore Q hpos).toWeighted.game (complAssign Q hpos labA labB)
        ((splitCore Q hpos).toWeighted.game.left k) then 1 else 0)
    rw [sum_split_eq Q]
    refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun b _ => ?_
    refine mul_le_mul_of_nonneg_left ?_
      ((splitCore Q hpos).toWeighted.game.weight_nonneg _ (Finset.mem_univ _))
    split_ifs with hg hf
    · exact le_rfl
    · exact absurd (fullySat_complAssign h hpos labA labB RA
        (fun e hm hRA => hsat e hm hRA) e x b hg.1 hg.2) hf
    · norm_num
    · exact le_rfl
  refine le_trans ?_ hge
  rw [Finset.sum_congr rfl fun e _ => hedge e, ← Finset.sum_div]
  have hsplit : ∑ e : Fin Q.nE, m e * (if aOf Q e ∉ RA then (1 : ℝ) else 0)
      = M - ∑ e ∈ Finset.univ.filter (fun e => aOf Q e ∈ RA), m e := by
    simp only [mul_ite_not_eq_sub', Finset.sum_sub_distrib, Finset.sum_filter]
    congr 1
    simp only [m, M, massR]
    push_cast
    rfl
  rw [hsplit]
  exact half_mass_bound hM hmass

/-- **Completeness of `bkSplitMult`**: strong value at least `(1 - δ)/2`. -/
theorem bkSplitMult_completeness {δ : ℝ} (h : XorPairShape Q ell) (hy : StrongYesA Q δ) :
    ∃ c, (1 - δ) / 2 ≤ WeightedGame.strongValue (bkSplitMult Q).toWeighted.game c := by
  rw [bkSplitMult_eq h]
  exact splitCore_completeness h _ hy

end Completeness

/-! ## Soundness -/

section Soundness

variable {Q : MultWeightedGame} {ell : ℕ}

/-- The lifted payoff of copy `s = (x, b)` at edge `e` of `Q`: does the `A`-label `ins x b i`
encoded by the copy's label `i` project to the `B`-label?  Defined for every copy, separating or
not. -/
def gpay (Q : MultWeightedGame) (LA : Fin (nA' Q) → Fin Q.sB) (LB : Fin Q.nB → Fin Q.sB)
    (e : Fin Q.nE) (s : Fin Q.sA × Bool) : ℝ :=
  if accNat Q e (ins s.1 s.2 (LA (vertEquiv Q (aOf Q e, s.1, s.2)))) (LB (bvOf Q e)) = true
  then 1 else 0

theorem gpay_nonneg (LA : Fin (nA' Q) → Fin Q.sB) (LB : Fin Q.nB → Fin Q.sB) (e : Fin Q.nE)
    (s : Fin Q.sA × Bool) : 0 ≤ gpay Q LA LB e s := by
  unfold gpay; split_ifs <;> norm_num

/-- The label of `a` read off its chosen copy `φ a`. -/
def soundLabel (Q : MultWeightedGame) (hsA0 : 0 < Q.sA) (LA : Fin (nA' Q) → Fin Q.sB)
    (φ : Fin Q.nA → Fin Q.sA × Bool) (a : Fin Q.nA) : Fin Q.sA :=
  if h : ins (φ a).1 (φ a).2 (LA (vertEquiv Q (a, (φ a).1, (φ a).2))) < Q.sA then ⟨_, h⟩
  else ⟨0, hsA0⟩

theorem soundLabel_val (hsA0 : 0 < Q.sA) (LA : Fin (nA' Q) → Fin Q.sB)
    (φ : Fin Q.nA → Fin Q.sA × Bool) (a : Fin Q.nA)
    (h : ins (φ a).1 (φ a).2 (LA (vertEquiv Q (a, (φ a).1, (φ a).2))) < Q.sA) :
    (soundLabel Q hsA0 LA φ a : ℕ) = ins (φ a).1 (φ a).2 (LA (vertEquiv Q (a, (φ a).1, (φ a).2))) := by
  unfold soundLabel; rw [dif_pos h]

/-- The assignment of `Q` read off a split assignment at one copy `φ a` per vertex. -/
def soundAssign (Q : MultWeightedGame) (hsA0 : 0 < Q.sA) (LA : Fin (nA' Q) → Fin Q.sB)
    (LB : Fin Q.nB → Fin Q.sB) (φ : Fin Q.nA → Fin Q.sA × Bool) :
    Q.toWeighted.game.Assignment where
  labelA := soundLabel Q hsA0 LA φ
  labelB := LB

theorem value_soundAssign_ge (hsA0 : 0 < Q.sA) (LA : Fin (nA' Q) → Fin Q.sB)
    (LB : Fin Q.nB → Fin Q.sB) (φ : Fin Q.nA → Fin Q.sA × Bool) :
    ∑ e : Fin Q.nE, (Q.mult e : ℝ) / massR Q * gpay Q LA LB e (φ (aOf Q e))
      ≤ Q.toWeighted.game.value (soundAssign Q hsA0 LA LB φ) := by
  classical
  unfold UniqueGames.DKKMS.WeightedGame.value wexp
  show _ ≤ ∑ e : Fin Q.nE, (Q.mult e : ℝ) / massR Q *
    (if Q.toWeighted.game.Satisfies (soundAssign Q hsA0 LA LB φ) e then 1 else 0)
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (Nat.cast_nonneg _) (massR_pos Q).le)
  unfold gpay
  split_ifs with hg hsat <;> try norm_num
  apply hsat
  have hσ := lt_of_accNat hg
  have hv := soundLabel_val hsA0 LA φ (aOf Q e) hσ
  show Q.acc e (soundLabel Q hsA0 LA φ (aOf Q e)) (LB (bvOf Q e)) = true
  have hfin : soundLabel Q hsA0 LA φ (aOf Q e) = ⟨_, hσ⟩ := Fin.ext hv
  rw [hfin, ← accNat_of_lt]
  exact hg

theorem sat_le_gpay (hpos : 0 < ∑ k, mult' Q k)
    (c' : (splitCore Q hpos).toWeighted.game.Assignment) (e : Fin Q.nE) (x : Fin Q.sA)
    (b : Bool) (hs : sep Q e x = true) :
    (if (splitCore Q hpos).toWeighted.game.Satisfies c' (edgeEquiv Q (e, x, b)) then (1 : ℝ)
      else 0) ≤ gpay Q c'.labelA c'.labelB e (x, b) := by
  classical
  unfold gpay
  split_ifs with h1 h2 <;> try norm_num
  exact absurd ((satisfies_edgeEquiv hpos c' e x b hs).1 h1) h2

/-- **Per edge**: the split acceptance over the copies of `e` is at most twice the average lifted
payoff over all `2 |Σ_A|` copies. -/
theorem sum_split_sat_le' (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k)
    (c' : (splitCore Q hpos).toWeighted.game.Assignment) (e : Fin Q.nE) :
    ∑ x : Fin Q.sA, ∑ b : Bool, (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) *
        (if (splitCore Q hpos).toWeighted.game.Satisfies c' (edgeEquiv Q (e, x, b)) then (1 : ℝ)
          else 0)
      ≤ (Q.mult e : ℝ) / massR Q * (2 * (∑ s, gpay Q c'.labelA c'.labelB e s) /
          Fintype.card (Fin Q.sA × Bool)) := by
  classical
  have hM := massR_pos Q
  calc _ ≤ ∑ x : Fin Q.sA, ∑ b : Bool,
        (Q.mult e : ℝ) / (2 ^ ell * massR Q) * gpay Q c'.labelA c'.labelB e (x, b) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => ?_
        rw [weight_edgeEquiv h hpos]
        by_cases hs : sep Q e x = true
        · rw [if_pos hs, mul_one]
          exact mul_le_mul_of_nonneg_left (sat_le_gpay hpos c' e x b hs) (by positivity)
        · rw [if_neg hs, mul_zero, zero_div, zero_mul]
          exact mul_nonneg (by positivity) (gpay_nonneg _ _ _ _)
    _ = _ := by
        have hc : (Fintype.card (Fin Q.sA × Bool) : ℝ) = 2 ^ ell * 2 := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          push_cast
          rw [h.2.1]
          push_cast
          rfl
        rw [hc]
        generalize gpay Q c'.labelA c'.labelB e = g
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum]
        field_simp

/-- **Soundness of the split game**: every split assignment is matched, up to a factor `2`, by an
assignment of `Q`. -/
theorem splitCore_soundness (h : XorPairShape Q ell) (hpos : 0 < ∑ k, mult' Q k)
    (c' : (splitCore Q hpos).toWeighted.game.Assignment) :
    ∃ c, (splitCore Q hpos).toWeighted.game.value c' ≤ 2 * Q.toWeighted.game.value c := by
  classical
  have hsA0 : 0 < Q.sA := by rw [h.2.1]; positivity
  obtain ⟨φ, hφ⟩ := @exists_choice_weighted_avg_le (Fin Q.nE) (Fin Q.nA) _
    (fun _ : Fin Q.nA => Fin Q.sA × Bool) (fun _ => inferInstance)
    (fun _ => ⟨(⟨0, hsA0⟩, false)⟩) (aOf Q) Finset.univ (fun e => (Q.mult e : ℝ) / massR Q)
    (fun e s => gpay Q c'.labelA c'.labelB e s)
  refine ⟨soundAssign Q hsA0 c'.labelA c'.labelB φ, ?_⟩
  have hw : ∀ e : Fin Q.nE, 0 ≤ (Q.mult e : ℝ) / massR Q := fun e =>
    div_nonneg (Nat.cast_nonneg _) (massR_pos Q).le
  calc (splitCore Q hpos).toWeighted.game.value c'
      = ∑ e : Fin Q.nE, ∑ x : Fin Q.sA, ∑ b : Bool,
          (splitCore Q hpos).toWeighted.game.weight (edgeEquiv Q (e, x, b)) *
          (if (splitCore Q hpos).toWeighted.game.Satisfies c' (edgeEquiv Q (e, x, b)) then (1 : ℝ)
            else 0) := by
        unfold UniqueGames.DKKMS.WeightedGame.value wexp
        exact sum_split_eq Q (fun k => (splitCore Q hpos).toWeighted.game.weight k *
          (if (splitCore Q hpos).toWeighted.game.Satisfies c' k then (1 : ℝ) else 0))
    _ ≤ ∑ e : Fin Q.nE, (Q.mult e : ℝ) / massR Q *
          (2 * (∑ s, gpay Q c'.labelA c'.labelB e s) / Fintype.card (Fin Q.sA × Bool)) :=
        Finset.sum_le_sum fun e _ => sum_split_sat_le' h hpos c' e
    _ = 2 * ∑ e : Fin Q.nE, (Q.mult e : ℝ) / massR Q *
          ((∑ s, gpay Q c'.labelA c'.labelB e s) / Fintype.card (Fin Q.sA × Bool)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ ≤ 2 * ∑ e : Fin Q.nE, (Q.mult e : ℝ) / massR Q *
          gpay Q c'.labelA c'.labelB e (φ (aOf Q e)) := by
        gcongr
    _ ≤ 2 * Q.toWeighted.game.value (soundAssign Q hsA0 c'.labelA c'.labelB φ) := by
        gcongr
        exact value_soundAssign_ge hsA0 c'.labelA c'.labelB φ

/-- **Soundness of `bkSplitMult`**: value of the split `≤ 2 ·` value of `Q`. -/
theorem bkSplitMult_soundness (h : XorPairShape Q ell)
    (c' : (bkSplitMult Q).toWeighted.game.Assignment) :
    ∃ c, (bkSplitMult Q).toWeighted.game.value c' ≤ 2 * Q.toWeighted.game.value c := by
  revert c'
  rw [bkSplitMult_eq h]
  exact splitCore_soundness h _

end Soundness

/-! ## The promise problems of the split reduction -/

/-- Source YES: an XOR-shaped game with strong completeness `δ`. -/
def SplitSrcYes (ell : ℕ) (δ : ℝ) (Q : MultWeightedGame) : Prop :=
  XorPairShape Q ell ∧ StrongYesA Q δ

/-- Source NO: an XOR-shaped game of value at most `γ`. -/
def SplitSrcNo (ell : ℕ) (γ : ℝ) (Q : MultWeightedGame) : Prop :=
  XorPairShape Q ell ∧ ∀ c, Q.toWeighted.game.value c ≤ γ

/-- Target YES: a Unique Game of strong value at least `(1 - δ)/2`. -/
def UGStrongYes (δ : ℝ) (Q' : MultWeightedGame) : Prop :=
  Q'.toWeighted.IsUniqueGame ∧ ∃ c, (1 - δ) / 2 ≤ WeightedGame.strongValue Q'.toWeighted.game c

/-- Target NO: a Unique Game of value at most `2 γ`. -/
def UGNo (γ : ℝ) (Q' : MultWeightedGame) : Prop :=
  Q'.toWeighted.IsUniqueGame ∧ ∀ c, Q'.toWeighted.game.value c ≤ 2 * γ

/-- The split maps a YES instance (XOR-shaped, strongly complete at deficiency `δ`) to a Unique
Game of strong value at least `(1 - δ)/2`. -/
theorem bkSplitMult_yes {ell : ℕ} {δ : ℝ} {Q : MultWeightedGame} (hQ : SplitSrcYes ell δ Q) :
    UGStrongYes δ (bkSplitMult Q) :=
  ⟨bkSplitMult_isUniqueGame hQ.1, bkSplitMult_completeness hQ.1 hQ.2⟩

/-- The split maps a NO instance (XOR-shaped, value at most `γ`) to a Unique Game of value at
most `2γ`. -/
theorem bkSplitMult_no {ell : ℕ} {γ : ℝ} {Q : MultWeightedGame} (hQ : SplitSrcNo ell γ Q) :
    UGNo γ (bkSplitMult Q) := by
  refine ⟨bkSplitMult_isUniqueGame hQ.1, fun c' => ?_⟩
  obtain ⟨c, hc⟩ := bkSplitMult_soundness hQ.1 c'
  linarith [hQ.2 c]

end Hardness.BhangaleKhot.Poly
