import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Boolean.Regularity.QuasirandomField

/-!
# A computable field kernel of order `2 ^ k`

`Boolean.QuasirandomField.exists_fieldKernel` produces a `FieldKernel L` (the finite-field
ingredient of the quasirandom blow-up) of cardinality `2 ^ k` from `GaloisField 2 k`.  That
construction is `noncomputable`: mathlib's `Polynomial` has no computable ring operations at all
(`Polynomial.instAdd` is `noncomputable`), and `GaloisField` is a splitting field on top of it.

This file builds the same object with computable data.  The carrier is
`KoF k := Fin (2 ^ k)`, a natural number viewed as a bit vector, i.e. as a polynomial over
`ZMod 2` of degree `< k`:

* addition is `Nat.xor`;
* multiplication is shift-and-add against a modulus `koMod k`, a `k+1`-bit natural number
  standing for a degree-`k` polynomial;
* inversion is `a ↦ a ^ (2 ^ k - 2)`.

All of these are `#eval`-able.  `Polynomial (ZMod 2)` and `AdjoinRoot` appear only inside
proofs, through the noncomputable dictionary `toPoly : ℕ → Polynomial (ZMod 2)` which sends a
natural number to the polynomial with those bits as coefficients.

The modulus `koMod k` is obtained by a *computable search*: the least `k+1`-bit `m` for which the
resulting ring has no zero divisors (a decidable condition).  That such an `m` exists is the one
mathematical input; it is proved in `exists_irreducible_natDegree_eq` (via the primitive element
theorem for `GaloisField 2 k`).

## Main results

* `KoF` — the carrier, with computable `CommRing`, `Field`, `Fintype`, `DecidableEq` instances.
* `koFieldKernel L k hLk hk : FieldKernel L` — the computable kernel.
* `card_koFieldKernel` — its cardinality is `2 ^ k`.
* `exists_fieldKernel_of_computable` — the statement of `QuasirandomField.exists_fieldKernel`,
  with a computable witness.

## Cost

Everything here is computable but not efficient: the modulus search tests each candidate `m`
by checking all `2 ^ k × 2 ^ k` products, so `koMod k` costs `Θ(4 ^ k · k)`.  A trial-division
irreducibility test (cost `Θ(2 ^ (k/2))`) or a Rabin-style `X ^ (2 ^ k) = X` test (cost `Θ(2 ^ k)`)
would be cheaper.  Either could serve as the search condition in place of `NoZeroDiv`, which
enters the proof that the search succeeds only through `noZeroDiv_of_irreducible`.
-/

namespace UniqueGames.KhotODonnell.ComputableField

open Polynomial

/-! ## The bit/polynomial dictionary

`toPoly n` is the polynomial over `ZMod 2` whose `i`-th coefficient is the `i`-th bit of `n`.
It is noncomputable (as all of `Polynomial` is) and used only in proofs.
-/

/-- The polynomial over `ZMod 2` whose coefficients are the binary digits of `n`. -/
noncomputable def toPoly (n : ℕ) : Polynomial (ZMod 2) :=
  if h : n = 0 then 0
  else C (if n % 2 = 1 then 1 else 0) + X * toPoly (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) one_lt_two

@[simp] lemma toPoly_zero : toPoly 0 = 0 := by rw [toPoly]; simp

lemma toPoly_of_ne_zero {n : ℕ} (h : n ≠ 0) :
    toPoly n = C (if n % 2 = 1 then 1 else 0) + X * toPoly (n / 2) := by
  rw [toPoly]; simp [h]

/-- The dictionary: the `i`-th coefficient of `toPoly n` is the `i`-th bit of `n`. -/
lemma coeff_toPoly (n i : ℕ) : (toPoly n).coeff i = if n.testBit i then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two
      rw [toPoly_of_ne_zero hn, coeff_add]
      cases i with
      | zero =>
        rw [Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
          zero_mul, add_zero, Nat.testBit_zero]
        by_cases hm : n % 2 = 1 <;> simp [hm]
      | succ i =>
        rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add, coeff_X_mul,
          ih (n / 2) hlt i, Nat.testBit_add_one]

lemma toPoly_injective : Function.Injective toPoly := by
  intro a b hab
  refine Nat.eq_of_testBit_eq fun i => ?_
  have h : (toPoly a).coeff i = (toPoly b).coeff i := by rw [hab]
  rw [coeff_toPoly, coeff_toPoly] at h
  by_cases ha : a.testBit i <;> by_cases hb : b.testBit i <;> simp [ha, hb] at h ⊢

@[simp] lemma toPoly_eq_zero_iff (n : ℕ) : toPoly n = 0 ↔ n = 0 :=
  ⟨fun h => toPoly_injective (by simpa using h), fun h => by simp [h]⟩

/-- `toPoly` turns `Nat.xor` into addition. -/
lemma toPoly_xor (a b : ℕ) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, Nat.testBit_xor]
  by_cases ha : a.testBit i
  · by_cases hb : b.testBit i
    · simp [ha, hb]
      decide
    · simp [ha, hb]
  · by_cases hb : b.testBit i <;> simp [ha, hb]

/-- `toPoly` turns doubling into multiplication by `X`. -/
lemma toPoly_two_mul (n : ℕ) : toPoly (2 * n) = X * toPoly n := by
  refine Polynomial.ext fun i => ?_
  cases i with
  | zero =>
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, coeff_toPoly,
      Nat.testBit_zero, ite_eq_right (by simp [Nat.mul_mod_right])]
  | succ i =>
    have hd : 2 * n / 2 = n := by omega
    rw [coeff_X_mul, coeff_toPoly, coeff_toPoly, Nat.testBit_add_one, hd]

/-! ### Degrees -/

lemma degree_toPoly_lt {n k : ℕ} (h : n < 2 ^ k) : (toPoly n).degree < (k : WithBot ℕ) := by
  refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  have hik : k ≤ i := by exact_mod_cast hi
  have : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hik))
  simp [coeff_toPoly, this]

lemma natDegree_toPoly_eq {m k : ℕ} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) :
    (toPoly m).natDegree = k := by
  have hb : m.testBit k = true := by
    by_contra hb
    have hb' : m.testBit k = false := by simpa using hb
    have : m < 2 ^ k := by
      refine Nat.lt_pow_two_of_testBit m fun i hi => ?_
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hb'
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hlt))
    omega
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hi))
    simp [coeff_toPoly, this]
  · simp [coeff_toPoly, hb]

/-- If `n` is a `k+1`-bit number then its top bit is set. -/
lemma testBit_top {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : n.testBit k = true := by
  by_contra hb
  have hb' : n.testBit k = false := by simpa using hb
  have : n < 2 ^ k := by
    refine Nat.lt_pow_two_of_testBit n fun i hi => ?_
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hb'
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hlt))
  omega

/-! ## The proof-only quotient ring

`emb m n` is the class of `toPoly n` in `ZMod 2[X] / (toPoly m)`.  Everything about the computable
operations is proved by pushing it through `emb`.
-/

/-- The image of the bit pattern `n` in `ZMod 2[X] / (toPoly m)`. -/
noncomputable def emb (m n : ℕ) : AdjoinRoot (toPoly m) := AdjoinRoot.mk _ (toPoly n)

@[simp] lemma emb_zero (m : ℕ) : emb m 0 = 0 := by simp [emb]

lemma toPoly_one : toPoly 1 = 1 := by
  rw [toPoly_of_ne_zero (by norm_num)]
  norm_num

@[simp] lemma emb_one (m : ℕ) : emb m 1 = 1 := by simp [emb, toPoly_one]

@[simp] lemma emb_self (m : ℕ) : emb m m = 0 := AdjoinRoot.mk_self

lemma emb_xor (m a b : ℕ) : emb m (a ^^^ b) = emb m a + emb m b := by
  simp [emb, toPoly_xor]

lemma emb_two_mul (m n : ℕ) : emb m (2 * n) = AdjoinRoot.root (toPoly m) * emb m n := by
  rw [emb, emb, toPoly_two_mul, map_mul, AdjoinRoot.mk_X]

/-- The binary decomposition of `emb`. -/
lemma emb_decomp (m n : ℕ) :
    emb m n = (if n.testBit 0 then 1 else 0)
      + AdjoinRoot.root (toPoly m) * emb m (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [emb, toPoly_of_ne_zero hn, map_add, Nat.testBit_zero]
    have hX : AdjoinRoot.mk (toPoly m) (X * toPoly (n / 2))
        = AdjoinRoot.root (toPoly m) * emb m (n / 2) := by
      rw [map_mul, AdjoinRoot.mk_X, emb]
    rw [hX]
    congr 1
    by_cases hm : n % 2 = 1 <;> simp [hm]

/-! ### Injectivity on `k`-bit patterns -/

lemma emb_injOn {k m : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1)) {a b : ℕ}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : emb m a = emb m b) : a = b := by
  have hdvd : toPoly m ∣ toPoly a - toPoly b := by
    have := AdjoinRoot.mk_eq_mk.1 h
    simpa using this
  have hdeg : (toPoly a - toPoly b).degree < (toPoly m).degree := by
    have hm0 : toPoly m ≠ 0 := by
      simp only [ne_eq, toPoly_eq_zero_iff]
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have hmd : (toPoly m).degree = (k : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hm0, natDegree_toPoly_eq hm1 hm2]
    rw [hmd]
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (degree_toPoly_lt ha) (degree_toPoly_lt hb))
  have : toPoly a - toPoly b = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg
  exact toPoly_injective (sub_eq_zero.1 this)

/-! ## The computable operations

Everything from here on is `#eval`-able: `Nat.xor`, a shift-and-add multiplication, and a search.
-/

/-- Multiplication by `X` on `k`-bit patterns, reducing modulo the `k+1`-bit pattern `m`. -/
def xtimes (k m x : ℕ) : ℕ := if 2 * x < 2 ^ k then 2 * x else (2 * x) ^^^ m

/-- Shift-and-add multiplication, consuming the lowest `f` bits of `a`. -/
def mulAux (k m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b => (if a.testBit 0 then b else 0) ^^^ mulAux k m f (a / 2) (xtimes k m b)

/-- Multiplication of `k`-bit patterns modulo the `k+1`-bit pattern `m`. -/
def mulN (k m a b : ℕ) : ℕ := mulAux k m k a b

lemma xtimes_lt {k m x : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1)) (hx : x < 2 ^ k) :
    xtimes k m x < 2 ^ k := by
  rw [xtimes]
  split
  · assumption
  · rename_i h
    have hlo : 2 ^ k ≤ 2 * x := by omega
    have hhi : 2 * x < 2 ^ (k + 1) := by rw [pow_succ]; omega
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [Nat.testBit_xor, testBit_top hlo hhi, testBit_top hm1 hm2]; rfl
    · have h1 : (2 * x).testBit i =false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) hlt))
      have h2 : m.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) hlt))
      rw [Nat.testBit_xor, h1, h2]; rfl

lemma mulAux_lt {k m : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1)) :
    ∀ (f a b : ℕ), b < 2 ^ k → mulAux k m f a b < 2 ^ k := by
  intro f
  induction f with
  | zero => intro a b _; exact Nat.two_pow_pos k
  | succ f ih =>
    intro a b hb
    rw [mulAux]
    refine Nat.xor_lt_two_pow ?_ (ih _ _ (xtimes_lt hm1 hm2 hb))
    split
    · exact hb
    · exact Nat.two_pow_pos k

lemma mulN_lt {k m a b : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1)) (hb : b < 2 ^ k) :
    mulN k m a b < 2 ^ k := mulAux_lt hm1 hm2 k a b hb

/-! ### Correctness of the operations -/

lemma emb_xtimes (k m x : ℕ) :
    emb m (xtimes k m x) = AdjoinRoot.root (toPoly m) * emb m x := by
  rw [xtimes]
  split
  · exact emb_two_mul m x
  · rw [emb_xor, emb_two_mul, emb_self, add_zero]

lemma emb_mulAux (k m : ℕ) : ∀ (f a b : ℕ), a < 2 ^ f →
    emb m (mulAux k m f a b) = emb m a * emb m b := by
  intro f
  induction f with
  | zero =>
    intro a b ha
    have h0 : a = 0 := by simpa using ha
    subst h0
    simp [mulAux]
  | succ f ih =>
    intro a b ha
    have ha2 : a / 2 < 2 ^ f := by
      rw [pow_succ] at ha; omega
    have hb : emb m (if a.testBit 0 then b else 0)
        = (if a.testBit 0 then 1 else 0) * emb m b := by
      by_cases h : a.testBit 0 <;> simp [h]
    rw [mulAux, emb_xor, ih _ _ ha2, emb_xtimes, hb, emb_decomp m a]
    ring

lemma emb_mulN {k m a b : ℕ} (ha : a < 2 ^ k) :
    emb m (mulN k m a b) = emb m a * emb m b := emb_mulAux k m k a b ha

/-! ## The modulus search -/

/-- The (decidable) condition that the `k`-bit ring modulo `m` has no zero divisors. -/
def NoZeroDiv (k m : ℕ) : Prop :=
  ∀ a < 2 ^ k, ∀ b < 2 ^ k, mulN k m a b = 0 → a = 0 ∨ b = 0

instance (k m : ℕ) : Decidable (NoZeroDiv k m) := by
  unfold NoZeroDiv; infer_instance

/-- The offset of the modulus: the least `i` for which `2 ^ k + i` works, cut off at `2 ^ k`
so that the search is visibly total (the cut-off never triggers: see `koIdx_lt`). -/
def koIdx (k : ℕ) : ℕ :=
  Nat.find (p := fun i => NoZeroDiv k (2 ^ k + i) ∨ 2 ^ k ≤ i) ⟨2 ^ k, Or.inr le_rfl⟩

/-- The modulus: a `k+1`-bit pattern standing for a degree-`k` polynomial over `ZMod 2` whose
quotient ring has no zero divisors. -/
def koMod (k : ℕ) : ℕ := 2 ^ k + koIdx k

lemma koIdx_le (k : ℕ) : koIdx k ≤ 2 ^ k := Nat.find_le (Or.inr le_rfl)

lemma koIdx_spec (k : ℕ) : NoZeroDiv k (2 ^ k + koIdx k) ∨ 2 ^ k ≤ koIdx k :=
  Nat.find_spec (p := fun i => NoZeroDiv k (2 ^ k + i) ∨ 2 ^ k ≤ i) ⟨2 ^ k, Or.inr le_rfl⟩

/-! ### The search succeeds

The one mathematical input: a degree-`k` irreducible polynomial over `ZMod 2` exists,
so some `k+1`-bit pattern makes the quotient a domain.
-/

lemma toPoly_two_mul_add_one (n : ℕ) : toPoly (2 * n + 1) = 1 + X * toPoly n := by
  rw [toPoly_of_ne_zero (by omega), show (2 * n + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega, ite_eq_left rfl, Polynomial.C_1]

lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- `toPoly` hits every polynomial of degree at most `d`. -/
lemma exists_toPoly_eq : ∀ (d : ℕ) (p : Polynomial (ZMod 2)), p.natDegree ≤ d →
    ∃ n, n < 2 ^ (d + 1) ∧ toPoly n = p := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp
    rcases zmod_two_cases (p.coeff 0) with h | h
    · exact ⟨0, by norm_num, by rw [toPoly_zero, hc, h, map_zero]⟩
    · exact ⟨1, by norm_num, by rw [toPoly_one, hc, h, Polynomial.C_1]⟩
  | succ d ih =>
    intro p hp
    have hdiv : p.divX.natDegree ≤ d := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
    obtain ⟨n, hn, hnp⟩ := ih p.divX hdiv
    have hsplit : X * p.divX + C (p.coeff 0) = p := Polynomial.X_mul_divX_add p
    rcases zmod_two_cases (p.coeff 0) with h | h
    · refine ⟨2 * n, by rw [pow_succ]; omega, ?_⟩
      calc toPoly (2 * n) = X * p.divX := by rw [toPoly_two_mul, hnp]
        _ = X * p.divX + C (p.coeff 0) := by rw [h, map_zero, add_zero]
        _ = p := hsplit
    · refine ⟨2 * n + 1, by rw [pow_succ]; omega, ?_⟩
      calc toPoly (2 * n + 1) = 1 + X * p.divX := by rw [toPoly_two_mul_add_one, hnp]
        _ = X * p.divX + C (p.coeff 0) := by rw [h, Polynomial.C_1]; ring
        _ = p := hsplit

/-- A degree-`k` irreducible polynomial over `ZMod 2` exists.  Proved from the primitive
element theorem applied to `GaloisField 2 k`, whose degree over `ZMod 2` is `k`. -/
theorem exists_irreducible_natDegree_eq (k : ℕ) (hk : 0 < k) :
    ∃ f : Polynomial (ZMod 2), Irreducible f ∧ f.natDegree = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 k)
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite _ _
  refine ⟨minpoly (ZMod 2) α, minpoly.irreducible hint, ?_⟩
  have h1 : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) {α})
      = (minpoly (ZMod 2) α).natDegree := IntermediateField.adjoin.finrank hint
  rw [← h1, hα, IntermediateField.finrank_top']
  exact GaloisField.finrank (p := 2) (n := k) hk.ne'

lemma exists_mod_irreducible (k : ℕ) (hk : 0 < k) :
    ∃ m, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) ∧ Irreducible (toPoly m) := by
  obtain ⟨f, hf, hdeg⟩ := exists_irreducible_natDegree_eq k hk
  obtain ⟨m, hm, hmf⟩ := exists_toPoly_eq k f (by omega)
  refine ⟨m, ?_, hm, hmf ▸ hf⟩
  by_contra hlt
  rw [not_le] at hlt
  have hd := degree_toPoly_lt hlt
  rw [hmf, Polynomial.degree_eq_natDegree hf.ne_zero, hdeg] at hd
  exact absurd hd (lt_irrefl _)

lemma noZeroDiv_of_irreducible {k m : ℕ} (hm1 : 2 ^ k ≤ m) (hm2 : m < 2 ^ (k + 1))
    (hirr : Irreducible (toPoly m)) : NoZeroDiv k m := by
  have : Fact (Irreducible (toPoly m)) := ⟨hirr⟩
  intro a ha b hb hab
  have h0 : emb m a * emb m b = 0 := by rw [← emb_mulN ha, hab, emb_zero]
  rcases mul_eq_zero.1 h0 with h | h
  · exact Or.inl (emb_injOn hm1 hm2 ha (Nat.two_pow_pos k) (by rw [h, emb_zero]))
  · exact Or.inr (emb_injOn hm1 hm2 hb (Nat.two_pow_pos k) (by rw [h, emb_zero]))

lemma exists_good_idx (k : ℕ) : ∃ i, i < 2 ^ k ∧ NoZeroDiv k (2 ^ k + i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, by norm_num, fun a ha _ _ _ => Or.inl (by simpa using ha)⟩
  · obtain ⟨m, hm1, hm2, hirr⟩ := exists_mod_irreducible k hk
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    refine ⟨m - 2 ^ k, by omega, ?_⟩
    rw [show 2 ^ k + (m - 2 ^ k) = m by omega]
    exact noZeroDiv_of_irreducible hm1 hm2 hirr

lemma koIdx_lt (k : ℕ) : koIdx k < 2 ^ k := by
  obtain ⟨i, hi, hnz⟩ := exists_good_idx k
  exact lt_of_le_of_lt (Nat.find_le (Or.inl hnz)) hi

lemma koMod_lb (k : ℕ) : 2 ^ k ≤ koMod k := Nat.le_add_right _ _

lemma koMod_ub (k : ℕ) : koMod k < 2 ^ (k + 1) := by
  have h := koIdx_lt k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [koMod]; omega

lemma koMod_noZeroDiv (k : ℕ) : NoZeroDiv k (koMod k) := by
  rcases koIdx_spec k with h | h
  · exact h
  · exact absurd h (not_le.2 (koIdx_lt k))

-- The search evaluates: `koMod` finds `X`, `X² + X + 1`, `X³ + X + 1`
-- and `X⁴ + X + 1` (as bit patterns `2, 7, 11, 19`).
#guard (koMod 1, koMod 2, koMod 3, koMod 4) = (2, 7, 11, 19)

/-! ## The carrier

`KoF k` is `Fin (2 ^ k)` under a fresh name, so that the `Fin` modular ring structure does not
leak in.  All of its algebraic operations are computable.
-/

/-- The carrier of the computable field of order `2 ^ k`: the `k`-bit patterns. -/
def KoF (k : ℕ) : Type := Fin (2 ^ k)

namespace KoF

variable {k : ℕ}

instance : DecidableEq (KoF k) := inferInstanceAs (DecidableEq (Fin (2 ^ k)))

instance : Fintype (KoF k) := Fin.fintype (2 ^ k)

@[simp] lemma card_eq (k : ℕ) : Fintype.card (KoF k) = 2 ^ k := Fintype.card_fin _

/-- The underlying natural number of an element. -/
def val (a : KoF k) : ℕ := Fin.val (a : Fin (2 ^ k))

lemma val_lt (a : KoF k) : a.val < 2 ^ k := Fin.isLt _

@[ext] lemma ext {a b : KoF k} (h : a.val = b.val) : a = b := Fin.val_injective h

/-- The element with a given (bounded) bit pattern. -/
def mk (n : ℕ) (h : n < 2 ^ k) : KoF k := (⟨n, h⟩ : Fin (2 ^ k))

@[simp] lemma val_mk (n : ℕ) (h : n < 2 ^ k) : (mk n h : KoF k).val = n := rfl

instance : Zero (KoF k) := ⟨mk 0 (Nat.two_pow_pos k)⟩

instance [NeZero k] : One (KoF k) :=
  ⟨mk 1 (Nat.one_lt_two_pow_iff.2 (NeZero.ne k))⟩

instance : Add (KoF k) :=
  ⟨fun a b => mk (a.val ^^^ b.val) (Nat.xor_lt_two_pow a.val_lt b.val_lt)⟩

instance : Neg (KoF k) := ⟨id⟩

instance : Mul (KoF k) :=
  ⟨fun a b => mk (mulN k (koMod k) a.val b.val)
    (mulN_lt (koMod_lb k) (koMod_ub k) b.val_lt)⟩

@[simp] lemma val_zero : (0 : KoF k).val = 0 := rfl
@[simp] lemma val_one [NeZero k] : (1 : KoF k).val = 1 := rfl
@[simp] lemma val_add (a b : KoF k) : (a + b).val = a.val ^^^ b.val := rfl
@[simp] lemma val_neg (a : KoF k) : (-a).val = a.val := rfl
@[simp] lemma val_mul (a b : KoF k) :
    (a * b).val = mulN k (koMod k) a.val b.val := rfl

/-! ### The embedding into the quotient ring (proofs only) -/

/-- The image of an element in `ZMod 2[X] / (toPoly (koMod k))`. -/
noncomputable def embF (a : KoF k) : AdjoinRoot (toPoly (koMod k)) := emb (koMod k) a.val

lemma embF_injective : Function.Injective (embF : KoF k → _) := fun _ _ h =>
  KoF.ext (emb_injOn (koMod_lb k) (koMod_ub k) (val_lt _) (val_lt _) h)

@[simp] lemma embF_zero : embF (0 : KoF k) = 0 := emb_zero _
@[simp] lemma embF_one [NeZero k] : embF (1 : KoF k) = 1 := emb_one _
@[simp] lemma embF_add (a b : KoF k) : embF (a + b) = embF a + embF b := emb_xor _ _ _
@[simp] lemma embF_mul (a b : KoF k) : embF (a * b) = embF a * embF b := emb_mulN (val_lt a)

/-! ### The commutative ring structure -/

instance [NeZero k] : CommRing (KoF k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := KoF.ext (by simp [Nat.xor_assoc])
  zero_add a := KoF.ext (by simp)
  add_zero a := KoF.ext (by simp)
  add_comm a b := KoF.ext (by simp [Nat.xor_comm])
  neg_add_cancel a := KoF.ext (by simp)
  mul_assoc a b c := embF_injective (by simp [mul_assoc])
  one_mul a := embF_injective (by simp)
  mul_one a := embF_injective (by simp)
  mul_comm a b := embF_injective (by simp [mul_comm])
  left_distrib a b c := embF_injective (by simp [mul_add])
  right_distrib a b c := embF_injective (by simp [add_mul])
  zero_mul a := embF_injective (by simp)
  mul_zero a := embF_injective (by simp)

instance [NeZero k] : Nontrivial (KoF k) :=
  ⟨⟨0, 1, fun h => by simpa using congrArg KoF.val h⟩⟩

/-! ### The field structure

Inversion is `a ↦ a ^ (2 ^ k - 2)`, which is computable; that it inverts is
`FiniteField.pow_card_sub_one_eq_one` applied to the (noncomputable) field structure that any
finite domain carries.
-/

instance [NeZero k] : NoZeroDivisors (KoF k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hv : mulN k (koMod k) a.val b.val = 0 := congrArg KoF.val h
    rcases koMod_noZeroDiv k a.val (val_lt a) b.val (val_lt b) hv with h' | h'
    · exact Or.inl (KoF.ext (by simpa using h'))
    · exact Or.inr (KoF.ext (by simpa using h'))

instance [NeZero k] : IsDomain (KoF k) := NoZeroDivisors.to_isDomain _

lemma two_le_card [NeZero k] : 2 ≤ 2 ^ k := Nat.one_lt_two_pow_iff.2 (NeZero.ne k)

lemma pow_card_sub_one [NeZero k] (a : KoF k) (h : a ≠ 0) : a ^ (2 ^ k - 1) = 1 := by
  let := Fintype.fieldOfDomain (KoF k)
  have hpow := FiniteField.pow_card_sub_one_eq_one a h
  rwa [card_eq] at hpow

lemma mul_pow_card_sub_two [NeZero k] (a : KoF k) (h : a ≠ 0) :
    a * (if a = 0 then 0 else a ^ (2 ^ k - 2)) = 1 := by
  rw [ite_eq_right h, ← pow_succ', show 2 ^ k - 2 + 1 = 2 ^ k - 1 by have := two_le_card (k := k); omega]
  exact pow_card_sub_one a h

instance [NeZero k] : Field (KoF k) where
  inv a := if a = 0 then 0 else a ^ (2 ^ k - 2)
  mul_inv_cancel a h := mul_pow_card_sub_two a h
  inv_zero := ite_eq_left rfl
  nnqsmul := _
  qsmul := _

-- The field operations evaluate: in `GF(16) = ZMod 2[X]/(X⁴+X+1)`,
-- the inverse of `X + 1` (pattern `3`) is `X³ + X² + X` (pattern `14`).
#guard ((KoF.mk (k := 4) 3 (by norm_num))⁻¹).val = 14
#guard ((KoF.mk (k := 4) 3 (by norm_num)) * (KoF.mk (k := 4) 3 (by norm_num))⁻¹).val = 1

end KoF

/-! ## The field kernel

Assembling `FieldKernel L`: the functional `phi` is the constant coefficient, and the levels are
the monomials `X ^ j` for `j < L ≤ k`, whose nonempty subset sums are the nonzero bit patterns
supported on `{0, …, L-1}`.
-/

open Boolean.QuasirandomField

variable {L k : ℕ}

/-- The `j`-th level: the bit pattern `2 ^ j`, i.e. the monomial `X ^ j`. -/
def alphaF (hLk : L ≤ k) (j : Fin L) : KoF k :=
  KoF.mk (2 ^ (j : ℕ)) (Nat.pow_lt_pow_right one_lt_two (lt_of_lt_of_le j.isLt hLk))

@[simp] lemma val_alphaF (hLk : L ≤ k) (j : Fin L) : (alphaF hLk j).val = 2 ^ (j : ℕ) := rfl

/-- The bits of a subset sum of levels are exactly the membership bits of the subset. -/
lemma testBit_sum_alphaF [NeZero k] (hLk : L ≤ k) (S : Finset (Fin L)) (j₀ : Fin L) :
    (∑ j ∈ S, alphaF hLk j).val.testBit (j₀ : ℕ) = decide (j₀ ∈ S) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, KoF.val_add, Nat.testBit_xor, ih, val_alphaF,
      Nat.testBit_two_pow]
    by_cases hj : j₀ = a
    · subst hj
      have : j₀ ∉ S := ha
      simp [this]
    · have hne : ¬((a : ℕ) = (j₀ : ℕ)) := fun h => hj (Fin.val_injective h).symm
      simp [hne, hj]

lemma sum_alphaF_ne_zero [NeZero k] (hLk : L ≤ k) (S : Finset (Fin L)) (hS : S.Nonempty) :
    ∑ j ∈ S, alphaF hLk j ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := hS
  intro h
  have hbit := testBit_sum_alphaF hLk S j₀
  rw [h] at hbit
  simp [hj₀] at hbit

/-- The `Bool`-valued additive functional: the constant coefficient. -/
def phiF (a : KoF k) : Bool := a.val.testBit 0

lemma phiF_add [NeZero k] (u v : KoF k) : phiF (u + v) = (phiF u != phiF v) := by
  rw [phiF, phiF, phiF, KoF.val_add, Nat.testBit_xor]

/-- The computable field kernel of cardinality `2 ^ k`, with `L` levels. -/
def koFieldKernel (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) : FieldKernel L :=
  haveI : NeZero k := ⟨hk.ne'⟩
  { Carrier := KoF k
    add_self := fun x => KoF.ext (by simp)
    phi := phiF
    phi_add := phiF_add
    phi_nontrivial := ⟨1, by simp [phiF]⟩
    alpha := alphaF hLk
    alpha_sum_ne_zero := sum_alphaF_ne_zero hLk }

/-- A `GF(16)` kernel with three levels, used only in the evaluation checks below. -/
private def kernel4 : FieldKernel 3 := koFieldKernel 3 4 (by norm_num) (by norm_num)

-- The whole kernel evaluates: `phi (X² · X²) = phi (X⁴) = phi (X + 1) = true`, while
-- `phi (1 · X²) = phi (X²) = false`.
#guard (kernel4.phi (kernel4.alpha 2 * kernel4.alpha 2),
    kernel4.phi (kernel4.alpha 0 * kernel4.alpha 2)) = (true, false)

/-- The computable kernel has exactly `2 ^ k` elements. -/
theorem card_koFieldKernel (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) :
    Fintype.card (koFieldKernel L k hLk hk).Carrier = 2 ^ k := KoF.card_eq k

/-- The existential form: `Boolean.QuasirandomField.exists_fieldKernel` with a computable
witness.

`koField` in `UniqueGames.KhotODonnell.Construction.Blowup` is `(exists_fieldKernel …).choose`,
with `koField_card` its `.choose_spec`; it can be replaced by `koFieldKernel …` /
`card_koFieldKernel …` with no change to either statement. -/
theorem exists_fieldKernel_of_computable (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) :
    ∃ κ : FieldKernel L, Fintype.card κ.Carrier = 2 ^ k :=
  ⟨koFieldKernel L k hLk hk, card_koFieldKernel L k hLk hk⟩

end UniqueGames.KhotODonnell.ComputableField
