import PCP.BenSassonSudan.Theorem9.CanonicalExtension
import PCP.BenSassonSudan.Theorem9.OmegaCircuit
import CslibFrontier.Logics.Propositional.CNF

/-!
# Binary dictionary and prefix blocks for the CNF layout

`PCP.BenSassonSudan.Theorem9.OmegaCircuit` reduces step 1 of the proof of Theorem 9 of
Ben-Sasson–Sudan to a plain circuit statement in the omega (shuffle-exchange) network of width
`2 ^ k`: a list of `NetStep` columns, an injective placement of the variables among the input
words and an output word. That statement is `exists_omegaCircuit_of_cnf`, proved in
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`.

This file develops the combinatorial layout data used in that proof; it does not import
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`.

## The binary dictionary

The two structural maps of the network are

* `dn b v = (v 1, …, v (k-1), b)`, the predecessor of `v` with last bit `b`, and
* the prefix relation between words.

Reading a word big-endian as a natural number turns both into arithmetic:
`wnum (dn b v) = 2 * wnum v + b` when the first bit of `v` vanishes, and two
words share their first `r` bits exactly when their numbers agree after division
by `2 ^ (k - r)`.  `wpre v r` is the number encoded by the first `r` bits.

## Prefix blocks

A `PrefixBlocks k` is a partition of the `2 ^ k` words into *aligned blocks*: a
function `len` assigning to each word the codeword length of its block, subject
to the stability condition that words sharing the first `len v` bits get the same
length.  `PrefixBlocks.rep` is the representative (the base) of a
word's block; the fan-out pass of the layout broadcasts the value at `rep v` to
every `v`, and `fanoutPass_full` proves that `k` concrete copy columns do exactly that.

The file then defines the CNF layout `CnfLayout`, proves that the evaluation pass computes the
CNF on it (`CnfLayout.nodeVal_root`), and constructs a layout for every CNF whose
`layoutBudget` fits in the cube (`exists_cnfLayout`).
-/

namespace Cslib.Logic.PL.CNF

/-- The largest variable index, or zero for a formula without literals. -/
def maxVar (φ : CNF ℕ) : ℕ := φ.vars.toFinset.sup id

theorem literal_var_le_maxVar {φ : CNF ℕ} {c : Clause ℕ} {ℓ : Literal ℕ}
    (hc : c ∈ φ) (hℓ : ℓ ∈ c) : ℓ.1 ≤ φ.maxVar := by
  have hm : ℓ.1 ∈ φ.vars.toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨ℓ, List.mem_flatten_of_mem hc hℓ, rfl⟩)
  exact Finset.le_sup (f := id) hm

end Cslib.Logic.PL.CNF

namespace PCP.BenSassonSudan

open Cslib.Logic.PL
section

noncomputable section

/-! ## Bits of a word, read big-endian -/

/-- The `r`-th bit of `v` as a natural number, `0` outside the range. -/
def wbit {k : ℕ} (v : Fin k → Bool) (r : ℕ) : ℕ :=
  if h : r < k then (if v ⟨r, h⟩ then 1 else 0) else 0

theorem wbit_le_one {k : ℕ} (v : Fin k → Bool) (r : ℕ) : wbit v r ≤ 1 := by
  unfold wbit
  split
  · split <;> simp
  · simp

theorem wbit_of_lt {k : ℕ} (v : Fin k → Bool) {r : ℕ} (h : r < k) :
    wbit v r = if v ⟨r, h⟩ then 1 else 0 := by
  simp [wbit, h]

theorem wbit_eq_iff {k : ℕ} (v w : Fin k → Bool) {r : ℕ} (h : r < k) :
    wbit v r = wbit w r ↔ v ⟨r, h⟩ = w ⟨r, h⟩ := by
  rw [wbit_of_lt v h, wbit_of_lt w h]
  cases v ⟨r, h⟩ <;> cases w ⟨r, h⟩ <;> simp

/-- `wpre v r` is the natural number encoded by the first `r` bits of `v`, most
significant first. -/
def wpre {k : ℕ} (v : Fin k → Bool) : ℕ → ℕ
  | 0 => 0
  | (r + 1) => 2 * wpre v r + wbit v r

@[simp] theorem wpre_zero {k : ℕ} (v : Fin k → Bool) : wpre v 0 = 0 := rfl

theorem wpre_succ {k : ℕ} (v : Fin k → Bool) (r : ℕ) :
    wpre v (r + 1) = 2 * wpre v r + wbit v r := rfl

/-- The number encoded by a whole word. -/
def wnum {k : ℕ} (v : Fin k → Bool) : ℕ := wpre v k

theorem wpre_lt_two_pow {k : ℕ} (v : Fin k → Bool) (r : ℕ) : wpre v r < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb := wbit_le_one v r
    rw [wpre_succ, pow_succ]
    omega

theorem wnum_lt_two_pow {k : ℕ} (v : Fin k → Bool) : wnum v < 2 ^ k :=
  wpre_lt_two_pow v k

/-- Two words share their first `r` bits exactly when their `r`-bit prefixes
encode the same number. -/
theorem wpre_eq_iff {k : ℕ} (v w : Fin k → Bool) (r : ℕ) :
    wpre v r = wpre w r ↔ ∀ j : Fin k, j.val < r → v j = w j := by
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · intro h j hj
      have hb1 := wbit_le_one v r
      have hb2 := wbit_le_one w r
      rw [wpre_succ, wpre_succ] at h
      have hpre : wpre v r = wpre w r := by omega
      have hbit : wbit v r = wbit w r := by omega
      rcases Nat.lt_or_ge j.val r with hlt | hge
      · exact (ih.mp hpre) j hlt
      · have hjr : j.val = r := by omega
        have hrk : r < k := hjr ▸ j.isLt
        have := (wbit_eq_iff v w hrk).mp hbit
        have hje : j = ⟨r, hrk⟩ := Fin.ext hjr
        rw [hje]
        exact this
    · intro h
      have hpre : wpre v r = wpre w r := ih.mpr (fun j hj => h j (by omega))
      have hbit : wbit v r = wbit w r := by
        by_cases hrk : r < k
        · exact (wbit_eq_iff v w hrk).mpr (h ⟨r, hrk⟩ (by simp))
        · simp [wbit, hrk]
      rw [wpre_succ, wpre_succ, hpre, hbit]

/-- The word number determines the word. -/
theorem wnum_injective {k : ℕ} : Function.Injective (wnum (k := k)) := by
  intro v w h
  funext j
  exact (wpre_eq_iff v w k).mp h j j.isLt

/-! ### Truncating a word -/

/-- `wtrunc v r` keeps the first `r` bits of `v` and zeroes the rest.  It is the
representative of the aligned block of size `2 ^ (k - r)` containing `v`. -/
def wtrunc {k : ℕ} (v : Fin k → Bool) (r : ℕ) : Fin k → Bool :=
  fun j => if j.val < r then v j else false

theorem wtrunc_agree {k : ℕ} (v : Fin k → Bool) (r : ℕ) {j : Fin k} (hj : j.val < r) :
    wtrunc v r j = v j := by simp [wtrunc, hj]

theorem wpre_wtrunc_of_le {k : ℕ} (v : Fin k → Bool) {r s : ℕ} (h : s ≤ r) :
    wpre (wtrunc v r) s = wpre v s :=
  (wpre_eq_iff _ _ s).mpr (fun j hj => wtrunc_agree v r (by omega))

theorem wpre_wtrunc_of_ge {k : ℕ} (v : Fin k → Bool) {r : ℕ} :
    ∀ {s : ℕ}, r ≤ s → wpre (wtrunc v r) s = wpre v r * 2 ^ (s - r) := by
  intro s
  induction s with
  | zero =>
    intro h
    have hr : r = 0 := by omega
    simp [hr]
  | succ s ih =>
    intro h
    rcases Nat.lt_or_ge s r with hlt | hge
    · have hrs : r = s + 1 := by omega
      subst hrs
      simp [wpre_wtrunc_of_le v (le_refl (s + 1))]
    · have hb : wbit (wtrunc v r) s = 0 := by
        by_cases hsk : s < k
        · simp [wbit, hsk, wtrunc, Nat.not_lt.mpr hge]
        · simp [wbit, hsk]
      rw [wpre_succ, hb, ih hge, Nat.add_zero]
      have hs : s + 1 - r = (s - r) + 1 := by omega
      rw [hs, pow_succ]
      ring

theorem wnum_wtrunc {k : ℕ} (v : Fin k → Bool) {r : ℕ} (h : r ≤ k) :
    wnum (wtrunc v r) = wpre v r * 2 ^ (k - r) :=
  wpre_wtrunc_of_ge v h

/-! ### Prefixes are quotients -/

theorem wpre_add_div {k : ℕ} (v : Fin k → Bool) (r s : ℕ) :
    wpre v (r + s) / 2 ^ s = wpre v r := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hb := wbit_le_one v (r + s)
    have hp : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by ring
    have h1 : wpre v (r + (s + 1)) = 2 * wpre v (r + s) + wbit v (r + s) := by
      rw [show r + (s + 1) = (r + s) + 1 by omega, wpre_succ]
    have h2 : (2 * wpre v (r + s) + wbit v (r + s)) / 2 = wpre v (r + s) := by omega
    calc wpre v (r + (s + 1)) / 2 ^ (s + 1)
        = (2 * wpre v (r + s) + wbit v (r + s)) / (2 * 2 ^ s) := by rw [h1, hp]
      _ = (2 * wpre v (r + s) + wbit v (r + s)) / 2 / 2 ^ s := by
          rw [Nat.div_div_eq_div_mul]
      _ = wpre v (r + s) / 2 ^ s := by rw [h2]
      _ = wpre v r := ih

theorem wnum_div {k : ℕ} (v : Fin k → Bool) {r : ℕ} (h : r ≤ k) :
    wnum v / 2 ^ (k - r) = wpre v r := by
  have hkey := wpre_add_div v r (k - r)
  rw [show r + (k - r) = k from by omega] at hkey
  exact hkey

/-- Two words share their first `r` bits exactly when their numbers agree after
dividing by the block size `2 ^ (k - r)`. -/
theorem agree_iff_div_eq {k : ℕ} (v w : Fin k → Bool) {r : ℕ} (h : r ≤ k) :
    (∀ j : Fin k, j.val < r → v j = w j) ↔
      wnum v / 2 ^ (k - r) = wnum w / 2 ^ (k - r) := by
  rw [wnum_div v h, wnum_div w h]
  exact (wpre_eq_iff v w r).symm

/-! ### From numbers back to words -/

/-- The word encoding `n` big-endian. -/
def wordOfNat (k : ℕ) (n : ℕ) : Fin k → Bool := fun j => n.testBit (k - 1 - j.val)

theorem wpre_wordOfNat {k n : ℕ} (hn : n < 2 ^ k) :
    ∀ {r : ℕ}, r ≤ k → wpre (wordOfNat k n) r = n / 2 ^ (k - r) := by
  intro r
  induction r with
  | zero => intro _; simp [Nat.div_eq_of_lt hn]
  | succ r ih =>
    intro h
    have hr : r ≤ k := by omega
    have hrk : r < k := by omega
    obtain ⟨d, hd⟩ : ∃ d, k - r = d + 1 := ⟨k - r - 1, by omega⟩
    have hd' : k - (r + 1) = d := by omega
    have hbit : wbit (wordOfNat k n) r = n / 2 ^ d % 2 := by
      rw [wbit_of_lt _ hrk]
      show (if Nat.testBit n (k - 1 - r) then 1 else 0) = n / 2 ^ d % 2
      rw [show k - 1 - r = d from by omega, Nat.testBit_eq_decide_div_mod_eq]
      have hlt : n / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases hb : n / 2 ^ d % 2 = 1
      · simp [hb]
      · have h0 : n / 2 ^ d % 2 = 0 := by omega
        simp [h0]
    have hdiv : n / 2 ^ (k - r) = n / 2 ^ d / 2 := by
      rw [hd, pow_succ, Nat.div_div_eq_div_mul]
    rw [wpre_succ, ih hr, hbit, hd', hdiv]
    omega

@[simp] theorem wnum_wordOfNat {k n : ℕ} (hn : n < 2 ^ k) :
    wnum (wordOfNat k n) = n := by
  have := wpre_wordOfNat hn (le_refl k)
  simpa [wnum] using this

theorem wordOfNat_wnum {k : ℕ} (v : Fin k → Bool) : wordOfNat k (wnum v) = v :=
  wnum_injective (wnum_wordOfNat (wnum_lt_two_pow v))

/-! ### The `dn` step in numbers -/

/-- Reading the predecessor `dn b v` shifts the number left and appends `b`,
provided the leading bit of `v` (which `dn` drops) vanishes. -/
theorem wpre_dn {k : ℕ} (b : Bool) (v : Fin k → Bool) (h0 : ∀ h : 0 < k, v ⟨0, h⟩ = false) :
    ∀ {r : ℕ}, r < k → wpre (dn b v) r = wpre v (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro hr
    simp [wpre_succ, wbit_of_lt v hr, h0 hr]
  | succ r ih =>
    intro hr
    have hrk : r < k := by omega
    have hb : wbit (dn b v) r = wbit v (r + 1) := by
      rw [wbit_of_lt _ hrk, wbit_of_lt v hr]
      have : dn b v ⟨r, hrk⟩ = v ⟨r + 1, hr⟩ := by simp [dn, hr]
      rw [this]
    rw [wpre_succ, ih hrk, hb]
    exact (wpre_succ v (r + 1)).symm

theorem wnum_dn {k : ℕ} [NeZero k] (b : Bool) (v : Fin k → Bool)
    (h0 : v (firstBit : Fin k) = false) :
    wnum (dn b v) = 2 * wnum v + (if b then 1 else 0) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h0' : ∀ h : 0 < k, v ⟨0, h⟩ = false := fun _ => h0
  have hkey : wpre (dn b v) (k - 1) = wpre v k := by
    have := wpre_dn b v h0' (r := k - 1) (by omega)
    rwa [show k - 1 + 1 = k from by omega] at this
  have hlast : wbit (dn b v) (k - 1) = (if b then 1 else 0) := by
    rw [wbit_of_lt _ (by omega : k - 1 < k)]
    have : dn b v ⟨k - 1, by omega⟩ = b := by
      have := dn_lastBit (k := k) b v
      simpa [lastBit] using this
    rw [this]
  have : wnum (dn b v) = wpre (dn b v) ((k - 1) + 1) := by
    rw [show k - 1 + 1 = k from by omega]; rfl
  rw [this, wpre_succ, hkey, hlast]
  rfl

/-! ## Prefix blocks

A partition of the `2 ^ k` words into aligned blocks, given by the length
`len v` of the codeword of the block containing `v`.  `len_stable` is the
prefix-code condition: the block is already determined by the first `len v`
bits, so every word sharing them lies in the same block. -/

/-- A partition of the words into aligned blocks (a complete prefix code). -/
structure PrefixBlocks (k : ℕ) where
  /-- The codeword length of the block containing a word. -/
  len : (Fin k → Bool) → ℕ
  /-- Codewords are no longer than a word. -/
  len_le : ∀ v, len v ≤ k
  /-- The block is determined by the first `len v` bits of `v`. -/
  len_stable : ∀ v w, (∀ j : Fin k, j.val < len v → v j = w j) → len w = len v

namespace PrefixBlocks

variable {k : ℕ} (P : PrefixBlocks k)

/-- The representative (base word) of the block containing `v`: its codeword,
padded with zeros. -/
def rep (v : Fin k → Bool) : Fin k → Bool := wtrunc v (P.len v)

theorem rep_apply (v : Fin k → Bool) (j : Fin k) :
    P.rep v j = if j.val < P.len v then v j else false := rfl

theorem rep_agree {v : Fin k → Bool} {j : Fin k} (hj : j.val < P.len v) :
    P.rep v j = v j := wtrunc_agree v _ hj

theorem len_rep (v : Fin k → Bool) : P.len (P.rep v) = P.len v :=
  P.len_stable v (P.rep v) (fun _ hj => (P.rep_agree hj).symm)

theorem rep_rep (v : Fin k → Bool) : P.rep (P.rep v) = P.rep v := by
  funext j
  rw [rep_apply, len_rep, rep_apply]
  by_cases hj : j.val < P.len v <;> simp [hj]

/-- Words agreeing on the first `len v` bits lie in the same block. -/
theorem rep_eq_of_agree {v w : Fin k → Bool}
    (h : ∀ j : Fin k, j.val < P.len v → v j = w j) : P.rep w = P.rep v := by
  have hlen := P.len_stable v w h
  funext j
  rw [rep_apply, rep_apply, hlen]
  by_cases hj : j.val < P.len v
  · simp [hj, (h j hj).symm]
  · simp [hj]

end PrefixBlocks

/-! ## The fan-out pass

`k` copy columns broadcast, inside every block, the value at the block's
representative.  Tracing a word down one column drops its leading bit and
appends a chosen bit, so after `r` columns the word carries the untouched tail
`v r, …, v (k-1)` followed by the bits chosen so far — and those bits are
exactly the first `r` bits of `P.rep v`.  `wrot` undoes that rotation, which is
what makes the next choice a function of the *current* word: this is the
selector cascade.  -/

variable {k : ℕ}

/-- The word map realized by the first `r` columns of the fan-out pass: the tail
`v r, …, v (k-1)` followed by the first `r` bits of `P.rep v`. -/
def fanStage (P : PrefixBlocks k) (r : ℕ) (v : Fin k → Bool) : Fin k → Bool :=
  fun j => if h : j.val < k - r then v ⟨j.val + r, by omega⟩
    else P.rep v ⟨j.val - (k - r), by omega⟩

theorem fanStage_apply_lt (P : PrefixBlocks k) (r : ℕ) (v : Fin k → Bool) (j i : Fin k)
    (h : j.val < k - r) (hi : i.val = j.val + r) :
    fanStage P r v j = v i := by
  simp only [fanStage, h, ↓reduceDIte]
  congr 1
  exact Fin.ext hi.symm

theorem fanStage_apply_ge (P : PrefixBlocks k) (r : ℕ) (v : Fin k → Bool) (j i : Fin k)
    (h : ¬ j.val < k - r) (hi : i.val = j.val - (k - r)) :
    fanStage P r v j = P.rep v i := by
  simp only [fanStage, h, ↓reduceDIte]
  congr 1
  exact Fin.ext hi.symm

theorem fanStage_zero (P : PrefixBlocks k) (v : Fin k → Bool) : fanStage P 0 v = v := by
  funext j
  exact fanStage_apply_lt P 0 v j j (by omega) (by omega)

theorem fanStage_full (P : PrefixBlocks k) (v : Fin k → Bool) :
    fanStage P k v = P.rep v := by
  funext j
  exact fanStage_apply_ge P k v j j (by omega) (by omega)

/-- The rotation undoing the fan-out cascade after `r` columns. -/
def wrot (r : ℕ) (u : Fin k → Bool) : Fin k → Bool :=
  fun t => if h : t.val < r then u ⟨t.val + (k - r), by omega⟩ else u ⟨t.val - r, by omega⟩

/-- The word the cascade has reconstructed after `r` columns: the first `r` bits
of `P.rep v` followed by the untouched tail of `v`. -/
def wsplice (P : PrefixBlocks k) (r : ℕ) (v : Fin k → Bool) : Fin k → Bool :=
  fun t => if t.val < r then P.rep v t else v t

/-- **The cascade invariant.**  Rotating back the word reached after `r` columns gives
`wsplice P r v`: the first `r` bits of `P.rep v` followed by the untouched tail of `v`. -/
theorem wrot_fanStage (P : PrefixBlocks k) {r : ℕ} (hr : r ≤ k) (v : Fin k → Bool) :
    wrot r (fanStage P r v) = wsplice P r v := by
  funext t
  by_cases ht : t.val < r
  · have h1 : wrot r (fanStage P r v) t
        = fanStage P r v ⟨t.val + (k - r), by omega⟩ := by
      simp only [wrot, ht, ↓reduceDIte]
    rw [h1, fanStage_apply_ge P r v _ t (by simp) (by simp)]
    simp [wsplice, ht]
  · have h1 : wrot r (fanStage P r v) t
        = fanStage P r v ⟨t.val - r, by omega⟩ := by
      simp only [wrot, ht, ↓reduceDIte]
    rw [h1, fanStage_apply_lt P r v _ t (by simp; omega) (by simp; omega)]
    simp [wsplice, ht]

theorem len_wsplice (P : PrefixBlocks k) (r : ℕ) (v : Fin k → Bool) :
    P.len (wsplice P r v) = P.len v := by
  refine P.len_stable v _ (fun j hj => ?_)
  by_cases h : j.val < r
  · simp [wsplice, h, P.rep_agree hj]
  · simp [wsplice, h]

/-- The selector of the `(r+1)`-st column of the fan-out pass: rotate the current
word back, ask the block structure whether the codeword has already ended, and
copy the leading bit if it has not. -/
def fanSel [NeZero k] (P : PrefixBlocks k) (r : ℕ) (u : Fin k → Bool) : Bool :=
  if r < P.len (wrot r u) then u (firstBit : Fin k) else false

theorem fanSel_fanStage [NeZero k] (P : PrefixBlocks k) {r : ℕ} (hr : r < k) (v : Fin k → Bool) :
    fanSel P r (fanStage P r v) = P.rep v ⟨r, hr⟩ := by
  have hfirst : fanStage P r v (firstBit : Fin k) = v ⟨r, hr⟩ :=
    fanStage_apply_lt P r v _ _ (by simp [firstBit]; omega) (by simp [firstBit])
  rw [fanSel, wrot_fanStage P (le_of_lt hr) v, len_wsplice, hfirst, P.rep_apply]

/-- One column of the cascade. -/
theorem fanStage_succ [NeZero k] (P : PrefixBlocks k) {r : ℕ} (hr : r < k) (v : Fin k → Bool) :
    fanStage P (r + 1) v = dn (fanSel P r (fanStage P r v)) (fanStage P r v) := by
  rw [fanSel_fanStage P hr v]
  funext j
  by_cases hj : j.val + 1 < k
  · have hdn : dn (P.rep v ⟨r, hr⟩) (fanStage P r v) j
        = fanStage P r v ⟨j.val + 1, hj⟩ := by simp [dn, hj]
    rw [hdn]
    by_cases hlt : j.val + 1 < k - r
    · rw [fanStage_apply_lt P r v _ ⟨j.val + (r + 1), by omega⟩ hlt (by simp; omega),
        fanStage_apply_lt P (r + 1) v j ⟨j.val + (r + 1), by omega⟩ (by omega) (by simp)]
    · rw [fanStage_apply_ge P r v _ ⟨j.val + 1 - (k - r), by omega⟩ hlt (by simp),
        fanStage_apply_ge P (r + 1) v j ⟨j.val + 1 - (k - r), by omega⟩ (by omega)
          (by simp; omega)]
  · have hjk : j.val = k - 1 := by omega
    have hdn : dn (P.rep v ⟨r, hr⟩) (fanStage P r v) j = P.rep v ⟨r, hr⟩ := by
      simp [dn, hj]
    rw [hdn, fanStage_apply_ge P (r + 1) v j ⟨r, hr⟩ (by omega) (by simp; omega)]

/-- The first `r` copy columns of the fan-out pass, with selectors `fanSel P 0`, …,
`fanSel P (r - 1)`. -/
def fanoutPass [NeZero k] (P : PrefixBlocks k) : ℕ → List (NetStep k)
  | 0 => []
  | r + 1 => netStepCopy (fanSel P r) :: fanoutPass P r

theorem fanoutPass_correct [NeZero k] (P : PrefixBlocks k) (r : ℕ) (hr : r ≤ k) :
    (fanoutPass P r).length = r ∧
    ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      runCircuit (fanoutPass P r) x v = x (fanStage P r v) := by
  induction r with
  | zero =>
    constructor
    · rfl
    · intro x v
      rw [fanoutPass, runCircuit_nil, fanStage_zero]
  | succ r ih =>
    obtain ⟨hlen, hspec⟩ := ih (by omega)
    constructor
    · simp [fanoutPass, hlen]
    · intro x v
      rw [fanoutPass, runCircuit_cons,
        hspec ((netStepCopy (fanSel P r)).apply x) v,
        netStepCopy_apply, ← fanStage_succ P (by omega) v]

/-- **The fan-out pass.**  `k` copy columns broadcast, inside every block of the
prefix-block structure `P`, the value carried by the block's representative. -/
theorem fanoutPass_full [NeZero k] (P : PrefixBlocks k) :
    (fanoutPass P k).length = k ∧
    ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      runCircuit (fanoutPass P k) x v = x (P.rep v) := by
  obtain ⟨hlen, hspec⟩ := fanoutPass_correct P k le_rfl
  exact ⟨hlen, fun x v => by rw [hspec x v, fanStage_full]⟩

/-! ## The evaluation pass, read in numbers

At a word `v = 0^i t` of layer `i` the prefix tree of the network covers exactly
the words whose number lies in `[q * 2 ^ i, (q + 1) * 2 ^ i)`, where `q = wnum v`;
its two children carry `2 * q` and `2 * q + 1`.  So the tree is the ordinary
heap-indexed complete binary tree, and a node family may be given numerically. -/

/-- The value of the prefix tree at the node of level `i` with heap index `q`. -/
def nodeVal (G : ℕ → ℕ → Bool → Bool → Bool) (x : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => x q
  | (i + 1), q => G (i + 1) q (nodeVal G x i (2 * q)) (nodeVal G x i (2 * q + 1))

/-- The word-indexed node family realizing a numeric one. -/
def treeGate (k : ℕ) (G : ℕ → ℕ → Bool → Bool → Bool) :
    ℕ → (Fin k → Bool) → Bool → Bool → Bool :=
  fun i v a b => G (i + 1) (wnum v) a b

theorem wnum_false : wnum (fun _ : Fin k => false) = 0 := by
  have h : ∀ r, wpre (fun _ : Fin k => false) r = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [wpre_succ, ih, wbit]
  exact h k

theorem treeVal_eq_nodeVal [NeZero k] (G : ℕ → ℕ → Bool → Bool → Bool)
    (x : (Fin k → Bool) → Bool) :
    ∀ i : ℕ, i ≤ k → ∀ v : Fin k → Bool, (∀ j : Fin k, j.val < i → v j = false) →
      treeVal (treeGate k G) x i v
        = nodeVal G (fun n => x (wordOfNat k n)) i (wnum v) := by
  intro i
  induction i with
  | zero => intro _ v _; simp [treeVal, nodeVal, wordOfNat_wnum]
  | succ i ih =>
    intro hik v hv
    have hfirst : v (firstBit : Fin k) = false := hv firstBit (by simp [firstBit])
    have hdn : ∀ b : Bool, ∀ j : Fin k, j.val < i → (dn b v) j = false := by
      intro b j hj
      have hjk : j.val + 1 < k := by omega
      simp only [dn, hjk, ↓reduceDIte]
      exact hv _ (by simp; omega)
    rw [treeVal, ih (by omega) _ (hdn false), ih (by omega) _ (hdn true),
      wnum_dn false v hfirst, wnum_dn true v hfirst]
    simp [treeGate, nodeVal]

/-- **The evaluation pass.**  `k` gate columns evaluate a numeric node family at
the root, whose value lands at the all-zero word. -/
theorem treePassNum_full [NeZero k] (G : ℕ → ℕ → Bool → Bool → Bool) :
    (treePass (treeGate k G) k).length = k ∧
    ∀ x : (Fin k → Bool) → Bool,
      runCircuit (treePass (treeGate k G) k) x (fun _ => false)
        = nodeVal G (fun n => x (wordOfNat k n)) k 0 := by
  obtain ⟨hlen, hspec⟩ := treePass_correct (treeGate k G) k le_rfl
  refine ⟨hlen, fun x => ?_⟩
  rw [hspec x (fun _ => false) (fun _ _ => rfl),
    treeVal_eq_nodeVal G x k le_rfl _ (fun _ _ => rfl), wnum_false]

/-! ## The layout of a CNF

The two layouts used in the CNF embedding — the variable-ordered one that the fan-out
pass fills and the clause-ordered one that the evaluation pass reads — live in
the *same* block partition: the variable blocks and the clause blocks are
distinct blocks of one complete prefix code, used at two different times (before
and after the routing pass).  A `CnfLayout` records that partition together with
the two placements, the literal carried by each occupied leaf, and the routing
source of each leaf. -/

/-- A clause layout reads each literal's variable and polarity and has a bound on its variable indices. -/
class LayoutLiteral (ι : Type) where
  variableIndex : ι → ℕ
  polarity : ι → Bool
  maxVar : List (List ι) → ℕ
  variableIndex_le_maxVar : ∀ {φ : List (List ι)} {c : List ι} {ℓ : ι},
    c ∈ φ → ℓ ∈ c → variableIndex ℓ ≤ maxVar φ

instance : LayoutLiteral (Literal ℕ) where
  variableIndex := Prod.fst
  polarity := Prod.snd
  maxVar := CNF.maxVar
  variableIndex_le_maxVar := CNF.literal_var_le_maxVar

variable {ι : Type} [LayoutLiteral ι]

def evalLayoutLiteral (α : ℕ → Bool) (ℓ : ι) : Bool :=
  α (LayoutLiteral.variableIndex ℓ) == LayoutLiteral.polarity ℓ

def evalLayoutClause (α : ℕ → Bool) (c : List ι) : Bool :=
  c.any (evalLayoutLiteral α)

def evalLayoutCNF (α : ℕ → Bool) (φ : List (List ι)) : Bool :=
  φ.all (evalLayoutClause α)

/-- The `c`-th clause of `φ` (empty outside the range). -/
def clauseAt (φ : List (List ι)) (c : ℕ) : List ι := φ.getD c []

theorem clauseAt_mem {φ : List (List ι)} {c : ℕ} (hc : c < φ.length) :
    clauseAt φ c ∈ φ := by
  have h : clauseAt φ c = φ[c] := by
    simp [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  rw [h]
  exact List.getElem_mem hc

/-- A layout of the CNF `φ` in the `2 ^ k` words of the omega network.

`bexp n` is the exponent of the aligned block containing the leaf `n`; the two
`bexp` conditions say that the blocks form a partition into *proper* aligned
blocks.  The variable blocks are based at `vbase j`, the clause blocks at
`cbase c` (of size at least two, so that the clause's disjunction has a gate to
sit on), the leaf `n` carries the literal `leafLit n`, and `src n` is the leaf of
the variable-ordered layout that the routing pass moves to `n`. -/
structure CnfLayout (φ : List (List ι)) (k : ℕ) where
  /-- Exponent of the aligned block containing the leaf. -/
  bexp : ℕ → ℕ
  /-- No block is the whole cube. -/
  bexp_lt : ∀ n, n < 2 ^ k → bexp n < k
  /-- Blocks are aligned and partition the leaves. -/
  bexp_stable : ∀ n m, n < 2 ^ k → m < 2 ^ k →
    n / 2 ^ bexp n = m / 2 ^ bexp n → bexp m = bexp n
  /-- The base of the block of variable `j`. -/
  vbase : ℕ → ℕ
  /-- Variable blocks lie in the cube. -/
  vbase_lt : ∀ j, j ≤ LayoutLiteral.maxVar φ → vbase j < 2 ^ k
  /-- Distinct variables get distinct blocks. -/
  vbase_inj : ∀ j j', j ≤ LayoutLiteral.maxVar φ → j' ≤ LayoutLiteral.maxVar φ → vbase j = vbase j' → j = j'
  /-- The base of the block of clause `c`. -/
  cbase : ℕ → ℕ
  /-- Clause blocks lie in the cube. -/
  cbase_lt : ∀ c, c < φ.length → cbase c < 2 ^ k
  /-- Clause blocks are aligned. -/
  cbase_align : ∀ c, c < φ.length → cbase c % 2 ^ bexp (cbase c) = 0
  /-- A clause block holds at least two leaves, so its disjunction has a gate. -/
  cbase_pos : ∀ c, c < φ.length → 1 ≤ bexp (cbase c)
  /-- Distinct clauses get distinct blocks. -/
  cbase_inj : ∀ c c', c < φ.length → c' < φ.length → cbase c = cbase c' → c = c'
  /-- The literal occupying a leaf, if any. -/
  leafLit : ℕ → Option (ι)
  /-- An occupied leaf lies in a clause block and holds a literal of that clause. -/
  leafLit_mem : ∀ n ℓ, n < 2 ^ k → leafLit n = some ℓ → ∃ c, c < φ.length ∧
    n / 2 ^ bexp (cbase c) = cbase c / 2 ^ bexp (cbase c) ∧ ℓ ∈ clauseAt φ c
  /-- Every literal of every clause occupies a leaf of that clause's block. -/
  leafLit_covers : ∀ c, c < φ.length → ∀ ℓ ∈ clauseAt φ c, ∃ n, n < 2 ^ k ∧
    n / 2 ^ bexp (cbase c) = cbase c / 2 ^ bexp (cbase c) ∧ leafLit n = some ℓ
  /-- The leaf of the variable-ordered layout routed to `n`. -/
  src : ℕ → ℕ
  /-- The routing stays in the cube. -/
  src_lt : ∀ n, n < 2 ^ k → src n < 2 ^ k
  /-- The routing is injective, hence a permutation of the cube. -/
  src_inj : ∀ n m, n < 2 ^ k → m < 2 ^ k → src n = src m → n = m
  /-- An occupied leaf is fed from the block of the variable of its literal. -/
  src_block : ∀ n ℓ, n < 2 ^ k → leafLit n = some ℓ →
    src n / 2 ^ bexp (src n) * 2 ^ bexp (src n) = vbase (LayoutLiteral.variableIndex ℓ)

namespace CnfLayout

variable {φ : List (List ι)} {k : ℕ} (L : CnfLayout φ k)

/-- The block partition of a layout, as a `PrefixBlocks`. -/
def blocks : PrefixBlocks k where
  len v := k - L.bexp (wnum v)
  len_le _ := Nat.sub_le _ _
  len_stable v w h := by
    have hv := wnum_lt_two_pow v
    have hw := wnum_lt_two_pow w
    have he : L.bexp (wnum v) < k := L.bexp_lt _ hv
    have hd := (agree_iff_div_eq v w (Nat.sub_le k (L.bexp (wnum v)))).mp h
    rw [show k - (k - L.bexp (wnum v)) = L.bexp (wnum v) from by omega] at hd
    rw [L.bexp_stable _ _ hv hw hd]

theorem wnum_rep (v : Fin k → Bool) :
    wnum (L.blocks.rep v)
      = wnum v / 2 ^ L.bexp (wnum v) * 2 ^ L.bexp (wnum v) := by
  have he : L.bexp (wnum v) < k := L.bexp_lt _ (wnum_lt_two_pow v)
  have hle : k - L.bexp (wnum v) ≤ k := Nat.sub_le _ _
  have h1 : wnum (L.blocks.rep v) = wpre v (k - L.bexp (wnum v))
      * 2 ^ (k - (k - L.bexp (wnum v))) := wnum_wtrunc v hle
  rw [h1, show k - (k - L.bexp (wnum v)) = L.bexp (wnum v) from by omega,
    ← wnum_div v hle, show k - (k - L.bexp (wnum v)) = L.bexp (wnum v) from by omega]

/-- The variable of an occupied leaf's literal is a variable of `φ`. -/
theorem leafLit_var_le {n : ℕ} {ℓ : ι} (hn : n < 2 ^ k)
    (h : L.leafLit n = some ℓ) : (LayoutLiteral.variableIndex ℓ) ≤ LayoutLiteral.maxVar φ := by
  obtain ⟨c, hc, _, hmem⟩ := L.leafLit_mem n ℓ hn h
  exact LayoutLiteral.variableIndex_le_maxVar (clauseAt_mem hc) hmem

/-- The masked, signed contribution of a leaf to its clause's disjunction. -/
def lmask (n : ℕ) (b : Bool) : Bool :=
  match L.leafLit n with
  | some ℓ => b == (LayoutLiteral.polarity ℓ)
  | none => false

/-- Does the subtree of the node `(i, q)` contain a clause block? -/
def usedNode (i q : ℕ) : Bool :=
  (List.range φ.length).any (fun c => L.cbase c / 2 ^ i == q)

/-- **The node family of the evaluation pass.**  A node at or inside a block
computes the disjunction of its subtree (the literal signs and the masking of
unoccupied leaves are applied at level one, where the children are leaves); a
node above the block level conjoins its children, ignoring a child whose subtree
contains no clause block. -/
def gate : ℕ → ℕ → Bool → Bool → Bool := fun i q a b =>
  if i ≤ L.bexp (q * 2 ^ i) then
    (if i = 1 then L.lmask (2 * q) a || L.lmask (2 * q + 1) b else a || b)
  else
    (if L.usedNode (i - 1) (2 * q) then a else true) &&
      (if L.usedNode (i - 1) (2 * q + 1) then b else true)

/-! ### Aligned-block arithmetic -/

theorem add_div_eq_of_mod_add_lt {M t d : ℕ} (hd : 0 < d) (h : M % d + t < d) :
    (M + t) / d = M / d := by
  have key : (M % d + t) + d * (M / d) = M + t := by
    have h1 : d * (M / d) + M % d = M := Nat.div_add_mod M d
    calc (M % d + t) + d * (M / d) = (d * (M / d) + M % d) + t := by ring
      _ = M + t := by rw [h1]
  rw [← key, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, Nat.zero_add]

theorem mod_add_pow_le {a e M : ℕ} (hae : a ≤ e) (hdvd : 2 ^ a ∣ M) :
    M % 2 ^ e + 2 ^ a ≤ 2 ^ e := by
  have hdvd2 : (2 : ℕ) ^ a ∣ 2 ^ e := pow_dvd_pow 2 hae
  obtain ⟨s, hs⟩ := (Nat.dvd_mod_iff hdvd2).mpr hdvd
  obtain ⟨u, hu⟩ := hdvd2
  have hlt : M % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [hs, hu] at hlt ⊢
  have hsu : s < u := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  calc 2 ^ a * s + 2 ^ a = 2 ^ a * (s + 1) := by ring
    _ ≤ 2 ^ a * u := Nat.mul_le_mul_left _ (by omega)

theorem add_div_eq_of_aligned {M t d : ℕ} (hd : 0 < d) (hM : M % d = 0) (ht : t < d) :
    (M + t) / d = M / d :=
  add_div_eq_of_mod_add_lt hd (by omega)

theorem mem_of_div_eq {a d n : ℕ} (hd : 0 < d) (ha : a % d = 0) (h : n / d = a / d) :
    a ≤ n ∧ n < a + d := by
  have h1 : a / d * d = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
  have h2 : n / d * d ≤ n := Nat.div_mul_le_self n d
  have h3 : n < n / d * d + d := by
    have h4 : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have h5 : n % d < d := Nat.mod_lt _ hd
    calc n = d * (n / d) + n % d := h4.symm
      _ < d * (n / d) + d := Nat.add_lt_add_left h5 _
      _ = n / d * d + d := by ring
  rw [h, h1] at h2 h3
  exact ⟨h2, h3⟩

theorem eq_of_div_eq {a b d : ℕ} (ha : a % d = 0) (hb : b % d = 0) (h : a / d = b / d) :
    a = b := by
  have h1 : a / d * d = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)
  have h2 : b / d * d = b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
  rw [← h1, ← h2, h]

/-- **A node at or below block level lies inside a single block.** -/
theorem block_of_node {i q t : ℕ} (hi : i ≤ L.bexp (q * 2 ^ i)) (ht : t < 2 ^ i) :
    (q * 2 ^ i + t) / 2 ^ L.bexp (q * 2 ^ i)
      = (q * 2 ^ i) / 2 ^ L.bexp (q * 2 ^ i) := by
  refine add_div_eq_of_mod_add_lt (Nat.two_pow_pos _) ?_
  have h := mod_add_pow_le hi (dvd_mul_left (2 ^ i) q)
  omega

/-- **The two halves of a node above block level are again at most at block
level.**  Otherwise the right half's block, being aligned and larger than the
node, would swallow the left half as well. -/
theorem bexp_right_le {i q : ℕ} (hq : q * 2 ^ (i + 1) < 2 ^ k)
    (hq' : (2 * q + 1) * 2 ^ i < 2 ^ k) (h : L.bexp (q * 2 ^ (i + 1)) ≤ i) :
    L.bexp ((2 * q + 1) * 2 ^ i) ≤ i := by
  by_contra hcon
  push Not at hcon
  set E := L.bexp ((2 * q + 1) * 2 ^ i) with hE
  have hM' : (2 * q + 1) * 2 ^ i = q * 2 ^ (i + 1) + 2 ^ i := by ring
  have hle : i + 1 ≤ E := hcon
  have hmod := mod_add_pow_le (a := i + 1) (e := E) hle (dvd_mul_left (2 ^ (i + 1)) q)
  have hpow : (2 : ℕ) ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hkey : (2 * q + 1) * 2 ^ i / 2 ^ E = q * 2 ^ (i + 1) / 2 ^ E := by
    rw [hM']
    refine add_div_eq_of_mod_add_lt (Nat.two_pow_pos _) ?_
    omega
  have hstab := L.bexp_stable _ _ hq' hq hkey
  omega

/-! ### Identifying clause blocks -/

/-- Every leaf of a clause's block has that block's exponent. -/
theorem bexp_of_inClause {c n : ℕ} (hc : c < φ.length) (hn : n < 2 ^ k)
    (h : n / 2 ^ L.bexp (L.cbase c) = L.cbase c / 2 ^ L.bexp (L.cbase c)) :
    L.bexp n = L.bexp (L.cbase c) :=
  L.bexp_stable _ _ (L.cbase_lt c hc) hn h.symm

/-- Two clause blocks that meet are the same clause. -/
theorem clause_unique {c d : ℕ} (hc : c < φ.length) (hd : d < φ.length)
    (h : L.cbase d / 2 ^ L.bexp (L.cbase c) = L.cbase c / 2 ^ L.bexp (L.cbase c)) :
    d = c := by
  have hbd : L.bexp (L.cbase d) = L.bexp (L.cbase c) :=
    L.bexp_of_inClause hc (L.cbase_lt d hd) h
  have h1 : L.cbase d % 2 ^ L.bexp (L.cbase c) = 0 := by
    rw [← hbd]; exact L.cbase_align d hd
  exact L.cbase_inj d c hd hc (eq_of_div_eq h1 (L.cbase_align c hc) h)

/-- An aligned block inside the cube does not overrun it. -/
theorem aligned_add_le {M e : ℕ} (hek : e ≤ k) (hM : M % 2 ^ e = 0) (hlt : M < 2 ^ k) :
    M + 2 ^ e ≤ 2 ^ k := by
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
  have h1 : M / 2 ^ e * 2 ^ e = M := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hM)
  have h2 : M / 2 ^ e < 2 ^ (k - e) := by
    rw [hsplit, ← h1] at hlt
    exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
  calc M + 2 ^ e = (M / 2 ^ e + 1) * 2 ^ e := by rw [add_mul, h1, one_mul]
    _ ≤ 2 ^ (k - e) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ k := hsplit.symm

/-- A clause's block lies inside the cube. -/
theorem cbase_add_le {c : ℕ} (hc : c < φ.length) :
    L.cbase c + 2 ^ L.bexp (L.cbase c) ≤ 2 ^ k :=
  aligned_add_le (le_of_lt (L.bexp_lt _ (L.cbase_lt c hc))) (L.cbase_align c hc)
    (L.cbase_lt c hc)

/-- **A node exactly at block level carrying a clause base is that clause's
block.** -/
theorem node_eq_cbase {i q c : ℕ} (hc : c < φ.length) (hq : q * 2 ^ i < 2 ^ k)
    (hb : L.bexp (q * 2 ^ i) = i) (hin : q * 2 ^ i ≤ L.cbase c)
    (hlt : L.cbase c < q * 2 ^ i + 2 ^ i) :
    L.cbase c = q * 2 ^ i ∧ L.bexp (L.cbase c) = i := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos _
  have halign : (q * 2 ^ i) % 2 ^ i = 0 := Nat.mul_mod_left q (2 ^ i)
  have hdiv : L.cbase c / 2 ^ i = (q * 2 ^ i) / 2 ^ i := by
    have h := add_div_eq_of_aligned hpos halign
      (show L.cbase c - q * 2 ^ i < 2 ^ i from by omega)
    rwa [show q * 2 ^ i + (L.cbase c - q * 2 ^ i) = L.cbase c from by omega] at h
  have hbc : L.bexp (L.cbase c) = i := by
    have h := L.bexp_stable (q * 2 ^ i) (L.cbase c) hq (L.cbase_lt c hc)
      (by rw [hb]; exact hdiv.symm)
    rw [h, hb]
  refine ⟨eq_of_div_eq (d := 2 ^ i) ?_ halign hdiv, hbc⟩
  rw [← hbc]
  exact L.cbase_align c hc

theorem usedNode_iff (i q : ℕ) :
    L.usedNode i q = true ↔ ∃ c, c < φ.length ∧ L.cbase c / 2 ^ i = q := by
  simp [usedNode]

/-! ### What the layout intends at a node -/

/-- The conjunction a node above block level should compute: every clause whose
block lies under it is satisfied. -/
def andRange (α : ℕ → Bool) (lo len : ℕ) : Prop :=
  ∀ c, c < φ.length → lo ≤ L.cbase c → L.cbase c < lo + len →
    evalLayoutClause α (clauseAt φ c) = true

/-- The disjunction a node inside a clause block should compute: some leaf under
it is an occupied slot whose literal is satisfied. -/
def orRange (z : ℕ → Bool) (lo len : ℕ) : Prop :=
  ∃ t, t < len ∧ L.lmask (lo + t) (z (lo + t)) = true

theorem andRange_split (α : ℕ → Bool) (lo len : ℕ) :
    L.andRange α lo (len + len) ↔
      (L.andRange α lo len ∧ L.andRange α (lo + len) len) := by
  constructor
  · exact fun h => ⟨fun c hc h1 h2 => h c hc h1 (by omega),
      fun c hc h1 h2 => h c hc (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ c hc hle hlt
    rcases Nat.lt_or_ge (L.cbase c) (lo + len) with hcase | hcase
    · exact h1 c hc hle hcase
    · exact h2 c hc hcase (by omega)

theorem orRange_split (z : ℕ → Bool) (lo len : ℕ) :
    L.orRange z lo (len + len) ↔
      (L.orRange z lo len ∨ L.orRange z (lo + len) len) := by
  constructor
  · rintro ⟨t, ht, hv⟩
    rcases Nat.lt_or_ge t len with hcase | hcase
    · exact Or.inl ⟨t, hcase, hv⟩
    · exact Or.inr ⟨t - len, by omega, by rwa [show lo + len + (t - len) = lo + t by omega]⟩
  · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
    · exact ⟨t, by omega, hv⟩
    · exact ⟨len + t, by omega, by rwa [show lo + (len + t) = lo + len + t by omega]⟩

/-- **At a clause block the intended conjunction is that clause's value**: no
other clause base can lie in the block. -/
theorem andRange_cbase (α : ℕ → Bool) {c : ℕ} (hc : c < φ.length) :
    L.andRange α (L.cbase c) (2 ^ L.bexp (L.cbase c)) ↔
      evalLayoutClause α (clauseAt φ c) = true := by
  have hpos : 0 < 2 ^ L.bexp (L.cbase c) := Nat.two_pow_pos _
  constructor
  · intro h
    exact h c hc le_rfl (by omega)
  · intro h d hd h1 h2
    have hdiv := add_div_eq_of_aligned hpos (L.cbase_align c hc)
      (show L.cbase d - L.cbase c < 2 ^ L.bexp (L.cbase c) from by omega)
    rw [show L.cbase c + (L.cbase d - L.cbase c) = L.cbase d from by omega] at hdiv
    rw [L.clause_unique hc hd hdiv]
    exact h

/-- **At a clause block the intended disjunction is that clause's value.** -/
theorem orRange_cbase (α : ℕ → Bool) (z : ℕ → Bool)
    (hz : ∀ n ℓ, n < 2 ^ k → L.leafLit n = some ℓ →
      z n = α (LayoutLiteral.variableIndex ℓ))
    {c : ℕ} (hc : c < φ.length) :
    L.orRange z (L.cbase c) (2 ^ L.bexp (L.cbase c)) ↔
      evalLayoutClause α (clauseAt φ c) = true := by
  have hpos : 0 < 2 ^ L.bexp (L.cbase c) := Nat.two_pow_pos _
  have hblk := L.cbase_add_le hc
  constructor
  · rintro ⟨t, ht, hv⟩
    have hnk : L.cbase c + t < 2 ^ k := by omega
    rcases hL : L.leafLit (L.cbase c + t) with _ | ℓ
    · rw [lmask, hL] at hv; exact absurd hv (by simp)
    · rw [lmask, hL] at hv
      obtain ⟨c', hc', hin, hmem⟩ := L.leafLit_mem _ ℓ hnk hL
      have hdivc : (L.cbase c + t) / 2 ^ L.bexp (L.cbase c)
          = L.cbase c / 2 ^ L.bexp (L.cbase c) :=
        add_div_eq_of_aligned hpos (L.cbase_align c hc) ht
      have hbc : L.bexp (L.cbase c + t) = L.bexp (L.cbase c) :=
        L.bexp_of_inClause hc hnk hdivc
      have hbc' : L.bexp (L.cbase c + t) = L.bexp (L.cbase c') :=
        L.bexp_of_inClause hc' hnk hin
      have hee : L.bexp (L.cbase c') = L.bexp (L.cbase c) := by rw [← hbc', hbc]
      have hcc : c' = c := by
        refine L.clause_unique hc hc' ?_
        rw [← hee, ← hin, hee]
        exact hdivc
      subst hcc
      have hlit : evalLayoutLiteral α ℓ = true := by
        rw [evalLayoutLiteral, ← hz _ ℓ hnk hL]
        exact hv
      rw [evalLayoutClause, List.any_eq_true]
      exact ⟨ℓ, hmem, hlit⟩
  · intro h
    rw [evalLayoutClause, List.any_eq_true] at h
    obtain ⟨ℓ, hmem, hlit⟩ := h
    obtain ⟨n, hnk, hin, hL⟩ := L.leafLit_covers c hc ℓ hmem
    obtain ⟨hle, hlt⟩ := mem_of_div_eq hpos (L.cbase_align c hc) hin
    refine ⟨n - L.cbase c, by omega, ?_⟩
    rw [show L.cbase c + (n - L.cbase c) = n from by omega, lmask, hL,
      hz n ℓ hnk hL]
    exact hlit

theorem clauseAt_eq {c : ℕ} (hc : c < φ.length) : clauseAt φ c = φ[c] := by
  simp [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

/-- At the root the intended conjunction is exactly `evalLayoutCNF`. -/
theorem andRange_root (α : ℕ → Bool) :
    L.andRange α 0 (2 ^ k) ↔ evalLayoutCNF α φ = true := by
  simp only [evalLayoutCNF, List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    have hval := h i hi (Nat.zero_le _) (by simpa using L.cbase_lt i hi)
    rwa [clauseAt_eq hi, hci] at hval
  · intro h c hc _ _
    exact h _ (clauseAt_mem hc)

/-- **One child of a node above block level.**  Its subtree is masked out by the
parent's `usedNode` test when it carries no clause block, and otherwise it
computes the conjunction of the clauses under it — either by the first clause of
the induction, or, at a clause block root, because the disjunction computed
there is that clause's value too. -/
theorem child_andRange (α : ℕ → Bool) (z : ℕ → Bool)
    (hz : ∀ n ℓ, n < 2 ^ k → L.leafLit n = some ℓ →
      z n = α (LayoutLiteral.variableIndex ℓ))
    {i Q : ℕ} (hQ : Q * 2 ^ i < 2 ^ k) (hb : L.bexp (Q * 2 ^ i) ≤ i)
    (ihA : L.bexp (Q * 2 ^ i) < i →
      (nodeVal L.gate z i Q = true ↔ L.andRange α (Q * 2 ^ i) (2 ^ i)))
    (ihB : 1 ≤ i → i ≤ L.bexp (Q * 2 ^ i) →
      (∃ c, c < φ.length ∧
        (Q * 2 ^ i) / 2 ^ L.bexp (L.cbase c) = L.cbase c / 2 ^ L.bexp (L.cbase c)) →
      (nodeVal L.gate z i Q = true ↔ L.orRange z (Q * 2 ^ i) (2 ^ i))) :
    ((if L.usedNode i Q = true then nodeVal L.gate z i Q else true) = true
      ↔ L.andRange α (Q * 2 ^ i) (2 ^ i)) := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos _
  have halign : (Q * 2 ^ i) % 2 ^ i = 0 := Nat.mul_mod_left Q (2 ^ i)
  have hdivQ : (Q * 2 ^ i) / 2 ^ i = Q := Nat.mul_div_cancel _ hpos
  by_cases hu : L.usedNode i Q = true
  · rw [ite_eq_left hu]
    obtain ⟨c, hc, hcq⟩ := (L.usedNode_iff i Q).mp hu
    rcases Nat.lt_or_ge (L.bexp (Q * 2 ^ i)) i with hlt | hge
    · exact ihA hlt
    · have hbeq : L.bexp (Q * 2 ^ i) = i := by omega
      obtain ⟨hle, hlt2⟩ := mem_of_div_eq hpos halign (by rw [hcq, hdivQ])
      obtain ⟨hcb, hce⟩ := L.node_eq_cbase hc hQ hbeq hle hlt2
      have hi1 : 1 ≤ i := by have := L.cbase_pos c hc; omega
      rw [ihB hi1 hge ⟨c, hc, by rw [hcb]⟩, ← hcb, ← hce,
        L.orRange_cbase α z hz hc, L.andRange_cbase α hc]
  · rw [ite_eq_right hu]
    have hno : ∀ d, d < φ.length → Q * 2 ^ i ≤ L.cbase d →
        L.cbase d < Q * 2 ^ i + 2 ^ i → False := by
      intro d hd h1 h2
      refine hu ((L.usedNode_iff i Q).mpr ⟨d, hd, ?_⟩)
      have h := add_div_eq_of_aligned hpos halign
        (show L.cbase d - Q * 2 ^ i < 2 ^ i from by omega)
      rwa [show Q * 2 ^ i + (L.cbase d - Q * 2 ^ i) = L.cbase d from by omega,
        hdivQ] at h
    simp only [true_iff]
    exact fun d hd h1 h2 => absurd (hno d hd h1 h2) not_false

/-- **The two-clause induction behind `nodeVal_root`.**

The proof proceeds by induction on `i`.  At level `i + 1`:

* *above block level* (`bexp (q * 2 ^ (i+1)) ≤ i`).  Both children are again at
  most at block level (`bexp_right_le` for the right one, the left one has the
  same base).  A child with no clause base under it is masked to `true` by
  `usedNode`, and its `andRange` is vacuously true; a child strictly above block
  level satisfies the first clause by induction; a child *at* block level with a
  clause base under it is exactly that clause's block (its base is a multiple of
  `2 ^ i` in the block, hence the block base), so `cbase_pos` gives `1 ≤ i` and
  the second clause applies — and there the disjunction and the conjunction agree,
  both being `evalLayoutClause` of that one clause (`cbase_inj` and alignment rule out
  a second clause base in the block).
* *at or inside a block* (`i + 1 ≤ bexp (q * 2 ^ (i+1))`).  By `block_of_node`
  the whole node lies in one block, so both children do; at `i = 0` the children
  are leaves and the gate applies `lmask`, giving `orRange` over two leaves, and
  at `i ≥ 1` the induction hypothesis gives `orRange` on both halves, which
  `orRange_split` combines. -/
theorem nodeVal_spec (α : ℕ → Bool) (z : ℕ → Bool)
    (hz : ∀ n ℓ, n < 2 ^ k → L.leafLit n = some ℓ →
      z n = α (LayoutLiteral.variableIndex ℓ)) :
    ∀ i, i ≤ k → ∀ q, q * 2 ^ i < 2 ^ k →
      (L.bexp (q * 2 ^ i) < i →
        (nodeVal L.gate z i q = true ↔ L.andRange α (q * 2 ^ i) (2 ^ i))) ∧
      (1 ≤ i → i ≤ L.bexp (q * 2 ^ i) →
        (∃ c, c < φ.length ∧
          (q * 2 ^ i) / 2 ^ L.bexp (L.cbase c) = L.cbase c / 2 ^ L.bexp (L.cbase c)) →
        (nodeVal L.gate z i q = true ↔ L.orRange z (q * 2 ^ i) (2 ^ i))) := by
  intro i
  induction i with
  | zero => intro _ q _; exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  | succ i ih =>
    intro hik q hq
    have hik' : i ≤ k := by omega
    have h2q : 2 * q * 2 ^ i = q * 2 ^ (i + 1) := by ring
    have h2q1 : (2 * q + 1) * 2 ^ i = q * 2 ^ (i + 1) + 2 ^ i := by ring
    have hpow : (2 : ℕ) ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hfit : q * 2 ^ (i + 1) + 2 ^ (i + 1) ≤ 2 ^ k :=
      aligned_add_le hik (Nat.mul_mod_left q (2 ^ (i + 1))) hq
    have hQL : 2 * q * 2 ^ i < 2 ^ k := by rw [h2q]; omega
    have hQR : (2 * q + 1) * 2 ^ i < 2 ^ k := by rw [h2q1]; omega
    have ihL := ih hik' (2 * q) hQL
    have ihR := ih hik' (2 * q + 1) hQR
    have hnode : nodeVal L.gate z (i + 1) q
        = L.gate (i + 1) q (nodeVal L.gate z i (2 * q))
            (nodeVal L.gate z i (2 * q + 1)) := rfl
    constructor
    · intro hA
      have hAle : L.bexp (q * 2 ^ (i + 1)) ≤ i := by omega
      have hbR : L.bexp ((2 * q + 1) * 2 ^ i) ≤ i := L.bexp_right_le hq hQR hAle
      have hbL : L.bexp (2 * q * 2 ^ i) ≤ i := by rw [h2q]; exact hAle
      rw [hnode]
      simp only [gate, ite_eq_right (show ¬ (i + 1 ≤ L.bexp (q * 2 ^ (i + 1))) from by omega),
        Nat.add_sub_cancel, Bool.and_eq_true]
      rw [L.child_andRange α z hz hQL hbL ihL.1 ihL.2,
        L.child_andRange α z hz hQR hbR ihR.1 ihR.2, h2q, h2q1]
      have hsplit := L.andRange_split α (q * 2 ^ (i + 1)) (2 ^ i)
      rw [show (2 : ℕ) ^ i + 2 ^ i = 2 ^ (i + 1) from by ring] at hsplit
      exact hsplit.symm
    · rintro _ hB ⟨c, hc, hcw⟩
      have hbM : L.bexp (q * 2 ^ (i + 1)) = L.bexp (L.cbase c) :=
        L.bexp_of_inClause hc hq hcw
      have hsame : (q * 2 ^ (i + 1) + 2 ^ i) / 2 ^ L.bexp (q * 2 ^ (i + 1))
          = (q * 2 ^ (i + 1)) / 2 ^ L.bexp (q * 2 ^ (i + 1)) :=
        L.block_of_node (i := i + 1) (q := q) hB hpow
      have hbR : L.bexp ((2 * q + 1) * 2 ^ i) = L.bexp (q * 2 ^ (i + 1)) := by
        rw [h2q1]
        exact L.bexp_stable _ _ hq (by rw [← h2q1]; exact hQR) hsame.symm
      rcases Nat.eq_zero_or_pos i with hi0 | hi1
      · subst hi0
        have hq2 : q * 2 ^ (0 + 1) = 2 * q := by ring
        have hg : L.gate (0 + 1) q (nodeVal L.gate z 0 (2 * q))
            (nodeVal L.gate z 0 (2 * q + 1))
            = (L.lmask (2 * q) (z (2 * q)) || L.lmask (2 * q + 1) (z (2 * q + 1))) := by
          simp only [gate, ite_eq_left hB, nodeVal]
          norm_num
        rw [hnode, hg, Bool.or_eq_true, orRange, hq2]
        constructor
        · rintro (h' | h')
          · exact ⟨0, by norm_num, by simpa using h'⟩
          · exact ⟨1, by norm_num, by simpa using h'⟩
        · rintro ⟨t, ht, hv⟩
          interval_cases t
          · exact Or.inl (by simpa using hv)
          · exact Or.inr (by simpa using hv)
      · rw [hnode]
        simp only [gate, ite_eq_left hB, ite_eq_right (show ¬ (i + 1 = 1) from by omega),
          Bool.or_eq_true]
        rw [ihL.2 hi1 (by rw [h2q]; omega) ⟨c, hc, by rw [h2q]; exact hcw⟩,
          ihR.2 hi1 (by rw [hbR]; omega)
            ⟨c, hc, by rw [h2q1, ← hbM, hsame, hbM]; exact hcw⟩, h2q, h2q1]
        have hsplit := L.orRange_split z (q * 2 ^ (i + 1)) (2 ^ i)
        rw [show (2 : ℕ) ^ i + 2 ^ i = 2 ^ (i + 1) from by ring] at hsplit
        exact hsplit.symm

/-- **The evaluation pass computes the CNF.**  Given leaf values carrying, at
every occupied leaf, the value of the variable of its literal, the prefix tree
of the layout evaluates `φ` at the root.

It is the first clause of `nodeVal_spec` at the root, where the conjunction over
all clause blocks is `evalLayoutCNF` by `andRange_root`. -/
theorem nodeVal_root (α : ℕ → Bool) (z : ℕ → Bool)
    (hz : ∀ n ℓ, n < 2 ^ k → L.leafLit n = some ℓ →
      z n = α (LayoutLiteral.variableIndex ℓ)) :
    nodeVal L.gate z k 0 = evalLayoutCNF α φ := by
  have hpos : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos _
  have hzero : (0 : ℕ) * 2 ^ k = 0 := by ring
  have hroot := (L.nodeVal_spec α z hz k le_rfl 0 (by omega)).1
    (by rw [hzero]; exact L.bexp_lt 0 hpos)
  rw [hzero] at hroot
  rw [Bool.eq_iff_iff, hroot, L.andRange_root α]

end CnfLayout

/-- The budget a layout of `φ` is given: `8 * (number of variables + number of clauses +
number of literal occurrences)`. It is the same quantity as `cnfLayoutBound` in
`PCP.BenSassonSudan.Theorem9.CnfEmbedding`, restated here because this file does not import
that module. -/
def layoutBudget (φ : List (List ι)) : ℕ :=
  8 * (LayoutLiteral.maxVar φ + 1 + φ.length + (φ.map (fun c => c.length)).sum)

/-! ## Aligned block allocation

`alignUp x a` rounds `x` up to the next multiple of `2 ^ a`; `apos e i` is the
start of the `i`-th block when the blocks are laid out left to right, each at the
next multiple of its own size.  No sorting is needed: alignment is by
construction, and each round-up wastes less than one block, so the allocation
occupies at most twice the total block size. -/

/-- Round `x` up to the next multiple of `2 ^ a`. -/
def alignUp (x a : ℕ) : ℕ :=
  if x % 2 ^ a = 0 then x else (x / 2 ^ a + 1) * 2 ^ a

theorem alignUp_mod (x a : ℕ) : alignUp x a % 2 ^ a = 0 := by
  unfold alignUp
  split
  · assumption
  · exact Nat.mul_mod_left _ _

theorem le_alignUp (x a : ℕ) : x ≤ alignUp x a := by
  unfold alignUp
  split
  · exact le_rfl
  · have h1 : 2 ^ a * (x / 2 ^ a) + x % 2 ^ a = x := Nat.div_add_mod x (2 ^ a)
    have h2 : x % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    calc x = 2 ^ a * (x / 2 ^ a) + x % 2 ^ a := h1.symm
      _ ≤ 2 ^ a * (x / 2 ^ a) + 2 ^ a := by omega
      _ = (x / 2 ^ a + 1) * 2 ^ a := by ring

theorem alignUp_lt (x a : ℕ) : alignUp x a < x + 2 ^ a := by
  unfold alignUp
  split
  · have := Nat.two_pow_pos a; omega
  · rename_i h
    have h1 : 2 ^ a * (x / 2 ^ a) + x % 2 ^ a = x := Nat.div_add_mod x (2 ^ a)
    have h2 : 0 < x % 2 ^ a := Nat.pos_of_ne_zero h
    calc (x / 2 ^ a + 1) * 2 ^ a = 2 ^ a * (x / 2 ^ a) + 2 ^ a := by ring
      _ < x + 2 ^ a := by omega

/-- The start of the `i`-th block of the allocation with block exponents `e`. -/
def apos (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (i + 1) => alignUp (apos e i + 2 ^ e i) (e (i + 1))

theorem apos_succ (e : ℕ → ℕ) (i : ℕ) :
    apos e (i + 1) = alignUp (apos e i + 2 ^ e i) (e (i + 1)) := rfl

/-- Every block is aligned to its own size. -/
theorem apos_mod (e : ℕ → ℕ) (i : ℕ) : apos e i % 2 ^ e i = 0 := by
  cases i with
  | zero => simp [apos]
  | succ i => rw [apos_succ]; exact alignUp_mod _ _

theorem apos_le_succ (e : ℕ → ℕ) (i : ℕ) : apos e i + 2 ^ e i ≤ apos e (i + 1) := by
  rw [apos_succ]; exact le_alignUp _ _

/-- Distinct blocks are disjoint. -/
theorem apos_add_le_apos (e : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    apos e i + 2 ^ e i ≤ apos e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge i j with h' | h'
    · exact le_trans (ih h') (le_trans (Nat.le_add_right _ _) (apos_le_succ e j))
    · have hij : i = j := by omega
      subst hij
      exact apos_le_succ e i

theorem apos_mono (e : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : apos e i ≤ apos e j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h'
  · exact le_rfl
  · exact le_trans (Nat.le_add_right _ _) (apos_add_le_apos e h')

theorem apos_injOn (e : ℕ → ℕ) {i j : ℕ} (h : apos e i = apos e j) : i = j := by
  by_contra hne
  have hpos : ∀ m : ℕ, 0 < 2 ^ e m := fun m => Nat.two_pow_pos _
  rcases Nat.lt_or_ge i j with h' | h'
  · have := apos_add_le_apos e h'; have := hpos i; omega
  · have h'' : j < i := by omega
    have := apos_add_le_apos e h''; have := hpos j; omega

/-- **The waste bound.**  Each round-up costs less than one block, so the
allocation of the first `i + 1` blocks occupies at most twice their total size. -/
theorem apos_add_le_two_mul_sum (e : ℕ → ℕ) (i : ℕ) :
    apos e i + 2 ^ e i ≤ 2 * ∑ j ∈ Finset.range (i + 1), 2 ^ e j := by
  induction i with
  | zero => simp [apos]
  | succ i ih =>
    have h := alignUp_lt (apos e i + 2 ^ e i) (e (i + 1))
    have hsum : ∑ j ∈ Finset.range (i + 1 + 1), 2 ^ e j
        = (∑ j ∈ Finset.range (i + 1), 2 ^ e j) + 2 ^ e (i + 1) :=
      Finset.sum_range_succ _ _
    rw [apos_succ]
    omega

/-! ### Locating a leaf in its block -/

/-- The index of the block containing the leaf `n`, or `N` if there is none. -/
def bidx (e : ℕ → ℕ) (N n : ℕ) : ℕ :=
  ((List.range N).find? (fun i => decide
    (apos e i ≤ n ∧ n < apos e i + 2 ^ e i))).getD N

/-- A leaf lies in at most one block. -/
theorem block_unique (e : ℕ → ℕ) {i j n : ℕ}
    (h1 : apos e i ≤ n) (h2 : n < apos e i + 2 ^ e i)
    (h3 : apos e j ≤ n) (h4 : n < apos e j + 2 ^ e j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_ge i j with h' | h'
  · have := apos_add_le_apos e h'; omega
  · have h'' : j < i := by omega
    have := apos_add_le_apos e h''; omega

theorem bidx_eq (e : ℕ → ℕ) {N n i : ℕ} (hi : i < N)
    (h1 : apos e i ≤ n) (h2 : n < apos e i + 2 ^ e i) : bidx e N n = i := by
  let p : ℕ → Bool := fun j => decide (apos e j ≤ n ∧ n < apos e j + 2 ^ e j)
  have hex : ∃ j ∈ List.range N, p j = true :=
    ⟨i, List.mem_range.mpr hi, by simp [p, h1, h2]⟩
  have hs : ((List.range N).find? p).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hjpred : p j = true := List.find?_some hj
  have hbounds : apos e j ≤ n ∧ n < apos e j + 2 ^ e j := by
    simpa only [p, decide_eq_true_eq] using hjpred
  have hji : j = i := block_unique e hbounds.1 hbounds.2 h1 h2
  change ((List.range N).find? p).getD N = i
  rw [hj, Option.getD_some, hji]

theorem bidx_eq_of_not (e : ℕ → ℕ) {N n : ℕ}
    (h : ¬ ∃ i, i < N ∧ apos e i ≤ n ∧ n < apos e i + 2 ^ e i) : bidx e N n = N := by
  let p : ℕ → Bool := fun j => decide (apos e j ≤ n ∧ n < apos e j + 2 ^ e j)
  have hnone : (List.range N).find? p = none := by
    apply List.find?_eq_none.mpr
    intro j hj hp
    have hbounds : apos e j ≤ n ∧ n < apos e j + 2 ^ e j := by
      simpa only [p, decide_eq_true_eq] using hp
    exact h ⟨j, List.mem_range.mp hj, hbounds.1, hbounds.2⟩
  change ((List.range N).find? p).getD N = N
  rw [hnone, Option.getD_none]

theorem bidx_mem (e : ℕ → ℕ) {N n : ℕ} (h : bidx e N n < N) :
    apos e (bidx e N n) ≤ n ∧ n < apos e (bidx e N n) + 2 ^ e (bidx e N n) := by
  by_cases hex : ∃ i, i < N ∧ apos e i ≤ n ∧ n < apos e i + 2 ^ e i
  · obtain ⟨i, hi, h1, h2⟩ := hex
    rw [bidx_eq e hi h1 h2]
    exact ⟨h1, h2⟩
  · rw [bidx_eq_of_not e hex] at h; omega

/-- The exponent of the block containing the leaf `n` (a singleton block, of
exponent zero, for the leftover leaves). -/
def bexpOf (e : ℕ → ℕ) (N n : ℕ) : ℕ :=
  if bidx e N n < N then e (bidx e N n) else 0

theorem bexpOf_of_mem (e : ℕ → ℕ) {N n i : ℕ} (hi : i < N)
    (h1 : apos e i ≤ n) (h2 : n < apos e i + 2 ^ e i) : bexpOf e N n = e i := by
  unfold bexpOf
  rw [bidx_eq e hi h1 h2, ite_eq_left hi]

theorem bexpOf_eq_zero (e : ℕ → ℕ) {N n : ℕ}
    (h : ¬ ∃ i, i < N ∧ apos e i ≤ n ∧ n < apos e i + 2 ^ e i) : bexpOf e N n = 0 := by
  unfold bexpOf
  rw [bidx_eq_of_not e h, ite_eq_right (by omega)]

theorem bexpOf_lt (e : ℕ → ℕ) {N k : ℕ} (hk : 0 < k) (he : ∀ i, i < N → e i < k) (n : ℕ) :
    bexpOf e N n < k := by
  unfold bexpOf
  split
  · exact he _ (by assumption)
  · exact hk

/-- The leaf `n` lies inside the block of its own exponent. -/
theorem div_bexpOf_eq (e : ℕ → ℕ) {n i : ℕ}
    (h1 : apos e i ≤ n) (h2 : n < apos e i + 2 ^ e i) :
    n / 2 ^ e i = apos e i / 2 ^ e i := by
  have h := CnfLayout.add_div_eq_of_aligned (Nat.two_pow_pos (e i)) (apos_mod e i)
    (show n - apos e i < 2 ^ e i from by omega)
  rwa [show apos e i + (n - apos e i) = n from by omega] at h

/-- **The blocks form an aligned partition.** -/
theorem bexpOf_stable (e : ℕ → ℕ) (N : ℕ) (n m : ℕ)
    (h : n / 2 ^ bexpOf e N n = m / 2 ^ bexpOf e N n) :
    bexpOf e N m = bexpOf e N n := by
  classical
  by_cases hex : ∃ i, i < N ∧ apos e i ≤ n ∧ n < apos e i + 2 ^ e i
  · obtain ⟨i, hi, h1, h2⟩ := hex
    have hb : bexpOf e N n = e i := bexpOf_of_mem e hi h1 h2
    rw [hb] at h
    have hdiv : n / 2 ^ e i = apos e i / 2 ^ e i := div_bexpOf_eq e h1 h2
    have hm : apos e i ≤ m ∧ m < apos e i + 2 ^ e i :=
      CnfLayout.mem_of_div_eq (Nat.two_pow_pos (e i)) (apos_mod e i) (by rw [← h, hdiv])
    rw [hb, bexpOf_of_mem e hi hm.1 hm.2]
  · have hb : bexpOf e N n = 0 := bexpOf_eq_zero e hex
    rw [hb] at h
    simp at h
    rw [hb, ← h, bexpOf_eq_zero e hex]

/-! ## The block demands of a CNF

One block per variable, of size at least its number of occurrences; one block per
clause, of size at least `max c.length 2`.  Each demand is rounded up to a power
of two, which costs a factor of two, and the aligned allocation costs another,
so the whole layout fits in `4 ×` the demands — well inside `layoutBudget`. -/

namespace CnfAlloc


/-- The number of variables of `φ` (indices `0, …, maxVar`). -/
def numVars (φ : List (List ι)) : ℕ := LayoutLiteral.maxVar φ + 1

/-- The total number of literal occurrences of `φ`. -/
def numLits (φ : List (List ι)) : ℕ := (φ.map (fun c => c.length)).sum

/-- The number of blocks: one per variable, one per clause. -/
def numBlocks (φ : List (List ι)) : ℕ := numVars φ + φ.length

/-- The occurrences of the variable `j`. -/
def isVar (j : ℕ) (ℓ : ι) : Bool := (LayoutLiteral.variableIndex ℓ) == j

/-- The number of occurrences of `j` in the first `c` clauses. -/
def occPre (φ : List (List ι)) (j c : ℕ) : ℕ :=
  ((φ.take c).map (fun cl => cl.countP (isVar j))).sum

/-- The number of occurrences of the variable `j` in `φ`. -/
def occCount (φ : List (List ι)) (j : ℕ) : ℕ := occPre φ j φ.length

theorem occCount_eq (φ : List (List ι)) (j : ℕ) :
    occCount φ j = (φ.map (fun cl => cl.countP (isVar j))).sum := by
  unfold occCount occPre
  rw [List.take_length]

theorem occPre_succ (φ : List (List ι)) (j c : ℕ) (hc : c < φ.length) :
    occPre φ j (c + 1) = occPre φ j c + (clauseAt φ c).countP (isVar j) := by
  unfold occPre
  rw [List.take_add_one, List.getElem?_eq_getElem hc]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, CnfLayout.clauseAt_eq hc]
  omega

theorem occPre_le_succ (φ : List (List ι)) (j c : ℕ) : occPre φ j c ≤ occPre φ j (c + 1) := by
  by_cases hc : c < φ.length
  · rw [occPre_succ φ j c hc]; omega
  · have h : φ.take (c + 1) = φ.take c := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    unfold occPre
    rw [h]

theorem occPre_mono (φ : List (List ι)) (j : ℕ) {c c' : ℕ} (h : c ≤ c') :
    occPre φ j c ≤ occPre φ j c' :=
  monotone_nat_of_le_succ (fun n => occPre_le_succ φ j n) h

/-! ### Counting occurrences -/

theorem sum_countP_le (m : ℕ) (c : List ι) :
    ∑ j ∈ Finset.range m, c.countP (isVar j) ≤ c.length := by
  induction c with
  | nil => simp
  | cons ℓ c ih =>
    have hstep : ∀ j : ℕ, (ℓ :: c).countP (isVar j)
        = c.countP (isVar j) + (if isVar j ℓ then 1 else 0) := by
      intro j; rw [List.countP_cons]
    have hone : ∑ j ∈ Finset.range m, (if isVar j ℓ then (1 : ℕ) else 0) ≤ 1 := by
      have hrw : ∀ j : ℕ, (if isVar j ℓ then (1 : ℕ) else 0)
          = (if (LayoutLiteral.variableIndex ℓ) = j then (1 : ℕ) else 0) := by
        intro j; simp [isVar]
      simp only [hrw]
      rw [Finset.sum_ite_eq (Finset.range m) (LayoutLiteral.variableIndex ℓ) (fun _ => (1 : ℕ))]
      split <;> omega
    simp only [hstep, Finset.sum_add_distrib, List.length_cons]
    omega

theorem sum_sum_countP_le (m : ℕ) (ψ : List (List ι)) :
    ∑ j ∈ Finset.range m, ((ψ.map (fun cl => cl.countP (isVar j))).sum)
      ≤ (ψ.map (fun cl => cl.length)).sum := by
  induction ψ with
  | nil => simp
  | cons c ψ ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    have := sum_countP_le m c
    omega

theorem sum_occCount_le (φ : List (List ι)) (m : ℕ) :
    ∑ j ∈ Finset.range m, occCount φ j ≤ numLits φ := by
  simp only [occCount_eq]
  exact sum_sum_countP_le m φ

theorem sum_range_clauseLength (φ : List (List ι)) :
    ∑ c ∈ Finset.range φ.length, (clauseAt φ c).length = numLits φ := by
  unfold numLits
  induction φ with
  | nil => simp
  | cons c ψ ih =>
    have h0 : clauseAt (c :: ψ) 0 = c := rfl
    have hs : ∀ i : ℕ, clauseAt (c :: ψ) (i + 1) = clauseAt ψ i := fun i => rfl
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [h0, hs, ih, List.map_cons, List.sum_cons]
    omega

/-! ### Rounding a demand up to a power of two -/

theorem le_two_pow_clog (d : ℕ) : d ≤ 2 ^ Nat.clog 2 d :=
  Nat.le_pow_clog (by norm_num) d

theorem two_pow_clog_le (d : ℕ) (hd : 1 ≤ d) : 2 ^ Nat.clog 2 d ≤ 2 * d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have hd1 : d = 1 := by omega
    subst hd1
    simp
  · have h1 : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self 2 (x := d) (by omega)
    have h2 : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
    calc 2 ^ Nat.clog 2 d = 2 ^ (Nat.clog 2 d - 1) * 2 := by
          rw [← pow_succ]; congr 1; omega
      _ ≤ 2 * d := by omega

/-- The block exponents: variable blocks first, then clause blocks. -/
def bexpFun (φ : List (List ι)) (i : ℕ) : ℕ :=
  if i < numVars φ then Nat.clog 2 (max (occCount φ i) 1)
  else Nat.clog 2 (max (clauseAt φ (i - numVars φ)).length 2)

theorem bexpFun_var (φ : List (List ι)) {j : ℕ} (hj : j < numVars φ) :
    bexpFun φ j = Nat.clog 2 (max (occCount φ j) 1) := by
  unfold bexpFun; rw [ite_eq_left hj]

theorem bexpFun_clause (φ : List (List ι)) (c : ℕ) :
    bexpFun φ (numVars φ + c) = Nat.clog 2 (max (clauseAt φ c).length 2) := by
  have h : numVars φ + c - numVars φ = c := by omega
  unfold bexpFun
  rw [ite_eq_right (by omega), h]

theorem occCount_le_block (φ : List (List ι)) {j : ℕ} (hj : j < numVars φ) :
    occCount φ j ≤ 2 ^ bexpFun φ j := by
  rw [bexpFun_var φ hj]
  exact le_trans (le_max_left _ _) (le_two_pow_clog _)

theorem block_le_occCount (φ : List (List ι)) {j : ℕ} (hj : j < numVars φ) :
    2 ^ bexpFun φ j ≤ 2 * occCount φ j + 2 := by
  rw [bexpFun_var φ hj]
  have h := two_pow_clog_le (max (occCount φ j) 1) (le_max_right _ _)
  have h2 : max (occCount φ j) 1 ≤ occCount φ j + 1 := by omega
  omega

theorem clauseLength_le_block (φ : List (List ι)) (c : ℕ) :
    max (clauseAt φ c).length 2 ≤ 2 ^ bexpFun φ (numVars φ + c) := by
  rw [bexpFun_clause φ c]
  exact le_two_pow_clog _

theorem block_le_clauseLength (φ : List (List ι)) (c : ℕ) :
    2 ^ bexpFun φ (numVars φ + c) ≤ 2 * (clauseAt φ c).length + 4 := by
  rw [bexpFun_clause φ c]
  have h := two_pow_clog_le (max (clauseAt φ c).length 2) (by omega)
  have h2 : max (clauseAt φ c).length 2 ≤ (clauseAt φ c).length + 2 := by omega
  omega

/-! ### The allocation fits in the budget -/

theorem sum_block_var_le (φ : List (List ι)) :
    ∑ j ∈ Finset.range (numVars φ), 2 ^ bexpFun φ j
      ≤ 2 * numLits φ + 2 * numVars φ := by
  have h1 : ∑ j ∈ Finset.range (numVars φ), 2 ^ bexpFun φ j
      ≤ ∑ j ∈ Finset.range (numVars φ), (2 * occCount φ j + 2) :=
    Finset.sum_le_sum (fun j hj => block_le_occCount φ (Finset.mem_range.mp hj))
  have h2 : ∑ j ∈ Finset.range (numVars φ), (2 * occCount φ j + 2)
      = 2 * (∑ j ∈ Finset.range (numVars φ), occCount φ j) + 2 * numVars φ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_range, mul_comm]
  have h3 := sum_occCount_le φ (numVars φ)
  omega

theorem sum_block_clause_le (φ : List (List ι)) :
    ∑ c ∈ Finset.range φ.length, 2 ^ bexpFun φ (numVars φ + c)
      ≤ 2 * numLits φ + 4 * φ.length := by
  have h1 : ∑ c ∈ Finset.range φ.length, 2 ^ bexpFun φ (numVars φ + c)
      ≤ ∑ c ∈ Finset.range φ.length, (2 * (clauseAt φ c).length + 4) :=
    Finset.sum_le_sum (fun c _ => block_le_clauseLength φ c)
  have h2 : ∑ c ∈ Finset.range φ.length, (2 * (clauseAt φ c).length + 4)
      = 2 * (∑ c ∈ Finset.range φ.length, (clauseAt φ c).length) + 4 * φ.length := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_range, mul_comm]
  have h3 := sum_range_clauseLength φ
  omega

/-- **The whole allocation fits.**  Twice the total block size — the waste bound
of `apos_add_le_two_mul_sum` — is at most the layout budget. -/
theorem two_mul_sum_block_le (φ : List (List ι)) :
    2 * ∑ i ∈ Finset.range (numBlocks φ), 2 ^ bexpFun φ i ≤ layoutBudget φ := by
  have hsplit : ∑ i ∈ Finset.range (numBlocks φ), 2 ^ bexpFun φ i
      = (∑ i ∈ Finset.range (numVars φ), 2 ^ bexpFun φ i)
        + ∑ c ∈ Finset.range φ.length, 2 ^ bexpFun φ (numVars φ + c) := by
    unfold numBlocks
    exact Finset.sum_range_add _ _ _
  have h1 := sum_block_var_le φ
  have h2 := sum_block_clause_le φ
  have hbudget : layoutBudget φ = 8 * (numVars φ + φ.length + numLits φ) := by
    unfold layoutBudget numVars numLits
    ring
  omega

/-! ### Extending a partial injection to a permutation of the cube -/

/-- The two complements have equal size because the occupied source map is
injective and stays inside the cube. -/
theorem canonicalInjExtension_unused_length (N : ℕ) (f : ℕ → ℕ) (P : ℕ → Bool)
    (hf : ∀ x, x < N → P x = true → f x < N)
    (hinj : ∀ x y, x < N → y < N → P x = true → P y = true →
      f x = f y → x = y) :
    ((List.range N).filter (fun x => !P x)).length =
      ((List.range N).filter (fun y =>
        !(((List.range N).filter P).map f).contains y)).length := by
  let A := (List.range N).filter P
  let U := A.map f
  have hA : A.Nodup := List.nodup_range.filter P
  have hU : U.Nodup := by
    apply (List.nodup_map_iff_inj_on hA).mpr
    intro x hx y hy hxy
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    exact hinj x y (List.mem_range.mp hx'.1) (List.mem_range.mp hy'.1)
      hx'.2 hy'.2 hxy
  have hsubset : ∀ y ∈ U, y < N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' := List.mem_filter.mp hx
    exact hf x (List.mem_range.mp hx'.1) hx'.2
  have hperm : ((List.range N).filter (fun y => U.contains y)).Perm U := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hU).mpr
    intro y
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hsubset y h, h⟩⟩
  have h1 := List.length_eq_length_filter_add (l := List.range N) P
  have h2 := List.length_eq_length_filter_add (l := List.range N) (fun y => U.contains y)
  have hp := hperm.length_eq
  have hlen : U.length = A.length := by simp [U]
  change ((List.range N).filter (fun x => !P x)).length =
    ((List.range N).filter (fun y => !U.contains y)).length
  change (List.range N).length = A.length + _ at h1
  omega

/-- The canonical complement matching is an injection of the cube that agrees
with the prescribed occupied-leaf routing. -/
theorem canonicalInjExtension_props (N : ℕ) (f : ℕ → ℕ) (P : ℕ → Bool)
    (hf : ∀ n, n < N → P n = true → f n < N)
    (hinj : ∀ n m, n < N → m < N → P n = true → P m = true →
      f n = f m → n = m) :
    (∀ n, n < N → canonicalInjExtension N f P n < N) ∧
    (∀ n m, n < N → m < N →
      canonicalInjExtension N f P n = canonicalInjExtension N f P m → n = m) ∧
    (∀ n, n < N → P n = true → canonicalInjExtension N f P n = f n) := by
  let A := (List.range N).filter P
  let S := (List.range N).filter (fun x => !P x)
  let T := (List.range N).filter (fun y => !((A.map f).contains y))
  have hST : S.length = T.length :=
    canonicalInjExtension_unused_length N f P hf hinj
  have hTNodup : T.Nodup := (List.nodup_range).filter _
  have hS (n : ℕ) (hn : n < N) (hp : P n = false) : n ∈ S := by
    simp [S, List.mem_filter, List.mem_range, hn, hp]
  have hTval (n : ℕ) (hn : n < N) (hp : P n = false) :
      T[S.idxOf n]?.getD N ∈ T := by
    have hrank : S.idxOf n < T.length := by
      rw [← hST]
      exact List.idxOf_lt_length_iff.mpr (hS n hn hp)
    rw [List.getElem?_eq_getElem hrank, Option.getD_some]
    exact List.getElem_mem hrank
  have hnotUsed (n : ℕ) (hn : n < N) (hp : P n = false) :
      T[S.idxOf n]?.getD N ∉ A.map f := by
    intro hmem
    have hfree := hTval n hn hp
    have hnot := (List.mem_filter.mp hfree).2
    have hcontains := List.contains_iff_mem.mpr hmem
    rw [hcontains] at hnot
    cases hnot
  have hform (n : ℕ) : canonicalInjExtension N f P n =
      if P n then f n else T[S.idxOf n]?.getD N := rfl
  constructor
  · intro n hn
    rw [hform]
    cases hp : P n with
    | true => exact hf n hn hp
    | false =>
      have hm := hTval n hn hp
      exact List.mem_range.mp (List.mem_filter.mp hm).1
  constructor
  · intro n m hn hm heq
    rw [hform, hform] at heq
    cases hpn : P n <;> cases hpm : P m
    all_goals simp only [hpn, hpm, Bool.false_eq_true, ↓reduceIte] at heq
    · have hsn := hS n hn hpn
      have hsm := hS m hm hpm
      have hrn : S.idxOf n < T.length := by
        rw [← hST]
        exact List.idxOf_lt_length_iff.mpr hsn
      have hrm : S.idxOf m < T.length := by
        rw [← hST]
        exact List.idxOf_lt_length_iff.mpr hsm
      rw [List.getElem?_eq_getElem hrn, List.getElem?_eq_getElem hrm,
        Option.getD_some, Option.getD_some] at heq
      have hrank : S.idxOf n = S.idxOf m :=
        (List.Nodup.getElem_inj hTNodup).mp heq
      exact (List.idxOf_inj hsn).mp hrank
    · have hused : f m ∈ A.map f := by
        apply List.mem_map.mpr
        exact ⟨m, by simp [A, List.mem_filter, List.mem_range, hm, hpm], rfl⟩
      exact False.elim ((hnotUsed n hn hpn) (heq ▸ hused))
    · have hused : f n ∈ A.map f := by
        apply List.mem_map.mpr
        exact ⟨n, by simp [A, List.mem_filter, List.mem_range, hn, hpn], rfl⟩
      exact False.elim ((hnotUsed m hm hpm) (heq.symm ▸ hused))
    · exact hinj n m hn hm hpn hpm heq
  · intro n hn hp
    rw [hform, hp]
    rfl

/-! ### The layout data of a CNF -/

/-- The base of the block of the variable `j`. -/
def vbase (φ : List (List ι)) (j : ℕ) : ℕ := apos (bexpFun φ) j

/-- The base of the block of the clause `c`. -/
def cbase (φ : List (List ι)) (c : ℕ) : ℕ := apos (bexpFun φ) (numVars φ + c)

/-- The exponent of the block containing the leaf `n`. -/
def bexp (φ : List (List ι)) (n : ℕ) : ℕ := bexpOf (bexpFun φ) (numBlocks φ) n

/-- The index of the block containing the leaf `n`. -/
def leafIdx (φ : List (List ι)) (n : ℕ) : ℕ := bidx (bexpFun φ) (numBlocks φ) n

/-- The clause whose block contains the leaf `n` (meaningless if there is none). -/
def leafClause (φ : List (List ι)) (n : ℕ) : ℕ := leafIdx φ n - numVars φ

/-- The offset of the leaf `n` inside its block. -/
def leafOff (φ : List (List ι)) (n : ℕ) : ℕ := n - apos (bexpFun φ) (leafIdx φ n)

/-- The literal occupying the leaf `n`: the leaves of the block of the clause `c`
carry the literals of `c` in order, the surplus leaves of the block carry
nothing, and so do the variable blocks and the leftover leaves. -/
def leafLit (φ : List (List ι)) (n : ℕ) : Option (ι) :=
  if numVars φ ≤ leafIdx φ n ∧ leafIdx φ n < numBlocks φ then
    (clauseAt φ (leafClause φ n))[leafOff φ n]?
  else none

theorem bexp_cbase (φ : List (List ι)) {c : ℕ} (hc : c < φ.length) :
    bexp φ (cbase φ c) = bexpFun φ (numVars φ + c) := by
  refine bexpOf_of_mem _ (by unfold numBlocks; omega) le_rfl ?_
  have := Nat.two_pow_pos (bexpFun φ (numVars φ + c))
  unfold cbase
  omega

theorem bexp_leaf (φ : List (List ι)) {c t : ℕ} (hc : c < φ.length)
    (ht : t < 2 ^ bexpFun φ (numVars φ + c)) :
    bexp φ (cbase φ c + t) = bexpFun φ (numVars φ + c) :=
  bexpOf_of_mem _ (by unfold numBlocks; omega) (by unfold cbase; omega) (by unfold cbase; omega)

theorem leafIdx_leaf (φ : List (List ι)) {c t : ℕ} (hc : c < φ.length)
    (ht : t < 2 ^ bexpFun φ (numVars φ + c)) :
    leafIdx φ (cbase φ c + t) = numVars φ + c :=
  bidx_eq _ (by unfold numBlocks; omega) (by unfold cbase; omega) (by unfold cbase; omega)

/-- **The leaves of a clause block carry that clause's literals.** -/
theorem leafLit_at (φ : List (List ι)) {c t : ℕ} (hc : c < φ.length)
    (ht : t < (clauseAt φ c).length) :
    leafLit φ (cbase φ c + t) = (clauseAt φ c)[t]? := by
  have hsize : t < 2 ^ bexpFun φ (numVars φ + c) := by
    have := clauseLength_le_block φ c
    omega
  have hidx := leafIdx_leaf φ hc hsize
  have hcl : leafClause φ (cbase φ c + t) = c := by unfold leafClause; rw [hidx]; omega
  have hoff : leafOff φ (cbase φ c + t) = t := by unfold leafOff; rw [hidx]; unfold cbase; omega
  unfold leafLit
  rw [ite_eq_left (⟨by rw [hidx]; omega, by rw [hidx]; unfold numBlocks; omega⟩ :
    numVars φ ≤ leafIdx φ (cbase φ c + t) ∧ leafIdx φ (cbase φ c + t) < numBlocks φ), hcl, hoff]

/-- **Inverting the leaf map.** -/
theorem leafLit_spec (φ : List (List ι)) {n : ℕ} {ℓ : ι} (h : leafLit φ n = some ℓ) :
    leafClause φ n < φ.length ∧
      leafOff φ n < (clauseAt φ (leafClause φ n)).length ∧
      (clauseAt φ (leafClause φ n))[leafOff φ n]? = some ℓ ∧
      n = cbase φ (leafClause φ n) + leafOff φ n ∧
      leafOff φ n < 2 ^ bexpFun φ (numVars φ + leafClause φ n) := by
  unfold leafLit at h
  split at h
  · rename_i hcond
    obtain ⟨hge, hlt⟩ := hcond
    have hmem := bidx_mem (bexpFun φ) (N := numBlocks φ) (n := n) hlt
    have hcl : numVars φ + leafClause φ n = leafIdx φ n := by unfold leafClause; omega
    have hc : leafClause φ n < φ.length := by
      unfold leafClause; unfold numBlocks at hlt; omega
    have hlen : leafOff φ n < (clauseAt φ (leafClause φ n)).length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at h
      exact absurd h (by simp)
    have hbase : cbase φ (leafClause φ n) = apos (bexpFun φ) (leafIdx φ n) := by
      unfold cbase; rw [hcl]
    refine ⟨hc, hlen, h, ?_, ?_⟩
    · rw [hbase]; unfold leafOff; unfold leafIdx at hmem ⊢; omega
    · rw [hcl]; unfold leafOff; unfold leafIdx at hmem ⊢; omega
  · exact absurd h (by simp)

theorem lit_var_lt (φ : List (List ι)) {c : ℕ} (hc : c < φ.length) {ℓ : ι}
    (hmem : ℓ ∈ clauseAt φ c) : (LayoutLiteral.variableIndex ℓ) < numVars φ := by
  have hvar := LayoutLiteral.variableIndex_le_maxVar (clauseAt_mem hc) hmem
  unfold numVars
  omega

/-! ### The routing source -/

/-- The rank of the occurrence at position `t` of the clause `c` among all
occurrences of the variable `j`. -/
def rankOf (φ : List (List ι)) (j c t : ℕ) : ℕ :=
  occPre φ j c + (clauseAt φ c).countPBefore (isVar j) t

theorem rankOf_lt_occPre_succ (φ : List (List ι)) {j c t : ℕ} (hc : c < φ.length)
    (ht : t < (clauseAt φ c).length) (hv : isVar j (clauseAt φ c)[t] = true) :
    rankOf φ j c t < occPre φ j (c + 1) := by
  have h2 : (clauseAt φ c).countPBefore (isVar j) t < (clauseAt φ c).countP (isVar j) :=
    List.countPBefore_lt_countP_of_lt_length_of_pos (h := ht) hv
  have h3 := occPre_succ φ j c hc
  unfold rankOf
  omega

theorem occPre_le_rankOf (φ : List (List ι)) (j c t : ℕ) : occPre φ j c ≤ rankOf φ j c t := by
  unfold rankOf; omega

theorem rankOf_lt (φ : List (List ι)) {j c t : ℕ} (hc : c < φ.length)
    (ht : t < (clauseAt φ c).length) (hv : isVar j (clauseAt φ c)[t] = true) :
    rankOf φ j c t < occCount φ j := by
  have h1 := rankOf_lt_occPre_succ φ hc ht hv
  have h3 : occPre φ j (c + 1) ≤ occCount φ j := occPre_mono φ j (by omega)
  omega

theorem rankOf_inj (φ : List (List ι)) {j c t c' t' : ℕ}
    (hc : c < φ.length) (ht : t < (clauseAt φ c).length)
    (hv : isVar j (clauseAt φ c)[t] = true)
    (hc' : c' < φ.length) (ht' : t' < (clauseAt φ c').length)
    (hv' : isVar j (clauseAt φ c')[t'] = true)
    (h : rankOf φ j c t = rankOf φ j c' t') : c = c' ∧ t = t' := by
  have hcc : c = c' := by
    rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
    · have h1 := rankOf_lt_occPre_succ φ hc ht hv
      have h2 : occPre φ j (c + 1) ≤ occPre φ j c' := occPre_mono φ j (by omega)
      have h3 := occPre_le_rankOf φ j c' t'
      omega
    · exact heq
    · have h1 := rankOf_lt_occPre_succ φ hc' ht' hv'
      have h2 : occPre φ j (c' + 1) ≤ occPre φ j c := occPre_mono φ j (by omega)
      have h3 := occPre_le_rankOf φ j c t
      omega
  subst hcc
  refine ⟨rfl, ?_⟩
  have hpb : (clauseAt φ c).countPBefore (isVar j) t
      = (clauseAt φ c).countPBefore (isVar j) t' := by
    unfold rankOf at h; omega
  have e1 : (clauseAt φ c).findIdxNth (isVar j)
      ((clauseAt φ c).countPBefore (isVar j) t) = t :=
    List.findIdxNth_countPBefore_of_lt_length_of_pos (h := ht) hv
  have e2 : (clauseAt φ c).findIdxNth (isVar j)
      ((clauseAt φ c).countPBefore (isVar j) t') = t' :=
    List.findIdxNth_countPBefore_of_lt_length_of_pos (h := ht') hv'
  rw [hpb] at e1
  omega

/-- The routing source of an occupied leaf: the `t`-th occurrence of a variable
is fed from the `t`-th leaf of that variable's block. -/
def psrc (φ : List (List ι)) (n : ℕ) : ℕ :=
  (leafLit φ n).elim 0
    (fun ℓ => vbase φ (LayoutLiteral.variableIndex ℓ) + rankOf φ (LayoutLiteral.variableIndex ℓ) (leafClause φ n) (leafOff φ n))

theorem psrc_eq (φ : List (List ι)) {n : ℕ} {ℓ : ι} (h : leafLit φ n = some ℓ) :
    psrc φ n = vbase φ (LayoutLiteral.variableIndex ℓ) + rankOf φ (LayoutLiteral.variableIndex ℓ) (leafClause φ n) (leafOff φ n) := by
  unfold psrc
  rw [h]
  rfl

/-- **An occupied leaf is fed from inside the block of its variable.** -/
theorem psrc_mem (φ : List (List ι)) {n : ℕ} {ℓ : ι} (h : leafLit φ n = some ℓ) :
    (LayoutLiteral.variableIndex ℓ) < numVars φ ∧ vbase φ (LayoutLiteral.variableIndex ℓ) ≤ psrc φ n ∧
      psrc φ n < vbase φ (LayoutLiteral.variableIndex ℓ) + 2 ^ bexpFun φ (LayoutLiteral.variableIndex ℓ) := by
  obtain ⟨hc, ht, hget, hn, hsize⟩ := leafLit_spec φ h
  have hgetv : (clauseAt φ (leafClause φ n))[leafOff φ n] = ℓ := by
    rw [List.getElem?_eq_getElem ht] at hget
    exact Option.some_injective _ hget
  have hmem : ℓ ∈ clauseAt φ (leafClause φ n) := by
    rw [← hgetv]; exact List.getElem_mem ht
  have hvar : (LayoutLiteral.variableIndex ℓ) < numVars φ := lit_var_lt φ hc hmem
  have hisv : isVar (LayoutLiteral.variableIndex ℓ) (clauseAt φ (leafClause φ n))[leafOff φ n] = true := by
    rw [hgetv]; simp [isVar]
  have hrank : rankOf φ (LayoutLiteral.variableIndex ℓ) (leafClause φ n) (leafOff φ n) < occCount φ (LayoutLiteral.variableIndex ℓ) :=
    rankOf_lt φ hc ht hisv
  have hblk : occCount φ (LayoutLiteral.variableIndex ℓ) ≤ 2 ^ bexpFun φ (LayoutLiteral.variableIndex ℓ) := occCount_le_block φ hvar
  rw [psrc_eq φ h]
  exact ⟨hvar, by omega, by omega⟩

theorem leafLit_getElem (φ : List (List ι)) {n : ℕ} {ℓ : ι} (h : leafLit φ n = some ℓ)
    (ht : leafOff φ n < (clauseAt φ (leafClause φ n)).length) :
    (clauseAt φ (leafClause φ n))[leafOff φ n] = ℓ := by
  obtain ⟨-, -, hget, -, -⟩ := leafLit_spec φ h
  rw [List.getElem?_eq_getElem ht] at hget
  exact Option.some_injective _ hget

theorem leafLit_isVar (φ : List (List ι)) {n : ℕ} {ℓ : ι} (h : leafLit φ n = some ℓ)
    (ht : leafOff φ n < (clauseAt φ (leafClause φ n)).length) :
    isVar (LayoutLiteral.variableIndex ℓ) (clauseAt φ (leafClause φ n))[leafOff φ n] = true := by
  rw [leafLit_getElem φ h ht]
  simp [isVar]

/-! ### The allocation stays inside the cube -/

theorem k_pos (φ : List (List ι)) {k : ℕ} (hk : layoutBudget φ ≤ 2 ^ k) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have h8 : 8 ≤ layoutBudget φ := by unfold layoutBudget; omega
    simp only [pow_zero] at hk
    omega
  · exact h

theorem block_fits (φ : List (List ι)) {k i : ℕ} (hk : layoutBudget φ ≤ 2 ^ k) (hi : i < numBlocks φ) :
    apos (bexpFun φ) i + 2 ^ bexpFun φ i ≤ 2 ^ k := by
  have h1 := apos_add_le_two_mul_sum (bexpFun φ) i
  have hsub : Finset.range (i + 1) ⊆ Finset.range (numBlocks φ) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  have h2 : ∑ j ∈ Finset.range (i + 1), 2 ^ bexpFun φ j
      ≤ ∑ j ∈ Finset.range (numBlocks φ), 2 ^ bexpFun φ j :=
    Finset.sum_le_sum_of_subset hsub
  have h3 := two_mul_sum_block_le φ
  omega

theorem bexpFun_lt (φ : List (List ι)) {k i : ℕ} (hk : layoutBudget φ ≤ 2 ^ k) (hi : i < numBlocks φ) :
    bexpFun φ i < k := by
  have h1 : 2 ^ bexpFun φ i ≤ ∑ j ∈ Finset.range (numBlocks φ), 2 ^ bexpFun φ j :=
    Finset.single_le_sum (f := fun j => 2 ^ bexpFun φ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  have h3 := two_mul_sum_block_le φ
  have h4 : 2 ^ (bexpFun φ i + 1) ≤ 2 ^ k := by rw [pow_succ]; omega
  have h5 : bexpFun φ i + 1 ≤ k := (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  omega

/-! ### The routing map is a permutation of the cube -/

theorem psrc_lt (φ : List (List ι)) {k n : ℕ} (hk : layoutBudget φ ≤ 2 ^ k) {ℓ : ι}
    (hℓ : leafLit φ n = some ℓ) : psrc φ n < 2 ^ k := by
  obtain ⟨hvar, h1, h2⟩ := psrc_mem φ hℓ
  have h3 := block_fits φ hk (i := (LayoutLiteral.variableIndex ℓ)) (by unfold numBlocks; omega)
  unfold vbase at h1 h2
  omega

theorem psrc_inj (φ : List (List ι)) {n m : ℕ} {ℓ ℓ' : ι}
    (hℓ : leafLit φ n = some ℓ) (hℓ' : leafLit φ m = some ℓ')
    (heq : psrc φ n = psrc φ m) : n = m := by
  obtain ⟨hc, ht, hget, hn', hsize⟩ := leafLit_spec φ hℓ
  obtain ⟨hc', ht', hget', hm', hsize'⟩ := leafLit_spec φ hℓ'
  obtain ⟨hvar, h1, h2⟩ := psrc_mem φ hℓ
  obtain ⟨hvar', h1', h2'⟩ := psrc_mem φ hℓ'
  unfold vbase at h1 h2 h1' h2'
  have hj : (LayoutLiteral.variableIndex ℓ) = (LayoutLiteral.variableIndex ℓ') :=
    block_unique (bexpFun φ) h1 h2 (by rw [heq]; exact h1') (by rw [heq]; exact h2')
  rw [psrc_eq φ hℓ, psrc_eq φ hℓ', hj] at heq
  have hrank : rankOf φ (LayoutLiteral.variableIndex ℓ') (leafClause φ n) (leafOff φ n)
      = rankOf φ (LayoutLiteral.variableIndex ℓ') (leafClause φ m) (leafOff φ m) := by
    unfold vbase at heq; omega
  have hv : isVar (LayoutLiteral.variableIndex ℓ') (clauseAt φ (leafClause φ n))[leafOff φ n] = true := by
    rw [← hj]; exact leafLit_isVar φ hℓ ht
  have hv' : isVar (LayoutLiteral.variableIndex ℓ') (clauseAt φ (leafClause φ m))[leafOff φ m] = true :=
    leafLit_isVar φ hℓ' ht'
  obtain ⟨hcc, htt⟩ := rankOf_inj φ hc ht hv hc' ht' hv' hrank
  rw [hn', hm', hcc, htt]

/-- The complete routing source, extending the occupied-leaf map by matching
unused source and target indices in increasing order. -/
def src (φ : List (List ι)) (k n : ℕ) : ℕ :=
  canonicalInjExtension (2 ^ k) (psrc φ) (fun v => (leafLit φ v).isSome) n

/-- Find the unique source index routed to a target index in the cube. -/
def srcInv (φ : List (List ι)) (k m : ℕ) : ℕ :=
  ((List.range (2 ^ k)).find? (fun n => decide (src φ k n = m))).getD (2 ^ k)

/-! ### The layout -/

/-- **The allocation.**  A CNF whose layout budget fits in the cube has this
layout: round every demand up to a power of two, place the blocks left to right
each at the next multiple of its own size, and route the `t`-th occurrence of a
variable to the `t`-th leaf of that variable's block. -/
def layout (φ : List (List ι)) (k : ℕ) (hk : layoutBudget φ ≤ 2 ^ k) :
    CnfLayout φ k := by
  classical
  have hkpos := k_pos φ hk
  let g := src φ k
  have hprops :=
    canonicalInjExtension_props (2 ^ k) (psrc φ)
      (fun n => (leafLit φ n).isSome)
      (by
        intro n _ hsome
        obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hsome
        exact psrc_lt φ hk hℓ)
      (by
        intro n m _ _ hsn hsm heq
        obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hsn
        obtain ⟨ℓ', hℓ'⟩ := Option.isSome_iff_exists.mp hsm
        exact psrc_inj φ hℓ hℓ' heq)
  refine {
    bexp := bexp φ
    bexp_lt := fun n _ => bexpOf_lt (bexpFun φ) hkpos (fun i hi => bexpFun_lt φ hk hi) n
    bexp_stable := fun n m _ _ h => bexpOf_stable (bexpFun φ) (numBlocks φ) n m h
    vbase := vbase φ
    vbase_lt := ?_
    vbase_inj := ?_
    cbase := cbase φ
    cbase_lt := ?_
    cbase_align := ?_
    cbase_pos := ?_
    cbase_inj := ?_
    leafLit := leafLit φ
    leafLit_mem := ?_
    leafLit_covers := ?_
    src := g
    src_lt := hprops.1
    src_inj := fun n m hn hm h => hprops.2.1 n m hn hm h
    src_block := ?_ }
  · intro j hj
    have h1 := block_fits φ hk (i := j) (by unfold numBlocks numVars; omega)
    have h2 := Nat.two_pow_pos (bexpFun φ j)
    unfold vbase
    omega
  · intro j j' _ _ h
    exact apos_injOn (bexpFun φ) h
  · intro c hc
    have h1 := block_fits φ hk (i := numVars φ + c) (by unfold numBlocks; omega)
    have h2 := Nat.two_pow_pos (bexpFun φ (numVars φ + c))
    unfold cbase
    omega
  · intro c hc
    rw [bexp_cbase φ hc]
    exact apos_mod (bexpFun φ) (numVars φ + c)
  · intro c hc
    rw [bexp_cbase φ hc, bexpFun_clause φ c]
    exact Nat.clog_pos (by norm_num) (by omega)
  · intro c c' _ _ h
    have := apos_injOn (bexpFun φ) h
    omega
  · intro n ℓ hn hℓ
    obtain ⟨hc, ht, hget, hn', hsize⟩ := leafLit_spec φ hℓ
    refine ⟨leafClause φ n, hc, ?_, ?_⟩
    · rw [bexp_cbase φ hc]
      exact div_bexpOf_eq (bexpFun φ) (i := numVars φ + leafClause φ n)
        (by unfold cbase at hn'; omega) (by unfold cbase at hn'; omega)
    · rw [← leafLit_getElem φ hℓ ht]
      exact List.getElem_mem ht
  · intro c hc ℓ hmem
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hmem
    have hsize : t < 2 ^ bexpFun φ (numVars φ + c) := by
      have := clauseLength_le_block φ c; omega
    refine ⟨cbase φ c + t, ?_, ?_, ?_⟩
    · have h1 := block_fits φ hk (i := numVars φ + c) (by unfold numBlocks; omega)
      unfold cbase
      omega
    · rw [bexp_cbase φ hc]
      exact div_bexpOf_eq (bexpFun φ) (i := numVars φ + c)
        (by unfold cbase; omega) (by unfold cbase; omega)
    · rw [leafLit_at φ hc ht, List.getElem?_eq_getElem ht, hget]
  · intro n ℓ hn hℓ
    have hsome : (leafLit φ n).isSome = true := by rw [hℓ]; rfl
    have hsrc : g n = psrc φ n := hprops.2.2 n hn hsome
    rw [hsrc]
    obtain ⟨hvar, h1, h2⟩ := psrc_mem φ hℓ
    unfold vbase at h1 h2
    have hbe : bexp φ (psrc φ n) = bexpFun φ (LayoutLiteral.variableIndex ℓ) :=
      bexpOf_of_mem (bexpFun φ) (by unfold numBlocks; omega) h1 h2
    rw [hbe, div_bexpOf_eq (bexpFun φ) h1 h2]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (apos_mod (bexpFun φ) (LayoutLiteral.variableIndex ℓ)))

theorem srcInv_src (φ : List (List ι)) (k : ℕ) (hk : layoutBudget φ ≤ 2 ^ k)
    (n : ℕ) (hn : n < 2 ^ k) : srcInv φ k (src φ k n) = n := by
  let p : ℕ → Bool := fun j => decide (src φ k j = src φ k n)
  have hex : ∃ j ∈ List.range (2 ^ k), p j = true :=
    ⟨n, List.mem_range.mpr hn, by simp [p]⟩
  have hs : ((List.range (2 ^ k)).find? p).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hjp : p j = true := List.find?_some hj
  have hjmem : j ∈ List.range (2 ^ k) := List.mem_of_find?_eq_some hj
  have hjeq : src φ k j = src φ k n := by
    simpa only [p, decide_eq_true_eq] using hjp
  have hji : j = n := (layout φ k hk).src_inj j n
    (List.mem_range.mp hjmem) hn hjeq
  change ((List.range (2 ^ k)).find? p).getD (2 ^ k) = n
  rw [hj, Option.getD_some, hji]

theorem srcInv_spec (φ : List (List ι)) (k : ℕ) (hk : layoutBudget φ ≤ 2 ^ k)
    (m : ℕ) (hm : m < 2 ^ k) :
    srcInv φ k m < 2 ^ k ∧ src φ k (srcInv φ k m) = m := by
  let F : Fin (2 ^ k) → Fin (2 ^ k) :=
    fun x => ⟨src φ k x, (layout φ k hk).src_lt x x.isLt⟩
  have hFinj : Function.Injective F := by
    intro x y h
    apply Fin.ext
    exact (layout φ k hk).src_inj x y x.isLt y.isLt (congrArg Fin.val h)
  obtain ⟨n, hn⟩ := Finite.surjective_of_injective hFinj ⟨m, hm⟩
  have heq : src φ k n = m := congrArg Fin.val hn
  constructor
  · rw [← heq, srcInv_src φ k hk n n.isLt]
    exact n.isLt
  · rw [← heq, srcInv_src φ k hk n n.isLt, heq]

/-- The executable routing permutation on cube words, with a bounded inverse scan. -/
def routingPerm (φ : List (List ι)) (k : ℕ) (hk : layoutBudget φ ≤ 2 ^ k) :
    Equiv.Perm (Fin k → Bool) where
  toFun v := wordOfNat k (src φ k (wnum v))
  invFun v := wordOfNat k (srcInv φ k (wnum v))
  left_inv := by
    intro v
    have hv := wnum_lt_two_pow v
    have hsrc := (layout φ k hk).src_lt (wnum v) hv
    change src φ k (wnum v) < 2 ^ k at hsrc
    change wordOfNat k (srcInv φ k
      (wnum (wordOfNat k (src φ k (wnum v))))) = v
    rw [wnum_wordOfNat hsrc, srcInv_src φ k hk (wnum v) hv, wordOfNat_wnum]
  right_inv := by
    intro v
    have hv := wnum_lt_two_pow v
    have hspec := srcInv_spec φ k hk (wnum v) hv
    change wordOfNat k (src φ k
      (wnum (wordOfNat k (srcInv φ k (wnum v))))) = v
    rw [wnum_wordOfNat hspec.1, hspec.2, wordOfNat_wnum]

end CnfAlloc

/-- **The allocation.**  A CNF of size at most `2 ^ k / 8` admits a layout.

Every demand is rounded up to a power of two — one block per variable `j` of size
at least the number of occurrences of `j`, one block per clause `c` of size at
least `max (c.length) 2` — and the blocks are allocated left to right, each at the
next multiple of its own size (`apos`), so that alignment holds by construction
and no sorting is needed.  Rounding up wastes less than one block each, so the
total is at most twice the sum of the demands (`apos_add_le_two_mul_sum`), which
`layoutBudget φ ≤ 2 ^ k` covers (`two_mul_sum_block_le`); the leftover leaves are
singleton blocks.  `src` sends the `t`-th occurrence of the variable `(LayoutLiteral.variableIndex ℓ)` to
the `t`-th leaf of that variable's block (`psrc`, ranked by
`List.countPBefore`) and is extended to a permutation of the whole cube
by matching unused source and target indices in increasing order
(`CnfAlloc.src`).  See `CnfAlloc.layout`. -/
theorem exists_cnfLayout (φ : List (List ι)) (k : ℕ)
    (hk : layoutBudget φ ≤ 2 ^ k) : Nonempty (CnfLayout φ k) :=
  ⟨CnfAlloc.layout φ k hk⟩

end

end
end PCP.BenSassonSudan
