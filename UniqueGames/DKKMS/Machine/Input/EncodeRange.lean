import UniqueGames.DKKMS.ThreeLinBitLayout

/-!
# The range of `BundledThreeLin.encode`, bit by bit

Part of the polynomial-time machine for the reduction of Dinur–Khot–Kindler–Minzer–Safra
(DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*. The reduction's emitter is a
structured-RAM `Cmd` that must run on every `x : List Bool`, while the correctness theorems for
its parts only describe `x = BundledThreeLin.encode I`. The machine is
`validator ; ifZero flag (pipeline) (fixed output)` (`UniqueGames.DKKMS.Machine.Input.Guard`), so
the validator has to decide `∃ I, BundledThreeLin.encode I = x`. This file gives that set as an
explicit conjunction of checks on `bitAt x j` and `x.length`, with no list structure left in it,
and proves it is exactly the range of `encode` (`validBits_iff`).

## Why not `decode? x ≠ none`

`BundledThreeLin.decode?` is not a range test.  `decode? x = some I` does not imply
`encode I = x`:

* the two size fields are read as `a.length`, `b.length` of whatever `decodeWirePair` returns, so a
  `false` bit inside them is accepted (`wirePair [false] …` decodes with `n = 1`);
* the incidence table is read through `bitAt`, so a table longer than `m * n` (extra trailing
  bits) or shorter (missing bits read as `false`) is accepted;
* the right-hand sides are read through `bitAt`, so any trailing length is accepted.

All three are excluded below by the exact length equation plus the "all ones" checks on the
unary fields.  No `n = 0` / `m = 0` special case is needed: the counting checks already force
`m = 0 ↔ n = 0` (an equation needs three variables; a variable needs five equations), and the
only such instance `n = m = 0` is the six-bit string `0 1 0 1 0 1`, which the checks accept.

## The layout (from `UniqueGames.DKKMS.ThreeLinBitLayout`)

```
 0 .. 2n-1          1 1 … 1          n, doubled unary
 2n, 2n+1           0 1              separator
 2n+2 .. 2n+2m+1    1 1 … 1          m, doubled unary
 2n+2m+2, +3        0 1              separator
 V + 2p, V + 2p+1   b b              incidence bit p = i + n*e, V = 2n+2m+4   (p < m*n)
 V + 2mn, +1        0 1              separator
 R + e              rhs of e         R = V + 2mn + 2 = rhsBase n m           (e < m)
 total length       2n + 3m + 2mn + 6
```

## Scan order and sub-checks for a machine implementation

Everything is phrased against the two *scanned* sizes `scanN x`, `scanM x`, so the machine never
guesses `n` or `m`:

**(i) Size / format parse** (`Format x (scanN x) (scanM x)`), one left-to-right pass.

1. `n := scanN x = runLen x 0 |x|`: count `i = 0, 1, …` while `bitAt x (2 i) = true`, for at
   most `|x|` steps (this is `Block.scanUntilCmd` with base `0`, stride `2`; `runLen_eq` pins it).
2. `m := scanM x = runLen x (2n+2) |x|`: the same scan from base `2n+2`.
3. `F.length`: `|x| = 2n + 3m + 2(m*n) + 6`.  Do this check first after the scans: it bounds
   every later index, and all later loops have trip counts `≤ |x|` (`Format.n_le` etc.).
4. `F.nOnes`: `bitAt x j = true` for `j < 2n` (both copies of each unary bit; the even ones are
   already known from the scan, the odd ones are not).
5. `F.nSepLo`, `F.nSepHi`: bits `2n`, `2n+1` are `0`, `1`.
6. `F.mOnes`: `bitAt x (2n+2+j) = true` for `j < 2m`.
7. `F.mSepLo`, `F.mSepHi`: bits `2n+2+2m`, `2n+2+2m+1` are `0`, `1`.
8. `F.tableDoubled`: for `p < m*n`, `bitAt x (V+2p+1) = bitAt x (V+2p)`, `V = varsBase n m`.
9. `F.tSepLo`, `F.tSepHi`: bits `V + 2(m*n)`, `V + 2(m*n) + 1` are `0`, `1`.

The right-hand-side block needs no check beyond the length equation.

**(ii) Counting checks** (`Counts x (scanN x) (scanM x)`), with
`tableBit x n m e i = bitAt x (V + 2 (i + n e))`:

1. `C.rowSum`: for each `e < m`, `∑_{i<n} tableBit e i = 3`         (`m * n` reads);
2. `C.overlap`: for `e < m`, `e' < m`, `e ≠ e'`,
   `∑_{i<n} (tableBit e i ∧ tableBit e' i) ≤ 1`                         (`m * m * n` reads);
3. `C.colSum`: for each `i < n`, `∑_{e<m} tableBit e i = 5`          (`n * m` reads).

The counters are bounded by `n ≤ |x|` or `m ≤ |x|`.  `scanN x ≤ |x|` and `scanM x ≤ |x|` hold
unconditionally (`scanN_le`, `scanM_le`), so the counting loops run at most `|x|^3` inner
iterations even on malformed input; under `Format` they run at most `|x|^2` (`Format.mmn_le`).

## Main results

* `validBits_iff : ValidBits x ↔ ∃ I, BundledThreeLin.encode I = x`.
* `ofBits`/`encode_ofBits`: on valid input, the instance is read off the bits:
  `n = scanN x`, `m = scanM x`, `i ∈ vars e ↔ tableBit x n m e i`, `rhs e = 1 ↔ bitAt x (R + e)`.
* `encode_eq_readback`/`scanN_encode`/`tableBit_encode`: the converse readings for
  `x = encode I`.
-/

noncomputable section

namespace UniqueGames.DKKMS

namespace ValidInput


open scoped BigOperators

/-! ## §1  Definitions -/

/-- The bounded unary scan: the number of consecutive `true` bits at `base, base+2, base+4, …`,
reading at most `k` of them. -/
def runLen (x : List Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if bitAt x base then runLen x (base + 2) k + 1 else 0

/-- The variable count as a machine scans it. -/
def scanN (x : List Bool) : ℕ := runLen x 0 x.length

/-- The equation count as a machine scans it, starting past the first separator. -/
def scanM (x : List Bool) : ℕ := runLen x (2 * scanN x + 2) x.length

/-- Where the incidence table starts (`BundledThreeLin.varsBase` as a function of the sizes). -/
def varsBase (n m : ℕ) : ℕ := 2 * n + 2 * m + 4

/-- Where the right-hand sides start (`BundledThreeLin.rhsBase` as a function of the sizes). -/
def rhsBase (n m : ℕ) : ℕ := 2 * n + 2 * m + 2 * (m * n) + 6

/-- The incidence bit of (equation `e`, variable `i`): the first copy of table entry
`i + n * e = finProdFinEquiv (e, i)`. -/
def tableBit (x : List Bool) (n m e i : ℕ) : Bool := bitAt x (varsBase n m + 2 * (i + n * e))

/-- **The format / size checks** for sizes `n`, `m`. -/
structure Format (x : List Bool) (n m : ℕ) : Prop where
  length : x.length = 2 * n + 3 * m + 2 * (m * n) + 6
  nOnes : ∀ j, j < 2 * n → bitAt x j = true
  nSepLo : bitAt x (2 * n) = false
  nSepHi : bitAt x (2 * n + 1) = true
  mOnes : ∀ j, j < 2 * m → bitAt x (2 * n + 2 + j) = true
  mSepLo : bitAt x (2 * n + 2 + 2 * m) = false
  mSepHi : bitAt x (2 * n + 2 + 2 * m + 1) = true
  tableDoubled : ∀ p, p < m * n → bitAt x (varsBase n m + 2 * p + 1) = bitAt x (varsBase n m + 2 * p)
  tSepLo : bitAt x (varsBase n m + 2 * (m * n)) = false
  tSepHi : bitAt x (varsBase n m + 2 * (m * n) + 1) = true

/-- **The counting checks** for sizes `n`, `m`: the three regularity conditions of
`BundledThreeLin`, as finite sums of table bits. -/
structure Counts (x : List Bool) (n m : ℕ) : Prop where
  rowSum : ∀ e, e < m → ∑ i ∈ Finset.range n, (tableBit x n m e i).toNat = 3
  overlap : ∀ e, e < m → ∀ e', e' < m → e ≠ e' →
    ∑ i ∈ Finset.range n, (tableBit x n m e i && tableBit x n m e' i).toNat ≤ 1
  colSum : ∀ i, i < n → ∑ e ∈ Finset.range m, (tableBit x n m e i).toNat = 5

/-- **The validator's specification**: the format and counting checks at the scanned sizes. -/
def ValidBits (x : List Bool) : Prop :=
  Format x (scanN x) (scanM x) ∧ Counts x (scanN x) (scanM x)

/-! ## §2  The scan -/

theorem runLen_le (x : List Bool) : ∀ (base k : ℕ), runLen x base k ≤ k
  | _, 0 => le_rfl
  | base, k + 1 => by
    unfold runLen
    split
    · exact Nat.succ_le_succ (runLen_le x (base + 2) k)
    · exact Nat.zero_le _

/-- **The scan's answer.** If the bits at `base + 2 i` are `true` for `i < n` and `false` at
`i = n`, and the read limit `k` is at least `n`, the scan returns `n`. -/
theorem runLen_eq (x : List Bool) : ∀ {base n k : ℕ}, (∀ i, i < n → bitAt x (base + 2 * i) = true) →
    bitAt x (base + 2 * n) = false → n ≤ k → runLen x base k = n
  | base, n, 0, _, _, hk => by simp [runLen]; omega
  | base, 0, k + 1, _, hs, _ => by simp at hs; simp [runLen, hs]
  | base, n + 1, k + 1, h, hs, hk => by
    have h0 : bitAt x base = true := by simpa using h 0 (by omega)
    have ih := runLen_eq x (base := base + 2) (n := n) (k := k)
      (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show base + 2 * (i + 1) = base + 2 + 2 * i by ring] at this)
      (by rwa [show base + 2 * (n + 1) = base + 2 + 2 * n by ring] at hs) (by omega)
    simp [runLen, h0, ih]

theorem scanN_le (x : List Bool) : scanN x ≤ x.length := runLen_le _ _ _

theorem scanM_le (x : List Bool) : scanM x ≤ x.length := runLen_le _ _ _

/-- Unconditional cost bound: the counting loops at the scanned sizes have at most `|x|^3`
inner iterations, even on malformed input. -/
theorem scan_cube_le (x : List Bool) : scanM x * scanM x * scanN x ≤ x.length ^ 3 := by
  have h1 := scanN_le x
  have h2 := scanM_le x
  calc scanM x * scanM x * scanN x ≤ x.length * x.length * x.length :=
        Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h1
    _ = x.length ^ 3 := by ring

namespace Format

variable {x : List Bool} {n m : ℕ}

/-- Under the format checks, the scans read the sizes. -/
theorem scanN_eq (h : Format x n m) : scanN x = n :=
  runLen_eq x (fun i hi => by simpa using h.nOnes (2 * i) (by omega)) (by simpa using h.nSepLo)
    (by rw [h.length]; omega)

theorem scanM_eq (h : Format x n m) : scanM x = m := by
  unfold scanM
  rw [h.scanN_eq]
  exact runLen_eq x (fun i hi => h.mOnes (2 * i) (by omega)) h.mSepLo (by rw [h.length]; omega)

theorem n_le (h : Format x n m) : n ≤ x.length := by rw [h.length]; omega

theorem m_le (h : Format x n m) : m ≤ x.length := by rw [h.length]; omega

theorem mn_le (h : Format x n m) : m * n ≤ x.length := by rw [h.length]; omega

/-- The overlap loop's trip count is quadratic in `|x|` under the format checks. -/
theorem mmn_le (h : Format x n m) : m * m * n ≤ x.length ^ 2 := by
  calc m * m * n = m * (m * n) := by ring
    _ ≤ x.length * x.length := Nat.mul_le_mul h.m_le h.mn_le
    _ = x.length ^ 2 := by ring

/-- Every table position the counting checks read lies inside `x`. -/
theorem tableBit_pos_lt (h : Format x n m) {e i : ℕ} (he : e < m) (hi : i < n) :
    varsBase n m + 2 * (i + n * e) + 1 < x.length := by
  have : i + n * e < m * n := by
    calc i + n * e < n + n * e := by omega
      _ = n * (e + 1) := by ring
      _ ≤ n * m := Nat.mul_le_mul_left _ he
      _ = m * n := by ring
  rw [h.length, varsBase]; omega

end Format

theorem validBits_iff_exists {x : List Bool} :
    ValidBits x ↔ ∃ n m, Format x n m ∧ Counts x n m := by
  constructor
  · rintro ⟨hf, hc⟩; exact ⟨_, _, hf, hc⟩
  · rintro ⟨n, m, hf, hc⟩
    rw [ValidBits, hf.scanN_eq, hf.scanM_eq]
    exact ⟨hf, hc⟩

/-! ## §3  Counting in `Finset` versus sums of bits -/

theorem card_filter_eq_sum (f : ℕ → Bool) (n : ℕ) :
    (Finset.univ.filter fun i : Fin n => f i = true).card
      = ∑ i ∈ Finset.range n, (f i).toNat := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if f i = true then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases f i <;> rfl

/-! ## §4  List lemmas -/

theorem bitAt_drop (x : List Bool) (k i : ℕ) : bitAt (x.drop k) i = bitAt x (k + i) := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem eq_ofFn_bitAt {x : List Bool} {N : ℕ} (h : x.length = N) :
    x = List.ofFn fun p : Fin N => bitAt x p := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [bitAt, List.getD_eq_getElem?_getD]

/-- **Recognising a `wirePair` bit by bit**: if the first `2|a|` bits of `x` are `a` doubled and the
next two are the separator, then `x = wirePair a (x.drop (2|a|+2))`. -/
theorem eq_pair_of_bits : ∀ (a x : List Bool), 2 * a.length + 2 ≤ x.length →
    (∀ j, j < 2 * a.length → bitAt x j = bitAt a (j / 2)) →
    bitAt x (2 * a.length) = false → bitAt x (2 * a.length + 1) = true →
    x = wirePair a (x.drop (2 * a.length + 2))
  | [], x, hlen, _, h0, h1 => by
    match x, hlen with
    | b0 :: b1 :: rest, _ =>
      simp only [bitAt, List.length_nil, Nat.mul_zero, Nat.zero_add] at h0 h1
      simp at h0 h1
      subst h0; subst h1
      simp [wirePair]
  | b :: a, x, hlen, hbits, h0, h1 => by
    match x, hlen with
    | c0 :: c1 :: rest, hlen =>
      have hc0 : c0 = b := by simpa [bitAt] using hbits 0 (by simp)
      have hc1 : c1 = b := by simpa [bitAt] using hbits 1 (by simp; omega)
      subst c0; subst c1
      have hl : 2 * a.length + 2 ≤ rest.length := by simp at hlen; omega
      have hb' : ∀ j, j < 2 * a.length → bitAt rest j = bitAt a (j / 2) := by
        intro j hj
        have := hbits (j + 2) (by simp; omega)
        rw [bitAt_cons_cons, show (j + 2) / 2 = j / 2 + 1 by omega, bitAt_cons_succ] at this
        exact this
      have h0' : bitAt rest (2 * a.length) = false := by
        have := h0
        rw [show 2 * (b :: a).length = 2 * a.length + 2 by simp; ring, bitAt_cons_cons] at this
        exact this
      have h1' : bitAt rest (2 * a.length + 1) = true := by
        have := h1
        rw [show 2 * (b :: a).length + 1 = 2 * a.length + 1 + 2 by simp; ring,
          bitAt_cons_cons] at this
        exact this
      have ih := eq_pair_of_bits a rest hl hb' h0' h1'
      rw [show wirePair (b :: a) _ = b :: b :: wirePair a _ from rfl]
      have hd : (b :: b :: rest).drop (2 * (b :: a).length + 2)
          = rest.drop (2 * a.length + 2) := by
        rw [show 2 * (b :: a).length + 2 = (2 * a.length + 2) + 2 by simp; ring]
        rfl
      rw [hd, ← ih]

/-! ## §5  Building the instance from valid bits -/

theorem rowSum_card {x : List Bool} {n m : ℕ} (hc : Counts x n m) (e : Fin m) :
    (Finset.univ.filter fun i : Fin n => tableBit x n m e i = true).card = 3 := by
  rw [card_filter_eq_sum (fun i => tableBit x n m e i)]
  exact hc.rowSum e e.2

/-- **The instance read off valid bits.** -/
def ofBits (x : List Bool) (n m : ℕ) (hc : Counts x n m) : BundledThreeLin where
  n := n
  m := m
  inst :=
    { vars := fun e => Finset.univ.filter fun i : Fin n => tableBit x n m e i = true
      card_vars := rowSum_card hc
      rhs := fun e => if bitAt x (rhsBase n m + e) = true then 1 else 0 }
  regular := by
    refine ⟨fun e e' hne => ?_, fun i => ?_⟩
    · have hset : ((Finset.univ.filter fun i : Fin n => tableBit x n m e i = true) ∩
          Finset.univ.filter fun i : Fin n => tableBit x n m e' i = true)
          = Finset.univ.filter fun i : Fin n =>
              (tableBit x n m e i && tableBit x n m e' i) = true := by
        ext i; simp
      have key := hc.overlap e e.2 e' e'.2 (fun h => hne (Fin.ext h))
      rw [← card_filter_eq_sum (fun i => tableBit x n m e i && tableBit x n m e' i), ← hset] at key
      exact key
    · have hset : (Finset.univ.filter fun e : Fin m =>
            i ∈ Finset.univ.filter fun i : Fin n => tableBit x n m e i = true)
          = Finset.univ.filter fun e : Fin m => tableBit x n m e i = true := by
        ext e; simp
      have key := hc.colSum i i.2
      rw [← card_filter_eq_sum (fun e => tableBit x n m e i), ← hset] at key
      exact key

@[simp] theorem ofBits_n (x : List Bool) (n m : ℕ) (hc : Counts x n m) :
    (ofBits x n m hc).n = n := rfl

@[simp] theorem ofBits_m (x : List Bool) (n m : ℕ) (hc : Counts x n m) :
    (ofBits x n m hc).m = m := rfl

theorem mem_ofBits_vars (x : List Bool) (n m : ℕ) (hc : Counts x n m) (e : Fin m) (i : Fin n) :
    i ∈ (ofBits x n m hc).inst.vars e ↔ tableBit x n m e i = true := by
  show i ∈ Finset.univ.filter (fun i : Fin n => tableBit x n m e i = true) ↔ _
  rw [Finset.mem_filter]
  simp

theorem ofBits_rhs_eq_one (x : List Bool) (n m : ℕ) (hc : Counts x n m) (e : Fin m) :
    (ofBits x n m hc).inst.rhs e = 1 ↔ bitAt x (rhsBase n m + e) = true := by
  simp only [ofBits]
  cases bitAt x (rhsBase n m + e) <;> decide

/-- **Valid bits are the encoding of the instance they present.** -/
theorem encode_ofBits {x : List Bool} {n m : ℕ} (hf : Format x n m) (hc : Counts x n m) :
    (ofBits x n m hc).encode = x := by
  -- peel the three `wirePair`s
  set x1 := x.drop (2 * n + 2) with hx1
  have hx : x = wirePair (unary n) x1 := by
    have := eq_pair_of_bits (unary n) x (by rw [hf.length]; simp; omega)
      (fun j hj => by
        rw [hf.nOnes j (by simpa using hj), bitAt_unary]; simp at hj ⊢; omega)
      (by simpa using hf.nSepLo) (by simpa using hf.nSepHi)
    simpa using this
  have hb1 : ∀ j, bitAt x1 j = bitAt x (2 * n + 2 + j) := fun j => bitAt_drop _ _ _
  have hl1 : x1.length = 2 * m + 2 + (2 * (m * n) + 2 + m) := by
    rw [hx1, List.length_drop, hf.length]; omega
  set x2 := x1.drop (2 * m + 2) with hx2
  have hx1' : x1 = wirePair (unary m) x2 := by
    have := eq_pair_of_bits (unary m) x1 (by rw [hl1]; simp)
      (fun j hj => by
        rw [hb1, hf.mOnes j (by simpa using hj), bitAt_unary]; simp at hj ⊢; omega)
      (by simpa [hb1] using hf.mSepLo)
      (by rw [length_unary, hb1, ← Nat.add_assoc]; exact hf.mSepHi)
    simpa using this
  have hb2 : ∀ j, bitAt x2 j = bitAt x (varsBase n m + j) := by
    intro j
    rw [hx2, bitAt_drop, hb1, varsBase]; congr 1; ring
  have hl2 : x2.length = 2 * (m * n) + 2 + m := by rw [hx2, List.length_drop, hl1]; omega
  set vb : List Bool := List.ofFn fun p : Fin (m * n) => bitAt x (varsBase n m + 2 * p) with hvb
  have hvbl : vb.length = m * n := by simp [hvb]
  set x3 := x2.drop (2 * (m * n) + 2) with hx3
  have hx2' : x2 = wirePair vb x3 := by
    have := eq_pair_of_bits vb x2 (by rw [hl2, hvbl]; omega)
      (fun j hj => by
        rw [hvbl] at hj
        have hp : j / 2 < m * n := by omega
        have hv : bitAt vb (j / 2) = bitAt x (varsBase n m + 2 * (j / 2)) := by
          have := bitAt_ofFn (fun p : Fin (m * n) => bitAt x (varsBase n m + 2 * p)) ⟨j / 2, hp⟩
          simpa [hvb] using this
        rw [hb2, hv]
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · congr 1; omega
        · rw [show varsBase n m + j = varsBase n m + 2 * k + 1 by omega,
            show j / 2 = k by omega]
          exact hf.tableDoubled k (by omega))
      (by rw [hb2, hvbl]; exact hf.tSepLo) (by rw [hb2, hvbl]; exact hf.tSepHi)
    simpa [hvbl] using this
  have hl3 : x3.length = m := by rw [hx3, List.length_drop, hl2]; omega
  have hb3 : ∀ e, bitAt x3 e = bitAt x (rhsBase n m + e) := by
    intro e
    rw [hx3, bitAt_drop, hb2, varsBase, rhsBase]; congr 1; ring
  -- identify the two tables
  have hvars : (ofBits x n m hc).varsBits = vb := by
    simp only [BundledThreeLin.varsBits, hvb, ofBits_m, ofBits_n]
    congr 1
    funext p
    have hv : (((finProdFinEquiv.symm p).2 : ℕ) + n * (finProdFinEquiv.symm p).1) = (p : ℕ) := by
      have := finProdFinEquiv_apply_val (finProdFinEquiv.symm p)
      rw [Equiv.apply_symm_apply] at this
      omega
    show decide (_ ∈ Finset.univ.filter fun i : Fin n =>
      tableBit x n m (finProdFinEquiv.symm p).1 i = true) = _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
    unfold tableBit
    exact congrArg (fun k => bitAt x (varsBase n m + 2 * k)) hv
  have hrhs : (ofBits x n m hc).rhsBits = x3 := by
    rw [eq_ofFn_bitAt hl3]
    simp only [BundledThreeLin.rhsBits, ofBits_m]
    congr 1
    funext e
    rw [hb3]
    have key : ∀ b : Bool,
        decide (((if b = true then 1 else 0 : Boolean.F2)) = 1) = b := by decide
    exact key _
  simp only [BundledThreeLin.encode, hvars, hrhs, ofBits_n, ofBits_m]
  rw [← hx2', ← hx1', ← hx]

/-! ## §6  The encoding satisfies the checks -/

open BundledThreeLin in
theorem varsBase_eq (I : BundledThreeLin) : varsBase I.n I.m = I.varsBase := rfl

open BundledThreeLin in
theorem rhsBase_eq (I : BundledThreeLin) : rhsBase I.n I.m = I.rhsBase := rfl

/-- **The table bits of an encoding.** -/
theorem tableBit_encode (I : BundledThreeLin) {e i : ℕ} (he : e < I.m) (hi : i < I.n) :
    tableBit I.encode I.n I.m e i = decide ((⟨i, hi⟩ : Fin I.n) ∈ I.inst.vars ⟨e, he⟩) := by
  have h := BundledThreeLin.encodeBit_vars I (finProdFinEquiv (⟨e, he⟩, ⟨i, hi⟩))
  rw [Equiv.symm_apply_apply, finProdFinEquiv_apply_val] at h
  rw [tableBit, varsBase_eq]
  exact h

theorem filter_tableBit_encode (I : BundledThreeLin) (e : Fin I.m) :
    (Finset.univ.filter fun i : Fin I.n => tableBit I.encode I.n I.m e i = true)
      = I.inst.vars e := by
  ext i
  simp [tableBit_encode I e.2 i.2]

theorem format_encode (I : BundledThreeLin) : Format I.encode I.n I.m where
  length := BundledThreeLin.encode_length I
  nOnes := fun j hj => I.encodeBit_lt_n hj
  nSepLo := I.encodeBit_at_n
  nSepHi := by
    have h := bitAt_pair_sep_high (wirePair (unary I.m) (wirePair I.varsBits I.rhsBits)) (unary I.n)
    simpa [BundledThreeLin.encode] using h
  mOnes := fun j hj => I.encodeBit_lt_m hj
  mSepLo := I.encodeBit_at_m
  mSepHi := by
    rw [show 2 * I.n + 2 + 2 * I.m + 1 = 2 * I.n + 2 + (2 * I.m + 1) by ring,
      BundledThreeLin.encodeBit_shift_n]
    simpa using bitAt_pair_sep_high (wirePair I.varsBits I.rhsBits) (unary I.m)
  tableDoubled := by
    intro p hp
    have hlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
    rw [varsBase_eq, add_assoc, BundledThreeLin.encodeBit_shift_m,
      BundledThreeLin.encodeBit_shift_m,
      bitAt_pair_lt I.rhsBits I.varsBits (by rw [hlen]; omega),
      bitAt_pair_lt I.rhsBits I.varsBits (by rw [hlen]; omega)]
    congr 1; omega
  tSepLo := by rw [varsBase_eq]; exact I.encodeBit_at_vars_end
  tSepHi := by
    have hlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
    rw [varsBase_eq, add_assoc, BundledThreeLin.encodeBit_shift_m, ← hlen]
    exact bitAt_pair_sep_high I.rhsBits I.varsBits

theorem counts_encode (I : BundledThreeLin) : Counts I.encode I.n I.m where
  rowSum := by
    intro e he
    rw [← card_filter_eq_sum (fun i => tableBit I.encode I.n I.m e i)]
    have := filter_tableBit_encode I ⟨e, he⟩
    simp only at this
    rw [this]
    exact I.inst.card_vars _
  overlap := by
    intro e he e' he' hne
    have hset : (Finset.univ.filter fun i : Fin I.n =>
          (tableBit I.encode I.n I.m e i && tableBit I.encode I.n I.m e' i) = true)
        = I.inst.vars ⟨e, he⟩ ∩ I.inst.vars ⟨e', he'⟩ := by
      rw [← filter_tableBit_encode I ⟨e, he⟩, ← filter_tableBit_encode I ⟨e', he'⟩]
      ext i; simp
    rw [← card_filter_eq_sum
      (fun i => tableBit I.encode I.n I.m e i && tableBit I.encode I.n I.m e' i), hset]
    exact I.regular.thin _ _ (fun h => hne (congrArg Fin.val h))
  colSum := by
    intro i hi
    have hset : (Finset.univ.filter fun e : Fin I.m => tableBit I.encode I.n I.m e i = true)
        = Finset.univ.filter fun e : Fin I.m => (⟨i, hi⟩ : Fin I.n) ∈ I.inst.vars e := by
      ext e; simp [tableBit_encode I e.2 hi]
    rw [← card_filter_eq_sum (fun e => tableBit I.encode I.n I.m e i), hset]
    exact I.regular.degree _

/-! ## §7  The characterization -/

/-- **The range of the encoding, by explicit checks on the sizes.** -/
theorem exists_format_counts_iff {x : List Bool} :
    (∃ n m, Format x n m ∧ Counts x n m) ↔ ∃ I : BundledThreeLin, I.encode = x := by
  constructor
  · rintro ⟨n, m, hf, hc⟩
    exact ⟨ofBits x n m hc, encode_ofBits hf hc⟩
  · rintro ⟨I, rfl⟩
    exact ⟨I.n, I.m, format_encode I, counts_encode I⟩

/-- **Main theorem: `ValidBits` is exactly the range of `BundledThreeLin.encode`.** -/
theorem validBits_iff {x : List Bool} :
    ValidBits x ↔ ∃ I : BundledThreeLin, BundledThreeLin.encode I = x :=
  validBits_iff_exists.trans exists_format_counts_iff

theorem validBits_encode (I : BundledThreeLin) : ValidBits I.encode :=
  validBits_iff.mpr ⟨I, rfl⟩

/-- **The instance a valid string encodes**, read off its bits at the scanned sizes. -/
def decodeValid (x : List Bool) (h : ValidBits x) : BundledThreeLin :=
  ofBits x (scanN x) (scanM x) h.2

theorem encode_decodeValid {x : List Bool} (h : ValidBits x) : (decodeValid x h).encode = x :=
  encode_ofBits h.1 h.2

theorem scanN_encode (I : BundledThreeLin) : scanN I.encode = I.n := (format_encode I).scanN_eq

theorem scanM_encode (I : BundledThreeLin) : scanM I.encode = I.m := (format_encode I).scanM_eq

/-- **Reading an encoding back**: if `encode I = x`, then the sizes are the scanned ones and the
two tables are the bits of `x` at the documented positions. -/
theorem encode_eq_readback {I : BundledThreeLin} {x : List Bool} (h : I.encode = x) :
    scanN x = I.n ∧ scanM x = I.m ∧
      (∀ (e : Fin I.m) (i : Fin I.n), i ∈ I.inst.vars e ↔ tableBit x I.n I.m e i = true) ∧
      (∀ e : Fin I.m, I.inst.rhs e = 1 ↔ bitAt x (rhsBase I.n I.m + e) = true) := by
  subst h
  refine ⟨scanN_encode I, scanM_encode I, fun e i => ?_, fun e => ?_⟩
  · rw [tableBit_encode I e.2 i.2]; simp
  · rw [rhsBase_eq, BundledThreeLin.encodeBit_rhs]; simp

end ValidInput

end UniqueGames.DKKMS

end
