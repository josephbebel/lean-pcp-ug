import UniqueGames.DKKMS.ThreeLinEncoding

/-! The bit positions and lengths in the bundled ThreeLin wire format. -/

namespace UniqueGames.DKKMS

/-! ## §1  `wirePair`, bit by bit

`wirePair x y = (x.flatMap fun b => [b, b]) ++ [false, true] ++ y`, so reading bit `j` of it splits
into four cases along `j`:

| region | positions | value |
|---|---|---|
| doubled `x` | `j < 2 * |x|` | `bitAt x (j / 2)` |
| separator, low | `j = 2 * |x|` | `false` |
| separator, high | `j = 2 * |x| + 1` | `true` |
| `y` | `j = 2 * |x| + 2 + i` | `bitAt y i` |

All four are proved by the same induction on `x` through `wirePair_cons`.  They are
stated with `UniqueGames.DKKMS.bitAt` (`l.getD i false`)
rather than with `getElem?` because that is the reader
`UniqueGames.DKKMS.BundledThreeLin.decodeVars` and `decodeRhs` already use. -/

theorem wirePair_cons (b : Bool) (x y : List Bool) :
    wirePair (b :: x) y = b :: b :: wirePair x y := rfl

theorem pair_nil (y : List Bool) : wirePair [] y = false :: true :: y := by
  simp [wirePair]

/-- Stepping `bitAt` over one cons cell. -/
theorem bitAt_cons_succ (a : Bool) (l : List Bool) (i : ℕ) :
    bitAt (a :: l) (i + 1) = bitAt l i := by
  show (a :: l)[i + 1]?.getD false = l[i]?.getD false
  rw [List.getElem?_cons_succ]

/-- Stepping `bitAt` over the two cells a `wirePair` prepends per bit. -/
theorem bitAt_cons_cons (a b : Bool) (l : List Bool) (i : ℕ) :
    bitAt (a :: b :: l) (i + 2) = bitAt l i := by
  rw [show i + 2 = i + 1 + 1 from rfl, bitAt_cons_succ, bitAt_cons_succ]

/-- **The doubled region.**  Bit `j` of `wirePair x y`, for `j` below `2 * |x|`, is bit `j / 2` of
`x`: each bit of `x` occupies the two positions `2 i` and `2 i + 1`. -/
theorem bitAt_pair_lt (y : List Bool) : ∀ (x : List Bool) {j : ℕ}, j < 2 * x.length →
    bitAt (wirePair x y) j = bitAt x (j / 2) := by
  intro x
  induction x with
  | nil => intro j hj; simp at hj
  | cons b xs ih =>
    intro j hj
    rw [wirePair_cons]
    match j with
    | 0 => simp [bitAt]
    | 1 => simp [bitAt]
    | (k + 2) =>
      have hk : k < 2 * xs.length := by simp at hj; omega
      have h2 : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [bitAt_cons_cons, h2, bitAt_cons_succ]
      exact ih hk

/-- **The separator's low bit.** -/
theorem bitAt_pair_sep_low (y : List Bool) : ∀ x : List Bool,
    bitAt (wirePair x y) (2 * x.length) = false := by
  intro x
  induction x with
  | nil => simp [pair_nil, bitAt]
  | cons b xs ih =>
    rw [wirePair_cons]
    have h : 2 * (b :: xs).length = (2 * xs.length) + 2 := by simp; omega
    rw [h, bitAt_cons_cons]
    exact ih

/-- **The separator's high bit.** -/
theorem bitAt_pair_sep_high (y : List Bool) : ∀ x : List Bool,
    bitAt (wirePair x y) (2 * x.length + 1) = true := by
  intro x
  induction x with
  | nil => simp [pair_nil, bitAt]
  | cons b xs ih =>
    rw [wirePair_cons]
    have h : 2 * (b :: xs).length + 1 = (2 * xs.length + 1) + 2 := by simp; omega
    rw [h, bitAt_cons_cons]
    exact ih

/-- **The right component.**  Past the separator, `wirePair x y` is `y` verbatim. -/
theorem bitAt_pair_right (y : List Bool) : ∀ (x : List Bool) (i : ℕ),
    bitAt (wirePair x y) (2 * x.length + 2 + i) = bitAt y i := by
  intro x
  induction x with
  | nil =>
    intro i
    rw [pair_nil, show 2 * ([] : List Bool).length + 2 + i = i + 2 by simp; omega,
      bitAt_cons_cons]
  | cons b xs ih =>
    intro i
    rw [wirePair_cons]
    have h : 2 * (b :: xs).length + 2 + i = (2 * xs.length + 2 + i) + 2 := by simp; omega
    rw [h, bitAt_cons_cons]
    exact ih i

/-- **The unary field, read bit by bit.**  `unary n` is `n` copies of `true`, so its doubled image
inside a `wirePair` is `true` at every position below `2 n`. -/
theorem bitAt_unary (n i : ℕ) : bitAt (unary n) i = decide (i < n) := by
  by_cases h : i < n
  · have hg : (unary n)[i]? = some true := by simp [unary, h]
    show (unary n)[i]?.getD false = _
    rw [hg]; simp [h]
  · have hg : (unary n)[i]? = none := by
      refine List.getElem?_eq_none ?_
      simpa [unary] using Nat.le_of_not_lt h
    show (unary n)[i]?.getD false = _
    rw [hg]; simp [h]

/-- Inside `wirePair (unary n) y`, every position below `2 n` carries a `true`. -/
theorem bitAt_pair_unary_lt {n j : ℕ} (y : List Bool) (hj : j < 2 * n) :
    bitAt (wirePair (unary n) y) j = true := by
  rw [bitAt_pair_lt y (unary n) (by simpa using hj), bitAt_unary]
  simp; omega

/-- Express the wire reader as optional indexing with a false default. -/
theorem bitAt_eq_getD (l : List Bool) (i : ℕ) : bitAt l i = (l[i]?).getD false := rfl

/-! ## §2  The four fields of `BundledThreeLin.encode`

`encode I = pair (unary n) (wirePair (unary m) (wirePair varsBits rhsBits))`, so §1 applied three times
lays the encoding out as

```
 0 .. 2n-1        1 1 1 … 1                 the variable count, doubled unary
 2n, 2n+1         0 1                       separator
 2n+2 .. 2n+2m+1  1 1 1 … 1                 the equation count, doubled unary
 2n+2m+2, +3      0 1                       separator
 2n+2m+4 + 2p     incidence bit p, twice    p < m*n, along `finProdFinEquiv`
 …+2mn, +1        0 1                       separator
 2n+2m+2mn+6 + e  right-hand side of e      e < m, *not* doubled
```

and the total is `2n + 3m + 2mn + 6`, which is `UniqueGames.DKKMS.BundledThreeLin.encode_length`.

The two *offsets* are named because a program computes with them: `varsBase` is where the
incidence table starts and `rhsBase` where the right-hand sides do.  Both are affine in `n` and
`m` alone, so a machine that has scanned the two unary fields can form either with three
additions. -/

namespace BundledThreeLin

/-- Where the incidence table starts: the bit of `encode I` at `varsBase I + 2 * p` is the `p`-th
incidence bit. -/
def varsBase (I : BundledThreeLin) : ℕ := 2 * I.n + 2 * I.m + 4

/-- Where the right-hand sides start.  They are *not* doubled — they are the right component of
the innermost `wirePair` — so the `e`-th is at `rhsBase I + e`. -/
def rhsBase (I : BundledThreeLin) : ℕ := 2 * I.n + 2 * I.m + 2 * (I.m * I.n) + 6

theorem rhsBase_eq (I : BundledThreeLin) : I.rhsBase = I.varsBase + 2 * (I.m * I.n) + 2 := by
  simp [rhsBase, varsBase]; ring

theorem encode_length_eq_rhsBase_add (I : BundledThreeLin) :
    I.encode.length = I.rhsBase + I.m := by
  rw [BundledThreeLin.encode_length, rhsBase]; ring

/-! ### The variable count -/

/-- The leading unary field: every bit below `2 n` is `true`. -/
theorem encodeBit_lt_n (I : BundledThreeLin) {j : ℕ} (hj : j < 2 * I.n) :
    bitAt I.encode j = true :=
  bitAt_pair_unary_lt _ hj

/-- The bit that *stops* the leading scan. -/
theorem encodeBit_at_n (I : BundledThreeLin) : bitAt I.encode (2 * I.n) = false := by
  have h := bitAt_pair_sep_low (wirePair (unary I.m) (wirePair I.varsBits I.rhsBits)) (unary I.n)
  simpa [BundledThreeLin.encode] using h

/-- Past the first separator the encoding continues with the second `wirePair`. -/
theorem encodeBit_shift_n (I : BundledThreeLin) (j : ℕ) :
    bitAt I.encode (2 * I.n + 2 + j)
      = bitAt (wirePair (unary I.m) (wirePair I.varsBits I.rhsBits)) j := by
  have h := bitAt_pair_right (wirePair (unary I.m) (wirePair I.varsBits I.rhsBits)) (unary I.n) j
  simpa [BundledThreeLin.encode] using h

/-! ### The equation count -/

/-- The second unary field. -/
theorem encodeBit_lt_m (I : BundledThreeLin) {j : ℕ} (hj : j < 2 * I.m) :
    bitAt I.encode (2 * I.n + 2 + j) = true := by
  rw [encodeBit_shift_n]
  exact bitAt_pair_unary_lt _ hj

/-- The bit that stops the second scan. -/
theorem encodeBit_at_m (I : BundledThreeLin) :
    bitAt I.encode (2 * I.n + 2 + 2 * I.m) = false := by
  rw [encodeBit_shift_n]
  simpa using bitAt_pair_sep_low (wirePair I.varsBits I.rhsBits) (unary I.m)

/-- Past the second separator the encoding continues with the table `wirePair`. -/
theorem encodeBit_shift_m (I : BundledThreeLin) (j : ℕ) :
    bitAt I.encode (I.varsBase + j) = bitAt (wirePair I.varsBits I.rhsBits) j := by
  have h := bitAt_pair_right (wirePair I.varsBits I.rhsBits) (unary I.m) j
  have hb : I.varsBase + j = 2 * I.n + 2 + (2 * (unary I.m).length + 2 + j) := by
    simp [varsBase]; ring
  rw [hb, encodeBit_shift_n]
  exact h

/-! ### The two tables -/

/-- **The incidence table.**  Bit `varsBase I + 2 * p` of the encoding says whether the variable
of the pair `finProdFinEquiv.symm p` occurs in that pair's equation.  This is the position a
machine computes when it has to decide `i ∈ I.inst.vars e`. -/
theorem encodeBit_vars (I : BundledThreeLin) (p : Fin (I.m * I.n)) :
    bitAt I.encode (I.varsBase + 2 * (p : ℕ))
      = decide ((finProdFinEquiv.symm p).2 ∈ I.inst.vars (finProdFinEquiv.symm p).1) := by
  have hlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
  have hlt : 2 * (p : ℕ) < 2 * I.varsBits.length := by rw [hlen]; omega
  rw [encodeBit_shift_m, bitAt_pair_lt I.rhsBits I.varsBits hlt]
  have h2 : 2 * (p : ℕ) / 2 = (p : ℕ) := by omega
  rw [h2]
  exact bitAt_ofFn _ p

/-- **The right-hand sides.**  They occupy the innermost `wirePair`'s right component, so they are
stored one bit per equation with no doubling. -/
theorem encodeBit_rhs (I : BundledThreeLin) (e : Fin I.m) :
    bitAt I.encode (I.rhsBase + (e : ℕ)) = decide (I.inst.rhs e = 1) := by
  have hlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
  have hb : I.rhsBase + (e : ℕ) = I.varsBase + (2 * I.varsBits.length + 2 + (e : ℕ)) := by
    rw [hlen, rhsBase, varsBase]; ring
  rw [hb, encodeBit_shift_m, bitAt_pair_right]
  exact bitAt_ofFn _ e

/-- The separator that closes the incidence table. -/
theorem encodeBit_at_vars_end (I : BundledThreeLin) :
    bitAt I.encode (I.varsBase + 2 * (I.m * I.n)) = false := by
  have hlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
  rw [show I.varsBase + 2 * (I.m * I.n) = I.varsBase + 2 * I.varsBits.length by rw [hlen],
    encodeBit_shift_m]
  exact bitAt_pair_sep_low I.rhsBits I.varsBits

end BundledThreeLin

/-! ### The budgets are affordable

A scan's budget is a register value, and the only length a program has to hand at that point is
`|encode I|`, which the relocation stage leaves in `R₃`.  These are the two inequalities that make
`|encode I|` a legal budget for both scans, so no separate size computation is needed. -/

theorem two_mul_n_lt_encode_length (I : BundledThreeLin) :
    2 * I.n + 1 < I.encode.length := by
  rw [BundledThreeLin.encode_length]; omega

theorem two_mul_n_add_m_lt_encode_length (I : BundledThreeLin) :
    2 * I.n + 2 * I.m + 3 < I.encode.length := by
  rw [BundledThreeLin.encode_length]; omega

theorem n_lt_encode_length (I : BundledThreeLin) : I.n < I.encode.length := by
  rw [BundledThreeLin.encode_length]; omega

theorem m_lt_encode_length (I : BundledThreeLin) : I.m < I.encode.length := by
  rw [BundledThreeLin.encode_length]; omega

/-- The incidence table's last bit, and hence every position a lookup can name, lies inside the
string: `varsBase I + 2 * (m * n) + 1 < |encode I|`. -/
theorem varsBase_lt_encode_length (I : BundledThreeLin) :
    I.varsBase + 2 * (I.m * I.n) + 1 < I.encode.length := by
  rw [BundledThreeLin.encode_length, BundledThreeLin.varsBase]; omega

theorem rhsBase_add_lt_encode_length (I : BundledThreeLin) {e : ℕ} (he : e < I.m) :
    I.rhsBase + e < I.encode.length := by
  rw [BundledThreeLin.encode_length_eq_rhsBase_add]; omega

end UniqueGames.DKKMS
