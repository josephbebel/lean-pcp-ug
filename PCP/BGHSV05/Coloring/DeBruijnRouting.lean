import PCP.BGHSV05.Coloring.DeBruijnGraph

/-!
# Bit fields and layer arithmetic for the de Bruijn routing (BGHSV §4, Lemma 4.7)

Lemma 4.7 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs Verifiable in Polylogarithmic
Time* (§4) embeds the CSP of Lemma 4.6 (`PCP.BGHSV05.CSPSatisfies`, in
`PCP.BGHSV05.Coloring.BoundedHalting`) into the Generalized deBruijn Graph Coloring problem
(`PCP.BGHSV05.GeneralizedDeBruijnGraphColoring`, in `PCP.BGHSV05.Coloring.DeBruijnGraph`). Much
of its content is *index bookkeeping*: a vertex of `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` is a layer number
together with a `(t+3)`-bit string, and the paper reads that bit string as a pair `(j, k)` of
tree- and cell-indices whose field widths depend on the layer.

This file collects the arithmetic that reading is built on, used by the construction itself in
`PCP.BGHSV05.Coloring.DeBruijnEmbedding`:

* `bitAt`/`bitField w lo len`, the value of the `len` bits of `w` at positions `lo, …, lo+len-1`,
  with the splitting/`div`/`mod`/flip lemmas that let one field of a vertex name be manipulated
  independently of the others;
* the translation between `bitField` and `natToDeBruijnBits` (the
  `Nat.testBit`-based numbering of the vertices of a layer), in both directions;
* the layer arithmetic of `𝒢_t`: `(t+3)²` layers, viewed as pairs `(i, i')` with `i, i' ≤ t+2`
  (`layerNum t i i' = i·(t+3) + i'`), and the fact that the flip index `deBruijnFlipIndex` of
  layer `(i,i')` is exactly `i'` — which is what makes the `t+3` steps from layer `(i,0)` to
  layer `(i+1,0)` able to realize an arbitrary XOR pattern, one bit position per step.

Nothing here is specific to the coloring construction; it is pure `Fin`/`Nat`/bit arithmetic.
-/

namespace PCP.BGHSV05
section

/-! ## Bit fields of a vertex name -/

/-- The bit of `w` at position `q` as a natural number (`0` for positions outside `Fin k`). -/
def bitAt {k : ℕ} (w : Fin k → Bool) (q : ℕ) : ℕ :=
  if h : q < k then (if w ⟨q, h⟩ then 1 else 0) else 0

lemma bitAt_le_one {k : ℕ} (w : Fin k → Bool) (q : ℕ) : bitAt w q ≤ 1 := by
  unfold bitAt
  split <;> [split; skip] <;> omega

lemma bitAt_of_lt {k : ℕ} (w : Fin k → Bool) {q : ℕ} (h : q < k) :
    bitAt w q = if w ⟨q, h⟩ then 1 else 0 := dite_eq_left h

lemma bitAt_eq_one_iff {k : ℕ} (w : Fin k → Bool) {q : ℕ} (h : q < k) :
    bitAt w q = 1 ↔ w ⟨q, h⟩ = true := by
  rw [bitAt_of_lt w h]
  cases hw : w ⟨q, h⟩ <;> simp

/-- `bitField w lo len` is the value of the `len` bits of `w` at positions `lo, …, lo+len-1`,
least-significant first: `∑_{r<len} w(lo+r)·2^r`. Positions outside `Fin k` contribute `0`. -/
def bitField {k : ℕ} (w : Fin k → Bool) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => bitField w lo len + 2 ^ len * bitAt w (lo + len)

@[simp] lemma bitField_zero {k : ℕ} (w : Fin k → Bool) (lo : ℕ) : bitField w lo 0 = 0 := rfl

lemma bitField_succ {k : ℕ} (w : Fin k → Bool) (lo len : ℕ) :
    bitField w lo (len + 1) = bitField w lo len + 2 ^ len * bitAt w (lo + len) := rfl

/-- A `len`-bit field is smaller than `2^len`. -/
lemma bitField_lt {k : ℕ} (w : Fin k → Bool) (lo len : ℕ) : bitField w lo len < 2 ^ len := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hb := bitAt_le_one w (lo + len)
    have : 2 ^ len * bitAt w (lo + len) ≤ 2 ^ len := by
      calc 2 ^ len * bitAt w (lo + len) ≤ 2 ^ len * 1 := by gcongr
        _ = 2 ^ len := by ring
    rw [bitField_succ, pow_succ]
    omega

/-- Two bit strings agreeing on the positions of a field have the same field value. -/
lemma bitField_congr {k : ℕ} {w w' : Fin k → Bool} {lo len : ℕ}
    (h : ∀ r, r < len → bitAt w (lo + r) = bitAt w' (lo + r)) :
    bitField w lo len = bitField w' lo len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [bitField_succ, bitField_succ, ih (fun r hr => h r (by omega)), h len (by omega)]

/-- **Splitting a field**: the low `a` bits and the high `b` bits of an `(a+b)`-bit field. -/
lemma bitField_split {k : ℕ} (w : Fin k → Bool) (lo a b : ℕ) :
    bitField w lo (a + b) = bitField w lo a + 2 ^ a * bitField w (lo + a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hidx : lo + a + b = lo + (a + b) := by omega
    rw [show a + (b + 1) = (a + b) + 1 from by omega, bitField_succ, ih, bitField_succ, hidx,
      pow_add]
    ring

lemma bitField_mod {k : ℕ} (w : Fin k → Bool) (lo a b : ℕ) :
    bitField w lo (a + b) % 2 ^ a = bitField w lo a := by
  rw [bitField_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitField_lt w lo a)]

lemma bitField_div {k : ℕ} (w : Fin k → Bool) (lo a b : ℕ) :
    bitField w lo (a + b) / 2 ^ a = bitField w (lo + a) b := by
  rw [bitField_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
    Nat.div_eq_of_lt (bitField_lt w lo a)]
  omega

/-- A one-bit field is the bit itself. -/
@[simp] lemma bitField_one {k : ℕ} (w : Fin k → Bool) (lo : ℕ) : bitField w lo 1 = bitAt w lo := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, bitField_succ]
  simp

/-- Flipping bit `q` leaves the bit at every other position `p` unchanged. -/
lemma bitAt_flipBit_of_ne {k : ℕ} (w : Fin k → Bool) (q : Fin k) (p : ℕ) (h : p ≠ (q : ℕ)) :
    bitAt (flipBit w q) p = bitAt w p := by
  unfold bitAt
  by_cases hp : p < k
  · rw [dite_eq_left hp, dite_eq_left hp]
    have hne : (⟨p, hp⟩ : Fin k) ≠ q := fun hc => h (congrArg Fin.val hc)
    rw [show flipBit w q ⟨p, hp⟩ = w ⟨p, hp⟩ from Function.update_of_ne hne _ _]
  · rw [dite_eq_right hp, dite_eq_right hp]

lemma bitAt_flipBit_self {k : ℕ} (w : Fin k → Bool) (q : Fin k) :
    bitAt (flipBit w q) (q : ℕ) = 1 - bitAt w (q : ℕ) := by
  unfold bitAt
  rw [dite_eq_left q.isLt, dite_eq_left q.isLt]
  have hq : (⟨(q : ℕ), q.isLt⟩ : Fin k) = q := Fin.ext rfl
  rw [hq, show flipBit w q q = !w q from Function.update_self _ _ _]
  cases hw : w q <;> simp

lemma bitField_flipBit_of_outside {k : ℕ} (w : Fin k → Bool) (q : Fin k) (lo len : ℕ)
    (h : (q : ℕ) < lo ∨ lo + len ≤ (q : ℕ)) :
    bitField (flipBit w q) lo len = bitField w lo len :=
  bitField_congr (fun r hr => bitAt_flipBit_of_ne w q (lo + r) (by omega))

/-! ## Bit fields versus `natToDeBruijnBits` -/

/-- Reading a field out of the `Nat.testBit`-numbering of a layer's vertices. -/
lemma bitField_natToDeBruijnBits (k n lo len : ℕ) (h : lo + len ≤ k) :
    bitField (natToDeBruijnBits k n) lo len = n / 2 ^ lo % 2 ^ len := by
  induction len with
  | zero => simp [Nat.mod_one]
  | succ len ih =>
    rw [bitField_succ, ih (by omega)]
    have hbit : bitAt (natToDeBruijnBits k n) (lo + len) =
        if n.testBit (lo + len) then 1 else 0 := by
      rw [bitAt_of_lt _ (show lo + len < k by omega)]
      rfl
    rw [hbit]
    set x := n / 2 ^ lo with hxdef
    have hx : x / 2 ^ len % 2 = if n.testBit (lo + len) then 1 else 0 := by
      rw [hxdef, Nat.div_div_eq_div_mul, ← pow_add, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (lo + len)) with h0 | h0 <;> simp [h0]
    have h1 : x % 2 ^ (len + 1) % 2 ^ len = x % 2 ^ len :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
    have h2 : x % 2 ^ (len + 1) / 2 ^ len = x / 2 ^ len % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have h3 := Nat.div_add_mod (x % 2 ^ (len + 1)) (2 ^ len)
    rw [h1, h2, hx] at h3
    rcases Bool.eq_false_or_eq_true (n.testBit (lo + len)) with hb | hb <;> simp [hb] <;>
      simp [hb] at h3 <;> omega

/-- The full `k`-bit field of `natToDeBruijnBits k n` recovers `n` (for `n < 2^k`). -/
lemma bitField_natToDeBruijnBits_full (k n : ℕ) (h : n < 2 ^ k) :
    bitField (natToDeBruijnBits k n) 0 k = n := by
  rw [bitField_natToDeBruijnBits k n 0 k (by omega)]
  simp [Nat.mod_eq_of_lt h]

/-- Every bit of a field value is the corresponding bit of the string. -/
lemma testBit_bitField {k : ℕ} (w : Fin k → Bool) (lo len r : ℕ) (hr : r < len) :
    (bitField w lo len).testBit r = decide (bitAt w (lo + r) = 1) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, len = r + (1 + rest) := ⟨len - r - 1, by omega⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, bitField_div w lo r (1 + rest)]
  have hm := bitField_mod w (lo + r) 1 rest
  rw [pow_one, bitField_one] at hm
  rw [hm]

/-- `natToDeBruijnBits` is a section of "read the full bit field": bit strings and the numbers
`< 2^k` name the same vertices. -/
lemma natToDeBruijnBits_bitField {k : ℕ} (w : Fin k → Bool) :
    natToDeBruijnBits k (bitField w 0 k) = w := by
  funext q
  show (bitField w 0 k).testBit q.val = w q
  rw [testBit_bitField w 0 k q.val q.isLt, bitAt_of_lt w (show 0 + q.val < k by simp)]
  have : (⟨0 + q.val, show 0 + q.val < k by simp⟩ : Fin k) = q := Fin.ext (by simp)
  rw [this]
  cases hw : w q <;> simp

/-! ## Layer arithmetic of `𝒢_t = 𝒟ℬ_{t+3,(t+3)²}` -/

/-- The layer number of the paper's layer `(i, i')`: `i·(t+3) + i'`. -/
def layerNum (t i i' : ℕ) : ℕ := i * (t + 3) + i'

lemma layerNum_lt {t i i' : ℕ} (hi : i < t + 3) (hi' : i' < t + 3) :
    layerNum t i i' < (t + 3) ^ 2 := by
  unfold layerNum
  have h1 : i * (t + 3) ≤ (t + 2) * (t + 3) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

lemma layerNum_div {t i i' : ℕ} (hi' : i' < t + 3) : layerNum t i i' / (t + 3) = i := by
  unfold layerNum
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (show 0 < t + 3 by omega),
    Nat.div_eq_of_lt hi']
  omega

lemma layerNum_mod {t i i' : ℕ} (hi' : i' < t + 3) : layerNum t i i' % (t + 3) = i' := by
  unfold layerNum
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hi'

lemma layerNum_succ {t i i' : ℕ} : layerNum t i i' + 1 = layerNum t i (i' + 1) := by
  unfold layerNum; omega

lemma layerNum_last_succ {t i : ℕ} : layerNum t i (t + 2) + 1 = layerNum t (i + 1) 0 := by
  unfold layerNum; ring

/-- The layer index of a vertex, as the pair `(i, i')` of Definition 4.3's layer numbering. -/
def layerPair (t : ℕ) (L : Fin ((t + 3) ^ 2)) : ℕ × ℕ := (L.val / (t + 3), L.val % (t + 3))

lemma layerPair_fst_lt {t : ℕ} (L : Fin ((t + 3) ^ 2)) : (layerPair t L).1 < t + 3 :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_le L.isLt (le_of_eq (pow_two (t + 3))))

lemma layerPair_snd_lt {t : ℕ} (L : Fin ((t + 3) ^ 2)) : (layerPair t L).2 < t + 3 :=
  Nat.mod_lt _ (by omega)

lemma one_lt_layerCount (t : ℕ) : 1 < (t + 3) ^ 2 :=
  calc (1 : ℕ) < 3 ^ 2 := by norm_num
    _ ≤ (t + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2

/-- The successor layer's number (with wrap-around at the last layer). -/
lemma layer_val_add_one {t : ℕ} (L : Fin ((t + 3) ^ 2)) :
    ((L + 1 : Fin ((t + 3) ^ 2)) : ℕ) = (L.val + 1) % (t + 3) ^ 2 := by
  have h1 : ((1 : Fin ((t + 3) ^ 2)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (one_lt_layerCount t)
  rw [Fin.val_add, h1]

lemma layer_val_add_one_of_lt {t : ℕ} (L : Fin ((t + 3) ^ 2)) (h : L.val + 1 < (t + 3) ^ 2) :
    ((L + 1 : Fin ((t + 3) ^ 2)) : ℕ) = L.val + 1 := by
  rw [layer_val_add_one, Nat.mod_eq_of_lt h]

/-! ## The two out-edges, unfolded -/

variable {t : ℕ}

/-- `Γ_{i,0}`: the straight edge keeps the vertex name and advances the layer. -/
lemma deBruijnSucc0_eq (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    deBruijnSucc0 v = (v.layer + 1, v.bits) := rfl

/-- `Γ_{i,1}`: the flipped edge flips bit `i'` of the vertex name (where the current layer is
`(i,i')`) and advances the layer. This is the fact that makes the `t+3` steps from layer `(i,0)`
to layer `(i+1,0)` able to realize an arbitrary XOR pattern, one bit position per step. -/
lemma deBruijnSucc1_eq (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    deBruijnSucc1 v =
      (v.layer + 1, flipBit v.bits ⟨v.layer.val % (t + 3), Nat.mod_lt _ (by omega)⟩) := rfl

end
end PCP.BGHSV05
