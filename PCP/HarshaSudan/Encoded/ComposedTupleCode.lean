import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# The `Encodable` code of a finite tuple

Mathlib's `Encodable` instance on `Fin n → α` encodes a tuple `x` as the list of tagged
coordinates `⟨i, x i⟩`, so its code is `indexedTupleCode 0 [encode (x 0), …]`, built from
`Nat.pair` (`encode_fin_pi_eq_indexedTupleCode`). This is not the code of the untagged list of
coordinates. When the coordinate codes are strictly increasing in a digit and lie in a suitable
range, comparing tuple codes is the same as comparing the tuples as base-`B` numerals with the
first coordinate least significant (`indexedTupleCode_lt_iff_ofDigits`).
-/

namespace PCP.HarshaSudan
section

/-- The code of a list of coordinate codes with indices tagged from `s`: `[]` has code `0`, and
`x :: xs` has code `pair (pair s x) (code (s + 1) xs) + 1`. -/
def indexedTupleCode : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x::xs => Nat.pair (Nat.pair s x) (indexedTupleCode (s+1) xs)+1

theorem encodeList_eq_foldr {α : Type*} [Encodable α] (xs : List α) :
    Encodable.encodeList xs = (xs.map Encodable.encode).foldr (fun u v => Nat.pair u v+1) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Encodable.encodeList, List.map_cons, List.foldr_cons]
    rw [ih]

theorem indexedTupleCode_ofFn {n : ℕ} (s : ℕ) (x : Fin n → ℕ) :
    indexedTupleCode s (List.ofFn x) =
      (List.ofFn (fun i : Fin n => Nat.pair (s+i.val) (x i))).foldr
        (fun u v => Nat.pair u v+1) 0 := by
  induction n generalizing s with
  | zero => simp [indexedTupleCode]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [indexedTupleCode, List.foldr_cons, Fin.val_zero, Nat.add_zero]
    rw [ih]
    congr 3
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega

theorem encode_fin_pi_eq_indexedTupleCode {n : ℕ} {α : Type*} [Encodable α]
    (x : Fin n → α) : Encodable.encode x =
      indexedTupleCode 0 (List.ofFn fun i => Encodable.encode (x i)) := by
  change Encodable.encodeList (List.Vector.ofFn
    (fun i : Fin n => (⟨i,x i⟩ : Sigma (fun _ : Fin n => α)))).toList = _
  rw [List.Vector.toList_ofFn, encodeList_eq_foldr, indexedTupleCode_ofFn, List.map_ofFn]
  simp only [Nat.zero_add]
  rfl

theorem indexedPair_lt_next_code (s m M : ℕ) (h : M ≤ Nat.pair 1 m) :
    Nat.pair s M < Nat.pair (Nat.pair (s+1) m) 0+1 := by
  let D := Nat.pair (s+1) m
  have hD : s < D := by
    have h := Nat.left_le_pair (s+1) m
    dsimp [D]
    omega
  have hMD : M ≤ D := h.trans
    ((show StrictMono (fun k => Nat.pair k m) from
      fun _ _ h => Nat.pair_lt_pair_left m h).monotone (by omega))
  have hp := (show StrictMono (Nat.pair s) from
    fun _ _ h => Nat.pair_lt_pair_right s h).monotone hMD
  have hpa : Nat.pair s D = D*D+s := by rw [Nat.pair, ite_eq_left hD]
  rw [hpa] at hp
  have hzero : Nat.pair D 0 = D*D+D := by simp [Nat.pair]
  change Nat.pair s M < Nat.pair D 0+1
  rw [hzero]
  omega

theorem indexedTupleCode_cons_lower (s m x : ℕ) (xs : List ℕ) (hm : m ≤ x) :
    Nat.pair (Nat.pair s m) 0+1 ≤ indexedTupleCode s (x::xs) := by
  have hin := (show StrictMono (Nat.pair s) from
    fun _ _ h => Nat.pair_lt_pair_right s h).monotone hm
  have hl := (show StrictMono (fun k => Nat.pair k 0) from
    fun _ _ h => Nat.pair_lt_pair_left 0 h).monotone hin
  have hr := (show StrictMono (Nat.pair (Nat.pair s x)) from
    fun _ _ h => Nat.pair_lt_pair_right _ h).monotone
      (Nat.zero_le (indexedTupleCode (s+1) xs))
  exact Nat.add_le_add_right (hl.trans hr) 1

theorem pair_lt_iff_right_then_left {a b u v : ℕ} (ha : a < u) (hb : b < v) :
    Nat.pair a u < Nat.pair b v ↔ u < v ∨ u = v ∧ a < b := by
  rw [Nat.pair, ite_eq_left ha, Nat.pair, ite_eq_left hb]
  constructor
  · intro h
    by_cases huv : u < v
    · exact Or.inl huv
    · have hge : v ≤ u := by omega
      have heq : u=v := by
        by_contra hne
        have hlt : v+1 ≤ u := by omega
        nlinarith
      exact Or.inr ⟨heq, by nlinarith⟩
  · rintro (huv | ⟨rfl, hab⟩)
    · have hh : u+1 ≤ v := by omega
      nlinarith
    · omega

theorem digit_lt_iff_tail_then_head {B a b u v : ℕ} (ha : a < B) (hb : b < B) :
    a+B*u < b+B*v ↔ u<v ∨ u=v ∧ a<b := by
  have hB : 0 < B := by omega
  constructor
  · intro h
    by_cases huv : u<v
    · exact Or.inl huv
    · have heq : u=v := by
        by_contra hne
        have hh : v+1 ≤ u := by omega
        have hm := Nat.mul_le_mul_left B hh
        nlinarith
      exact Or.inr ⟨heq, by nlinarith⟩
  · rintro (huv | ⟨rfl, hab⟩)
    · have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt huv)
      nlinarith
    · omega

/-- If the coordinate code `f` is strictly increasing on digits `Fin B` with values in `[m, M]`
and `M ≤ pair 1 m`, then for lists of equal length the order of `indexedTupleCode` is the order
of the base-`B` numerals `Nat.ofDigits B` (first digit least significant). -/
theorem indexedTupleCode_lt_iff_ofDigits {B : ℕ} (m M : ℕ)
    (hM : M ≤ Nat.pair 1 m) (f : Fin B → ℕ) (hf : StrictMono f)
    (hbound : ∀ x, m ≤ f x ∧ f x ≤ M)
    (n s : ℕ) (xs ys : List (Fin B)) (hxs : xs.length=n) (hys : ys.length=n) :
    indexedTupleCode s (xs.map f) < indexedTupleCode s (ys.map f) ↔
      Nat.ofDigits B (xs.map Fin.val) < Nat.ofDigits B (ys.map Fin.val) := by
  induction n generalizing s xs ys with
  | zero =>
    have hx : xs=[] := by simpa using hxs
    have hy : ys=[] := by simpa using hys
    simp [hx, hy, indexedTupleCode]
  | succ n ih =>
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      cases ys with
      | nil => simp at hys
      | cons y ys =>
        have hx : xs.length=n := by simpa using hxs
        have hy : ys.length=n := by simpa using hys
        cases n with
        | zero =>
          have hxn : xs=[] := by simpa using hx
          have hyn : ys=[] := by simpa using hy
          subst xs
          subst ys
          simp only [List.map_cons, List.map_nil, indexedTupleCode,
            Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero,
            Nat.add_lt_add_iff_right]
          have hm : StrictMono (fun z : Fin B => Nat.pair (Nat.pair s (f z)) 0) := by
            intro a b hab
            exact Nat.pair_lt_pair_left 0 (Nat.pair_lt_pair_right s (hf hab))
          exact hm.lt_iff_lt
        | succ n =>
          have ht := ih (s+1) xs ys hx hy
          have htr := ih (s+1) ys xs hy hx
          have heq : indexedTupleCode (s+1) (xs.map f) = indexedTupleCode (s+1) (ys.map f) ↔
              Nat.ofDigits B (xs.map Fin.val) = Nat.ofDigits B (ys.map Fin.val) := by omega
          have hhead (a : Fin B) (zs : List (Fin B)) (hz : zs.length=n+1) :
              Nat.pair s (f a) < indexedTupleCode (s+1) (zs.map f) := by
            cases zs with
            | nil => simp at hz
            | cons z zs =>
              have hp := (show StrictMono (Nat.pair s) from
                fun _ _ h => Nat.pair_lt_pair_right s h).monotone (hbound a).2
              exact (hp.trans_lt (indexedPair_lt_next_code s m M hM)).trans_le
                (indexedTupleCode_cons_lower (s+1) m (f z) (zs.map f) (hbound z).1)
          simp only [List.map_cons, indexedTupleCode, Nat.ofDigits_cons,
            Nat.add_lt_add_iff_right]
          rw [pair_lt_iff_right_then_left (hhead x xs hx) (hhead y ys hy), ht, heq]
          have hm : StrictMono (fun z : Fin B => Nat.pair s (f z)) := by
            intro a b hab
            exact Nat.pair_lt_pair_right s (hf hab)
          rw [hm.lt_iff_lt]
          exact (digit_lt_iff_tail_then_head x.isLt y.isLt).symm

end
end PCP.HarshaSudan

