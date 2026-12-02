import Slice.CondCard

import Boolean.Cube.Character

/-!
# Choosing one coordinate from each of `d` disjoint pairs

For `2d ≤ n`, the pairs `{2t, 2t+1}` (`pairLeft t`, `pairRight t`) for `t < d`, the sets
`chooseSet b` and `avoidSet b` of coordinates chosen and avoided by a pattern `b : Fin d → Bool`,
and the predicate `goodPairs` on slice sets that contain exactly one element of each pair. These
are used to compute the moments `E[∏_t (x_{2t} - x_{2t+1})²]` on the slice and on the cube.
-/

open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r d : ℕ} [DecidableEq (Fin n)]

section PairChoice

open scoped BigOperators

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-- The left coordinate `2t` of the `t`-th pair, as a natural number. -/
def pairLeftNat (t : Fin d) : ℕ := 2 * t.1
/-- The right coordinate `2t + 1` of the `t`-th pair, as a natural number. -/
def pairRightNat (t : Fin d) : ℕ := 2 * t.1 + 1

omit [DecidableEq (Fin n)] in
lemma pairLeftNat_lt (hd : 2 * d ≤ n) (t : Fin d) : pairLeftNat (d := d) t < n := by
  have ht : t.1 < d := t.2
  have : 2 * t.1 < 2 * d := Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 2)
  exact lt_of_lt_of_le this hd

omit [DecidableEq (Fin n)] in
lemma pairRightNat_lt (hd : 2 * d ≤ n) (t : Fin d) : pairRightNat (d := d) t < n := by
  have ht : t.1 < d := t.2
  have : 2 * t.1 + 1 < 2 * d := by
    -- `2*t+1 ≤ 2*(d-1)+1 = 2*d-1 < 2*d`.
    have ht' : t.1 ≤ d - 1 := Nat.le_pred_of_lt ht
    have hle : 2 * t.1 + 1 ≤ 2 * (d - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht') 1
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by
      intro hd0; subst hd0; exact Nat.not_lt_zero _ ht)
    have : 2 * (d - 1) + 1 < 2 * d := by omega
    exact lt_of_le_of_lt hle this
  exact lt_of_lt_of_le this hd

/-- Left coordinate in the `t`-th pair. -/
def pairLeft (hd : 2 * d ≤ n) (t : Fin d) : Fin n :=
  ⟨pairLeftNat (d := d) t, pairLeftNat_lt (n := n) (d := d) hd t⟩

/-- Right coordinate in the `t`-th pair. -/
def pairRight (hd : 2 * d ≤ n) (t : Fin d) : Fin n :=
  ⟨pairRightNat (d := d) t, pairRightNat_lt (n := n) (d := d) hd t⟩

omit [DecidableEq (Fin n)] in
lemma pairLeft_val (hd : 2 * d ≤ n) (t : Fin d) :
    (pairLeft (n := n) (d := d) hd t).1 = 2 * t.1 := rfl

omit [DecidableEq (Fin n)] in
lemma pairRight_val (hd : 2 * d ≤ n) (t : Fin d) :
    (pairRight (n := n) (d := d) hd t).1 = 2 * t.1 + 1 := rfl

omit [DecidableEq (Fin n)] in
lemma pairLeft_ne_pairRight (hd : 2 * d ≤ n) (t : Fin d) :
    pairLeft (n := n) (d := d) hd t ≠ pairRight (n := n) (d := d) hd t := by
  intro h
  have : 2 * t.1 = 2 * t.1 + 1 := by simpa [pairLeft_val, pairRight_val] using congrArg Fin.val h
  omega

omit [DecidableEq (Fin n)] in
lemma pairChoice_injective (hd : 2 * d ≤ n) (b : Fin d → Bool) :
    Function.Injective (fun t : Fin d => if b t then pairLeft (n := n) (d := d) hd t else pairRight hd t) := by
  intro t1 t2 h
  have hvalNat :
      (if b t1 = true then pairLeft (n := n) (d := d) hd t1 else pairRight hd t1).1 =
        (if b t2 = true then pairLeft (n := n) (d := d) hd t2 else pairRight hd t2).1 :=
    congrArg Fin.val h
  have hval :
      (if b t1 = true then (pairLeft (n := n) (d := d) hd t1).1 else (pairRight hd t1).1)
        =
      (if b t2 = true then (pairLeft (n := n) (d := d) hd t2).1 else (pairRight hd t2).1) := by
    by_cases hb1 : b t1 = true <;> by_cases hb2 : b t2 = true <;> simpa [hb1, hb2] using hvalNat
  -- Taking `Nat.div2` kills the parity and recovers `t.1`.
  have ht1 :
      Nat.div2 (if b t1 then 2 * t1.1 else 2 * t1.1 + 1) = t1.1 := by
    by_cases hb : b t1
    · simp [hb, Nat.div2_bit0]
    · simp [hb]
  have ht2 :
      Nat.div2 (if b t2 then 2 * t2.1 else 2 * t2.1 + 1) = t2.1 := by
    by_cases hb : b t2
    · simp [hb, Nat.div2_bit0]
    · simp [hb]
  have : t1.1 = t2.1 := by
    -- rewrite `hval` into the `2*t` / `2*t+1` form
    have hval' :
        (if b t1 then 2 * t1.1 else 2 * t1.1 + 1) =
          (if b t2 then 2 * t2.1 else 2 * t2.1 + 1) := by
      -- `pairLeft_val`/`pairRight_val` unpack the `Fin.val`.
      -- `if b t = true then ...` is definitionally `if b t then ...` for booleans.
      simpa [pairLeft_val, pairRight_val] using hval
    -- apply `div2` to both sides
    have := congrArg Nat.div2 hval'
    simpa [ht1, ht2] using this
  exact Fin.ext this

omit [DecidableEq (Fin n)] in
lemma pairChoice_complement_injective (hd : 2 * d ≤ n) (b : Fin d → Bool) :
    Function.Injective (fun t : Fin d => if b t then pairRight (n := n) (d := d) hd t else pairLeft hd t) := by
  intro t1 t2 h
  -- same proof, just swap the branches
  have hvalNat :
      (if b t1 = true then pairRight (n := n) (d := d) hd t1 else pairLeft hd t1).1 =
        (if b t2 = true then pairRight (n := n) (d := d) hd t2 else pairLeft hd t2).1 :=
    congrArg Fin.val h
  have hval :
      (if b t1 = true then (pairRight (n := n) (d := d) hd t1).1 else (pairLeft hd t1).1)
        =
      (if b t2 = true then (pairRight (n := n) (d := d) hd t2).1 else (pairLeft hd t2).1) := by
    by_cases hb1 : b t1 = true <;> by_cases hb2 : b t2 = true <;> simpa [hb1, hb2] using hvalNat
  have ht1 :
      Nat.div2 (if b t1 then 2 * t1.1 + 1 else 2 * t1.1) = t1.1 := by
    by_cases hb : b t1
    · simp [hb]
    · simp [hb, Nat.div2_bit0]
  have ht2 :
      Nat.div2 (if b t2 then 2 * t2.1 + 1 else 2 * t2.1) = t2.1 := by
    by_cases hb : b t2
    · simp [hb]
    · simp [hb, Nat.div2_bit0]
  have : t1.1 = t2.1 := by
    have hval' :
        (if b t1 then 2 * t1.1 + 1 else 2 * t1.1) =
          (if b t2 then 2 * t2.1 + 1 else 2 * t2.1) := by
      simpa [pairLeft_val, pairRight_val] using hval
    have := congrArg Nat.div2 hval'
    simpa [ht1, ht2] using this
  exact Fin.ext this

/-- The coordinates chosen by `b`: from the `t`-th pair, the left coordinate if `b t` and the right
one otherwise. -/
def chooseSet (hd : 2 * d ≤ n) (b : Fin d → Bool) : Finset (Fin n) :=
  Finset.univ.image (fun t : Fin d => if b t then pairLeft (n := n) (d := d) hd t else pairRight hd t)

/-- The coordinates avoided by `b`: from each pair, the coordinate not in `chooseSet hd b`. -/
def avoidSet (hd : 2 * d ≤ n) (b : Fin d → Bool) : Finset (Fin n) :=
  Finset.univ.image (fun t : Fin d => if b t then pairRight (n := n) (d := d) hd t else pairLeft hd t)

lemma chooseSet_card (hd : 2 * d ≤ n) (b : Fin d → Bool) :
    (chooseSet (n := n) (d := d) hd b).card = d := by
  classical
  -- `chooseSet` is the image of `Fin d` under an injective map, hence has card `d`.
  have hinj := pairChoice_injective (n := n) (d := d) hd b
  simpa [chooseSet] using
    (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin d)))
      (f := fun t : Fin d => if b t then pairLeft (n := n) (d := d) hd t else pairRight hd t) hinj)

lemma avoidSet_card (hd : 2 * d ≤ n) (b : Fin d → Bool) :
    (avoidSet (n := n) (d := d) hd b).card = d := by
  classical
  have hinj := pairChoice_complement_injective (n := n) (d := d) hd b
  simpa [avoidSet] using
    (Finset.card_image_of_injective (s := (Finset.univ : Finset (Fin d)))
      (f := fun t : Fin d => if b t then pairRight (n := n) (d := d) hd t else pairLeft hd t) hinj)

lemma chooseSet_disjoint_avoidSet (hd : 2 * d ≤ n) (b : Fin d → Bool) :
    Disjoint (chooseSet (n := n) (d := d) hd b) (avoidSet (n := n) (d := d) hd b) := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro x hxC hxA
  rcases Finset.mem_image.mp hxC with ⟨t1, ht1, rfl⟩
  rcases Finset.mem_image.mp hxA with ⟨t2, ht2, hEq⟩
  have hvalNat := congrArg Fin.val hEq.symm
  have hdiv :
      Nat.div2 (if b t1 then 2 * t1.1 else 2 * t1.1 + 1) =
        Nat.div2 (if b t2 then 2 * t2.1 + 1 else 2 * t2.1) := by
    have hval' :
        (if b t1 then 2 * t1.1 else 2 * t1.1 + 1) =
          (if b t2 then 2 * t2.1 + 1 else 2 * t2.1) := by
      by_cases hb1 : b t1 = true <;> by_cases hb2 : b t2 = true <;>
        simpa [hb1, hb2, pairLeft_val, pairRight_val] using hvalNat
    exact congrArg Nat.div2 hval'
  have ht : t1.1 = t2.1 := by
    -- simplify both div2 expressions
    have ht1 : Nat.div2 (if b t1 then 2 * t1.1 else 2 * t1.1 + 1) = t1.1 := by
      by_cases hb : b t1 <;> simp [hb, Nat.div2_bit0]
    have ht2 : Nat.div2 (if b t2 then 2 * t2.1 + 1 else 2 * t2.1) = t2.1 := by
      by_cases hb : b t2 <;> simp [hb, Nat.div2_bit0]
    simpa [ht1, ht2] using hdiv
  have : t1 = t2 := Fin.ext ht
  subst this
  -- now `hEq` is within the same pair, contradiction
  by_cases hb : b t1 = true
  · have hEq' : pairRight (n := n) (d := d) hd t1 = pairLeft (n := n) (d := d) hd t1 := by
      simpa [chooseSet, avoidSet, hb] using hEq
    have : pairLeft (n := n) (d := d) hd t1 = pairRight (n := n) (d := d) hd t1 := by
      simpa using hEq'.symm
    exact (pairLeft_ne_pairRight (n := n) (d := d) hd t1) this
  · have hb' : b t1 = false := by
      cases hbt : b t1 <;> simp [hbt] at hb; simp
    have hEq' : pairLeft (n := n) (d := d) hd t1 = pairRight (n := n) (d := d) hd t1 := by
      simpa [chooseSet, avoidSet, hb'] using hEq
    exact (pairLeft_ne_pairRight (n := n) (d := d) hd t1) hEq'

/-- Slice sets which pick exactly one element from each of the first `d` disjoint pairs. -/
def goodPairs (hd : 2 * d ≤ n) (S : Slice n r) : Prop :=
  ∀ t : Fin d, Xor (pairLeft (n := n) (d := d) hd t ∈ (S : Finset (Fin n)))
    (pairRight hd t ∈ (S : Finset (Fin n)))

noncomputable instance (hd : 2 * d ≤ n) : DecidablePred (goodPairs (n := n) (r := r) (d := d) hd) := by
  classical
  infer_instance

end PairChoice

end Slice
