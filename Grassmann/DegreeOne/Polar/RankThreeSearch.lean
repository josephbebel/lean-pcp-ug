import Grassmann.DegreeOne.Polar.RankThreeReconstruction

/-!
# Backtracking over selected plane values

Each row relation can be tested as soon as all its selected values have
been assigned. The search keeps both choices at a bit whenever their
available row tests pass.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine

def bitValue (n : ℕ) (j : Fin 35) : ℤ := if n.testBit j.1 then 1 else 0

def Admissible (n : ℕ) : Prop :=
  ∀ i : Fin 105, weightedSum (relation i) (bitValue n) = 0 ∨
    weightedSum (relation i) (bitValue n) = 1

/-- At step `d`, test rows that depend only on the first `d + 1`
selected values. -/
def rowSchedule : Array (List ℕ) := #[
  [], [], [], [], [36], [],
  [], [], [], [], [], [],
  [25], [3], [38], [55], [44, 2], [49],
  [54], [92, 66], [86, 85, 28], [72, 67], [23, 0], [10],
  [14], [19, 11], [101, 56, 43, 37], [95, 74, 59, 48], [97, 87, 35], [50, 32, 4],
  [84, 81, 42, 30, 9], [83, 82, 27, 26, 24, 17], [100, 96, 88, 76, 70, 63, 46, 33], [93, 89, 77, 57, 21, 13, 5], [104, 91, 78, 71, 53, 47, 39, 7]]

def rowsAt (d : ℕ) : List (Fin 105) :=
  (rowSchedule[d]?.getD []).map (Fin.ofNat 105)

set_option maxRecDepth 8192 in
lemma rowsAt_support_check : ∀ d : Fin 35,
    ((rowsAt d.1).all fun i => (relation i).all fun c => decide (c.1.1 ≤ d.1)) = true := by
  decide +kernel

lemma rowsAt_support {d : ℕ} (hd : d < 35) {i : Fin 105} (hi : i ∈ rowsAt d)
    {c : Fin 35 × ℤ} (hc : c ∈ relation i) : c.1.1 ≤ d := by
  have h := (List.all_eq_true.mp (rowsAt_support_check ⟨d, hd⟩)) i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

def passesRows (d n : ℕ) : Bool :=
  (rowsAt d).all fun i =>
    let v := weightedSum (relation i) (bitValue n)
    v == 0 || v == 1

lemma weightedSum_eq_on {R : Type*} [Ring R] (r : List (Fin 35 × ℤ))
    (v w : Fin 35 → R) (h : ∀ c ∈ r, v c.1 = w c.1) : weightedSum r v = weightedSum r w := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    rcases c with ⟨j, a⟩
    rw [weightedSum, weightedSum, h _ List.mem_cons_self, ih]
    exact fun c hc => h c (List.mem_cons_of_mem _ hc)

lemma passesRows_of_admissible {n d : ℕ} (h : Admissible n) (hd : d < 35) :
    passesRows d (n % 2 ^ (d + 1)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hv : weightedSum (relation i) (bitValue (n % 2 ^ (d + 1))) =
      weightedSum (relation i) (bitValue n) := by
    apply weightedSum_eq_on
    intro c hc
    have hj : c.1.1 < d + 1 := Nat.lt_succ_of_le (rowsAt_support hd hi hc)
    simp [bitValue, Nat.testBit_mod_two_pow, hj]
  change (weightedSum (relation i) (bitValue (n % 2 ^ (d + 1))) == 0 ||
    weightedSum (relation i) (bitValue (n % 2 ^ (d + 1))) == 1) = true
  rw [hv]
  rcases h i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Enumerate extensions of a partial assignment that pass the scheduled
tests. The arguments are the number of unset bits, the next bit index,
and the partial assignment. -/
def search : ℕ → ℕ → ℕ → List ℕ
  | 0, _, p => [p]
  | left + 1, d, p =>
    let q := p + 2 ^ d
    (if passesRows d p then search left (d + 1) p else []) ++
      (if passesRows d q then search left (d + 1) q else [])

lemma mod_next_bit (n d : ℕ) :
    n % 2 ^ (d + 1) = n % 2 ^ d ∨ n % 2 ^ (d + 1) = n % 2 ^ d + 2 ^ d := by
  let m := n % 2 ^ (d + 1)
  have hp : 0 < 2 ^ d := by positivity
  have hm : m < 2 ^ d * 2 := by
    rw [← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have hmod : m % 2 ^ d = n % 2 ^ d := Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (by omega))
  by_cases hs : m < 2 ^ d
  · left
    rwa [Nat.mod_eq_of_lt hs] at hmod
  · right
    have hsub : m - 2 ^ d < 2 ^ d := by omega
    rw [Nat.mod_eq_sub_mod (by omega : 2 ^ d ≤ m), Nat.mod_eq_of_lt hsub] at hmod
    change m = n % 2 ^ d + 2 ^ d
    omega

lemma mem_search_of_admissible {n : ℕ} (h : Admissible n) (left d : ℕ) (hd : d + left ≤ 35) :
    n % 2 ^ (d + left) ∈ search left d (n % 2 ^ d) := by
  induction left generalizing d with
  | zero => simp [search]
  | succ left ih =>
    have hp := passesRows_of_admissible h (show d < 35 by omega)
    have hmem := ih (d + 1) (by omega)
    have hsum : d + 1 + left = d + (left + 1) := by omega
    rw [hsum] at hmem
    rcases mod_next_bit n d with he | he
    · rw [he] at hp hmem
      simp only [search, hp, ite_true, List.mem_append]
      exact Or.inl hmem
    · rw [he] at hp hmem
      simp only [search, hp, ite_true, List.mem_append]
      exact Or.inr hmem

/-- Every admissible assignment with first selected value zero occurs in
the search that fixes that first value. -/
theorem mem_normalized_search {n : ℕ} (hn : n < 2 ^ 35) (h : Admissible n) (h0 : n % 2 = 0) :
    n ∈ search 34 1 0 := by
  have hm := mem_search_of_admissible h 34 1 (by decide)
  norm_num at hm
  rw [show n % 34359738368 = n from Nat.mod_eq_of_lt hn, h0] at hm
  exact hm

/-- Encode the selected Boolean values with the first value in the
least significant bit. -/
def encodeSelected (b : Fin 35 → Bool) : ℕ :=
  (BitVec.ofBoolListLE ((List.finRange 35).map b)).toNat

lemma encodeSelected_lt (b : Fin 35 → Bool) : encodeSelected b < 2 ^ 35 := by
  have h := (BitVec.ofBoolListLE ((List.finRange 35).map b)).isLt
  simpa only [encodeSelected, List.length_map, List.length_finRange] using h

lemma encodeSelected_testBit (b : Fin 35 → Bool) (j : Fin 35) :
    (encodeSelected b).testBit j.1 = b j := by
  change (BitVec.ofBoolListLE ((List.finRange 35).map b)).getLsbD j.1 = b j
  rw [BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD (h := by simp) false]
  rw [List.getElem_map, List.getElem_finRange]
  exact congrArg b (Fin.ext rfl)

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

open scoped Classical

/-- A normalized Boolean degree-one function has a selected code that
occurs in the backtracking search. -/
theorem exists_code_mem_search_of_degreeOne (e : V ≃ₗ[ZMod 2] Coordinates)
    (he : ∀ x, Q x = quadratic (e x)) (f : IsotropicSpace Q 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f)
    (h0 : f (planeAt e he (selectedIndex 0)) = 0) :
    ∃ n ∈ search 34 1 0, ∀ j, f (planeAt e he (selectedIndex j)) = (bitValue n j : ℝ) := by
  let b (j : Fin 35) : Bool := decide (f (planeAt e he (selectedIndex j)) = 1)
  let n := encodeSelected b
  have hvals (j : Fin 35) : f (planeAt e he (selectedIndex j)) = (bitValue n j : ℝ) := by
    rcases hf.1 (planeAt e he (selectedIndex j)) with h | h <;>
      simp [bitValue, n, encodeSelected_testBit, b, h]
  have hfit : Admissible n := by
    intro i
    have h := reconstruct_degreeOne e he f hf i
    simp only [hvals, ← weightedSum_intCast] at h
    rcases hf.1 (planeAt e he i) with hi | hi
    · left
      rw [hi] at h
      exact_mod_cast h.symm
    · right
      rw [hi] at h
      exact_mod_cast h.symm
  have hbit : n.testBit 0 = false := by
    change (encodeSelected b).testBit (0 : Fin 35).1 = false
    rw [encodeSelected_testBit]
    simp [b, h0]
  have hmod : n % 2 = 0 := by
    have hne : n % 2 ≠ 1 := fun h => Bool.noConfusion (hbit.symm.trans
      (Nat.mod_two_eq_one_iff_testBit_zero.mp h))
    have hlt := Nat.mod_lt n (by decide : 0 < 2)
    omega
  exact ⟨n, mem_normalized_search (encodeSelected_lt b) hfit hmod, hvals⟩

end Grassmann.DegreeOne.Polar.RankThree
