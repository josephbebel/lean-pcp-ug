import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Integer vertical slices for counting affine regions in a strong-expander rank. -/

namespace PCP.BGHSV05

open scoped Classical BigOperators

/-- The coefficients and right-hand side of an integer inequality in two coordinates. -/
abbrev AffineInequality := ℤ × ℤ × ℤ

def affineInequalityHolds (r : AffineInequality) (x y : ℤ) : Prop :=
  r.1 * x + r.2.1 * y ≤ r.2.2

def restrictAffineSlice (x : ℤ) (bounds : ℤ × ℤ) (r : AffineInequality) : ℤ × ℤ :=
  let rhs := r.2.2 - r.1 * x
  if 0 < r.2.1 then (bounds.1, min bounds.2 (rhs / r.2.1))
  else if r.2.1 < 0 then (max bounds.1 (-(rhs / -r.2.1)), bounds.2)
  else if 0 ≤ rhs then bounds else (1, 0)

theorem restrictAffineSlice_spec (x y : ℤ) (bounds : ℤ × ℤ) (r : AffineInequality) :
    (restrictAffineSlice x bounds r).1 ≤ y ∧ y ≤ (restrictAffineSlice x bounds r).2 ↔
      bounds.1 ≤ y ∧ y ≤ bounds.2 ∧ affineInequalityHolds r x y := by
  unfold restrictAffineSlice affineInequalityHolds
  by_cases hp : 0 < r.2.1
  · simp only [hp, ↓reduceIte, le_min_iff, Int.le_ediv_iff_mul_le hp]
    rw [mul_comm y r.2.1]
    omega
  · by_cases hn : r.2.1 < 0
    · simp only [hp, hn, ↓reduceIte, max_le_iff]
      have h : -( (r.2.2 - r.1 * x) / -r.2.1) ≤ y ↔
          r.2.1 * y ≤ r.2.2 - r.1 * x := by
        rw [neg_le, Int.le_ediv_iff_mul_le (by omega), neg_mul_neg, mul_comm]
      rw [h]
      omega
    · have hz : r.2.1 = 0 := by omega
      simp only [hz, lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      split_ifs <;> omega

def affineSlice (rows : List AffineInequality) (x : ℤ) (bounds : ℤ × ℤ) : ℤ × ℤ :=
  rows.foldl (restrictAffineSlice x) bounds

theorem affineSlice_spec (rows : List AffineInequality) (x y : ℤ) (bounds : ℤ × ℤ) :
    (affineSlice rows x bounds).1 ≤ y ∧ y ≤ (affineSlice rows x bounds).2 ↔
      bounds.1 ≤ y ∧ y ≤ bounds.2 ∧ ∀ r ∈ rows, affineInequalityHolds r x y := by
  induction rows generalizing bounds with
  | nil => simp [affineSlice]
  | cons r rs ih =>
    change ((affineSlice rs x (restrictAffineSlice x bounds r)).1 ≤ y ∧
      y ≤ (affineSlice rs x (restrictAffineSlice x bounds r)).2) ↔ _
    rw [ih]
    simp only [← and_assoc, restrictAffineSlice_spec, List.forall_mem_cons]

/-- The active integer ordinates form a single interval, including the empty case. -/
theorem card_affineSlice (rows : List AffineInequality) (x : ℤ) (bounds : ℤ × ℤ) :
    let b := affineSlice rows x bounds
    (Finset.Icc bounds.1 bounds.2 |>.filter
      (fun y => ∀ r ∈ rows, affineInequalityHolds r x y)).card = (b.2 + 1 - b.1).toNat := by
  classical
  dsimp only
  rw [← Int.card_Icc]
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, Finset.mem_Icc, affineSlice_spec, and_assoc]

/-- The point count of a rectangle intersected with affine half-planes is the sum of
the integer lengths of its vertical slices. -/
theorem card_affineRectangle (rows : List AffineInequality) (lo hi : ℤ × ℤ) :
    ((Finset.Icc lo.1 hi.1).product (Finset.Icc lo.2 hi.2) |>.filter
      (fun p => ∀ r ∈ rows, affineInequalityHolds r p.1 p.2)).card =
      ∑ x ∈ Finset.Icc lo.1 hi.1,
        let b := affineSlice rows x (lo.2, hi.2)
        (b.2 + 1 - b.1).toNat := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := Finset.Icc lo.1 hi.1) (by intro p hp; exact (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← card_affineSlice rows x (lo.2, hi.2)]
  symm
  apply Finset.card_bij (fun y _ => (x, y))
  · intro y hy
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, (Finset.mem_filter.mp hy).1⟩,
        (Finset.mem_filter.mp hy).2⟩, rfl⟩
  · intro y _ z _ h
    exact congrArg Prod.snd h
  · rintro ⟨u, y⟩ hp
    obtain ⟨h, rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxy, hrows⟩ := Finset.mem_filter.mp h
    exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hxy).2, hrows⟩, rfl⟩

/-- On an abscissa residue class whose stride is divisible by the vertical slope,
the floor bound is an affine function of the residue-class index. -/
theorem affineSliceBound_onResidue (a b c r k t : ℤ) (hb : b ≠ 0) :
    (c - a * (r + b * k * t)) / b = (c - a * r) / b - a * k * t := by
  have h : c - a * (r + b * k * t) = c - a * r - (a * k * t) * b := by ring
  rw [h, Int.sub_mul_ediv_right _ _ hb]

theorem two_mul_sum_affineRange (a b : ℤ) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (a * (i : ℤ) + b)) =
      (n : ℤ) * (a * ((n : ℤ) - 1) + 2 * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Once the active lower and upper affine bounds are selected on an integer interval,
the total number of ordinates is computed by an arithmetic progression. -/
theorem two_mul_sum_affineInterval (a b lo hi : ℤ) :
    2 * (∑ x ∈ Finset.Icc lo hi, (a * x + b)) =
      ((hi + 1 - lo).toNat : ℤ) * (a * (lo + hi) + 2 * b) := by
  by_cases h : lo ≤ hi
  · let n := (hi + 1 - lo).toNat
    have hn : (n : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    change 2 * (∑ i ∈ Finset.range n, (a * (lo + (i : ℤ)) + b)) =
      (n : ℤ) * (a * (lo + hi) + 2 * b)
    rw [show (∑ i ∈ Finset.range n, (a * (lo + (i : ℤ)) + b)) =
      ∑ i ∈ Finset.range n, (a * (i : ℤ) + (a * lo + b)) from
      Finset.sum_congr rfl (fun i _ => by ring)]
    rw [two_mul_sum_affineRange, hn]
    ring
  · have hzero : (hi + 1 - lo).toNat = 0 := by omega
    rw [Int.Icc_eq_finset_map, hzero]
    simp

/-- Select the first index attaining the upper envelope. Negating the entries gives
the corresponding selector for a lower envelope. -/
theorem existsUnique_firstAffineMaximum {n : ℕ} (values : Fin (n + 1) → ℤ) :
    ∃! i, (∀ j, values j ≤ values i) ∧ (∀ j, j < i → values j < values i) := by
  obtain ⟨maximizer, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ values ⟨0, Finset.mem_univ _⟩
  let indices := Finset.univ.filter fun j => values j = values maximizer
  have hnonempty : indices.Nonempty := ⟨maximizer, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let i := indices.min' hnonempty
  have hi : values i = values maximizer :=
    (Finset.mem_filter.mp (Finset.min'_mem indices hnonempty)).2
  have hl : ∀ j, values j ≤ values i := fun j => hi ▸ hmax j (Finset.mem_univ _)
  have hfirst : ∀ j, j < i → values j < values i := by
    intro j hj
    apply lt_of_le_of_ne (hl j)
    intro he
    have hm : j ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hi⟩
    exact (not_le_of_gt hj) (indices.min'_le j hm)
  refine ⟨i, ⟨hl, hfirst⟩, ?_⟩
  intro j hj
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim ((not_lt_of_ge (hl j)) (hj.2 i hij))
  · exact hij.symm
  · exact False.elim ((not_lt_of_ge (hj.1 i)) (hfirst j hji))

abbrev AffineLine := ℤ × ℤ

def affineLineEval (l : AffineLine) (x : ℤ) : ℤ := l.1 * x + l.2

/-- A selected affine upper envelope is characterized by one inequality per line.
The earlier lines use strict comparison to make the selected intervals disjoint. -/
def affineMaximumRow (l chosen : AffineLine) (earlier : Bool) : AffineInequality :=
  (0, l.1 - chosen.1, chosen.2 - l.2 - if earlier then 1 else 0)

theorem affineMaximumRow_spec (l chosen : AffineLine) (earlier : Bool) (x : ℤ) :
    affineInequalityHolds (affineMaximumRow l chosen earlier) 0 x ↔
      if earlier then affineLineEval l x < affineLineEval chosen x
      else affineLineEval l x ≤ affineLineEval chosen x := by
  cases earlier <;> simp [affineInequalityHolds, affineMaximumRow, affineLineEval, sub_mul] <;> omega

def affineEnvelopeRows {n k : ℕ} (lower : Fin (n + 1) → AffineLine)
    (upper : Fin (k + 1) → AffineLine) (i : Fin (n + 1)) (j : Fin (k + 1)) :
    List AffineInequality :=
  let neg := fun l : AffineLine => (-l.1, -l.2)
  (List.ofFn fun a => affineMaximumRow (lower a) (lower i) (decide (a < i))) ++
    (List.ofFn fun b => affineMaximumRow (neg (upper b)) (neg (upper j)) (decide (b < j))) ++
    [affineMaximumRow (lower i) (upper j) false]

/-- Each pair of active affine bounds defines one interval of feasible indices.
The interval is intersected with any additional one-dimensional inequalities. -/
theorem affineEnvelopeInterval_spec {n k : ℕ} (lower : Fin (n + 1) → AffineLine)
    (upper : Fin (k + 1) → AffineLine) (i : Fin (n + 1)) (j : Fin (k + 1))
    (rows : List AffineInequality) (bounds : ℤ × ℤ) (x : ℤ) :
    let b := affineSlice (affineEnvelopeRows lower upper i j ++ rows) 0 bounds
    b.1 ≤ x ∧ x ≤ b.2 ↔ bounds.1 ≤ x ∧ x ≤ bounds.2 ∧
      (∀ a, affineLineEval (lower a) x ≤ affineLineEval (lower i) x) ∧
      (∀ a, a < i → affineLineEval (lower a) x < affineLineEval (lower i) x) ∧
      (∀ b, affineLineEval (upper j) x ≤ affineLineEval (upper b) x) ∧
      (∀ b, b < j → affineLineEval (upper j) x < affineLineEval (upper b) x) ∧
      affineLineEval (lower i) x ≤ affineLineEval (upper j) x ∧
      ∀ r ∈ rows, affineInequalityHolds r 0 x := by
  dsimp only
  rw [affineSlice_spec]
  have hlist {p : ℕ} (f : Fin (p + 1) → AffineLine) (j : Fin (p + 1)) (z : ℤ) :
      (∀ a, affineInequalityHolds (affineMaximumRow (f a) (f j) (decide (a < j))) 0 z) ↔
        (∀ a, affineLineEval (f a) z ≤ affineLineEval (f j) z) ∧
        (∀ a, a < j → affineLineEval (f a) z < affineLineEval (f j) z) := by
    simp only [affineMaximumRow_spec]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · by_cases ha : a < j
        · have ht : affineLineEval (f a) z < affineLineEval (f j) z := by
            simpa [ha] using h a
          exact ht.le
        · simpa [ha] using h a
      · simpa [ha] using h a
    · rintro ⟨hl, hs⟩ a
      by_cases ha : a < j
      · simpa [ha] using hs a ha
      · simpa [ha] using hl a
  have hneg (l : AffineLine) : affineLineEval (-l.1, -l.2) x = -affineLineEval l x := by
    unfold affineLineEval
    ring
  have hfn {p : ℕ} (f : Fin p → AffineInequality) :
      (∀ r ∈ List.ofFn f, affineInequalityHolds r 0 x) ↔
        ∀ a, affineInequalityHolds (f a) 0 x := by
    constructor
    · intro h a
      exact h (f a) (List.mem_ofFn.mpr ⟨a, rfl⟩)
    · intro h r hr
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
      exact h a
  simp only [affineEnvelopeRows, List.forall_mem_append, hfn,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    hlist, hneg, neg_le_neg_iff, neg_lt_neg_iff]
  simp only [affineMaximumRow_spec, Bool.false_eq_true, ↓reduceIte]
  tauto

def affineEnvelopePairCount {n k : ℕ} (lower : Fin (n + 1) → AffineLine)
    (upper : Fin (k + 1) → AffineLine) (i : Fin (n + 1)) (j : Fin (k + 1))
    (rows : List AffineInequality) (bounds : ℤ × ℤ) : ℤ :=
  let b := affineSlice (affineEnvelopeRows lower upper i j ++ rows) 0 bounds
  let a := (upper j).1 - (lower i).1
  let c := (upper j).2 - (lower i).2 + 1
  ((b.2 + 1 - b.1).toNat : ℤ) * (a * (b.1 + b.2) + 2 * c)

/-- The compact formula counts twice the points for one active pair. Doubling keeps
the expression integral until all disjoint regions have been added together. -/
theorem affineEnvelopePairCount_eq {n k : ℕ} (lower : Fin (n + 1) → AffineLine)
    (upper : Fin (k + 1) → AffineLine) (i : Fin (n + 1)) (j : Fin (k + 1))
    (rows : List AffineInequality) (bounds : ℤ × ℤ) :
    affineEnvelopePairCount lower upper i j rows bounds =
      2 * (∑ x ∈ Finset.Icc bounds.1 bounds.2,
        if ∀ r ∈ affineEnvelopeRows lower upper i j ++ rows, affineInequalityHolds r 0 x
        then affineLineEval (upper j) x - affineLineEval (lower i) x + 1 else 0) := by
  let b := affineSlice (affineEnvelopeRows lower upper i j ++ rows) 0 bounds
  let a := (upper j).1 - (lower i).1
  let c := (upper j).2 - (lower i).2 + 1
  have hrows :
      (Finset.Icc bounds.1 bounds.2).filter
        (fun x => ∀ r ∈ affineEnvelopeRows lower upper i j ++ rows, affineInequalityHolds r 0 x) =
        Finset.Icc b.1 b.2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, b, affineSlice_spec, and_assoc]
  change ((b.2 + 1 - b.1).toNat : ℤ) * (a * (b.1 + b.2) + 2 * c) = _
  rw [← Finset.sum_filter, hrows, ← two_mul_sum_affineInterval]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold a c affineLineEval
  ring

/-- Exact point count in a residue class with a fixed finite collection of affine
lower and upper bounds. The expression on the left sums over bounds only. -/
theorem sum_affineEnvelopePairCount_eq {n k : ℕ} (lower : Fin (n + 1) → AffineLine)
    (upper : Fin (k + 1) → AffineLine) (rows : List AffineInequality) (bounds : ℤ × ℤ) :
    (∑ i, ∑ j, affineEnvelopePairCount lower upper i j rows bounds) =
      2 * (∑ x ∈ Finset.Icc bounds.1 bounds.2,
        let i := Classical.choose (existsUnique_firstAffineMaximum (fun i =>
          affineLineEval (lower i) x))
        let j := Classical.choose (existsUnique_firstAffineMaximum (fun j =>
          -affineLineEval (upper j) x))
        if ∀ r ∈ rows, affineInequalityHolds r 0 x then
          ((affineLineEval (upper j) x - affineLineEval (lower i) x + 1).toNat : ℤ) else 0) := by
  classical
  simp only [affineEnvelopePairCount_eq, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1)))) (t := (Finset.Icc bounds.1 bounds.2))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_Icc] at hx
  let i₀ := Classical.choose (existsUnique_firstAffineMaximum (fun i => affineLineEval (lower i) x))
  let j₀ := Classical.choose (existsUnique_firstAffineMaximum (fun j => -affineLineEval (upper j) x))
  have hi := Classical.choose_spec
    (existsUnique_firstAffineMaximum (fun i => affineLineEval (lower i) x))
  have hj := Classical.choose_spec
    (existsUnique_firstAffineMaximum (fun j => -affineLineEval (upper j) x))
  let good := affineLineEval (lower i₀) x ≤ affineLineEval (upper j₀) x ∧
    ∀ r ∈ rows, affineInequalityHolds r 0 x
  have hsel i j :
      (∀ r ∈ affineEnvelopeRows lower upper i j ++ rows, affineInequalityHolds r 0 x) ↔
        i = i₀ ∧ j = j₀ ∧ good := by
    have hs := (affineSlice_spec (affineEnvelopeRows lower upper i j ++ rows) 0 x bounds).symm.trans
      (affineEnvelopeInterval_spec lower upper i j rows bounds x)
    simp only [hx.1, hx.2, true_and] at hs
    rw [hs]
    constructor
    · rintro ⟨hil, his, hjl, hjs, hfit, hr⟩
      have e₁ : i = i₀ := hi.2 i ⟨hil, his⟩
      have e₂ : j = j₀ := hj.2 j ⟨fun b => neg_le_neg (hjl b), fun b hb => neg_lt_neg (hjs b hb)⟩
      subst i j
      exact ⟨rfl, rfl, hfit, hr⟩
    · rintro ⟨rfl, rfl, hfit, hr⟩
      exact ⟨hi.1.1, hi.1.2, fun b => neg_le_neg_iff.mp (hj.1.1 b),
        fun b hb => neg_lt_neg_iff.mp (hj.1.2 b hb), hfit, hr⟩
  by_cases hg : good
  · have hs : ∀ i j, (∀ r ∈ affineEnvelopeRows lower upper i j ++ rows, affineInequalityHolds r 0 x) ↔
        i = i₀ ∧ j = j₀ := fun i j => by simp only [hsel, hg, and_true]
    simp only [hs, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change _ = if ∀ r ∈ rows, affineInequalityHolds r 0 x then
      ((affineLineEval (upper j₀) x - affineLineEval (lower i₀) x + 1).toNat : ℤ) else 0
    rw [ite_eq_left hg.2, Int.toNat_of_nonneg]
    have := hg.1
    omega
  · simp only [hsel, hg, and_false, ite_false, Finset.sum_const_zero]
    change 0 = if ∀ r ∈ rows, affineInequalityHolds r 0 x then
      ((affineLineEval (upper j₀) x - affineLineEval (lower i₀) x + 1).toNat : ℤ) else 0
    by_cases hr : ∀ r ∈ rows, affineInequalityHolds r 0 x
    · have hfit : ¬ affineLineEval (lower i₀) x ≤ affineLineEval (upper j₀) x :=
        fun h => hg ⟨h, hr⟩
      have hz : (affineLineEval (upper j₀) x - affineLineEval (lower i₀) x + 1).toNat = 0 := by
        omega
      rw [ite_eq_left hr, hz, Nat.cast_zero]
    · rw [ite_eq_right hr]

end PCP.BGHSV05
