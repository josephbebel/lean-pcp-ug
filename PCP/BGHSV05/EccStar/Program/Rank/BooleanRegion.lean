import PCP.BGHSV05.EccStar.Program.Rank.Residue
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Disjoint affine regions for Boolean combinations of comparisons. -/

namespace PCP.BGHSV05

open scoped Classical BigOperators

@[instance_reducible] def affineInequalityDecidable (row : AffineInequality) (x y : ℤ) :
    Decidable (affineInequalityHolds row x y) :=
  inferInstanceAs (Decidable (row.1 * x + row.2.1 * y ≤ row.2.2))

attribute [local instance] affineInequalityDecidable

def affineRowWithTruth (row : AffineInequality) (truth : Bool) : AffineInequality :=
  if truth then row else (-row.1, -row.2.1, -row.2.2 - 1)

theorem affineRowWithTruth_spec (row : AffineInequality) (truth : Bool) (x y : ℤ) :
    affineInequalityHolds (affineRowWithTruth row truth) x y ↔
      (decide (affineInequalityHolds row x y) : Bool) = truth := by
  cases truth
  · rw [decide_eq_false_iff_not]
    simp only [affineRowWithTruth, Bool.false_eq_true, ↓reduceIte, affineInequalityHolds, neg_mul]
    omega
  · simp [affineRowWithTruth]

def affineTruthVector (rows : List AffineInequality) (x y : ℤ) (i : Fin rows.length) : Bool :=
  decide (affineInequalityHolds (rows.get i) x y)

def affineRowsForTruth (rows : List AffineInequality) (truth : Fin rows.length → Bool) :
    List AffineInequality :=
  List.ofFn (fun i => affineRowWithTruth (rows.get i) (truth i))

theorem affineRowsForTruth_spec (rows : List AffineInequality) (truth : Fin rows.length → Bool)
    (x y : ℤ) :
    (∀ row ∈ affineRowsForTruth rows truth, affineInequalityHolds row x y) ↔
      affineTruthVector rows x y = truth := by
  constructor
  · intro h
    funext i
    exact (affineRowWithTruth_spec ..).mp (h _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro h row hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact (affineRowWithTruth_spec ..).mpr (congrFun h i)

theorem affineRowsForTruth_stride (rows : List AffineInequality) (truth : Fin rows.length → Bool)
    (stride : ℤ) (hd : ∀ row ∈ rows, row.2.1 ∣ stride ∨ row.2.1 = 0) :
    ∀ row ∈ affineRowsForTruth rows truth, row.2.1 ∣ stride ∨ row.2.1 = 0 := by
  intro row hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  have h := hd (rows.get i) (List.get_mem rows i)
  cases ht : truth i
  · simpa [affineRowWithTruth, ht] using h
  · simpa [affineRowWithTruth, ht] using h

/-- Count a Boolean combination of fixed-slope inequalities by summing the disjoint
conjunctions selected by its truth table. -/
def booleanAffineDoubleCount (stride : ℤ) (rows : List AffineInequality)
    (accept : (Fin rows.length → Bool) → Bool) (xb yb : ℤ × ℤ) : ℤ :=
  ∑ truth ∈ Finset.univ.filter (fun t => accept t),
    affineRegionDoubleCount stride (affineRowsForTruth rows truth) xb yb

theorem booleanAffineDoubleCount_eq (stride : ℤ) (hs : 0 < stride)
    (rows : List AffineInequality) (accept : (Fin rows.length → Bool) → Bool)
    (xb yb : ℤ × ℤ) (hd : ∀ row ∈ rows, row.2.1 ∣ stride ∨ row.2.1 = 0) :
    booleanAffineDoubleCount stride rows accept xb yb =
      2 * (((Finset.Icc xb.1 xb.2).product (Finset.Icc yb.1 yb.2) |>.filter
        (fun p => accept (affineTruthVector rows p.1 p.2))).card : ℤ) := by
  classical
  let box := (Finset.Icc xb.1 xb.2).product (Finset.Icc yb.1 yb.2)
  let truth := fun p : ℤ × ℤ => affineTruthVector rows p.1 p.2
  have h : (box.filter (fun p => accept (truth p)) : Set (ℤ × ℤ)).MapsTo truth
      (Finset.univ.filter (fun t => accept t) : Finset (Fin rows.length → Bool)) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  change booleanAffineDoubleCount stride rows accept xb yb = 2 * ((box.filter _).card : ℤ)
  rw [Finset.card_eq_sum_card_fiberwise h, Nat.cast_sum, Finset.mul_sum]
  unfold booleanAffineDoubleCount
  apply Finset.sum_congr rfl
  intro t ht
  rw [affineRegionDoubleCount_eq _ hs _ _ _ (affineRowsForTruth_stride rows t stride hd)]
  congr 2
  apply congrArg Finset.card
  ext p
  have ht' : accept t = true := (Finset.mem_filter.mp ht).2
  simp only [Finset.mem_filter, affineRowsForTruth_spec, truth]
  constructor
  · rintro ⟨hp, e⟩
    exact ⟨⟨hp, by rw [e]; exact ht'⟩, e⟩
  · rintro ⟨⟨hp, _⟩, e⟩
    exact ⟨hp, e⟩

noncomputable def affineRowsOfFamily {ι : Type} [Fintype ι]
    (family : ι → AffineInequality) : List AffineInequality :=
  List.ofFn (fun i => family ((Fintype.equivFin ι).symm i))

noncomputable def affineFamilyIndex {ι : Type} [Fintype ι]
    (family : ι → AffineInequality) : ι ≃ Fin (affineRowsOfFamily family).length :=
  (Fintype.equivFin ι).trans (finCongr (by simp [affineRowsOfFamily]))

theorem affineRowsOfFamily_get {ι : Type} [Fintype ι]
    (family : ι → AffineInequality) (i : ι) :
    (affineRowsOfFamily family).get (affineFamilyIndex family i) = family i := by
  unfold affineRowsOfFamily
  rw [List.get_ofFn]
  apply congrArg family
  apply (Fintype.equivFin ι).injective
  rw [(Fintype.equivFin ι).apply_symm_apply]
  apply Fin.ext
  rfl

noncomputable def affineFamilyDoubleCount {ι : Type} [Fintype ι] (stride : ℤ)
    (family : ι → AffineInequality) (accept : (ι → Bool) → Bool) (xb yb : ℤ × ℤ) : ℤ :=
  ∑ truth ∈ Finset.univ.filter (fun t => accept t),
    affineRegionDoubleCount stride (affineRowsOfFamily fun i => affineRowWithTruth (family i) (truth i)) xb yb

theorem affineFamilyDoubleCount_eq {ι : Type} [Fintype ι] (stride : ℤ) (hs : 0 < stride)
    (family : ι → AffineInequality) (accept : (ι → Bool) → Bool) (xb yb : ℤ × ℤ)
    (hd : ∀ i, (family i).2.1 ∣ stride ∨ (family i).2.1 = 0) :
    affineFamilyDoubleCount stride family accept xb yb =
      2 * (((Finset.Icc xb.1 xb.2).product (Finset.Icc yb.1 yb.2) |>.filter
        (fun p => accept (fun i => decide (affineInequalityHolds (family i) p.1 p.2)))).card : ℤ) := by
  classical
  let box := (Finset.Icc xb.1 xb.2).product (Finset.Icc yb.1 yb.2)
  let eval := fun p : ℤ × ℤ => fun i => decide (affineInequalityHolds (family i) p.1 p.2)
  have hmap : (box.filter (fun p => accept (eval p)) : Set (ℤ × ℤ)).MapsTo eval
      (Finset.univ.filter (fun t => accept t) : Finset (ι → Bool)) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  change _ = 2 * ((box.filter (fun p => accept (eval p))).card : ℤ)
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum, Finset.mul_sum]
  unfold affineFamilyDoubleCount
  apply Finset.sum_congr rfl
  intro t ht
  let constraints := fun i => affineRowWithTruth (family i) (t i)
  have hf : ∀ row ∈ affineRowsOfFamily constraints, row.2.1 ∣ stride ∨ row.2.1 = 0 := by
    intro row hm
    obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hm
    let i := (Fintype.equivFin ι).symm i'
    change (constraints i).2.1 ∣ stride ∨ (constraints i).2.1 = 0
    cases ht' : t i <;> simpa [constraints, affineRowWithTruth, ht'] using hd i
  rw [affineRegionDoubleCount_eq stride hs _ _ _ hf]
  congr 2
  apply congrArg Finset.card
  ext p
  have ht' : accept t = true := (Finset.mem_filter.mp ht).2
  simp only [Finset.mem_filter]
  have hconstraints :
      (∀ row ∈ affineRowsOfFamily constraints, affineInequalityHolds row p.1 p.2) ↔ eval p = t := by
    constructor
    · intro h
      funext i
      have hh := h _ (List.get_mem _ (affineFamilyIndex constraints i))
      rw [affineRowsOfFamily_get] at hh
      exact (affineRowWithTruth_spec ..).mp hh
    · intro h row hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact (affineRowWithTruth_spec ..).mpr (congrFun h ((Fintype.equivFin ι).symm i))
  rw [hconstraints]
  exact ⟨fun ⟨hp, e⟩ => ⟨⟨hp, by rw [e]; exact ht'⟩, e⟩,
    fun ⟨⟨hp, _⟩, e⟩ => ⟨hp, e⟩⟩

/-- A stride determined entirely by the vertical coefficients. Rows with zero vertical
coefficient contribute a factor of one. -/
def affineFamilyStride {ι : Type} [Fintype ι] (family : ι → AffineInequality) : ℤ :=
  ∏ i, max 1 |(family i).2.1|

theorem affineFamilyStride_pos {ι : Type} [Fintype ι] (family : ι → AffineInequality) :
    0 < affineFamilyStride family := by
  exact Finset.prod_pos (fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left ..))

theorem affineFamilyStride_dvd {ι : Type} [Fintype ι] (family : ι → AffineInequality) (i : ι) :
    (family i).2.1 ∣ affineFamilyStride family ∨ (family i).2.1 = 0 := by
  by_cases h : (family i).2.1 = 0
  · exact Or.inr h
  · left
    have hp : 0 < |(family i).2.1| := abs_pos.mpr h
    have hm : max 1 |(family i).2.1| = |(family i).2.1| := max_eq_right (by omega)
    have hd := Finset.dvd_prod_of_mem (fun k => max 1 |(family k).2.1|)
      (Finset.mem_univ i)
    rw [hm] at hd
    exact ((dvd_abs _ _).mpr (dvd_refl _)).trans hd

end PCP.BGHSV05
