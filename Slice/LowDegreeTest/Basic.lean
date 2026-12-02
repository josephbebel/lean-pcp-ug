import Slice.Basic

/-!
# Low-degree testing over Boolean slices: edge restrictions

The single-edge restriction of Definition 2.2 of TR26-152 (Amireddy, Behera, Srinivasan, Sudan
and Willumsgaard, *Low-Degree Testing Over Boolean Slices*): deleting two coordinates `i ≠ j` of
the `(r+1)`-slice and replacing them by one Boolean coordinate that decides which of `i`, `j`
is set. Residual slice points are represented as finsets on the original coordinate type with an
explicit carrier condition (`RelativeSlice`); this keeps the deleted coordinates visible and
needs no reindexing of the remaining coordinates.
-/

namespace Slice.LowDegreeTest



/-! ### Domains -/

/-- A Boolean cube point with `n` coordinates. -/
abbrev BooleanCube (n : ℕ) := Fin n → Bool

/-- The coordinate carrier obtained by deleting two distinct coordinates. -/
def edgeCarrier (n : ℕ) (i j : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase j

/--
The `r`-slice on an explicit coordinate carrier.  Unlike `Slice`, this
retains the ambient coordinate type after deleting coordinates.
-/
def RelativeSlice {n : ℕ} (I : Finset (Fin n)) (r : ℕ) :=
  {S : Finset (Fin n) // S ⊆ I ∧ S.card = r}

/-- The `r`-slice on the coordinates other than `i` and `j`. -/
abbrev EdgeSlice (n r : ℕ) (i j : Fin n) : Type :=
  RelativeSlice (edgeCarrier n i j) r

/-- The endpoint selected by the new Boolean coordinate: `i` for `true`, `j` for `false`. -/
def edgeVertex {n : ℕ} (i j : Fin n) (b : Bool) : Fin n :=
  if b = true then i else j

/-! ### The completion map -/

lemma edgeVertex_not_mem {n r : ℕ} {i j : Fin n}
    (b : Bool) (y : EdgeSlice n r i j) : edgeVertex i j b ∉ y.1 := by
  intro hmem
  have hmemCarrier : edgeVertex i j b ∈ edgeCarrier n i j := y.2.1 hmem
  by_cases hb : b = true
  · simp [edgeVertex, hb, edgeCarrier] at hmemCarrier
  · simp [edgeVertex, hb, edgeCarrier] at hmemCarrier

/--
Complete a residual slice point by putting the new Boolean value on exactly
one endpoint of the deleted edge.  The result is an ordinary `Slice`.
-/
def edgeCompletion {n r : ℕ} (i j : Fin n) (_hij : i ≠ j) (b : Bool)
    (y : EdgeSlice n r i j) : Slice n (r + 1) :=
  ⟨insert (edgeVertex i j b) y.1, by
    rw [Finset.card_insert_of_notMem (edgeVertex_not_mem b y)]
    simp [y.2.2]
  ⟩

@[simp] lemma edgeCompletion_val {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) :
    (edgeCompletion i j hij b y).1 = insert (edgeVertex i j b) y.1 :=
  rfl

lemma edgeVertex_mem_edgeCompletion {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) :
    edgeVertex i j b ∈ (edgeCompletion i j hij b y).1 := by
  simp [edgeCompletion]

lemma edgeCompletion_mem_left_iff {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) :
    i ∈ (edgeCompletion i j hij b y).1 ↔ b = true := by
  have hi : i ∉ y.1 := by
    intro hmem
    have hmemCarrier : i ∈ edgeCarrier n i j := y.2.1 hmem
    simp [edgeCarrier] at hmemCarrier
  have hj : j ∉ y.1 := by
    intro hmem
    have hmemCarrier : j ∈ edgeCarrier n i j := y.2.1 hmem
    simp [edgeCarrier] at hmemCarrier
  have hji : j ≠ i := Ne.symm hij
  by_cases hb : b = true
  · simp [edgeCompletion, edgeVertex, hb, hi]
  · simp [edgeCompletion, edgeVertex, hb, hi, hij]

lemma edgeCompletion_mem_right_iff {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) :
    j ∈ (edgeCompletion i j hij b y).1 ↔ b = false := by
  have hi : i ∉ y.1 := by
    intro hmem
    have hmemCarrier : i ∈ edgeCarrier n i j := y.2.1 hmem
    simp [edgeCarrier] at hmemCarrier
  have hj : j ∉ y.1 := by
    intro hmem
    have hmemCarrier : j ∈ edgeCarrier n i j := y.2.1 hmem
    simp [edgeCarrier] at hmemCarrier
  have hji : j ≠ i := Ne.symm hij
  by_cases hb : b = true
  · simp [edgeCompletion, edgeVertex, hb, hj, hji]
  · simp [edgeCompletion, edgeVertex, hb]

lemma edgeCompletion_mem_residual_iff {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    k ∈ (edgeCompletion i j hij b y).1 ↔ k ∈ y.1 := by
  by_cases hb : b = true
  · simp [edgeCompletion, edgeVertex, hb, hki]
  · simp [edgeCompletion, edgeVertex, hb, hkj]

lemma edgeCompletion_injective {n r : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Function.Injective (fun p : Bool × EdgeSlice n r i j =>
      edgeCompletion i j hij p.1 p.2) := by
  intro p q hpq
  have hmem : i ∈ (edgeCompletion i j hij p.1 p.2).1 ↔
      i ∈ (edgeCompletion i j hij q.1 q.2).1 := by
    simpa only [eq_iff_iff] using
      congrArg (fun S : Slice n (r + 1) => i ∈ S.1) hpq
  have hbits : p.1 = true ↔ q.1 = true :=
    (edgeCompletion_mem_left_iff i j hij p.1 p.2).symm.trans
      (hmem.trans (edgeCompletion_mem_left_iff i j hij q.1 q.2))
  have hbit : p.1 = q.1 := by
    cases hp : p.1 <;> cases hq : q.1 <;> simp_all
  have hset : p.2.1 = q.2.1 := by
    let v : Fin n := edgeVertex i j p.1
    have hcompletion : insert v p.2.1 = insert v q.2.1 := by
      simpa [v, hbit] using congrArg (fun S : Slice n (r + 1) => S.1) hpq
    have herase := congrArg (fun S : Finset (Fin n) => S.erase v) hcompletion
    have hpv : v ∉ p.2.1 := by
      simpa [v] using edgeVertex_not_mem (i := i) (j := j) p.1 p.2
    have hqv : v ∉ q.2.1 := by
      simpa [v, hbit] using edgeVertex_not_mem (i := i) (j := j) q.1 q.2
    simpa [hpv, hqv] using herase
  exact Prod.ext hbit (Subtype.ext hset)

/-! ### The paper's edge restriction -/

/--
The single-edge restriction from TR26-152 Definition 2.2.  The parameter `A`
stands for the untouched Boolean-cube coordinates.
-/
def edgeRestriction {A G : Type*} {n r : ℕ} (f : A → Slice n (r + 1) → G)
    (i j : Fin n) (hij : i ≠ j) :
    A → Bool × EdgeSlice n r i j → G :=
  fun a p => f a (edgeCompletion i j hij p.1 p.2)

end Slice.LowDegreeTest
