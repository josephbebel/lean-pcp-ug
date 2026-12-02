import Slice.LowDegreeTest.FixedEndpointSlice

/-!
# TR26-152 Claim 6.5: overlap fibers as fixed-endpoint slices

Each overlap fiber in the proof of Claim 6.5 is identified with a slice on the residual
coordinates, times the free cube coordinates, and its cardinality is computed this way.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-! ### Independent-coordinate lift of a slice fiber equivalence -/

/-- Lift an equivalence `β ≃ {y // p y}` to `A × β ≃ {z : A × γ // q z.2}` when `p` and `q`
agree, leaving the `A` coordinate unchanged. -/
noncomputable def productSubtypeFiberEquiv
    {A β γ : Type*} {p q : γ → Prop}
    (e : β ≃ {y : γ // p y})
    (h : ∀ y, p y ↔ q y) :
    A × β ≃ {z : A × γ // q z.2} := by
  let e' : β ≃ {y : γ // q y} :=
    e.trans (Equiv.subtypeEquiv (Equiv.refl γ) h)
  refine
    { toFun := fun x => ⟨(x.1, (e' x.2).1), (e' x.2).property⟩
      invFun := fun z => (z.1.1, e'.symm ⟨z.1.2, z.property⟩)
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    cases x with
    | mk a b =>
      apply Prod.ext
      · rfl
      · simp
  · intro z
    apply Subtype.ext
    simp

/-! ### Star endpoint transport for Claim 6.5

The two star orientations use the same residual source slice, but the second
orientation is parametrized by complementing that source slice.
-/

/-- The star overlap fiber with `b = 0`: slice points of `Slice (2 * n) n` containing coordinates
`1, 2` and avoiding coordinate `0`, parametrized by `Slice (2 * n - 3) (n - 2)` on the residual
coordinates. -/
noncomputable def claim65_starZeroSliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 3) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0}).card = 2 * n - 3 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

/-- The star overlap fiber with `b = 1`: slice points containing coordinate `0` and avoiding
coordinates `1, 2`, parametrized by `Slice (2 * n - 3) (n - 2)` through complementation of the
residual slice. -/
noncomputable def claim65_starOneSliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 3) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2}).card = 2 * n - 3 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv_complement
  · exact hdisjoint
  · exact hcard
  · omega
  · simp [claim65_coord]
    omega

/-- The star overlap fiber with `b = 1`, parametrized directly by `Slice (2 * n - 3) (n - 1)` on
the residual coordinates (no complementation). -/
noncomputable def claim65_starOneDirectSliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 3) (n - 1) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 0} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2}).card = 2 * n - 3 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

lemma claim65_starZeroOverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_starOverlapSet hn 0 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 0} T) := by
  simp only [claim65_starOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

lemma claim65_starOneOverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_starOverlapSet hn 1 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 0} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 2} T) := by
  simp only [claim65_starOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

/-- The cube-times-slice points whose slice part lies in `claim65_starOverlapSet hn 0`, as
`BooleanCube n₁ × Slice (2 * n - 3) (n - 2)`. -/
noncomputable def claim65_starZeroOverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 3) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_starOverlapSet hn 0} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 0} T ↔
        T ∈ claim65_starOverlapSet hn 0 := by
    intro T
    rw [claim65_starZeroOverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_starZeroSliceEquiv hn) hmem

/-- The cube-times-slice points whose slice part lies in `claim65_starOverlapSet hn 1`, as
`BooleanCube n₁ × Slice (2 * n - 3) (n - 2)` (via `claim65_starOneSliceEquiv`). -/
noncomputable def claim65_starOneOverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 3) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_starOverlapSet hn 1} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 0} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 2} T ↔
        T ∈ claim65_starOverlapSet hn 1 := by
    intro T
    rw [claim65_starOneOverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_starOneSliceEquiv hn) hmem

/-- The cube-times-slice points whose slice part lies in `claim65_starOverlapSet hn 1`, as
`BooleanCube n₁ × Slice (2 * n - 3) (n - 1)` (via `claim65_starOneDirectSliceEquiv`). -/
noncomputable def claim65_starOneDirectOverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 3) (n - 1) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_starOverlapSet hn 1} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 0} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 2} T ↔
        T ∈ claim65_starOverlapSet hn 1 := by
    intro T
    rw [claim65_starOneOverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_starOneDirectSliceEquiv hn) hmem

/-- The matching overlap fiber `claim65_matchingOverlapSet hn 0 0` as a fixed-endpoint slice:
slice points containing coordinates `0, 2` and avoiding `1, 3`, parametrized by
`Slice (2 * n - 4) (n - 2)` on the residual coordinates. -/
noncomputable def claim65_matching00SliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 4) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 3} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 3} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 3}).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

/-- The matching overlap fiber `claim65_matchingOverlapSet hn 0 1` as a fixed-endpoint slice:
slice points containing coordinates `0, 3` and avoiding `1, 2`, parametrized by
`Slice (2 * n - 4) (n - 2)` on the residual coordinates. -/
noncomputable def claim65_matching01SliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 4) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 1, claim65_coord hn 2}).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

/-- The matching overlap fiber `claim65_matchingOverlapSet hn 1 0` as a fixed-endpoint slice:
slice points containing coordinates `1, 2` and avoiding `0, 3`, parametrized by
`Slice (2 * n - 4) (n - 2)` on the residual coordinates. -/
noncomputable def claim65_matching10SliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 4) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 3} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 3} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 3}).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

/-- The matching overlap fiber `claim65_matchingOverlapSet hn 1 1` as a fixed-endpoint slice:
slice points containing coordinates `1, 3` and avoiding `0, 2`, parametrized by
`Slice (2 * n - 4) (n - 2)` on the residual coordinates. -/
noncomputable def claim65_matching11SliceEquiv {n : ℕ} (hn : 2 ≤ n) :
    Slice (2 * n - 4) (n - 2) ≃
      fixedEndpointSliceFiber (r := n)
        ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 2} := by
  have hdisjoint :
      Disjoint
        ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 2} := by
    rw [Finset.disjoint_left]
    simp [claim65_coord]
  have hcard :
      (fixedEndpointResidual
        ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
        {claim65_coord hn 0, claim65_coord hn 2}).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    simp [claim65_coord]
    omega
  apply fixedEndpointSliceEquiv
  · exact hdisjoint
  · exact hcard
  · simp [claim65_coord]
    omega

lemma claim65_matching00OverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_matchingOverlapSet hn 0 0 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 3} T) := by
  simp only [claim65_matchingOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

lemma claim65_matching01OverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_matchingOverlapSet hn 0 1 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 2} T) := by
  simp only [claim65_matchingOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

lemma claim65_matching10OverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_matchingOverlapSet hn 1 0 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 0, claim65_coord hn 3} T) := by
  simp only [claim65_matchingOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

lemma claim65_matching11OverlapSet_eq_filter {n : ℕ} (hn : 2 ≤ n) :
    claim65_matchingOverlapSet hn 1 1 =
      (Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
          {claim65_coord hn 0, claim65_coord hn 2} T) := by
  simp only [claim65_matchingOverlapSet]
  apply Finset.filter_congr
  intro T hT
  rfl

/-- The cube-times-slice points whose slice part lies in `claim65_matchingOverlapSet hn 0 0`, as
`BooleanCube n₁ × Slice (2 * n - 4) (n - 2)` (via `claim65_matching00SliceEquiv`). -/
noncomputable def claim65_matching00OverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_matchingOverlapSet hn 0 0} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 0, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 3} T ↔
        T ∈ claim65_matchingOverlapSet hn 0 0 := by
    intro T
    rw [claim65_matching00OverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_matching00SliceEquiv hn) hmem

/-- The cube-times-slice points whose slice part lies in `claim65_matchingOverlapSet hn 0 1`, as
`BooleanCube n₁ × Slice (2 * n - 4) (n - 2)` (via `claim65_matching01SliceEquiv`). -/
noncomputable def claim65_matching01OverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_matchingOverlapSet hn 0 1} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 0, claim65_coord hn 3} : Finset (Fin (2 * n)))
          {claim65_coord hn 1, claim65_coord hn 2} T ↔
        T ∈ claim65_matchingOverlapSet hn 0 1 := by
    intro T
    rw [claim65_matching01OverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_matching01SliceEquiv hn) hmem

/-- The cube-times-slice points whose slice part lies in `claim65_matchingOverlapSet hn 1 0`, as
`BooleanCube n₁ × Slice (2 * n - 4) (n - 2)` (via `claim65_matching10SliceEquiv`). -/
noncomputable def claim65_matching10OverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_matchingOverlapSet hn 1 0} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 2} : Finset (Fin (2 * n)))
          {claim65_coord hn 0, claim65_coord hn 3} T ↔
        T ∈ claim65_matchingOverlapSet hn 1 0 := by
    intro T
    rw [claim65_matching10OverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_matching10SliceEquiv hn) hmem

/-- The cube-times-slice points whose slice part lies in `claim65_matchingOverlapSet hn 1 1`, as
`BooleanCube n₁ × Slice (2 * n - 4) (n - 2)` (via `claim65_matching11SliceEquiv`). -/
noncomputable def claim65_matching11OverlapFiberEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n) :
    BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_matchingOverlapSet hn 1 1} := by
  have hmem : ∀ T : Slice (2 * n) n,
      fixedEndpointFiberPredicate
          ({claim65_coord hn 1, claim65_coord hn 3} : Finset (Fin (2 * n)))
          {claim65_coord hn 0, claim65_coord hn 2} T ↔
        T ∈ claim65_matchingOverlapSet hn 1 1 := by
    intro T
    rw [claim65_matching11OverlapSet_eq_filter hn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact productSubtypeFiberEquiv (claim65_matching11SliceEquiv hn) hmem

lemma subtype_card_eq_finset_card_of_mem_iff
    {α : Type*} [Fintype α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (hs : ∀ x, x ∈ s ↔ p x) :
    Fintype.card {x // p x} = s.card := by
  let e : {x // p x} ≃ s :=
    { toFun := fun x => ⟨x.1, (hs x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (hs x.1).mp x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rfl }
  calc
    Fintype.card {x // p x} = Fintype.card s := Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

/-- Each star overlap fiber in `BooleanCube n₁ × Slice (2 * n) n` has
`2 ^ n₁ * (2 * n - 3).choose (n - 1)` points. -/
lemma claim65_starOverlapSubtype_card {n₁ n : ℕ} (hn : 2 ≤ n) (b : Fin 2) :
    Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
      z.2 ∈ claim65_starOverlapSet hn b} =
      2 ^ n₁ * (2 * n - 3).choose (n - 1) := by
  calc
    Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_starOverlapSet hn b} =
        (claim65_starOverlapFiber (n₁ := n₁) hn b).card := by
          apply subtype_card_eq_finset_card_of_mem_iff
          intro z
          simp [claim65_starOverlapFiber]
    _ = 2 ^ n₁ * (2 * n - 3).choose (n - 1) :=
      claim65_starOverlapFiber_card hn b

/-- Each matching overlap fiber in `BooleanCube n₁ × Slice (2 * n) n` has
`2 ^ n₁ * (2 * n - 4).choose (n - 2)` points. -/
lemma claim65_matchingOverlapSubtype_card {n₁ n : ℕ} (hn : 2 ≤ n)
    (b c : Fin 2) :
    Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
      z.2 ∈ claim65_matchingOverlapSet hn b c} =
      2 ^ n₁ * (2 * n - 4).choose (n - 2) := by
  calc
    Fintype.card {z : BooleanCube n₁ × Slice (2 * n) n //
        z.2 ∈ claim65_matchingOverlapSet hn b c} =
        (claim65_matchingOverlapFiber (n₁ := n₁) hn b c).card := by
          apply subtype_card_eq_finset_card_of_mem_iff
          intro z
          simp [claim65_matchingOverlapFiber]
    _ = 2 ^ n₁ * (2 * n - 4).choose (n - 2) :=
      claim65_matchingOverlapFiber_card hn b c

end

end Slice.LowDegreeTest
