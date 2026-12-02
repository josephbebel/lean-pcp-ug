import Slice.LowDegreeTest.Section7.LargeDistance

/-!
# Relabeling one edge restriction (TR26-152, Section 7)

In Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152), Remark 2.4 and the proof of Section 7 identify the restriction of a function on
`BooleanCube n₁ × Slice (2 * n) n` to one edge `{a, b}` with a function on the mixed domain
`BooleanCube (n₁ + 1) × Slice (2 * (n - 1)) (n - 1)`: the edge bit becomes a new cube coordinate
and the remaining `2 * (n - 1)` slice coordinates are renumbered. This file constructs that
bijection, transports polynomials across it in both directions without increasing degree, and
concludes that the low-degree distance of the edge restriction equals the mixed-domain distance
of the relabeled function (`section7_lemma61EdgeDegreeDistance_eq_mixedFunctionDistance`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Deleting two distinct coordinates from `Fin (2 * n)` leaves exactly `2 * (n - 1)`
coordinates. -/
lemma section7_edgeCarrier_card {n : ℕ}
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    (edgeCarrier (2 * n) a b).card = 2 * (n - 1) := by
  rw [edgeCarrier,
    Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp
  omega

/-- A fixed enumeration of the coordinates of `edgeCarrier (2 * n) a b` by `Fin (2 * (n - 1))`.
The paper allows such a relabeling after every partial-matching restriction. -/
noncomputable def section7EdgeResidualEquiv {n : ℕ}
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    ↥(edgeCarrier (2 * n) a b) ≃ Fin (2 * (n - 1)) :=
  Finset.equivFinOfCardEq (section7_edgeCarrier_card a b hab)

/-- The renumbering `Fin (2 * n) → Fin (2 * (n - 1))` induced by `section7EdgeResidualEquiv`.
Its values at the two deleted endpoints `a, b` are arbitrary; points of the residual slice never
contain them. -/
noncomputable def section7EdgeResidualIndex {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) (k : Fin (2 * n)) :
    Fin (2 * (n - 1)) :=
  if hk : k ∈ edgeCarrier (2 * n) a b then
    section7EdgeResidualEquiv a b hab ⟨k, hk⟩
  else
    ⟨0, by omega⟩

lemma section7EdgeResidualIndex_of_mem {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (k : Fin (2 * n)) (hk : k ∈ edgeCarrier (2 * n) a b) :
    section7EdgeResidualIndex hn a b hab k =
      section7EdgeResidualEquiv a b hab ⟨k, hk⟩ := by
  simp [section7EdgeResidualIndex, hk]

lemma section7EdgeResidualIndex_injOn {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    Set.InjOn (section7EdgeResidualIndex hn a b hab)
      (edgeCarrier (2 * n) a b : Set (Fin (2 * n))) := by
  intro k hk l hl h
  rw [section7EdgeResidualIndex_of_mem hn a b hab k hk,
    section7EdgeResidualIndex_of_mem hn a b hab l hl] at h
  exact congrArg Subtype.val
    ((section7EdgeResidualEquiv a b hab).injective h)

/-- The slice of weight `n - 1` on the coordinates other than `a, b` is in bijection with the
balanced slice `Slice (2 * (n - 1)) (n - 1)`, via the renumbering of the remaining
coordinates. -/
noncomputable def section7EdgeSliceRelabel {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    EdgeSlice (2 * n) (n - 1) a b ≃
      Slice (2 * (n - 1)) (n - 1) where
  toFun y :=
    ⟨y.1.image (section7EdgeResidualIndex hn a b hab),
      by
        rw [Finset.card_image_iff.mpr]
        exact y.2.2
        exact (section7EdgeResidualIndex_injOn hn a b hab).mono
          (by simpa using y.2.1)⟩
  invFun z :=
    ⟨z.1.image (fun i => ((section7EdgeResidualEquiv a b hab).symm i).1),
      by
        constructor
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact ((section7EdgeResidualEquiv a b hab).symm i).2
        · rw [Finset.card_image_iff.mpr]
          exact z.2
          exact Set.injOn_of_injective (fun i j h =>
            (section7EdgeResidualEquiv a b hab).symm.injective
              (Subtype.ext h))⟩
  left_inv := by
    intro y
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, hik⟩
      rcases Finset.mem_image.mp hi with ⟨l, hl, hli⟩
      have hlR : l ∈ edgeCarrier (2 * n) a b := y.2.1 hl
      have hlk : l = k := by
        rw [← hli,
          section7EdgeResidualIndex_of_mem hn a b hab l hlR] at hik
        simpa using hik
      simpa [hlk] using hl
    · intro hk
      apply Finset.mem_image.mpr
      let i := section7EdgeResidualIndex hn a b hab k
      refine ⟨i, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨k, hk, rfl⟩
      · have hkR : k ∈ edgeCarrier (2 * n) a b := y.2.1 hk
        dsimp [i]
        rw [section7EdgeResidualIndex_of_mem hn a b hab k hkR]
        simp
  right_inv := by
    intro z
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨l, hl, hlk⟩
      rcases Finset.mem_image.mp hl with ⟨i, hi, hil⟩
      subst l
      have hmemR :
          ((section7EdgeResidualEquiv a b hab).symm i).1 ∈
            edgeCarrier (2 * n) a b :=
        ((section7EdgeResidualEquiv a b hab).symm i).2
      have hki : k = i := by
        rw [section7EdgeResidualIndex_of_mem hn a b hab _ hmemR] at hlk
        simpa using hlk.symm
      simpa [hki] using hi
    · intro hk
      apply Finset.mem_image.mpr
      let l : Fin (2 * n) :=
        ((section7EdgeResidualEquiv a b hab).symm k).1
      refine ⟨l, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨k, hk, rfl⟩
      · have hlR : l ∈ edgeCarrier (2 * n) a b :=
          ((section7EdgeResidualEquiv a b hab).symm k).2
        rw [section7EdgeResidualIndex_of_mem hn a b hab l hlR]
        simp [l]

/-- Appending the edge bit as a last coordinate: `BooleanCube n × Bool ≃ BooleanCube (n + 1)`. -/
noncomputable def section7AppendBitCubeEquiv {n : ℕ} :
    BooleanCube n × Bool ≃ BooleanCube (n + 1) :=
  (((Equiv.arrowCongr
      (finSumFinEquiv (m := n) (n := 1)) (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin 1) Bool)).trans
    (Equiv.prodCongr (Equiv.refl (BooleanCube n))
      (Equiv.funUnique (Fin 1) Bool))).symm

@[simp] lemma section7AppendBitCubeEquiv_oldCoordinate {n : ℕ}
    (x : BooleanCube n) (bit : Bool) (i : Fin n) :
    section7AppendBitCubeEquiv (x, bit)
        (finSumFinEquiv (Sum.inl i)) = x i := by
  simp [section7AppendBitCubeEquiv]

@[simp] lemma section7AppendBitCubeEquiv_newCoordinate {n : ℕ}
    (x : BooleanCube n) (bit : Bool) (i : Fin 1) :
    section7AppendBitCubeEquiv (x, bit)
        (finSumFinEquiv (Sum.inr i)) = bit := by
  simp [section7AppendBitCubeEquiv]

/-- The bijection of Remark 2.4 from the edge-restriction domain
`BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)` to the mixed domain
`BooleanCube (n₁ + 1) × Slice (2 * (n - 1)) (n - 1)`. -/
noncomputable def section7EdgeRestrictionDomainEquiv
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)) ≃
      (BooleanCube (n₁ + 1) × Slice (2 * (n - 1)) (n - 1)) where
  toFun q :=
    (section7AppendBitCubeEquiv (q.1, q.2.1),
      section7EdgeSliceRelabel hn a b hab q.2.2)
  invFun z :=
    ((section7AppendBitCubeEquiv.symm z.1).1,
      ((section7AppendBitCubeEquiv.symm z.1).2,
        (section7EdgeSliceRelabel hn a b hab).symm z.2))
  left_inv := by
    intro q
    simp
  right_inv := by
    intro z
    simp

/-- The edge restriction `lemma61EdgeRestrictedFunction f a b hab`, viewed as a function on the
mixed domain `BooleanCube (n₁ + 1) × Slice (2 * (n - 1)) (n - 1)` through
`section7EdgeRestrictionDomainEquiv`. -/
noncomputable def section7RelabelledEdgeRestriction
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    BooleanCube (n₁ + 1) → Slice (2 * (n - 1)) (n - 1) → G :=
  fun x y =>
    lemma61EdgeRestrictedFunction (by omega) f a b hab
      ((section7EdgeRestrictionDomainEquiv hn a b hab).symm (x, y))

@[simp] lemma section7RelabelledEdgeRestriction_apply_equiv
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b)) :
    section7RelabelledEdgeRestriction hn f a b hab
        (section7EdgeRestrictionDomainEquiv hn a b hab q).1
        (section7EdgeRestrictionDomainEquiv hn a b hab q).2 =
      lemma61EdgeRestrictedFunction (by omega) f a b hab q := by
  simp [section7RelabelledEdgeRestriction]

/-! ### Polynomial coordinates under the relabeling -/

/-- The partial map from the variables of the edge-restriction domain to the variables of the
relabeled mixed domain. The two slice variables at the deleted endpoints `a, b` have no image,
because their coordinates vanish on every point of the edge-restriction domain. -/
noncomputable def section7EdgeVariableMap {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    EdgeVariable n₁ n → Option (SourceVariable (n₁ + 1) (n - 1))
  | Sum.inl i =>
      some (Sum.inl (finSumFinEquiv (Sum.inl i)))
  | Sum.inr (Sum.inl _) =>
      some (Sum.inl (finSumFinEquiv
        (Sum.inr (⟨0, by omega⟩ : Fin 1))))
  | Sum.inr (Sum.inr k) =>
      if hk : k ∈ edgeCarrier (2 * n) a b then
        some (Sum.inr (section7EdgeResidualIndex hn a b hab k))
      else
        none

/-- The embedding of the variables of the relabeled mixed domain into the variables of the
edge-restriction domain; it inverts `section7EdgeVariableMap` where that map is defined. -/
noncomputable def section7SourceVariableEmbed {n₁ n : ℕ}
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    SourceVariable (n₁ + 1) (n - 1) → EdgeVariable n₁ n
  | Sum.inl i =>
      match (finSumFinEquiv (m := n₁) (n := 1)).symm i with
      | Sum.inl j => Sum.inl j
      | Sum.inr _ => Sum.inr (Sum.inl ())
  | Sum.inr k =>
      Sum.inr (Sum.inr ((section7EdgeResidualEquiv a b hab).symm k).1)

lemma section7EdgeVariableMap_sourceVariableEmbed
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (w : SourceVariable (n₁ + 1) (n - 1)) :
    section7EdgeVariableMap (n₁ := n₁) hn a b hab
        (section7SourceVariableEmbed a b hab w) = some w := by
  rcases w with i | k
  · rcases hi :
      (finSumFinEquiv (m := n₁) (n := 1)).symm i with j | u
    · have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      simp [section7SourceVariableEmbed, section7EdgeVariableMap]
    · have hu : u = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      subst u
      have hi' : i = finSumFinEquiv
          (Sum.inr (⟨0, by omega⟩ : Fin 1)) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      simp [section7SourceVariableEmbed, section7EdgeVariableMap]
  · have hmem :
        ((section7EdgeResidualEquiv a b hab).symm k).1 ∈
          edgeCarrier (2 * n) a b :=
      ((section7EdgeResidualEquiv a b hab).symm k).2
    simp [section7SourceVariableEmbed, section7EdgeVariableMap, hmem,
      section7EdgeResidualIndex_of_mem hn a b hab]

lemma section7SourceVariableEmbed_of_edgeVariableMap_mem
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (v : EdgeVariable n₁ n) (w : SourceVariable (n₁ + 1) (n - 1))
    (hw : w ∈ section7EdgeVariableMap (n₁ := n₁) hn a b hab v) :
    section7SourceVariableEmbed a b hab w = v := by
  have hmap :
      section7EdgeVariableMap (n₁ := n₁) hn a b hab v = some w := by
    simpa using hw
  rcases v with i | u
  · simp [section7EdgeVariableMap] at hmap
    subst w
    simp [section7SourceVariableEmbed]
  · rcases u with u | k
    · simp [section7EdgeVariableMap] at hmap
      subst w
      simp [section7SourceVariableEmbed]
    · by_cases hk : k ∈ edgeCarrier (2 * n) a b
      · simp [section7EdgeVariableMap, hk] at hmap
        subst w
        simp [section7SourceVariableEmbed]
        rw [section7EdgeResidualIndex_of_mem hn a b hab k hk]
        simp
      · simp [section7EdgeVariableMap, hk] at hmap

lemma section7EdgeVariableMap_injective
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    ∀ v v' w,
      w ∈ section7EdgeVariableMap (n₁ := n₁) hn a b hab v →
      w ∈ section7EdgeVariableMap (n₁ := n₁) hn a b hab v' →
      v = v' := by
  intro v v' w hv hv'
  rw [← section7SourceVariableEmbed_of_edgeVariableMap_mem
      hn a b hab v w hv,
    ← section7SourceVariableEmbed_of_edgeVariableMap_mem
      hn a b hab v' w hv']

/-- Each variable of the relabeled mixed domain takes the same value as its embedded
edge-domain variable at the corresponding point. -/
lemma section7_sourceCoordinate_edgeVariableEmbed
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b))
    (w : SourceVariable (n₁ + 1) (n - 1)) :
    sourceCoordinate (section7EdgeRestrictionDomainEquiv hn a b hab q) w =
      edgeCoordinate a b q (section7SourceVariableEmbed a b hab w) := by
  rcases q with ⟨x, bit, y⟩
  rcases w with i | k
  · rcases hi :
      (finSumFinEquiv (m := n₁) (n := 1)).symm i with j | u
    · have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      simpa [sourceCoordinate, edgeCoordinate, section7SourceVariableEmbed,
        section7EdgeRestrictionDomainEquiv] using
        (section7AppendBitCubeEquiv_oldCoordinate x bit j)
    · have hu : u = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      subst u
      have hi' : i = finSumFinEquiv
          (Sum.inr (⟨0, by omega⟩ : Fin 1)) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      simpa [sourceCoordinate, edgeCoordinate, section7SourceVariableEmbed,
        section7EdgeRestrictionDomainEquiv] using
        (section7AppendBitCubeEquiv_newCoordinate x bit
          (⟨0, by omega⟩ : Fin 1))
  · let l : Fin (2 * n) :=
      ((section7EdgeResidualEquiv a b hab).symm k).1
    have hlR : l ∈ edgeCarrier (2 * n) a b :=
      ((section7EdgeResidualEquiv a b hab).symm k).2
    have hlIndex : section7EdgeResidualIndex hn a b hab l = k := by
      rw [section7EdgeResidualIndex_of_mem hn a b hab l hlR]
      simp [l]
    change
      (if k ∈ (section7EdgeSliceRelabel hn a b hab y).1
        then true else false) =
      (if l ∈ y.1 then true else false)
    congr 1
    apply propext
    constructor
    · intro hk
      change k ∈ y.1.image (section7EdgeResidualIndex hn a b hab) at hk
      rcases Finset.mem_image.mp hk with ⟨l', hl', hl'k⟩
      have hl'R : l' ∈ edgeCarrier (2 * n) a b := y.2.1 hl'
      have hll' : l = l' := by
        apply section7EdgeResidualIndex_injOn hn a b hab hlR hl'R
        exact hlIndex.trans hl'k.symm
      simpa [hll'] using hl'
    · intro hl
      change k ∈ y.1.image (section7EdgeResidualIndex hn a b hab)
      exact Finset.mem_image.mpr ⟨l, hl, hlIndex⟩

/-- Pull a polynomial on the relabeled mixed domain back to a polynomial in the edge-domain
variables. -/
noncomputable def section7PullbackSourcePolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (SourceVariable (n₁ + 1) (n - 1)) G) :
    GroupPolynomial (EdgeVariable n₁ n) G :=
  groupPolynomialMap (section7SourceVariableEmbed a b hab) p

lemma section7PullbackSourcePolynomial_hasDegreeAtMost
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (SourceVariable (n₁ + 1) (n - 1)) G)
    (hp : p.HasDegreeAtMost d) :
    (section7PullbackSourcePolynomial a b hab p).HasDegreeAtMost d := by
  exact hasDegreeAtMost_groupPolynomialMap
    (section7SourceVariableEmbed a b hab) p d hp

lemma eval_section7PullbackSourcePolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (SourceVariable (n₁ + 1) (n - 1)) G)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b)) :
    GroupPolynomial.eval (section7PullbackSourcePolynomial a b hab p)
        (edgeCoordinate a b) q =
      GroupPolynomial.eval p sourceCoordinate
        (section7EdgeRestrictionDomainEquiv hn a b hab q) := by
  calc
    GroupPolynomial.eval (section7PullbackSourcePolynomial a b hab p)
        (edgeCoordinate a b) q =
      GroupPolynomial.eval p
        (fun z w => edgeCoordinate a b z
          (section7SourceVariableEmbed a b hab w)) q := by
        exact eval_groupPolynomialMap (edgeCoordinate a b)
          (section7SourceVariableEmbed a b hab) p q
    _ = GroupPolynomial.eval p sourceCoordinate
        (section7EdgeRestrictionDomainEquiv hn a b hab q) := by
      exact eval_groupPolynomial_congr p
        (fun z w => edgeCoordinate a b z
          (section7SourceVariableEmbed a b hab w))
        sourceCoordinate q
        (section7EdgeRestrictionDomainEquiv hn a b hab q)
        (fun w => (section7_sourceCoordinate_edgeVariableEmbed
          hn a b hab q w).symm)

/-! ### Polynomial transport to the relabeled domain -/

/-- An edge-domain variable on which `section7EdgeVariableMap` is undefined is a slice
variable at one of the deleted endpoints, so its coordinate is identically false. -/
lemma section7_edgeCoordinate_false_of_variableMap_eq_none
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b))
    (v : EdgeVariable n₁ n)
    (hv : section7EdgeVariableMap (n₁ := n₁) hn a b hab v = none) :
    edgeCoordinate a b q v = false := by
  rcases q with ⟨x, bit, y⟩
  rcases v with i | u
  · simp [section7EdgeVariableMap] at hv
  · rcases u with u | k
    · simp [section7EdgeVariableMap] at hv
    · by_cases hk : k ∈ edgeCarrier (2 * n) a b
      · simp [section7EdgeVariableMap, hk] at hv
      · have hky : k ∉ y.1 := by
          intro hky
          exact hk (y.2.1 hky)
        simp [edgeCoordinate, hky]

/-- Relabeling of one monomial term: a term containing a deleted-endpoint variable is sent to
`0`, and any other term has its variables mapped to the relabeled mixed domain. -/
noncomputable def section7RelabelEdgeTerm
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (t : G × Finset (EdgeVariable n₁ n)) :
    List (G × Finset (SourceVariable (n₁ + 1) (n - 1))) := by
  let f := section7EdgeVariableMap (n₁ := n₁) hn a b hab
  let hf : ∀ v v' w, w ∈ f v → w ∈ f v' → v = v' := by
    exact section7EdgeVariableMap_injective hn a b hab
  exact if ∃ v ∈ t.2, f v = none then
    []
  else
    [(t.1, t.2.filterMap f hf)]

/-- Relabel an edge-domain polynomial as a polynomial on the relabeled mixed domain, term by
term via `section7RelabelEdgeTerm`. -/
noncomputable def section7RelabelEdgePolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G) :
    GroupPolynomial (SourceVariable (n₁ + 1) (n - 1)) G :=
  ⟨p.terms.flatMap (section7RelabelEdgeTerm hn a b hab)⟩

lemma eval_section7RelabelEdgeTerm
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b))
    (c : G) (T : Finset (EdgeVariable n₁ n)) :
    ((section7RelabelEdgeTerm hn a b hab (c, T)).map
      (fun t : G × Finset (SourceVariable (n₁ + 1) (n - 1)) =>
        GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
          (section7EdgeRestrictionDomainEquiv hn a b hab q))).sum =
      if ∀ v ∈ T, edgeCoordinate a b q v = true then c else 0 := by
  classical
  let f : EdgeVariable n₁ n →
      Option (SourceVariable (n₁ + 1) (n - 1)) :=
    section7EdgeVariableMap (n₁ := n₁) hn a b hab
  let hf : ∀ v v' w, w ∈ f v → w ∈ f v' → v = v' := by
    exact section7EdgeVariableMap_injective hn a b hab
  by_cases hfalse : ∃ v ∈ T,
      section7EdgeVariableMap (n₁ := n₁) hn a b hab v = none
  · simp only [section7RelabelEdgeTerm, hfalse, ↓reduceIte,
      List.map_nil, List.sum_nil]
    have hcoord : ¬∀ v ∈ T, edgeCoordinate a b q v = true := by
      intro hall
      rcases hfalse with ⟨v, hvT, hv⟩
      have hvfalse := section7_edgeCoordinate_false_of_variableMap_eq_none
        hn a b hab q v (by simpa [f] using hv)
      simpa [hvfalse] using hall v hvT
    split
    · rename_i h
      exact (hcoord h).elim
    · rfl
  · simp only [section7RelabelEdgeTerm, hfalse, ↓reduceIte,
      List.map_singleton, List.sum_cons, List.sum_nil]
    have hmono := monomialEval_filterMap_of_coord_cases
      (coordinate₁ := fun _ v => edgeCoordinate a b q v)
      (coordinate₂ := sourceCoordinate)
      (section7EdgeVariableMap (n₁ := n₁) hn a b hab)
      (section7EdgeVariableMap_injective hn a b hab) c T ()
      (section7EdgeRestrictionDomainEquiv hn a b hab q)
      (fun v hv => by
        cases hmap : section7EdgeVariableMap (n₁ := n₁) hn a b hab v with
        | none => exact False.elim (hfalse ⟨v, hv, hmap⟩)
        | some w =>
            left
            refine ⟨w, rfl, ?_⟩
            have hembed : section7SourceVariableEmbed a b hab w = v :=
              section7SourceVariableEmbed_of_edgeVariableMap_mem
                hn a b hab v w (by simpa using hmap)
            simpa [hembed] using
              (section7_sourceCoordinate_edgeVariableEmbed
                hn a b hab q w).symm)
    simpa [GroupPolynomial.monomialEval] using hmono

/-- Relabeling an edge-domain polynomial preserves its value: it evaluates at the image of a
point under `section7EdgeRestrictionDomainEquiv` to the value of the original polynomial at that
point. -/
lemma eval_section7RelabelEdgePolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b)) :
    GroupPolynomial.eval (section7RelabelEdgePolynomial hn a b hab p)
        sourceCoordinate (section7EdgeRestrictionDomainEquiv hn a b hab q) =
      GroupPolynomial.eval p (edgeCoordinate a b) q := by
  classical
  cases p with
  | mk terms =>
      change
        ((terms.flatMap (section7RelabelEdgeTerm hn a b hab)).map
          (fun t : G × Finset (SourceVariable (n₁ + 1) (n - 1)) =>
            GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
              (section7EdgeRestrictionDomainEquiv hn a b hab q))).sum =
          (terms.map (fun t : G × Finset (EdgeVariable n₁ n) =>
            GroupPolynomial.monomialEval (edgeCoordinate a b)
              t.1 t.2 q)).sum
      induction terms with
      | nil => simp
      | cons t ts ih =>
          rcases t with ⟨c, T⟩
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          rw [eval_section7RelabelEdgeTerm hn a b hab q c T]
          rw [ih]
          simp [GroupPolynomial.monomialEval]

/-- Relabeling an edge-domain polynomial does not increase its degree. -/
lemma section7RelabelEdgePolynomial_hasDegreeAtMost
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) :
    (section7RelabelEdgePolynomial hn a b hab p).HasDegreeAtMost d := by
  classical
  intro t ht
  change t ∈ p.terms.flatMap (section7RelabelEdgeTerm hn a b hab) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have huDegree : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, T⟩
  dsimp [section7RelabelEdgeTerm] at htu
  let f : EdgeVariable n₁ n →
      Option (SourceVariable (n₁ + 1) (n - 1)) :=
    section7EdgeVariableMap (n₁ := n₁) hn a b hab
  let hf : ∀ v v' w, w ∈ f v → w ∈ f v' → v = v' := by
    exact section7EdgeVariableMap_injective hn a b hab
  by_cases hfalse : ∃ v ∈ T,
      section7EdgeVariableMap (n₁ := n₁) hn a b hab v = none
  · simp only [hfalse, ↓reduceIte] at htu
    simp at htu
  · simp only [hfalse, ↓reduceIte] at htu
    rcases List.mem_singleton.mp htu with rfl
    change (T.filterMap f hf).card ≤ d
    have hfilter : (T.filterMap f hf).card ≤ T.card := by
      let g : (T.filterMap f hf) → T := fun w =>
        ⟨Classical.choose ((Finset.mem_filterMap f).mp w.property),
          (Classical.choose_spec
            ((Finset.mem_filterMap f).mp w.property)).1⟩
      refine Finset.card_le_card_of_injective (f := g) ?_
      intro w w' hww'
      have hw := (Finset.mem_filterMap f).mp w.property
      have hw' := (Finset.mem_filterMap f).mp w'.property
      have hsrc : Classical.choose hw = Classical.choose hw' := by
        exact congrArg Subtype.val hww'
      have hopt : some w.1 = some w'.1 := by
        calc
          some w.1 = f (Classical.choose hw) :=
            (Classical.choose_spec hw).2.symm
          _ = f (Classical.choose hw') := by rw [hsrc]
          _ = some w'.1 := (Classical.choose_spec hw').2
      apply Subtype.ext
      exact Option.some.inj hopt
    exact hfilter.trans huDegree

/-! ### Mismatch cardinalities under the relabeling -/

/-- The number of points of the edge-restriction domain where the edge restriction of `f`
disagrees with an edge-domain polynomial equals the number of mismatches between the relabeled
function and the relabeled polynomial. -/
lemma section7EdgeMismatchCount_eq_relabelledGlobalErrorCard
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G) :
    lemma61EdgeMismatchCount (by omega) f a b hab p =
      (globalErrorSet
        (section7RelabelledEdgeRestriction hn f a b hab)
        (fun z => GroupPolynomial.eval
          (section7RelabelEdgePolynomial hn a b hab p)
          sourceCoordinate z)).card := by
  classical
  let source : Finset
      (BooleanCube n₁ ×
        (Bool × EdgeSlice (2 * n) (n - 1) a b)) :=
    Finset.univ.filter (fun q =>
      lemma61EdgeRestrictedFunction (by omega) f a b hab q ≠
        GroupPolynomial.eval p (edgeCoordinate a b) q)
  let target : Finset
      (BooleanCube (n₁ + 1) × Slice (2 * (n - 1)) (n - 1)) :=
    globalErrorSet
      (section7RelabelledEdgeRestriction hn f a b hab)
      (fun z => GroupPolynomial.eval
        (section7RelabelEdgePolynomial hn a b hab p)
        sourceCoordinate z)
  have hpred (q : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b)) :
      q ∈ source ↔
        section7EdgeRestrictionDomainEquiv hn a b hab q ∈ target := by
    simp only [source, target, Finset.mem_filter, Finset.mem_univ, true_and,
      globalErrorSet]
    rw [section7RelabelledEdgeRestriction_apply_equiv,
      eval_section7RelabelEdgePolynomial]
  let errorEquiv : {q // q ∈ source} ≃ {z // z ∈ target} :=
    Equiv.subtypeEquiv (section7EdgeRestrictionDomainEquiv hn a b hab) hpred
  have hcard := Fintype.card_congr errorEquiv
  change source.card = target.card
  simpa only [Fintype.card_coe] using hcard

/-- Conversely, the mismatch count of the relabeled function against a mixed-domain polynomial
equals the edge-domain mismatch count against its pullback. -/
lemma section7RelabelledGlobalErrorCard_eq_edgeMismatchCount_pullback
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (SourceVariable (n₁ + 1) (n - 1)) G) :
    (globalErrorSet
      (section7RelabelledEdgeRestriction hn f a b hab)
      (fun z => GroupPolynomial.eval p sourceCoordinate z)).card =
      lemma61EdgeMismatchCount (by omega) f a b hab
        (section7PullbackSourcePolynomial a b hab p) := by
  have heval (z : BooleanCube (n₁ + 1) ×
      Slice (2 * (n - 1)) (n - 1)) :
      GroupPolynomial.eval
          (section7RelabelEdgePolynomial hn a b hab
            (section7PullbackSourcePolynomial a b hab p))
          sourceCoordinate z =
        GroupPolynomial.eval p sourceCoordinate z := by
    let q := (section7EdgeRestrictionDomainEquiv hn a b hab).symm z
    calc
      GroupPolynomial.eval
          (section7RelabelEdgePolynomial hn a b hab
            (section7PullbackSourcePolynomial a b hab p))
          sourceCoordinate z =
        GroupPolynomial.eval
          (section7RelabelEdgePolynomial hn a b hab
            (section7PullbackSourcePolynomial a b hab p))
          sourceCoordinate
          (section7EdgeRestrictionDomainEquiv hn a b hab q) := by
            rw [Equiv.apply_symm_apply]
      _ = GroupPolynomial.eval
          (section7PullbackSourcePolynomial a b hab p)
          (edgeCoordinate a b) q :=
        eval_section7RelabelEdgePolynomial hn a b hab _ q
      _ = GroupPolynomial.eval p sourceCoordinate
          (section7EdgeRestrictionDomainEquiv hn a b hab q) :=
        eval_section7PullbackSourcePolynomial hn a b hab p q
      _ = GroupPolynomial.eval p sourceCoordinate z := by
        rw [Equiv.apply_symm_apply]
  rw [section7EdgeMismatchCount_eq_relabelledGlobalErrorCard
    hn f a b hab (section7PullbackSourcePolynomial a b hab p)]
  apply congrArg Finset.card
  ext z
  simp only [globalErrorSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heval z]

/-! ### Equality of the two distance minima -/

/-- The minimum edge-domain mismatch count over degree-`d` polynomials equals
`mixedFunctionErrorCard` of the relabeled function. Each inequality uses one of the two
degree-preserving polynomial transports above. -/
lemma section7EdgeDistanceMinimum_eq_mixedFunctionErrorCard
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    (lemma61EdgeDistanceCounts (by omega) d f a b hab).min'
        (lemma61EdgeDistanceCounts_nonempty (by omega) f a b hab) =
      mixedFunctionErrorCard (d := d)
        (section7RelabelledEdgeRestriction hn f a b hab) := by
  classical
  let g := section7RelabelledEdgeRestriction hn f a b hab
  apply Nat.le_antisymm
  · rcases mixedFunctionErrorCard_spec (d := d) g with
      ⟨F, ⟨p, hp, hpEval⟩, hcard⟩
    let pLocal := section7PullbackSourcePolynomial a b hab p
    have hpLocal : pLocal.HasDegreeAtMost d :=
      section7PullbackSourcePolynomial_hasDegreeAtMost a b hab p hp
    have hglobal :
        globalErrorSet g F =
          globalErrorSet g
            (fun z => GroupPolynomial.eval p sourceCoordinate z) := by
      ext z
      simp only [globalErrorSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpEval z]
    have hcount :
        lemma61EdgeMismatchCount (by omega) f a b hab pLocal =
          mixedFunctionErrorCard (d := d) g := by
      rw [← section7RelabelledGlobalErrorCard_eq_edgeMismatchCount_pullback
        hn f a b hab p]
      rw [← hglobal, hcard]
    have hcountLe :
        lemma61EdgeMismatchCount (by omega) f a b hab pLocal ≤
          Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1) a b)) := by
      unfold lemma61EdgeMismatchCount
      exact Finset.card_filter_le _ _
    have hmem :
        lemma61EdgeMismatchCount (by omega) f a b hab pLocal ∈
          lemma61EdgeDistanceCounts (by omega) d f a b hab := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr (by omega)
      · exact ⟨pLocal, hpLocal, rfl⟩
    calc
      (lemma61EdgeDistanceCounts (by omega) d f a b hab).min'
          (lemma61EdgeDistanceCounts_nonempty (by omega) f a b hab) ≤
        lemma61EdgeMismatchCount (by omega) f a b hab pLocal :=
          Finset.min'_le _ _ hmem
      _ = mixedFunctionErrorCard (d := d) g := hcount
  · rcases lemma61Edge_exists_closestPolynomial
      (d := d) (by omega) f a b hab with ⟨p, hp, hmin⟩
    let pTarget := section7RelabelEdgePolynomial hn a b hab p
    have hpTarget : pTarget.HasDegreeAtMost d :=
      section7RelabelEdgePolynomial_hasDegreeAtMost hn a b hab p hp
    let F : BooleanCube (n₁ + 1) ×
        Slice (2 * (n - 1)) (n - 1) → G :=
      fun z => GroupPolynomial.eval pTarget sourceCoordinate z
    have hF : GroupPolynomial.IsPolynomialOfDegreeAtMost
        sourceCoordinate d F :=
      ⟨pTarget, hpTarget, fun _ => rfl⟩
    have hle : mixedFunctionErrorCard (d := d) g ≤
        (globalErrorSet g F).card :=
      mixedFunctionErrorCard_min g hF
    calc
      mixedFunctionErrorCard (d := d) g ≤
          (globalErrorSet g F).card := hle
      _ = lemma61EdgeMismatchCount (by omega) f a b hab p := by
        exact (section7EdgeMismatchCount_eq_relabelledGlobalErrorCard
          hn f a b hab p).symm
      _ = (lemma61EdgeDistanceCounts (by omega) d f a b hab).min'
          (lemma61EdgeDistanceCounts_nonempty (by omega) f a b hab) := hmin

/-- The edge-restriction domain and the relabeled mixed domain have the same cardinality. -/
lemma section7EdgeRestrictionDomain_card_eq
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    Fintype.card
        (BooleanCube n₁ ×
          (Bool × EdgeSlice (2 * n) (n - 1) a b)) =
      Fintype.card
        (BooleanCube (n₁ + 1) ×
          Slice (2 * (n - 1)) (n - 1)) :=
  Fintype.card_congr (section7EdgeRestrictionDomainEquiv hn a b hab)

/-- Remark 2.4 of TR26-152 for distances: the degree-`d` distance of the edge restriction of
`f` to `{a, b}` equals the mixed-domain degree-`d` distance of its relabeling. -/
theorem section7_lemma61EdgeDegreeDistance_eq_mixedFunctionDistance
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    lemma61EdgeDegreeDistance (d := d) (by omega) f a b hab =
      (mixedFunctionDistance (d := d)
        (section7RelabelledEdgeRestriction hn f a b hab) : ℝ) := by
  unfold lemma61EdgeDegreeDistance mixedFunctionDistance
  dsimp
  rw [section7EdgeDistanceMinimum_eq_mixedFunctionErrorCard hn f a b hab,
    section7EdgeRestrictionDomain_card_eq hn a b hab]
  simp

end

end Slice.LowDegreeTest
