import Slice.LowDegreeTest.Basic

/-!
# Polynomials with coefficients in an abelian group

`GroupPolynomial ι G` is a multilinear polynomial in Boolean variables indexed by `ι`, with
coefficients in an abelian group `G`, given as a list of terms (coefficient, support). It is
evaluated through a coordinate function `X → ι → Bool`, so the same polynomial can be read on
the cube, the slice, or a mixed domain. The file proves that restricting to an edge preserves
degree (`isPolynomialOfDegreeAtMost_edgeRestriction`) and that an edge polynomial extends to an
ambient polynomial agreeing with it on the edge domain (`exists_ambientPolynomial_agrees_on_edge`).
-/

namespace Slice.LowDegreeTest



/-- A polynomial in Boolean variables indexed by `ι` with coefficients in the abelian group `G`,
given as a list of terms `(c, S)`, each standing for the monomial `c · ∏_{i ∈ S} x_i`. -/
structure GroupPolynomial (ι G : Type*) [AddCommGroup G] where
  terms : List (G × Finset ι)

namespace GroupPolynomial

/-- The value at `x` of the monomial `c · ∏_{i ∈ S} x_i`, where the variables are read through
`coordinate x`: it is `c` if every variable in `S` is true at `x`, and `0` otherwise. -/
noncomputable def monomialEval {X ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (coordinate : X → ι → Bool) (c : G) (S : Finset ι) (x : X) : G :=
  if ∀ i ∈ S, coordinate x i = true then c else 0

/-- The value of the polynomial `p` at `x`, the sum of its monomials read through
`coordinate`. -/
noncomputable def eval {X ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (p : GroupPolynomial ι G) (coordinate : X → ι → Bool) (x : X) : G :=
  (p.terms.map fun t => monomialEval coordinate t.1 t.2 x).sum

/-- Every term of `p` has support of size at most `d`. -/
def HasDegreeAtMost {ι G : Type*} [AddCommGroup G]
    (p : GroupPolynomial ι G) (d : ℕ) : Prop :=
  ∀ t ∈ p.terms, t.2.card ≤ d

/-- `f : X → G` is represented, through the variable reading `coordinate`, by some polynomial
of degree at most `d`. -/
def IsPolynomialOfDegreeAtMost {X ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (coordinate : X → ι → Bool) (d : ℕ) (f : X → G) : Prop :=
  ∃ p : GroupPolynomial ι G, p.HasDegreeAtMost d ∧ ∀ x, p.eval coordinate x = f x

end GroupPolynomial

/-- Variables of the source domain `BooleanCube n₁ × Slice (2 * n₀) _`: the `n₁` cube
coordinates followed by the `2 * n₀` slice coordinates. -/
abbrev SourceVariable (n₁ n₀ : ℕ) := Fin n₁ ⊕ Fin (2 * n₀)

/-- Variables of the edge domain `BooleanCube n₁ × (Bool × EdgeSlice (2 * n₀) _ i j)`: the cube
coordinates, the edge bit (`Unit`), and the `2 * n₀` slice coordinates (of which the two edge
endpoints are always false). -/
abbrev EdgeVariable (n₁ n₀ : ℕ) := Fin n₁ ⊕ (Unit ⊕ Fin (2 * n₀))

/-- Reading of the source variables at a point of `BooleanCube n₁ × Slice (2 * n₀) r`: cube
coordinates as given, and slice coordinate `k` true iff `k` is in the slice point. -/
def sourceCoordinate {n₁ n₀ r : ℕ}
    (p : BooleanCube n₁ × Slice (2 * n₀) r) : SourceVariable n₁ n₀ → Bool :=
  Sum.elim p.1 (fun k => if k ∈ p.2.1 then true else false)

/-- Reading of the edge variables at a point `(x, (b, y))` of the edge domain: cube coordinates
from `x`, the edge bit is `b`, and slice coordinate `k` is true iff `k ∈ y`. -/
def edgeCoordinate {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀))
    (p : BooleanCube n₁ × (Bool × EdgeSlice (2 * n₀) r i j)) :
    EdgeVariable n₁ n₀ → Bool :=
  Sum.elim p.1 (fun v =>
    Sum.elim (fun _ => p.2.1) (fun k => if k ∈ p.2.2.1 then true else false) v)

/-- Renaming of source variables into edge variables: both edge endpoints `i` and `j` go to the
edge bit, every other variable to itself. -/
def edgeVariableMap {n₁ n₀ : ℕ} (i j : Fin (2 * n₀)) :
    SourceVariable n₁ n₀ → EdgeVariable n₁ n₀ :=
  Sum.elim Sum.inl (fun k =>
    if k = i ∨ k = j then Sum.inr (Sum.inl ()) else Sum.inr (Sum.inr k))

/-- The edge-bit variable among the edge variables. -/
def edgeBitVariable {n₁ n₀ : ℕ} : EdgeVariable n₁ n₀ := Sum.inr (Sum.inl ())

/-- The image of a source support under `edgeVariableMap i j`. -/
def edgeMappedSupport {n₁ n₀ : ℕ} (i j : Fin (2 * n₀))
    (S : Finset (SourceVariable n₁ n₀)) : Finset (EdgeVariable n₁ n₀) :=
  S.image (edgeVariableMap i j)

lemma edgeMappedSupport_erase_bit_eq_erase_right_image {n₁ n₀ : ℕ}
    (i j : Fin (2 * n₀)) (S : Finset (SourceVariable n₁ n₀))
    (hi : Sum.inr i ∉ S) :
    (edgeMappedSupport i j S).erase (edgeBitVariable (n₁ := n₁) (n₀ := n₀)) =
      edgeMappedSupport i j (S.erase (Sum.inr j)) := by
  ext v
  constructor
  · intro hv
    have hv_ne : v ≠ edgeBitVariable (n₁ := n₁) (n₀ := n₀) :=
      (Finset.mem_erase.mp hv).1
    have hv_image : v ∈ edgeMappedSupport i j S := (Finset.mem_erase.mp hv).2
    rcases Finset.mem_image.mp hv_image with ⟨w, hw, hmap⟩
    have hw_ne : w ≠ Sum.inr j := by
      intro hwj
      subst w
      apply hv_ne
      simpa [edgeMappedSupport, edgeVariableMap, edgeBitVariable] using hmap.symm
    apply Finset.mem_image.mpr
    exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne, hw⟩, hmap⟩
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, hmap⟩
    apply Finset.mem_erase.mpr
    constructor
    · intro hv_bit
      have hw_ne : w ≠ Sum.inr j := (Finset.mem_erase.mp hw).1
      have hw_mem : w ∈ S := (Finset.mem_erase.mp hw).2
      have hmap_bit : edgeVariableMap i j w =
          edgeBitVariable (n₁ := n₁) (n₀ := n₀) := hmap.trans hv_bit
      cases w with
      | inl a =>
          cases hmap_bit
      | inr k =>
          by_cases hki : k = i
          · subst k
            exact hi hw_mem
          · by_cases hkj : k = j
            · exact hw_ne (by simp [hkj])
            · have hcontr :
                  (Sum.inr (Sum.inr k) : EdgeVariable n₁ n₀) =
                    edgeBitVariable (n₁ := n₁) (n₀ := n₀) := by
                simpa [edgeVariableMap, hki, hkj] using hmap_bit
              cases hcontr
    · exact Finset.mem_image.mpr ⟨w, (Finset.mem_erase.mp hw).2, hmap⟩

lemma edgeMappedSupport_eq_insert_bit_erase_right_image {n₁ n₀ : ℕ}
    (i j : Fin (2 * n₀)) (S : Finset (SourceVariable n₁ n₀))
    (hi : Sum.inr i ∉ S) (hj : Sum.inr j ∈ S) :
    edgeMappedSupport i j S =
      insert (edgeBitVariable (n₁ := n₁) (n₀ := n₀))
        (edgeMappedSupport i j (S.erase (Sum.inr j))) := by
  have hbit : edgeBitVariable (n₁ := n₁) (n₀ := n₀) ∈ edgeMappedSupport i j S := by
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr j, hj, ?_⟩
    simp [edgeVariableMap, edgeBitVariable]
  have herase := edgeMappedSupport_erase_bit_eq_erase_right_image i j S hi
  rw [← herase]
  exact (Finset.insert_erase hbit).symm

lemma edge_source_coordinate_left {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀))
    (hij : i ≠ j) (x : BooleanCube n₁) (b : Bool)
    (y : EdgeSlice (2 * n₀) r i j) :
    sourceCoordinate (x, edgeCompletion i j hij b y) (Sum.inr i) = b := by
  change (if i ∈ (edgeCompletion i j hij b y).1 then true else false) = b
  simp only [edgeCompletion_mem_left_iff]
  cases b <;> simp

lemma edge_source_coordinate_right_true_iff {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀))
    (hij : i ≠ j) (x : BooleanCube n₁) (b : Bool)
    (y : EdgeSlice (2 * n₀) r i j) :
    sourceCoordinate (x, edgeCompletion i j hij b y) (Sum.inr j) = true ↔ b = false := by
  change (if j ∈ (edgeCompletion i j hij b y).1 then true else false) = true ↔ b = false
  simp only [edgeCompletion_mem_right_iff]
  cases b <;> simp

lemma sourceCoordinate_eq_edgeCoordinate_map_of_not_right
    {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (S : Finset (SourceVariable n₁ n₀)) (hj : Sum.inr j ∉ S) :
    ∀ v ∈ S,
      sourceCoordinate (x, edgeCompletion i j hij b y) v =
        edgeCoordinate i j (x, (b, y)) (edgeVariableMap i j v) := by
  intro v hv
  cases v with
  | inl a =>
      rfl
  | inr k =>
      by_cases hki : k = i
      · subst k
        have hmap : edgeVariableMap i j (Sum.inr i : SourceVariable n₁ n₀) =
            Sum.inr (Sum.inl () : Unit ⊕ Fin (2 * n₀)) := by
          simp [edgeVariableMap, hij]
        rw [hmap]
        change (if i ∈ (edgeCompletion i j hij b y).1 then true else false) = b
        simp only [edgeCompletion_mem_left_iff]
        cases b <;> simp
      · have hkj : k ≠ j := by
          intro hkj
          apply hj
          simpa [hkj] using hv
        have hmem := edgeCompletion_mem_residual_iff i j hij b y hki hkj
        have hmap : edgeVariableMap i j (Sum.inr k : SourceVariable n₁ n₀) =
            Sum.inr (Sum.inr k : Unit ⊕ Fin (2 * n₀)) := by
          simp [edgeVariableMap, hki, hkj]
        rw [hmap]
        change (if k ∈ (edgeCompletion i j hij b y).1 then true else false) =
          (if k ∈ y.1 then true else false)
        simp only [hmem]

lemma monomialEval_image_of_coord_eq {X Y ι κ G : Type*} [AddCommGroup G]
    [DecidableEq ι] [DecidableEq κ] (coordinate₁ : X → ι → Bool)
    (coordinate₂ : Y → κ → Bool) (map : ι → κ) (c : G) (S : Finset ι)
    (x : X) (y : Y) (hcoord : ∀ v ∈ S, coordinate₁ x v = coordinate₂ y (map v)) :
    GroupPolynomial.monomialEval coordinate₂ c (S.image map) y =
      GroupPolynomial.monomialEval coordinate₁ c S x := by
  have hall_iff :
      (∀ v ∈ S, coordinate₁ x v = true) ↔
        (∀ w ∈ S.image map, coordinate₂ y w = true) := by
    constructor
    · intro h w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      rw [← hcoord v hv]
      exact h v hv
    · intro h v hv
      rw [hcoord v hv]
      exact h (map v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  simp [GroupPolynomial.monomialEval, hall_iff]

lemma monomialEval_insert {X ι G : Type*} [AddCommGroup G]
    [DecidableEq ι] (coordinate : X → ι → Bool) (c : G) (a : ι)
    (R : Finset ι) (x : X) :
    GroupPolynomial.monomialEval coordinate c (insert a R) x =
      if coordinate x a = true then GroupPolynomial.monomialEval coordinate c R x else 0 := by
  by_cases hcoord : coordinate x a = true
  · simp [GroupPolynomial.monomialEval, hcoord]
  · simp [GroupPolynomial.monomialEval, hcoord]

lemma monomialEval_neg {X ι G : Type*} [AddCommGroup G]
    [DecidableEq ι] (coordinate : X → ι → Bool) (c : G)
    (S : Finset ι) (x : X) :
    GroupPolynomial.monomialEval coordinate (-c) S x =
      -GroupPolynomial.monomialEval coordinate c S x := by
  unfold GroupPolynomial.monomialEval
  split <;> simp_all

/-- Substitution of the edge restriction into one source term `c · ∏_{S} x`. On the edge domain
`x_i = b` and `x_j = 1 - b`, so a term containing both endpoints vanishes, a term containing only
`x_i` becomes the same term with `x_i` replaced by the edge bit, and a term containing only `x_j`
becomes `c · m - c · b · m`, where `m` is the product of its other variables. -/
def edgeSubstituteTerm {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (t : G × Finset (SourceVariable n₁ n₀)) :
    List (G × Finset (EdgeVariable n₁ n₀)) :=
  let S := t.2
  let mapped := edgeMappedSupport i j S
  if Sum.inr i ∈ S ∧ Sum.inr j ∈ S then
    []
  else if Sum.inr i ∈ S then
    [(t.1, mapped)]
  else if Sum.inr j ∈ S then
    [(t.1, mapped.erase (edgeBitVariable (n₁ := n₁) (n₀ := n₀))),
      (-t.1, mapped)]
  else
    [(t.1, mapped)]

lemma eval_edgeSubstituteTerm_of_right_only {n₁ n₀ r : ℕ} {G : Type*}
    [AddCommGroup G] (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (c : G) (S : Finset (SourceVariable n₁ n₀))
    (hi : Sum.inr i ∉ S) (hj : Sum.inr j ∈ S) :
    ((edgeSubstituteTerm i j (c, S)).map
      (fun t : G × Finset (EdgeVariable n₁ n₀) =>
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, (b, y)))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, edgeCompletion i j hij b y) := by
  let S₀ := S.erase (Sum.inr j)
  have hS : S = insert (Sum.inr j) S₀ := by
    exact (Finset.insert_erase hj).symm
  have hS₀j : Sum.inr j ∉ S₀ := by
    simp [S₀]
  have hcoord := sourceCoordinate_eq_edgeCoordinate_map_of_not_right
    (i := i) (j := j) hij x b y S₀ hS₀j
  have hmono0 := monomialEval_image_of_coord_eq
    (coordinate₁ := sourceCoordinate) (coordinate₂ := edgeCoordinate i j)
    (map := edgeVariableMap i j) c S₀
    (x, edgeCompletion i j hij b y) (x, (b, y)) hcoord
  have herase := edgeMappedSupport_erase_bit_eq_erase_right_image i j S hi
  have hbase :
      GroupPolynomial.monomialEval (edgeCoordinate i j) c
          ((edgeMappedSupport i j S).erase (edgeBitVariable (n₁ := n₁) (n₀ := n₀)))
        (x, (b, y)) =
      GroupPolynomial.monomialEval sourceCoordinate c S₀
        (x, edgeCompletion i j hij b y) := by
    rw [herase]
    simpa only [edgeMappedSupport] using hmono0
  have hsupport := edgeMappedSupport_eq_insert_bit_erase_right_image i j S hi hj
  have hmono0' :
      GroupPolynomial.monomialEval (edgeCoordinate i j) c
          (edgeMappedSupport i j S₀) (x, (b, y)) =
        GroupPolynomial.monomialEval sourceCoordinate c S₀
          (x, edgeCompletion i j hij b y) := by
    simpa only [edgeMappedSupport] using hmono0
  have hneg0 := monomialEval_neg (edgeCoordinate i j) c
    (edgeMappedSupport i j S₀) (x, (b, y))
  have hfull :
      GroupPolynomial.monomialEval (edgeCoordinate i j) (-c)
          (edgeMappedSupport i j S) (x, (b, y)) =
        if b = true then
          -GroupPolynomial.monomialEval sourceCoordinate c S₀
            (x, edgeCompletion i j hij b y)
        else 0 := by
    rw [hsupport, monomialEval_insert]
    have hbitcoord : edgeCoordinate i j (x, (b, y))
        (edgeBitVariable (n₁ := n₁) (n₀ := n₀)) = b := by
      rfl
    rw [hbitcoord]
    rw [hneg0, hmono0']
  have hsource :
      GroupPolynomial.monomialEval sourceCoordinate c S
          (x, edgeCompletion i j hij b y) =
        if b = false then
          GroupPolynomial.monomialEval sourceCoordinate c S₀
            (x, edgeCompletion i j hij b y)
        else 0 := by
    rw [hS, monomialEval_insert]
    simp only [edge_source_coordinate_right_true_iff]
  have hterm : edgeSubstituteTerm i j (c, S) =
      [(c, (edgeMappedSupport i j S).erase
          (edgeBitVariable (n₁ := n₁) (n₀ := n₀))),
        (-c, edgeMappedSupport i j S)] := by
    simp [edgeSubstituteTerm, hi, hj]
  rw [hterm]
  simp only [List.map_cons, List.sum_cons]
  rw [hbase, hfull, hsource]
  cases b <;> simp

lemma eval_edgeSubstituteTerm_of_both_endpoints {n₁ n₀ r : ℕ} {G : Type*}
    [AddCommGroup G] (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (c : G) (S : Finset (SourceVariable n₁ n₀))
    (hi : Sum.inr i ∈ S) (hj : Sum.inr j ∈ S) :
    ((edgeSubstituteTerm i j (c, S)).map
      (fun t : G × Finset (EdgeVariable n₁ n₀) =>
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, (b, y)))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, edgeCompletion i j hij b y) := by
  have hnot : ¬(∀ v ∈ S,
      sourceCoordinate (x, edgeCompletion i j hij b y) v = true) := by
    intro hall
    have hil := hall (Sum.inr i) hi
    have hjl := hall (Sum.inr j) hj
    have hbtrue : b = true := by
      simpa [edge_source_coordinate_left i j hij x b y] using hil
    have hbfalse : b = false :=
      (edge_source_coordinate_right_true_iff i j hij x b y).mp hjl
    cases b <;> simp_all
  have hzero :
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, edgeCompletion i j hij b y) = 0 := by
    unfold GroupPolynomial.monomialEval
    split
    · rename_i h
      exact (hnot h).elim
    · rfl
  have hterm : edgeSubstituteTerm i j (c, S) = [] := by
    simp [edgeSubstituteTerm, hi, hj]
  rw [hterm]
  simp only [List.map_nil, List.sum_nil]
  exact hzero.symm

lemma eval_edgeSubstituteTerm_of_not_right {n₁ n₀ r : ℕ} {G : Type*}
    [AddCommGroup G] (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (c : G) (S : Finset (SourceVariable n₁ n₀))
    (hj : Sum.inr j ∉ S) :
    ((edgeSubstituteTerm i j (c, S)).map
      (fun t : G × Finset (EdgeVariable n₁ n₀) =>
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, (b, y)))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, edgeCompletion i j hij b y) := by
  have hcoord := sourceCoordinate_eq_edgeCoordinate_map_of_not_right
    (i := i) (j := j) hij x b y S hj
  have hmono := monomialEval_image_of_coord_eq
    (coordinate₁ := sourceCoordinate) (coordinate₂ := edgeCoordinate i j)
    (map := edgeVariableMap i j) c S
    (x, edgeCompletion i j hij b y) (x, (b, y)) hcoord
  have hterm : edgeSubstituteTerm i j (c, S) =
      [(c, edgeMappedSupport i j S)] := by
    simp [edgeSubstituteTerm, hj]
  rw [hterm]
  simpa only [List.map_singleton, List.sum_cons, List.sum_nil, edgeMappedSupport,
    add_zero] using hmono

lemma eval_edgeSubstituteTerm {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (c : G) (S : Finset (SourceVariable n₁ n₀)) :
    ((edgeSubstituteTerm i j (c, S)).map
      (fun t : G × Finset (EdgeVariable n₁ n₀) =>
        GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, (b, y)))).sum =
      GroupPolynomial.monomialEval sourceCoordinate c S
        (x, edgeCompletion i j hij b y) := by
  by_cases hi : Sum.inr i ∈ S
  · by_cases hj : Sum.inr j ∈ S
    · exact eval_edgeSubstituteTerm_of_both_endpoints i j hij x b y c S hi hj
    · exact eval_edgeSubstituteTerm_of_not_right i j hij x b y c S hj
  · by_cases hj : Sum.inr j ∈ S
    · exact eval_edgeSubstituteTerm_of_right_only i j hij x b y c S hi hj
    · exact eval_edgeSubstituteTerm_of_not_right i j hij x b y c S hj

/-- Termwise substitution `edgeSubstituteTerm i j` applied to a source polynomial; it computes
the edge restriction of `p` and does not increase degree. -/
def edgeSubstitutePolynomial {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    GroupPolynomial (EdgeVariable n₁ n₀) G :=
  ⟨p.terms.flatMap (edgeSubstituteTerm i j)⟩

lemma eval_edgeSubstitutePolynomial {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    [DecidableEq (SourceVariable n₁ n₀)] [DecidableEq (EdgeVariable n₁ n₀)]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    GroupPolynomial.eval (edgeSubstitutePolynomial i j p) (edgeCoordinate i j) (x, (b, y)) =
      GroupPolynomial.eval p sourceCoordinate (x, edgeCompletion i j hij b y) := by
  have hlist : ∀ terms : List (G × Finset (SourceVariable n₁ n₀)),
      ((terms.flatMap (edgeSubstituteTerm i j)).map
        (fun t : G × Finset (EdgeVariable n₁ n₀) =>
          GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2 (x, (b, y)))).sum =
        (terms.map (fun t : G × Finset (SourceVariable n₁ n₀) =>
          GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
            (x, edgeCompletion i j hij b y))).sum := by
    intro terms
    induction terms with
    | nil => simp
    | cons t ts ih =>
        rcases t with ⟨c, S⟩
        have hterm :
            ((edgeSubstituteTerm i j (c, S)).map
              (fun t : G × Finset (EdgeVariable n₁ n₀) =>
                GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2
                  (x, (b, y)))).sum =
              GroupPolynomial.monomialEval sourceCoordinate c S
                (x, edgeCompletion i j hij b y) :=
          eval_edgeSubstituteTerm i j hij x b y c S
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
        rw [hterm]
        rw [ih]
  simpa only [GroupPolynomial.eval, edgeSubstitutePolynomial] using hlist p.terms

lemma card_edgeMappedSupport_le {n₁ n₀ : ℕ} (i j : Fin (2 * n₀))
    (S : Finset (SourceVariable n₁ n₀)) :
    (edgeMappedSupport i j S).card ≤ S.card := by
  exact Finset.card_image_le

lemma card_edgeMappedSupport_erase_le {n₁ n₀ : ℕ} (i j : Fin (2 * n₀))
    (S : Finset (SourceVariable n₁ n₀)) :
    ((edgeMappedSupport i j S).erase (edgeBitVariable (n₁ := n₁) (n₀ := n₀))).card ≤ S.card := by
  exact (Finset.card_erase_le.trans (card_edgeMappedSupport_le i j S))

lemma hasDegreeAtMost_edgeSubstitutePolynomial {n₁ n₀ d : ℕ} {G : Type*}
    [AddCommGroup G] (i j : Fin (2 * n₀))
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (edgeSubstitutePolynomial i j p).HasDegreeAtMost d := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have hu_deg : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  dsimp [edgeSubstituteTerm] at htu
  split at htu
  · simp at htu
  · split at htu
    · simp at htu
      rcases htu with rfl
      exact (card_edgeMappedSupport_le i j S).trans hu_deg
    · split at htu
      · simp at htu
        rcases htu with rfl | rfl
        · exact (card_edgeMappedSupport_erase_le i j S).trans hu_deg
        · exact (card_edgeMappedSupport_le i j S).trans hu_deg
      · simp at htu
        rcases htu with rfl
        exact (card_edgeMappedSupport_le i j S).trans hu_deg

/-- Restricting a degree-`≤ d` function on `BooleanCube n₁ × Slice (2 * n₀) (r + 1)` to an edge
`{i, j}` gives a degree-`≤ d` function on the edge domain `BooleanCube n₁ × (Bool × EdgeSlice)`. -/
theorem isPolynomialOfDegreeAtMost_edgeRestriction
    {n₁ n₀ r d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (f : BooleanCube n₁ → Slice (2 * n₀) (r + 1) → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (hrepr : ∀ z : BooleanCube n₁ × Slice (2 * n₀) (r + 1),
      GroupPolynomial.eval p sourceCoordinate z = f z.1 z.2) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost (edgeCoordinate i j) d
      (fun q : BooleanCube n₁ × (Bool × EdgeSlice (2 * n₀) r i j) =>
        edgeRestriction f i j hij q.1 q.2) := by
  refine ⟨edgeSubstitutePolynomial i j p,
    hasDegreeAtMost_edgeSubstitutePolynomial i j p hp, ?_⟩
  intro q
  rcases q with ⟨x, b, y⟩
  calc
    GroupPolynomial.eval (edgeSubstitutePolynomial i j p) (edgeCoordinate i j)
        (x, (b, y)) =
        GroupPolynomial.eval p sourceCoordinate
          (x, edgeCompletion i j hij b y) :=
      eval_edgeSubstitutePolynomial i j hij x b y p
    _ = f x (edgeCompletion i j hij b y) := hrepr _
    _ = edgeRestriction f i j hij x (b, y) := by rfl

/-! ### Extending an edge polynomial to ambient variables

The proof of TR26-152 Lemma 6.2 represents each local edge polynomial by an
ambient polynomial before applying the polynomial gluing theorem.  The two
residual endpoint coordinates are identically false on the edge
domain, so terms containing either coordinate can be discarded.  On every
remaining term, the edge bit is renamed to the left ambient endpoint and all
other variables keep their coordinates.
-/

/-- Renaming of edge variables into source variables: the edge bit goes to the left endpoint
`i`, every other variable to itself. -/
def edgeAmbientVariableMap {n₁ n₀ : ℕ} (i : Fin (2 * n₀)) :
    EdgeVariable n₁ n₀ → SourceVariable n₁ n₀ :=
  Sum.elim Sum.inl (Sum.elim (fun _ => Sum.inr i) Sum.inr)

/-- One edge term transported to the source variables: discarded if it contains a residual
endpoint coordinate `i` or `j` (these are false on the edge domain), and otherwise renamed by
`edgeAmbientVariableMap i`. -/
def edgeAmbientTerm {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (t : G × Finset (EdgeVariable n₁ n₀)) :
    List (G × Finset (SourceVariable n₁ n₀)) :=
  if Sum.inr (Sum.inr i) ∈ t.2 ∨ Sum.inr (Sum.inr j) ∈ t.2 then
    []
  else
    [(t.1, t.2.image (edgeAmbientVariableMap i))]

lemma edgeCoordinate_tail_left_eq_false
    {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀))
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j) :
    edgeCoordinate i j (x, (b, y))
      (Sum.inr (Sum.inr i) : EdgeVariable n₁ n₀) = false := by
  change (if i ∈ y.1 then true else false) = false
  have hi : i ∉ y.1 := by
    intro him
    have hiCarrier := y.2.1 him
    simp [edgeCarrier] at hiCarrier
  simp [hi]

lemma edgeCoordinate_tail_right_eq_false
    {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀))
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j) :
    edgeCoordinate i j (x, (b, y))
      (Sum.inr (Sum.inr j) : EdgeVariable n₁ n₀) = false := by
  change (if j ∈ y.1 then true else false) = false
  have hj : j ∉ y.1 := by
    intro hjm
    have hjCarrier := y.2.1 hjm
    simp [edgeCarrier] at hjCarrier
  simp [hj]

lemma sourceCoordinate_eq_edgeCoordinate_ambientMap
    {n₁ n₀ r : ℕ} (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (S : Finset (EdgeVariable n₁ n₀))
    (hi : Sum.inr (Sum.inr i) ∉ S)
    (hj : Sum.inr (Sum.inr j) ∉ S) :
    ∀ v ∈ S,
      edgeCoordinate i j (x, (b, y)) v =
        sourceCoordinate (x, edgeCompletion i j hij b y)
          (edgeAmbientVariableMap i v) := by
  intro v hv
  cases v with
  | inl a =>
      rfl
  | inr v =>
      cases v with
      | inl u =>
          cases u
          exact (edge_source_coordinate_left i j hij x b y).symm
      | inr k =>
          have hki : k ≠ i := by
            intro h
            subst k
            exact hi hv
          have hkj : k ≠ j := by
            intro h
            subst k
            exact hj hv
          have hmem := edgeCompletion_mem_residual_iff i j hij b y hki hkj
          change (if k ∈ y.1 then true else false) =
            (if k ∈ (edgeCompletion i j hij b y).1 then true else false)
          simp only [hmem]

lemma eval_edgeAmbientTerm
    {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (c : G) (S : Finset (EdgeVariable n₁ n₀)) :
    ((edgeAmbientTerm i j (c, S)).map
      (fun t : G × Finset (SourceVariable n₁ n₀) =>
        GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
          (x, edgeCompletion i j hij b y))).sum =
      GroupPolynomial.monomialEval (edgeCoordinate i j) c S (x, (b, y)) := by
  by_cases hbad :
      Sum.inr (Sum.inr i) ∈ S ∨ Sum.inr (Sum.inr j) ∈ S
  · have hzero :
        GroupPolynomial.monomialEval (edgeCoordinate i j) c S (x, (b, y)) = 0 := by
      unfold GroupPolynomial.monomialEval
      split
      · rename_i hall
        rcases hbad with hi | hj
        · have hfalse := hall (Sum.inr (Sum.inr i)) hi
          rw [edgeCoordinate_tail_left_eq_false] at hfalse
          simp at hfalse
        · have hfalse := hall (Sum.inr (Sum.inr j)) hj
          rw [edgeCoordinate_tail_right_eq_false] at hfalse
          simp at hfalse
      · rfl
    simp [edgeAmbientTerm, hbad, hzero]
  · have hi : Sum.inr (Sum.inr i) ∉ S := fun h => hbad (Or.inl h)
    have hj : Sum.inr (Sum.inr j) ∉ S := fun h => hbad (Or.inr h)
    have hcoord := sourceCoordinate_eq_edgeCoordinate_ambientMap
      i j hij x b y S hi hj
    have hmono := monomialEval_image_of_coord_eq
      (coordinate₁ := edgeCoordinate i j) (coordinate₂ := sourceCoordinate)
      (map := edgeAmbientVariableMap i) c S
      (x, (b, y)) (x, edgeCompletion i j hij b y) hcoord
    simpa [edgeAmbientTerm, hbad] using hmono

/-- Termwise transport `edgeAmbientTerm i j` of an edge polynomial to the source variables. -/
def edgeAmbientPolynomial {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    GroupPolynomial (SourceVariable n₁ n₀) G :=
  ⟨p.terms.flatMap (edgeAmbientTerm i j)⟩

lemma eval_edgeAmbientPolynomial
    {n₁ n₀ r : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G) :
    GroupPolynomial.eval (edgeAmbientPolynomial i j p) sourceCoordinate
        (x, edgeCompletion i j hij b y) =
      GroupPolynomial.eval p (edgeCoordinate i j) (x, (b, y)) := by
  have hlist : ∀ terms : List (G × Finset (EdgeVariable n₁ n₀)),
      ((terms.flatMap (edgeAmbientTerm i j)).map
        (fun t : G × Finset (SourceVariable n₁ n₀) =>
          GroupPolynomial.monomialEval sourceCoordinate t.1 t.2
            (x, edgeCompletion i j hij b y))).sum =
        (terms.map (fun t : G × Finset (EdgeVariable n₁ n₀) =>
          GroupPolynomial.monomialEval (edgeCoordinate i j) t.1 t.2
            (x, (b, y)))).sum := by
    intro terms
    induction terms with
    | nil => simp
    | cons t ts ih =>
        rcases t with ⟨c, S⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
        rw [eval_edgeAmbientTerm i j hij x b y c S, ih]
  simpa only [GroupPolynomial.eval, edgeAmbientPolynomial] using hlist p.terms

lemma hasDegreeAtMost_edgeAmbientPolynomial
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    (edgeAmbientPolynomial i j p).HasDegreeAtMost d := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have huDegree : u.2.card ≤ d := hp u hu
  rcases u with ⟨c, S⟩
  dsimp [edgeAmbientTerm] at htu
  split at htu
  · simp at htu
  · simp at htu
    rcases htu with rfl
    exact Finset.card_image_le.trans huDegree

/-- Every degree-`≤ d` polynomial in the edge variables is matched, on the edge domain, by a
degree-`≤ d` polynomial in the source variables: its value at the completion
`(x, edgeCompletion i j hij b y)` equals the edge polynomial's value at `(x, (b, y))`. This is
the local-to-ambient polynomial step in the proof of TR26-152 Lemma 6.2. -/
theorem exists_ambientPolynomial_agrees_on_edge
    {n₁ n₀ r d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin (2 * n₀)) (hij : i ≠ j)
    (p : GroupPolynomial (EdgeVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ R : GroupPolynomial (SourceVariable n₁ n₀) G,
      R.HasDegreeAtMost d ∧
        ∀ (x : BooleanCube n₁) (b : Bool) (y : EdgeSlice (2 * n₀) r i j),
          GroupPolynomial.eval R sourceCoordinate
              (x, edgeCompletion i j hij b y) =
            GroupPolynomial.eval p (edgeCoordinate i j) (x, (b, y)) := by
  refine ⟨edgeAmbientPolynomial i j p,
    hasDegreeAtMost_edgeAmbientPolynomial i j p hp, ?_⟩
  intro x b y
  exact eval_edgeAmbientPolynomial i j hij x b y p

end Slice.LowDegreeTest
