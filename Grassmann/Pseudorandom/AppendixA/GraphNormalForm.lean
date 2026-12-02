import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Graph normal forms in product spaces

Appendix A.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), repeatedly splits a subspace of a direct sum into
coordinate-only vectors and mixed vectors of the form `a + b`.  After choosing
one coordinate as primary, the mixed part is a graph.  This file proves the
basic algebra for that graph piece: the lift `a ↦ (a, L a)` is injective,
preserves linear independence, and maps spans onto the graph submodule; the same holds for the
reverse lift `b ↦ (L b, b)`. It also defines the coordinate projections of a product submodule
`C` and their ranges, and shows that `C` is a graph (reverse graph) when its first (second)
projection is onto and `C` meets the other coordinate axis trivially.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y z

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y}
variable [Ring R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/-- The graph lift `a ↦ (a, L a)` of a linear map `L : A → B`. -/
def graphLift (L : A →ₗ[R] B) : A →ₗ[R] A × B :=
  LinearMap.id.prod L

@[simp] theorem graphLift_apply (L : A →ₗ[R] B) (a : A) :
    graphLift L a = (a, L a) :=
  rfl

@[simp] theorem fst_comp_graphLift (L : A →ₗ[R] B) :
    (LinearMap.fst R A B).comp (graphLift L) = LinearMap.id :=
  rfl

@[simp] theorem snd_comp_graphLift (L : A →ₗ[R] B) :
    (LinearMap.snd R A B).comp (graphLift L) = L :=
  rfl

/-- The graph lift is injective because its first coordinate is the identity. -/
theorem graphLift_injective (L : A →ₗ[R] B) :
    Function.Injective (graphLift L) := by
  intro a a' h
  exact congrArg Prod.fst h

/-- The graph lift has trivial kernel. -/
@[simp] theorem ker_graphLift (L : A →ₗ[R] B) :
    LinearMap.ker (graphLift L) = ⊥ := by
  ext a
  constructor
  · intro ha
    exact congrArg Prod.fst ha
  · intro ha
    rw [Submodule.mem_bot] at ha
    rw [ha]
    simp

/-- Lifting a linearly independent family into a graph preserves independence. -/
theorem linearIndependent_graphLift (L : A →ₗ[R] B) {u : ι → A}
    (hu : LinearIndependent R u) :
    LinearIndependent R (fun i => graphLift L (u i)) := by
  simpa [Function.comp_def] using
    LinearIndependent.map (R := R) (v := u) hu (f := graphLift L) (by
      rw [ker_graphLift]
      exact disjoint_bot_right)

/--
Pure left vectors in the kernel of `L` and mixed graph vectors are independent
whenever their first-coordinate vectors are independent.
-/
theorem linearIndependent_inl_graphLift_sum_of_map_eq_zero (L : A →ₗ[R] B)
    {a : κ → A} {u : ι → A} (ha : ∀ k, L (a k) = 0)
    (hau : LinearIndependent R (Sum.elim a u)) :
    LinearIndependent R
      (Sum.elim (fun k => LinearMap.inl R A B (a k)) (fun i => graphLift L (u i))) := by
  have hgraph : LinearIndependent R (fun s : κ ⊕ ι => graphLift L (Sum.elim a u s)) :=
    linearIndependent_graphLift L hau
  have hfun :
      Sum.elim (fun k => LinearMap.inl R A B (a k)) (fun i => graphLift L (u i)) =
        (fun s : κ ⊕ ι => graphLift L (Sum.elim a u s)) := by
    funext s
    cases s with
    | inl k =>
        simp [ha k]
    | inr i =>
        rfl
  rwa [hfun]

/-- The right coordinate inclusion preserves linear independence. -/
theorem linearIndependent_inr {b : κ → B} (hb : LinearIndependent R b) :
    LinearIndependent R (fun k => LinearMap.inr R A B (b k)) := by
  have hker : LinearMap.ker (LinearMap.inr R A B) = ⊥ := by
    ext b
    constructor
    · intro hb
      exact congrArg Prod.snd hb
    · intro hb
      rw [Submodule.mem_bot] at hb
      rw [hb]
      simp
  simpa [Function.comp_def] using
    LinearIndependent.map (R := R) (v := b) hb (f := LinearMap.inr R A B) (by
      rw [hker]
      exact disjoint_bot_right)

@[simp] theorem graphLift_mem_graph (L : A →ₗ[R] B) (a : A) :
    graphLift L a ∈ LinearMap.graph L := by
  simp [LinearMap.mem_graph_iff]

@[simp] theorem inl_mem_graph_iff (L : A →ₗ[R] B) (a : A) :
    LinearMap.inl R A B a ∈ LinearMap.graph L ↔ L a = 0 := by
  rw [LinearMap.mem_graph_iff]
  exact eq_comm

@[simp] theorem inr_mem_graph_iff (L : A →ₗ[R] B) (b : B) :
    LinearMap.inr R A B b ∈ LinearMap.graph L ↔ b = 0 := by
  simp [LinearMap.mem_graph_iff]

/-- The graph meets the vertical coordinate subspace only at zero. -/
theorem disjoint_range_inr_graph (L : A →ₗ[R] B) :
    Disjoint (LinearMap.range (LinearMap.inr R A B)) (LinearMap.graph L) := by
  rw [Submodule.disjoint_def]
  intro x hxRange hxGraph
  rcases hxRange with ⟨b, rfl⟩
  have hb : b = 0 := (inr_mem_graph_iff L b).mp hxGraph
  rw [hb]
  rfl

/--
A linearly independent vertical family and a linearly independent graph-lifted
family remain independent together.
-/
theorem linearIndependent_inr_graphLift_sum (L : A →ₗ[R] B) {b : κ → B}
    {u : ι → A} (hb : LinearIndependent R b) (hu : LinearIndependent R u) :
    LinearIndependent R
      (Sum.elim (fun k => LinearMap.inr R A B (b k)) (fun i => graphLift L (u i))) := by
  refine LinearIndependent.sum_type (linearIndependent_inr (A := A) hb)
    (linearIndependent_graphLift L hu) ?_
  have hleft :
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B (b k))) ≤
        LinearMap.range (LinearMap.inr R A B) := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    exact ⟨b k, rfl⟩
  have hright :
      Submodule.span R (Set.range (fun i => graphLift L (u i))) ≤ LinearMap.graph L := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact graphLift_mem_graph L (u i)
  exact Disjoint.mono hleft hright (disjoint_range_inr_graph L)

/--
The Appendix A.1 three-piece pattern: vertical vectors, pure left vectors lying
in the graph, and mixed graph vectors are independent under the corresponding
coordinate independence assumptions.
-/
theorem linearIndependent_inr_inl_graphLift_sum (L : A →ₗ[R] B) {J : Type z}
    {b : κ → B} {a : J → A} {u : ι → A} (hb : LinearIndependent R b)
    (ha : ∀ j, L (a j) = 0) (hau : LinearIndependent R (Sum.elim a u)) :
    LinearIndependent R
      (Sum.elim (fun k => LinearMap.inr R A B (b k))
        (Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i)))) := by
  refine LinearIndependent.sum_type (linearIndependent_inr (A := A) hb)
    (linearIndependent_inl_graphLift_sum_of_map_eq_zero L ha hau) ?_
  have hleft :
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B (b k))) ≤
        LinearMap.range (LinearMap.inr R A B) := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    exact ⟨b k, rfl⟩
  have hright :
      Submodule.span R
          (Set.range
            (Sum.elim (fun j => LinearMap.inl R A B (a j))
              (fun i => graphLift L (u i)))) ≤
        LinearMap.graph L := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl j =>
        exact (inl_mem_graph_iff L (a j)).mpr (ha j)
    | inr i =>
        exact graphLift_mem_graph L (u i)
  exact Disjoint.mono hleft hright (disjoint_range_inr_graph L)

/-- The span of graph-lifted vectors is the map of the span of the original vectors. -/
theorem span_graphLift_eq_map_span (L : A →ₗ[R] B) (u : ι → A) :
    Submodule.span R (Set.range (fun i => graphLift L (u i))) =
      (Submodule.span R (Set.range u)).map (graphLift L) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨u i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- The image of the whole domain under the graph lift is exactly the graph. -/
theorem top_map_graphLift (L : A →ₗ[R] B) :
    (⊤ : Submodule R A).map (graphLift L) = LinearMap.graph L := by
  rw [Submodule.map_top]
  exact (LinearMap.graph_eq_range_prod L).symm

/-- A spanning family in the first coordinate lifts to a spanning family of the graph. -/
theorem graph_eq_span_graphLift_of_span_eq_top (L : A →ₗ[R] B) {u : ι → A}
    (hu : Submodule.span R (Set.range u) = ⊤) :
    LinearMap.graph L = Submodule.span R (Set.range (fun i => graphLift L (u i))) := by
  rw [span_graphLift_eq_map_span, hu, top_map_graphLift]

/-- The reverse graph lift `b ↦ (L b, b)` of a linear map `L : B → A`. -/
def reverseGraphLift (L : B →ₗ[R] A) : B →ₗ[R] A × B :=
  L.prod LinearMap.id

@[simp] theorem reverseGraphLift_apply (L : B →ₗ[R] A) (b : B) :
    reverseGraphLift L b = (L b, b) :=
  rfl

@[simp] theorem fst_comp_reverseGraphLift (L : B →ₗ[R] A) :
    (LinearMap.fst R A B).comp (reverseGraphLift L) = L :=
  rfl

@[simp] theorem snd_comp_reverseGraphLift (L : B →ₗ[R] A) :
    (LinearMap.snd R A B).comp (reverseGraphLift L) = LinearMap.id :=
  rfl

/-- The reverse graph lift is injective because its second coordinate is the identity. -/
theorem reverseGraphLift_injective (L : B →ₗ[R] A) :
    Function.Injective (reverseGraphLift L) := by
  intro b b' h
  exact congrArg Prod.snd h

@[simp] theorem ker_reverseGraphLift (L : B →ₗ[R] A) :
    LinearMap.ker (reverseGraphLift L) = ⊥ := by
  ext b
  constructor
  · intro hb
    exact congrArg Prod.snd hb
  · intro hb
    rw [Submodule.mem_bot] at hb
    rw [hb]
    simp

/-- Lifting a linearly independent family into a reverse graph preserves independence. -/
theorem linearIndependent_reverseGraphLift (L : B →ₗ[R] A) {b : κ → B}
    (hb : LinearIndependent R b) :
    LinearIndependent R (fun k => reverseGraphLift L (b k)) := by
  simpa [Function.comp_def] using
    LinearIndependent.map (R := R) (v := b) hb (f := reverseGraphLift L) (by
      rw [ker_reverseGraphLift]
      exact disjoint_bot_right)

/-- The reverse graph `{(L b, b)}` of a linear map `L : B → A`, as a submodule of `A × B`. -/
def reverseGraph (L : B →ₗ[R] A) : Submodule R (A × B) where
  carrier := {p | p.1 = L p.2}
  add_mem' hp hq := by
    change _ + _ = L (_ + _)
    rw [map_add, hp, hq]
  zero_mem' := by
    simp
  smul_mem' c p hp := by
    change _ • _ = L (_ • _)
    rw [map_smul, hp]

@[simp] theorem mem_reverseGraph_iff (L : B →ₗ[R] A) (x : A × B) :
    x ∈ reverseGraph L ↔ x.1 = L x.2 :=
  Iff.rfl

@[simp] theorem reverseGraphLift_mem_reverseGraph (L : B →ₗ[R] A) (b : B) :
    reverseGraphLift L b ∈ reverseGraph L := by
  simp

@[simp] theorem inl_mem_reverseGraph_iff (L : B →ₗ[R] A) (a : A) :
    LinearMap.inl R A B a ∈ reverseGraph L ↔ a = 0 := by
  simp

@[simp] theorem inr_mem_reverseGraph_iff (L : B →ₗ[R] A) (b : B) :
    LinearMap.inr R A B b ∈ reverseGraph L ↔ L b = 0 := by
  rw [mem_reverseGraph_iff]
  exact eq_comm

/-- The reverse graph meets the horizontal coordinate subspace only at zero. -/
theorem disjoint_range_inl_reverseGraph (L : B →ₗ[R] A) :
    Disjoint (LinearMap.range (LinearMap.inl R A B)) (reverseGraph L) := by
  rw [Submodule.disjoint_def]
  intro x hxRange hxGraph
  rcases hxRange with ⟨a, rfl⟩
  have ha : a = 0 := (inl_mem_reverseGraph_iff L a).mp hxGraph
  rw [ha]
  rfl

/-- The image of the reverse graph lift is exactly the reverse graph. -/
theorem reverseGraph_eq_range_reverseGraphLift (L : B →ₗ[R] A) :
    reverseGraph L = LinearMap.range (reverseGraphLift L) := by
  ext x
  constructor
  · intro hx
    exact ⟨x.2, Prod.ext hx.symm rfl⟩
  · rintro ⟨b, rfl⟩
    exact reverseGraphLift_mem_reverseGraph L b

/-- The span of reverse-graph-lifted vectors is the map of the original span. -/
theorem span_reverseGraphLift_eq_map_span (L : B →ₗ[R] A) (b : κ → B) :
    Submodule.span R (Set.range (fun k => reverseGraphLift L (b k))) =
      (Submodule.span R (Set.range b)).map (reverseGraphLift L) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨b k, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨b', ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩

/-- The image of the whole second-coordinate domain is exactly the reverse graph. -/
theorem top_map_reverseGraphLift (L : B →ₗ[R] A) :
    (⊤ : Submodule R B).map (reverseGraphLift L) = reverseGraph L := by
  rw [Submodule.map_top]
  exact (reverseGraph_eq_range_reverseGraphLift L).symm

/-- A spanning family in the second coordinate lifts to a spanning family of the reverse graph. -/
theorem reverseGraph_eq_span_reverseGraphLift_of_span_eq_top (L : B →ₗ[R] A)
    {b : κ → B} (hb : Submodule.span R (Set.range b) = ⊤) :
    reverseGraph L = Submodule.span R (Set.range (fun k => reverseGraphLift L (b k))) := by
  rw [span_reverseGraphLift_eq_map_span, hb, top_map_reverseGraphLift]

/-- First-coordinate projection restricted to a product submodule. -/
def productFstOn (C : Submodule R (A × B)) : C →ₗ[R] A :=
  (LinearMap.fst R A B).comp C.subtype

/-- Second-coordinate projection restricted to a product submodule. -/
def productSndOn (C : Submodule R (A × B)) : C →ₗ[R] B :=
  (LinearMap.snd R A B).comp C.subtype

@[simp] theorem productFstOn_apply (C : Submodule R (A × B)) (x : C) :
    productFstOn C x = x.1.1 :=
  rfl

@[simp] theorem productSndOn_apply (C : Submodule R (A × B)) (x : C) :
    productSndOn C x = x.1.2 :=
  rfl

/-- The image of a product submodule `C ≤ A × B` under the first projection. -/
def productFstRange (C : Submodule R (A × B)) : Submodule R A :=
  LinearMap.range (productFstOn C)

/-- The image of a product submodule `C ≤ A × B` under the second projection. -/
def productSndRange (C : Submodule R (A × B)) : Submodule R B :=
  LinearMap.range (productSndOn C)

theorem mem_productFstRange_iff (C : Submodule R (A × B)) (a : A) :
    a ∈ productFstRange C ↔ ∃ b : B, (a, b) ∈ C := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.2, x.2⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨(a, b), hb⟩, rfl⟩

theorem mem_productSndRange_iff (C : Submodule R (A × B)) (b : B) :
    b ∈ productSndRange C ↔ ∃ a : A, (a, b) ∈ C := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.1, x.2⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨(a, b), ha⟩, rfl⟩

/-- The first projection of `C`, with codomain restricted to `productFstRange C`. -/
def productFstToRange (C : Submodule R (A × B)) : C →ₗ[R] productFstRange C :=
  (productFstOn C).codRestrict (productFstRange C) fun x => LinearMap.mem_range_self _ x

/-- The second projection of `C`, with codomain restricted to `productSndRange C`. -/
def productSndToRange (C : Submodule R (A × B)) : C →ₗ[R] productSndRange C :=
  (productSndOn C).codRestrict (productSndRange C) fun x => LinearMap.mem_range_self _ x

@[simp] theorem productFstToRange_apply (C : Submodule R (A × B)) (x : C) :
    (productFstToRange C x : A) = x.1.1 :=
  rfl

@[simp] theorem productSndToRange_apply (C : Submodule R (A × B)) (x : C) :
    (productSndToRange C x : B) = x.1.2 :=
  rfl

theorem productFstToRange_surjective (C : Submodule R (A × B)) :
    Function.Surjective (productFstToRange C) := by
  intro a
  rcases a.2 with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

theorem productSndToRange_surjective (C : Submodule R (A × B)) :
    Function.Surjective (productSndToRange C) := by
  intro b
  rcases b.2 with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

/-- The kernel of the restricted first projection is the vertical part of `C`. -/
theorem mem_ker_productFstOn_iff_mem_range_inr (C : Submodule R (A × B)) (x : C) :
    x ∈ LinearMap.ker (productFstOn C) ↔
      (x : A × B) ∈ LinearMap.range (LinearMap.inr R A B) := by
  constructor
  · intro hx
    refine ⟨x.1.2, ?_⟩
    ext
    · exact hx.symm
    · rfl
  · rintro ⟨b, hb⟩
    change x.1.1 = 0
    have hfst := congrArg Prod.fst hb
    exact hfst.symm

/-- The kernel of the restricted second projection is the horizontal part of `C`. -/
theorem mem_ker_productSndOn_iff_mem_range_inl (C : Submodule R (A × B)) (x : C) :
    x ∈ LinearMap.ker (productSndOn C) ↔
      (x : A × B) ∈ LinearMap.range (LinearMap.inl R A B) := by
  constructor
  · intro hx
    refine ⟨x.1.1, ?_⟩
    ext
    · rfl
    · exact hx.symm
  · rintro ⟨a, ha⟩
    change x.1.2 = 0
    have hsnd := congrArg Prod.snd ha
    exact hsnd.symm

/--
The first projection is injective on `C` exactly when `C` has trivial
intersection with the vertical coordinate subspace.
-/
theorem productFstOn_injective_iff_disjoint_range_inr (C : Submodule R (A × B)) :
    Function.Injective (productFstOn C) ↔
      Disjoint C (LinearMap.range (LinearMap.inr R A B)) := by
  constructor
  · intro hinj
    rw [Submodule.disjoint_def]
    intro x hxC hxRange
    have hxKer : (⟨x, hxC⟩ : C) ∈ LinearMap.ker (productFstOn C) :=
      (mem_ker_productFstOn_iff_mem_range_inr C ⟨x, hxC⟩).mpr hxRange
    have hxSub : (⟨x, hxC⟩ : C) = 0 := by
      apply hinj
      exact hxKer
    exact congrArg Subtype.val hxSub
  · intro hdis x y hxy
    apply Subtype.ext
    have hdiffKer : (x - y : C) ∈ LinearMap.ker (productFstOn C) := by
      change productFstOn C (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hdiffRange :
        ((x - y : C) : A × B) ∈ LinearMap.range (LinearMap.inr R A B) :=
      (mem_ker_productFstOn_iff_mem_range_inr C (x - y)).mp hdiffKer
    have hdiffZero : ((x - y : C) : A × B) = 0 :=
      (Submodule.disjoint_def.mp hdis) ((x - y : C) : A × B) (x - y).2 hdiffRange
    exact sub_eq_zero.mp hdiffZero

/--
The second projection is injective on `C` exactly when `C` has trivial
intersection with the horizontal coordinate subspace.
-/
theorem productSndOn_injective_iff_disjoint_range_inl (C : Submodule R (A × B)) :
    Function.Injective (productSndOn C) ↔
      Disjoint C (LinearMap.range (LinearMap.inl R A B)) := by
  constructor
  · intro hinj
    rw [Submodule.disjoint_def]
    intro x hxC hxRange
    have hxKer : (⟨x, hxC⟩ : C) ∈ LinearMap.ker (productSndOn C) :=
      (mem_ker_productSndOn_iff_mem_range_inl C ⟨x, hxC⟩).mpr hxRange
    have hxSub : (⟨x, hxC⟩ : C) = 0 := by
      apply hinj
      exact hxKer
    exact congrArg Subtype.val hxSub
  · intro hdis x y hxy
    apply Subtype.ext
    have hdiffKer : (x - y : C) ∈ LinearMap.ker (productSndOn C) := by
      change productSndOn C (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hdiffRange :
        ((x - y : C) : A × B) ∈ LinearMap.range (LinearMap.inl R A B) :=
      (mem_ker_productSndOn_iff_mem_range_inl C (x - y)).mp hdiffKer
    have hdiffZero : ((x - y : C) : A × B) = 0 :=
      (Submodule.disjoint_def.mp hdis) ((x - y : C) : A × B) (x - y).2 hdiffRange
    exact sub_eq_zero.mp hdiffZero

/--
If the first projection of a product submodule is onto and the submodule has no
vertical part, then the submodule is the graph of a linear map.
-/
theorem exists_eq_graph_of_productFstOn_surjective_of_disjoint
    (C : Submodule R (A × B)) (hsurj : Function.Surjective (productFstOn C))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    ∃ L : A →ₗ[R] B, C = LinearMap.graph L := by
  refine Submodule.exists_eq_graph ?_
  constructor
  · intro x y hxy
    exact (productFstOn_injective_iff_disjoint_range_inr C).mpr hdis hxy
  · intro a
    obtain ⟨x, hx⟩ := hsurj a
    exact ⟨x, hx⟩

/--
If the second projection of a product submodule is onto and the submodule has no
horizontal part, then the submodule is the reverse graph of a linear map.
-/
theorem exists_eq_reverseGraph_of_productSndOn_surjective_of_disjoint
    (C : Submodule R (A × B)) (hsurj : Function.Surjective (productSndOn C))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    ∃ L : B →ₗ[R] A, C = reverseGraph L := by
  let e : C ≃ₗ[R] B :=
    LinearEquiv.ofBijective (productSndOn C)
      ⟨(productSndOn_injective_iff_disjoint_range_inl C).mpr hdis, hsurj⟩
  refine ⟨(productFstOn C).comp e.symm.toLinearMap, ?_⟩
  ext x
  constructor
  · intro hx
    change x.1 = productFstOn C (e.symm x.2)
    have hsymm : e.symm x.2 = ⟨x, hx⟩ := by
      change e.symm (productSndOn C ⟨x, hx⟩) = ⟨x, hx⟩
      exact e.symm_apply_apply ⟨x, hx⟩
    rw [hsymm]
    rfl
  · intro hx
    let y : C := e.symm x.2
    have hy_snd : y.1.2 = x.2 := by
      change productSndOn C y = x.2
      exact e.apply_symm_apply x.2
    have hy_fst : y.1.1 = x.1 := by
      change productFstOn C y = x.1
      exact hx.symm
    have hxy : y.1 = x := by
      ext
      · exact hy_fst
      · exact hy_snd
    rw [← hxy]
    exact y.2

end Grassmann.Pseudorandom
