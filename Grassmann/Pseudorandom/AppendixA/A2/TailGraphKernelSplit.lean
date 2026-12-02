import Grassmann.Pseudorandom.AppendixA.A2.TailGraphFamilySpanMaps

/-!
# Lemma A.2: tail-graph spans and the kernel split

Part of the proof of Lemma A.2 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the basis `A₁ ∪ … ∪ A₇` of
`W ⊆ A ⊕ Y ⊕ Z` that §5.3 uses for `rowspan(M₄)`. A subspace `W ≤ A × Y × Z` is the sum of its
zero-`A` part (`W ∩ (Y ⊕ Z)` in the paper's proof) and a complement `C` on which the `A`
projection is injective. The zero-`A` part is spanned by the *tail family*
`(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)`, the blocks `A₅ = {y_j + z_k}`, `A₆ = {y_j}`,
`A₇ = {z_k}`, obtained from the Lemma A.1 split of its `Y × Z` projection; the tail family
followed by graph lifts of a basis of the `A`-image of `C` is a basis of `W`
(`AppendixA2.exists_fin_tailGraphFamily`). The file also compares the seven-block span with the
tail-graph span, proves cancellation lemmas modulo the zero-`A` part, and defines the residual
pair map `AppendixA2.residualPairMap`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y₁ y₂ y₃ y₄ y₅ y₆ y₇

variable {R : Type u} {A : Type v} {Y : Type w} {Z : Type x}
variable [Ring R] [AddCommGroup A] [AddCommGroup Y] [AddCommGroup Z]
variable [Module R A] [Module R Y] [Module R Z]

/-- If `W` is the sum of its zero-`A` part and `C`, and the tail family spans the zero-`A` part,
then the tail-graph family spans `W`. -/
theorem span_AppendixA2.tailGraphFamily_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {W C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)}
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (hSup :
      threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ⊔ C = W)
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (hTailSpan :
      Submodule.span K
          (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) =
        threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) :
    Submodule.span K
        (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)) =
      W := by
  rw [AppendixA2.tailGraphFamily, Set.Sum.elim_range, Submodule.span_union,
    hTailSpan, span_threeWayAGraphLift_basis C hdis a, hSup]

/--
If the tail-graph family spans `W`, then the span of the tail family together with `C` is `W`.
This form does not depend on the chosen basis of the `A`-image of `C`.
-/
theorem sup_span_AppendixA2.tailFamily_eq_of_tailGraph_span
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (hspan :
      Submodule.span K
          (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)) =
        W) :
    Submodule.span K
        (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) ⊔
      C =
        W := by
  rw [AppendixA2.tailGraphFamily, Set.Sum.elim_range, Submodule.span_union,
    span_threeWayAGraphLift_basis C hdis a] at hspan
  exact hspan

/--
The span of the seven-block family equals the span of a tail-plus-graph family when each of the
first four blocks is congruent to the corresponding graph vector modulo the span of the
`A₅`/`A₆`/`A₇` tail blocks.
-/
theorem span_AppendixA2.sevenBlockFamily_eq_tail_graph_of_forall_sub_mem
    {ι₁ : Type y₁} {ι₂ : Type y₂} {ι₃ : Type y₃} {ι₄ : Type y₄}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
    (a₁ : ι₁ → A) (y₁ : ι₁ → Y) (z₁ : ι₁ → Z)
    (a₂ : ι₂ → A) (y₂ : ι₂ → Y)
    (a₃ : ι₃ → A) (z₃ : ι₃ → Z)
    (a₄ : ι₄ → A) (σ₄ : ι₄ → Y)
    (y₅ : ι₅ → Y) (z₅ : ι₅ → Z) (y₆ : ι₆ → Y) (z₇ : ι₇ → Z)
    (graph : (((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) → ThreeWayProduct A Y Z)
    (hmod :
      ∀ s,
        AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ s - graph s ∈
          Submodule.span R
            (Set.range (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇))) :
    Submodule.span R
        (Set.range
          (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
            y₅ z₅ y₆ z₇)) =
      Submodule.span R
        (Set.range
          (Sum.elim (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇) graph)) := by
  simpa [AppendixA2.sevenBlockFamily] using
    span_sum_elim_left_tail_eq_tail_right_of_forall_sub_mem
      (AppendixA2.leftFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄) graph
      (AppendixA2.tailFamily (A := A) y₅ z₅ y₆ z₇) hmod

/--
Dimension of the tail-graph span: if `(y₅, y₆)` and `z₇` are linearly independent, the span of
the tail-graph family has dimension `|ι₅| + |ι₆| + |ι₇| + |ιA|`.
-/
theorem AppendixA2.tailGraphSpan_finrank_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇} {ιA : Type y₁}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    [Fintype ι₅] [Fintype ι₆] [Fintype ι₇] [Fintype ιA]
    (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
    (hdis : Disjoint C
      (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))))
    (y₅ : ι₅ → Y₀) (z₅ : ι₅ → Z₀) (y₆ : ι₆ → Y₀) (z₇ : ι₇ → Z₀)
    (a : Module.Basis ιA K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C))
    (hY : LinearIndependent K (Sum.elim y₅ y₆))
    (hZ : LinearIndependent K z₇) :
    Module.finrank K
        (Submodule.span K
          (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a))) =
      Fintype.card ι₅ + Fintype.card ι₆ + Fintype.card ι₇ + Fintype.card ιA := by
  rw [finrank_span_of_linearIndependent
    (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)
    (AppendixA2.tailGraphFamily_linearIndependent C hdis y₅ z₅ y₆ z₇ a hY hZ)]
  simp [Nat.add_assoc]

/--
Generic coordinate cancellation.

If a coordinate of `w ∈ W` is already attained by a vector of `S ≤ W`, then
subtracting that vector leaves a remainder in `W ∩ ker L`, and `w` differs
from that remainder by an element of `S`.
-/
theorem exists_kernel_remainder_of_map_mem
    {K : Type u} {E : Type v} {F : Type w}
    [Ring K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    {W S : Submodule K E} (hS : S ≤ W) (L : E →ₗ[K] F)
    {w : E} (hw : w ∈ W) (hL : L w ∈ S.map L) :
    ∃ k : E, k ∈ W ⊓ LinearMap.ker L ∧ w - k ∈ S := by
  rcases hL with ⟨s, hsS, hsL⟩
  refine ⟨w - s, ?_, ?_⟩
  · constructor
    · exact W.sub_mem hw (hS hsS)
    · change L (w - s) = 0
      simp [hsL]
  · have hws : w - (w - s) = s := by
      abel
    rw [hws]
    exact hsS

/--
Cancellation modulo the zero-`A` part.

If `S ≤ W` already contains every vector of `W` with zero `A` coordinate, then
any vector of `W` whose `A` coordinate is also attained by `S` is itself in
`S`.
-/
theorem mem_of_threeWayA_mem_of_kernelPart_le
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [Ring K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {W S : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)}
    (hS : S ≤ W)
    (hker :
      threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ≤ S)
    {w : ThreeWayProduct A₀ Y₀ Z₀} (hw : w ∈ W)
    (hA :
      threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) w ∈
        S.map (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀))) :
    w ∈ S := by
  rcases exists_kernel_remainder_of_map_mem hS
      (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) hw hA with
    ⟨k, hk, hwk⟩
  have hkS : k ∈ S := hker hk
  have hw_eq : w = k + (w - k) := by
    abel
  rw [hw_eq]
  exact S.add_mem hkS hwk

/--
Submodule equality from equality of `A` projections once the zero-`A` part has
already been captured.
-/
theorem eq_of_le_of_kernelPart_le_of_map_threeWayA_eq
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [Ring K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {W S : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)}
    (hS : S ≤ W)
    (hker :
      threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ≤ S)
    (hA :
      S.map (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) =
        threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) :
    S = W := by
  apply le_antisymm hS
  intro w hw
  apply mem_of_threeWayA_mem_of_kernelPart_le hS hker hw
  rw [hA]
  exact ⟨w, hw, rfl⟩

/--
Contrapositive of `mem_of_threeWayA_mem_of_kernelPart_le`: if `S ≤ W` contains the zero-`A` part
of `W` and `w ∈ W` is outside `S`, then the `A` coordinate of `w` is outside the `A` projection
of `S`.
-/
theorem threeWayA_not_mem_of_not_mem_of_kernelPart_le
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [Ring K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    {W S : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)}
    (hS : S ≤ W)
    (hker :
      threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ≤ S)
    {w : ThreeWayProduct A₀ Y₀ Z₀} (hw : w ∈ W) (hwS : w ∉ S) :
    threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) w ∉
      S.map (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)) := by
  intro hA
  exact hwS (mem_of_threeWayA_mem_of_kernelPart_le hS hker hw hA)

/--
The zero-`A` part of any three-way subspace is spanned by a tail family
`(0, y₅, z₅), (0, y₆, 0), (0, 0, z₇)` obtained from the Lemma A.1 split of its `Y × Z`
projection.
-/
theorem AppendixA2.kernelPart_exists_tailProductA1Split
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) :
    ∃ M : Submodule K (Y₀ × Z₀),
      M ≤ threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
          (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) ∧
        Disjoint
          (productPurePart
            (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
              (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)))
          M ∧
        productPurePart
            (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
              (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)) ⊔ M =
          threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
            (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) ∧
        ∃ hMInr : Disjoint M (LinearMap.range (LinearMap.inr K Y₀ Z₀)),
        Disjoint M (LinearMap.range (LinearMap.inl K Y₀ Z₀)) ∧
          (∀ {ι₅ : Type y₅} {ι₆ : Type y₆} {ι₇ : Type y₇}
            (u : Module.Basis ι₆ K
              (productPureLeftCoord
                (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                  (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W))))
            (v : Module.Basis ι₇ K
              (productPureRightCoord
                (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                  (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W))))
            (m : Module.Basis ι₅ K (productFstRange M)),
            let y₅ : ι₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
            let z₅ : ι₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
            let y₆ : ι₆ → Y₀ := fun i =>
              ((u i :
                productPureLeftCoord
                  (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                    (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                      W))) : Y₀)
            let z₇ : ι₇ → Z₀ := fun i =>
              ((v i :
                productPureRightCoord
                  (threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                    (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)
                      W))) : Z₀)
            LinearIndependent K (Sum.elim y₅ y₆) ∧
              LinearIndependent K (Sum.elim z₅ z₇) ∧
                Submodule.span K
                    (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) =
                  threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W) := by
  exact AppendixA2.tailFamily_exists_productA1Split_of_le_ker_threeWayA
    (threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W)
    (threeWayAKernelPart_le_ker (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀) W)

/--
If a product submodule is finite-dimensional, then its pure left-coordinate subspace is
finite-dimensional, so it has a finite basis for the Lemma A.1 split.
-/
theorem finiteDimensional_productPureLeftCoord_of_finite
    {K : Type u} {A₀ : Type v} {B₀ : Type w}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup B₀]
    [Module K A₀] [Module K B₀]
    (C : Submodule K (A₀ × B₀)) [FiniteDimensional K C] :
    FiniteDimensional K (productPureLeftCoord C) := by
  let f : productPureLeftCoord C →ₗ[K] C := {
    toFun a := ⟨((a : A₀), 0), a.2⟩
    map_add' a b := by
      apply Subtype.ext
      ext <;> simp
    map_smul' c a := by
      apply Subtype.ext
      ext <;> simp }
  exact FiniteDimensional.of_injective f (by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : C => x.1.1) hab)

/--
If a product submodule is finite-dimensional, then its pure right-coordinate subspace is
finite-dimensional; the right-coordinate analogue of
`finiteDimensional_productPureLeftCoord_of_finite`.
-/
theorem finiteDimensional_productPureRightCoord_of_finite
    {K : Type u} {A₀ : Type v} {B₀ : Type w}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup B₀]
    [Module K A₀] [Module K B₀]
    (C : Submodule K (A₀ × B₀)) [FiniteDimensional K C] :
    FiniteDimensional K (productPureRightCoord C) := by
  let f : productPureRightCoord C →ₗ[K] C := {
    toFun b := ⟨(0, (b : B₀)), b.2⟩
    map_add' a b := by
      apply Subtype.ext
      ext <;> simp
    map_smul' c b := by
      apply Subtype.ext
      ext <;> simp }
  exact FiniteDimensional.of_injective f (by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : C => x.1.2) hab)

/--
Finite tail-plus-graph basis for Lemma A.2.

For finite-dimensional `W ≤ A × Y × Z` there is a complement `C ≤ W` of the zero-`A` part, on
which the `A` projection is injective, finite tail families `y₅, z₅, y₆, z₇` with `(y₅, y₆)` and
`(z₅, z₇)` independent, and a finite basis `a` of the `A`-image of `C`, such that the tail-graph
family is linearly independent and spans `W`. The proof of Lemma A.2 then refines the graph part
into the blocks `A₁, …, A₄`.
-/
theorem AppendixA2.exists_fin_tailGraphFamily
    {K : Type u} {A₀ : Type v} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup A₀] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K A₀] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct A₀ Y₀ Z₀)) [Module.Finite K W] :
    ∃ (C : Submodule K (ThreeWayProduct A₀ Y₀ Z₀))
      (hdis : Disjoint C
        (LinearMap.ker (threeWayA (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)))),
    ∃ n₅ n₆ n₇ nA : ℕ,
    ∃ (y₅ : Fin n₅ → Y₀) (z₅ : Fin n₅ → Z₀)
      (y₆ : Fin n₆ → Y₀) (z₇ : Fin n₇ → Z₀)
      (a : Module.Basis (Fin nA) K
        (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)),
      C ≤ W ∧
        threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W ⊔ C = W ∧
        LinearIndependent K (Sum.elim y₅ y₆) ∧
        LinearIndependent K (Sum.elim z₅ z₇) ∧
        LinearIndependent K (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a) ∧
          Submodule.span K
              (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)) =
            W := by
  rcases exists_threeWayAKernelComplement (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀)
      W with
    ⟨C, hC, _hkerDis, hSup, hdis⟩
  let Kpart : Submodule K (ThreeWayProduct A₀ Y₀ Z₀) :=
    threeWayAKernelPart (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) W
  have : FiniteDimensional K Kpart := by
    dsimp [Kpart]
    exact Submodule.finiteDimensional_of_le inf_le_left
  let CYZ : Submodule K (Y₀ × Z₀) :=
    threeWayYZImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) Kpart
  have : FiniteDimensional K CYZ := by
    let f : Kpart →ₗ[K] CYZ :=
      ((threeWayYZ (R := K) (A := A₀) (Y := Y₀) (Z := Z₀)).comp Kpart.subtype).codRestrict
        CYZ
        (by
          intro x
          exact ⟨x, x.2, rfl⟩)
    exact FiniteDimensional.of_surjective f (by
      intro y
      rcases y.2 with ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  rcases AppendixA2.kernelPart_exists_tailProductA1Split
      (K := K) (A₀ := A₀) (Y₀ := Y₀) (Z₀ := Z₀) W with
    ⟨M, hM, _hPureDis, _hTailSup, hMInr, _hMInl, hTail⟩
  have : FiniteDimensional K M := Submodule.finiteDimensional_of_le hM
  have : FiniteDimensional K (productFstRange M) := by
    exact FiniteDimensional.of_surjective (productFstToRange M)
      (productFstToRange_surjective M)
  have : FiniteDimensional K (productPureLeftCoord CYZ) :=
    finiteDimensional_productPureLeftCoord_of_finite CYZ
  have : FiniteDimensional K (productPureRightCoord CYZ) :=
    finiteDimensional_productPureRightCoord_of_finite CYZ
  have : FiniteDimensional K C := Submodule.finiteDimensional_of_le hC
  have :
      FiniteDimensional K
        (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) := by
    exact FiniteDimensional.of_surjective
      (threeWayAToImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
      (by
        intro a
        rcases a.2 with ⟨c, hc, hca⟩
        exact ⟨⟨c, hc⟩, Subtype.ext hca⟩)
  let n₅ := Module.finrank K (productFstRange M)
  let n₆ := Module.finrank K (productPureLeftCoord CYZ)
  let n₇ := Module.finrank K (productPureRightCoord CYZ)
  let nA := Module.finrank K
    (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
  let m : Module.Basis (Fin n₅) K (productFstRange M) :=
    Module.finBasis K (productFstRange M)
  let u : Module.Basis (Fin n₆) K (productPureLeftCoord CYZ) :=
    Module.finBasis K (productPureLeftCoord CYZ)
  let v : Module.Basis (Fin n₇) K (productPureRightCoord CYZ) :=
    Module.finBasis K (productPureRightCoord CYZ)
  let a : Module.Basis (Fin nA) K
      (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C) :=
    Module.finBasis K (threeWayAImage (R := K) (A := A₀) (Y := Y₀) (Z := Z₀) C)
  let y₅ : Fin n₅ → Y₀ := fun i => ((m i : productFstRange M) : Y₀)
  let z₅ : Fin n₅ → Z₀ := fun i => productFstRangeGraphMap M hMInr (m i)
  let y₆ : Fin n₆ → Y₀ := fun i => ((u i : productPureLeftCoord CYZ) : Y₀)
  let z₇ : Fin n₇ → Z₀ := fun i => ((v i : productPureRightCoord CYZ) : Z₀)
  have hTailData :
      LinearIndependent K (Sum.elim y₅ y₆) ∧
        LinearIndependent K (Sum.elim z₅ z₇) ∧
          Submodule.span K
              (Set.range (AppendixA2.tailFamily (A := A₀) y₅ z₅ y₆ z₇)) =
            Kpart := by
    simpa [Kpart, CYZ, y₅, z₅, y₆, z₇] using hTail u v m
  have hLI :
      LinearIndependent K (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a) :=
    have hZ₇ : LinearIndependent K z₇ := by
      let emb : Fin n₇ → Fin n₅ ⊕ Fin n₇ := fun i => Sum.inr i
      have hemb : Function.Injective emb := by
        intro i j hij
        exact Sum.inr.inj hij
      have hsub := hTailData.2.1.comp emb hemb
      simpa [emb, Function.comp_def] using hsub
    AppendixA2.tailGraphFamily_linearIndependent C hdis y₅ z₅ y₆ z₇ a
      hTailData.1 hZ₇
  have hSpan :
      Submodule.span K
          (Set.range (AppendixA2.tailGraphFamily C hdis y₅ z₅ y₆ z₇ a)) =
        W :=
    span_AppendixA2.tailGraphFamily_eq (W := W) (C := C) hdis hSup
      y₅ z₅ y₆ z₇ a (by simpa [Kpart] using hTailData.2.2)
  exact ⟨C, hdis, n₅, n₆, n₇, nA, y₅, z₅, y₆, z₇, a,
    hC, hSup, hTailData.1, hTailData.2.1, hLI, hSpan⟩

/--
If a submodule complements the kernel of a linear map, its image is the full
range of the map.
-/
theorem linearMap_map_eq_range_of_ker_sup_eq_top
    {K : Type u} {E : Type v} {F : Type w}
    [Ring K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (L : E →ₗ[K] F) {C : Submodule K E}
    (hSup : LinearMap.ker L ⊔ C = ⊤) :
    C.map L = LinearMap.range L := by
  apply le_antisymm
  · rintro y ⟨x, hxC, rfl⟩
    exact ⟨x, rfl⟩
  · rintro y ⟨x, rfl⟩
    have hx : x ∈ LinearMap.ker L ⊔ C := by
      rw [hSup]
      trivial
    rcases Submodule.mem_sup.mp hx with ⟨k, hk, c, hc, hxsum⟩
    refine ⟨c, hc, ?_⟩
    have hk0 : L k = 0 := hk
    rw [← hxsum, map_add, hk0]
    simp

/--
A linear map is injective after restricting to a submodule disjoint from its
kernel.
-/
theorem linearMap_injective_on_submodule_of_disjoint_ker
    {K : Type u} {E : Type v} {F : Type w}
    [Ring K] [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (L : E →ₗ[K] F) {C : Submodule K E}
    (hdis : Disjoint C (LinearMap.ker L)) :
    Function.Injective (fun x : C => L (x : E)) := by
  rw [Submodule.disjoint_def] at hdis
  intro x y hxy
  apply Subtype.ext
  have hsubC : (x : E) - (y : E) ∈ C := C.sub_mem x.2 y.2
  have hsubKer : (x : E) - (y : E) ∈ LinearMap.ker L := by
    change L ((x : E) - (y : E)) = 0
    simp [hxy]
  have hzero : (x : E) - (y : E) = 0 := hdis _ hsubC hsubKer
  exact sub_eq_zero.mp hzero

/--
The residual pair map of Lemma A.2: `d ↦ (f d mod Ytail, g d mod Ztail)`.

In the proof of Lemma A.2, `f` and `g` are the `Y` and `Z` coordinates of the graph over `D`,
and `Ytail`, `Ztail` are the spans of the `Y` and `Z` coordinates of the tail blocks. Lemma A.1
is applied to the image of this map.
-/
def AppendixA2.residualPairMap
    {K : Type u} {D : Type y₁} {Y₀ : Type w} {Z₀ : Type x}
    [DivisionRing K] [AddCommGroup D] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K D] [Module K Y₀] [Module K Z₀]
    (Ytail : Submodule K Y₀) (Ztail : Submodule K Z₀)
    (f : D →ₗ[K] Y₀) (g : D →ₗ[K] Z₀) :
    D →ₗ[K] ((Y₀ ⧸ Ytail) × (Z₀ ⧸ Ztail)) :=
  (Ytail.mkQ.comp f).prod (Ztail.mkQ.comp g)

end Grassmann.Pseudorandom
