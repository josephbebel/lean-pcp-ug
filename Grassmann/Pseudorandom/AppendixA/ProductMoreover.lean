import Grassmann.Pseudorandom.AppendixA.MixedComplement

/-!
# The "moreover" part of Appendix A.1

Appendix A.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), constructs a basis of `C ≤ A × B` from pure coordinate
pieces and a mixed graph piece.  This file shows that the corresponding coordinate vectors in `A`
(pure-left coordinates and first coordinates of the mixed block) are linearly independent, and
that under the additional hypothesis `A ≤ B ⊔ C` (that is, `A × 0 ≤ (0 × B) ⊔ C`) they span all of
`A`; symmetrically for `B` under `B ≤ A ⊔ C`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup A] [AddCommGroup B]
variable [Module K A] [Module K B]

/--
The left-coordinate family extracted from the first-projection A.1 split:
pure-left coordinates and first coordinates of the mixed graph block.
-/
def productA1FstCoordinateFamily (C M : Submodule K (A × B))
    (u : Basis ι K (productPureLeftCoord C)) (m : Basis τ K (productFstRange M)) :
    ι ⊕ τ → A :=
  Sum.elim (fun i => ((u i : productPureLeftCoord C) : A))
    (fun t => ((m t : productFstRange M) : A))

/--
The right-coordinate family extracted from the second-projection A.1 split:
pure-right coordinates and second coordinates of the mixed reverse-graph block.
-/
def productA1SndCoordinateFamily (C M : Submodule K (A × B))
    (v : Basis ι K (productPureRightCoord C)) (m : Basis τ K (productSndRange M)) :
    ι ⊕ τ → B :=
  Sum.elim (fun i => ((v i : productPureRightCoord C) : B))
    (fun t => ((m t : productSndRange M) : B))

/--
If the left axis is contained in the sum of the right axis and `C`, then the
first projection of `C` is all of `A`.
-/
theorem map_fst_eq_top_of_inl_le_inr_sup {C : Submodule K (A × B)}
    (hA :
      LinearMap.range (LinearMap.inl K A B) ≤ LinearMap.range (LinearMap.inr K A B) ⊔ C) :
    C.map (LinearMap.fst K A B) = ⊤ := by
  apply le_antisymm le_top
  intro a _ha
  have haxis : (a, 0) ∈ LinearMap.range (LinearMap.inl K A B) := ⟨a, rfl⟩
  rcases Submodule.mem_sup.mp (hA haxis) with ⟨vertical, hvertical, c, hc, hsum⟩
  rcases hvertical with ⟨b, rfl⟩
  refine ⟨c, hc, ?_⟩
  simpa using congrArg Prod.fst hsum

/--
If the right axis is contained in the sum of the left axis and `C`, then the
second projection of `C` is all of `B`.
-/
theorem map_snd_eq_top_of_inr_le_inl_sup {C : Submodule K (A × B)}
    (hB :
      LinearMap.range (LinearMap.inr K A B) ≤ LinearMap.range (LinearMap.inl K A B) ⊔ C) :
    C.map (LinearMap.snd K A B) = ⊤ := by
  apply le_antisymm le_top
  intro b _hb
  have haxis : (0, b) ∈ LinearMap.range (LinearMap.inr K A B) := ⟨b, rfl⟩
  rcases Submodule.mem_sup.mp (hB haxis) with ⟨horizontal, hhorizontal, c, hc, hsum⟩
  rcases hhorizontal with ⟨a, rfl⟩
  refine ⟨c, hc, ?_⟩
  simpa using congrArg Prod.snd hsum

/-- The kernel of the first projection is the right coordinate axis. -/
theorem ker_fst_eq_range_inr :
    LinearMap.ker (LinearMap.fst K A B) = LinearMap.range (LinearMap.inr K A B) := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨x.2, ?_⟩
    ext
    · exact hx.symm
    · rfl
  · rintro ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    rfl

/-- The kernel of the second projection is the left coordinate axis. -/
theorem ker_snd_eq_range_inl :
    LinearMap.ker (LinearMap.snd K A B) = LinearMap.range (LinearMap.inl K A B) := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨x.1, ?_⟩
    ext
    · rfl
    · exact hx.symm
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    rfl

/-- The pure-left plus mixed block has no vertical part. -/
theorem disjoint_productPureLeft_sup_mixed_range_inr {C M : Submodule K (A × B)}
    (hM : M ≤ C) (hPureDis : Disjoint (productPurePart C) M) :
    Disjoint (productPureLeft C ⊔ M) (LinearMap.range (LinearMap.inr K A B)) := by
  rw [Submodule.disjoint_def]
  intro x hxSup hxInr
  rcases Submodule.mem_sup.mp hxSup with ⟨left, hleft, mixed, hmixed, hsum⟩
  have hxC : x ∈ C := by
    rw [← hsum]
    exact C.add_mem hleft.1 (hM hmixed)
  have hxPureRight : x ∈ productPureRight C := ⟨hxC, hxInr⟩
  have hxPure : x ∈ productPurePart C :=
    (show productPureRight C ≤ productPurePart C from le_sup_right) hxPureRight
  have hleftPure : left ∈ productPurePart C :=
    (show productPureLeft C ≤ productPurePart C from le_sup_left) hleft
  have hmixedPure : mixed ∈ productPurePart C := by
    have hsub : x - left ∈ productPurePart C := (productPurePart C).sub_mem hxPure hleftPure
    have hsub_eq : x - left = mixed := by
      rw [← hsum]
      abel
    rwa [hsub_eq] at hsub
  have hmixed0 : mixed = 0 := by
    rw [Submodule.disjoint_def] at hPureDis
    exact hPureDis mixed hmixedPure hmixed
  have hx_eq_left : x = left := by
    rw [← hsum, hmixed0]
    simp
  rw [hx_eq_left]
  have hLeftRight := disjoint_productPureLeft_productPureRight C
  rw [Submodule.disjoint_def] at hLeftRight
  exact hLeftRight left hleft ⟨hleft.1, by simpa [hx_eq_left] using hxInr⟩

/-- The pure-right plus mixed block has no horizontal part. -/
theorem disjoint_productPureRight_sup_mixed_range_inl {C M : Submodule K (A × B)}
    (hM : M ≤ C) (hPureDis : Disjoint (productPurePart C) M) :
    Disjoint (productPureRight C ⊔ M) (LinearMap.range (LinearMap.inl K A B)) := by
  rw [Submodule.disjoint_def]
  intro x hxSup hxInl
  rcases Submodule.mem_sup.mp hxSup with ⟨right, hright, mixed, hmixed, hsum⟩
  have hxC : x ∈ C := by
    rw [← hsum]
    exact C.add_mem hright.1 (hM hmixed)
  have hxPureLeft : x ∈ productPureLeft C := ⟨hxC, hxInl⟩
  have hxPure : x ∈ productPurePart C :=
    (show productPureLeft C ≤ productPurePart C from le_sup_left) hxPureLeft
  have hrightPure : right ∈ productPurePart C :=
    (show productPureRight C ≤ productPurePart C from le_sup_right) hright
  have hmixedPure : mixed ∈ productPurePart C := by
    have hsub : x - right ∈ productPurePart C := (productPurePart C).sub_mem hxPure hrightPure
    have hsub_eq : x - right = mixed := by
      rw [← hsum]
      abel
    rwa [hsub_eq] at hsub
  have hmixed0 : mixed = 0 := by
    rw [Submodule.disjoint_def] at hPureDis
    exact hPureDis mixed hmixedPure hmixed
  have hx_eq_right : x = right := by
    rw [← hsum, hmixed0]
    simp
  rw [hx_eq_right]
  have hLeftRight := disjoint_productPureLeft_productPureRight C
  rw [Submodule.disjoint_def] at hLeftRight
  exact hLeftRight right ⟨hright.1, by simpa [hx_eq_right] using hxInl⟩ hright

/--
TR18-006 Appendix A.1, coordinate independence for the first-projection split:
pure-left coordinates together with mixed first coordinates are independent.
-/
theorem linearIndependent_productA1FstCoordinateFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (productA1FstCoordinateFamily C M u m) := by
  let emb : ι ⊕ τ → (ι ⊕ κ) ⊕ τ := Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr
  have hemb : Function.Injective emb := by
    intro s t hst
    cases s with
    | inl i =>
        cases t with
        | inl j =>
            simp [emb] at hst
            rw [hst]
        | inr t =>
            simp [emb] at hst
    | inr i =>
        cases t with
        | inl j =>
            simp [emb] at hst
        | inr t =>
            simp [emb] at hst
            rw [hst]
  let productSubfamily : ι ⊕ τ → A × B :=
    fun s => productA1FstFamily C M hMInr u v m (emb s)
  have hprod : LinearIndependent K productSubfamily := by
    change LinearIndependent K (productA1FstFamily C M hMInr u v m ∘ emb)
    exact (linearIndependent_productA1FstFamily hMInr hPureDis u v m).comp emb hemb
  have hspan_le :
      Submodule.span K (Set.range productSubfamily) ≤ productPureLeft C ⊔ M := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl i =>
        exact (show productPureLeft C ≤ productPureLeft C ⊔ M from le_sup_left)
          ⟨(u i).2, ⟨((u i : productPureLeftCoord C) : A), rfl⟩⟩
    | inr t =>
        apply (show M ≤ productPureLeft C ⊔ M from le_sup_right)
        have hLiftRange :
            productFstRangeGraphLift M hMInr (m t) ∈
              LinearMap.range (productFstRangeGraphLift M hMInr) :=
          ⟨m t, rfl⟩
        simpa [productSubfamily, emb, productA1FstFamily,
          range_productFstRangeGraphLift M hMInr] using hLiftRange
  have hker_dis :
      Disjoint (Submodule.span K (Set.range productSubfamily))
        (LinearMap.ker (LinearMap.fst K A B)) := by
    rw [ker_fst_eq_range_inr]
    exact Disjoint.mono_left hspan_le
      (disjoint_productPureLeft_sup_mixed_range_inr hM hPureDis)
  have hmap := LinearIndependent.map (R := K) (v := productSubfamily) hprod
    (f := LinearMap.fst K A B) hker_dis
  have hfamily :
      productA1FstCoordinateFamily C M u m =
        LinearMap.fst K A B ∘ productSubfamily := by
    funext s
    cases s <;>
      simp [productSubfamily, emb, productA1FstCoordinateFamily, productA1FstFamily,
        productPureCoordFamily]
  rw [hfamily]
  exact hmap

/--
TR18-006 Appendix A.1, coordinate independence for the second-projection split:
pure-right coordinates together with mixed second coordinates are independent.
-/
theorem linearIndependent_productA1SndCoordinateFamily {C M : Submodule K (A × B)}
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (u : Basis κ K (productPureLeftCoord C))
    (v : Basis ι K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (productA1SndCoordinateFamily C M v m) := by
  let emb : ι ⊕ τ → (κ ⊕ ι) ⊕ τ := Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr
  have hemb : Function.Injective emb := by
    intro s t hst
    cases s with
    | inl i =>
        cases t with
        | inl j =>
            simp [emb] at hst
            rw [hst]
        | inr t =>
            simp [emb] at hst
    | inr i =>
        cases t with
        | inl j =>
            simp [emb] at hst
        | inr t =>
            simp [emb] at hst
            rw [hst]
  let productSubfamily : ι ⊕ τ → A × B :=
    fun s => productA1SndFamily C M hMInl u v m (emb s)
  have hprod : LinearIndependent K productSubfamily := by
    change LinearIndependent K (productA1SndFamily C M hMInl u v m ∘ emb)
    exact (linearIndependent_productA1SndFamily hMInl hPureDis u v m).comp emb hemb
  have hspan_le :
      Submodule.span K (Set.range productSubfamily) ≤ productPureRight C ⊔ M := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl i =>
        exact (show productPureRight C ≤ productPureRight C ⊔ M from le_sup_left)
          ⟨(v i).2, ⟨((v i : productPureRightCoord C) : B), rfl⟩⟩
    | inr t =>
        apply (show M ≤ productPureRight C ⊔ M from le_sup_right)
        have hLiftRange :
            productSndRangeReverseGraphLift M hMInl (m t) ∈
              LinearMap.range (productSndRangeReverseGraphLift M hMInl) :=
          ⟨m t, rfl⟩
        simpa [productSubfamily, emb, productA1SndFamily,
          range_productSndRangeReverseGraphLift M hMInl] using hLiftRange
  have hker_dis :
      Disjoint (Submodule.span K (Set.range productSubfamily))
        (LinearMap.ker (LinearMap.snd K A B)) := by
    rw [ker_snd_eq_range_inl]
    exact Disjoint.mono_left hspan_le
      (disjoint_productPureRight_sup_mixed_range_inl hM hPureDis)
  have hmap := LinearIndependent.map (R := K) (v := productSubfamily) hprod
    (f := LinearMap.snd K A B) hker_dis
  have hfamily :
      productA1SndCoordinateFamily C M v m =
        LinearMap.snd K A B ∘ productSubfamily := by
    funext s
    cases s <;>
      simp [productSubfamily, emb, productA1SndCoordinateFamily, productA1SndFamily,
        productPureCoordFamily]
  rw [hfamily]
  exact hmap

/--
TR18-006 Appendix A.1, moreover part for the left coordinates: if
`A ≤ B ⊔ C`, then the pure-left coordinates and mixed first coordinates span
all of `A`.
-/
theorem span_productA1FstCoordinateFamily_eq_top {C M : Submodule K (A × B)}
    (hA :
      LinearMap.range (LinearMap.inl K A B) ≤ LinearMap.range (LinearMap.inr K A B) ⊔ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (productA1FstCoordinateFamily C M u m)) = ⊤ := by
  let largeFamily : (ι ⊕ κ) ⊕ τ → A := fun s => (productA1FstFamily C M hMInr u v m s).1
  have hlarge :
      Submodule.span K (Set.range largeFamily) = ⊤ := by
    calc
      Submodule.span K (Set.range largeFamily) =
          (Submodule.span K (Set.range (productA1FstFamily C M hMInr u v m))).map
            (LinearMap.fst K A B) := by
            rw [Submodule.map_span]
            congr 1
            ext a
            constructor
            · rintro ⟨s, rfl⟩
              exact ⟨productA1FstFamily C M hMInr u v m s, ⟨s, rfl⟩, rfl⟩
            · rintro ⟨x, hx⟩
              rcases hx with ⟨hxRange, hxa⟩
              rcases hxRange with ⟨s, rfl⟩
              exact ⟨s, hxa⟩
      _ = C.map (LinearMap.fst K A B) := by
            rw [span_productA1FstFamily hMInr hSup u v m]
      _ = ⊤ := map_fst_eq_top_of_inl_le_inr_sup hA
  have hlarge_le_small :
      Submodule.span K (Set.range largeFamily) ≤
        Submodule.span K (Set.range (productA1FstCoordinateFamily C M u m)) := by
    rw [Submodule.span_le]
    rintro a ⟨s, rfl⟩
    cases s with
    | inl p =>
        cases p with
        | inl i =>
            apply Submodule.subset_span
            exact ⟨Sum.inl i, rfl⟩
        | inr k =>
            simp [largeFamily, productA1FstFamily, productPureCoordFamily]
    | inr t =>
        apply Submodule.subset_span
        exact ⟨Sum.inr t, rfl⟩
  apply le_antisymm le_top
  intro a _ha
  exact hlarge_le_small (by rw [hlarge]; trivial)

/--
TR18-006 Appendix A.1, moreover part for the right coordinates: if
`B ≤ A ⊔ C`, then the pure-right coordinates and mixed second coordinates span
all of `B`.
-/
theorem span_productA1SndCoordinateFamily_eq_top {C M : Submodule K (A × B)}
    (hB :
      LinearMap.range (LinearMap.inr K A B) ≤ LinearMap.range (LinearMap.inl K A B) ⊔ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis κ K (productPureLeftCoord C))
    (v : Basis ι K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (productA1SndCoordinateFamily C M v m)) = ⊤ := by
  let largeFamily : (κ ⊕ ι) ⊕ τ → B := fun s => (productA1SndFamily C M hMInl u v m s).2
  have hlarge :
      Submodule.span K (Set.range largeFamily) = ⊤ := by
    calc
      Submodule.span K (Set.range largeFamily) =
          (Submodule.span K (Set.range (productA1SndFamily C M hMInl u v m))).map
            (LinearMap.snd K A B) := by
            rw [Submodule.map_span]
            congr 1
            ext b
            constructor
            · rintro ⟨s, rfl⟩
              exact ⟨productA1SndFamily C M hMInl u v m s, ⟨s, rfl⟩, rfl⟩
            · rintro ⟨x, hx⟩
              rcases hx with ⟨hxRange, hxb⟩
              rcases hxRange with ⟨s, rfl⟩
              exact ⟨s, hxb⟩
      _ = C.map (LinearMap.snd K A B) := by
            rw [span_productA1SndFamily hMInl hSup u v m]
      _ = ⊤ := map_snd_eq_top_of_inr_le_inl_sup hB
  have hlarge_le_small :
      Submodule.span K (Set.range largeFamily) ≤
        Submodule.span K (Set.range (productA1SndCoordinateFamily C M v m)) := by
    rw [Submodule.span_le]
    rintro b ⟨s, rfl⟩
    cases s with
    | inl p =>
        cases p with
        | inl k =>
            simp [largeFamily, productA1SndFamily, productPureCoordFamily]
        | inr i =>
            apply Submodule.subset_span
            exact ⟨Sum.inl i, rfl⟩
    | inr t =>
        apply Submodule.subset_span
        exact ⟨Sum.inr t, rfl⟩
  apply le_antisymm le_top
  intro b _hb
  exact hlarge_le_small (by rw [hlarge]; trivial)

end Grassmann.Pseudorandom
