import Grassmann.Pseudorandom.Zoom.Restriction
import Grassmann.Pseudorandom.RowSpace.SemiDiagonal

/-!
# First-basis row-space augmentation

Lemma 3.9 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), augments a matrix `M ∈ M[j-1,r]` to a matrix `M' ∈ M[j,r+1]` by adding
`e₁` as the first row and placing `M` in the tail block. This file defines that augmentation
(`firstBasisAugmentFullRowRankMap`) and proves:

* its row space is `span{e₁} ⊔ lift(rowSpace M)`, and the tail projection recovers
  `rowSpace M`; conversely every full-row-rank row space containing `e₁` arises this way
  (`rowSpace_firstBasisAugment_tailProjectionRowSpaceFullRowRankMap`);
* its tuple action sends `(a, x)` to `(a, M x)`, also after premultiplication by an invertible or
  a rectangular matrix;
* for a basis-invariant function, summing over the invertible premultiplier only contributes the
  factor `β_{d+1,d+1}` (`sum_square_basisInvariant_firstBasisAugment_comp_square_cons`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/-- Lift a tail-coordinate vector to the ambient space with zero first coordinate. -/
def tailCoordinateLift (r : ℕ) : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2) where
  toFun v := Fin.cons 0 v
  map_add' v w := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · rfl
  map_smul' a v := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · rfl

@[simp] theorem tailCoordinateLift_apply_zero (r : ℕ) (v : Fin r → F2) :
    tailCoordinateLift r v 0 = 0 := by
  rfl

@[simp] theorem tailCoordinateLift_apply_succ (r : ℕ) (v : Fin r → F2)
    (i : Fin r) :
    tailCoordinateLift r v i.succ = v i := by
  rfl

@[simp] theorem tailProjection_tailCoordinateLift (r : ℕ) (v : Fin r → F2) :
    tailProjection r (tailCoordinateLift r v) = v := by
  rfl

/-- The distinguished first basis vector is nonzero. -/
theorem firstBasisVector_ne_zero (r : ℕ) : firstBasisVector r ≠ 0 := by
  intro hzero
  have hcoord := congr_fun hzero (0 : Fin (r + 1))
  simp [firstBasisVector] at hcoord

/-- The zero-first-coordinate lift is injective. -/
theorem tailCoordinateLift_injective (r : ℕ) :
    Function.Injective (tailCoordinateLift r) := by
  intro v w hvw
  have htail := congrArg (tailProjection r) hvw
  simp at htail
  exact htail

/-- Every vector in the `e₁` line has zero tail projection. -/
theorem tailProjection_eq_zero_of_mem_span_firstBasisVector {r : ℕ}
    {v : Fin (r + 1) → F2}
    (hv : v ∈ Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2))) :
    tailProjection r v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    ext i
    simp [tailProjection, firstBasisVector]
  · simp
  · intro w x _ _ hw hx
    rw [map_add, hw, hx, add_zero]
  · intro a w _ hw
    rw [map_smul, hw, smul_zero]

/-- Lifting tail coordinates preserves subspace dimension. -/
theorem finrank_map_tailCoordinateLift (r : ℕ)
    (S : Submodule F2 (Fin r → F2)) :
    Module.finrank F2 (S.map (tailCoordinateLift r)) = Module.finrank F2 S := by
  let liftOnS : S →ₗ[F2] (Fin (r + 1) → F2) := (tailCoordinateLift r).comp S.subtype
  have hlift_inj : Function.Injective liftOnS := by
    intro x y hxy
    apply Subtype.ext
    exact tailCoordinateLift_injective r hxy
  have hrange : LinearMap.range liftOnS = S.map (tailCoordinateLift r) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hlift_inj

/-- The `e₁` line is disjoint from every lifted tail-coordinate subspace. -/
theorem disjoint_span_firstBasisVector_map_tailCoordinateLift {r : ℕ}
    (S : Submodule F2 (Fin r → F2)) :
    Disjoint
      (Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2)))
      (S.map (tailCoordinateLift r)) := by
  rw [disjoint_iff_inf_le]
  intro v hv
  rcases hv.2 with ⟨w, hw, rfl⟩
  have hwzero : w = 0 := by
    have htail :=
      tailProjection_eq_zero_of_mem_span_firstBasisVector
        (r := r) (v := tailCoordinateLift r w) hv.1
    simp at htail
    exact htail
  rw [hwzero]
  simp

/--
If a subspace contains `e₁`, then every vector in its tail projection has its
zero-first-coordinate lift back in the subspace.
-/
theorem tailCoordinateLift_mem_of_mem_map_tailProjection {r : ℕ}
    {D : Submodule F2 (Fin (r + 1) → F2)} (hfirst : firstBasisVector r ∈ D)
    {v : Fin r → F2} (hv : v ∈ D.map (tailProjection r)) :
    tailCoordinateLift r v ∈ D := by
  rcases hv with ⟨w, hw, hwv⟩
  have hmem : w - w 0 • firstBasisVector r ∈ D :=
    D.sub_mem hw (D.smul_mem (w 0) hfirst)
  have heq : w - w 0 • firstBasisVector r = tailCoordinateLift r v := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [firstBasisVector, tailCoordinateLift]
    · have hj := congr_fun hwv j
      simpa [tailProjection, firstBasisVector, tailCoordinateLift] using hj
  rw [← heq]
  exact hmem

/--
Any subspace containing `e₁` is the sum of the `e₁` line and the lifted image of
its tail projection.
-/
theorem submodule_eq_span_first_sup_lift_map_tailProjection_of_firstBasisVector_mem
    {r : ℕ} {D : Submodule F2 (Fin (r + 1) → F2)} (hfirst : firstBasisVector r ∈ D) :
    D =
      Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2)) ⊔
        (D.map (tailProjection r)).map (tailCoordinateLift r) := by
  let P : Submodule F2 (Fin (r + 1) → F2) :=
    Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2))
  let T : Submodule F2 (Fin (r + 1) → F2) :=
    (D.map (tailProjection r)).map (tailCoordinateLift r)
  apply le_antisymm
  · intro v hv
    have hfirstPart : v 0 • firstBasisVector r ∈ P :=
      P.smul_mem (v 0) (Submodule.subset_span (Set.mem_singleton _))
    have htailPart : tailCoordinateLift r (tailProjection r v) ∈ T :=
      ⟨tailProjection r v, ⟨v, hv, rfl⟩, rfl⟩
    have hdecomp :
        v = v 0 • firstBasisVector r + tailCoordinateLift r (tailProjection r v) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [firstBasisVector, tailCoordinateLift]
      · simp [firstBasisVector, tailCoordinateLift, tailProjection]
    rw [hdecomp]
    exact (P ⊔ T).add_mem
      ((show P ≤ P ⊔ T from le_sup_left) hfirstPart)
      ((show T ≤ P ⊔ T from le_sup_right) htailPart)
  · apply sup_le
    · rw [Submodule.span_le]
      intro v hv
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      exact hfirst
    · intro v hv
      rcases hv with ⟨w, hw, rfl⟩
      exact tailCoordinateLift_mem_of_mem_map_tailProjection hfirst hw

/--
Augment a full-row-rank tail matrix by adding `e₁` as the first row and putting
the original matrix in the tail block.
-/
def firstBasisAugmentLinearMap {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2) where
  toFun c := Fin.cons (c 0)
    ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c))
  map_add' c e := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · simp [map_add]
  map_smul' a c := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · simp [map_smul]

@[simp] theorem firstBasisAugmentLinearMap_apply_zero {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (c : Fin (d + 1) → F2) :
    firstBasisAugmentLinearMap A c 0 = c 0 := by
  rfl

@[simp] theorem firstBasisAugmentLinearMap_apply_succ {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (c : Fin (d + 1) → F2)
    (i : Fin r) :
    firstBasisAugmentLinearMap A c i.succ =
      ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c)) i := by
  rfl

/-- `firstBasisAugmentLinearMap A` as a full-row-rank `(d+1) × (r+1)` map. -/
def firstBasisAugmentFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) where
  val := firstBasisAugmentLinearMap A
  property := by
    intro c e hce
    have hzero : c 0 = e 0 := by
      have h := congr_fun hce (0 : Fin (r + 1))
      simpa using h
    have htail : consTailPart d c = consTailPart d e := by
      apply A.2
      ext i
      have h := congr_fun hce i.succ
      simpa using h
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hzero
    · exact congr_fun htail j

@[simp] theorem coe_firstBasisAugmentFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    ((firstBasisAugmentFullRowRankMap A) :
      (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) =
      firstBasisAugmentLinearMap A := by
  rfl

/-- The first row of the augmented matrix is `e₁`. -/
@[simp] theorem firstBasisAugment_apply_single_zero {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    ((firstBasisAugmentFullRowRankMap A :
      FullRowRankMap (Fin (d + 1)) (Fin (r + 1))) :
        (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
      (Pi.single (0 : Fin (d + 1)) (1 : F2)) = firstBasisVector r := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [firstBasisVector]
  · simp [firstBasisVector]

/-- The remaining rows of the augmented matrix are the lifted tail rows. -/
@[simp] theorem firstBasisAugment_apply_single_succ {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (i : Fin d) :
    ((firstBasisAugmentFullRowRankMap A :
      FullRowRankMap (Fin (d + 1)) (Fin (r + 1))) :
        (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
      (Pi.single i.succ (1 : F2)) =
        tailCoordinateLift r
          ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (Pi.single i 1)) := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp [tailCoordinateLift]
  · simp [tailCoordinateLift]

/-- The augmented row space contains the distinguished first basis vector. -/
theorem firstBasisVector_mem_rowSpace_firstBasisAugment {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    firstBasisVector r ∈ (firstBasisAugmentFullRowRankMap A).rowSpace :=
  ⟨Pi.single (0 : Fin (d + 1)) (1 : F2), firstBasisAugment_apply_single_zero A⟩

/-- Each lifted tail row lies in the augmented row space. -/
theorem tailCoordinateLift_row_mem_rowSpace_firstBasisAugment {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (i : Fin d) :
    tailCoordinateLift r
        ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (Pi.single i 1)) ∈
      (firstBasisAugmentFullRowRankMap A).rowSpace :=
  ⟨Pi.single i.succ (1 : F2), firstBasisAugment_apply_single_succ A i⟩

/-- Premultiplying the augmented map by an invertible square map still contains `e₁`. -/
theorem firstBasisVector_mem_rowSpace_firstBasisAugment_comp_square {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1))) :
    firstBasisVector r ∈ ((firstBasisAugmentFullRowRankMap A).comp Q).rowSpace := by
  rw [FullRowRankMap.rowSpace_comp_square_right]
  exact firstBasisVector_mem_rowSpace_firstBasisAugment A

/-- Tail projection of the augmented coefficient action recovers the tail matrix. -/
theorem tailProjection_firstBasisAugment {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (c : Fin (d + 1) → F2) :
    tailProjection r
        (((firstBasisAugmentFullRowRankMap A) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) c) =
      (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c) := by
  rfl

/-- The augmented coefficient action splits into its `e₁` part and lifted tail part. -/
theorem firstBasisAugmentLinearMap_eq_first_add_tail {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) (c : Fin (d + 1) → F2) :
    firstBasisAugmentLinearMap A c =
      c 0 • firstBasisVector r +
        tailCoordinateLift r
          ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c)) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [firstBasisVector]
  · simp [firstBasisVector]

/-- Any lifted vector from the tail row space lies in the augmented row space. -/
theorem tailCoordinateLift_mem_rowSpace_firstBasisAugment_of_mem {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) {v : Fin r → F2} (hv : v ∈ A.rowSpace) :
    tailCoordinateLift r v ∈ (firstBasisAugmentFullRowRankMap A).rowSpace := by
  rcases hv with ⟨c, rfl⟩
  refine ⟨Fin.cons 0 c, ?_⟩
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [tailCoordinateLift]
  · simp [tailCoordinateLift]

/--
The augmented row space is the span of `e₁` together with the lifted tail row
space.  This is the row-space form of the matrix augmentation in TR18-006
Lemma 3.9.
-/
theorem rowSpace_firstBasisAugmentFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    (firstBasisAugmentFullRowRankMap A).rowSpace =
      Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2)) ⊔
        A.rowSpace.map (tailCoordinateLift r) := by
  let P : Submodule F2 (Fin (r + 1) → F2) :=
    Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2))
  let T : Submodule F2 (Fin (r + 1) → F2) := A.rowSpace.map (tailCoordinateLift r)
  apply le_antisymm
  · intro v hv
    rcases hv with ⟨c, rfl⟩
    change firstBasisAugmentLinearMap A c ∈ P ⊔ T
    rw [firstBasisAugmentLinearMap_eq_first_add_tail]
    have hfirst : c 0 • firstBasisVector r ∈ P := by
      exact P.smul_mem (c 0) (Submodule.subset_span (Set.mem_singleton _))
    have htail :
        tailCoordinateLift r
            ((A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c)) ∈ T := by
      exact ⟨
        (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) (consTailPart d c),
        ⟨consTailPart d c, rfl⟩, rfl⟩
    exact (P ⊔ T).add_mem
      ((show P ≤ P ⊔ T from le_sup_left) hfirst)
      ((show T ≤ P ⊔ T from le_sup_right) htail)
  · apply sup_le
    · rw [Submodule.span_le]
      intro v hv
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      exact firstBasisVector_mem_rowSpace_firstBasisAugment A
    · intro v hv
      rcases hv with ⟨w, hw, rfl⟩
      exact tailCoordinateLift_mem_rowSpace_firstBasisAugment_of_mem A hw

/-- The same augmented row-space description after an invertible row-coordinate change. -/
theorem rowSpace_firstBasisAugment_comp_square {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1))) :
    ((firstBasisAugmentFullRowRankMap A).comp Q).rowSpace =
      Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2)) ⊔
        A.rowSpace.map (tailCoordinateLift r) := by
  rw [FullRowRankMap.rowSpace_comp_square_right]
  exact rowSpace_firstBasisAugmentFullRowRankMap A

/-- The added `e₁` line is disjoint from every lifted tail row space. -/
theorem disjoint_span_firstBasisVector_map_tailCoordinateLift_rowSpace {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    Disjoint
      (Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2)))
      (A.rowSpace.map (tailCoordinateLift r)) := by
  exact disjoint_span_firstBasisVector_map_tailCoordinateLift A.rowSpace

/-- Tail projection sends the augmented row space exactly onto the tail row space. -/
theorem map_tailProjection_rowSpace_firstBasisAugment {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    (firstBasisAugmentFullRowRankMap A).rowSpace.map (tailProjection r) = A.rowSpace := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with ⟨c, rfl⟩
    rw [tailProjection_firstBasisAugment]
    exact ⟨consTailPart d c, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨
      (((firstBasisAugmentFullRowRankMap A) :
        (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons 0 c)), ?_, ?_⟩
    · exact ⟨Fin.cons 0 c, rfl⟩
    · rw [tailProjection_firstBasisAugment]
      simp

/--
Tail projection still recovers the tail row space after an invertible
row-coordinate change of the augmented matrix.
-/
theorem map_tailProjection_rowSpace_firstBasisAugment_comp_square {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1))) :
    ((firstBasisAugmentFullRowRankMap A).comp Q).rowSpace.map (tailProjection r) =
      A.rowSpace := by
  rw [FullRowRankMap.rowSpace_comp_square_right]
  exact map_tailProjection_rowSpace_firstBasisAugment A

/-- First-basis augmentation preserves and reflects equality of tail row spaces. -/
theorem rowSpace_firstBasisAugment_eq_iff {d r : ℕ}
    (A B : FullRowRankMap (Fin d) (Fin r)) :
    (firstBasisAugmentFullRowRankMap A).rowSpace =
        (firstBasisAugmentFullRowRankMap B).rowSpace ↔
      A.rowSpace = B.rowSpace := by
  constructor
  · intro h
    rw [← map_tailProjection_rowSpace_firstBasisAugment A,
      ← map_tailProjection_rowSpace_firstBasisAugment B, h]
  · intro h
    rw [rowSpace_firstBasisAugmentFullRowRankMap A,
      rowSpace_firstBasisAugmentFullRowRankMap B, h]

/--
The same equality criterion after arbitrary invertible row-coordinate changes
on both augmented matrices.
-/
theorem rowSpace_firstBasisAugment_comp_square_eq_iff {d r : ℕ}
    (A B : FullRowRankMap (Fin d) (Fin r))
    (Q R : FullRowRankMap (Fin (d + 1)) (Fin (d + 1))) :
    ((firstBasisAugmentFullRowRankMap A).comp Q).rowSpace =
        ((firstBasisAugmentFullRowRankMap B).comp R).rowSpace ↔
      A.rowSpace = B.rowSpace := by
  rw [FullRowRankMap.rowSpace_comp_square_right,
    FullRowRankMap.rowSpace_comp_square_right]
  exact rowSpace_firstBasisAugment_eq_iff A B

/--
If a `(d+1)`-row space contains `e₁`, its tail projection has dimension `d`.
This is the inverse dimension count behind TR18-006 Lemma 3.9.
-/
theorem finrank_map_tailProjection_rowSpace_of_firstBasisVector_mem {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ A.rowSpace) :
    Module.finrank F2 (A.rowSpace.map (tailProjection r)) = d := by
  let P : Submodule F2 (Fin (r + 1) → F2) :=
    Submodule.span F2 ({firstBasisVector r} : Set (Fin (r + 1) → F2))
  let T : Submodule F2 (Fin (r + 1) → F2) :=
    (A.rowSpace.map (tailProjection r)).map (tailCoordinateLift r)
  have hdecomp : A.rowSpace = P ⊔ T :=
    submodule_eq_span_first_sup_lift_map_tailProjection_of_firstBasisVector_mem hfirst
  have hdis : Disjoint P T :=
    disjoint_span_firstBasisVector_map_tailCoordinateLift (A.rowSpace.map (tailProjection r))
  have hsup :
      Module.finrank F2 ↥(P ⊔ T) =
        Module.finrank F2 P + Module.finrank F2 T := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P T
    have hinf : P ⊓ T = ⊥ := hdis.eq_bot
    rw [hinf] at h
    simpa using h
  have hfinP : Module.finrank F2 P = 1 := by
    dsimp [P]
    exact finrank_span_singleton (firstBasisVector_ne_zero r)
  have hfinT :
      Module.finrank F2 T = Module.finrank F2 (A.rowSpace.map (tailProjection r)) := by
    dsimp [T]
    exact finrank_map_tailCoordinateLift r (A.rowSpace.map (tailProjection r))
  have hsum : d + 1 = 1 + Module.finrank F2 (A.rowSpace.map (tailProjection r)) := by
    calc
      d + 1 = Module.finrank F2 A.rowSpace := by
          rw [FullRowRankMap.finrank_rowSpace]
          simp
      _ = Module.finrank F2 ↥(P ⊔ T) := by rw [hdecomp]
      _ = Module.finrank F2 P + Module.finrank F2 T := hsup
      _ = 1 + Module.finrank F2 (A.rowSpace.map (tailProjection r)) := by
          rw [hfinP, hfinT]
  omega

/--
Choose a full-row-rank representative of the tail projection of a row space
containing `e₁`.
-/
def tailProjectionRowSpaceFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ A.rowSpace) :
    FullRowRankMap (Fin d) (Fin r) := by
  let S : Submodule F2 (Fin r → F2) := A.rowSpace.map (tailProjection r)
  let e : (Fin d → F2) ≃ₗ[F2] S :=
    LinearEquiv.ofFinrankEq (Fin d → F2) S (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact (finrank_map_tailProjection_rowSpace_of_firstBasisVector_mem A hfirst).symm)
  refine ⟨S.subtype.comp e.toLinearMap, ?_⟩
  intro x y hxy
  apply e.injective
  apply Subtype.ext
  exact hxy

/-- The chosen tail representative has the requested projected row space. -/
theorem rowSpace_tailProjectionRowSpaceFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ A.rowSpace) :
    (tailProjectionRowSpaceFullRowRankMap A hfirst).rowSpace =
      A.rowSpace.map (tailProjection r) := by
  let S : Submodule F2 (Fin r → F2) := A.rowSpace.map (tailProjection r)
  let e : (Fin d → F2) ≃ₗ[F2] S :=
    LinearEquiv.ofFinrankEq (Fin d → F2) S (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact (finrank_map_tailProjection_rowSpace_of_firstBasisVector_mem A hfirst).symm)
  change LinearMap.range (S.subtype.comp e.toLinearMap) = S
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    exact (e c).2
  · intro hv
    refine ⟨e.symm ⟨v, hv⟩, ?_⟩
    change S.subtype (e (e.symm ⟨v, hv⟩)) = v
    rw [e.apply_symm_apply]
    rfl

/--
Every full-row-rank row space containing `e₁` is the row space of the
first-basis augmentation of its projected tail representative.
-/
theorem rowSpace_firstBasisAugment_tailProjectionRowSpaceFullRowRankMap {d r : ℕ}
    (A : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ A.rowSpace) :
    (firstBasisAugmentFullRowRankMap
      (tailProjectionRowSpaceFullRowRankMap A hfirst)).rowSpace = A.rowSpace := by
  rw [rowSpace_firstBasisAugmentFullRowRankMap,
    rowSpace_tailProjectionRowSpaceFullRowRankMap]
  exact (submodule_eq_span_first_sup_lift_map_tailProjection_of_firstBasisVector_mem hfirst).symm

/--
The tuple action of the augmented matrix sends `(a,x)` to `(a,A x)`.
This is the deterministic part of TR18-006 Lemma 3.9.
-/
theorem tupleLinearMapAction_firstBasisAugment_cons {d r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : FullRowRankMap (Fin d) (Fin r))
    (a : V) (x : HVertex (Fin r) V) :
    tupleLinearMapAction
        ((firstBasisAugmentFullRowRankMap A) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x) =
      Fin.cons a
        (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · unfold tupleLinearMapAction
    rw [firstBasisAugment_apply_single_zero]
    rw [frequencyCombination_cons]
    simp [firstBasisVector]
  · unfold tupleLinearMapAction
    rw [firstBasisAugment_apply_single_succ]
    rw [frequencyCombination_cons]
    simp [tailCoordinateLift]

/--
The tuple action of a premultiplied augmented matrix is the square row action
applied to `(a,A x)`.
-/
theorem tupleLinearMapAction_firstBasisAugment_comp_square_cons
    {d r : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)))
    (a : V) (x : HVertex (Fin r) V) :
    tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x) =
      tupleLinearMapAction (Q : (Fin (d + 1) → F2) →ₗ[F2] (Fin (d + 1) → F2))
        (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  rw [← tupleLinearMapAction_firstBasisAugment_cons A a x]
  rw [tupleLinearMapAction_comp]
  rfl

/--
The tuple action of a rectangular premultiplied augmented matrix is the
rectangular row action applied to `(a,A x)`.  This is the deterministic action
identity used in the avoid-first part of TR18-006 Lemma 3.8.
-/
theorem tupleLinearMapAction_firstBasisAugment_comp_rect_cons
    {d r : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V]
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin d) (Fin (d + 1)))
    (a : V) (x : HVertex (Fin r) V) :
    tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x) =
      tupleLinearMapAction (Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2))
        (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  rw [← tupleLinearMapAction_firstBasisAugment_cons A a x]
  rw [tupleLinearMapAction_comp]
  rfl

/--
Premultiplying the augmented matrix by an invertible row-coordinate change does
not change any basis-invariant function, and the block action is still `(a,A x)`.
This is the deterministic basis-invariance step in TR18-006 Lemma 3.9.
-/
theorem basisInvariant_tupleLinearMapAction_firstBasisAugment_comp_square_cons
    {d r : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V]
    {G : HVertex (Fin (d + 1)) V → ℝ} (hG : BasisInvariant G)
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)))
    (a : V) (x : HVertex (Fin r) V) :
    G (tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x)) =
      G (Fin.cons a
        (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  let Aug : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) :=
    firstBasisAugmentFullRowRankMap A
  have hrow : (Aug.comp Q).rowSpace = Aug.rowSpace :=
    FullRowRankMap.rowSpace_comp_square_right Aug Q
  calc
    G (tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x))
        = G (tupleLinearMapAction
            (Aug : (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a x)) := by
          exact FullRowRankMap.basisInvariant_tupleLinearMapAction_of_rowSpace_eq
            hG (Aug.comp Q) Aug hrow (Fin.cons a x)
    _ = G (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          rw [tupleLinearMapAction_firstBasisAugment_cons]

/--
`basisInvariant_tupleLinearMapAction_firstBasisAugment_comp_square_cons` for the zoom level
`zoomLevel (d + 1) n F` of a basis-invariant `F`. This is the `f_=j(M''M'D)=f_=j(a,Mx)` step from
TR18-006 Lemma 3.8.
-/
theorem zoomLevel_firstBasisAugment_comp_square_cons
    {d r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((d + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin d) (Fin r))
    (Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)))
    (a : V) (x : HVertex (Fin r) V) :
    zoomLevel (d + 1) n F
        (tupleLinearMapAction
          (((firstBasisAugmentFullRowRankMap A).comp Q) :
            (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
          (Fin.cons a x)) =
      zoomLevel (d + 1) n F
        (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  exact basisInvariant_tupleLinearMapAction_firstBasisAugment_comp_square_cons
    (zoomLevel_basisInvariant hF) A Q a x

/--
For a basis-invariant function, summing over the invertible premultiplier in
Lemma 3.9 contributes only the square full-rank count `β_{d+1,d+1}`.
-/
theorem sum_square_basisInvariant_firstBasisAugment_comp_square_cons
    {d r : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V]
    {G : HVertex (Fin (d + 1)) V → ℝ} (hG : BasisInvariant G)
    (A : FullRowRankMap (Fin d) (Fin r)) (a : V) (x : HVertex (Fin r) V) :
    (∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
      G (tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x))) =
      (beta (d + 1) (d + 1) : ℝ) *
        G (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  classical
  calc
    (∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
      G (tupleLinearMapAction
        (((firstBasisAugmentFullRowRankMap A).comp Q) :
          (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
        (Fin.cons a x)))
        = ∑ _Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
            G (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          apply Finset.sum_congr rfl
          intro Q _
          exact basisInvariant_tupleLinearMapAction_firstBasisAugment_comp_square_cons
            hG A Q a x
    _ = (beta (d + 1) (d + 1) : ℝ) *
        G (Fin.cons a
          (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rfl

/--
Zoom-level form of the Lemma 3.9 square-premultiplier sum, after also summing
over the tail matrix `M`.
-/
theorem sum_tail_square_zoomLevel_firstBasisAugment_comp_square_cons
    {d r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((d + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin r) V) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        zoomLevel (d + 1) n F
          (tupleLinearMapAction
            (((firstBasisAugmentFullRowRankMap A).comp Q) :
              (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a x))) =
      (beta (d + 1) (d + 1) : ℝ) *
        ∑ A : FullRowRankMap (Fin d) (Fin r),
          zoomLevel (d + 1) n F
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  classical
  calc
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        zoomLevel (d + 1) n F
          (tupleLinearMapAction
            (((firstBasisAugmentFullRowRankMap A).comp Q) :
              (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
            (Fin.cons a x)))
        = ∑ A : FullRowRankMap (Fin d) (Fin r),
            (beta (d + 1) (d + 1) : ℝ) *
              zoomLevel (d + 1) n F
                (Fin.cons a
                  (tupleLinearMapAction
                    (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          apply Finset.sum_congr rfl
          intro A _
          exact sum_square_basisInvariant_firstBasisAugment_comp_square_cons
            (zoomLevel_basisInvariant hF) A a x
    _ = (beta (d + 1) (d + 1) : ℝ) *
        ∑ A : FullRowRankMap (Fin d) (Fin r),
          zoomLevel (d + 1) n F
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          rw [← Finset.mul_sum]

end Grassmann.Pseudorandom
