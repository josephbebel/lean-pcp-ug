import Grassmann.Pseudorandom.RowSpace.AvoidFirstSampler
import Grassmann.Pseudorandom.RowSpace.FirstBasisAugmentation
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# First-basis sampler avoiding the first coordinate

Lemma 3.10 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), samples a full-row-rank `d × (r+1)` matrix whose row space does not
contain `e₁` by first sampling a full-row-rank `d × r` tail matrix `A`, augmenting it by `e₁`
(`firstBasisAugmentFullRowRankMap`), and composing with a full-row-rank `d × (d+1)` matrix whose
row space avoids `e₁`. This file proves that each target is produced exactly `β_{d,d}` times
(`sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst`), in summation, tuple-action
and zoom-level form, and the resulting count identity `beta_mul_card_rowSpaceAvoidsFirst_fin`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

/-- The first image of a first-basis augmentation is the ambient `e₁`. -/
@[simp] theorem fullRowRankFirstImage_firstBasisAugment {d r : ℕ}
    (A : FullRowRankMap (Fin d) (Fin r)) :
    fullRowRankFirstImage (firstBasisAugmentFullRowRankMap A) = firstBasisVector r := by
  unfold fullRowRankFirstImage
  exact firstBasisAugment_apply_single_zero A

/--
If a `d`-row space in `F₂^(r+1)` avoids `e₁`, its tail projection has dimension
`d`.
-/
theorem finrank_map_tailProjection_rowSpace_of_firstBasisVector_notMem {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) (hnot : firstBasisVector r ∉ B.rowSpace) :
    Module.finrank F2 (B.rowSpace.map (tailProjection r)) = d := by
  let tailOn : B.rowSpace →ₗ[F2] (Fin r → F2) := tailProjectionOn r B.rowSpace
  have hinj : Function.Injective tailOn :=
    tailProjectionOn_injective (r := r) (D := B.rowSpace) hnot
  have hrange : LinearMap.range tailOn = B.rowSpace.map (tailProjection r) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, FullRowRankMap.finrank_rowSpace B]
  simp

/-- A full-row-rank representative of the projected tail row space. -/
def tailProjectionAvoidFirstRowSpaceFullRowRankMap {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) (hnot : firstBasisVector r ∉ B.rowSpace) :
    FullRowRankMap (Fin d) (Fin r) := by
  let S : Submodule F2 (Fin r → F2) := B.rowSpace.map (tailProjection r)
  let e : (Fin d → F2) ≃ₗ[F2] S :=
    LinearEquiv.ofFinrankEq (Fin d → F2) S (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact (finrank_map_tailProjection_rowSpace_of_firstBasisVector_notMem B hnot).symm)
  refine ⟨S.subtype.comp e.toLinearMap, ?_⟩
  intro x y hxy
  apply e.injective
  apply Subtype.ext
  exact hxy

/-- The chosen representative has exactly the projected tail row space. -/
theorem rowSpace_tailProjectionAvoidFirstRowSpaceFullRowRankMap {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) (hnot : firstBasisVector r ∉ B.rowSpace) :
    (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace =
      B.rowSpace.map (tailProjection r) := by
  let S : Submodule F2 (Fin r → F2) := B.rowSpace.map (tailProjection r)
  let e : (Fin d → F2) ≃ₗ[F2] S :=
    LinearEquiv.ofFinrankEq (Fin d → F2) S (by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact (finrank_map_tailProjection_rowSpace_of_firstBasisVector_notMem B hnot).symm)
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

/-- First-basis augmentation containment fibers are finite. -/
instance fintypeFirstBasisAugmentContainsRowSpace {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) :
    Fintype {A : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace} := by
  classical
  exact Fintype.ofFinite _

/--
For a target row space avoiding `e₁`, containment in a first-basis augmentation
is equivalent to equality of tail row spaces with the target's projected tail.
-/
def firstBasisAugmentContainsAvoidRowSpaceEquivTailRowSpaceEq {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) (hnot : firstBasisVector r ∉ B.rowSpace) :
    {A : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace} ≃
      {A : FullRowRankMap (Fin d) (Fin r) //
        A.rowSpace = (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace} where
  toFun A := ⟨A.1, by
    have hproj :
        B.rowSpace.map (tailProjection r) ≤ A.1.rowSpace := by
      rw [← map_tailProjection_rowSpace_firstBasisAugment A.1]
      exact Submodule.map_mono A.2
    have hrep :
        (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace ≤ A.1.rowSpace := by
      rwa [rowSpace_tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot]
    have heq :
        (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace = A.1.rowSpace := by
      apply Submodule.eq_of_le_of_finrank_eq hrep
      rw [FullRowRankMap.finrank_rowSpace, FullRowRankMap.finrank_rowSpace]
    exact heq.symm⟩
  invFun A := ⟨A.1, by
    intro v hv
    have htailA : tailProjection r v ∈ A.1.rowSpace := by
      have hproj : tailProjection r v ∈ B.rowSpace.map (tailProjection r) :=
        ⟨v, hv, rfl⟩
      have hrep : tailProjection r v ∈
          (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace := by
        rwa [rowSpace_tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot]
      rw [A.2]
      exact hrep
    have hfirst :
        firstBasisVector r ∈ (firstBasisAugmentFullRowRankMap A.1).rowSpace :=
      firstBasisVector_mem_rowSpace_firstBasisAugment A.1
    have htail :
        tailCoordinateLift r (tailProjection r v) ∈
          (firstBasisAugmentFullRowRankMap A.1).rowSpace :=
      tailCoordinateLift_mem_rowSpace_firstBasisAugment_of_mem A.1 htailA
    have hdecomp :
        v = v 0 • firstBasisVector r + tailCoordinateLift r (tailProjection r v) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [firstBasisVector, tailCoordinateLift]
      · simp [firstBasisVector, tailCoordinateLift, tailProjection]
    rw [hdecomp]
    exact (firstBasisAugmentFullRowRankMap A.1).rowSpace.add_mem
      ((firstBasisAugmentFullRowRankMap A.1).rowSpace.smul_mem (v 0) hfirst)
      htail⟩
  left_inv A := by
    apply Subtype.ext
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl

/-- For a target `B` whose row space avoids `e₁`, exactly `β_{d,d}` tail matrices `A` have
`rowSpace B ≤ rowSpace (firstBasisAugmentFullRowRankMap A)`. -/
theorem card_firstBasisAugmentContainsAvoidRowSpaceFiber_fin {d r : ℕ}
    (B : FullRowRankMap (Fin d) (Fin (r + 1))) (hnot : firstBasisVector r ∉ B.rowSpace) :
    Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
      B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace} =
      beta d d := by
  calc
    Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
        B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace}
        =
          Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
            A.rowSpace = (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot).rowSpace} := by
          exact Fintype.card_congr
            (firstBasisAugmentContainsAvoidRowSpaceEquivTailRowSpaceEq B hnot)
    _ = beta d d :=
          by
            unfold beta
            exact FullRowRankMap.card_sameRowSpaceFiber
              (tailProjectionAvoidFirstRowSpaceFullRowRankMap B hnot)

/-- Reindexing of the incidence pairs `(A, B)`, with `rowSpace B` inside the augmented row space
of `A` and avoiding `e₁`, from "first `A`, then `B`" to "first `B`, then `A`". -/
def firstBasisAugmentAvoidPairsEquiv {d r : ℕ} :
    (Σ A : FullRowRankMap (Fin d) (Fin r),
      {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
        B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace ∧
          fullRowRankFirstImage (firstBasisAugmentFullRowRankMap A) ∉ B.rowSpace}) ≃
      (Σ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace},
        {A : FullRowRankMap (Fin d) (Fin r) //
          B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace}) where
  toFun p := ⟨⟨p.2.1, by
    intro hmem
    exact p.2.2.2 (by
      have hfirst :=
        fullRowRankFirstImage_firstBasisAugment p.1
      simp [hfirst] at hmem ⊢
      exact hmem)⟩, ⟨p.1, p.2.2.1⟩⟩
  invFun p := ⟨p.2.1, ⟨p.1.1, p.2.2, by
    intro hmem
    exact p.1.2 (by
      have hfirst :=
        fullRowRankFirstImage_firstBasisAugment p.2.1
      simp [hfirst] at hmem
      exact hmem)⟩⟩
  left_inv p := by
    rcases p with ⟨A, ⟨B, hle, hnot⟩⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨B, hnot⟩, ⟨A, hle⟩⟩
    rfl

/--
TR18-006 Lemma 3.10 in finite-sum form: first-basis augmenting a tail matrix
and then composing with an `e₁`-avoiding map counts each target avoiding `e₁`
exactly `β d d` times.
-/
theorem sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst {d r : ℕ}
    (f : FullRowRankMap (Fin d) (Fin (r + 1)) → ℝ) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        f ((firstBasisAugmentFullRowRankMap A).comp Q.1)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace}, f B.1 := by
  classical
  calc
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        f ((firstBasisAugmentFullRowRankMap A).comp Q.1))
        = ∑ A : FullRowRankMap (Fin d) (Fin r),
            ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
              B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace ∧
                fullRowRankFirstImage (firstBasisAugmentFullRowRankMap A) ∉ B.rowSpace},
              f B.1 := by
          apply Finset.sum_congr rfl
          intro A _
          exact sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage
            (firstBasisAugmentFullRowRankMap A) f
    _ = ∑ p : (Σ A : FullRowRankMap (Fin d) (Fin r),
          {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
            B.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace ∧
              fullRowRankFirstImage (firstBasisAugmentFullRowRankMap A) ∉ B.rowSpace}),
          f p.2.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ q : (Σ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
            firstBasisVector r ∉ B.rowSpace},
          {A : FullRowRankMap (Fin d) (Fin r) //
            B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace}),
          f q.1.1 := by
          let e := firstBasisAugmentAvoidPairsEquiv (d := d) (r := r)
          simpa [e, firstBasisAugmentAvoidPairsEquiv] using
            (Equiv.sum_comp e
              (fun q : (Σ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
                  firstBasisVector r ∉ B.rowSpace},
                {A : FullRowRankMap (Fin d) (Fin r) //
                  B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace}) =>
                f q.1.1))
    _ = ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
            firstBasisVector r ∉ B.rowSpace},
          ∑ _A : {A : FullRowRankMap (Fin d) (Fin r) //
            B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace},
            f B.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
            firstBasisVector r ∉ B.rowSpace},
          (Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
            B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace} : ℝ) *
            f B.1 := by
          apply Finset.sum_congr rfl
          intro B _
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
            firstBasisVector r ∉ B.rowSpace},
          (beta d d : ℝ) * f B.1 := by
          apply Finset.sum_congr rfl
          intro B _
          have hcard :
              (Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
                B.1.rowSpace ≤ (firstBasisAugmentFullRowRankMap A).rowSpace} : ℝ) =
                (beta d d : ℝ) := by
            exact_mod_cast card_firstBasisAugmentContainsAvoidRowSpaceFiber_fin B.1 B.2
          rw [hcard]
    _ = (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace}, f B.1 := by
          rw [Finset.mul_sum]

/-- `sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst` for functions of the
tuple `tupleLinearMapAction ((firstBasisAugmentFullRowRankMap A).comp Q) x`. -/
theorem sum_tupleLinearMapAction_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst
    {d r : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (G : HVertex (Fin d) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        G (tupleLinearMapAction
          (((firstBasisAugmentFullRowRankMap A).comp Q.1) :
            (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace},
          G (tupleLinearMapAction
            (B.1 : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) :=
  sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst
    (fun B : FullRowRankMap (Fin d) (Fin (r + 1)) =>
      G (tupleLinearMapAction (B : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))

/--
TR18-006 Lemma 3.10 in the form used in the proof of Lemma 3.8: summing the zoom level
`zoomLevel d n F` of `Q (a, A x)` over tail matrices `A` and `e₁`-avoiding `Q` gives `β_{d,d}`
times the sum over all `e₁`-avoiding targets `B` of `zoomLevel d n F (B (a, x))`.
-/
theorem sum_tail_avoidFirst_zoomLevel_firstBasisAugment_comp_cons
    {d r n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (d + n)) V → ℝ) (a : V) (x : HVertex (Fin r) V) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        zoomLevel d n F
          (tupleLinearMapAction (Q.1 : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2))
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)))) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace},
          zoomLevel d n F
            (tupleLinearMapAction
              (B.1 : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a x)) := by
  classical
  calc
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        zoomLevel d n F
          (tupleLinearMapAction (Q.1 : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2))
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x))))
        = ∑ A : FullRowRankMap (Fin d) (Fin r),
            ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
              firstBasisVector d ∉ Q.rowSpace},
              zoomLevel d n F
                (tupleLinearMapAction
                  (((firstBasisAugmentFullRowRankMap A).comp Q.1) :
                    (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2))
                  (Fin.cons a x)) := by
          apply Finset.sum_congr rfl
          intro A _
          apply Finset.sum_congr rfl
          intro Q _
          rw [tupleLinearMapAction_firstBasisAugment_comp_rect_cons]
    _ = (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace},
          zoomLevel d n F
            (tupleLinearMapAction
              (B.1 : (Fin d → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a x)) := by
          exact
            sum_tupleLinearMapAction_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst
              (fun y : HVertex (Fin d) V => zoomLevel d n F y) (Fin.cons a x)

/--
Count form of the sampler identity: `β_{d,d}` times the number of full-row-rank `d × (r+1)` maps
avoiding `e₁` equals `β_{d,r}` times the number of full-row-rank `d × (d+1)` maps avoiding `e₁`.
-/
theorem beta_mul_card_rowSpaceAvoidsFirst_fin (d r : ℕ) :
    beta d d *
      Fintype.card {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
        firstBasisVector r ∉ B.rowSpace} =
      beta d r *
        Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
          firstBasisVector d ∉ Q.rowSpace} := by
  classical
  have hsum :=
    sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst
      (d := d) (r := r) (fun _ : FullRowRankMap (Fin d) (Fin (r + 1)) => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hsum
  change (beta d r : ℝ) *
      (Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace} : ℝ) =
      (beta d d : ℝ) *
        (Fintype.card {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace} : ℝ) at hsum
  exact_mod_cast hsum.symm

end Grassmann.Pseudorandom
