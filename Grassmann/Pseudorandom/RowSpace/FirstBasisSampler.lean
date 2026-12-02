import Grassmann.Pseudorandom.RowSpace.FirstBasisAugmentation
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# First-basis sampler fibers

This file proves the finite fiber count behind Lemma 3.9 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). For a fixed full-row-rank target
whose row space contains `e₁`, the tail matrices whose first-basis augmentation has that row space
are exactly the ordered bases of the target's projected tail row space, so there are `β_{d,d}` of
them. Consequently, sampling a tail matrix, augmenting it by `e₁` and premultiplying by an
invertible matrix produces every target containing `e₁` exactly `β_{d,d}` times
(`sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst`). The file also gives the
zoom-level and counting forms used in Lemma 3.8.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

/-- Full-row-rank targets whose row space contains `e₁` form a finite type. -/
instance fintypeRowSpaceContainsFirst {d r : ℕ} :
    Fintype {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
      firstBasisVector r ∈ B.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/--
For a target row space containing `e₁`, equality of an augmented tail row space
with the target row space is equivalent to equality of the tail row space with
the projected target row space.
-/
def firstBasisAugmentRowSpaceEqEquivTailRowSpaceEq {d r : ℕ}
    (B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ B.rowSpace) :
    {A : FullRowRankMap (Fin d) (Fin r) //
      (firstBasisAugmentFullRowRankMap A).rowSpace = B.rowSpace} ≃
      {A : FullRowRankMap (Fin d) (Fin r) //
        A.rowSpace = (tailProjectionRowSpaceFullRowRankMap B hfirst).rowSpace} where
  toFun A := ⟨A.1, by
    have htarget :
        B.rowSpace =
          (firstBasisAugmentFullRowRankMap
            (tailProjectionRowSpaceFullRowRankMap B hfirst)).rowSpace :=
      (rowSpace_firstBasisAugment_tailProjectionRowSpaceFullRowRankMap B hfirst).symm
    have haug :
        (firstBasisAugmentFullRowRankMap A.1).rowSpace =
          (firstBasisAugmentFullRowRankMap
            (tailProjectionRowSpaceFullRowRankMap B hfirst)).rowSpace := by
      rw [A.2, htarget]
    exact (rowSpace_firstBasisAugment_eq_iff A.1
      (tailProjectionRowSpaceFullRowRankMap B hfirst)).mp haug⟩
  invFun A := ⟨A.1, by
    have haug := (rowSpace_firstBasisAugment_eq_iff A.1
      (tailProjectionRowSpaceFullRowRankMap B hfirst)).mpr A.2
    rwa [rowSpace_firstBasisAugment_tailProjectionRowSpaceFullRowRankMap B hfirst] at haug⟩
  left_inv A := by
    apply Subtype.ext
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl

/--
For a fixed target row space containing `e₁`, exactly `β d d` ordered tail
matrices augment to that row space.
-/
theorem card_firstBasisAugmentRowSpaceEqFiber_fin {d r : ℕ}
    (B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)))
    (hfirst : firstBasisVector r ∈ B.rowSpace) :
    Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
      (firstBasisAugmentFullRowRankMap A).rowSpace = B.rowSpace} =
      beta d d := by
  calc
    Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
        (firstBasisAugmentFullRowRankMap A).rowSpace = B.rowSpace}
        =
          Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
            A.rowSpace = (tailProjectionRowSpaceFullRowRankMap B hfirst).rowSpace} := by
          exact Fintype.card_congr
            (firstBasisAugmentRowSpaceEqEquivTailRowSpaceEq B hfirst)
    _ = beta d d :=
          by
            unfold beta
            exact FullRowRankMap.card_sameRowSpaceFiber
              (tailProjectionRowSpaceFullRowRankMap B hfirst)

/--
Reindexing of the incidence pairs `(A, B)` with `rowSpace B` equal to the augmented row space of
`A` (so containing `e₁`), from "first `A`, then `B`" to "first `B`, then `A`".
-/
def firstBasisAugmentSameRowSpacePairsEquiv {d r : ℕ} :
    (Σ A : FullRowRankMap (Fin d) (Fin r),
      {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
        B.rowSpace = (firstBasisAugmentFullRowRankMap A).rowSpace}) ≃
      (Σ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace},
        {A : FullRowRankMap (Fin d) (Fin r) //
          (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace}) where
  toFun p :=
    ⟨⟨p.2.1, by
      rw [p.2.2]
      exact firstBasisVector_mem_rowSpace_firstBasisAugment p.1⟩,
      ⟨p.1, p.2.2.symm⟩⟩
  invFun p := ⟨p.2.1, ⟨p.1.1, p.2.2.symm⟩⟩
  left_inv p := by
    rcases p with ⟨A, ⟨B, hB⟩⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨B, hfirst⟩, ⟨A, hA⟩⟩
    rfl

/--
TR18-006 Lemma 3.9 in finite-sum form: sampling a tail matrix, augmenting by
`e₁`, and then premultiplying by a square full-rank matrix counts each target
full-row-rank map whose row space contains `e₁` exactly `β d d` times.
-/
theorem sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst {d r : ℕ}
    (f : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) → ℝ) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        f ((firstBasisAugmentFullRowRankMap A).comp Q)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace}, f B.1 := by
  classical
  calc
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        f ((firstBasisAugmentFullRowRankMap A).comp Q))
        = ∑ A : FullRowRankMap (Fin d) (Fin r),
            ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
              B.rowSpace = (firstBasisAugmentFullRowRankMap A).rowSpace}, f B.1 := by
          apply Finset.sum_congr rfl
          intro A _
          exact Equiv.sum_comp
            (FullRowRankMap.sameRowSpaceEquiv (firstBasisAugmentFullRowRankMap A))
            (fun B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
              B.rowSpace = (firstBasisAugmentFullRowRankMap A).rowSpace} => f B.1)
    _ = ∑ p : (Σ A : FullRowRankMap (Fin d) (Fin r),
          {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
            B.rowSpace = (firstBasisAugmentFullRowRankMap A).rowSpace}), f p.2.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ q : (Σ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
            firstBasisVector r ∈ B.rowSpace},
          {A : FullRowRankMap (Fin d) (Fin r) //
            (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace}),
          f q.1.1 := by
          let e := firstBasisAugmentSameRowSpacePairsEquiv (d := d) (r := r)
          simpa [e, firstBasisAugmentSameRowSpacePairsEquiv] using
            (Equiv.sum_comp e
              (fun q : (Σ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
                  firstBasisVector r ∈ B.rowSpace},
                {A : FullRowRankMap (Fin d) (Fin r) //
                  (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace}) =>
                f q.1.1))
    _ = ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
            firstBasisVector r ∈ B.rowSpace},
          ∑ _A : {A : FullRowRankMap (Fin d) (Fin r) //
            (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace},
            f B.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
            firstBasisVector r ∈ B.rowSpace},
          (Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
            (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace} : ℝ) *
            f B.1 := by
          apply Finset.sum_congr rfl
          intro B _
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
            firstBasisVector r ∈ B.rowSpace},
          (beta d d : ℝ) * f B.1 := by
          apply Finset.sum_congr rfl
          intro B _
          have hcard :
              (Fintype.card {A : FullRowRankMap (Fin d) (Fin r) //
                (firstBasisAugmentFullRowRankMap A).rowSpace = B.1.rowSpace} : ℝ) =
                (beta d d : ℝ) := by
            exact_mod_cast card_firstBasisAugmentRowSpaceEqFiber_fin B.1 B.2
          rw [hcard]
    _ = (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace}, f B.1 := by
          rw [Finset.mul_sum]

/--
Tuple-action form of the first-basis sampler sum identity.  This is the form
used when applying Lemma 3.9 to functions of `M x`.
-/
theorem sum_tupleLinearMapAction_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst
    {d r : ℕ} {V : Type*} [AddCommMonoid V] [Module F2 V]
    (G : HVertex (Fin (d + 1)) V → ℝ) (x : HVertex (Fin (r + 1)) V) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        G (tupleLinearMapAction
          (((firstBasisAugmentFullRowRankMap A).comp Q) :
            (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace},
          G (tupleLinearMapAction
            (B.1 : (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) :=
  sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst
    (fun B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) =>
      G (tupleLinearMapAction
        (B : (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2)) x))

/--
The part of TR18-006 Lemma 3.8 over targets containing `e₁`: for basis-invariant `F`,
`β_{d,d}` times the sum over full-row-rank `B` with `e₁ ∈ rowSpace B` of
`zoomLevel (d + 1) n F (B (a, x))` equals `β_{d+1,d+1}` times the sum over tail matrices `A` of
`zoomLevel (d + 1) n F (a, A x)`. It combines the Lemma 3.9 sampler with basis invariance of
`zoomLevel`.
-/
theorem beta_mul_sum_containsFirst_zoomLevel_eq_square_beta_mul_tail_sum
    {d r n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((d + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin r) V) :
    (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace},
          zoomLevel (d + 1) n F
            (tupleLinearMapAction
              (B.1 : (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Fin.cons a x)) =
      (beta (d + 1) (d + 1) : ℝ) *
        ∑ A : FullRowRankMap (Fin d) (Fin r),
          zoomLevel (d + 1) n F
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
  classical
  have hsampler :=
    sum_tupleLinearMapAction_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst
      (G := fun y : HVertex (Fin (d + 1)) V => zoomLevel (d + 1) n F y)
      (x := Fin.cons a x)
  calc
    (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace},
          zoomLevel (d + 1) n F
            (tupleLinearMapAction
              (B.1 : (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Fin.cons a x))
        =
          ∑ A : FullRowRankMap (Fin d) (Fin r),
            ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
              zoomLevel (d + 1) n F
                (tupleLinearMapAction
                  (((firstBasisAugmentFullRowRankMap A).comp Q) :
                    (Fin (d + 1) → F2) →ₗ[F2] (Fin (r + 1) → F2))
                  (Fin.cons a x)) := by
          exact hsampler.symm
    _ = (beta (d + 1) (d + 1) : ℝ) *
        ∑ A : FullRowRankMap (Fin d) (Fin r),
          zoomLevel (d + 1) n F
            (Fin.cons a
              (tupleLinearMapAction (A : (Fin d → F2) →ₗ[F2] (Fin r → F2)) x)) := by
          exact sum_tail_square_zoomLevel_firstBasisAugment_comp_square_cons hF a x

/--
Count form of the sampler identity: `β_{d,d}` times the number of full-row-rank
`(d+1) × (r+1)` maps whose row space contains `e₁` equals `β_{d,r} · β_{d+1,d+1}`.
-/
theorem beta_mul_card_rowSpaceContainsFirst_fin (d r : ℕ) :
    beta d d *
      Fintype.card {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
        firstBasisVector r ∈ B.rowSpace} =
      beta d r * beta (d + 1) (d + 1) := by
  classical
  have hsum :=
    sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst
      (d := d) (r := r) (fun _ : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) => 1)
  simp [beta, Finset.sum_const, nsmul_eq_mul] at hsum
  exact_mod_cast hsum.symm

/--
The number of full-row-rank `(d+1) × (r+1)` maps whose row space contains `e₁`, divided by
`β_{d+1,d+1}`, is `β_{d,r} / β_{d,d}`. This is the finite count behind TR18-006 Lemma 3.8,
equation (5), with `d = j - 1`.
-/
theorem real_card_rowSpaceContainsFirst_div_beta_succ_self_eq_beta_div_beta
    (d r : ℕ) :
    (Fintype.card {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
      firstBasisVector r ∈ B.rowSpace} : ℝ) / (beta (d + 1) (d + 1) : ℝ) =
      (beta d r : ℝ) / (beta d d : ℝ) := by
  have hcard :
      (beta d d : ℝ) *
        (Fintype.card {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace} : ℝ) =
        (beta d r : ℝ) * (beta (d + 1) (d + 1) : ℝ) := by
    exact_mod_cast beta_mul_card_rowSpaceContainsFirst_fin d r
  have hbd : (beta d d : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero d
  have hbs : (beta (d + 1) (d + 1) : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero (d + 1)
  calc
    (Fintype.card {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
      firstBasisVector r ∈ B.rowSpace} : ℝ) / (beta (d + 1) (d + 1) : ℝ)
        =
          ((beta d d : ℝ) *
            (Fintype.card {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
              firstBasisVector r ∈ B.rowSpace} : ℝ)) /
            ((beta d d : ℝ) * (beta (d + 1) (d + 1) : ℝ)) := by
          field_simp [hbd, hbs]
    _ = ((beta d r : ℝ) * (beta (d + 1) (d + 1) : ℝ)) /
          ((beta d d : ℝ) * (beta (d + 1) (d + 1) : ℝ)) := by
          rw [hcard]
    _ = (beta d r : ℝ) / (beta d d : ℝ) := by
          field_simp [hbd, hbs]

end Grassmann.Pseudorandom
