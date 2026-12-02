import Games.Unique.ConstraintList

/-!
# Zero-weight identity loops

This file adds a zero-weight identity loop at each vertex of a finite Unique Games instance
(`UG.withZeroIdentityLoops`).  The loops are edges whose constraint is the identity, available for
consistency checks between a vertex and itself; since they have weight zero, adding them preserves
the total weight, the satisfied weight of every labeling and the value of every labeling
(`withZeroIdentityLoops_tot_eq`, `withZeroIdentityLoops_satWeight_eq`,
`withZeroIdentityLoops_val_eq`).
-/

namespace Games.Unique

namespace UG

variable {V Label E : Type*}

/--
Add one zero-weight identity loop at each vertex.

The original edges are embedded as `Sum.inl e` with their endpoints, permutations and weights;
the new loop at `v` is `Sum.inr v`, from `v` to `v`, with permutation `id` and weight `0`.
-/
@[reducible] def withZeroIdentityLoops
    (H : UG V Label E) :
    UG V Label (Sum E V) where
  src
    | Sum.inl e => H.src e
    | Sum.inr v => v
  tgt
    | Sum.inl e => H.tgt e
    | Sum.inr v => v
  π
    | Sum.inl e => H.π e
    | Sum.inr _ => id
  w
    | Sum.inl e => H.w e
    | Sum.inr _ => 0

@[simp]
theorem withZeroIdentityLoops_src_inl
    (H : UG V Label E) (e : E) :
    H.withZeroIdentityLoops.src (Sum.inl e) = H.src e := rfl

@[simp]
theorem withZeroIdentityLoops_src_inr
    (H : UG V Label E) (v : V) :
    H.withZeroIdentityLoops.src (Sum.inr v) = v := rfl

@[simp]
theorem withZeroIdentityLoops_tgt_inl
    (H : UG V Label E) (e : E) :
    H.withZeroIdentityLoops.tgt (Sum.inl e) = H.tgt e := rfl

@[simp]
theorem withZeroIdentityLoops_tgt_inr
    (H : UG V Label E) (v : V) :
    H.withZeroIdentityLoops.tgt (Sum.inr v) = v := rfl

@[simp]
theorem withZeroIdentityLoops_π_inl
    (H : UG V Label E) (e : E) :
    H.withZeroIdentityLoops.π (Sum.inl e) = H.π e := rfl

@[simp]
theorem withZeroIdentityLoops_π_inr
    (H : UG V Label E) (v : V) :
    H.withZeroIdentityLoops.π (Sum.inr v) = id := rfl

@[simp]
theorem withZeroIdentityLoops_w_inl
    (H : UG V Label E) (e : E) :
    H.withZeroIdentityLoops.w (Sum.inl e) = H.w e := rfl

@[simp]
theorem withZeroIdentityLoops_w_inr
    (H : UG V Label E) (v : V) :
    H.withZeroIdentityLoops.w (Sum.inr v) = 0 := rfl

@[simp]
theorem withZeroIdentityLoops_real_sat_iff
    (H : UG V Label E) (F : V → Label) (e : E) :
    H.withZeroIdentityLoops.sat F (Sum.inl e) ↔ H.sat F e := by
  rfl

@[simp]
theorem withZeroIdentityLoops_loop_sat
    (H : UG V Label E) (F : V → Label) (v : V) :
    H.withZeroIdentityLoops.sat F (Sum.inr v) := by
  simp [UG.sat]

variable [Fintype V] [Fintype E]

/-- Adding the zero-weight loops does not change the total weight. -/
@[simp]
theorem withZeroIdentityLoops_tot_eq
    (H : UG V Label E) :
    H.withZeroIdentityLoops.tot = H.tot := by
  simp [UG.tot]

/-- Adding the zero-weight loops does not change the satisfied weight of a labeling `F`. -/
@[simp]
theorem withZeroIdentityLoops_satWeight_eq
    (H : UG V Label E) (F : V → Label) :
    H.withZeroIdentityLoops.satWeight F = H.satWeight F := by
  unfold UG.satWeight
  simp [withZeroIdentityLoops]
  refine Finset.sum_congr rfl ?_
  intro e _
  simp [UG.sat]
  rfl

/-- Adding the zero-weight loops does not change the value of a labeling `F`. -/
@[simp]
theorem withZeroIdentityLoops_val_eq
    (H : UG V Label E) (F : V → Label) :
    H.withZeroIdentityLoops.val F = H.val F := by
  simp [UG.val]

end UG

end Games.Unique
