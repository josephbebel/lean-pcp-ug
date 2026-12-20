import UniqueGames.BKS.Shortcode.NiceSet
import UniqueGames.BKS.Chart.Homomorphism

/-!
# Transporting nice sets across the BKS Grassmann chart

Lemma 3.7 of Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2
conjecture*, says that nice sets correspond to nice sets under the chart `φ_B`.  This file proves
the algebra behind it for the standard chart.

A list of right constraints `M qᵢ = tᵢ` on `M` is equivalent to the graph subspace of `M` lying
inside the intersection of the corresponding hyperplane kernels (`rightConstraintKernel`).  Dually,
a left constraint `rⱼᵀ M = sⱼ` forces `graphSubmodule M` to contain the point `(rⱼ, sⱼ)`, so a
list of left constraints is equivalent to a span-inclusion condition (`leftConstraintSpan`).
Together these give `NiceSet.Holds_iff`: a nice set holds at `M` exactly when the graph of `M`
lies in a Grassmann interval `A ≤ L ≤ B`, with `dim A` and `codim B` bounded by the numbers of
constraints.

The last section goes the other way: every interval `A ≤ L ≤ B` is cut out by a nice set
`niceSetOfInterval A B` with `dim A` left constraints and `codim B` right constraints
(`NiceSet.Holds_niceSetOfInterval_iff`).
-/

noncomputable section

namespace UniqueGames.BKS

open scoped Matrix
open Boolean Grassmann

/-- The intersection, inside the chart ambient space, of the hyperplane
kernels of the right-constraint functionals for a whole list of right
constraints. This is the Grassmann-side rendering of a list of right
affine constraints `M qᵢ = tᵢ`. -/
def rightConstraintKernel {ell m : ℕ} (cs : List (RightConstraint ell m)) :
    Submodule F2 (ChartAmbient ell m) :=
  ⨅ c ∈ cs, LinearMap.ker (rightConstraintFunctional c.1 c.2)

/-- **Right constraints as a Grassmann intersection condition.** A matrix `M`
satisfies every right affine constraint `M qᵢ = tᵢ` in a list `cs` exactly
when its graph subspace lies in `rightConstraintKernel cs`. This generalizes
`mulVec_eq_iff_graphSubmodule_le_ker` from a single right constraint to a
list, by intersecting the single-constraint kernel conditions. -/
theorem forall_mulVec_eq_iff_graphSubmodule_le_rightConstraintKernel {ell m : ℕ}
    (M : Mat ell m) (cs : List (RightConstraint ell m)) :
    (∀ c ∈ cs, M *ᵥ c.1 = c.2) ↔ graphSubmodule M ≤ rightConstraintKernel cs := by
  simp only [rightConstraintKernel, le_iInf_iff]
  constructor
  · intro h c hc
    exact (mulVec_eq_iff_graphSubmodule_le_ker M c.1 c.2).mp (h c hc)
  · intro h c hc
    exact (mulVec_eq_iff_graphSubmodule_le_ker M c.1 c.2).mpr (h c hc)

/-- **Right-constraint transport of `NiceSet.Holds` across the chart.** When a
nice set `T` carries no left constraints, `T.Holds M` reduces to its right
conjunct, which transports directly to a Grassmann hyperplane-intersection
condition via `forall_mulVec_eq_iff_graphSubmodule_le_rightConstraintKernel`.
This is the right-constraint-only case of BKS Lemma 3.7;
`NiceSet.Holds_iff` below handles both left and right constraints. -/
theorem NiceSet.Holds_iff_graphSubmodule_le_rightConstraintKernel_of_left_nil
    {ell n : ℕ} (T : NiceSet ell n) (hleft : T.left = []) (M : Mat ell n) :
    T.Holds M ↔ graphSubmodule M ≤ rightConstraintKernel T.right := by
  unfold NiceSet.Holds
  rw [hleft, and_iff_left (by simp)]
  exact forall_mulVec_eq_iff_graphSubmodule_le_rightConstraintKernel M T.right

/-- Peeling one constraint off `rightConstraintKernel`: the intersection cut out by `c :: cs`
is the kernel of `c`'s own functional met with the intersection cut out by `cs`. -/
theorem rightConstraintKernel_cons {ell m : ℕ} (c : RightConstraint ell m)
    (cs : List (RightConstraint ell m)) :
    rightConstraintKernel (c :: cs) =
      LinearMap.ker (rightConstraintFunctional c.1 c.2) ⊓ rightConstraintKernel cs := by
  ext x
  simp only [rightConstraintKernel, Submodule.mem_iInf, Submodule.mem_inf, List.mem_cons,
    forall_eq_or_imp]

/-- **Complexity bound for the right-constraint transport.** The Grassmann-side hyperplane
intersection cut out by a list of right constraints has codimension at most the length of the
list: each constraint's kernel costs at most one dimension of codimension
(`Grassmann.submoduleCodim_ker_linearMap_to_f2` when the functional is nonzero, `0`
when it degenerates to the zero functional), and `Grassmann.submoduleCodim_inf_le`
bounds the intersection's codimension by the sum of the individual codimensions. This is the
claim, implicit in BKS Lemma 3.7, that transporting a nice set across the chart does not increase
its constraint count. -/
theorem submoduleCodim_rightConstraintKernel_le {ell m : ℕ}
    (cs : List (RightConstraint ell m)) :
    Grassmann.submoduleCodim (rightConstraintKernel cs) ≤ cs.length := by
  induction cs with
  | nil => simp [rightConstraintKernel]
  | cons c cs ih =>
    rw [rightConstraintKernel_cons, List.length_cons]
    have hstep := Grassmann.submoduleCodim_inf_le
      (LinearMap.ker (rightConstraintFunctional c.1 c.2)) (rightConstraintKernel cs)
    have hone : Grassmann.submoduleCodim
        (LinearMap.ker (rightConstraintFunctional c.1 c.2)) ≤ 1 := by
      by_cases hφ : rightConstraintFunctional c.1 c.2 = 0
      · simp [hφ]
      · rw [Grassmann.submoduleCodim_ker_linearMap_to_f2 hφ]
    omega

/-- **Vertex-level right-constraint transport of `NiceSet.Holds`.** The vertex form of
`NiceSet.Holds_iff_graphSubmodule_le_rightConstraintKernel_of_left_nil`, matching the paper's own
framing of the transported condition as a condition on Grassmann *vertices* `L` rather than on a
chosen chart matrix: for a full-projection vertex `L` with chart matrix `chartMatrix hL`, a
left-nil nice set `T` holds at `chartMatrix hL` exactly when `L` (as a submodule) sits inside the
right-constraint kernel of `T.right`. -/
theorem NiceSet.Holds_chartMatrix_iff_le_rightConstraintKernel_of_left_nil {ell n : ℕ}
    {L : GrVertex ell (ChartAmbient ell n)} (hL : FullProjection L) (T : NiceSet ell n)
    (hleft : T.left = []) :
    T.Holds (chartMatrix hL) ↔
      (L : Submodule F2 (ChartAmbient ell n)) ≤ rightConstraintKernel T.right := by
  have hEq : graphSubmodule (chartMatrix hL) = (L : Submodule F2 (ChartAmbient ell n)) :=
    congrArg Subtype.val (graphVertex_chartMatrix hL)
  rw [NiceSet.Holds_iff_graphSubmodule_le_rightConstraintKernel_of_left_nil T hleft (chartMatrix hL),
    hEq]

/-- The span, inside the chart ambient space, of the points forced into `graphSubmodule M` by a
whole list of left constraints. This is the Grassmann-side rendering of a list of left affine
constraints `rⱼᵀ M = sⱼ`. Dual to `rightConstraintKernel`: a right constraint cuts
`graphSubmodule M` down with a hyperplane condition (intersection of kernels), while a left
constraint forces `graphSubmodule M` to contain a specific point, so a whole list combines by
taking the span of all of them (a supremum of point-inclusion conditions). -/
def leftConstraintSpan {ell m : ℕ} (cs : List (LeftConstraint ell m)) :
    Submodule F2 (ChartAmbient ell m) :=
  ⨆ c ∈ cs, Submodule.span F2 {((c.1, c.2) : ChartAmbient ell m)}

/-- **Complexity bound for the left-constraint transport.**  The span of the
points forced by a list of left constraints has dimension at most the length
of that list: adjoining one constraint adds at most its one-dimensional
singleton span. -/
theorem finrank_leftConstraintSpan_le {ell m : ℕ}
    (cs : List (LeftConstraint ell m)) :
    Module.finrank F2 (leftConstraintSpan cs) ≤ cs.length := by
  induction cs with
  | nil =>
      have hzero : leftConstraintSpan ([] : List (LeftConstraint ell m)) = ⊥ := by
        apply le_antisymm
        · rw [leftConstraintSpan]
          refine iSup_le fun c => iSup_le fun hc => ?_
          exact (List.not_mem_nil hc).elim
        · exact bot_le
      rw [hzero, finrank_bot]
      simp
  | cons c cs ih =>
      have hsplit : leftConstraintSpan (c :: cs) =
          Submodule.span F2 {((c.1, c.2) : ChartAmbient ell m)} ⊔
            leftConstraintSpan cs := by
        apply le_antisymm
        · rw [leftConstraintSpan]
          refine iSup_le fun x => iSup_le fun hx => ?_
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_sup_left
          · apply le_sup_of_le_right
            rw [leftConstraintSpan]
            exact le_iSup_of_le x
              (le_iSup (fun _ : x ∈ cs =>
                Submodule.span F2 {((x.1, x.2) : ChartAmbient ell m)}) hx)
        · apply sup_le
          · rw [leftConstraintSpan]
            exact le_iSup_of_le c
              (le_iSup (fun _ : c ∈ c :: cs =>
                Submodule.span F2 {((c.1, c.2) : ChartAmbient ell m)}) (by simp))
          · rw [leftConstraintSpan, leftConstraintSpan]
            refine iSup_le fun x => iSup_le fun hx => ?_
            exact le_iSup_of_le x
              (le_iSup (fun _ : x ∈ c :: cs =>
                Submodule.span F2 {((x.1, x.2) : ChartAmbient ell m)})
                (by simp [hx]))
      rw [hsplit]
      have hsup := Submodule.finrank_add_le_finrank_add_finrank
        (Submodule.span F2 {((c.1, c.2) : ChartAmbient ell m)})
        (leftConstraintSpan cs)
      have hone : Module.finrank F2
          (Submodule.span F2 {((c.1, c.2) : ChartAmbient ell m)}) ≤ 1 := by
        simpa using finrank_span_le_card (R := F2)
          ({((c.1, c.2) : ChartAmbient ell m)} : Set (ChartAmbient ell m))
      have hbound := hsup.trans (add_le_add hone ih)
      simpa [Nat.add_comm] using hbound

/-- **Left constraints as a Grassmann span-inclusion condition.** A matrix `M` satisfies every
left affine constraint `rⱼᵀ M = sⱼ` in a list `cs` exactly when `leftConstraintSpan cs` lies
inside its graph subspace. This generalizes `vecMul_eq_iff_mem_graphSubmodule` from a single left
constraint to a list, by taking the span of the single-constraint point conditions. -/
theorem forall_vecMul_eq_iff_leftConstraintSpan_le_graphSubmodule {ell m : ℕ}
    (M : Mat ell m) (cs : List (LeftConstraint ell m)) :
    (∀ c ∈ cs, Matrix.vecMul c.1 M = c.2) ↔ leftConstraintSpan cs ≤ graphSubmodule M := by
  simp only [leftConstraintSpan, iSup₂_le_iff, Submodule.span_singleton_le_iff_mem]
  constructor
  · intro h c hc
    exact (vecMul_eq_iff_mem_graphSubmodule M c.1 c.2).mp (h c hc)
  · intro h c hc
    exact (vecMul_eq_iff_mem_graphSubmodule M c.1 c.2).mpr (h c hc)

/-- **General transport of `NiceSet.Holds` across the chart.** A matrix `M` satisfies a nice set
`T`'s full list of right *and* left constraints exactly when its graph subspace lies inside the
right-constraint kernel and contains the left-constraint span. This is the general case of BKS
Lemma 3.7, extending `NiceSet.Holds_iff_graphSubmodule_le_rightConstraintKernel_of_left_nil`
beyond the case `T.left = []`. -/
theorem NiceSet.Holds_iff {ell n : ℕ} (T : NiceSet ell n) (M : Mat ell n) :
    T.Holds M ↔
      graphSubmodule M ≤ rightConstraintKernel T.right ∧
        leftConstraintSpan T.left ≤ graphSubmodule M := by
  unfold NiceSet.Holds
  rw [forall_mulVec_eq_iff_graphSubmodule_le_rightConstraintKernel,
    forall_vecMul_eq_iff_leftConstraintSpan_le_graphSubmodule]

/-- **Vertex-level general transport of `NiceSet.Holds`.** The vertex form of `NiceSet.Holds_iff`,
matching the paper's own framing of the transported condition as a condition on Grassmann
*vertices* `L`: for a full-projection vertex `L` with chart matrix `chartMatrix hL`, a nice set
`T` holds at `chartMatrix hL` exactly when `L` sits between the left-constraint span and the
right-constraint kernel. -/
theorem NiceSet.Holds_chartMatrix_iff {ell n : ℕ}
    {L : GrVertex ell (ChartAmbient ell n)} (hL : FullProjection L) (T : NiceSet ell n) :
    T.Holds (chartMatrix hL) ↔
      (L : Submodule F2 (ChartAmbient ell n)) ≤ rightConstraintKernel T.right ∧
        leftConstraintSpan T.left ≤ (L : Submodule F2 (ChartAmbient ell n)) := by
  have hEq : graphSubmodule (chartMatrix hL) = (L : Submodule F2 (ChartAmbient ell n)) :=
    congrArg Subtype.val (graphVertex_chartMatrix hL)
  rw [NiceSet.Holds_iff T (chartMatrix hL), hEq]

/-! ## Constructing shortcode nice sets from Grassmann intervals -/

/-- Write an arbitrary binary functional on the product chart as one BKS right
constraint, using its values on the two standard coordinate bases. -/
def rightConstraintOfFunctional {ell m : ℕ}
    (g : ChartAmbient ell m →ₗ[F2] F2) : RightConstraint ell m :=
  (fun j => g (0, Pi.single j 1), fun i => g (Pi.single i 1, 0))

/-- Every binary functional on the product chart is exactly the functional of
the right constraint extracted from its coordinate values. -/
theorem rightConstraintFunctional_rightConstraintOfFunctional {ell m : ℕ}
    (g : ChartAmbient ell m →ₗ[F2] F2) :
    rightConstraintFunctional (rightConstraintOfFunctional g).1
      (rightConstraintOfFunctional g).2 = g := by
  let q : Fin m → F2 := fun j => g (0, Pi.single j 1)
  let t : Fin ell → F2 := fun i => g (Pi.single i 1, 0)
  have hleft :
      g.comp (LinearMap.inl F2 (Fin ell → F2) (Fin m → F2)) = leftDotMap t := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin ell))
    intro i
    rw [Pi.basisFun_apply]
    show g (Pi.single i 1, 0) = leftDotMap t (Pi.single i 1)
    rw [show g (Pi.single i 1, 0) = t i from rfl]
    show t i = (Pi.single i 1) ⬝ᵥ t
    rw [single_one_dotProduct]
  have hright :
      g.comp (LinearMap.inr F2 (Fin ell → F2) (Fin m → F2)) = leftDotMap q := by
    apply Module.Basis.ext (Pi.basisFun F2 (Fin m))
    intro j
    rw [Pi.basisFun_apply]
    show g (0, Pi.single j 1) = leftDotMap q (Pi.single j 1)
    rw [show g (0, Pi.single j 1) = q j from rfl]
    show q j = (Pi.single j 1) ⬝ᵥ q
    rw [single_one_dotProduct]
  apply LinearMap.ext
  intro v
  rw [rightConstraintFunctional_apply]
  change leftDotMap t v.1 + leftDotMap q v.2 = g v
  rw [← LinearMap.congr_fun hleft v.1, ← LinearMap.congr_fun hright v.2]
  change g (v.1, 0) + g (0, v.2) = g v
  rw [← map_add]
  congr 1
  ext <;> simp

/-- The quotient by `B` has dimension equal to the paper's codimension of
`B`. -/
theorem finrank_quotient_eq_submoduleCodim {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) :
    Module.finrank F2 (ChartAmbient ell m ⧸ B) = submoduleCodim B := by
  unfold submoduleCodim
  have h := B.finrank_quotient_add_finrank
  have hB := Submodule.finrank_le B
  omega

/-- A quotient basis indexed by exactly `submoduleCodim B` coordinates. -/
def quotientCodimBasis {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) :
    Module.Basis (Fin (submoduleCodim B)) F2 (ChartAmbient ell m ⧸ B) :=
  Module.finBasisOfFinrankEq F2 _ (finrank_quotient_eq_submoduleCodim B)

/-- One coordinate of the quotient map modulo `B`, pulled back to the chart
ambient space. -/
def quotientCoordinate {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) (i : Fin (submoduleCodim B)) :
    ChartAmbient ell m →ₗ[F2] F2 :=
  (Finsupp.lapply i).comp
    ((quotientCodimBasis B).repr.toLinearMap.comp B.mkQ)

/-- A vector lies in `B` exactly when all coordinates of its image modulo `B`
vanish. -/
theorem mem_iff_quotientCoordinate_eq_zero {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) (v : ChartAmbient ell m) :
    v ∈ B ↔ ∀ i, quotientCoordinate B i v = 0 := by
  constructor
  · intro hv i
    have hvq : B.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hv
    simp [quotientCoordinate, hvq]
  · intro h
    rw [← Submodule.Quotient.mk_eq_zero]
    apply (quotientCodimBasis B).repr.injective
    apply Finsupp.ext
    intro i
    simpa [quotientCoordinate, Finsupp.lapply_apply] using h i

/-- The codimension-sized list of right constraints which cuts out `B`. -/
def rightConstraintsOfSubmodule {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) : List (RightConstraint ell m) :=
  List.ofFn fun i : Fin (submoduleCodim B) =>
    rightConstraintOfFunctional (quotientCoordinate B i)

@[simp] theorem length_rightConstraintsOfSubmodule {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) :
    (rightConstraintsOfSubmodule B).length = submoduleCodim B := by
  simp [rightConstraintsOfSubmodule]

/-- The right-constraint kernel of the quotient-coordinate list is exactly
`B`. -/
theorem rightConstraintKernel_rightConstraintsOfSubmodule {ell m : ℕ}
    (B : Submodule F2 (ChartAmbient ell m)) :
    rightConstraintKernel (rightConstraintsOfSubmodule B) = B := by
  ext v
  constructor
  · intro hv
    apply (mem_iff_quotientCoordinate_eq_zero B v).mpr
    intro i
    have hv' :
        ∀ c ∈ rightConstraintsOfSubmodule B,
          v ∈ LinearMap.ker (rightConstraintFunctional c.1 c.2) := by
      simpa [rightConstraintKernel] using hv
    have hi := hv'
      (rightConstraintOfFunctional (quotientCoordinate B i))
      (by
        rw [rightConstraintsOfSubmodule, List.mem_ofFn]
        exact ⟨i, rfl⟩)
    rw [LinearMap.mem_ker,
      rightConstraintFunctional_rightConstraintOfFunctional] at hi
    exact hi
  · intro hv
    have hcoord := (mem_iff_quotientCoordinate_eq_zero B v).mp hv
    have hv' :
        ∀ c ∈ rightConstraintsOfSubmodule B,
          v ∈ LinearMap.ker (rightConstraintFunctional c.1 c.2) := by
      intro c hc
      rw [rightConstraintsOfSubmodule, List.mem_ofFn] at hc
      rcases hc with ⟨i, rfl⟩
      rw [LinearMap.mem_ker,
        rightConstraintFunctional_rightConstraintOfFunctional]
      exact hcoord i
    simpa [rightConstraintKernel] using hv'

/-- The basis-sized list of left constraints which forces a graph subspace to
contain `A`. -/
def leftConstraintsOfSubmodule {ell m : ℕ}
    (A : Submodule F2 (ChartAmbient ell m)) : List (LeftConstraint ell m) :=
  List.ofFn fun i : Fin (Module.finrank F2 A) =>
    ((Module.finBasis F2 A i : A) : ChartAmbient ell m)

@[simp] theorem length_leftConstraintsOfSubmodule {ell m : ℕ}
    (A : Submodule F2 (ChartAmbient ell m)) :
    (leftConstraintsOfSubmodule A).length = Module.finrank F2 A := by
  simp [leftConstraintsOfSubmodule]

/-- The span of the left constraints chosen from a basis of `A` is exactly
`A`. -/
theorem leftConstraintSpan_leftConstraintsOfSubmodule {ell m : ℕ}
    (A : Submodule F2 (ChartAmbient ell m)) :
    leftConstraintSpan (leftConstraintsOfSubmodule A) = A := by
  apply le_antisymm
  · unfold leftConstraintSpan
    rw [iSup_le_iff]
    intro c
    rw [iSup_le_iff]
    intro hc
    rw [Submodule.span_singleton_le_iff_mem]
    rw [leftConstraintsOfSubmodule, List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    exact (Module.finBasis F2 A i).2
  · intro v hv
    let vA : A := ⟨v, hv⟩
    change (vA : ChartAmbient ell m) ∈
      leftConstraintSpan (leftConstraintsOfSubmodule A)
    rw [← (Module.finBasis F2 A).sum_repr vA]
    change A.subtype (∑ i, ((Module.finBasis F2 A).repr vA) i •
      Module.finBasis F2 A i) ∈ leftConstraintSpan (leftConstraintsOfSubmodule A)
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    have hc :
        ((Module.finBasis F2 A i : A) : ChartAmbient ell m) ∈
          leftConstraintsOfSubmodule A := by
      rw [leftConstraintsOfSubmodule, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hle :
        Submodule.span F2
            {((Module.finBasis F2 A i : A) : ChartAmbient ell m)} ≤
          leftConstraintSpan (leftConstraintsOfSubmodule A) := by
      unfold leftConstraintSpan
      exact le_iSup_of_le _ (le_iSup_of_le hc le_rfl)
    apply hle
    exact Submodule.subset_span (Set.mem_singleton _)

/-- The BKS nice set associated to the Grassmann interval `A ≤ L ≤ B`. -/
def niceSetOfInterval {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) : NiceSet ell m where
  right := rightConstraintsOfSubmodule B
  left := leftConstraintsOfSubmodule A

@[simp] theorem niceSetOfInterval_complexity {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) :
    (niceSetOfInterval A B).complexity =
      Module.finrank F2 A + submoduleCodim B := by
  simp [niceSetOfInterval, NiceSet.complexity, Nat.add_comm]

/-- **Forward direction of BKS Lemma 3.7.**  The nice set `niceSetOfInterval A B` holds at `M`
exactly when the graph of `M` belongs to the Grassmann interval from `A` to `B`. -/
theorem NiceSet.Holds_niceSetOfInterval_iff {ell m : ℕ}
    (A B : Submodule F2 (ChartAmbient ell m)) (M : Mat ell m) :
    (niceSetOfInterval A B).Holds M ↔
      A ≤ graphSubmodule M ∧ graphSubmodule M ≤ B := by
  rw [NiceSet.Holds_iff, niceSetOfInterval,
    rightConstraintKernel_rightConstraintsOfSubmodule,
    leftConstraintSpan_leftConstraintsOfSubmodule]
  exact and_comm

end UniqueGames.BKS
