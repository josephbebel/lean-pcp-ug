import Mathlib.Data.Fin.SuccPred
import Grassmann.HGraph.TupleAction
import Grassmann.HGraph.FullRowRank

/-!
# Semi-diagonal row-space normal form

Lemma 3.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), uses the following linear algebra fact: if an `r`-dimensional subspace
`D` of `F₂^(r+1)` does not contain the first coordinate vector, then projection to the remaining
coordinates is an isomorphism `D ≃ F₂^r`. The preimages of the standard tail basis are the
semi-diagonal rows `cᵢ e₁ + e_{i+1}` (`semiDiagonalRow`), and they form a full-row-rank map with
row space `D` (`semiDiagonalFullRowRankMap`). Its tuple action sends `(a, y)` to
`(cᵢ a + yᵢ)ᵢ`, a translate of `y`, so averages over `y` are unchanged; and a basis-invariant
function cannot tell any full-row-rank map with row space `D` from this one.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The first standard basis vector in `F₂^(r+1)`. -/
def firstBasisVector (r : ℕ) : Fin (r + 1) → F2 :=
  Pi.single 0 1

/-- Projection away from the first coordinate. -/
def tailProjection (r : ℕ) : (Fin (r + 1) → F2) →ₗ[F2] (Fin r → F2) where
  toFun v := fun i => v i.succ
  map_add' v w := by
    ext i
    rfl
  map_smul' a v := by
    ext i
    rfl

/-- A vector with zero tail is exactly a scalar multiple of the first basis vector. -/
theorem tailProjection_eq_zero_iff (r : ℕ) (v : Fin (r + 1) → F2) :
    tailProjection r v = 0 ↔ v = v 0 • firstBasisVector r := by
  constructor
  · intro hv
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [firstBasisVector]
    · have hj := congr_fun hv j
      simpa [tailProjection, firstBasisVector] using hj
  · intro hv
    rw [hv]
    ext i
    simp [tailProjection, firstBasisVector]

/-- Tail projection restricted to a subspace. -/
def tailProjectionOn (r : ℕ) (D : Submodule F2 (Fin (r + 1) → F2)) :
    D →ₗ[F2] (Fin r → F2) :=
  (tailProjection r).comp D.subtype

/--
If a subspace avoids the first coordinate vector, tail projection is injective on it.
-/
theorem tailProjectionOn_injective {r : ℕ} {D : Submodule F2 (Fin (r + 1) → F2)}
    (hnot : firstBasisVector r ∉ D) :
    Function.Injective (tailProjectionOn r D) := by
  intro x y hxy
  apply Subtype.ext
  let z : Fin (r + 1) → F2 := x.1 - y.1
  have hz_mem : z ∈ D := D.sub_mem x.2 y.2
  have hz_tail : tailProjection r z = 0 := by
    dsimp [z]
    rw [map_sub]
    change tailProjection r x.1 - tailProjection r y.1 = 0
    have hxy' : tailProjection r x.1 = tailProjection r y.1 := by
      simpa [tailProjectionOn] using hxy
    rw [hxy', sub_self]
  have hz_eq := (tailProjection_eq_zero_iff r z).mp hz_tail
  by_cases hfirst : z 0 = 0
  · have hz_zero : z = 0 := by
      rw [hz_eq, hfirst]
      ext i
      simp [firstBasisVector]
    dsimp [z] at hz_zero
    exact sub_eq_zero.mp hz_zero
  · have hfirst_mem : firstBasisVector r ∈ D := by
      have hz_scalar_mem : z 0 • firstBasisVector r ∈ D := by
        rw [← hz_eq]
        exact hz_mem
      have hscaled := D.smul_mem (z 0)⁻¹ hz_scalar_mem
      rwa [smul_smul, inv_mul_cancel₀ hfirst, one_smul] at hscaled
    exact False.elim (hnot hfirst_mem)

/--
If a subspace of `F₂^(r+1)` has dimension `r` and avoids the first basis vector,
tail projection is surjective on it.
-/
theorem tailProjectionOn_surjective {r : ℕ} {D : Submodule F2 (Fin (r + 1) → F2)}
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    Function.Surjective (tailProjectionOn r D) := by
  have hinj := tailProjectionOn_injective (r := r) (D := D) hnot
  have hrange_finrank :
      Module.finrank F2 (LinearMap.range (tailProjectionOn r D)) =
        Module.finrank F2 (Fin r → F2) := by
    rw [LinearMap.finrank_range_of_inj hinj, hdim]
    simp
  have hrange_top : LinearMap.range (tailProjectionOn r D) = ⊤ := by
    exact Submodule.eq_top_of_finrank_eq hrange_finrank
  exact LinearMap.range_eq_top.mp hrange_top

/--
Tail projection gives a linear equivalence from the codimension-one row space to
the tail-coordinate space.
-/
def tailProjectionOnEquiv {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    D ≃ₗ[F2] (Fin r → F2) :=
  LinearEquiv.ofBijective (tailProjectionOn r D)
    ⟨tailProjectionOn_injective (r := r) (D := D) hnot,
      tailProjectionOn_surjective (r := r) (D := D) hdim hnot⟩

/-- The semi-diagonal lift: inverse tail projection followed by inclusion. -/
def semiDiagonalLift {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2) :=
  D.subtype.comp (tailProjectionOnEquiv D hdim hnot).symm.toLinearMap

/-- Semi-diagonal lifts land in the row space. -/
theorem semiDiagonalLift_mem {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (u : Fin r → F2) :
    semiDiagonalLift D hdim hnot u ∈ D :=
  ((tailProjectionOnEquiv D hdim hnot).symm u).2

/-- Semi-diagonal lifts have the prescribed tail coordinates. -/
theorem tailProjection_semiDiagonalLift {r : ℕ}
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (u : Fin r → F2) :
    tailProjection r (semiDiagonalLift D hdim hnot u) = u := by
  change tailProjectionOn r D ((tailProjectionOnEquiv D hdim hnot).symm u) = u
  exact (tailProjectionOnEquiv D hdim hnot).apply_symm_apply u

/-- The range of the semi-diagonal lift is the original row space. -/
theorem range_semiDiagonalLift {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    LinearMap.range (semiDiagonalLift D hdim hnot) = D := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact semiDiagonalLift_mem D hdim hnot u
  · intro hv
    refine ⟨tailProjection r v, ?_⟩
    change D.subtype ((tailProjectionOnEquiv D hdim hnot).symm (tailProjection r v)) = v
    have harg : (tailProjectionOnEquiv D hdim hnot) ⟨v, hv⟩ = tailProjection r v := by
      rfl
    rw [← harg]
    have hsymm :
        (tailProjectionOnEquiv D hdim hnot).symm
            ((tailProjectionOnEquiv D hdim hnot) ⟨v, hv⟩) = ⟨v, hv⟩ :=
      (tailProjectionOnEquiv D hdim hnot).symm_apply_apply ⟨v, hv⟩
    exact congrArg Subtype.val hsymm

/--
The semi-diagonal full-row-rank map whose row space is the given codimension-one
space.
-/
def semiDiagonalFullRowRankMap {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    FullRowRankMap (Fin r) (Fin (r + 1)) :=
  ⟨semiDiagonalLift D hdim hnot, by
    intro u v huv
    have htail := congrArg (tailProjection r) huv
    simpa [tailProjection_semiDiagonalLift D hdim hnot] using htail⟩

/-- The semi-diagonal full-row-rank map has exactly the requested row space. -/
theorem rowSpace_semiDiagonalFullRowRankMap {r : ℕ}
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D) :
    (semiDiagonalFullRowRankMap D hdim hnot).rowSpace = D :=
  range_semiDiagonalLift D hdim hnot

/-- The `i`th semi-diagonal row, with tail equal to the `i`th standard basis vector. -/
def semiDiagonalRow {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (i : Fin r) : Fin (r + 1) → F2 :=
  semiDiagonalLift D hdim hnot (Pi.single i 1)

/-- The semi-diagonal row lies in the original row space. -/
theorem semiDiagonalRow_mem {r : ℕ} (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (i : Fin r) :
    semiDiagonalRow D hdim hnot i ∈ D :=
  semiDiagonalLift_mem D hdim hnot (Pi.single i 1)

/-- Tail coordinates of semi-diagonal rows are the standard basis vectors. -/
theorem semiDiagonalRow_succ_apply {r : ℕ}
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (i j : Fin r) :
    semiDiagonalRow D hdim hnot i j.succ =
      (Pi.single i (1 : F2) : Fin r → F2) j := by
  have htail :=
    congr_fun (tailProjection_semiDiagonalLift D hdim hnot
      (Pi.single i (1 : F2) : Fin r → F2)) j
  exact htail

/-- The pivot tail coordinate of a semi-diagonal row is one. -/
@[simp] theorem semiDiagonalRow_succ_self {r : ℕ}
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (i : Fin r) :
    semiDiagonalRow D hdim hnot i i.succ = 1 := by
  rw [semiDiagonalRow_succ_apply]
  simp

/-- Off-pivot tail coordinates of a semi-diagonal row are zero. -/
theorem semiDiagonalRow_succ_ne {r : ℕ}
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    {i j : Fin r} (hij : i ≠ j) :
    semiDiagonalRow D hdim hnot i j.succ = 0 := by
  rw [semiDiagonalRow_succ_apply]
  rw [Pi.single_eq_of_ne (Ne.symm hij)]

/--
The frequency combination of `x` with the `i`th semi-diagonal row is `cᵢ • x 0 + x (i+1)`, where
`cᵢ` is the row's first coordinate.
-/
theorem frequencyCombination_semiDiagonalRow {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module F2 V]
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (x : HVertex (Fin (r + 1)) V) (i : Fin r) :
    frequencyCombination x (semiDiagonalRow D hdim hnot i) =
      (semiDiagonalRow D hdim hnot i 0) • x 0 + x i.succ := by
  classical
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply]
  rw [Fin.sum_univ_succ]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [semiDiagonalRow_succ_ne D hdim hnot (Ne.symm hji)]
    simp
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/--
The `i`th coordinate of the tuple action of the semi-diagonal map on `x` is
`cᵢ • x 0 + x (i+1)`, where `cᵢ` is the first coordinate of the `i`th semi-diagonal row.
-/
theorem tupleLinearMapAction_semiDiagonalFullRowRankMap {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module F2 V]
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (x : HVertex (Fin (r + 1)) V) (i : Fin r) :
    tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) x i =
      (semiDiagonalRow D hdim hnot i 0) • x 0 + x i.succ := by
  exact frequencyCombination_semiDiagonalRow D hdim hnot x i

/--
`tupleLinearMapAction_semiDiagonalFullRowRankMap` on a tuple `(a, y)`: the `i`th coordinate is
`cᵢ • a + y i`.
-/
theorem tupleLinearMapAction_semiDiagonalFullRowRankMap_cons {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module F2 V]
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (a : V) (y : HVertex (Fin r) V) (i : Fin r) :
    tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a y) i =
      (semiDiagonalRow D hdim hnot i 0) • a + y i := by
  rw [tupleLinearMapAction_semiDiagonalFullRowRankMap]
  simp

/--
For fixed first coordinate `a`, the semi-diagonal action on `(a, y)` is a coordinatewise
translation of `y`, so averaging `G` of it over `y` gives the average of `G`.
-/
theorem avg_tupleLinearMapAction_semiDiagonalFullRowRankMap_cons {r : ℕ} {V : Type*}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (D : Submodule F2 (Fin (r + 1) → F2))
    (hdim : Module.finrank F2 D = r) (hnot : firstBasisVector r ∉ D)
    (a : V) (G : HVertex (Fin r) V → ℝ) :
    Probability.avg (fun y : HVertex (Fin r) V =>
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a y))) =
      Probability.avg G := by
  let shift : HVertex (Fin r) V := fun i => (semiDiagonalRow D hdim hnot i 0) • a
  calc
    Probability.avg (fun y : HVertex (Fin r) V =>
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap D hdim hnot) :
          (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) (Fin.cons a y)))
        = Probability.avg (fun y : HVertex (Fin r) V => G (fun i => shift i + y i)) := by
          congr 1
          funext y
          congr 1
          ext i
          rw [tupleLinearMapAction_semiDiagonalFullRowRankMap_cons]
    _ = Probability.avg G := by
          exact avg_tuple_add_left shift G

/--
If `A` is a full-row-rank `r × (r+1)` map whose row space avoids `e₁`, a basis-invariant `G`
takes the same value on the tuple actions of `A` and of the semi-diagonal map with the same row
space.
-/
theorem basisInvariant_tupleLinearMapAction_semiDiagonalReplacement {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module F2 V] {G : HVertex (Fin r) V → ℝ}
    (hG : BasisInvariant G) (A : FullRowRankMap (Fin r) (Fin (r + 1)))
    (hnot : firstBasisVector r ∉ A.rowSpace) (x : HVertex (Fin (r + 1)) V) :
    G (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) =
      G (tupleLinearMapAction
        ((semiDiagonalFullRowRankMap A.rowSpace
          (by simpa using FullRowRankMap.finrank_rowSpace A) hnot) :
          (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2)) x) := by
  apply FullRowRankMap.basisInvariant_tupleLinearMapAction_of_rowSpace_eq hG
  exact (rowSpace_semiDiagonalFullRowRankMap A.rowSpace
    (by simpa using FullRowRankMap.finrank_rowSpace A) hnot).symm

end Grassmann.Pseudorandom
