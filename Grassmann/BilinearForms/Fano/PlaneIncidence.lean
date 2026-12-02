import Grassmann.BilinearForms.JointRowReadout

/-!
# Fano-plane incidence for three row coordinates

This file sets up the Fano-plane localization for three row coordinates.  Over `F₂`, every nonzero
normal in three dimensions defines a two-dimensional row plane containing three nonzero points, and
every nonzero point lies on three such planes.  Distinct normals define planes meeting in exactly
one nonzero row direction.  This is the finite incidence input for comparing generalized-cross
descriptions on overlapping two-row slices when `p = 3`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- The two-dimensional Fano plane with nonzero normal `n`. -/
def fanoPlane (n : NonzeroVector 3) : Submodule F2 (Fin 3 → F2) :=
  LinearMap.ker (dotFunctional n.1)

@[simp] theorem mem_fanoPlane_iff (n : NonzeroVector 3) (x : Fin 3 → F2) :
    x ∈ fanoPlane n ↔ dotProduct n.1 x = 0 := by
  rfl

/-- A nonzero binary functional is onto `F₂`. -/
theorem dotFunctional_surjective_of_ne_zero {p : ℕ} (n : NonzeroVector p) :
    Function.Surjective (dotFunctional n.1) := by
  rcases exists_apply_eq_one_of_ne_zero n.2 with ⟨i, hi⟩
  intro a
  refine ⟨Pi.single i a, ?_⟩
  simp [dotFunctional, dotProduct, Pi.single_apply, hi]

/-- Every Fano plane has dimension two. -/
theorem finrank_fanoPlane (n : NonzeroVector 3) :
    Module.finrank F2 (fanoPlane n) = 2 := by
  have hrange : LinearMap.range (dotFunctional n.1) = ⊤ :=
    LinearMap.range_eq_top.mpr (dotFunctional_surjective_of_ne_zero n)
  have hnullity := (dotFunctional n.1).finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hnullity
  have hdomain : Module.finrank F2 (Fin 3 → F2) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hcodomain : Module.finrank F2 F2 = 1 := by
    simp
  change Module.finrank F2 F2 + Module.finrank F2 (fanoPlane n) =
    Module.finrank F2 (Fin 3 → F2) at hnullity
  omega

/-- Nonzero row directions lying in a fixed Fano plane. -/
def FanoPlanePoint (n : NonzeroVector 3) :=
  {x : NonzeroVector 3 // x.1 ∈ fanoPlane n}

noncomputable instance (n : NonzeroVector 3) : Fintype (fanoPlane n) := by
  classical
  exact Subtype.fintype _

noncomputable instance (n : NonzeroVector 3) : Fintype (FanoPlanePoint n) := by
  classical
  exact Subtype.fintype _

/-- Adjoining the zero vector to the three nonzero points recovers the whole
two-dimensional plane. -/
def optionFanoPlanePointEquiv (n : NonzeroVector 3) :
    Option (FanoPlanePoint n) ≃ fanoPlane n :=
  Equiv.ofBijective
    (fun point ↦ match point with
      | none => ⟨0, by simp [fanoPlane]⟩
      | some x => ⟨x.1.1, x.2⟩)
    ⟨by
      intro x y hxy
      cases x with
      | none =>
          cases y with
          | none => rfl
          | some y =>
              exfalso
              exact y.1.2 (Subtype.ext_iff.mp hxy).symm
      | some x =>
          cases y with
          | none =>
              exfalso
              exact x.1.2 (Subtype.ext_iff.mp hxy)
          | some y =>
              congr 1
              change (⟨x.1.1, x.2⟩ : fanoPlane n) = ⟨y.1.1, y.2⟩ at hxy
              have hv : x.1.1 = y.1.1 :=
                congrArg (fun z : fanoPlane n ↦ z.1) hxy
              apply Subtype.ext
              apply Subtype.ext
              exact hv,
    by
      intro x
      by_cases hx : x.1 = 0
      · refine ⟨none, ?_⟩
        apply Subtype.ext
        exact hx.symm
      · let point : FanoPlanePoint n := ⟨⟨x.1, hx⟩, x.2⟩
        refine ⟨some point, ?_⟩
        rfl⟩

/-- The seven nonzero vectors are the seven points of the Fano plane. -/
theorem card_nonzeroVector_three : Fintype.card (NonzeroVector 3) = 7 := by
  change Fintype.card {v : Fin 3 → F2 // ¬v = 0} = 7
  rw [Fintype.card_subtype_compl (fun v : Fin 3 → F2 ↦ v = 0)]
  rw [Fintype.card_subtype_eq]
  have hcard : Fintype.card (Fin 3 → F2) = 8 := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := Fin 3 → F2)]
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  rw [hcard]

/-- Every Fano plane contains exactly three nonzero row directions. -/
theorem card_fanoPlanePoint (n : NonzeroVector 3) :
    Fintype.card (FanoPlanePoint n) = 3 := by
  have hcardPlane : Fintype.card (fanoPlane n) = 4 := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := fanoPlane n)]
    rw [finrank_fanoPlane]
    norm_num
  have hcardEquiv := Fintype.card_congr (optionFanoPlanePointEquiv n)
  rw [Fintype.card_option, hcardPlane] at hcardEquiv
  omega

/-- Fano planes containing a fixed nonzero row direction. -/
def FanoPlanesThroughPoint (x : NonzeroVector 3) :=
  {n : NonzeroVector 3 // x.1 ∈ fanoPlane n}

noncomputable instance (x : NonzeroVector 3) : Fintype (FanoPlanesThroughPoint x) := by
  classical
  exact Subtype.fintype _

/-- The planes through a point `x` correspond to the points of the plane with normal `x`:
incidence is symmetric in a point and a plane normal because the binary dot product is symmetric.
-/
def fanoPlanesThroughPointEquiv (x : NonzeroVector 3) :
    FanoPlanesThroughPoint x ≃ FanoPlanePoint x where
  toFun n := ⟨n.1, by
    change dotProduct x.1 n.1.1 = 0
    have hn := n.2
    change dotProduct n.1.1 x.1 = 0 at hn
    simpa [dotProduct, mul_comm] using hn⟩
  invFun n := ⟨n.1, by
    change dotProduct n.1.1 x.1 = 0
    have hn := n.2
    change dotProduct x.1 n.1.1 = 0 at hn
    simpa [dotProduct, mul_comm] using hn⟩
  left_inv n := by
    apply Subtype.ext
    rfl
  right_inv n := by
    apply Subtype.ext
    rfl

/-- Every Fano point lies on exactly three Fano planes. -/
theorem card_fanoPlanesThroughPoint (x : NonzeroVector 3) :
    Fintype.card (FanoPlanesThroughPoint x) = 3 := by
  rw [Fintype.card_congr (fanoPlanesThroughPointEquiv x)]
  exact card_fanoPlanePoint x

/-- Point-plane incidences in the normal-vector presentation. -/
abbrev FanoIncidence := Σ n : NonzeroVector 3, FanoPlanePoint n

/-- The Fano plane has exactly twenty-one point-plane incidences. -/
theorem card_fanoIncidence : Fintype.card FanoIncidence = 21 := by
  rw [Fintype.card_sigma]
  simp_rw [card_fanoPlanePoint]
  rw [Finset.sum_const, Finset.card_univ, card_nonzeroVector_three]
  norm_num

/-- The same incidence set with the point chosen before the plane. -/
abbrev FanoReverseIncidence := Σ x : NonzeroVector 3, FanoPlanesThroughPoint x

/-- Swap the point and plane-normal coordinates of a Fano incidence. -/
def fanoIncidenceCommEquiv : FanoIncidence ≃ FanoReverseIncidence where
  toFun incidence := ⟨incidence.2.1, ⟨incidence.1, incidence.2.2⟩⟩
  invFun incidence := ⟨incidence.2.1, ⟨incidence.1, incidence.2.2⟩⟩
  left_inv incidence := by
    cases incidence
    rfl
  right_inv incidence := by
    cases incidence
    rfl

/-- Fano incidence double count: summing a point weight over all incident plane-point pairs
counts every point three times. -/
theorem sum_sum_fanoPlanePoint_eq_three_mul_sum
    (f : NonzeroVector 3 → ℝ) :
    (∑ n : NonzeroVector 3, ∑ x : FanoPlanePoint n, f x.1) =
      3 * ∑ x : NonzeroVector 3, f x := by
  let weight : FanoIncidence → ℝ := fun incidence ↦ f incidence.2.1
  calc
    (∑ n : NonzeroVector 3, ∑ x : FanoPlanePoint n, f x.1) =
        ∑ incidence : FanoIncidence, weight incidence := by
      rw [Fintype.sum_sigma]
    _ = ∑ incidence : FanoReverseIncidence,
        weight (fanoIncidenceCommEquiv.symm incidence) := by
      exact (Equiv.sum_comp fanoIncidenceCommEquiv.symm weight).symm
    _ = ∑ x : NonzeroVector 3, ∑ _ : FanoPlanesThroughPoint x, f x := by
      rw [Fintype.sum_sigma]
      simp [weight, fanoIncidenceCommEquiv]
    _ = ∑ x : NonzeroVector 3, 3 * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_const, Finset.card_univ, card_fanoPlanesThroughPoint]
      norm_num
    _ = 3 * ∑ x : NonzeroVector 3, f x := by
      rw [Finset.mul_sum]

/-- Uniformly choosing a Fano plane and then one of its three points produces
the uniform distribution on the seven nonzero row directions. -/
theorem avg_avg_fanoPlanePoint_eq_avg (f : NonzeroVector 3 → ℝ) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun x : FanoPlanePoint n ↦ f x.1)) = Probability.avg f := by
  unfold Probability.avg
  simp_rw [card_fanoPlanePoint]
  rw [card_nonzeroVector_three]
  rw [← Finset.sum_div]
  rw [sum_sum_fanoPlanePoint_eq_three_mul_sum]
  ring

/-- Nonzero normals are uniquely determined by their Fano planes. -/
theorem fanoPlane_injective : Function.Injective fanoPlane := by
  intro n m hplanes
  have hker : LinearMap.ker (dotFunctional m.1) ≤
      LinearMap.ker (dotFunctional n.1) := by
    change fanoPlane m ≤ fanoPlane n
    rw [hplanes]
  rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le
      (dotFunctional_ne_zero m.2) hker with hzero | heq
  · exact False.elim ((dotFunctional_ne_zero n.2) hzero)
  · apply Subtype.ext
    exact dotFunctional_injective heq

/-- The joint pair of dot products with two normals. -/
def fanoPairFunctional (n m : NonzeroVector 3) :
    (Fin 3 → F2) →ₗ[F2] F2 × F2 :=
  LinearMap.prod (dotFunctional n.1) (dotFunctional m.1)

@[simp] theorem fanoPairFunctional_apply (n m : NonzeroVector 3)
    (x : Fin 3 → F2) :
    fanoPairFunctional n m x = (dotProduct n.1 x, dotProduct m.1 x) := by
  rfl

/-- Distinct Fano normals give a surjective pair of dot products. -/
theorem fanoPairFunctional_surjective {n m : NonzeroVector 3} (hnm : n ≠ m) :
    Function.Surjective (fanoPairFunctional n m) := by
  have hvec : n.1 ≠ m.1 := by
    intro h
    exact hnm (Subtype.ext h)
  rcases exists_dualVectors_of_ne n.2 m.2 hvec with
    ⟨r, s, hnr, hmr, hns, hms⟩
  rintro ⟨a, b⟩
  refine ⟨a • r + b • s, ?_⟩
  apply Prod.ext
  · change dotProduct n.1 (a • r + b • s) = a
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hnr, hns]
    simp
  · change dotProduct m.1 (a • r + b • s) = b
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hmr, hms]
    simp

/-- The kernel of the pair functional is the intersection of the two Fano
planes. -/
theorem ker_fanoPairFunctional (n m : NonzeroVector 3) :
    LinearMap.ker (fanoPairFunctional n m) = fanoPlane n ⊓ fanoPlane m := by
  exact LinearMap.ker_prod _ _

/-- Two distinct Fano planes meet in a one-dimensional subspace. -/
theorem finrank_fanoPlane_inf (n m : NonzeroVector 3) (hnm : n ≠ m) :
    Module.finrank F2 ↑(fanoPlane n ⊓ fanoPlane m) = 1 := by
  have hrange : LinearMap.range (fanoPairFunctional n m) = ⊤ :=
    LinearMap.range_eq_top.mpr (fanoPairFunctional_surjective hnm)
  have hnullity := (fanoPairFunctional n m).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, ker_fanoPairFunctional] at hnullity
  have hdomain : Module.finrank F2 (Fin 3 → F2) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hcodomain : Module.finrank F2 (F2 × F2) = 2 := by
    rw [Module.finrank_prod]
    simp
  omega

/-- Any one-dimensional binary vector space has a unique nonzero vector. -/
theorem existsUnique_ne_zero_of_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]
    (hV : Module.finrank F2 V = 1) :
    ∃! x : V, x ≠ 0 := by
  have hpos : 0 < Module.finrank F2 V := by omega
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine ⟨x, hx, ?_⟩
  intro y hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hV y
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp at hc
    exact False.elim (hy hc.symm)
  · simpa using hc.symm

/-- Fano incidence law: two distinct planes share exactly one nonzero row
direction. -/
theorem existsUnique_mem_fanoPlane_and_ne_zero (n m : NonzeroVector 3)
    (hnm : n ≠ m) :
    ∃! x : Fin 3 → F2, x ≠ 0 ∧ x ∈ fanoPlane n ∧ x ∈ fanoPlane m := by
  let W := fanoPlane n ⊓ fanoPlane m
  have hW : Module.finrank F2 W = 1 := finrank_fanoPlane_inf n m hnm
  obtain ⟨x, hx, hunique⟩ := existsUnique_ne_zero_of_finrank_eq_one hW
  refine ⟨x.1, ⟨?_, x.2.1, x.2.2⟩, ?_⟩
  · intro hzero
    apply hx
    apply Subtype.ext
    exact hzero
  · intro y hy
    let yW : W := ⟨y, ⟨hy.2.1, hy.2.2⟩⟩
    have hyW : yW ≠ 0 := by
      intro hzero
      apply hy.1
      exact congrArg Subtype.val hzero
    exact congrArg Subtype.val (hunique yW hyW)

end
end Grassmann.BilinearForms
