import Boolean.Cube.Basic
import Boolean.Fourier.Walsh

/-!
# Restricting the cube to a set of coordinates, and independence

The Boolean cube is a product space. This file proves the two consequences of that used
throughout the library:

* **Fubini** (`avg_avg_mix`): averaging over the whole cube is the same as fixing the
  `J`-coordinates, averaging over the rest, and then averaging over the choice of `J`-coordinates.
* **Independence** (`avg_mul_of_dependsOn`, and `avg_prod_of_dependsOn` for many blocks):
  functions depending on disjoint blocks of coordinates decorrelate, `𝔼[fg] = 𝔼[f]𝔼[g]`.

Both come from one observation: the map `(x, y) ↦ (mix J x y, mix J y x)` (take the
`J`-coordinates from one point and the rest from the other, in both orders) is an involution
of `Ω ι × Ω ι` (`mixSwap`). Reindexing a double sum along it gives Fubini, and independence
follows from Fubini.

The results are used for restrictions of a function to a subcube (`Boolean.Regularity.Green`)
and for block decompositions of Rademacher sums (`Probability.Tails.Rademacher`).
-/

namespace Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Mixing two points -/

/-- Take the `J`-coordinates from `x` and the rest from `y`. -/
def mix (J : Finset ι) (x y : Ω ι) : Ω ι := fun i => if i ∈ J then x i else y i

omit [Fintype ι] in
@[simp] lemma mix_of_mem {J : Finset ι} {x y : Ω ι} {i : ι} (h : i ∈ J) :
    mix J x y i = x i := by simp [mix, h]

omit [Fintype ι] in
@[simp] lemma mix_of_notMem {J : Finset ι} {x y : Ω ι} {i : ι} (h : i ∉ J) :
    mix J x y i = y i := by simp [mix, h]

/-- The restriction of `f` obtained by fixing the `J`-coordinates to those of `x`. -/
def restrict (J : Finset ι) (x : Ω ι) (f : Ω ι → ℝ) : Ω ι → ℝ := fun y => f (mix J x y)

omit [Fintype ι] in
/-- Characters factor across the split. -/
lemma chi_mix (S J : Finset ι) (x y : Ω ι) :
    χ S (mix J x y) = χ (S ∩ J) x * χ (S \ J) y := by
  classical
  show ∏ j ∈ S, sgn (mix J x y j) = (∏ j ∈ S ∩ J, sgn (x j)) * ∏ j ∈ S \ J, sgn (y j)
  rw [← Finset.sdiff_union_inter S J,
    Finset.prod_union (Finset.disjoint_sdiff_inter S J)]
  rw [Finset.sdiff_union_inter S J]
  rw [mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_inter] at hj
    simp [hj.2]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_sdiff] at hj
    simp [hj.2]

/-! ## Fubini -/

/-- Swapping which point supplies the `J`-coordinates.  This is an involution of `Ω ι × Ω ι`, and
it is the whole content of Fubini for the cube. -/
def mixSwap (J : Finset ι) : Ω ι × Ω ι ≃ Ω ι × Ω ι where
  toFun p := (mix J p.1 p.2, mix J p.2 p.1)
  invFun p := (mix J p.1 p.2, mix J p.2 p.1)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : i ∈ J <;> simp [mix, h]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : i ∈ J <;> simp [mix, h]

/-- Constants pull out of a uniform average. -/
lemma avg_const_mul_left (c : ℝ) (g : Ω ι → ℝ) : avg (fun x => c * g x) = c * avg g := by
  have h : ∑ x : Ω ι, c * g x = c * ∑ x : Ω ι, g x := (Finset.mul_sum _ _ _).symm
  unfold avg
  rw [h]
  ring

/-- **Fubini for the Boolean cube.**  Averaging over the whole cube equals averaging over the
`J`-coordinates of the average over the remaining ones. -/
theorem avg_avg_mix (J : Finset ι) (F : Ω ι → ℝ) :
    avg (fun x => avg (fun y => F (mix J x y))) = avg F := by
  classical
  have hcard : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
  have e1 : ∑ x : Ω ι, ∑ y : Ω ι, F (mix J x y)
      = ∑ p : Ω ι × Ω ι, F (mix J p.1 p.2) :=
    (Fintype.sum_prod_type (fun p : Ω ι × Ω ι => F (mix J p.1 p.2))).symm
  have e2 : ∑ p : Ω ι × Ω ι, F (mix J p.1 p.2) = ∑ p : Ω ι × Ω ι, F p.1 :=
    Equiv.sum_comp (mixSwap J) (fun p : Ω ι × Ω ι => F p.1)
  have e3 : ∑ p : Ω ι × Ω ι, F p.1 = ∑ x : Ω ι, ∑ _y : Ω ι, F x :=
    Fintype.sum_prod_type (fun p : Ω ι × Ω ι => F p.1)
  have e4 : ∑ x : Ω ι, ∑ _y : Ω ι, F x = (Fintype.card (Ω ι) : ℝ) * ∑ x : Ω ι, F x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key : ∑ x : Ω ι, ∑ y : Ω ι, F (mix J x y)
      = (Fintype.card (Ω ι) : ℝ) * ∑ x : Ω ι, F x := by
    rw [e1, e2, e3, e4]
  show (1 : ℝ) / _ * ∑ x : Ω ι, ((1 : ℝ) / _ * ∑ y : Ω ι, F (mix J x y)) = (1 : ℝ) / _ * _
  rw [← Finset.mul_sum, key]
  field_simp

/-! ## Independence -/

omit [Fintype ι] in
/-- `f` depends only on the coordinates in `J`. -/
def DependsOn (J : Finset ι) (f : Ω ι → ℝ) : Prop :=
  ∀ x y : Ω ι, (∀ i ∈ J, x i = y i) → f x = f y

omit [Fintype ι] in
lemma mix_left_of_dependsOn {J : Finset ι} {f : Ω ι → ℝ} (hf : DependsOn J f) (x y : Ω ι) :
    f (mix J x y) = f x :=
  hf _ _ fun i hi => by simp [hi]

lemma mix_right_of_dependsOn (J : Finset ι) {g : Ω ι → ℝ} (hg : DependsOn Jᶜ g) (x y : Ω ι) :
    g (mix J x y) = g y :=
  hg _ _ fun i hi => by simp [Finset.mem_compl.mp hi]

/-- **Independence on the Boolean cube.**  Functions depending on complementary blocks of
coordinates decorrelate. -/
theorem avg_mul_of_dependsOn {J : Finset ι} {f g : Ω ι → ℝ}
    (hf : DependsOn J f) (hg : DependsOn Jᶜ g) :
    avg (fun x => f x * g x) = avg f * avg g := by
  classical
  calc avg (fun x => f x * g x)
      = avg (fun x => avg (fun y => f (mix J x y) * g (mix J x y))) :=
        (avg_avg_mix J (fun x => f x * g x)).symm
    _ = avg (fun x => avg (fun y => f x * g y)) := by
        refine congrArg avg (funext fun x => congrArg avg (funext fun y => ?_))
        rw [mix_left_of_dependsOn hf x y, mix_right_of_dependsOn J hg x y]
    _ = avg (fun x => f x * avg g) :=
        congrArg avg (funext fun x => avg_const_mul_left (f x) g)
    _ = avg f * avg g := by
        rw [show (fun x : Ω ι => f x * avg g) = (fun x : Ω ι => avg g * f x) from
          funext fun x => mul_comm _ _]
        rw [avg_const_mul_left]
        ring

/-! ## Many blocks -/

omit [Fintype ι] [DecidableEq ι] in
lemma DependsOn.mono {J K : Finset ι} {f : Ω ι → ℝ} (h : DependsOn J f) (hJK : J ⊆ K) :
    DependsOn K f := fun x y hxy => h x y fun i hi => hxy i (hJK hi)

omit [Fintype ι] in
/-- A product of functions depends on the union of what its factors depend on. -/
lemma dependsOn_prod {β : Type*} [DecidableEq β] (s : Finset β) (I : β → Finset ι)
    (f : β → Ω ι → ℝ) (hf : ∀ j, DependsOn (I j) (f j)) :
    DependsOn (s.biUnion I) (fun x => ∏ j ∈ s, f j x) := by
  intro x y hxy
  refine Finset.prod_congr rfl fun j hj => ?_
  exact hf j x y fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)

lemma avg_const_one : avg (fun _ : Ω ι => (1 : ℝ)) = 1 := by
  have hcard : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **Independence for many blocks.** Functions depending on pairwise disjoint coordinate
blocks are jointly independent: the average of their product is the product of their averages.
This lets a one-block estimate be applied to each block of a Rademacher sum and the results
multiplied. -/
theorem avg_prod_of_dependsOn {β : Type*} [DecidableEq β] (I : β → Finset ι)
    (f : β → Ω ι → ℝ) (hf : ∀ j, DependsOn (I j) (f j))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (I j) (I j')) (s : Finset β) :
    avg (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, avg (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using avg_const_one (ι := ι)
  | insert a t ha ih =>
      have hsub : t.biUnion I ⊆ (I a)ᶜ := by
        intro i hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
        refine Finset.mem_compl.mpr fun hia => ?_
        have hne : a ≠ j := fun hc => ha (hc ▸ hj)
        exact (Finset.disjoint_left.mp (hdisj a j hne)) hia hij
      have hprod : DependsOn (I a)ᶜ (fun x => ∏ j ∈ t, f j x) :=
        (dependsOn_prod t I f hf).mono hsub
      have hrw : (fun x : Ω ι => ∏ j ∈ insert a t, f j x)
          = fun x : Ω ι => f a x * ∏ j ∈ t, f j x :=
        funext fun x => Finset.prod_insert ha
      rw [hrw, avg_mul_of_dependsOn (hf a) hprod, ih, Finset.prod_insert ha]

end

end Boolean.Cube
