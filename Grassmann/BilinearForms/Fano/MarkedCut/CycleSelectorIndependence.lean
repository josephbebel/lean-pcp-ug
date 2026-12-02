import Grassmann.BilinearForms.Fano.MarkedCut.AlignedRowBranch
import Grassmann.BilinearForms.PhaseKernel.FiberProductUniformity
import Grassmann.BilinearForms.Stage24.TwoRowRealization

/-!
# Independent row readouts in the cyclic Fano case

Let `n`, `a`, `b` be three distinct plane normals that do not form a dual Fano line
(`n + a + b ≠ 0`). Then the common point of two of the planes has dot product `1` with the third
normal, so the three omitted normals form a dual frame for the three common points. Consequently
the three row readouts of a uniform matrix along the common points are independent and uniform
(`avg_mul_mul_comp_fanoCycle_rowReadouts`), and the branch bits of three mixed crosses with these
row directions can be prescribed independently.

This independence is used to compare the row functions of three such mixed crosses on the halves
where they are used: their pairwise disagreement over independent points is at most `4` times the
sum of their distances to a common sign function `g`, and hence all three are close to one
constant sign (`exists_commonSign_for_fanoCycle_selectedRowBranches`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- For a nonzero `v`, extending a function on the fibre `v ⬝ z = σ` by zero to all of `Fin q → F2`
halves its average. -/
theorem avg_extend_dotFiber_eq_half_mul_avg
    {q : ℕ} (v : NonzeroVector q) (sigma : F2)
    (F : DotFiber v.1 sigma → ℝ) :
    Probability.avg (fun z : Fin q → F2 ↦
      if hz : dotProduct v.1 z = sigma then F ⟨z, hz⟩ else 0) =
      (1 / 2 : ℝ) * Probability.avg F := by
  classical
  have hmass := avg_dotProduct_eq_indicator q v.1 v.2 sigma
  rw [Probability.avg_dite_indicator] at hmass
  rw [← Fintype.card_subtype] at hmass
  have hsum :
      (∑ z : Fin q → F2,
        if hz : dotProduct v.1 z = sigma then F ⟨z, hz⟩ else 0) =
        ∑ z : DotFiber v.1 sigma, F z := by
    calc
      (∑ z : Fin q → F2,
          if hz : dotProduct v.1 z = sigma then F ⟨z, hz⟩ else 0) =
          ∑ z ∈ Finset.univ.filter (fun z ↦ dotProduct v.1 z = sigma),
            if hz : dotProduct v.1 z = sigma then F ⟨z, hz⟩ else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : dotProduct v.1 z = sigma <;> simp [hz]
      _ = ∑ z : DotFiber v.1 sigma, F z := by
        rw [Finset.sum_subtype
          (Finset.univ.filter (fun z ↦ dotProduct v.1 z = sigma))
          (p := fun z ↦ dotProduct v.1 z = sigma)
          (by simp) (fun z ↦
            if hz : dotProduct v.1 z = sigma then F ⟨z, hz⟩ else 0)]
        apply Finset.sum_congr rfl
        intro z _
        simp [z.2]
  have hfullNe : (Fintype.card (Fin q → F2) : ℝ) ≠ 0 := by
    positivity
  let : Nonempty (DotFiber v.1 sigma) := nonempty_dotFiber v sigma
  have hfiberNe : (Fintype.card (DotFiber v.1 sigma) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard : (Fintype.card (DotFiber v.1 sigma) : ℝ) =
      (1 / 2 : ℝ) * Fintype.card (Fin q → F2) := by
    exact (div_eq_iff hfullNe).mp hmass
  unfold Probability.avg
  rw [hsum]
  rw [hcard]
  field_simp [hfullNe, hfiberNe]

/-- For nonzero `v₁`, `v₂`, extending a function on the product of the fibres `v₁ ⬝ z₁ = σ₁` and
`v₂ ⬝ z₂ = σ₂` by zero multiplies its average by `1/4`. -/
theorem avg_extend_two_dotFibers_eq_quarter_mul_avg
    {q : ℕ} (v₁ v₂ : NonzeroVector q) (sigma₁ sigma₂ : F2)
    (F : DotFiber v₁.1 sigma₁ → DotFiber v₂.1 sigma₂ → ℝ) :
    Probability.avg (fun pair : (Fin q → F2) × (Fin q → F2) ↦
      if h₁ : dotProduct v₁.1 pair.1 = sigma₁ then
        if h₂ : dotProduct v₂.1 pair.2 = sigma₂ then
          F ⟨pair.1, h₁⟩ ⟨pair.2, h₂⟩
        else 0
      else 0) =
      (1 / 4 : ℝ) * Probability.avg (fun pair :
        DotFiber v₁.1 sigma₁ × DotFiber v₂.1 sigma₂ ↦ F pair.1 pair.2) := by
  let : Nonempty (DotFiber v₁.1 sigma₁) := nonempty_dotFiber v₁ sigma₁
  let : Nonempty (DotFiber v₂.1 sigma₂) := nonempty_dotFiber v₂ sigma₂
  have hinner : ∀ z₁ : Fin q → F2,
      Probability.avg (fun z₂ : Fin q → F2 ↦
        if h₁ : dotProduct v₁.1 z₁ = sigma₁ then
          if h₂ : dotProduct v₂.1 z₂ = sigma₂ then
            F ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
          else 0
        else 0) =
        if h₁ : dotProduct v₁.1 z₁ = sigma₁ then
          (1 / 2 : ℝ) * Probability.avg (fun z₂ : DotFiber v₂.1 sigma₂ ↦
            F ⟨z₁, h₁⟩ z₂)
        else 0 := by
    intro z₁
    by_cases h₁ : dotProduct v₁.1 z₁ = sigma₁
    · simp only [h₁, dite_true]
      exact avg_extend_dotFiber_eq_half_mul_avg v₂ sigma₂
        (fun z₂ ↦ F ⟨z₁, h₁⟩ z₂)
    · simp [h₁, Probability.avg]
  calc
    Probability.avg (fun pair : (Fin q → F2) × (Fin q → F2) ↦
        if h₁ : dotProduct v₁.1 pair.1 = sigma₁ then
          if h₂ : dotProduct v₂.1 pair.2 = sigma₂ then
            F ⟨pair.1, h₁⟩ ⟨pair.2, h₂⟩
          else 0
        else 0) =
        Probability.avg (fun z₁ : Fin q → F2 ↦
          Probability.avg (fun z₂ : Fin q → F2 ↦
            if h₁ : dotProduct v₁.1 z₁ = sigma₁ then
              if h₂ : dotProduct v₂.1 z₂ = sigma₂ then
                F ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
              else 0
            else 0)) := by
      exact Probability.avg_prod_eq_avg_avg
        (fun (z₁ : Fin q → F2) (z₂ : Fin q → F2) ↦
          if h₁ : dotProduct v₁.1 z₁ = sigma₁ then
            if h₂ : dotProduct v₂.1 z₂ = sigma₂ then
              F ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
            else 0
          else 0)
    _ = Probability.avg (fun z₁ : Fin q → F2 ↦
        if h₁ : dotProduct v₁.1 z₁ = sigma₁ then
          (1 / 2 : ℝ) * Probability.avg (fun z₂ : DotFiber v₂.1 sigma₂ ↦
            F ⟨z₁, h₁⟩ z₂)
        else 0) := by
      apply congrArg Probability.avg
      funext z₁
      exact hinner z₁
    _ = (1 / 2 : ℝ) * Probability.avg (fun z₁ : DotFiber v₁.1 sigma₁ ↦
        (1 / 2 : ℝ) * Probability.avg (fun z₂ : DotFiber v₂.1 sigma₂ ↦
          F z₁ z₂)) := by
      exact avg_extend_dotFiber_eq_half_mul_avg v₁ sigma₁
        (fun z₁ ↦ (1 / 2 : ℝ) *
          Probability.avg (fun z₂ : DotFiber v₂.1 sigma₂ ↦ F z₁ z₂))
    _ = (1 / 4 : ℝ) * Probability.avg (fun z₁ : DotFiber v₁.1 sigma₁ ↦
        Probability.avg (fun z₂ : DotFiber v₂.1 sigma₂ ↦ F z₁ z₂)) := by
      rw [Probability.avg_mul_left]
      ring
    _ = (1 / 4 : ℝ) * Probability.avg (fun pair :
        DotFiber v₁.1 sigma₁ × DotFiber v₂.1 sigma₂ ↦ F pair.1 pair.2) := by
      rw [Probability.avg_prod_eq_avg_avg]

/-- For sign functions `f` on `X` and `g` on `Y`, let `D` be the probability that `f x ≠ g y` for
independent uniform `x`, `y`. Some constant sign `s` has `dist(f, s) ≤ D` and `dist(g, s) ≤ 2 D`.
-/
theorem exists_commonSign_of_independent_hammingDistance
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Sign) (g : Y → Sign) :
    ∃ s : Sign,
      hammingDistance f (fun _ ↦ s) ≤
          hammingDistance (fun pair : X × Y ↦ f pair.1) (fun pair ↦ g pair.2) ∧
        hammingDistance g (fun _ ↦ s) ≤
          2 * hammingDistance (fun pair : X × Y ↦ f pair.1)
            (fun pair ↦ g pair.2) := by
  let productDisagreement :=
    hammingDistance (fun pair : X × Y ↦ f pair.1) (fun pair ↦ g pair.2)
  let rowError : Y → ℝ := fun y ↦ hammingDistance f (fun _ ↦ g y)
  have hrowAverage : Probability.avg rowError = productDisagreement := by
    unfold rowError productDisagreement hammingDistance
    rw [Probability.avg_avg_comm]
    exact (Probability.avg_prod_eq_avg_avg
      (fun (x : X) (y : Y) ↦ if f x = g y then 0 else 1)).symm
  obtain ⟨y₀, hy₀⟩ := exists_le_avg rowError
  rw [hrowAverage] at hy₀
  refine ⟨g y₀, hy₀, ?_⟩
  have htriangle := hammingDistance_triangle
    (fun pair : X × Y ↦ g pair.2)
    (fun pair ↦ f pair.1) (fun _ ↦ g y₀)
  have hleft : hammingDistance (fun pair : X × Y ↦ g pair.2)
      (fun _ ↦ g y₀) = hammingDistance g (fun _ ↦ g y₀) := by
    unfold hammingDistance
    calc
      Probability.avg (fun pair : X × Y ↦
          if g pair.2 = g y₀ then 0 else 1) =
          Probability.avg (fun _x : X ↦
            Probability.avg (fun y : Y ↦ if g y = g y₀ then 0 else 1)) := by
        exact Probability.avg_prod_eq_avg_avg
          (fun (_x : X) (y : Y) ↦ if g y = g y₀ then 0 else 1)
      _ = Probability.avg (fun y : Y ↦ if g y = g y₀ then 0 else 1) := by
        exact Probability.avg_const _
  have hmiddle : hammingDistance (fun pair : X × Y ↦ g pair.2)
      (fun pair ↦ f pair.1) = productDisagreement := by
    exact hammingDistance_symm _ _
  have hright : hammingDistance (fun pair : X × Y ↦ f pair.1)
      (fun _ ↦ g y₀) = hammingDistance f (fun _ ↦ g y₀) := by
    unfold hammingDistance
    calc
      Probability.avg (fun pair : X × Y ↦
          if f pair.1 = g y₀ then 0 else 1) =
          Probability.avg (fun x : X ↦
            Probability.avg (fun _y : Y ↦ if f x = g y₀ then 0 else 1)) := by
        exact Probability.avg_prod_eq_avg_avg
          (fun (x : X) (_y : Y) ↦ if f x = g y₀ then 0 else 1)
      _ = Probability.avg (fun x : X ↦ if f x = g y₀ then 0 else 1) := by
        apply congrArg Probability.avg
        funext x
        exact Probability.avg_const _
  rw [hleft, hmiddle, hright] at htriangle
  dsimp [rowError] at hy₀
  dsimp [productDisagreement] at htriangle ⊢
  linarith

/-- For sign functions `f`, `g`, `h` with independent disagreement rates at most `D₁₂` (for `f`,
`g`) and `D₂₃` (for `g`, `h`), some constant sign `s` has `dist(f, s) ≤ D₁₂`,
`dist(g, s) ≤ 2 D₁₂` and `dist(h, s) ≤ D₂₃ + 2 D₁₂`. -/
theorem exists_commonSign_of_three_independent_pairBounds
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (f : X → Sign) (g : Y → Sign) (h : Z → Sign)
    (D₁₂ D₂₃ : ℝ)
    (h₁₂ : hammingDistance (fun pair : X × Y ↦ f pair.1)
      (fun pair ↦ g pair.2) ≤ D₁₂)
    (h₂₃ : hammingDistance (fun pair : Y × Z ↦ g pair.1)
      (fun pair ↦ h pair.2) ≤ D₂₃) :
    ∃ s : Sign,
      hammingDistance f (fun _ ↦ s) ≤ D₁₂ ∧
        hammingDistance g (fun _ ↦ s) ≤ 2 * D₁₂ ∧
        hammingDistance h (fun _ ↦ s) ≤ D₂₃ + 2 * D₁₂ := by
  obtain ⟨s, hf, hg⟩ := exists_commonSign_of_independent_hammingDistance f g
  refine ⟨s, hf.trans h₁₂, ?_, ?_⟩
  · calc
      hammingDistance g (fun _ ↦ s) ≤
          2 * hammingDistance (fun pair : X × Y ↦ f pair.1)
            (fun pair ↦ g pair.2) := hg
      _ ≤ 2 * D₁₂ := by linarith
  · have htriangle := hammingDistance_triangle
      (fun pair : Y × Z ↦ h pair.2)
      (fun pair ↦ g pair.1) (fun _ ↦ s)
    have hleft : hammingDistance (fun pair : Y × Z ↦ h pair.2)
        (fun _ ↦ s) = hammingDistance h (fun _ ↦ s) := by
      unfold hammingDistance
      calc
        Probability.avg (fun pair : Y × Z ↦ if h pair.2 = s then 0 else 1) =
            Probability.avg (fun _y : Y ↦
              Probability.avg (fun z : Z ↦ if h z = s then 0 else 1)) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun (_y : Y) (z : Z) ↦ if h z = s then 0 else 1)
        _ = Probability.avg (fun z : Z ↦ if h z = s then 0 else 1) := by
          exact Probability.avg_const _
    have hmiddle : hammingDistance (fun pair : Y × Z ↦ h pair.2)
        (fun pair ↦ g pair.1) =
        hammingDistance (fun pair : Y × Z ↦ g pair.1)
          (fun pair ↦ h pair.2) := by
      exact hammingDistance_symm _ _
    have hright : hammingDistance (fun pair : Y × Z ↦ g pair.1)
        (fun _ ↦ s) = hammingDistance g (fun _ ↦ s) := by
      unfold hammingDistance
      calc
        Probability.avg (fun pair : Y × Z ↦ if g pair.1 = s then 0 else 1) =
            Probability.avg (fun y : Y ↦
              Probability.avg (fun _z : Z ↦ if g y = s then 0 else 1)) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun (y : Y) (_z : Z) ↦ if g y = s then 0 else 1)
        _ = Probability.avg (fun y : Y ↦ if g y = s then 0 else 1) := by
          apply congrArg Probability.avg
          funext y
          exact Probability.avg_const _
    rw [hleft, hmiddle, hright] at htriangle
    linarith

/-- If `n + a + b ≠ 0` for distinct normals `n`, `a`, `b`, the common point of the planes `n` and
`a` has dot product `1` with `b`. -/
theorem dotProduct_fanoCommonPoint_omitted_eq_one
    (n a b : NonzeroVector 3) (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0) :
    dotProduct b.1 (fanoCommonPoint n a hna).1 = 1 := by
  rcases f2_eq_zero_or_one
      (dotProduct b.1 (fanoCommonPoint n a hna).1) with hzero | hone
  · exfalso
    apply hnotLine
    exact add_add_eq_zero_of_distinct_planes_through_fanoPoint
      (fanoCommonPoint n a hna)
      (⟨n, fanoCommonPoint_mem_left n a hna⟩ :
        FanoPlanesThroughPoint (fanoCommonPoint n a hna))
      (⟨a, fanoCommonPoint_mem_right n a hna⟩ :
        FanoPlanesThroughPoint (fanoCommonPoint n a hna))
      (⟨b, (mem_fanoPlane_iff b _).mpr hzero⟩ :
        FanoPlanesThroughPoint (fanoCommonPoint n a hna))
      (by exact fun h ↦ hna (congrArg Subtype.val h))
      (by exact fun h ↦ hnb (congrArg Subtype.val h))
      (by exact fun h ↦ hab (congrArg Subtype.val h))
  · exact hone

/-- If `n + a + b ≠ 0`, the row readouts along the three pairwise common points can take any three
prescribed values simultaneously. The proof builds the matrix from the three outer products of the
prescribed values with the omitted normals. -/
theorem exists_matrix_with_fanoCycle_rowReadouts
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (zNA zAB zBN : Fin q → F2) :
    ∃ T : MatrixSpace 3 q,
      rowReadout (fanoCommonPoint n a hna).1 T = zNA ∧
        rowReadout (fanoCommonPoint a b hab).1 T = zAB ∧
        rowReadout (fanoCommonPoint b n hnb.symm).1 T = zBN := by
  let xNA := fanoCommonPoint n a hna
  let xAB := fanoCommonPoint a b hab
  let xBN := fanoCommonPoint b n hnb.symm
  have hxN : dotProduct xNA.1 n.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff n xNA.1).mp
      (fanoCommonPoint_mem_left n a hna)
  have hxA : dotProduct xNA.1 a.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff a xNA.1).mp
      (fanoCommonPoint_mem_right n a hna)
  have hxB : dotProduct xNA.1 b.1 = 1 := by
    rw [dotProduct_comm]
    exact dotProduct_fanoCommonPoint_omitted_eq_one
      n a b hna hnb hab hnotLine
  have hyA : dotProduct xAB.1 a.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff a xAB.1).mp
      (fanoCommonPoint_mem_left a b hab)
  have hyB : dotProduct xAB.1 b.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff b xAB.1).mp
      (fanoCommonPoint_mem_right a b hab)
  have hyN : dotProduct xAB.1 n.1 = 1 := by
    rw [dotProduct_comm]
    exact dotProduct_fanoCommonPoint_omitted_eq_one
      a b n hab hna.symm hnb.symm (by
        intro hline
        apply hnotLine
        simpa [add_comm, add_left_comm, add_assoc] using hline)
  have hzB : dotProduct xBN.1 b.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff b xBN.1).mp
      (fanoCommonPoint_mem_left b n hnb.symm)
  have hzN : dotProduct xBN.1 n.1 = 0 := by
    rw [dotProduct_comm]
    exact (mem_fanoPlane_iff n xBN.1).mp
      (fanoCommonPoint_mem_right b n hnb.symm)
  have hzA : dotProduct xBN.1 a.1 = 1 := by
    rw [dotProduct_comm]
    exact dotProduct_fanoCommonPoint_omitted_eq_one
      b n a hnb.symm hab.symm hna (by
        intro hline
        apply hnotLine
        simpa [add_comm, add_left_comm, add_assoc] using hline)
  let T : MatrixSpace 3 q :=
    outerProduct b.1 zNA + outerProduct n.1 zAB + outerProduct a.1 zBN
  refine ⟨T, ?_, ?_, ?_⟩
  · change rowReadout xNA.1
      (outerProduct b.1 zNA + outerProduct n.1 zAB +
        outerProduct a.1 zBN) = zNA
    rw [← rowReadoutLinear_apply, map_add, map_add, rowReadoutLinear_apply,
      rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [rowReadout_outerProduct, rowReadout_outerProduct,
      rowReadout_outerProduct]
    funext j
    simp [hxB, hxN, hxA]
  · change rowReadout xAB.1
      (outerProduct b.1 zNA + outerProduct n.1 zAB +
        outerProduct a.1 zBN) = zAB
    rw [← rowReadoutLinear_apply, map_add, map_add, rowReadoutLinear_apply,
      rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [rowReadout_outerProduct, rowReadout_outerProduct,
      rowReadout_outerProduct]
    funext j
    simp [hyB, hyN, hyA]
  · change rowReadout xBN.1
      (outerProduct b.1 zNA + outerProduct n.1 zAB +
        outerProduct a.1 zBN) = zBN
    rw [← rowReadoutLinear_apply, map_add, map_add, rowReadoutLinear_apply,
      rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [rowReadout_outerProduct, rowReadout_outerProduct,
      rowReadout_outerProduct]
    funext j
    simp [hzB, hzN, hzA]

/-- Triples of vectors in `Fin q → F2`, the target of the three cyclic row readouts. -/
abbrev FanoCycleRowReadoutTriple (q : ℕ) :=
  (Fin q → F2) × (Fin q → F2) × (Fin q → F2)

/-- The linear map `T ↦ (x_NAᵀ T, x_ABᵀ T, x_BNᵀ T)`, where `x_NA`, `x_AB`, `x_BN` are the common
points of the planes `(n, a)`, `(a, b)`, `(b, n)`. -/
def fanoCycleRowReadoutLinear
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    MatrixSpace 3 q →ₗ[F2] FanoCycleRowReadoutTriple q where
  toFun T :=
    (rowReadout (fanoCommonPoint n a hna).1 T,
      rowReadout (fanoCommonPoint a b hab).1 T,
      rowReadout (fanoCommonPoint b n hnb.symm).1 T)
  map_add' T S := by
    apply Prod.ext
    · exact (rowReadoutLinear (fanoCommonPoint n a hna).1).map_add T S
    · apply Prod.ext
      · exact (rowReadoutLinear (fanoCommonPoint a b hab).1).map_add T S
      · exact (rowReadoutLinear (fanoCommonPoint b n hnb.symm).1).map_add T S
  map_smul' c T := by
    apply Prod.ext
    · exact (rowReadoutLinear (fanoCommonPoint n a hna).1).map_smul c T
    · apply Prod.ext
      · exact (rowReadoutLinear (fanoCommonPoint a b hab).1).map_smul c T
      · exact (rowReadoutLinear (fanoCommonPoint b n hnb.symm).1).map_smul c T

@[simp] theorem fanoCycleRowReadoutLinear_apply
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (T : MatrixSpace 3 q) :
    fanoCycleRowReadoutLinear n a b hna hnb hab T =
      (rowReadout (fanoCommonPoint n a hna).1 T,
        rowReadout (fanoCommonPoint a b hab).1 T,
        rowReadout (fanoCommonPoint b n hnb.symm).1 T) := by
  rfl

/-- If `n + a + b ≠ 0`, the three cyclic row readouts of a uniform matrix are uniform on triples:
averaging `F` of the readouts over matrices equals averaging `F` over triples. -/
theorem avg_comp_fanoCycle_rowReadouts
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (F : FanoCycleRowReadoutTriple q → ℝ) :
    Probability.avg (fun T : MatrixSpace 3 q ↦
      F (rowReadout (fanoCommonPoint n a hna).1 T,
        rowReadout (fanoCommonPoint a b hab).1 T,
        rowReadout (fanoCommonPoint b n hnb.symm).1 T)) =
      Probability.avg F := by
  apply Grassmann.avg_comp_surjective_linearMap
    (fanoCycleRowReadoutLinear n a b hna hnb hab)
  rintro ⟨zNA, zAB, zBN⟩
  rcases exists_matrix_with_fanoCycle_rowReadouts
      n a b hna hnb hab hnotLine zNA zAB zBN with
    ⟨T, hNA, hAB, hBN⟩
  refine ⟨T, ?_⟩
  simp [hNA, hAB, hBN]

/-- If `n + a + b ≠ 0`, the three cyclic row readouts of a uniform matrix are independent: the
average of a product of functions of the three readouts is the product of their averages. -/
theorem avg_mul_mul_comp_fanoCycle_rowReadouts
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (FNA FAB FBN : (Fin q → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace 3 q ↦
      FNA (rowReadout (fanoCommonPoint n a hna).1 T) *
        FAB (rowReadout (fanoCommonPoint a b hab).1 T) *
        FBN (rowReadout (fanoCommonPoint b n hnb.symm).1 T)) =
      Probability.avg FNA * Probability.avg FAB * Probability.avg FBN := by
  calc
    Probability.avg (fun T : MatrixSpace 3 q ↦
        FNA (rowReadout (fanoCommonPoint n a hna).1 T) *
          FAB (rowReadout (fanoCommonPoint a b hab).1 T) *
          FBN (rowReadout (fanoCommonPoint b n hnb.symm).1 T)) =
        Probability.avg (fun rows : FanoCycleRowReadoutTriple q ↦
          FNA rows.1 * FAB rows.2.1 * FBN rows.2.2) := by
      exact avg_comp_fanoCycle_rowReadouts (q := q) n a b hna hnb hab hnotLine
        (fun rows ↦ FNA rows.1 * FAB rows.2.1 * FBN rows.2.2)
    _ = Probability.avg (fun zNA : Fin q → F2 ↦
        Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
          FNA zNA * FAB rows.1 * FBN rows.2)) := by
      exact Probability.avg_prod_eq_avg_avg
        (fun (zNA : Fin q → F2)
          (rows : (Fin q → F2) × (Fin q → F2)) ↦
            FNA zNA * FAB rows.1 * FBN rows.2)
    _ = Probability.avg (fun zNA : Fin q → F2 ↦
        FNA zNA * (Probability.avg FAB * Probability.avg FBN)) := by
      congr 1
      funext zNA
      rw [show (fun rows : (Fin q → F2) × (Fin q → F2) ↦
          FNA zNA * FAB rows.1 * FBN rows.2) =
          fun rows ↦ FNA zNA * (FAB rows.1 * FBN rows.2) by
        funext rows
        ring]
      rw [Probability.avg_mul_left]
      rw [Probability.avg_prod_eq_avg_avg
        (fun (zAB : Fin q → F2) zBN ↦ FAB zAB * FBN zBN)]
      simp_rw [Probability.avg_mul_left]
      rw [show (fun zAB : Fin q → F2 ↦ FAB zAB * Probability.avg FBN) =
          fun zAB ↦ Probability.avg FBN * FAB zAB by
        funext zAB
        ring]
      rw [Probability.avg_mul_left]
      ring
    _ = Probability.avg FNA * Probability.avg FAB * Probability.avg FBN := by
      rw [show (fun zNA : Fin q → F2 ↦
          FNA zNA * (Probability.avg FAB * Probability.avg FBN)) =
          fun zNA ↦ (Probability.avg FAB * Probability.avg FBN) * FNA zNA by
        funext zNA
        ring]
      rw [Probability.avg_mul_left]
      ring

/-- If `n + a + b ≠ 0`, for any nonzero `vNA`, `vAB`, `vBN` and bits, the three conditions
`v ⬝ (xᵀ T) = σ` along the cyclic common points hold simultaneously for exactly `1/8` of the
matrices `T`. -/
theorem avg_fanoCycle_three_selectorIndicators_eq_one_eighth
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2) :
    Probability.avg (fun T : MatrixSpace 3 q ↦
      (if dotProduct vNA.1
          (rowReadout (fanoCommonPoint n a hna).1 T) = sigmaNA then
        (1 : ℝ) else 0) *
      (if dotProduct vAB.1
          (rowReadout (fanoCommonPoint a b hab).1 T) = sigmaAB then
        (1 : ℝ) else 0) *
      (if dotProduct vBN.1
          (rowReadout (fanoCommonPoint b n hnb.symm).1 T) = sigmaBN then
        (1 : ℝ) else 0)) = 1 / 8 := by
  let indicatorNA : (Fin q → F2) → ℝ := fun z ↦
    if dotProduct vNA.1 z = sigmaNA then 1 else 0
  let indicatorAB : (Fin q → F2) → ℝ := fun z ↦
    if dotProduct vAB.1 z = sigmaAB then 1 else 0
  let indicatorBN : (Fin q → F2) → ℝ := fun z ↦
    if dotProduct vBN.1 z = sigmaBN then 1 else 0
  rw [show (fun T : MatrixSpace 3 q ↦
      (if dotProduct vNA.1
          (rowReadout (fanoCommonPoint n a hna).1 T) = sigmaNA then
        (1 : ℝ) else 0) *
      (if dotProduct vAB.1
          (rowReadout (fanoCommonPoint a b hab).1 T) = sigmaAB then
        (1 : ℝ) else 0) *
      (if dotProduct vBN.1
          (rowReadout (fanoCommonPoint b n hnb.symm).1 T) = sigmaBN then
        (1 : ℝ) else 0)) = fun T ↦
      indicatorNA (rowReadout (fanoCommonPoint n a hna).1 T) *
        indicatorAB (rowReadout (fanoCommonPoint a b hab).1 T) *
        indicatorBN (rowReadout (fanoCommonPoint b n hnb.symm).1 T) by
    rfl]
  rw [avg_mul_mul_comp_fanoCycle_rowReadouts
    n a b hna hnb hab hnotLine indicatorNA indicatorAB indicatorBN]
  have hNA : Probability.avg indicatorNA = 1 / 2 := by
    exact avg_dotProduct_eq_indicator q vNA.1 vNA.2 sigmaNA
  have hAB : Probability.avg indicatorAB = 1 / 2 := by
    exact avg_dotProduct_eq_indicator q vAB.1 vAB.2 sigmaAB
  have hBN : Probability.avg indicatorBN = 1 / 2 := by
    exact avg_dotProduct_eq_indicator q vBN.1 vBN.2 sigmaBN
  rw [hNA, hAB, hBN]
  norm_num

/-- The Hamming distance from `phi`, restricted to the fibre `v ⬝ z = σ`, to the constant sign `s`.
-/
def selectedRowHalfConstantDistance
    {q : ℕ} (v : NonzeroVector q) (sigma : F2)
    (phi : FanoRowSketch q) (s : Sign) : ℝ :=
  hammingDistance (fun z : DotFiber v.1 sigma ↦ phi z.1) (fun _ ↦ s)

/-- The Hamming distance from the mixed cross with data `(x, v, σ, phi, psi)` to `g`. -/
def mixedCrossAmbientError
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : FanoRowSketch q) (psi : (Fin p → F2) → Sign)
    (g : MatrixSpace p q → Sign) : ℝ :=
  hammingDistance
    (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T) g

/-- If `n + a + b ≠ 0`, take mixed crosses with row directions the common points of `(n, a)` and
`(a, b)`. The probability that their row functions disagree at independent uniform points of the
halves where they are used is at most `4` times the sum of their distances to `g`. -/
theorem fanoCycle_selectedRowBranchPairDisagreement_le_four_mul_commonAmbient
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB : NonzeroVector q) (sigmaNA sigmaAB : F2)
    (phiNA phiAB : FanoRowSketch q)
    (psiNA psiAB : (Fin 3 → F2) → Sign)
    (g : MatrixSpace 3 q → Sign) :
    hammingDistance
        (fun pair : DotFiber vNA.1 sigmaNA × DotFiber vAB.1 sigmaAB ↦
          phiNA pair.1.1)
        (fun pair ↦ phiAB pair.2.1) ≤
      4 * (hammingDistance
          (fun T ↦ Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
            (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA T) g +
        hammingDistance
          (fun T ↦ Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
            (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB T) g) := by
  let xNA := fanoCommonPoint n a hna
  let xAB := fanoCommonPoint a b hab
  let GNA : Cross 3 q :=
    Cross.mixedCross xNA.1 vNA.1 xNA.2 vNA.2 sigmaNA phiNA psiNA
  let GAB : Cross 3 q :=
    Cross.mixedCross xAB.1 vAB.1 xAB.2 vAB.2 sigmaAB phiAB psiAB
  let selectedPair : ((Fin q → F2) × (Fin q → F2)) → ℝ := fun pair ↦
    if hNA : dotProduct vNA.1 pair.1 = sigmaNA then
      if hAB : dotProduct vAB.1 pair.2 = sigmaAB then
        if phiNA pair.1 = phiAB pair.2 then 0 else 1
      else 0
    else 0
  have hnormalize := avg_extend_two_dotFibers_eq_quarter_mul_avg
    vNA vAB sigmaNA sigmaAB (fun zNA zAB ↦
      if phiNA zNA.1 = phiAB zAB.1 then 0 else 1)
  change Probability.avg selectedPair =
      (1 / 4 : ℝ) * hammingDistance
        (fun pair : DotFiber vNA.1 sigmaNA × DotFiber vAB.1 sigmaAB ↦
          phiNA pair.1.1)
        (fun pair ↦ phiAB pair.2.1) at hnormalize
  have hdropThird :
      Probability.avg (fun rows : FanoCycleRowReadoutTriple q ↦
        selectedPair (rows.1, rows.2.1)) = Probability.avg selectedPair := by
    calc
      Probability.avg (fun rows : FanoCycleRowReadoutTriple q ↦
          selectedPair (rows.1, rows.2.1)) =
          Probability.avg (fun zNA : Fin q → F2 ↦
            Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
              selectedPair (zNA, rows.1))) := by
        exact Probability.avg_prod_eq_avg_avg
          (fun (zNA : Fin q → F2)
            (rows : (Fin q → F2) × (Fin q → F2)) ↦
              selectedPair (zNA, rows.1))
      _ = Probability.avg (fun zNA : Fin q → F2 ↦
          Probability.avg (fun zAB : Fin q → F2 ↦ selectedPair (zNA, zAB))) := by
        apply congrArg Probability.avg
        funext zNA
        calc
          Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
              selectedPair (zNA, rows.1)) =
              Probability.avg (fun zAB : Fin q → F2 ↦
                Probability.avg (fun _zBN : Fin q → F2 ↦ selectedPair (zNA, zAB))) := by
            exact Probability.avg_prod_eq_avg_avg
              (fun (zAB : Fin q → F2) (_zBN : Fin q → F2) ↦
                selectedPair (zNA, zAB))
          _ = Probability.avg (fun zAB : Fin q → F2 ↦
              selectedPair (zNA, zAB)) := by
            apply congrArg Probability.avg
            funext zAB
            exact Probability.avg_const _
      _ = Probability.avg selectedPair := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun (zNA : Fin q → F2) (zAB : Fin q → F2) ↦
            selectedPair (zNA, zAB))).symm
  have huniform := avg_comp_fanoCycle_rowReadouts
    n a b hna hnb hab hnotLine
      (fun rows : FanoCycleRowReadoutTriple q ↦
        selectedPair (rows.1, rows.2.1))
  have hselectedAmbient :
      Probability.avg (fun T : MatrixSpace 3 q ↦
        selectedPair (rowReadout xNA.1 T, rowReadout xAB.1 T)) =
        Probability.avg selectedPair := by
    exact huniform.trans hdropThird
  have hpoint : ∀ T : MatrixSpace 3 q,
      selectedPair (rowReadout xNA.1 T, rowReadout xAB.1 T) ≤
        (if GNA T = g T then 0 else 1) +
          (if GAB T = g T then 0 else 1) := by
    intro T
    by_cases hNA : dotProduct vNA.1 (rowReadout xNA.1 T) = sigmaNA
    · by_cases hAB : dotProduct vAB.1 (rowReadout xAB.1 T) = sigmaAB
      · have hEvalNA := Cross.mixedCross_apply_of_branch_eq
          xNA.1 vNA.1 xNA.2 vNA.2 sigmaNA phiNA psiNA T hNA
        have hEvalAB := Cross.mixedCross_apply_of_branch_eq
          xAB.1 vAB.1 xAB.2 vAB.2 sigmaAB phiAB psiAB T hAB
        by_cases hphi : phiNA (rowReadout xNA.1 T) =
            phiAB (rowReadout xAB.1 T)
        · simp [selectedPair, hNA, hAB, hphi]
          positivity
        · by_cases hGNA : GNA T = g T
          · have hGAB : GAB T ≠ g T := by
              intro hGAB
              apply hphi
              rw [← hEvalNA, ← hEvalAB]
              exact hGNA.trans hGAB.symm
            simp [selectedPair, hNA, hAB, hphi, hGNA, hGAB]
          · simp [selectedPair, hNA, hAB, hphi, hGNA]
            positivity
      · simp [selectedPair, hNA, hAB]
        positivity
    · simp [selectedPair, hNA]
      positivity
  have havg := Probability.avg_le_avg hpoint
  rw [hselectedAmbient, hnormalize, Probability.avg_add] at havg
  change (1 / 4 : ℝ) * hammingDistance
      (fun pair : DotFiber vNA.1 sigmaNA × DotFiber vAB.1 sigmaAB ↦
        phiNA pair.1.1)
      (fun pair ↦ phiAB pair.2.1) ≤
    hammingDistance (fun T ↦ GNA T) g +
      hammingDistance (fun T ↦ GAB T) g at havg
  dsimp [GNA, GAB, xNA, xAB] at havg ⊢
  linarith

/-- If `n + a + b ≠ 0`, three mixed crosses with row directions the cyclic common points, with
distances `eNA`, `eAB`, `eBN` to `g` and arbitrary column directions, admit one constant sign `s`
whose distances to their row functions on the halves where they are used are at most
`4 (eNA + eAB)`, `8 (eNA + eAB)` and `4 (eAB + eBN) + 8 (eNA + eAB)`. -/
theorem exists_commonSign_for_fanoCycle_selectedRowBranches
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2)
    (phiNA phiAB phiBN : FanoRowSketch q)
    (psiNA psiAB psiBN : (Fin 3 → F2) → Sign)
    (g : MatrixSpace 3 q → Sign) :
    ∃ s : Sign,
      selectedRowHalfConstantDistance vNA sigmaNA phiNA s ≤
          4 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) ∧
        selectedRowHalfConstantDistance vAB sigmaAB phiAB s ≤
          8 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) ∧
        selectedRowHalfConstantDistance vBN sigmaBN phiBN s ≤
          4 * (mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g +
            mixedCrossAmbientError (fanoCommonPoint b n hnb.symm) vBN
              sigmaBN phiBN psiBN g) +
          8 * (mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
              sigmaNA phiNA psiNA g +
            mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
              sigmaAB phiAB psiAB g) := by
  let eNA := mixedCrossAmbientError (fanoCommonPoint n a hna) vNA
    sigmaNA phiNA psiNA g
  let eAB := mixedCrossAmbientError (fanoCommonPoint a b hab) vAB
    sigmaAB phiAB psiAB g
  let eBN := mixedCrossAmbientError (fanoCommonPoint b n hnb.symm) vBN
    sigmaBN phiBN psiBN g
  have hNAAB :=
    fanoCycle_selectedRowBranchPairDisagreement_le_four_mul_commonAmbient
      n a b hna hnb hab hnotLine vNA vAB sigmaNA sigmaAB
        phiNA phiAB psiNA psiAB g
  change hammingDistance
      (fun pair : DotFiber vNA.1 sigmaNA × DotFiber vAB.1 sigmaAB ↦
        phiNA pair.1.1)
      (fun pair ↦ phiAB pair.2.1) ≤ 4 * (eNA + eAB) at hNAAB
  have hnotLineRotated : a.1 + b.1 + n.1 ≠ 0 := by
    intro hline
    apply hnotLine
    simpa [add_comm, add_left_comm, add_assoc] using hline
  have hABBN :=
    fanoCycle_selectedRowBranchPairDisagreement_le_four_mul_commonAmbient
      a b n hab hna.symm hnb.symm hnotLineRotated vAB vBN sigmaAB sigmaBN
        phiAB phiBN psiAB psiBN g
  change hammingDistance
      (fun pair : DotFiber vAB.1 sigmaAB × DotFiber vBN.1 sigmaBN ↦
        phiAB pair.1.1)
      (fun pair ↦ phiBN pair.2.1) ≤ 4 * (eAB + eBN) at hABBN
  let : Nonempty (DotFiber vNA.1 sigmaNA) := nonempty_dotFiber vNA sigmaNA
  let : Nonempty (DotFiber vAB.1 sigmaAB) := nonempty_dotFiber vAB sigmaAB
  let : Nonempty (DotFiber vBN.1 sigmaBN) := nonempty_dotFiber vBN sigmaBN
  obtain ⟨s, hsNA, hsAB, hsBN⟩ :=
    exists_commonSign_of_three_independent_pairBounds
      (fun z : DotFiber vNA.1 sigmaNA ↦ phiNA z.1)
      (fun z : DotFiber vAB.1 sigmaAB ↦ phiAB z.1)
      (fun z : DotFiber vBN.1 sigmaBN ↦ phiBN z.1)
      (4 * (eNA + eAB)) (4 * (eAB + eBN)) hNAAB hABBN
  refine ⟨s, ?_, ?_, ?_⟩
  · dsimp [selectedRowHalfConstantDistance, eNA, eAB] at hsNA ⊢
    exact hsNA
  · dsimp [selectedRowHalfConstantDistance, eNA, eAB] at hsAB ⊢
    linarith
  · dsimp [selectedRowHalfConstantDistance, eNA, eAB, eBN] at hsBN ⊢
    linarith

/-- If `n + a + b ≠ 0`, for any nonzero `vNA`, `vAB`, `vBN` and any bits, some matrix satisfies the
three branch conditions `v ⬝ (xᵀ T) = β` along the cyclic common points. -/
theorem exists_matrix_with_fanoCycle_selectorBits
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (betaNA betaAB betaBN : F2) :
    ∃ T : MatrixSpace 3 q,
      dotProduct vNA.1 (rowReadout (fanoCommonPoint n a hna).1 T) = betaNA ∧
        dotProduct vAB.1 (rowReadout (fanoCommonPoint a b hab).1 T) = betaAB ∧
        dotProduct vBN.1
          (rowReadout (fanoCommonPoint b n hnb.symm).1 T) = betaBN := by
  let zNA : DotFiber vNA.1 betaNA :=
    Classical.choice (nonempty_dotFiber vNA betaNA)
  let zAB : DotFiber vAB.1 betaAB :=
    Classical.choice (nonempty_dotFiber vAB betaAB)
  let zBN : DotFiber vBN.1 betaBN :=
    Classical.choice (nonempty_dotFiber vBN betaBN)
  rcases exists_matrix_with_fanoCycle_rowReadouts
      n a b hna hnb hab hnotLine zNA.1 zAB.1 zBN.1 with
    ⟨T, hNA, hAB, hBN⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hNA]
    exact zNA.2
  · rw [hAB]
    exact zAB.2
  · rw [hBN]
    exact zBN.2

/-- If `n + a + b ≠ 0` and the three cyclic mixed crosses are equal as `Cross` values, their row
functions agree at any three points chosen in the respective halves where they are used. The proof
uses only that the crosses agree as functions of matrices; equality of `Cross` values forces equal
row directions, which the three distinct common points do not have, so the hypotheses `hNAAB`,
`hABBN` cannot hold as stated. -/
theorem fanoCycle_selectedRowBranches_eq_of_mixedCross_eq
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2)
    (phiNA phiAB phiBN : FanoRowSketch q)
    (psiNA psiAB psiBN : (Fin 3 → F2) → Sign)
    (hNAAB :
      Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
          (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA =
        Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB)
    (hABBN :
      Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB =
        Cross.mixedCross (fanoCommonPoint b n hnb.symm).1 vBN.1
          (fanoCommonPoint b n hnb.symm).2 vBN.2 sigmaBN phiBN psiBN)
    (zNA : DotFiber vNA.1 sigmaNA) (zAB : DotFiber vAB.1 sigmaAB)
    (zBN : DotFiber vBN.1 sigmaBN) :
    phiNA zNA.1 = phiAB zAB.1 ∧ phiAB zAB.1 = phiBN zBN.1 := by
  rcases exists_matrix_with_fanoCycle_rowReadouts
      n a b hna hnb hab hnotLine zNA.1 zAB.1 zBN.1 with
    ⟨T, hTNA, hTAB, hTBN⟩
  have hEvalNA := Cross.mixedCross_apply_of_branch_eq
    (fanoCommonPoint n a hna).1 vNA.1
    (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA T (by
      rw [hTNA]
      exact zNA.2)
  have hEvalAB := Cross.mixedCross_apply_of_branch_eq
    (fanoCommonPoint a b hab).1 vAB.1
    (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB T (by
      rw [hTAB]
      exact zAB.2)
  have hEvalBN := Cross.mixedCross_apply_of_branch_eq
    (fanoCommonPoint b n hnb.symm).1 vBN.1
    (fanoCommonPoint b n hnb.symm).2 vBN.2 sigmaBN phiBN psiBN T (by
      rw [hTBN]
      exact zBN.2)
  rw [hTNA] at hEvalNA
  rw [hTAB] at hEvalAB
  rw [hTBN] at hEvalBN
  constructor
  · rw [← hEvalNA, ← hEvalAB]
    exact congrArg (fun G : Cross 3 q ↦ G T) hNAAB
  · rw [← hEvalAB, ← hEvalBN]
    exact congrArg (fun G : Cross 3 q ↦ G T) hABBN

/-- If `n + a + b ≠ 0` and the three cyclic mixed crosses are equal as `Cross` values, their row
functions are all equal to one constant sign on the halves where they are used. As for
`fanoCycle_selectedRowBranches_eq_of_mixedCross_eq`, the hypotheses cannot hold as stated. -/
theorem exists_common_constant_on_fanoCycle_selectedRowBranches
    {q : ℕ} (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (vNA vAB vBN : NonzeroVector q) (sigmaNA sigmaAB sigmaBN : F2)
    (phiNA phiAB phiBN : FanoRowSketch q)
    (psiNA psiAB psiBN : (Fin 3 → F2) → Sign)
    (hNAAB :
      Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
          (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA =
        Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB)
    (hABBN :
      Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
          (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB =
        Cross.mixedCross (fanoCommonPoint b n hnb.symm).1 vBN.1
          (fanoCommonPoint b n hnb.symm).2 vBN.2 sigmaBN phiBN psiBN) :
    ∃ s : Sign,
      (∀ z : DotFiber vNA.1 sigmaNA, phiNA z.1 = s) ∧
        (∀ z : DotFiber vAB.1 sigmaAB, phiAB z.1 = s) ∧
        ∀ z : DotFiber vBN.1 sigmaBN, phiBN z.1 = s := by
  let zNA₀ : DotFiber vNA.1 sigmaNA :=
    Classical.choice (nonempty_dotFiber vNA sigmaNA)
  let zAB₀ : DotFiber vAB.1 sigmaAB :=
    Classical.choice (nonempty_dotFiber vAB sigmaAB)
  let zBN₀ : DotFiber vBN.1 sigmaBN :=
    Classical.choice (nonempty_dotFiber vBN sigmaBN)
  let s := phiNA zNA₀.1
  have hbase := fanoCycle_selectedRowBranches_eq_of_mixedCross_eq
    n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
      phiNA phiAB phiBN psiNA psiAB psiBN hNAAB hABBN zNA₀ zAB₀ zBN₀
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    have hz := fanoCycle_selectedRowBranches_eq_of_mixedCross_eq
      n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
        phiNA phiAB phiBN psiNA psiAB psiBN hNAAB hABBN z zAB₀ zBN₀
    exact hz.1.trans hbase.1.symm
  · intro z
    have hz := fanoCycle_selectedRowBranches_eq_of_mixedCross_eq
      n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
        phiNA phiAB phiBN psiNA psiAB psiBN hNAAB hABBN zNA₀ z zBN₀
    exact hz.1.symm
  · intro z
    have hz := fanoCycle_selectedRowBranches_eq_of_mixedCross_eq
      n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
        phiNA phiAB phiBN psiNA psiAB psiBN hNAAB hABBN zNA₀ zAB₀ z
    exact (hbase.1.trans hz.2).symm

end
end Grassmann.BilinearForms
