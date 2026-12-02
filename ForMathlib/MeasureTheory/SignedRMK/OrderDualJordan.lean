import Mathlib.Algebra.Order.Field.Basic
import ForMathlib.MeasureTheory.SignedRMK.C0Lattice
import ForMathlib.MeasureTheory.SignedRMK.PositiveFunctional

/-!
# Jordan decomposition for bounded linear functionals on `C₀(X,ℝ)`

Every bounded linear functional `Λ` on `C₀(X,ℝ)` is a difference of two positive bounded linear
functionals. The positive part is the Riesz–Kantorovich formula
`Λ⁺(x) = sSup {Λ y | 0 ≤ y ≤ x}` on the positive cone, extended linearly. This is the
decomposition used by the signed Riesz–Markov–Kakutani theorem.
-/

namespace ForMathlib

noncomputable section

namespace SignedRMK

variable {X : Type*} [TopologicalSpace X]

open scoped ZeroAtInfty

namespace OrderDualJordan

open scoped Classical

local instance instSubC0OrderDualJordan : Sub (C₀(X, ℝ)) := ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0OrderDualJordan : AddGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
local instance instNormedAddCommGroupC0OrderDualJordan : NormedAddCommGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup
local instance instNormedSpaceC0OrderDualJordan : NormedSpace ℝ (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedSpace

/-- The set of (real) values `Λ y` with `0 ≤ y ≤ x` (pointwise order). -/
def valuesBelow (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (x : C₀(X, ℝ)) : Set ℝ :=
  {r | ∃ y : C₀(X, ℝ), (∀ z, 0 ≤ y z) ∧ (∀ z, y z ≤ x z) ∧ r = Λ y}

lemma valuesBelow_nonempty_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    Set.Nonempty (valuesBelow (X := X) Λ x) := by
  refine ⟨Λ 0, ?_⟩
  refine ⟨0, ?_, ?_, rfl⟩
  · intro z
    simp
  · intro z
    simpa using hx z

lemma valuesBelow_bddAbove_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    BddAbove (valuesBelow (X := X) Λ x) := by
  refine ⟨‖Λ‖ * ‖x‖, ?_⟩
  intro r hr
  rcases hr with ⟨y, hy0, hyx, rfl⟩
  -- `Λ y ≤ |Λ y| ≤ ‖Λ‖ * ‖y‖ ≤ ‖Λ‖ * ‖x‖`.
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    -- Solid norm: since `0 ≤ y ≤ x`, we have `|y| ≤ |x|` pointwise.
    have habs : |y| ≤ |x| := by
      refine (C0Lattice.le_iff_forall (X := X) |y| |x|).2 ?_
      intro z
      have hyz : 0 ≤ y z := hy0 z
      have hxz : 0 ≤ x z := hx z
      have hyxz : y z ≤ x z := hyx z
      simpa [C0Lattice.abs_apply, abs_of_nonneg hyz, abs_of_nonneg hxz] using hyxz
    exact norm_le_norm_of_abs_le_abs habs
  have hΛ : |Λ y| ≤ ‖Λ‖ * ‖y‖ := by
    simpa [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm Λ y)
  have : Λ y ≤ ‖Λ‖ * ‖x‖ := by
    calc
      Λ y ≤ |Λ y| := le_abs_self _
      _ ≤ ‖Λ‖ * ‖y‖ := hΛ
      _ ≤ ‖Λ‖ * ‖x‖ := by gcongr
  exact this

lemma valuesBelow_le_opNorm_mul_norm_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    ∀ r ∈ valuesBelow (X := X) Λ x, r ≤ ‖Λ‖ * ‖x‖ := by
  intro r hr
  have hb := valuesBelow_bddAbove_of_nonneg (X := X) Λ (x := x) hx
  rcases hb with ⟨B, hB⟩
  have hrB : r ≤ B := hB hr
  rcases hr with ⟨y, hy0, hyx, rfl⟩
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    have habs : |y| ≤ |x| := by
      refine (C0Lattice.le_iff_forall (X := X) |y| |x|).2 ?_
      intro z
      have hyz : 0 ≤ y z := hy0 z
      have hxz : 0 ≤ x z := hx z
      have hyxz : y z ≤ x z := hyx z
      simpa [C0Lattice.abs_apply, abs_of_nonneg hyz, abs_of_nonneg hxz] using hyxz
    exact norm_le_norm_of_abs_le_abs habs
  have hΛ : |Λ y| ≤ ‖Λ‖ * ‖y‖ := by
    simpa [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm Λ y)
  have : Λ y ≤ ‖Λ‖ * ‖x‖ := by
    calc
      Λ y ≤ |Λ y| := le_abs_self _
      _ ≤ ‖Λ‖ * ‖y‖ := hΛ
      _ ≤ ‖Λ‖ * ‖x‖ := by gcongr
  exact this

/-- The Riesz–Kantorovich candidate `Λ⁺(x)` for `x ≥ 0`, as `sSup {Λ y | 0 ≤ y ≤ x}`. -/
def posPartValue (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (x : C₀(X, ℝ)) : ℝ :=
  sSup (valuesBelow (X := X) Λ x)

lemma le_posPartValue_of_mem_valuesBelow
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} {r : ℝ}
    (hx : ∀ z, 0 ≤ x z)
    (hr : r ∈ valuesBelow (X := X) Λ x) :
    r ≤ posPartValue (X := X) Λ x := by
  exact le_csSup (valuesBelow_bddAbove_of_nonneg (X := X) Λ (x := x) hx) hr

lemma zero_mem_valuesBelow_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    (0 : ℝ) ∈ valuesBelow (X := X) Λ x := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro z; simp
  · intro z; simpa using hx z
  · simp

lemma posPartValue_nonneg_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    0 ≤ posPartValue (X := X) Λ x := by
  have h0 : (0 : ℝ) ≤ posPartValue (X := X) Λ x :=
    le_posPartValue_of_mem_valuesBelow (X := X) Λ (x := x) hx
      (zero_mem_valuesBelow_of_nonneg (X := X) Λ hx)
  simpa using h0

lemma posPartValue_mono
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x x' : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) (hxx' : ∀ z, x z ≤ x' z) :
    posPartValue (X := X) Λ x ≤ posPartValue (X := X) Λ x' := by
  have hsub : valuesBelow (X := X) Λ x ⊆ valuesBelow (X := X) Λ x' := by
    intro r hr
    rcases hr with ⟨y, hy0, hyx, rfl⟩
    refine ⟨y, hy0, ?_, rfl⟩
    intro z
    exact (hyx z).trans (hxx' z)
  have hb : BddAbove (valuesBelow (X := X) Λ x') :=
    valuesBelow_bddAbove_of_nonneg (X := X) Λ (x := x') (fun z => (hx z).trans (hxx' z))
  have hn : Set.Nonempty (valuesBelow (X := X) Λ x) := valuesBelow_nonempty_of_nonneg (X := X) Λ hx
  exact csSup_le_csSup hb hn hsub

lemma posPartValue_le_opNorm_mul_norm_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    posPartValue (X := X) Λ x ≤ ‖Λ‖ * ‖x‖ := by
  have hn : Set.Nonempty (valuesBelow (X := X) Λ x) :=
    valuesBelow_nonempty_of_nonneg (X := X) Λ hx
  refine csSup_le hn ?_
  intro r hr
  exact valuesBelow_le_opNorm_mul_norm_of_nonneg (X := X) Λ (x := x) hx r hr

/-!
### Riesz decomposition for the pointwise lattice `C₀(X,ℝ)`

For the Riesz–Kantorovich construction we need that if `0 ≤ u ≤ x + y` (pointwise), then we can
write `u = u₁ + u₂` with `0 ≤ u₁ ≤ x` and `0 ≤ u₂ ≤ y`. For pointwise ordered function spaces this
is given by `u₁ := u ⊓ x` and `u₂ := u - u₁`.
-/

lemma exists_decomp_le_add_of_nonneg
    {x y u : C₀(X, ℝ)}
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (hu0 : ∀ z, 0 ≤ u z) (huxy : ∀ z, u z ≤ x z + y z) :
    ∃ u1 u2 : C₀(X, ℝ),
      (∀ z, 0 ≤ u1 z) ∧ (∀ z, u1 z ≤ x z) ∧
      (∀ z, 0 ≤ u2 z) ∧ (∀ z, u2 z ≤ y z) ∧
      u = u1 + u2 := by
  classical
  let u1 : C₀(X, ℝ) := u ⊓ x
  let u2 : C₀(X, ℝ) := u - u1
  refine ⟨u1, u2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have : 0 ≤ min (u z) (x z) := by
      exact le_min (hu0 z) (hx z)
    simpa [u1, C0Lattice.inf_apply] using this
  · intro z
    have : min (u z) (x z) ≤ x z := min_le_right _ _
    simp only [C0Lattice.min_apply, inf_le_right, u1]
  · intro z
    have : 0 ≤ u z - min (u z) (x z) := by
      -- `min (u z) (x z) ≤ u z`
      exact sub_nonneg.2 (min_le_left _ _)
    simp only [ZeroAtInftyContinuousMap.coe_sub, Pi.sub_apply, C0Lattice.min_apply, sub_nonneg,
      inf_le_left, u2, u1]
  · intro z
    -- `u2 z = u z - min(u z, x z) = max (u z - x z) 0 ≤ y z` using `u z ≤ x z + y z`
    have hsub : u z - x z ≤ y z := by
      have := huxy z
      linarith
    have : u z - min (u z) (x z) ≤ y z := by
      -- `u - min(u,x) = max (u-x) 0`
      have hmax : u z - min (u z) (x z) = max (u z - x z) 0 := by
        by_cases hux : u z ≤ x z
        · have : min (u z) (x z) = u z := min_eq_left hux
          -- both sides are `0`
          have hsub : u z - x z ≤ 0 := sub_nonpos.2 hux
          simp [this, hsub]
        · have hxle : x z ≤ u z := le_of_not_ge hux
          have : min (u z) (x z) = x z := min_eq_right hxle
          -- here `u z - x z ≥ 0`, so `max (u z - x z) 0 = u z - x z`
          have hsub0 : 0 ≤ u z - x z := sub_nonneg.2 hxle
          simp [this, max_eq_left hsub0]
      have h0le : 0 ≤ y z := hy z
      have hmaxle : max (u z - x z) 0 ≤ y z := by
        exact max_le_iff.2 ⟨hsub, h0le⟩
      simpa [hmax] using hmaxle
    simpa [u2, u1, C0Lattice.inf_apply, Pi.sub_apply] using this
  · -- `u = u1 + u2`
    ext z
    simp [u2, u1, sub_eq_add_neg]

lemma posPartValue_add_le
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x y : C₀(X, ℝ)}
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    posPartValue (X := X) Λ (x + y) ≤ posPartValue (X := X) Λ x + posPartValue (X := X) Λ y := by
  have hnonempty : Set.Nonempty (valuesBelow (X := X) Λ (x + y)) :=
    valuesBelow_nonempty_of_nonneg (X := X) Λ (x := x + y) (by
      intro z
      simpa [Pi.add_apply] using add_nonneg (hx z) (hy z))
  refine csSup_le hnonempty ?_
  intro r hr
  rcases hr with ⟨u, hu0, huxy, rfl⟩
  -- Decompose `u` as `u1 + u2` with `u1 ≤ x` and `u2 ≤ y`
  have huxy' : ∀ z, u z ≤ x z + y z := by
    intro z
    simpa [Pi.add_apply] using huxy z
  rcases exists_decomp_le_add_of_nonneg (X := X) (x := x) (y := y) (u := u)
      hx hy hu0 huxy' with
    ⟨u1, u2, hu10, hu1x, hu20, hu2y, hu_eq⟩
  have hu1_mem : Λ u1 ∈ valuesBelow (X := X) Λ x := ⟨u1, hu10, hu1x, rfl⟩
  have hu2_mem : Λ u2 ∈ valuesBelow (X := X) Λ y := ⟨u2, hu20, hu2y, rfl⟩
  have hle1 : Λ u1 ≤ posPartValue (X := X) Λ x :=
    le_posPartValue_of_mem_valuesBelow (X := X) Λ (x := x) hx hu1_mem
  have hle2 : Λ u2 ≤ posPartValue (X := X) Λ y :=
    le_posPartValue_of_mem_valuesBelow (X := X) Λ (x := y) hy hu2_mem
  have : Λ u = Λ u1 + Λ u2 := by
    calc
      Λ u = Λ (u1 + u2) := by simp only [hu_eq, map_add]
      _ = Λ u1 + Λ u2 := by simp only [ContinuousLinearMap.map_add]
  calc
    Λ u = Λ u1 + Λ u2 := this
    _ ≤ posPartValue (X := X) Λ x + posPartValue (X := X) Λ y := by gcongr

lemma valuesBelow_add_mem
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x y : C₀(X, ℝ)} {r1 r2 : ℝ}
    (hr1 : r1 ∈ valuesBelow (X := X) Λ x) (hr2 : r2 ∈ valuesBelow (X := X) Λ y) :
    (r1 + r2) ∈ valuesBelow (X := X) Λ (x + y) := by
  rcases hr1 with ⟨u1, hu10, hu1x, rfl⟩
  rcases hr2 with ⟨u2, hu20, hu2y, rfl⟩
  refine ⟨u1 + u2, ?_, ?_, ?_⟩
  · intro z
    simpa [Pi.add_apply] using add_nonneg (hu10 z) (hu20 z)
  · intro z
    have : u1 z + u2 z ≤ x z + y z := add_le_add (hu1x z) (hu2y z)
    simpa [Pi.add_apply] using this
  · simp [ContinuousLinearMap.map_add]

lemma posPartValue_le_add_posPartValue
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x y : C₀(X, ℝ)}
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    posPartValue (X := X) Λ x + posPartValue (X := X) Λ y ≤ posPartValue (X := X) Λ (x + y) := by
  refine le_of_forall_lt ?_
  intro c hc
  -- define `δ > 0` so that `(supx-δ) + (supy-δ) > c`
  let δ : ℝ := (posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c) / 4
  have hδpos : 0 < δ := by
    have hgap : 0 < posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c := sub_pos.2 hc
    have : 0 < (posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c) / 4 := by
      exact div_pos hgap (by norm_num)
    simpa [δ] using this
  have hx_nonempty : Set.Nonempty (valuesBelow (X := X) Λ x) :=
    valuesBelow_nonempty_of_nonneg (X := X) Λ hx
  have hy_nonempty : Set.Nonempty (valuesBelow (X := X) Λ y) :=
    valuesBelow_nonempty_of_nonneg (X := X) Λ hy
  obtain ⟨r1, hr1, hr1_gt⟩ :=
    exists_lt_of_lt_csSup (s := valuesBelow (X := X) Λ x) hx_nonempty (sub_lt_self _ hδpos)
  obtain ⟨r2, hr2, hr2_gt⟩ :=
    exists_lt_of_lt_csSup (s := valuesBelow (X := X) Λ y) hy_nonempty (sub_lt_self _ hδpos)
  have hr12 : r1 + r2 ∈ valuesBelow (X := X) Λ (x + y) :=
    valuesBelow_add_mem (X := X) Λ (x := x) (y := y) hr1 hr2
  have hsum_gt : c < r1 + r2 := by
    -- first, `c < (supx-δ) + (supy-δ)`
    have hc0 : c < (posPartValue (X := X) Λ x - δ) + (posPartValue (X := X) Λ y - δ) := by
      have : 0 < posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c := by linarith
      -- `((supx-δ)+(supy-δ)) - c = (supx+supy-c) - 2δ = (supx+supy-c)/2`
      have : (posPartValue (X := X) Λ x - δ) + (posPartValue (X := X) Λ y - δ) - c =
          (posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c) / 2 := by
        simp [δ]
        ring
      have hpos : 0 < (posPartValue (X := X) Λ x + posPartValue (X := X) Λ y - c) / 2 := by
        nlinarith [this]
      have : c < (posPartValue (X := X) Λ x - δ) + (posPartValue (X := X) Λ y - δ) := by
        have : 0 < (posPartValue (X := X) Λ x - δ) + (posPartValue (X := X) Λ y - δ) - c := by
          simpa [this] using hpos
        exact sub_pos.1 this
      exact this
    have hlt : (posPartValue (X := X) Λ x - δ) + (posPartValue (X := X) Λ y - δ) < r1 + r2 :=
      add_lt_add hr1_gt hr2_gt
    exact lt_trans hc0 hlt
  have hle : r1 + r2 ≤ posPartValue (X := X) Λ (x + y) :=
    le_posPartValue_of_mem_valuesBelow (X := X) Λ (x := x + y)
      (by intro z; simpa [Pi.add_apply] using add_nonneg (hx z) (hy z)) hr12
  exact lt_of_lt_of_le hsum_gt hle

lemma posPartValue_add
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {x y : C₀(X, ℝ)}
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) :
    posPartValue (X := X) Λ (x + y) = posPartValue (X := X) Λ x + posPartValue (X := X) Λ y := by
  refine le_antisymm ?_ ?_
  · exact posPartValue_add_le (X := X) Λ (x := x) (y := y) hx hy
  · exact posPartValue_le_add_posPartValue (X := X) Λ (x := x) (y := y) hx hy

lemma smul_mem_valuesBelow_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {x : C₀(X, ℝ)} {r : ℝ} (hr : r ∈ valuesBelow (X := X) Λ x) :
    (c * r) ∈ valuesBelow (X := X) Λ (c • x) := by
  rcases hr with ⟨y, hy0, hyx, rfl⟩
  refine ⟨c • y, ?_, ?_, ?_⟩
  · intro z
    simpa [Pi.smul_apply] using mul_nonneg hc (hy0 z)
  · intro z
    have : c * y z ≤ c * x z := mul_le_mul_of_nonneg_left (hyx z) hc
    simpa [Pi.smul_apply, smul_eq_mul] using this
  · simp only [map_smul, smul_eq_mul]

lemma div_smul_mem_valuesBelow_of_pos
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    {x : C₀(X, ℝ)} {r : ℝ} (hr : r ∈ valuesBelow (X := X) Λ (c • x)) :
    (r / c) ∈ valuesBelow (X := X) Λ x := by
  rcases hr with ⟨y, hy0, hycx, rfl⟩
  refine ⟨(1 / c) • y, ?_, ?_, ?_⟩
  · intro z
    have hc' : 0 ≤ (1 / c) := by exact one_div_nonneg.2 (le_of_lt hc)
    simpa [Pi.smul_apply] using mul_nonneg hc' (hy0 z)
  · intro z
    -- From `y z ≤ c * x z` conclude `(1/c) * y z ≤ x z`.
    have : y z / c ≤ x z := by
      refine (div_le_iff₀ hc).2 ?_
      simpa [mul_comm, mul_left_comm, mul_assoc] using hycx z
    simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using this
  · -- `Λ ((1/c) • y) = (Λ y) / c`
    simp only [div_eq_mul_inv, mul_comm, mul_one, map_smul, smul_eq_mul]

lemma posPartValue_smul_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {x : C₀(X, ℝ)} (hx : ∀ z, 0 ≤ x z) :
    posPartValue (X := X) Λ (c • x) = c * posPartValue (X := X) Λ x := by
  classical
  by_cases hcz : c = 0
  · subst hcz
    -- `valuesBelow Λ 0 = {0}`, hence `posPartValue Λ 0 = 0`.
    have hset : valuesBelow (X := X) Λ (0 : C₀(X, ℝ)) = {0} := by
      ext r
      constructor
      · intro hr
        rcases hr with ⟨y, hy0, hy0', rfl⟩
        have : y = 0 := by
          ext z
          have : y z = 0 := le_antisymm (hy0' z) (hy0 z)
          simpa using this
        subst this
        simp
      · intro hr
        rcases Set.mem_singleton_iff.1 hr with rfl
        refine ⟨0, ?_, ?_, ?_⟩
        · intro z; simp
        · intro z; simp
        · simp
    simp [posPartValue, hset]
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
  have hx' : ∀ z, 0 ≤ (c • x) z := by
    intro z
    simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (hx z)
  -- identify the value set for `c • x` as the scaled image of the value set for `x`
  have hset :
      valuesBelow (X := X) Λ (c • x) = (fun r : ℝ => c * r) '' valuesBelow (X := X) Λ x := by
    ext r
    constructor
    · intro hr
      have hr' : (r / c) ∈ valuesBelow (X := X) Λ x :=
        div_smul_mem_valuesBelow_of_pos (X := X) Λ (c := c) hcpos (x := x) (r := r) hr
      refine ⟨r / c, hr', ?_⟩
      field_simp [hcpos.ne']
    · rintro ⟨r0, hr0, rfl⟩
      exact smul_mem_valuesBelow_of_nonneg (X := X) Λ (c := c) hc (x := x) (r := r0) hr0
  have hLUBx :
      IsLUB (valuesBelow (X := X) Λ x) (posPartValue (X := X) Λ x) := by
    unfold posPartValue
    exact isLUB_csSup (valuesBelow_nonempty_of_nonneg (X := X) Λ hx)
      (valuesBelow_bddAbove_of_nonneg (X := X) Λ (x := x) hx)
  have hLUBscaled :
      IsLUB ((fun r : ℝ => c * r) '' valuesBelow (X := X) Λ x) (c * posPartValue (X := X) Λ x) :=
    (IsLUB.mul_left (a := c) (ha := hc) hLUBx)
  have hLUBcx :
      IsLUB (valuesBelow (X := X) Λ (c • x)) (posPartValue (X := X) Λ (c • x)) := by
    unfold posPartValue
    exact isLUB_csSup (valuesBelow_nonempty_of_nonneg (X := X) Λ hx')
      (valuesBelow_bddAbove_of_nonneg (X := X) Λ (x := c • x) hx')
  have hLUBcx' :
      IsLUB (valuesBelow (X := X) Λ (c • x)) (c * posPartValue (X := X) Λ x) := by
    simpa [hset] using hLUBscaled
  exact hLUBcx.unique hLUBcx'

/-!
### Extending `posPartValue` to a linear functional

We use the classical “difference of nonnegative parts” construction, together with the fact that
the Riesz–Kantorovich formula is additive and positively homogeneous on the positive cone.
-/

/-- The positive part `f⁺ = f ⊔ 0` of `f ∈ C₀(X, ℝ)`. -/
def posPartC0 (f : C₀(X, ℝ)) : C₀(X, ℝ) := f ⊔ 0
/-- The negative part `f⁻ = (-f) ⊔ 0` of `f ∈ C₀(X, ℝ)`, so that `f = f⁺ - f⁻`. -/
def negPartC0 (f : C₀(X, ℝ)) : C₀(X, ℝ) := (-f) ⊔ 0

lemma posPartC0_nonneg (f : C₀(X, ℝ)) : ∀ z, 0 ≤ posPartC0 (X := X) f z := by
  intro z
  simp [posPartC0]

lemma negPartC0_nonneg (f : C₀(X, ℝ)) : ∀ z, 0 ≤ negPartC0 (X := X) f z := by
  intro z
  simp [negPartC0]

lemma posPartC0_neg (f : C₀(X, ℝ)) : posPartC0 (X := X) (-f) = negPartC0 (X := X) f := by
  ext z
  simp [posPartC0, negPartC0]

lemma negPartC0_neg (f : C₀(X, ℝ)) : negPartC0 (X := X) (-f) = posPartC0 (X := X) f := by
  ext z
  simp [posPartC0, negPartC0]

lemma sub_posPartC0_negPartC0 (f : C₀(X, ℝ)) :
    f = posPartC0 (X := X) f - negPartC0 (X := X) f := by
  ext z
  -- pointwise: `a = max a 0 - max (-a) 0`
  simpa [posPartC0, negPartC0, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    (max_zero_sub_max_neg_zero_eq_self (f z)).symm

lemma posPartValue_sub_eq_of_sub_eq
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {u v u' v' : C₀(X, ℝ)}
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (hu' : ∀ z, 0 ≤ u' z) (hv' : ∀ z, 0 ≤ v' z)
    (hsub : u - v = u' - v') :
    posPartValue (X := X) Λ u - posPartValue (X := X) Λ v =
      posPartValue (X := X) Λ u' - posPartValue (X := X) Λ v' := by
  -- From `u - v = u' - v'` we get `u + v' = u' + v`.
  have hadd : u + v' = u' + v := by
    have := congrArg (fun w => w + v + v') hsub
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  -- Use additivity of `posPartValue` on the positive cone.
  have hpos : posPartValue (X := X) Λ (u + v') = posPartValue (X := X) Λ u + posPartValue (X := X) Λ v' :=
    posPartValue_add (X := X) Λ (x := u) (y := v') hu hv'
  have hpos' : posPartValue (X := X) Λ (u' + v) = posPartValue (X := X) Λ u' + posPartValue (X := X) Λ v :=
    posPartValue_add (X := X) Λ (x := u') (y := v) hu' hv
  have : posPartValue (X := X) Λ u + posPartValue (X := X) Λ v' =
      posPartValue (X := X) Λ u' + posPartValue (X := X) Λ v := by
    calc
      posPartValue (X := X) Λ u + posPartValue (X := X) Λ v'
          = posPartValue (X := X) Λ (u + v') := by simp only [hpos]
      _ = posPartValue (X := X) Λ (u' + v) := by simp only [hadd]
      _ = posPartValue (X := X) Λ u' + posPartValue (X := X) Λ v := by simp only [hpos']
  linarith

/-- The positive part `Λ⁺` of `Λ` as a linear map: `Λ⁺ f = posPartValue Λ f⁺ - posPartValue Λ f⁻`.
It is well defined and linear because `posPartValue Λ` is additive and positively homogeneous on
the positive cone. -/
def posPartLinear (Λ : C₀(X, ℝ) →L[ℝ] ℝ) : C₀(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := posPartValue (X := X) Λ (posPartC0 (X := X) f) - posPartValue (X := X) Λ (negPartC0 (X := X) f)
  map_add' f g := by
    -- use the decomposition `f+g = (f⁺+g⁺) - (f⁻+g⁻)` and well-definedness
    have hu : ∀ z, 0 ≤ (posPartC0 (X := X) f + posPartC0 (X := X) g) z := by
      intro z
      simpa [Pi.add_apply] using add_nonneg (posPartC0_nonneg (X := X) f z) (posPartC0_nonneg (X := X) g z)
    have hv : ∀ z, 0 ≤ (negPartC0 (X := X) f + negPartC0 (X := X) g) z := by
      intro z
      simpa [Pi.add_apply] using add_nonneg (negPartC0_nonneg (X := X) f z) (negPartC0_nonneg (X := X) g z)
    have hsub :
        posPartC0 (X := X) (f + g) - negPartC0 (X := X) (f + g) =
          (posPartC0 (X := X) f + posPartC0 (X := X) g) -
            (negPartC0 (X := X) f + negPartC0 (X := X) g) := by
      -- both sides equal `f+g`
      have hf : f = posPartC0 (X := X) f - negPartC0 (X := X) f :=
        sub_posPartC0_negPartC0 (X := X) f
      have hg : g = posPartC0 (X := X) g - negPartC0 (X := X) g :=
        sub_posPartC0_negPartC0 (X := X) g
      calc
        posPartC0 (X := X) (f + g) - negPartC0 (X := X) (f + g) = (f + g) := by
          simpa [sub_eq_add_neg] using (sub_posPartC0_negPartC0 (X := X) (f + g)).symm
        _ =
            (posPartC0 (X := X) f - negPartC0 (X := X) f) +
              (posPartC0 (X := X) g - negPartC0 (X := X) g) := by
          conv_lhs => rw [hf, hg]
        _ =
            (posPartC0 (X := X) f + posPartC0 (X := X) g) -
              (negPartC0 (X := X) f + negPartC0 (X := X) g) := by
          abel
    have hwd :=
      posPartValue_sub_eq_of_sub_eq (X := X) Λ
        (u := posPartC0 (X := X) (f + g)) (v := negPartC0 (X := X) (f + g))
        (u' := posPartC0 (X := X) f + posPartC0 (X := X) g)
        (v' := negPartC0 (X := X) f + negPartC0 (X := X) g)
        (posPartC0_nonneg (X := X) (f + g)) (negPartC0_nonneg (X := X) (f + g))
        hu hv hsub
    have haddPos :
        posPartValue (X := X) Λ (posPartC0 (X := X) f + posPartC0 (X := X) g) =
          posPartValue (X := X) Λ (posPartC0 (X := X) f) + posPartValue (X := X) Λ (posPartC0 (X := X) g) :=
      posPartValue_add (X := X) Λ (x := posPartC0 (X := X) f) (y := posPartC0 (X := X) g)
        (posPartC0_nonneg (X := X) f) (posPartC0_nonneg (X := X) g)
    have haddNeg :
        posPartValue (X := X) Λ (negPartC0 (X := X) f + negPartC0 (X := X) g) =
          posPartValue (X := X) Λ (negPartC0 (X := X) f) + posPartValue (X := X) Λ (negPartC0 (X := X) g) :=
      posPartValue_add (X := X) Λ (x := negPartC0 (X := X) f) (y := negPartC0 (X := X) g)
        (negPartC0_nonneg (X := X) f) (negPartC0_nonneg (X := X) g)
    have := hwd
    simp only [sub_eq_add_neg, add_comm, haddPos, haddNeg, neg_add_rev, add_assoc] at this
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  map_smul' c f := by
    classical
    have hs_nonneg :
        ∀ {c : ℝ}, 0 ≤ c →
          (posPartValue (X := X) Λ (posPartC0 (X := X) (c • f)) -
              posPartValue (X := X) Λ (negPartC0 (X := X) (c • f))) =
            c * (posPartValue (X := X) Λ (posPartC0 (X := X) f) -
              posPartValue (X := X) Λ (negPartC0 (X := X) f)) := by
      intro c hc
      have hu : ∀ z, 0 ≤ (c • posPartC0 (X := X) f) z := by
        intro z
        simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (posPartC0_nonneg (X := X) f z)
      have hv : ∀ z, 0 ≤ (c • negPartC0 (X := X) f) z := by
        intro z
        simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (negPartC0_nonneg (X := X) f z)
      have hsub :
          posPartC0 (X := X) (c • f) - negPartC0 (X := X) (c • f) =
            (c • posPartC0 (X := X) f) - (c • negPartC0 (X := X) f) := by
        -- both sides equal `c•f`
        calc
          posPartC0 (X := X) (c • f) - negPartC0 (X := X) (c • f) = (c • f) := by
            simpa [sub_eq_add_neg] using (sub_posPartC0_negPartC0 (X := X) (c • f)).symm
          _ = c • (posPartC0 (X := X) f - negPartC0 (X := X) f) := by
            simpa using congrArg (fun g => c • g) (sub_posPartC0_negPartC0 (X := X) f)
          _ = (c • posPartC0 (X := X) f) - (c • negPartC0 (X := X) f) := by
            ext z
            simp [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
      have hwd :=
        posPartValue_sub_eq_of_sub_eq (X := X) Λ
          (u := posPartC0 (X := X) (c • f)) (v := negPartC0 (X := X) (c • f))
          (u' := c • posPartC0 (X := X) f) (v' := c • negPartC0 (X := X) f)
          (posPartC0_nonneg (X := X) (c • f)) (negPartC0_nonneg (X := X) (c • f))
          hu hv hsub
      have hmulPos :
          posPartValue (X := X) Λ (c • posPartC0 (X := X) f) =
            c * posPartValue (X := X) Λ (posPartC0 (X := X) f) :=
        posPartValue_smul_of_nonneg (X := X) Λ (c := c) hc (x := posPartC0 (X := X) f)
          (posPartC0_nonneg (X := X) f)
      have hmulNeg :
          posPartValue (X := X) Λ (c • negPartC0 (X := X) f) =
            c * posPartValue (X := X) Λ (negPartC0 (X := X) f) :=
        posPartValue_smul_of_nonneg (X := X) Λ (c := c) hc (x := negPartC0 (X := X) f)
          (negPartC0_nonneg (X := X) f)
      have := hwd
      linarith [this, hmulPos, hmulNeg]
    by_cases hc : 0 ≤ c
    · -- positive scalar
      have := hs_nonneg (c := c) hc
      simpa [smul_eq_mul] using this
    · -- negative scalar: `c•f = -( (-c)•f)`
      have hc' : 0 ≤ -c := by linarith
      have hneg (g : C₀(X, ℝ)) :
          (posPartValue (X := X) Λ (posPartC0 (X := X) (-g)) -
            posPartValue (X := X) Λ (negPartC0 (X := X) (-g))) =
            -(posPartValue (X := X) Λ (posPartC0 (X := X) g) -
              posPartValue (X := X) Λ (negPartC0 (X := X) g)) := by
        simp only [posPartC0_neg (X := X) g, negPartC0_neg (X := X) g, sub_eq_add_neg, add_comm, neg_add_rev, neg_neg]
      have hcf : c • f = -((-c) • f) := by
        ext z
        simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, neg_smul, neg_neg]
      have hpos := hs_nonneg (c := -c) hc'
      -- `toFun (c•f) = toFun (-( (-c)•f)) = -toFun ((-c)•f) = -( (-c) * toFun f) = c * toFun f`
      have : (posPartValue (X := X) Λ (posPartC0 (X := X) (c • f)) -
            posPartValue (X := X) Λ (negPartC0 (X := X) (c • f))) =
          c * (posPartValue (X := X) Λ (posPartC0 (X := X) f) -
            posPartValue (X := X) Λ (negPartC0 (X := X) f)) := by
        have :
            (posPartValue (X := X) Λ (posPartC0 (X := X) (c • f)) -
              posPartValue (X := X) Λ (negPartC0 (X := X) (c • f))) =
              (posPartValue (X := X) Λ (posPartC0 (X := X) (-((-c) • f))) -
                posPartValue (X := X) Λ (negPartC0 (X := X) (-((-c) • f)))) := by
          simp only [hcf]
        calc
          (posPartValue (X := X) Λ (posPartC0 (X := X) (c • f)) -
              posPartValue (X := X) Λ (negPartC0 (X := X) (c • f)))
              =
              -(posPartValue (X := X) Λ (posPartC0 (X := X) ((-c) • f)) -
                posPartValue (X := X) Λ (negPartC0 (X := X) ((-c) • f))) := by
                rw [hcf]
                simpa using (hneg ((-c) • f))
          _ = -((-c) * (posPartValue (X := X) Λ (posPartC0 (X := X) f) -
                posPartValue (X := X) Λ (negPartC0 (X := X) f))) := by
                have := hs_nonneg (c := -c) hc'
                simpa [mul_assoc] using congrArg (fun r => -r) this
          _ = c * (posPartValue (X := X) Λ (posPartC0 (X := X) f) -
                posPartValue (X := X) Λ (negPartC0 (X := X) f)) := by ring
      simpa [smul_eq_mul] using this

lemma posPartLinear_bound (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (f : C₀(X, ℝ)) :
    ‖posPartLinear (X := X) Λ f‖ ≤ (2 * ‖Λ‖) * ‖f‖ := by
  -- bound each `posPartValue` by `‖Λ‖ * ‖f‖` and use triangle inequality
  have hpos :
      posPartValue (X := X) Λ (posPartC0 (X := X) f) ≤ ‖Λ‖ * ‖f‖ := by
    have hnorm : ‖posPartC0 (X := X) f‖ ≤ ‖f‖ := by
      -- `|f ⊔ 0| ≤ |f|` pointwise
      have habs : |posPartC0 (X := X) f| ≤ |f| := by
        refine (C0Lattice.le_iff_forall (X := X) (|posPartC0 (X := X) f|) (|f|)).2 ?_
        intro z
        -- `|max(f,0)| = max(f,0) ≤ |f|`
        have h0 : (0 : ℝ) ≤ max (f z) 0 := by simp only [le_sup_right]
        have h : max (f z) 0 ≤ |f z| := max_le (le_abs_self _) (abs_nonneg _)
        simpa [posPartC0, C0Lattice.abs_apply, abs_of_nonneg h0] using h
      have := norm_le_norm_of_abs_le_abs habs
      simpa using this
    have := posPartValue_le_opNorm_mul_norm_of_nonneg (X := X) Λ
      (x := posPartC0 (X := X) f) (posPartC0_nonneg (X := X) f)
    exact le_trans this (by gcongr)
  have hneg :
      posPartValue (X := X) Λ (negPartC0 (X := X) f) ≤ ‖Λ‖ * ‖f‖ := by
    have hnorm : ‖negPartC0 (X := X) f‖ ≤ ‖f‖ := by
      have habs : |negPartC0 (X := X) f| ≤ |f| := by
        refine (C0Lattice.le_iff_forall (X := X) (|negPartC0 (X := X) f|) (|f|)).2 ?_
        intro z
        -- `|max(-f,0)| = max(-f,0) ≤ |f|`
        have h0 : (0 : ℝ) ≤ max (-f z) 0 := by simp only [le_sup_right]
        have h : max (-f z) 0 ≤ |f z| := max_le (neg_le_abs _) (abs_nonneg _)
        simpa [negPartC0, C0Lattice.abs_apply, abs_of_nonneg h0] using h
      have := norm_le_norm_of_abs_le_abs habs
      simpa using this
    have := posPartValue_le_opNorm_mul_norm_of_nonneg (X := X) Λ
      (x := negPartC0 (X := X) f) (negPartC0_nonneg (X := X) f)
    exact le_trans this (by gcongr)
  -- ‖a - b‖ ≤ ‖a‖ + ‖b‖, and `a,b ≥ 0` so `‖a‖ = a`.
  have ha : 0 ≤ posPartValue (X := X) Λ (posPartC0 (X := X) f) :=
    posPartValue_nonneg_of_nonneg (X := X) Λ (posPartC0_nonneg (X := X) f)
  have hb : 0 ≤ posPartValue (X := X) Λ (negPartC0 (X := X) f) :=
    posPartValue_nonneg_of_nonneg (X := X) Λ (negPartC0_nonneg (X := X) f)
  have hnormsub :
      ‖posPartValue (X := X) Λ (posPartC0 (X := X) f) -
        posPartValue (X := X) Λ (negPartC0 (X := X) f)‖
        ≤ posPartValue (X := X) Λ (posPartC0 (X := X) f) +
          posPartValue (X := X) Λ (negPartC0 (X := X) f) := by
    simpa [Real.norm_eq_abs] using abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc
    ‖posPartLinear (X := X) Λ f‖ =
        ‖posPartValue (X := X) Λ (posPartC0 (X := X) f) -
          posPartValue (X := X) Λ (negPartC0 (X := X) f)‖ := rfl
    _ ≤ posPartValue (X := X) Λ (posPartC0 (X := X) f) +
          posPartValue (X := X) Λ (negPartC0 (X := X) f) := hnormsub
    _ ≤ ‖Λ‖ * ‖f‖ + ‖Λ‖ * ‖f‖ := by gcongr
    _ = (2 * ‖Λ‖) * ‖f‖ := by ring

/-- The positive part `Λ⁺` of `Λ` as a bounded linear functional, of norm at most `2‖Λ‖`. On
nonnegative `f` it is `sSup {Λ y | 0 ≤ y ≤ f}`, so `Λ⁺` is positive and `Λ⁺ ≥ Λ` there. -/
def posPartCLM (Λ : C₀(X, ℝ) →L[ℝ] ℝ) : C₀(X, ℝ) →L[ℝ] ℝ :=
  (posPartLinear (X := X) Λ).mkContinuous (2 * ‖Λ‖) (posPartLinear_bound (X := X) Λ)

lemma posPartCLM_apply_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {f : C₀(X, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    posPartCLM (X := X) Λ f = posPartValue (X := X) Λ f := by
  -- `f⁺ = f` and `f⁻ = 0`
  have hpos : posPartC0 (X := X) f = f := by
    ext z
    have : max (f z) 0 = f z := max_eq_left (hf z)
    simpa [posPartC0, C0Lattice.sup_apply] using this
  have hneg : negPartC0 (X := X) f = 0 := by
    ext z
    have : max (-f z) 0 = 0 := max_eq_right (by simpa using neg_nonpos.2 (hf z))
    simpa [negPartC0, C0Lattice.sup_apply] using this
  have hzero : posPartValue (X := X) Λ (0 : C₀(X, ℝ)) = 0 := by
    -- `valuesBelow Λ 0 = {0}`
    have hset : valuesBelow (X := X) Λ (0 : C₀(X, ℝ)) = {0} := by
      ext r
      constructor
      · intro hr
        rcases hr with ⟨y, hy0, hy0', rfl⟩
        have : y = 0 := by
          ext z
          have : y z = 0 := le_antisymm (hy0' z) (hy0 z)
          simpa using this
        subst this
        simp
      · intro hr
        rcases Set.mem_singleton_iff.1 hr with rfl
        refine ⟨0, ?_, ?_, ?_⟩
        · intro z; simp
        · intro z; simp
        · simp
    simp [posPartValue, hset]
  simp [posPartCLM, posPartLinear, hpos, hneg, hzero]

@[simp] lemma posPartValue_zero (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    posPartValue (X := X) Λ (0 : C₀(X, ℝ)) = 0 := by
  -- `valuesBelow Λ 0 = {0}`
  have hset : valuesBelow (X := X) Λ (0 : C₀(X, ℝ)) = {0} := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨y, hy0, hy0', rfl⟩
      have : y = 0 := by
        ext z
        have : y z = 0 := le_antisymm (hy0' z) (hy0 z)
        simpa using this
      subst this
      simp
    · intro hr
      rcases Set.mem_singleton_iff.1 hr with rfl
      refine ⟨0, ?_, ?_, ?_⟩
      · intro z; simp
      · intro z; simp
      · simp
  simp [posPartValue, hset]

lemma posPartCLM_isPositive (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    IsPositiveCLM (X := X) (posPartCLM (X := X) Λ) := by
  intro f hf
  simpa [posPartCLM_apply_of_nonneg (X := X) Λ hf] using
    posPartValue_nonneg_of_nonneg (X := X) Λ (x := f) hf

lemma le_posPartCLM_of_nonneg
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) {f : C₀(X, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    Λ f ≤ posPartCLM (X := X) Λ f := by
  -- `Λ f` is a member of `valuesBelow Λ f` via `y := f`
  have hmem : (Λ f) ∈ valuesBelow (X := X) Λ f := by
    refine ⟨f, hf, ?_, rfl⟩
    intro z
    exact le_rfl
  have : Λ f ≤ posPartValue (X := X) Λ f :=
    le_posPartValue_of_mem_valuesBelow (X := X) Λ (x := f) hf hmem
  simpa [posPartCLM_apply_of_nonneg (X := X) Λ hf] using this

end OrderDualJordan

/-- **Jordan decomposition for functionals on `C₀(X,ℝ)`.**

Any bounded linear functional on `C₀(X,ℝ)` can be written as a difference of two positive bounded
linear functionals.
-/
theorem exists_pos_sub_pos_clm_of_clm'
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ ΛPlus ΛMinus : C₀(X, ℝ) →L[ℝ] ℝ,
      IsPositiveCLM (X := X) ΛPlus ∧
      IsPositiveCLM (X := X) ΛMinus ∧
      Λ = ΛPlus - ΛMinus := by
  classical
  let ΛPlus : C₀(X, ℝ) →L[ℝ] ℝ := OrderDualJordan.posPartCLM (X := X) Λ
  let ΛMinus : C₀(X, ℝ) →L[ℝ] ℝ := ΛPlus - Λ
  refine ⟨ΛPlus, ΛMinus, ?_, ?_, ?_⟩
  · exact OrderDualJordan.posPartCLM_isPositive (X := X) Λ
  · -- positivity of `ΛMinus` on nonnegative functions
    intro f hf
    have hle : Λ f ≤ ΛPlus f := OrderDualJordan.le_posPartCLM_of_nonneg (X := X) Λ (f := f) hf
    exact sub_nonneg.mpr (by simpa [ΛMinus] using hle)
  · -- `Λ = ΛPlus - ΛMinus`
    ext f
    simp only [sub_eq_add_neg, add_comm, neg_add_rev, neg_neg, add_left_comm, add_neg_cancel,
      add_zero, ΛMinus]

end SignedRMK

end

end ForMathlib
