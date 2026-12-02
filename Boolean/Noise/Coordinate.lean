import Boolean.Hypercontractivity.OneBit
import Probability.Average.Basic

/-!
# Coordinate flips and the one-coordinate noise operator

The flip `flipAt i`, the single-coordinate noise operator `Tρ_coord ρ i`, the sharp two-point
Bonami–Beckner inequality, its per-coordinate `2 → 4` consequence `coord_hc_Lp`, and the full noise
operator `Tρ` as a fold of the coordinate operators, with the one-bit case
`hypercontractive_2_4_onebit`. The conditional-expectation operators used to tensorize over
all coordinates are in `Boolean.Noise.ConditionalExpectation`.
-/

namespace Boolean.Cube
noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinate flip and noise operators -/

/-- Flip the Boolean value at coordinate `i`, leaving other coordinates unchanged. -/
@[simp] def flipAt (i : ι) (x : Ω ι) : Ω ι :=
  Function.update x i (!(x i))

omit [Fintype ι] in
@[simp] lemma flipAt_involutive (i : ι) : Function.Involutive (flipAt (ι:=ι) i) := by
  intro x; ext j
  by_cases hji : j = i
  · subst hji; simp [flipAt, Function.update, Bool.not_not]
  · simp [flipAt, Function.update, hji]

omit [Fintype ι] in
@[simp] lemma flipAt_twice (i : ι) (x : Ω ι) :
    flipAt i (flipAt i x) = x := (flipAt_involutive (ι:=ι) i) x

/-- Single-coordinate noise operator: `(T_{ρ,i} f)(x) = ((1+ρ)/2) · f(x) + ((1-ρ)/2) · f(flip_i x)`.
This applies noise only to coordinate `i`, mixing the function value with its flip. -/
noncomputable def Tρ_coord (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ((1 + ρ) / 2) * f x + ((1 - ρ) / 2) * f (flipAt i x)

/-! ## Algebraic two-point Bonami–Beckner inequality (2 to 4)

The scalar inequality applied to each orbit `{x, flip_i x}`.
-/

/-- **Sharp two-point Bonami–Beckner inequality** in algebraic form: for `3ρ² ≤ 1`, with
`α = (1+ρ)/2` and `β = (1-ρ)/2`, `(|αa + βb|⁴ + |αb + βa|⁴)/2 ≤ ((|a|² + |b|²)/2)²`. -/
lemma bb_two_point_pair (ρ a b : ℝ) (hρ : 3 * ρ^2 ≤ 1) :
  ((|((1 + ρ) / 2 * a + (1 - ρ) / 2 * b)| ^ 4
   + |((1 + ρ) / 2 * b + (1 - ρ) / 2 * a)| ^ 4) / 2)
  ≤ ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 := by
  -- write `a = α + t`, `b = α - t` and compare coefficients
  set α := (a + b) / 2
  set t  := (a - b) / 2
  have h1 :
    ((1 + ρ) / 2) * a + ((1 - ρ) / 2) * b
      = α + ρ * t := by
    field_simp [α, t]
    ring
  have h2 :
    ((1 + ρ) / 2) * b + ((1 - ρ) / 2) * a
      = α - ρ * t := by
    field_simp [α, t]
    ring
  have even1 : |α + ρ * t| ^ 4 = (α + ρ * t) ^ 4 := by
    exact Even.pow_abs (by decide) _
  have even2 : |α - ρ * t| ^ 4 = (α - ρ * t) ^ 4 := by
    exact Even.pow_abs (by decide) _
  have poly :
    (α + ρ * t) ^ 4 + (α - ρ * t) ^ 4
      = 2 * (α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4)) := by
    ring
  -- Compare coefficients using 3ρ² ≤ 1
  have A : 6 * ρ^2 - 2 ≤ 0 := by
    have : 3 * ρ^2 ≤ 1 := hρ
    nlinarith
  have B : ρ^4 - 1 ≤ 0 := by
    have h1 : ρ^2 ≤ 1 := by
      have : 3 * ρ^2 ≤ 1 := hρ; nlinarith
    have h2 : 0 ≤ ρ^2 := sq_nonneg ρ
    have h3 : ρ^4 ≤ 1 := by
      calc ρ^4 = (ρ^2)^2 := by ring
           _ ≤ 1^2 := sq_le_sq' (by nlinarith : -1 ≤ ρ^2) h1
           _ = 1 := by ring
    nlinarith
  have nonnegαt : 0 ≤ α^2 * t^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have nonnegt4 : 0 ≤ t^4 := by nlinarith [sq_nonneg t]
  have step :
    α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4)
      ≤ α ^ 4 + 2 * α^2 * t^2 + t^4 := by
    -- rewrite difference as (6ρ²−2) α² t² + (ρ⁴−1) t⁴
    have : (α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4))
             - (α ^ 4 + 2 * α^2 * t^2 + t^4)
             = (6 * ρ^2 - 2) * (α^2 * t^2) + (ρ^4 - 1) * t^4 := by ring
    have h1 : (6 * ρ^2 - 2) * (α^2 * t^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg A nonnegαt
    have h2 : (ρ^4 - 1) * t^4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg B nonnegt4
    have h_sum : (6 * ρ^2 - 2) * (α^2 * t^2) + (ρ^4 - 1) * t^4 ≤ 0 :=
      add_nonpos h1 h2
    linarith
  -- (|a|^2+|b|^2)/2 = α^2 + t^2 and (α^2 + t^2)^2 = α^4 + 2 α^2 t^2 + t^4
  have abs2 : (|a| : ℝ)^2 = a^2 := by simp [pow_two]
  have abs2' : (|b| : ℝ)^2 = b^2 := by simp [pow_two]
  have αt_id : α^2 + t^2 = (a^2 + b^2) / 2 := by
    have : 2 * (α^2 + t^2) = a^2 + b^2 := by
      simp only [α, t]; ring
    linarith
  have rhs_id :
    ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 = (α ^ 2 + t ^ 2) ^ 2 := by
    simp [abs2, abs2', αt_id]
  have lhs_calc :
    ((|((1 + ρ) / 2 * a + (1 - ρ) / 2 * b)| ^ 4
       + |((1 + ρ) / 2 * b + (1 - ρ) / 2 * a)| ^ 4) / 2)
    ≤ α ^ 4 + 2 * α^2 * t^2 + t^4 := by
    calc
      ((|((1 + ρ) / 2 * a + (1 - ρ) / 2 * b)| ^ 4
         + |((1 + ρ) / 2 * b + (1 - ρ) / 2 * a)| ^ 4) / 2)
          = ((α + ρ * t) ^ 4 + (α - ρ * t) ^ 4) / 2 := by
              simp only [h1, h2, even1, even2]
      _ = (2 * (α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4))) / 2 := by
              simp only [poly]
      _ =  α ^ 4 + 6 * α^2 * (ρ^2 * t^2) + (ρ^4 * t^4) := by ring
      _ ≤  α ^ 4 + 2 * α^2 * t^2 + t^4 := step
  have rhs_calc : (α ^ 2 + t ^ 2) ^ 2 = α ^ 4 + 2 * α^2 * t^2 + t^4 := by ring
  calc
    ((|((1 + ρ) / 2 * a + (1 - ρ) / 2 * b)| ^ 4
       + |((1 + ρ) / 2 * b + (1 - ρ) / 2 * a)| ^ 4) / 2)
      ≤ α ^ 4 + 2 * α^2 * t^2 + t^4 := lhs_calc
    _ = (α ^ 2 + t ^ 2) ^ 2 := rhs_calc.symm
    _ = ((|a| ^ 2 + |b| ^ 2) / 2) ^ 2 := by rw [αt_id, abs2, abs2']

/-! ## Pairing by an involution

Involution-based symmetrization allows summing a pointwise inequality over pairs.
-/

/-- For an involution `σ` on a finite type, `∑_x g(x) = (1/2) · ∑_x (g(x) + g(σ x))`. -/
lemma sum_symm_by_involution
  {α : Type*} [Fintype α] (σ : α → α) (hσ : Function.Involutive σ)
  (g : α → ℝ) :
  ∑ x, g x = (1/2 : ℝ) * ∑ x, (g x + g (σ x)) := by
  classical
  have : ∑ x, g (σ x) = ∑ x, g x := by
    have σ_bij : Function.Bijective σ := Function.Involutive.bijective hσ
    rw [← Fintype.sum_bijective σ σ_bij (fun x => g (σ x)) g (fun _ => rfl)]
  calc ∑ x, g x
      = ∑ x, g (σ x) := this.symm
    _ = (1/2) * (∑ x, g (σ x) + ∑ x, g (σ x)) := by ring
    _ = (1/2) * (∑ x, g x + ∑ x, g (σ x)) := by rw [this]
    _ = (1/2) * ∑ x, (g x + g (σ x)) := by rw [← Finset.sum_add_distrib]

/-! ## Averages on a two-element space -/

/-- On a 2-element space with a swapping involution `σ`,
`avg (((g x + g (σ x))/2)²) = (avg g)²`. -/
lemma avg_symmetric_sq_eq_sq_avg_on_two_element
  {α : Type*} [Fintype α] [DecidableEq α]
  (hcard : Fintype.card α = 2)
  (σ : α → α) (hσ : Function.Involutive σ)
  (hσ_nontrivial : ∃ x, σ x ≠ x)
  (g : α → ℝ) :
  Probability.avg (fun x : α => ((g x + g (σ x)) / 2) ^ 2)
    = (Probability.avg (fun x : α => g x)) ^ 2 := by
  classical
  have σ_bij : Function.Bijective σ := Function.Involutive.bijective hσ
  have pos : 0 < Fintype.card α := by omega
  have : Nonempty α := Fintype.card_pos_iff.mp pos
  obtain ⟨a⟩ := (by infer_instance : Nonempty α)
  have ex_b : ∃ b : α, b ≠ a := by
    by_contra h
    push Not at h
    have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.mpr (fun x y => by
      rw [h x, h y])
    omega
  obtain ⟨b, hab⟩ := ex_b

  -- Show these are the only two elements
  have only_two : ∀ x : α, x = a ∨ x = b := by
    intro x
    by_contra hx
    push Not at hx
    have : 3 ≤ Fintype.card α := by
      have hxab : x ∉ ({a, b} : Finset α) := by simp [hx.1, hx.2]
      have h3 : ({a, b, x} : Finset α).card = 3 := by
        show (insert a (insert b {x}) : Finset α).card = 3
        have ha_not_mem : a ∉ (insert b {x} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          push Not
          exact ⟨hab.symm, hx.1.symm⟩
        have hb_not_mem : b ∉ ({x} : Finset α) := by
          simp only [Finset.mem_singleton]
          exact hx.2.symm
        calc (insert a (insert b {x}) : Finset α).card
            = (insert b {x} : Finset α).card + 1 := Finset.card_insert_of_notMem ha_not_mem
          _ = ({x} : Finset α).card + 1 + 1 := by
                rw [Finset.card_insert_of_notMem hb_not_mem]
          _ = 1 + 1 + 1 := by simp
          _ = 3 := rfl
      calc 3 = ({a, b, x} : Finset α).card := h3.symm
        _ ≤ Finset.univ.card := by
            apply Finset.card_le_card
            intro y _
            exact Finset.mem_univ y
        _ = Fintype.card α := by simp
    omega

  -- Since σ is nontrivial, it must swap
  obtain ⟨w, hw⟩ := hσ_nontrivial
  have σ_swaps : σ a = b ∧ σ b = a := by
    have : w = a ∨ w = b := only_two w
    cases this with
    | inl ha =>
      have hw' : σ a ≠ a := by rwa [← ha]
      have hσa : σ a = b := by
        have : σ a = a ∨ σ a = b := only_two (σ a)
        cases this
        · contradiction
        · assumption
      constructor
      · exact hσa
      · calc σ b = σ (σ a) := by rw [hσa]
             _ = a := hσ a
    | inr hb =>
      have hw' : σ b ≠ b := by rwa [← hb]
      have hσb : σ b = a := by
        have : σ b = a ∨ σ b = b := only_two (σ b)
        cases this
        · assumption
        · contradiction
      constructor
      · calc σ a = σ (σ b) := by rw [hσb]
             _ = b := hσ b
      · exact hσb

  have sum_all : ∑ x : α, g x = g a + g b := by
    calc ∑ x : α, g x
        = ∑ x ∈ Finset.univ, g x := rfl
      _ = ∑ x ∈ ({a, b} : Finset α), g x := by
          congr 1
          ext x
          simp [only_two x]
      _ = g a + g b := Finset.sum_pair hab.symm

  have sum_lhs : ∑ x : α, ((g x + g (σ x)) / 2) ^ 2 =
                ((g a + g b) / 2) ^ 2 + ((g b + g a) / 2) ^ 2 := by
    calc ∑ x : α, ((g x + g (σ x)) / 2) ^ 2
        = ∑ x ∈ ({a, b} : Finset α), ((g x + g (σ x)) / 2) ^ 2 := by
            congr 1
            ext x
            simp [only_two x]
      _ = ((g a + g (σ a)) / 2) ^ 2 + ((g b + g (σ b)) / 2) ^ 2 := by
            rw [Finset.sum_pair hab.symm]
      _ = ((g a + g b) / 2) ^ 2 + ((g b + g a) / 2) ^ 2 := by
            rw [σ_swaps.1, σ_swaps.2]

  simp only [Probability.avg]
  rw [hcard, sum_all, sum_lhs]
  norm_num
  ring

/-! ## Per-coordinate 2-to-4 step

The two-point inequality summed over the orbits of `flip_i`.
-/

/-- The sharp two-point bound summed over all `flip_i` pairs:
`∑_x |T_{ρ,i} f x|⁴ ≤ ∑_x ((|f x|² + |f (flip_i x)|²)/2)²` for `3ρ² ≤ 1`. -/
lemma coord_step_pairwise
  (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) (hρ : 3 * ρ^2 ≤ 1) :
  (∑ x, |Tρ_coord ρ i f x| ^ 4)
    ≤ ∑ x, ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2 := by
  classical
  let σ := flipAt (ι:=ι) i
  have hσ : Function.Involutive σ := flipAt_involutive (ι:=ι) i
  have step :
    ∀ x, (|Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4) / 2
          ≤ ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2 := by
    intro x
    -- unpack the two terms for the pair {x, σ x}
    have t1 :
      Tρ_coord ρ i f x
        = ((1 + ρ) / 2) * f x + ((1 - ρ) / 2) * f (σ x) := rfl
    have t2 :
      Tρ_coord ρ i f (σ x)
        = ((1 + ρ) / 2) * f (σ x) + ((1 - ρ) / 2) * f (σ (σ x)) := rfl
    have : σ (σ x) = x := by simpa using hσ x
    simpa [t1, t2, this, add_comm] using
      bb_two_point_pair ρ (f x) (f (σ x)) hρ
  -- Average (sum) the pairwise bound over `x`, using the involution symmetry trick.
  have Hleft :
      ∑ x, |Tρ_coord ρ i f x| ^ 4
        = (1/2 : ℝ) * ∑ x, (|Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4) := by
    simpa using sum_symm_by_involution (σ) hσ (fun x => |Tρ_coord ρ i f x| ^ 4)
  have Hright :
      (1/2 : ℝ) * ∑ x, (|Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4)
      ≤ (1/2 : ℝ) * ∑ x, (2 * ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h := step x
    calc |Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4
        = 2 * ((|Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4) / 2) := by ring
      _ ≤ 2 * ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2 := by linarith
  have σ_eq : ∀ x, σ x = flipAt i x := by intro; rfl
  calc ∑ x, |Tρ_coord ρ i f x| ^ 4
      = (1/2 : ℝ) * ∑ x, (|Tρ_coord ρ i f x| ^ 4 + |Tρ_coord ρ i f (σ x)| ^ 4) := Hleft
    _ ≤ (1/2 : ℝ) * ∑ x, (2 * ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2) := Hright
    _ = (1/2 : ℝ) * (2 * ∑ x, ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2) := by
        congr 1
        rw [← Finset.mul_sum]
    _ = ∑ x, ((|f x| ^ 2 + |f (σ x)| ^ 2) / 2) ^ 2 := by ring
    _ = ∑ x, ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [σ_eq]

/-- The per-coordinate hypercontractive step in probabilistic form:
`avg |T_{ρ,i} f|⁴ ≤ avg ((|f|² + |f ∘ flip_i|²)/2)²`. -/
lemma coord_hc_avg
  (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) (hρ : 3 * ρ^2 ≤ 1) :
  avg (fun x => |Tρ_coord ρ i f x| ^ 4)
  ≤ avg (fun x => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2) := by
  classical
  have h := coord_step_pairwise (ι:=ι) ρ i f hρ
  have hcard_pos : (0 : ℝ) < (Fintype.card (Ω ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  calc avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4)
      = (1 : ℝ) / Fintype.card (Ω ι) * ∑ x, |Tρ_coord ρ i f x| ^ 4 := rfl
    _ ≤ (1 : ℝ) / Fintype.card (Ω ι) * ∑ x, ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2 := by
        exact mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hcard_pos.le)
    _ = avg (fun x : Ω ι => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2) := rfl

/-- Per-coordinate 2-to-4 inequality in `L⁴` norm form:
`‖T_{ρ,i} f‖₄ ≤ (avg ((|f|² + |f ∘ flip_i|²)/2)²)^{1/4}` for `3ρ² ≤ 1`. -/
lemma coord_hc_Lp
  (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) (hρ : 3 * ρ^2 ≤ 1) :
  LpNorm 4 (Tρ_coord ρ i f)
  ≤ (avg (fun x => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2)) ^ (1/4 : ℝ) := by
  have := coord_hc_avg (ι:=ι) ρ i f hρ
  have nonneg : 0 ≤ avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4) := by
    have : (0 : ℝ) ≤ ∑ x : Ω ι, |Tρ_coord ρ i f x| ^ 4 :=
      Finset.sum_nonneg (by intro x _; exact pow_nonneg (abs_nonneg _) _)
    have hcoeff : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) := by
      positivity
    have hmul : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : Ω ι, |Tρ_coord ρ i f x| ^ 4 :=
      mul_nonneg hcoeff this
    simpa [avg] using hmul
  have h_avg := coord_hc_avg (ι:=ι) ρ i f hρ
  have : (avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4)) ^ (1/4 : ℝ)
        ≤ (avg (fun x => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2)) ^ (1/4 : ℝ) := by
    refine Real.rpow_le_rpow nonneg h_avg (by norm_num)
  simpa [LpNorm]

/-- The full noise operator `T_ρ`, defined as the composition of single-coordinate
noise operators over all coordinates. This equals `⊗_i T_{ρ,i}` (the tensor product). -/
noncomputable def Tρ (ρ : ℝ) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  (Finset.univ.toList.foldl (fun g i => Tρ_coord ρ i g) f)

end

/-- **One-bit hypercontractivity**: when `|ι| = 1`, the 2-to-4 hypercontractive inequality
`‖T_ρ f‖₄ ≤ ‖f‖₂` holds for `3ρ² ≤ 1`. -/
theorem hypercontractive_2_4_onebit
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1)
  (ι : Type*) [Fintype ι] [DecidableEq ι]
  (hcard : Fintype.card ι = 1)
  (f : Ω ι → ℝ) :
  LpNorm 4 (Tρ (ι:=ι) ρ f) ≤ LpNorm 2 f := by
  classical
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card ι ≤ 1)
  have : Nonempty ι := by
    rw [← Fintype.card_pos_iff, hcard]; norm_num
  obtain ⟨i⟩ := this
  have T_is_coord :
      Tρ (ι:=ι) ρ f
      = Tρ_coord ρ i f := by
    have hlen : (Finset.univ (α:=ι)).toList.length = 1 := by
      simp [Finset.length_toList, hcard]
    have hne : (Finset.univ (α:=ι)).toList ≠ [] := by
      intro h
      simp [h] at hlen
    obtain ⟨j, tl, htl⟩ := List.exists_cons_of_ne_nil hne
    have htl_empty : tl = [] := by
      have : List.length (j :: tl) = 1 := by rw [← htl]; exact hlen
      simp [List.length_cons] at this
      omega
    have : j = i := Subsingleton.elim _ _
    rw [Tρ]
    simp only [htl, htl_empty, List.foldl_cons, List.foldl_nil, this]
  have step := coord_hc_avg (ι:=ι) ρ i f hρ
  -- when `|ι| = 1`, flipping the unique coordinate swaps the two points of the cube
  -- so the right-hand side is exactly `(avg |f|²)²`
  have rhs_id :
    avg (fun x : Ω ι =>
      ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2)
    = (avg (fun x : Ω ι => |f x| ^ 2)) ^ 2 := by
    classical
    have hσ : Function.Involutive (flipAt (ι:=ι) i) := flipAt_involutive _
    -- write ∑ over x as (1/2) ∑ over x [g(x)+g(σ x)] and simplify
    have := sum_symm_by_involution
      (flipAt (ι:=ι) i)
      hσ
      (fun x : Ω ι => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2)
    have sym_eq : ∀ x, ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2
                     = ((|f (flipAt i x)| ^ 2 + |f x| ^ 2) / 2) ^ 2 := by
      intro x
      ring_nf
    have hcard2 : (Fintype.card (Ω ι) : ℝ) = 2 := by
      simp [hcard]
    have flipAt_nontrivial : ∃ x, flipAt i x ≠ x := by
      use (fun j => if j = i then true else false)
      simp [flipAt]
    have h_ust := avg_symmetric_sq_eq_sq_avg_on_two_element
      (by simp [hcard] : Fintype.card (Ω ι) = 2)
      (flipAt i)
      hσ
      flipAt_nontrivial
      (fun x => |f x| ^ 2)
    have avg_eq : ∀ (g : Ω ι → ℝ), Probability.avg g = avg g := by
      intro g
      simp only [Probability.avg, avg]
      ring
    simpa [avg_eq] using h_ust
  -- turn the average inequality into the Lᵖ inequality
  have nonneg : 0 ≤ avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4) := by
    have h_sum : (0 : ℝ) ≤ ∑ x : Ω ι, |Tρ_coord ρ i f x| ^ 4 :=
      Finset.sum_nonneg (by intro x _; exact pow_nonneg (abs_nonneg _) _)
    have hcoeff : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) := by
      positivity
    have hmul : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : Ω ι, |Tρ_coord ρ i f x| ^ 4 :=
      mul_nonneg hcoeff h_sum
    simpa [avg] using hmul
  have h_rpow : (avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4)) ^ (1/4 : ℝ)
              ≤ ((avg (fun x : Ω ι => |f x| ^ 2)) ^ 2) ^ (1/4 : ℝ) := by
    refine Real.rpow_le_rpow nonneg ?_ (by norm_num)
    calc avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4)
        ≤ avg (fun x => ((|f x| ^ 2 + |f (flipAt i x)| ^ 2) / 2) ^ 2) := step
      _ = (avg (fun x : Ω ι => |f x| ^ 2)) ^ 2 := rhs_id
  have avg_f2_nonneg : 0 ≤ avg (fun x : Ω ι => |f x| ^ 2) := by
    have h_sum : (0 : ℝ) ≤ ∑ x : Ω ι, |f x| ^ 2 :=
      Finset.sum_nonneg (by intro x _; exact sq_nonneg _)
    have hcoeff : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) := by
      positivity
    have hmul : 0 ≤ ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : Ω ι, |f x| ^ 2 :=
      mul_nonneg hcoeff h_sum
    simpa [avg] using hmul
  calc LpNorm 4 (Tρ ρ f)
      = (avg (fun x : Ω ι => |Tρ_coord ρ i f x| ^ 4)) ^ (1/4 : ℝ) := by simp [LpNorm, T_is_coord]
    _ ≤ ((avg (fun x : Ω ι => |f x| ^ 2)) ^ 2) ^ (1/4 : ℝ) := h_rpow
    _ = (avg (fun x : Ω ι => |f x| ^ 2)) ^ (1/2 : ℝ) := by
        have : ((avg (fun x : Ω ι => |f x| ^ 2)) ^ (2:ℕ)) ^ (1/4 : ℝ)
             = (avg (fun x : Ω ι => |f x| ^ 2)) ^ ((2:ℝ) * (1/4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul avg_f2_nonneg]
          norm_num
        simp only [this]
        norm_num
    _ = LpNorm 2 f := by simp [LpNorm]

/-!
The full 2-to-4 inequality `‖T_ρ f‖₄ ≤ ‖f‖₂` for `3ρ² ≤ 1` and every finite `ι` is
`Boolean.Cube.hypercontractive_2_4` (module `Boolean.Hypercontractivity.Bonami`).
-/

end Boolean.Cube
