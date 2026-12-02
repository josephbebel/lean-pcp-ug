import Grassmann.BilinearForms.JointRowReadout

/-!
# Row-incidence rigidity

This file proves the integer incidence-rigidity facts behind the incidence-rigidity step
(Phase J in the outline of `Grassmann.BilinearForms.MainTheorem`). Let `M` be the incidence
matrix with rows indexed by `s ∈ F₂ᵖ`, columns by nonzero `u`, and entry `1` when `⟨s, u⟩ = 1`.
Then `MᵀM = 2^(p-2)(I + J)` (`sum_rowIncidenceIndicator_mul`). Consequently an integer vector `x`
whose incidence readouts `(Mx)_s` all lie in `{-1, 0, 1}` is `0`, `±e_u` or `e_u - e_v`
(`incidence_integer_pattern`). Robust versions bound the probability that a random integer
profile fails this classification by its mean squared readout error, and deduce that at most
one ruling can have large unit activity
(`atMostOne_unitRulingActivity_gt_of_incidenceReadoutError`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- The indicator `[⟨s, u⟩ = 1]` as a real number: the `(s, u)` entry of the row-incidence
matrix. -/
def rowIncidenceIndicator {p : ℕ} (s u : Fin p → F2) : ℝ :=
  if dotProduct s u = 1 then 1 else 0

theorem rowIncidenceIndicator_eq_one_sub_character_div_two {p : ℕ}
    (s u : Fin p → F2) :
    rowIncidenceIndicator s u = (1 - f2Sign (dotProduct s u)) / 2 := by
  rcases f2_eq_zero_or_one (dotProduct s u) with hzero | hone
  · simp [rowIncidenceIndicator, hzero]
  · simp [rowIncidenceIndicator, hone, f2Sign_one]

theorem avg_rowIncidenceIndicator {p : ℕ} (u : NonzeroVector p) :
    Probability.avg (fun s : Fin p → F2 => rowIncidenceIndicator s u.1) = 1 / 2 := by
  rw [show (fun s : Fin p → F2 => rowIncidenceIndicator s u.1) =
      fun s => (1 / 2 : ℝ) * (1 - f2Sign (dotProduct u.1 s)) by
    funext s
    rw [dotProduct_comm, rowIncidenceIndicator_eq_one_sub_character_div_two]
    ring]
  rw [Probability.avg_mul_left, Probability.avg_sub, Probability.avg_const,
    avg_f2Sign_dotProduct_eq_zero u.1 u.2]
  ring

/-- Normalized form of `MᵀM = 2^(p-2)(I+J)`: the average over `s` of the product of the
incidence indicators of `u` and `v` is `1/2` if `u = v` and `1/4` otherwise. -/
theorem avg_rowIncidenceIndicator_mul {p : ℕ} (u v : NonzeroVector p) :
    Probability.avg (fun s : Fin p → F2 =>
      rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) =
      if u = v then 1 / 2 else 1 / 4 := by
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl]
    rw [show (fun s : Fin p → F2 =>
        rowIncidenceIndicator s u.1 * rowIncidenceIndicator s u.1) =
      fun s => rowIncidenceIndicator s u.1 by
        funext s
        unfold rowIncidenceIndicator
        split <;> norm_num]
    exact avg_rowIncidenceIndicator u
  · rw [ite_eq_right huv]
    have hval : u.1 ≠ v.1 := by
      intro h
      exact huv (Subtype.ext h)
    have hadd : u.1 + v.1 ≠ 0 := by
      intro hzero
      apply hval
      funext i
      exact (f2_add_eq_zero_iff_eq (u.1 i) (v.1 i)).mp (congrFun hzero i)
    rw [show (fun s : Fin p → F2 =>
        rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) =
      fun s => (1 / 4 : ℝ) *
        (1 - f2Sign (dotProduct u.1 s) - f2Sign (dotProduct v.1 s) +
          f2Sign (dotProduct (u.1 + v.1) s)) by
        funext s
        rw [rowIncidenceIndicator_eq_one_sub_character_div_two,
          rowIncidenceIndicator_eq_one_sub_character_div_two]
        rw [dotProduct_comm s u.1, dotProduct_comm s v.1]
        rw [show dotProduct (u.1 + v.1) s =
          dotProduct u.1 s + dotProduct v.1 s by
            simp [dotProduct, add_mul, Finset.sum_add_distrib]]
        rw [f2Sign_add]
        ring]
    rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_sub, Probability.avg_sub, Probability.avg_const,
      avg_f2Sign_dotProduct_eq_zero (u.1 + v.1) hadd,
      avg_f2Sign_dotProduct_eq_zero u.1 u.2,
      avg_f2Sign_dotProduct_eq_zero v.1 v.2]
    ring

/-- Entrywise form of `MᵀM = 2^(p-2)(I+J)` for `p ≥ 2`, where `M` is the row-incidence matrix
with columns indexed by nonzero row directions. -/
theorem sum_rowIncidenceIndicator_mul {p : ℕ} (hp : 2 ≤ p)
    (u v : NonzeroVector p) :
    (∑ s : Fin p → F2,
      rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) =
      (2 : ℝ) ^ (p - 2) * if u = v then 2 else 1 := by
  have hcardNat : Fintype.card (Fin p → F2) = 2 ^ p := by
    have hF2 : Fintype.card F2 = 2 := by decide
    calc
      Fintype.card (Fin p → F2) = ∏ _ : Fin p, Fintype.card F2 := Fintype.card_pi
      _ = 2 ^ p := by simp [hF2]
  have hcard : (Fintype.card (Fin p → F2) : ℝ) = (2 : ℝ) ^ p := by
    norm_num [hcardNat]
  have hcardNe : (2 : ℝ) ^ p ≠ 0 := by positivity
  have havg := avg_rowIncidenceIndicator_mul u v
  unfold Probability.avg at havg
  rw [hcard] at havg
  have hsum :
      (∑ s : Fin p → F2,
        rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) =
        (if u = v then 1 / 2 else 1 / 4) * (2 : ℝ) ^ p :=
    (div_eq_iff hcardNe).mp havg
  have hpSplit : p = (p - 2) + 2 := by omega
  have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * 4 := by
    rw [hpSplit, pow_add]
    norm_num
  by_cases huv : u = v
  · rw [ite_eq_left huv] at hsum ⊢
    calc
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ p := hsum
      _ = (2 : ℝ) ^ (p - 2) * 2 := by rw [hpow]; ring
  · rw [ite_eq_right huv] at hsum ⊢
    calc
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ p := hsum
      _ = (2 : ℝ) ^ (p - 2) * 1 := by rw [hpow]; ring

/-- The incidence readout `(Mx)_s = ∑_{u : ⟨s, u⟩ = 1} x u` of a coefficient vector `x` indexed by
nonzero row directions. -/
def rowIncidenceAction {p : ℕ} (x : NonzeroVector p → ℝ)
    (s : Fin p → F2) : ℝ :=
  ∑ u : NonzeroVector p, rowIncidenceIndicator s u.1 * x u

/-- Quadratic-form version of the normalized incidence Gram identity. -/
theorem avg_sq_rowIncidenceAction {p : ℕ} (x : NonzeroVector p → ℝ) :
    Probability.avg (fun s : Fin p → F2 => rowIncidenceAction x s ^ 2) =
      ∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
        (if u = v then 1 / 2 else 1 / 4) * x u * x v := by
  rw [show (fun s : Fin p → F2 => rowIncidenceAction x s ^ 2) =
      fun s => ∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
        (rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) * x u * x v by
    funext s
    unfold rowIncidenceAction
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    Probability.avg (fun s : Fin p → F2 =>
        (rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) * x u * x v) =
      (x u * x v) * Probability.avg (fun s : Fin p → F2 =>
        rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) := by
        rw [show (fun s : Fin p → F2 =>
            (rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) * x u * x v) =
          fun s => (x u * x v) *
            (rowIncidenceIndicator s u.1 * rowIncidenceIndicator s v.1) by
              funext s
              ring]
        rw [Probability.avg_mul_left]
    _ = (x u * x v) * (if u = v then 1 / 2 else 1 / 4) := by
      rw [avg_rowIncidenceIndicator_mul]
    _ = (if u = v then 1 / 2 else 1 / 4) * x u * x v := by ring

/-- Closed quadratic form associated with the incidence Gram matrix. -/
theorem incidenceGram_quadraticForm {p : ℕ} (x : NonzeroVector p → ℝ) :
    (∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
      (if u = v then 1 / 2 else 1 / 4) * x u * x v) =
      (1 / 4) * ((∑ u : NonzeroVector p, x u ^ 2) +
        (∑ u : NonzeroVector p, x u) ^ 2) := by
  have hall : (∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
      (1 / 4) * x u * x v) = (1 / 4) * (∑ u : NonzeroVector p, x u) ^ 2 := by
    calc
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector p, (1 / 4) * x u * x v) =
          ∑ u : NonzeroVector p, ((1 / 4) * x u) *
            (∑ v : NonzeroVector p, x v) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mul_sum]
      _ = (∑ u : NonzeroVector p, (1 / 4) * x u) *
          (∑ v : NonzeroVector p, x v) := by
        rw [Finset.sum_mul]
      _ = (1 / 4) * (∑ u : NonzeroVector p, x u) ^ 2 := by
        rw [← Finset.mul_sum]
        ring
  have hdiag : (∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
      if u = v then (1 / 4) * x u * x v else 0) =
      (1 / 4) * ∑ u : NonzeroVector p, x u ^ 2 := by
    calc
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
          if u = v then (1 / 4) * x u * x v else 0) =
        ∑ u : NonzeroVector p, (1 / 4) * x u * x u := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.sum_eq_single u]
          · simp
          · intro v hv hne
            rw [ite_eq_right hne.symm]
          · intro huMissing
            exact False.elim (huMissing (Finset.mem_univ u))
      _ = (1 / 4) * ∑ u : NonzeroVector p, x u ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        ring
  calc
    (∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
        (if u = v then 1 / 2 else 1 / 4) * x u * x v) =
      (∑ u : NonzeroVector p, ∑ v : NonzeroVector p, (1 / 4) * x u * x v) +
        ∑ u : NonzeroVector p, ∑ v : NonzeroVector p,
          if u = v then (1 / 4) * x u * x v else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases huv : u = v
      · subst v
        simp
        ring
      · simp [huv]
    _ = (1 / 4) * ((∑ u : NonzeroVector p, x u ^ 2) +
        (∑ u : NonzeroVector p, x u) ^ 2) := by
      rw [hall, hdiag]
      ring

/-- Energy identity: `E_s[(Mx)_s²] = (‖x‖² + (∑_u x u)²) / 4`. -/
theorem avg_sq_rowIncidenceAction_eq {p : ℕ} (x : NonzeroVector p → ℝ) :
    Probability.avg (fun s : Fin p → F2 => rowIncidenceAction x s ^ 2) =
      (1 / 4) * ((∑ u : NonzeroVector p, x u ^ 2) +
        (∑ u : NonzeroVector p, x u) ^ 2) := by
  rw [avg_sq_rowIncidenceAction, incidenceGram_quadraticForm]

/-- The incidence value at the zero row is zero. -/
theorem rowIncidenceAction_zero {p : ℕ} (x : NonzeroVector p → ℝ) :
    rowIncidenceAction x 0 = 0 := by
  unfold rowIncidenceAction rowIncidenceIndicator
  simp

/-- If every incidence readout of an integer vector `x` lies in `{-1, 0, 1}`, then
`∑ x u² + (∑ x u)² ≤ 3`. -/
theorem incidence_integer_energy_le_three {p : ℕ} (x : NonzeroVector p → ℤ)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1) :
    (∑ u : NonzeroVector p, x u ^ 2) + (∑ u : NonzeroVector p, x u) ^ 2 ≤ 3 := by
  let energy : (Fin p → F2) → ℝ := fun s =>
    rowIncidenceAction (fun u => (x u : ℝ)) s ^ 2
  have henergyLe : ∀ s, energy s ≤ 1 := by
    intro s
    rcases hvalues s with hneg | hzero | hone
    · simp [energy, hneg]
    · simp [energy, hzero]
    · simp [energy, hone]
  have henergyZero : energy 0 = 0 := by
    simp [energy, rowIncidenceAction_zero]
  have hsumLt : (∑ s : Fin p → F2, energy s) < ∑ _s : Fin p → F2, (1 : ℝ) := by
    apply Finset.sum_lt_sum (fun s hs => henergyLe s)
    exact ⟨0, Finset.mem_univ 0, by rw [henergyZero]; norm_num⟩
  have hcard : (0 : ℝ) < Fintype.card (Fin p → F2) := by positivity
  have havgLt : Probability.avg energy < 1 := by
    unfold Probability.avg
    apply (div_lt_iff₀ hcard).2
    simpa [Finset.sum_const, nsmul_eq_mul] using hsumLt
  have hreal : (∑ u : NonzeroVector p, (x u : ℝ) ^ 2) +
      (∑ u : NonzeroVector p, (x u : ℝ)) ^ 2 < 4 := by
    rw [show energy = fun s : Fin p → F2 =>
        rowIncidenceAction (fun u => (x u : ℝ)) s ^ 2 by rfl,
      avg_sq_rowIncidenceAction_eq] at havgLt
    nlinarith
  have hcast : (((∑ u : NonzeroVector p, x u ^ 2) +
      (∑ u : NonzeroVector p, x u) ^ 2 : ℤ) : ℝ) =
      (∑ u : NonzeroVector p, (x u : ℝ) ^ 2) +
        (∑ u : NonzeroVector p, (x u : ℝ)) ^ 2 := by
    push_cast
    rfl
  rw [← hcast] at hreal
  have hint : (∑ u : NonzeroVector p, x u ^ 2) +
      (∑ u : NonzeroVector p, x u) ^ 2 < 4 := by
    exact_mod_cast hreal
  omega

/-- Every coefficient in an admissible integral incidence pattern is `-1`, `0`, or `1`. -/
theorem incidence_integer_coordinate_cases {p : ℕ} (x : NonzeroVector p → ℤ)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1) :
    ∀ u, x u = -1 ∨ x u = 0 ∨ x u = 1 := by
  have henergy := incidence_integer_energy_le_three x hvalues
  intro u
  have hsquareSum : x u ^ 2 ≤ ∑ v : NonzeroVector p, x v ^ 2 := by
    exact Finset.single_le_sum (fun v hv => sq_nonneg (x v)) (Finset.mem_univ u)
  have hsumSquareNonneg : 0 ≤ (∑ v : NonzeroVector p, x v) ^ 2 := sq_nonneg _
  have hsquare : x u ^ 2 ≤ 3 := by omega
  have hlower : -2 < x u := by nlinarith
  have hupper : x u < 2 := by nlinarith
  omega

/-- An admissible integral incidence pattern has at most two nonzero coefficients. -/
theorem incidence_integer_support_card_le_two {p : ℕ} (x : NonzeroVector p → ℤ)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1) :
    ((Finset.univ.filter fun u : NonzeroVector p => x u ≠ 0).card ≤ 2) := by
  let S := Finset.univ.filter fun u : NonzeroVector p => x u ≠ 0
  have hcases := incidence_integer_coordinate_cases x hvalues
  have hsquare : (∑ u : NonzeroVector p, x u ^ 2) = (S.card : ℤ) := by
    calc
      (∑ u : NonzeroVector p, x u ^ 2) =
          ∑ u : NonzeroVector p, if x u ≠ 0 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        rcases hcases u with hneg | hzero | hone
        · simp [hneg]
        · simp [hzero]
        · simp [hone]
      _ = (S.card : ℤ) := by
        simpa [S] using
          (Finset.sum_boole (R := ℤ) (fun u : NonzeroVector p => x u ≠ 0) Finset.univ)
  have henergy := incidence_integer_energy_le_three x hvalues
  have hsumSquareNonneg : 0 ≤ (∑ u : NonzeroVector p, x u) ^ 2 := sq_nonneg _
  have hcardLe : S.card ≤ 3 := by
    rw [hsquare] at henergy
    exact_mod_cast (show (S.card : ℤ) ≤ 3 by omega)
  by_contra hnot
  change ¬S.card ≤ 2 at hnot
  have hcard : S.card = 3 := by omega
  have hsumZero : (∑ u : NonzeroVector p, x u) = 0 := by
    rw [hsquare, hcard] at henergy
    have hsumsq : (∑ u : NonzeroVector p, x u) ^ 2 = 0 := by
      apply le_antisymm
      · omega
      · exact sq_nonneg _
    exact sq_eq_zero_iff.mp hsumsq
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  have haS : a ∈ S := by rw [hS]; simp
  have hbS : b ∈ S := by rw [hS]; simp
  have hcS : c ∈ S := by rw [hS]; simp
  have hxa : x a = -1 ∨ x a = 1 := by
    have hne : x a ≠ 0 := (Finset.mem_filter.mp haS).2
    rcases hcases a with hneg | hzero | hone
    · exact Or.inl hneg
    · exact False.elim (hne hzero)
    · exact Or.inr hone
  have hxb : x b = -1 ∨ x b = 1 := by
    have hne : x b ≠ 0 := (Finset.mem_filter.mp hbS).2
    rcases hcases b with hneg | hzero | hone
    · exact Or.inl hneg
    · exact False.elim (hne hzero)
    · exact Or.inr hone
  have hxc : x c = -1 ∨ x c = 1 := by
    have hne : x c ≠ 0 := (Finset.mem_filter.mp hcS).2
    rcases hcases c with hneg | hzero | hone
    · exact Or.inl hneg
    · exact False.elim (hne hzero)
    · exact Or.inr hone
  have hsumSupport : (∑ u : NonzeroVector p, x u) = ∑ u ∈ S, x u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro u hu hnotS
    have hxzero : x u = 0 := by
      by_contra hne
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
    simp [hxzero]
  rw [hS] at hsumSupport
  simp [hab, hac, hbc] at hsumSupport
  rw [hsumZero] at hsumSupport
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;>
    rcases hxc with hxc | hxc <;> norm_num [hxa, hxb, hxc] at hsumSupport

/-- If two coefficients of an admissible incidence pattern are nonzero, they are opposite. -/
theorem incidence_integer_two_nonzero_opposite {p : ℕ} (x : NonzeroVector p → ℤ)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1)
    (u v : NonzeroVector p) (huv : u ≠ v) (hu : x u ≠ 0) (hv : x v ≠ 0) :
    (x u = 1 ∧ x v = -1) ∨ (x u = -1 ∧ x v = 1) := by
  let S := Finset.univ.filter fun w : NonzeroVector p => x w ≠ 0
  have hcard := incidence_integer_support_card_le_two x hvalues
  change S.card ≤ 2 at hcard
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hpairSubset : ({u, v} : Finset (NonzeroVector p)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact huS
    · exact hvS
  have hpairCard : ({u, v} : Finset (NonzeroVector p)).card = 2 := by
    simp [huv]
  have hpairEq : ({u, v} : Finset (NonzeroVector p)) = S := by
    apply Finset.eq_of_subset_of_card_le hpairSubset
    rw [hpairCard]
    exact hcard
  have hsumSupport : (∑ w : NonzeroVector p, x w) = ∑ w ∈ S, x w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro w hw hnotS
    have hxzero : x w = 0 := by
      by_contra hne
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩)
    simp [hxzero]
  have hsum : (∑ w : NonzeroVector p, x w) = x u + x v := by
    rw [← hpairEq] at hsumSupport
    simpa [huv] using hsumSupport
  have hcases := incidence_integer_coordinate_cases x hvalues
  have hxu : x u = -1 ∨ x u = 1 := by
    rcases hcases u with hneg | hzero | hone
    · exact Or.inl hneg
    · exact False.elim (hu hzero)
    · exact Or.inr hone
  have hxv : x v = -1 ∨ x v = 1 := by
    rcases hcases v with hneg | hzero | hone
    · exact Or.inl hneg
    · exact False.elim (hv hzero)
    · exact Or.inr hone
  have henergy := incidence_integer_energy_le_three x hvalues
  have hsquareNonneg : 0 ≤ ∑ w : NonzeroVector p, x w ^ 2 := by positivity
  rcases hxu with hxu | hxu <;> rcases hxv with hxv | hxv
  · rw [hsum, hxu, hxv] at henergy
    norm_num at henergy
    omega
  · exact Or.inr ⟨hxu, hxv⟩
  · exact Or.inl ⟨hxu, hxv⟩
  · rw [hsum, hxu, hxv] at henergy
    norm_num at henergy
    omega

/-- Integer incidence-pattern lemma (Phase J): if every incidence readout of an integer vector
`x` lies in `{-1, 0, 1}`, then `x` is `0`, `±e_u`, or `e_u - e_v` with `u ≠ v`. -/
theorem incidence_integer_pattern {p : ℕ} (x : NonzeroVector p → ℤ)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1) :
    (∀ u, x u = 0) ∨
      (∃ u, (x u = 1 ∨ x u = -1) ∧ ∀ v, v ≠ u → x v = 0) ∨
      (∃ u v, u ≠ v ∧ x u = 1 ∧ x v = -1 ∧
        ∀ w, w ≠ u → w ≠ v → x w = 0) := by
  let S := Finset.univ.filter fun u : NonzeroVector p => x u ≠ 0
  have hcard := incidence_integer_support_card_le_two x hvalues
  change S.card ≤ 2 at hcard
  have hcardCases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcardCases with hzero | hone | htwo
  · left
    have hS : S = ∅ := Finset.card_eq_zero.mp hzero
    intro u
    by_contra hu
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    rw [hS] at huS
    simp at huS
  · right
    left
    obtain ⟨u, hS⟩ := Finset.card_eq_one.mp hone
    have huS : u ∈ S := by rw [hS]; simp
    have hu : x u ≠ 0 := (Finset.mem_filter.mp huS).2
    have hcases := incidence_integer_coordinate_cases x hvalues u
    have huSign : x u = 1 ∨ x u = -1 := by
      rcases hcases with hneg | hzero | hpos
      · exact Or.inr hneg
      · exact False.elim (hu hzero)
      · exact Or.inl hpos
    refine ⟨u, huSign, ?_⟩
    intro v hvu
    by_contra hv
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hS] at hvS
    have : v = u := by simpa using hvS
    exact hvu this
  · right
    right
    obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp htwo
    have huS : u ∈ S := by rw [hS]; simp
    have hvS : v ∈ S := by rw [hS]; simp
    have hu : x u ≠ 0 := (Finset.mem_filter.mp huS).2
    have hv : x v ≠ 0 := (Finset.mem_filter.mp hvS).2
    have hopposite := incidence_integer_two_nonzero_opposite x hvalues u v huv hu hv
    have houtside : ∀ w, w ≠ u → w ≠ v → x w = 0 := by
      intro w hwu hwv
      by_contra hw
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      rw [hS] at hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with hwu' | hwv'
      · exact hwu hwu'
      · exact hwv hwv'
    rcases hopposite with huvSigns | huvSigns
    · exact ⟨u, v, huv, huvSigns.1, huvSigns.2, houtside⟩
    · exact ⟨v, u, huv.symm, huvSigns.2, huvSigns.1,
        fun w hwv hwu => houtside w hwu hwv⟩

/-- Exact one-active-ruling theorem. A nonnegative integral activity profile whose incidence
readouts lie in `{-1, 0, 1}` is either zero or a single positive unit vector. -/
theorem incidence_nonnegative_integer_one_active {p : ℕ}
    (x : NonzeroVector p → ℤ) (hnonnegative : ∀ u, 0 ≤ x u)
    (hvalues : ∀ s : Fin p → F2,
      rowIncidenceAction (fun u => (x u : ℝ)) s = -1 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 0 ∨
      rowIncidenceAction (fun u => (x u : ℝ)) s = 1) :
    (∀ u, x u = 0) ∨
      ∃ u, x u = 1 ∧ ∀ v, v ≠ u → x v = 0 := by
  rcases incidence_integer_pattern x hvalues with hzero | hsingle | hpair
  · exact Or.inl hzero
  · right
    obtain ⟨u, huSign, houtside⟩ := hsingle
    have hu : x u = 1 := by
      rcases huSign with hu | hu
      · exact hu
      · have huNonnegative := hnonnegative u
        omega
    exact ⟨u, hu, houtside⟩
  · obtain ⟨u, v, huv, hu, hv, houtside⟩ := hpair
    have hvNonnegative := hnonnegative v
    omega

/-- The integer vectors allowed by incidence rigidity: `0`, `±e_u`, or `e_u - e_v` with
`u ≠ v`. -/
def IsIncidencePattern {p : ℕ} (x : NonzeroVector p → ℤ) : Prop :=
  (∀ u, x u = 0) ∨
    (∃ u, (x u = 1 ∨ x u = -1) ∧ ∀ v, v ≠ u → x v = 0) ∨
    (∃ u v, u ≠ v ∧ x u = 1 ∧ x v = -1 ∧
      ∀ w, w ≠ u → w ≠ v → x w = 0)

/-- The indicator, as a real number, that `x` is not an incidence pattern (`IsIncidencePattern`). -/
noncomputable def incidencePatternFailureIndicator {p : ℕ}
    (x : NonzeroVector p → ℤ) : ℝ := by
  classical
  exact if IsIncidencePattern x then 0 else 1

/-- Indicator that an integral coefficient is not one of the three values allowed in an
exact incidence pattern. -/
noncomputable def nontritIndicator (n : ℤ) : ℝ := by
  exact if n = -1 ∨ n = 0 ∨ n = 1 then 0 else 1

/-- Every coordinate of an incidence pattern lies in `{-1, 0, 1}`. -/
theorem isIncidencePattern_coordinate_trit {p : ℕ}
    {x : NonzeroVector p → ℤ} (hpattern : IsIncidencePattern x)
    (u : NonzeroVector p) :
    x u = -1 ∨ x u = 0 ∨ x u = 1 := by
  rcases hpattern with hzero | hsingle | hpair
  · exact Or.inr (Or.inl (hzero u))
  · obtain ⟨r, hr, houtside⟩ := hsingle
    by_cases hur : u = r
    · subst u
      rcases hr with hr | hr
      · exact Or.inr (Or.inr hr)
      · exact Or.inl hr
    · exact Or.inr (Or.inl (houtside u hur))
  · obtain ⟨r, r', _, hr, hr', houtside⟩ := hpair
    by_cases hur : u = r
    · subst u
      exact Or.inr (Or.inr hr)
    · by_cases hur' : u = r'
      · subst u
        exact Or.inl hr'
      · exact Or.inr (Or.inl (houtside u hur hur'))

/-- A coordinate of `x` can lie outside `{-1, 0, 1}` only when `x` is not an incidence
pattern. -/
theorem nontritIndicator_le_incidencePatternFailureIndicator {p : ℕ}
    (x : NonzeroVector p → ℤ) (u : NonzeroVector p) :
    nontritIndicator (x u) ≤ incidencePatternFailureIndicator x := by
  classical
  by_cases hpattern : IsIncidencePattern x
  · have htrit := isIncidencePattern_coordinate_trit hpattern u
    simp [nontritIndicator, incidencePatternFailureIndicator, hpattern, htrit]
  · simp [nontritIndicator, incidencePatternFailureIndicator, hpattern]
    split <;> norm_num

/-- Stable incidence-pattern estimate. For a random integer vector `x ω` and a random target
readout with values in `{-1, 0, 1}`, the probability that `x ω` is not an incidence pattern is
at most the mean squared error between its incidence readouts and the target: a failure costs
at least one unit of squared error. -/
theorem avg_not_isIncidencePattern_le_avg_sq_incidence_error
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : ℕ}
    (x : Ω → NonzeroVector p → ℤ) (target : Ω → (Fin p → F2) → ℤ)
    (htarget : ∀ ω s, target ω s = -1 ∨ target ω s = 0 ∨ target ω s = 1) :
    Probability.avg (fun ω => incidencePatternFailureIndicator (x ω)) ≤
      Probability.avg (fun ω => ∑ s : Fin p → F2,
        (rowIncidenceAction (fun u => (x ω u : ℝ)) s - (target ω s : ℝ)) ^ 2) := by
  classical
  apply Probability.avg_le_avg
  intro ω
  by_cases hpattern : IsIncidencePattern (x ω)
  · simp [incidencePatternFailureIndicator, hpattern]
    positivity
  · simp [incidencePatternFailureIndicator, hpattern]
    have hnotValues : ¬∀ s : Fin p → F2,
        rowIncidenceAction (fun u => (x ω u : ℝ)) s = -1 ∨
        rowIncidenceAction (fun u => (x ω u : ℝ)) s = 0 ∨
        rowIncidenceAction (fun u => (x ω u : ℝ)) s = 1 := by
      intro hvalues
      exact hpattern (incidence_integer_pattern (x ω) hvalues)
    push Not at hnotValues
    obtain ⟨s, hs⟩ := hnotValues
    let value : ℤ := ∑ u : NonzeroVector p,
      if dotProduct s u.1 = 1 then x ω u else 0
    have haction : rowIncidenceAction (fun u => (x ω u : ℝ)) s = (value : ℝ) := by
      unfold rowIncidenceAction rowIncidenceIndicator
      simp only [value, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro u hu
      split
      · simp_all
      · simp_all
    have hne : value ≠ target ω s := by
      intro heq
      rcases htarget ω s with hneg | hzero | hone
      · apply hs.1
        rw [haction, heq, hneg]
        norm_num
      · apply hs.2.1
        rw [haction, heq, hzero]
        norm_num
      · apply hs.2.2
        rw [haction, heq, hone]
        norm_num
    have hunitInt : (1 : ℤ) ≤ (value - target ω s) ^ 2 := by
      have hdiff : value - target ω s ≠ 0 := sub_ne_zero.mpr hne
      nlinarith [sq_pos_of_ne_zero hdiff]
    have hunit : (1 : ℝ) ≤
        (rowIncidenceAction (fun u => (x ω u : ℝ)) s - (target ω s : ℝ)) ^ 2 := by
      rw [haction]
      exact_mod_cast hunitInt
    exact le_trans hunit
      (Finset.single_le_sum
        (fun t ht => sq_nonneg
          (rowIncidenceAction (fun u => (x ω u : ℝ)) t - (target ω t : ℝ)))
        (Finset.mem_univ s))

/-- For distinct row directions `u ≠ u'`, the readouts `rowReadout u T` and `rowReadout u' T` of
a uniform matrix are independent, so the probability that `f` and `g` take the same nonzero sign
at them is the sum of the positive-positive and negative-negative products. -/
theorem avg_sameSignCollision_distinct_rowReadouts {p q : ℕ}
    (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1)
    (f g : (Fin q → F2) → ℤ) :
    Probability.avg (fun T : MatrixSpace p q =>
      if (f (rowReadout u.1 T) = 1 ∧ g (rowReadout u'.1 T) = 1) ∨
          (f (rowReadout u.1 T) = -1 ∧ g (rowReadout u'.1 T) = -1)
        then (1 : ℝ) else 0) =
      Probability.avg (fun z => if f z = 1 then (1 : ℝ) else 0) *
          Probability.avg (fun z => if g z = 1 then (1 : ℝ) else 0) +
        Probability.avg (fun z => if f z = -1 then (1 : ℝ) else 0) *
          Probability.avg (fun z => if g z = -1 then (1 : ℝ) else 0) := by
  have hsplit : (fun T : MatrixSpace p q =>
      if (f (rowReadout u.1 T) = 1 ∧ g (rowReadout u'.1 T) = 1) ∨
          (f (rowReadout u.1 T) = -1 ∧ g (rowReadout u'.1 T) = -1)
        then (1 : ℝ) else 0) =
      fun T =>
        (if f (rowReadout u.1 T) = 1 then (1 : ℝ) else 0) *
            (if g (rowReadout u'.1 T) = 1 then (1 : ℝ) else 0) +
          (if f (rowReadout u.1 T) = -1 then (1 : ℝ) else 0) *
            (if g (rowReadout u'.1 T) = -1 then (1 : ℝ) else 0) := by
    funext T
    by_cases hfpos : f (rowReadout u.1 T) = 1 <;>
      by_cases hfneg : f (rowReadout u.1 T) = -1 <;>
      by_cases hgpos : g (rowReadout u'.1 T) = 1 <;>
      by_cases hgneg : g (rowReadout u'.1 T) = -1 <;> simp_all
  rw [hsplit, Probability.avg_add]
  rw [avg_mul_comp_distinct_rowReadouts u u' hne
      (fun z => if f z = 1 then (1 : ℝ) else 0)
      (fun z => if g z = 1 then (1 : ℝ) else 0)]
  rw [avg_mul_comp_distinct_rowReadouts u u' hne
      (fun z => if f z = -1 then (1 : ℝ) else 0)
      (fun z => if g z = -1 then (1 : ℝ) else 0)]

/-- The unit activity of an integer function: the probability that it takes the value `1` or
`-1`. -/
def unitRulingActivity {q : ℕ} (f : (Fin q → F2) → ℤ) : ℝ :=
  Probability.avg (fun z => if f z = 1 ∨ f z = -1 then (1 : ℝ) else 0)

/-- Pair-activity bound (Phase J). For a family of integer ruling derivatives that are
antisymmetric under translation by `t`, and distinct rulings `u ≠ u'`, half the product of the
two unit activities is at most the probability that the profile `r ↦ family r (rowReadout r T)`
of a uniform matrix `T` is not an incidence pattern. -/
theorem half_mul_unitRulingActivity_mul_le_avg_incidencePatternFailure
    {p q : ℕ} (family : NonzeroVector p → (Fin q → F2) → ℤ) (t : Fin q → F2)
    (hantisymmetric : ∀ r z, family r (z + t) = -family r z)
    (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1) :
    (1 / 2 : ℝ) * unitRulingActivity (family u) * unitRulingActivity (family u') ≤
      Probability.avg (fun T : MatrixSpace p q =>
        incidencePatternFailureIndicator
          (fun r => family r (rowReadout r.1 T))) := by
  classical
  let profile : MatrixSpace p q → NonzeroVector p → ℤ :=
    fun T r => family r (rowReadout r.1 T)
  let collision : MatrixSpace p q → ℝ := fun T =>
    if (profile T u = 1 ∧ profile T u' = 1) ∨
        (profile T u = -1 ∧ profile T u' = -1)
      then 1 else 0
  have hcollisionPointwise : ∀ T,
      collision T ≤ incidencePatternFailureIndicator (profile T) := by
    intro T
    by_cases hcollision :
        (profile T u = 1 ∧ profile T u' = 1) ∨
          (profile T u = -1 ∧ profile T u' = -1)
    · have hnotPattern : ¬IsIncidencePattern (profile T) := by
        intro hpattern
        rcases hpattern with hzero | hsingle | hpair
        · rcases hcollision with hpos | hneg
          · have := hzero u
            omega
          · have := hzero u
            omega
        · obtain ⟨r, hrSign, houtside⟩ := hsingle
          have huNonzero : profile T u ≠ 0 := by
            rcases hcollision with hpos | hneg <;> omega
          have hu'Nonzero : profile T u' ≠ 0 := by
            rcases hcollision with hpos | hneg <;> omega
          have hur : u = r := by
            by_contra hur
            exact huNonzero (houtside u hur)
          have hu'r : u' = r := by
            by_contra hu'r
            exact hu'Nonzero (houtside u' hu'r)
          exact hne (by rw [hur, hu'r])
        · obtain ⟨r, r', hrr', hr, hr', houtside⟩ := hpair
          have huNonzero : profile T u ≠ 0 := by
            rcases hcollision with hpos | hneg <;> omega
          have hu'Nonzero : profile T u' ≠ 0 := by
            rcases hcollision with hpos | hneg <;> omega
          have huMem : u = r ∨ u = r' := by
            by_contra huNotMem
            push Not at huNotMem
            exact huNonzero (houtside u huNotMem.1 huNotMem.2)
          have hu'Mem : u' = r ∨ u' = r' := by
            by_contra hu'NotMem
            push Not at hu'NotMem
            exact hu'Nonzero (houtside u' hu'NotMem.1 hu'NotMem.2)
          rcases huMem with rfl | rfl <;> rcases hu'Mem with rfl | rfl <;>
            simp_all
      simp [collision, hcollision, incidencePatternFailureIndicator, hnotPattern]
    · simp [collision, hcollision, incidencePatternFailureIndicator]
      split <;> norm_num
  have hcollisionLe : Probability.avg collision ≤
      Probability.avg (fun T : MatrixSpace p q => incidencePatternFailureIndicator (profile T)) :=
    Probability.avg_le_avg hcollisionPointwise
  have hbalance : ∀ r : NonzeroVector p,
      Probability.avg (fun z => if family r z = 1 then (1 : ℝ) else 0) =
        Probability.avg (fun z => if family r z = -1 then (1 : ℝ) else 0) := by
    intro r
    have htranslate :
        Probability.avg (fun z => if family r (z + t) = 1 then (1 : ℝ) else 0) =
          Probability.avg (fun z => if family r z = 1 then (1 : ℝ) else 0) := by
      exact Probability.avg_equiv (Equiv.vaddConst t)
        (fun z => if family r z = 1 then (1 : ℝ) else 0)
    have hshift : (fun z => if family r (z + t) = 1 then (1 : ℝ) else 0) =
        fun z => if family r z = -1 then (1 : ℝ) else 0 := by
      funext z
      rw [hantisymmetric]
      by_cases hz : family r z = -1
      · simp [hz]
      · simp [hz]
        omega
    rw [hshift] at htranslate
    exact htranslate.symm
  have hactivity : ∀ r : NonzeroVector p,
      unitRulingActivity (family r) =
        2 * Probability.avg (fun z => if family r z = 1 then (1 : ℝ) else 0) := by
    intro r
    have hsplit : (fun z => if family r z = 1 ∨ family r z = -1 then (1 : ℝ) else 0) =
        fun z => (if family r z = 1 then (1 : ℝ) else 0) +
          if family r z = -1 then (1 : ℝ) else 0 := by
      funext z
      by_cases hpos : family r z = 1 <;>
        by_cases hneg : family r z = -1 <;> simp_all
    unfold unitRulingActivity
    rw [hsplit, Probability.avg_add, ← hbalance r]
    ring
  have hcollisionEq := avg_sameSignCollision_distinct_rowReadouts
    u u' hne (family u) (family u')
  change Probability.avg collision = _ at hcollisionEq
  calc
    (1 / 2 : ℝ) * unitRulingActivity (family u) * unitRulingActivity (family u') =
        Probability.avg collision := by
      rw [hactivity u, hactivity u', hcollisionEq, hbalance u, hbalance u']
      ring
    _ ≤ Probability.avg (fun T : MatrixSpace p q =>
        incidencePatternFailureIndicator (profile T)) := hcollisionLe

/-- The mean squared error, over uniform matrices `T`, between the incidence readouts of the
profile `r ↦ family r (rowReadout r T)` and a target readout `target T`. -/
def incidenceReadoutError {p q : ℕ}
    (family : NonzeroVector p → (Fin q → F2) → ℤ)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ) : ℝ :=
  Probability.avg (fun T : MatrixSpace p q => ∑ s : Fin p → F2,
    (rowIncidenceAction
      (fun r => (family r (rowReadout r.1 T) : ℝ)) s - (target T s : ℝ)) ^ 2)

/-- For every ruling, the probability that its integral model is not trit-valued is bounded
by the global mean squared incidence-readout error. -/
theorem avg_nontritIndicator_le_incidenceReadoutError
    {p q : ℕ} (family : NonzeroVector p → (Fin q → F2) → ℤ)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (u : NonzeroVector p) :
    Probability.avg (fun z => nontritIndicator (family u z)) ≤
      incidenceReadoutError family target := by
  let profile : MatrixSpace p q → NonzeroVector p → ℤ :=
    fun T r => family r (rowReadout r.1 T)
  have huniform :
      Probability.avg (fun T : MatrixSpace p q =>
        nontritIndicator (family u (rowReadout u.1 T))) =
        Probability.avg (fun z => nontritIndicator (family u z)) := by
    change Probability.avg (fun T : MatrixSpace p q =>
      nontritIndicator (family u (rowReadoutLinear u.1 T))) = _
    exact Grassmann.avg_comp_surjective_linearMap
      (rowReadoutLinear (q := q) u.1) (rowReadoutLinear_surjective (q := q) u.2)
      (fun z : Fin q → F2 => nontritIndicator (family u z))
  have hfailure := avg_not_isIncidencePattern_le_avg_sq_incidence_error
    profile target htarget
  calc
    Probability.avg (fun z => nontritIndicator (family u z)) =
        Probability.avg (fun T : MatrixSpace p q =>
          nontritIndicator (family u (rowReadout u.1 T))) := huniform.symm
    _ ≤ Probability.avg (fun T : MatrixSpace p q =>
        incidencePatternFailureIndicator (profile T)) := by
      apply Probability.avg_le_avg
      intro T
      exact nontritIndicator_le_incidencePatternFailureIndicator (profile T) u
    _ ≤ incidenceReadoutError family target := by
      change Probability.avg (fun T : MatrixSpace p q =>
        incidencePatternFailureIndicator (profile T)) ≤
          Probability.avg (fun T : MatrixSpace p q => ∑ s : Fin p → F2,
            (rowIncidenceAction
              (fun r => (profile T r : ℝ)) s - (target T s : ℝ)) ^ 2)
      exact hfailure

/-- Robust pair-activity estimate: for antisymmetric integer ruling derivatives, a target with
values in `{-1, 0, 1}`, and distinct rulings, the product of the two unit activities is at most
twice the incidence-readout error. -/
theorem unitRulingActivity_mul_le_two_mul_incidenceReadoutError
    {p q : ℕ} (family : NonzeroVector p → (Fin q → F2) → ℤ) (t : Fin q → F2)
    (hantisymmetric : ∀ r z, family r (z + t) = -family r z)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1) :
    unitRulingActivity (family u) * unitRulingActivity (family u') ≤
      2 * incidenceReadoutError family target := by
  let profile : MatrixSpace p q → NonzeroVector p → ℤ :=
    fun T r => family r (rowReadout r.1 T)
  have hpair := half_mul_unitRulingActivity_mul_le_avg_incidencePatternFailure
    family t hantisymmetric u u' hne
  have hfailure := avg_not_isIncidencePattern_le_avg_sq_incidence_error
    profile target htarget
  have hhalf : (1 / 2 : ℝ) * unitRulingActivity (family u) *
      unitRulingActivity (family u') ≤ incidenceReadoutError family target := by
    apply le_trans hpair
    change Probability.avg (fun T : MatrixSpace p q =>
        incidencePatternFailureIndicator (profile T)) ≤ incidenceReadoutError family target
    exact hfailure
  linarith

/-- At most one ruling has unit activity above a threshold `θ ≥ 0` with
`2 · incidenceReadoutError < θ²`. This is the one-significant-ruling conclusion of Phase J for a
single direction `t`. -/
theorem atMostOne_unitRulingActivity_gt_of_incidenceReadoutError
    {p q : ℕ} (family : NonzeroVector p → (Fin q → F2) → ℤ) (t : Fin q → F2)
    (hantisymmetric : ∀ r z, family r (z + t) = -family r z)
    (target : MatrixSpace p q → (Fin p → F2) → ℤ)
    (htarget : ∀ T s, target T s = -1 ∨ target T s = 0 ∨ target T s = 1)
    (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (hsmall : 2 * incidenceReadoutError family target < threshold ^ 2) :
    ∀ u u' : NonzeroVector p,
      threshold < unitRulingActivity (family u) →
      threshold < unitRulingActivity (family u') → u = u' := by
  intro u u' hu hu'
  by_contra hne
  have hneValues : u.1 ≠ u'.1 := by
    intro heq
    exact hne (Subtype.ext heq)
  have hproduct := unitRulingActivity_mul_le_two_mul_incidenceReadoutError
    family t hantisymmetric target htarget u u' hneValues
  have huGap : 0 < unitRulingActivity (family u) - threshold := sub_pos.mpr hu
  have hu'Gap : 0 < unitRulingActivity (family u') - threshold := sub_pos.mpr hu'
  have hgapProduct : 0 <
      (unitRulingActivity (family u) - threshold) *
        (unitRulingActivity (family u') - threshold) :=
    mul_pos huGap hu'Gap
  have hleftGap : 0 ≤
      threshold * (unitRulingActivity (family u) - threshold) :=
    mul_nonneg hthreshold huGap.le
  have hrightGap : 0 ≤
      threshold * (unitRulingActivity (family u') - threshold) :=
    mul_nonneg hthreshold hu'Gap.le
  nlinarith

/-- Coercivity of the incidence readout: `∑ x u² ≤ 4 · E_s[(Mx)_s²]`. -/
theorem sum_sq_le_four_mul_avg_sq_rowIncidenceAction {p : ℕ}
    (x : NonzeroVector p → ℝ) :
    (∑ u : NonzeroVector p, x u ^ 2) ≤
      4 * Probability.avg (fun s : Fin p → F2 => rowIncidenceAction x s ^ 2) := by
  rw [avg_sq_rowIncidenceAction_eq]
  have hsumSq : 0 ≤ (∑ u : NonzeroVector p, x u) ^ 2 := sq_nonneg _
  nlinarith

/-- The incidence action is linear under subtraction of coefficient families. -/
theorem rowIncidenceAction_sub {p : ℕ} (x y : NonzeroVector p → ℝ)
    (s : Fin p → F2) :
    rowIncidenceAction (fun u => x u - y u) s =
      rowIncidenceAction x s - rowIncidenceAction y s := by
  unfold rowIncidenceAction
  calc
    (∑ u : NonzeroVector p, rowIncidenceIndicator s u.1 * (x u - y u)) =
        ∑ u : NonzeroVector p,
          (rowIncidenceIndicator s u.1 * x u - rowIncidenceIndicator s u.1 * y u) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = (∑ u : NonzeroVector p, rowIncidenceIndicator s u.1 * x u) -
        ∑ u : NonzeroVector p, rowIncidenceIndicator s u.1 * y u := by
      rw [Finset.sum_sub_distrib]

/-- Coercivity for a difference: `∑ (x u - y u)² ≤ 4 · E_s[((Mx)_s - (My)_s)²]`. -/
theorem sum_sq_sub_le_four_mul_avg_sq_incidenceAction_sub {p : ℕ}
    (x y : NonzeroVector p → ℝ) :
    (∑ u : NonzeroVector p, (x u - y u) ^ 2) ≤
      4 * Probability.avg (fun s : Fin p → F2 =>
        (rowIncidenceAction x s - rowIncidenceAction y s) ^ 2) := by
  have h := sum_sq_le_four_mul_avg_sq_rowIncidenceAction (fun u => x u - y u)
  rw [show (fun s : Fin p → F2 =>
      rowIncidenceAction (fun u => x u - y u) s ^ 2) =
    fun s => (rowIncidenceAction x s - rowIncidenceAction y s) ^ 2 by
      funext s
      rw [rowIncidenceAction_sub]] at h
  exact h

end
end Grassmann.BilinearForms
