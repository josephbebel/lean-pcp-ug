import Gaussian.Anticoncentration.Needle.Remez

/-!
# A Remez-type sublevel bound via quantile nodes

If `|P y| ≥ S > 0` at some `y ∈ [a, b]` for a real polynomial `P` of degree at most `d`, the set
`{x ∈ [a, b] : |P x| ≤ η}` has measure at most `2 e² (b - a) (η/S)^(1/d)`
(`cw_sublevel_volume_le`). The proof picks `d + 1` quantile points of the sublevel set, whose
consecutive gaps are at least `vol E / (d + 1)`, and applies the Lagrange node bound
`cw_abs_eval_le_of_nodes`.
-/

namespace Gaussian
section
namespace CarberyWright

open Polynomial _root_.MeasureTheory

noncomputable section

/-- The algebraic step from the node bound to the measure bound: if
`S ≤ η (2L / (m/(d+1)))^d / d!` with `L, m, η, S > 0`, then `m ≤ 2 e² L (η/S)^(1/d)`. -/
theorem cw_sublevel_alg (d : ℕ) (hd : 0 < d) (L m η S : ℝ) (hL : 0 < L) (hm : 0 < m)
    (hη : 0 < η) (hS : 0 < S)
    (h : S ≤ η * (2 * L / (m / ((d : ℝ) + 1))) ^ d / (d.factorial : ℝ)) :
    m ≤ 2 * Real.exp 1 ^ 2 * L * (η / S) ^ (1 / (d : ℝ)) := by
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have he : Real.exp 1 ^ d ≥ Real.exp 1 := by
    calc Real.exp 1 = Real.exp 1 ^ 1 := (pow_one _).symm
      _ ≤ Real.exp 1 ^ d := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hd
  have hpow : (((d : ℝ) + 1) ^ d) / (d.factorial : ℝ) ≤ Real.exp 1 ^ (d + 1) := by
    have := Real.pow_div_factorial_le_exp ((d : ℝ) + 1) (by positivity) d
    calc _ ≤ Real.exp ((d : ℝ) + 1) := this
      _ = Real.exp 1 ^ (d + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : 2 * L / (m / ((d : ℝ) + 1)) = (2 * L * ((d : ℝ) + 1)) / m := by
    field_simp
  rw [h1, div_pow, mul_pow, mul_pow] at h
  have h2 : S * m ^ d ≤ η * Real.exp 1 * (2 * Real.exp 1 * L) ^ d := by
    have hmd : 0 < m ^ d := pow_pos hm d
    have h3 : S * m ^ d * (d.factorial : ℝ) ≤ η * ((2:ℝ) ^ d * L ^ d * ((d : ℝ) + 1) ^ d) := by
      have h' := h
      rw [le_div_iff₀ hfac] at h'
      have h4 : η * (2 ^ d * L ^ d * ((d : ℝ) + 1) ^ d / m ^ d) =
          η * (2 ^ d * L ^ d * ((d : ℝ) + 1) ^ d) / m ^ d := by ring
      have h'' : S * (d.factorial : ℝ) ≤ η * (2 ^ d * L ^ d * ((d : ℝ) + 1) ^ d) / m ^ d := by
        rw [← h4]; exact h'
      rw [le_div_iff₀ hmd] at h''
      linarith
    have h5 : η * ((2:ℝ) ^ d * L ^ d * ((d : ℝ) + 1) ^ d) ≤
        η * ((2:ℝ) ^ d * L ^ d * (Real.exp 1 ^ (d + 1) * (d.factorial : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hfac] at hpow
      exact hpow
    have h6 : S * m ^ d * (d.factorial : ℝ) ≤
        (η * Real.exp 1 * (2 * Real.exp 1 * L) ^ d) * (d.factorial : ℝ) := by
      calc _ ≤ _ := h3
        _ ≤ _ := h5
        _ = _ := by rw [mul_pow, pow_succ]; ring
    exact le_of_mul_le_mul_right h6 hfac
  -- (m / (2 e² L))^d ≤ η / S
  have hden : 0 < 2 * Real.exp 1 ^ 2 * L := by positivity
  have h7 : (m / (2 * Real.exp 1 ^ 2 * L)) ^ d ≤ η / S := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hden d) hS]
    have : (2 * Real.exp 1 ^ 2 * L) ^ d = Real.exp 1 ^ d * (2 * Real.exp 1 * L) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [this]
    have hpos : 0 < (2 * Real.exp 1 * L) ^ d := by positivity
    calc m ^ d * S = S * m ^ d := by ring
      _ ≤ η * Real.exp 1 * (2 * Real.exp 1 * L) ^ d := h2
      _ ≤ η * Real.exp 1 ^ d * (2 * Real.exp 1 * L) ^ d := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        exact mul_le_mul_of_nonneg_left he hη.le
      _ = η * (Real.exp 1 ^ d * (2 * Real.exp 1 * L) ^ d) := by ring
  have h8 : ((η / S) ^ (1 / (d : ℝ))) ^ d = η / S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have h9 : m / (2 * Real.exp 1 ^ 2 * L) ≤ (η / S) ^ (1 / (d : ℝ)) := by
    refine le_of_pow_le_pow_left₀ (n := d) (by omega) (by positivity) ?_
    rw [h8]; exact h7
  rw [div_le_iff₀ hden] at h9
  linarith

/-- The cumulative measure `φ x = vol (E ∩ [a, x])`. -/
def cwCum (E : Set ℝ) (a x : ℝ) : ℝ := (volume : Measure ℝ).real (E ∩ Set.Icc a x)

theorem cw_inter_ne_top {E : Set ℝ} {a b : ℝ} (hE : E ⊆ Set.Icc a b) (x : ℝ) :
    (volume : Measure ℝ) (E ∩ Set.Icc a x) ≠ ⊤ :=
  ((measure_mono (Set.inter_subset_left.trans hE)).trans_lt
    (by simp : (volume : Measure ℝ) (Set.Icc a b) < ⊤)).ne

theorem cwCum_mono {E : Set ℝ} {a b : ℝ} (hE : E ⊆ Set.Icc a b) {x x' : ℝ} (h : x ≤ x') :
    cwCum E a x ≤ cwCum E a x' := by
  unfold cwCum
  exact measureReal_mono (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right h))
    (cw_inter_ne_top hE x')

theorem cwCum_le_add {E : Set ℝ} {a b : ℝ} (hE : E ⊆ Set.Icc a b) {x x' : ℝ} (h : x ≤ x') :
    cwCum E a x' ≤ cwCum E a x + (x' - x) := by
  unfold cwCum
  have hsub : E ∩ Set.Icc a x' ⊆ (E ∩ Set.Icc a x) ∪ Set.Ioc x x' := by
    intro z ⟨hzE, haz, hzx'⟩
    by_cases hzx : z ≤ x
    · exact Or.inl ⟨hzE, haz, hzx⟩
    · exact Or.inr ⟨not_le.mp hzx, hzx'⟩
  have hfin : (volume : Measure ℝ) (E ∩ Set.Icc a x) ≠ ⊤ := cw_inter_ne_top hE x
  calc (volume : Measure ℝ).real (E ∩ Set.Icc a x')
      ≤ (volume : Measure ℝ).real ((E ∩ Set.Icc a x) ∪ Set.Ioc x x') :=
        measureReal_mono hsub (by simp [hfin])
    _ ≤ (volume : Measure ℝ).real (E ∩ Set.Icc a x) + (volume : Measure ℝ).real (Set.Ioc x x') :=
        measureReal_union_le _ _
    _ = _ := by rw [Real.volume_real_Ioc_of_le h]

theorem cwCum_continuous {E : Set ℝ} {a b : ℝ} (hE : E ⊆ Set.Icc a b) :
    Continuous (cwCum E a) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  rw [Real.dist_eq, Real.dist_eq]
  simp only [NNReal.coe_one, one_mul]
  rcases le_total x x' with h | h
  · have h1 := cwCum_mono hE h
    have h2 := cwCum_le_add hE h
    rw [abs_sub_comm x x', abs_of_nonneg (by linarith : 0 ≤ x' - x),
      abs_of_nonpos (by linarith : cwCum E a x - cwCum E a x' ≤ 0)]
    linarith
  · have h1 := cwCum_mono hE h
    have h2 := cwCum_le_add hE h
    rw [abs_of_nonneg (by linarith : 0 ≤ x - x'),
      abs_of_nonneg (by linarith : 0 ≤ cwCum E a x - cwCum E a x')]
    linarith

theorem cwCum_self {E : Set ℝ} {a : ℝ} : cwCum E a a = 0 := by
  unfold cwCum
  apply le_antisymm _ measureReal_nonneg
  calc (volume : Measure ℝ).real (E ∩ Set.Icc a a) ≤ (volume : Measure ℝ).real ({a} : Set ℝ) :=
        measureReal_mono (by
          intro z ⟨_, h1, h2⟩; simpa using le_antisymm h2 h1) (by simp)
    _ = 0 := by rw [Measure.real, Real.volume_singleton]; simp

/-- A quantile point: for a closed `E ⊆ [a,b]` and `0 < lam ≤ vol E`, there is `z ∈ E` with
`vol (E ∩ [a, z]) = lam`. -/
theorem cw_quantile_node {E : Set ℝ} {a b : ℝ} (hE : E ⊆ Set.Icc a b) (hEc : IsClosed E)
    {lam : ℝ} (hl0 : 0 < lam) (hlm : lam ≤ cwCum E a b) :
    ∃ z ∈ E, cwCum E a z = lam := by
  have hab : a ≤ b := by
    by_contra hlt
    have : Set.Icc a b = ∅ := Set.Icc_eq_empty (by linarith [not_le.mp hlt])
    have hEe : E = ∅ := by rw [this] at hE; exact Set.subset_empty_iff.mp hE
    have : cwCum E a b = 0 := by simp [cwCum, hEe]
    linarith
  set S : Set ℝ := {x | x ∈ Set.Icc a b ∧ lam ≤ cwCum E a x} with hS
  have hSc : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const (cwCum_continuous hE))
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hlm⟩
  have hSne : S.Nonempty := ⟨b, hbS⟩
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set z := sInf S with hz
  have hzS : z ∈ S := hSc.csInf_mem hSne hSbdd
  have hzle : ∀ x ∈ S, z ≤ x := fun x hx => csInf_le hSbdd hx
  have hza : a < z := by
    rcases hzS.1.1.eq_or_lt with h | h
    · exfalso
      have := hzS.2
      rw [← h, cwCum_self] at this
      linarith
    · exact h
  have hlt : ∀ x, a ≤ x → x < z → cwCum E a x < lam := by
    intro x hax hxz
    by_contra hge
    have hxS : x ∈ S := ⟨⟨hax, by linarith [hzS.1.2]⟩, not_lt.mp hge⟩
    linarith [hzle x hxS]
  have hup : cwCum E a z ≤ lam := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hx1 : max a (z - ε) < z := max_lt hza (by linarith)
    have := hlt _ (le_max_left _ _) hx1
    have h2 := cwCum_le_add hE hx1.le
    have h3 : z - max a (z - ε) ≤ ε := by
      have := le_max_right a (z - ε); linarith
    linarith
  have heq : cwCum E a z = lam := le_antisymm hup hzS.2
  refine ⟨z, ?_, heq⟩
  by_contra hzE
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hEc.isOpen_compl z hzE
  have hx1 : max a (z - r / 2) < z := max_lt hza (by linarith)
  have hsub : E ∩ Set.Icc a z ⊆ E ∩ Set.Icc a (max a (z - r / 2)) := by
    intro w ⟨hwE, haw, hwz⟩
    refine ⟨hwE, haw, ?_⟩
    have : ¬ (dist w z < r) := fun hd => hball hd hwE
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at this
    exact le_max_of_le_right (by linarith [not_lt.mp this])
  have h1 : cwCum E a z ≤ cwCum E a (max a (z - r / 2)) :=
    measureReal_mono hsub (cw_inter_ne_top hE _)
  have hxS : max a (z - r / 2) ∈ S :=
    ⟨⟨le_max_left _ _, by linarith [hzS.1.2]⟩, by linarith [hzS.2]⟩
  linarith [hzle _ hxS]

/-- Remez-type sublevel bound with an absolute constant (Lemma 4 of Carbery–Wright, up to the
constant): if `|P y| ≥ S > 0` for some `y ∈ [a,b]` and `deg P ≤ d`, then the sublevel set
`{|P| ≤ η}` in `[a,b]` has measure at most `2 e² (b-a) (η/S)^(1/d)`. -/
theorem cw_sublevel_volume_le (P : ℝ[X]) (d : ℕ) (hd : 0 < d) (hP : P.natDegree ≤ d)
    (a b : ℝ) (η S : ℝ) (hη : 0 < η) (hS : 0 < S) (y : ℝ) (hy : y ∈ Set.Icc a b)
    (hSy : S ≤ |P.eval y|) :
    (volume : Measure ℝ).real (Set.Icc a b ∩ {x | |P.eval x| ≤ η}) ≤
      2 * Real.exp 1 ^ 2 * (b - a) * (η / S) ^ (1 / (d : ℝ)) := by
  set E : Set ℝ := Set.Icc a b ∩ {x | |P.eval x| ≤ η} with hEdef
  have hEsub : E ⊆ Set.Icc a b := Set.inter_subset_left
  have hEc : IsClosed E :=
    isClosed_Icc.inter (isClosed_le (continuous_abs.comp P.continuous) continuous_const)
  have hLnn : 0 ≤ b - a := by linarith [hy.1, hy.2]
  have hmeq : (volume : Measure ℝ).real E = cwCum E a b := by
    unfold cwCum; rw [Set.inter_eq_left.mpr (hEsub.trans (le_refl _) |>.trans (by
      intro z hz; exact ⟨hz.1, hz.2⟩))]
  rw [hmeq]
  set m := cwCum E a b with hmdef
  have hm0 : 0 ≤ m := measureReal_nonneg
  by_cases hm : m = 0
  · rw [hm]; positivity
  have hm : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
  have hmL : m ≤ b - a := by
    have := cwCum_le_add hEsub (le_trans hy.1 hy.2)
    rw [cwCum_self] at this
    linarith
  have hL : 0 < b - a := lt_of_lt_of_le hm hmL
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hex : ∀ k : Fin (d + 1), ∃ z ∈ E, cwCum E a z = (((k : ℕ) : ℝ) + 1) * m / ((d : ℝ) + 1) := by
    intro k
    apply cw_quantile_node hEsub hEc
    · positivity
    · rw [div_le_iff₀ hdpos]
      have : ((k : ℕ) : ℝ) + 1 ≤ (d : ℝ) + 1 := by
        have := k.2
        have : (k : ℕ) ≤ d := by omega
        exact_mod_cast Nat.succ_le_succ this
      nlinarith
  choose x hxE hxφ using hex
  have hg : 0 < m / ((d : ℝ) + 1) := by positivity
  have hx : ∀ i j : Fin (d + 1), i < j →
      (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (m / ((d : ℝ) + 1)) ≤ x j - x i := by
    intro i j hij
    have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have hdiff : cwCum E a (x j) - cwCum E a (x i) =
        (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (m / ((d : ℝ) + 1)) := by
      rw [hxφ, hxφ]; ring
    have hpos : 0 < (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (m / ((d : ℝ) + 1)) :=
      mul_pos (by linarith) hg
    have hlt : x i < x j := by
      by_contra hge
      have := cwCum_mono hEsub (not_lt.mp hge)
      linarith
    have := cwCum_le_add hEsub hlt.le
    linarith
  have hη' : ∀ i, |P.eval (x i)| ≤ η := fun i => (hxE i).2
  have hy' : ∀ i, |y - x i| ≤ b - a := by
    intro i
    have h1 := (hxE i).1
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, h1.1, h1.2]
  have hnode := cw_abs_eval_le_of_nodes P d hP x (m / ((d : ℝ) + 1)) hg hx η (b - a) y hη' hy'
  exact cw_sublevel_alg d hd (b - a) m η S hL hm hη hS (le_trans hSy hnode)

end

end CarberyWright
end
end Gaussian
