import UniqueGames.EldanMoshkovitz.Radial.GaussianFourth

/-!
# The general even negative Gaussian radial moment

`integral_inv_sq_gaussian_volumeIoiPow_mul_eq` and its fourth- and sixth-power analogues give the
`q = 2, 4, 6` recurrences for `∫ r^{-q} e^{-r²/2}` against the polar density `r^d`, and
`integral_inv_sq_gaussianPi_mul_eq`, `integral_inv_fourth_gaussianPi_mul_eq`,
`integral_inv_sixth_gaussianPi_mul_eq` are the corresponding identities for the standard Gaussian
on `ℝⁿ`. The residual estimate of §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, needs every even exponent up to twice the degree of the polynomial `h`, so
this file proves the recurrence and the Gaussian identity for an arbitrary even exponent `q = 2j`:

```text
𝔼_{γ^n} ‖x‖^{-2j} · ∏_{i < j} (n - 2 - 2i) = 1,      2j + 1 ≤ n.
```

At `j = 1, 2, 3` this is `integral_inv_sq_gaussianPi_mul_eq`,
`integral_inv_fourth_gaussianPi_mul_eq`, `integral_inv_sixth_gaussianPi_mul_eq`.

The identity is exact; the corollary `integral_inv_even_gaussianPi_le` derives
`𝔼 ‖x‖^{-2j} ≤ (2/n)^j` from it whenever `4j + 1 ≤ n`.
-/

open scoped BigOperators InnerProductSpace ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Function WithLp
open Gaussian

noncomputable section

namespace UniqueGames.EldanMoshkovitz

/-! ## Two elementary product identities -/

/-- Reflecting the index of an arithmetic-progression product. -/
theorem prod_range_shift_reflect (a : ℝ) (j : ℕ) :
    ∏ i ∈ Finset.range j, (a + (i : ℝ)) =
      ∏ i ∈ Finset.range j, (a + (j : ℝ) - 1 - (i : ℝ)) := by
  rw [← Finset.prod_range_reflect (fun i => a + (i : ℝ)) j]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hij : i < j := Finset.mem_range.1 hi
  have hcast : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - 1 - (i : ℝ) := by
    have h1 : 1 ≤ j := by omega
    have h2 : i ≤ j - 1 := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    norm_num
  rw [hcast]
  ring

/-- `Γ(s + j) = Γ(s) ∏_{i < j} (s + i)`, the iterated functional equation. -/
theorem Gamma_add_natCast (s : ℝ) (hs : 0 < s) (j : ℕ) :
    Real.Gamma (s + (j : ℝ)) = Real.Gamma s * ∏ i ∈ Finset.range j, (s + (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hne : s + (j : ℝ) ≠ 0 := by positivity
    have hstep : Real.Gamma (s + ((j + 1 : ℕ) : ℝ)) = (s + (j : ℝ)) * Real.Gamma (s + (j : ℝ)) := by
      push_cast
      rw [show s + ((j : ℝ) + 1) = (s + (j : ℝ)) + 1 by ring, Real.Gamma_add_one hne]
    rw [hstep, ih, Finset.prod_range_succ]
    ring

/-! ## The polar recurrence for an arbitrary even exponent -/

/-- The even negative radial moment recurrence in unnormalized polar form: for `2j ≤ d`,
`∫ r^(-2j) e^(-r²/2) · ∏_{i < j} (d - 1 - 2i) = ∫ e^(-r²/2)`, both integrals against
`Measure.volumeIoiPow d`. This is the general-`j` form of
`integral_inv_sq_gaussian_volumeIoiPow_mul_eq` (`j = 1`),
`integral_inv_fourth_gaussian_volumeIoiPow_mul_eq` (`j = 2`) and
`integral_inv_sixth_gaussian_volumeIoiPow_mul_eq` (`j = 3`). -/
theorem integral_inv_even_gaussian_volumeIoiPow_mul_eq {d j : ℕ} (hd : 2 * j ≤ d) :
    (∫ r : Set.Ioi (0 : ℝ),
        r.1 ^ (-((2 * j : ℕ) : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow d) * ∏ i ∈ Finset.range j, ((d : ℝ) - 1 - 2 * (i : ℝ)) =
      ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow d := by
  have hq := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 2 * j) hd
  have h0 := integral_inv_rpow_gaussian_volumeIoiPow (d := d) (q := 0) (Nat.zero_le d)
  -- The `q = 0` integrand is the plain Gaussian weight.
  have h0' : ∫ r : Set.Ioi (0 : ℝ), Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow d =
      (1 / 2 : ℝ) ^ (-(((d : ℝ)) + 1) / 2) * (1 / 2 : ℝ) *
        Real.Gamma ((((d : ℝ)) + 1) / 2) := by
    have h0'' := h0
    simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul] at h0''
    exact h0''
  set s : ℝ := (((d - 2 * j : ℕ) : ℝ) + 1) / 2 with hs_def
  have hcast : ((d - 2 * j : ℕ) : ℝ) = (d : ℝ) - 2 * (j : ℝ) := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hspos : 0 < s := by
    rw [hs_def, hcast]
    have : (2 : ℝ) * (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hshift : ((d : ℝ) + 1) / 2 = s + (j : ℝ) := by
    rw [hs_def, hcast]; ring
  -- The Gamma ratio.
  have hgamma : Real.Gamma (((d : ℝ) + 1) / 2) =
      Real.Gamma s * ∏ i ∈ Finset.range j, (s + (i : ℝ)) := by
    rw [hshift]; exact Gamma_add_natCast s hspos j
  -- The product of the shifted factors is the target product divided by `2^j`.
  have hprod : ∏ i ∈ Finset.range j, (s + (i : ℝ)) =
      (∏ i ∈ Finset.range j, ((d : ℝ) - 1 - 2 * (i : ℝ))) / 2 ^ j := by
    rw [prod_range_shift_reflect s j]
    rw [eq_div_iff (by positivity : (2 : ℝ) ^ j ≠ 0)]
    have hstep : ∏ i ∈ Finset.range j, ((d : ℝ) - 1 - 2 * (i : ℝ)) =
        ∏ i ∈ Finset.range j, (2 * (s + (j : ℝ) - 1 - (i : ℝ))) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [hs_def, hcast]
      ring
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  -- The two powers of `1/2`.
  have h2 : (1 / 2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ j := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast, one_div, inv_pow,
      inv_inv]
  have hpow : (1 / 2 : ℝ) ^ (-(((d : ℝ)) + 1) / 2) =
      (1 / 2 : ℝ) ^ (-(((d - 2 * j : ℕ) : ℝ) + 1) / 2) * (2 : ℝ) ^ j := by
    rw [← h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [hcast]
    ring
  rw [hq, h0', hgamma, hprod, hpow]
  field_simp

/-! ## The Euclidean transport for an arbitrary negative natural exponent -/

/-- For `q + 1 ≤ n`, the radial profile of `|x|^(-q)` against the Gaussian density on `ℝⁿ`,
`r ↦ r^(n-1) · r^(-q) · (2π)^(-n/2) e^(-r²/2)`, is integrable on `(0, ∞)`. -/
theorem integrable_inv_natPow_gaussian_radial_density {n q : ℕ} (hn : q + 1 ≤ n) :
    IntegrableOn (fun r : ℝ =>
      r ^ ((n - 1 : ℕ) : ℝ) *
        (r ^ (-(q : ℝ)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r ^ 2 / 2)))))
      (Set.Ioi 0) := by
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hbase : Integrable
      (fun r : Set.Ioi (0 : ℝ) =>
        r.1 ^ (-(q : ℝ)) * Real.exp (-(r.1 ^ 2 / 2)))
      (Measure.volumeIoiPow (n - 1)) :=
    integrable_inv_rpow_gaussian_volumeIoiPow (d := n - 1) (q := q) (by omega)
  have hbaseC : Integrable
      (fun r : Set.Ioi (0 : ℝ) =>
        r.1 ^ (-(q : ℝ)) * (C * Real.exp (-(r.1 ^ 2 / 2))))
      (Measure.volumeIoiPow (n - 1)) := by
    convert hbase.const_mul C using 1
    funext r
    ring
  rw [Measure.volumeIoiPow] at hbaseC
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (r.1 ^ (n - 1))) := by
    fun_prop
  have htop : ∀ᵐ r : Set.Ioi (0 : ℝ)
      ∂(Measure.comap (↑) (volume : Measure ℝ)),
      ENNReal.ofReal (r.1 ^ (n - 1)) < (⊤ : ENNReal) := by
    filter_upwards [] with r
    exact ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hmeas htop] at hbaseC
  dsimp [C] at hbaseC
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).2
  apply hbaseC.congr
  filter_upwards [] with r
  change (ENNReal.ofReal (r.1 ^ (n - 1))).toReal •
      (r.1 ^ (-(q : ℝ)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r.1 ^ 2 / 2)))) =
    r.1 ^ ((n - 1 : ℕ) : ℝ) *
      (r.1 ^ (-(q : ℝ)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r.1 ^ 2 / 2))))
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast r.1 (n - 1)]

/-- A negative natural power of the Euclidean norm is `γⁿ`-integrable as soon as the exponent
is smaller than the dimension. -/
theorem integrable_inv_natPow_gaussianPi {n q : ℕ} (hn : q + 1 ≤ n) :
    Integrable (fun x : Fin n → ℝ =>
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(q : ℝ)))
      (_root_.gaussianPi n) := by
  let hNonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let g : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(q : ℝ))
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hrad : IntegrableOn (fun r : ℝ =>
      r ^ ((n - 1 : ℕ) : ℝ) •
        (r ^ (-(q : ℝ)) * (C * Real.exp (-(r ^ 2 / 2)))))
      (Set.Ioi 0) := by
    simpa only [C, smul_eq_mul] using
      (integrable_inv_natPow_gaussian_radial_density (n := n) (q := q) hn)
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hrad' : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        (‖y‖ ^ (-(q : ℝ))) * (C * Real.exp (-(‖y‖ ^ 2 / 2))))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      apply (integrable_fun_norm_addHaar
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (f := fun r : ℝ =>
          r ^ (-(q : ℝ)) * (C * Real.exp (-(r ^ 2 / 2))))).2
      simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hrad
    convert hrad' using 1
  have hden : Integrable
      (fun x : Fin n → ℝ => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) := by
    have hiff :
        Integrable (G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
            (volume : Measure (Fin n → ℝ)) ↔
          Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    have hcomp : G ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
        (fun x : Fin n → ℝ => g x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i)) := by
      funext x
      simp only [Function.comp_apply, G, g]
      dsimp [C]
      rw [← gaussian_density_radial n x]
    have hs := hiff.mpr hG
    rw [hcomp] at hs
    exact hs
  have hg : Integrable g (_root_.gaussianPi n) :=
    Gaussian.Regularization.integrable_pi_gaussianReal_of_integrable_mul_density
      (fun _ : Fin n => 0) 1 (by norm_num) g hden
  simpa [g] using hg

/-- The general even inverse radial moment of the Gaussian, in normalized form: for
`2j + 1 ≤ n`, `𝔼_{γⁿ} ‖x‖^{-2j} · ∏_{i<j} (n − 2 − 2i) = 1`. -/
theorem integral_inv_even_gaussianPi_mul_eq {n j : ℕ} (hn : 2 * j + 1 ≤ n) :
    (∫ x : Fin n → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-((2 * j : ℕ) : ℝ))
      ∂(_root_.gaussianPi n)) *
        ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) = 1 := by
  let hNonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let gq : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-((2 * j : ℕ) : ℝ))
  let g0 : (Fin n → ℝ) → ℝ := fun _ => (1 : ℝ)
  let Gq : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    gq y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  let G0 : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g0 y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  let Iq : ℝ := ∫ r : Set.Ioi (0 : ℝ),
      r.1 ^ (-((2 * j : ℕ) : ℝ)) * Real.exp (-(r.1 ^ 2 / 2))
      ∂Measure.volumeIoiPow (n - 1)
  let I0 : ℝ := ∫ r : Set.Ioi (0 : ℝ),
      Real.exp (-(r.1 ^ 2 / 2)) ∂Measure.volumeIoiPow (n - 1)
  have hgq : Integrable gq (_root_.gaussianPi n) := by
    simpa [gq] using (integrable_inv_natPow_gaussianPi (n := n) (q := 2 * j) (by omega))
  have hdenq : Integrable
      (fun x : Fin n → ℝ => gq x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) :=
    integrable_gaussian_density_of_integrable hgq
  have hg0 : Integrable g0 (_root_.gaussianPi n) := integrable_const 1
  have hden0 : Integrable
      (fun x : Fin n → ℝ => g0 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i))
      (volume : Measure (Fin n → ℝ)) :=
    integrable_gaussian_density_of_integrable hg0
  have hpolarq :
      (∫ y : EuclideanSpace ℝ (Fin n), Gq y) =
        (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-((2 * j : ℕ) : ℝ)) * (C * Real.exp (-(x ^ 2 / 2)))) := by
    calc
      _ = (n : ℝ) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-((2 * j : ℕ) : ℝ)) * (C * Real.exp (-(x ^ 2 / 2))))) := by
        simpa [Gq, gq, C, finrank_euclideanSpace_fin, smul_eq_mul] using
          (integral_fun_norm_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun r : ℝ => r ^ (-((2 * j : ℕ) : ℝ)) * (C * Real.exp (-(r ^ 2 / 2)))))
      _ = _ := by ring
  have hpolar0 :
      (∫ y : EuclideanSpace ℝ (Fin n), G0 y) =
        (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2))) := by
    calc
      _ = (n : ℝ) * ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2)))) := by
        simpa [G0, g0, C, finrank_euclideanSpace_fin, smul_eq_mul] using
          (integral_fun_norm_addHaar
            (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (fun r : ℝ => C * Real.exp (-(r ^ 2 / 2))))
      _ = _ := by ring
  have hradq :
      (∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) * (x ^ (-((2 * j : ℕ) : ℝ)) * (C * Real.exp (-(x ^ 2 / 2))))) =
        C * Iq := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          C * (x ^ (n - 1) * (x ^ (-((2 * j : ℕ) : ℝ)) *
            Real.exp (-(x ^ 2 / 2)))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = C * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * (x ^ (-((2 * j : ℕ) : ℝ)) * Real.exp (-(x ^ 2 / 2))) := by
        rw [integral_const_mul]
      _ = C * Iq := by
        congr 1
        exact (integral_volumeIoiPow (n - 1)
          (fun x : ℝ => x ^ (-((2 * j : ℕ) : ℝ)) * Real.exp (-(x ^ 2 / 2)))).symm
  have hrad0 :
      (∫ x in Set.Ioi (0 : ℝ),
        x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2)))) =
        C * I0 := by
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          C * (x ^ (n - 1) * Real.exp (-(x ^ 2 / 2))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        ring
      _ = C * ∫ x in Set.Ioi (0 : ℝ),
          x ^ (n - 1) * Real.exp (-(x ^ 2 / 2)) := by
        rw [integral_const_mul]
      _ = C * I0 := by
        congr 1
        exact (integral_volumeIoiPow (n - 1)
          (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).symm
  have hJq :
      (∫ x : Fin n → ℝ, gq x ∂(_root_.gaussianPi n)) =
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C)
          * Iq := by
    calc
      (∫ x : Fin n → ℝ, gq x ∂(_root_.gaussianPi n)) =
          ∫ x : Fin n → ℝ,
            gq x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
        integral_gaussian_density gq
      _ = ∫ y : EuclideanSpace ℝ (Fin n), Gq y := by
        symm
        exact integral_density_to_euclidean gq hdenq
      _ = (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) *
              (x ^ (-((2 * j : ℕ) : ℝ)) * (C * Real.exp (-(x ^ 2 / 2)))) := hpolarq
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C)
            * Iq := by
        rw [hradq]
        ring
  have hJ0 :
      (∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n)) =
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C)
          * I0 := by
    calc
      (∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n)) =
          ∫ x : Fin n → ℝ,
            g0 x * ∏ i : Fin n, gaussianPDFReal 0 1 (x i) :=
        integral_gaussian_density g0
      _ = ∫ y : EuclideanSpace ℝ (Fin n), G0 y := by
        symm
        exact integral_density_to_euclidean g0 hden0
      _ = (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
          ∫ x in Set.Ioi (0 : ℝ),
            x ^ (n - 1) * (C * Real.exp (-(x ^ 2 / 2))) := hpolar0
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C)
            * I0 := by
        rw [hrad0]
        ring
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hrec : Iq * ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) = I0 := by
    have hrec' := integral_inv_even_gaussian_volumeIoiPow_mul_eq (d := n - 1) (j := j) (by omega)
    rw [hcast] at hrec'
    have hprodeq : ∏ i ∈ Finset.range j, (((n : ℝ) - 1) - 1 - 2 * (i : ℝ)) =
        ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      ring
    rw [hprodeq] at hrec'
    exact hrec'
  have hJrel :
      (∫ x : Fin n → ℝ, gq x ∂(_root_.gaussianPi n)) *
          ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) =
        ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := by
    calc
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C) *
          (Iq * ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ))) := by
        rw [hJq]
        ring
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) * C)
            * I0 := by
        rw [hrec]
      _ = ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := hJ0.symm
  calc
    _ = ∫ x : Fin n → ℝ, g0 x ∂(_root_.gaussianPi n) := by
          simpa [gq] using hJrel
    _ = 1 := by simp [g0]


/-! ## The quantitative corollary -/

/-- For `4j + 1 ≤ n`, `(n/2)^j ≤ ∏_{i < j} (n - 2 - 2i)`. -/
theorem half_pow_le_prod_range {n j : ℕ} (hn : 4 * j + 1 ≤ n) :
    ((n : ℝ) / 2) ^ j ≤ ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) := by
  have hnR : (4 : ℝ) * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hstep : ∀ i ∈ Finset.range j, ((n : ℝ) / 2) ≤ (n : ℝ) - 2 - 2 * (i : ℝ) := by
    intro i hi
    have hij : (i : ℝ) ≤ (j : ℝ) - 1 := by
      have : i < j := Finset.mem_range.1 hi
      have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hnn : ∀ i ∈ Finset.range j, (0 : ℝ) ≤ (n : ℝ) / 2 := by
    intro i _
    positivity
  have h := Finset.prod_le_prod₀ (s := Finset.range j)
    (f := fun _ : ℕ => ((n : ℝ) / 2))
    (g := fun i : ℕ => ((n : ℝ) - 2 - 2 * (i : ℝ))) hnn hstep
  rw [div_pow]
  simpa [Finset.prod_const, Finset.card_range] using h

/-- The quantitative even inverse radial moment: for `4j + 1 ≤ n`,
`𝔼_{γⁿ} ‖x‖^{-2j} ≤ (2/n)^j`. -/
theorem integral_inv_even_gaussianPi_le {n j : ℕ} (hn : 4 * j + 1 ≤ n) :
    (∫ x : Fin n → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-((2 * j : ℕ) : ℝ))
      ∂(_root_.gaussianPi n)) ≤ (2 / (n : ℝ)) ^ j := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlow := half_pow_le_prod_range (n := n) (j := j) hn
  have hhalfpos : (0 : ℝ) < ((n : ℝ) / 2) ^ j := by positivity
  have hprodpos : (0 : ℝ) < ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) :=
    lt_of_lt_of_le hhalfpos hlow
  have heq := integral_inv_even_gaussianPi_mul_eq (n := n) (j := j) (by omega)
  have hI : (∫ x : Fin n → ℝ,
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-((2 * j : ℕ) : ℝ))
      ∂(_root_.gaussianPi n)) =
      1 / ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) := by
    field_simp at heq ⊢
    linarith [heq]
  rw [hI]
  have hstep : 1 / ∏ i ∈ Finset.range j, ((n : ℝ) - 2 - 2 * (i : ℝ)) ≤
      1 / ((n : ℝ) / 2) ^ j := by
    exact one_div_le_one_div_of_le hhalfpos hlow
  refine hstep.trans (le_of_eq ?_)
  rw [div_pow, div_pow]
  field_simp


end UniqueGames.EldanMoshkovitz

end
