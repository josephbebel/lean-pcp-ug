import UniqueGames.LongCodeMOO.Zeta.Truncation

/-!
# Low-degree Fourier truncation on the `q`-ary cube

This file proves the Fourier part of the truncation step in the long-code application of the
invariance principle of Mossel, O'Donnell and Oleszkiewicz (MOO):

* low-degree / high-degree Fourier projections;
* exact coefficient formulas for those projections;
* exact `L²` identities via Parseval;
* smoothed high-degree `L²` tail bounds, and the resulting bound
  `⟨h, T_{1-γ} h⟩ ≤ ∑_{|α| ≤ d} (1-γ)^{|α|} |ĥ(α)|² + e^{-γ d} Var h`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The low-degree weighted Fourier mass `∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|²`. -/
def longCodeLowDegreeWeightedFourierMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The high-degree weighted Fourier mass `∑_{|α| > d} ρ^{|α|} |ĥ(α)|²`. -/
def longCodeHighDegreeWeightedFourierMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The low-degree part `∑_{|α| ≤ d} ĥ(α) χ_α` of a complex-valued function on the cube. -/
def longCodeLowDegreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
      (fun α => longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)

/-- The high-degree part `∑_{|α| > d} ĥ(α) χ_α` of a complex-valued function on the cube. -/
def longCodeHighDegreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
      (fun α => longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)

theorem longCodeLowDegreePartC_add_highDegreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) (x : LongCodePoint q R) :
    longCodeLowDegreePartC (q := q) (R := R) d h x +
      longCodeHighDegreePartC (q := q) (R := R) d h x = h x := by
  unfold longCodeLowDegreePartC longCodeHighDegreePartC
  rw [show
      (Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
          (fun α => longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)) +
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
          (fun α => longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)
        =
      Finset.sum Finset.univ
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) by
        rw [← Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)]
        simp [not_le]]
  simpa using longCodeFourier_inversion (q := q) (R := R) h x

theorem longCodeFourierCoeff_lowDegreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeLowDegreePartC (q := q) (R := R) d h) β =
      if longCodeDegree (q := q) β ≤ d then
        longCodeFourierCoeff (q := q) (R := R) h β
      else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d
  unfold longCodeFourierCoeff longCodeLowDegreePartC
  have hswap :
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x))) := by
    calc
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
          =
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [Finset.sum_mul]
      _ =
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            simp_rw [mul_assoc]
            rw [Finset.mul_sum]
  rw [hswap]
  have hscale :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum s
            (fun α =>
              longCodeFourierCoeff (q := q) (R := R) h α *
                Finset.sum Finset.univ
                  (fun x : LongCodePoint q R =>
                    longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              Finset.sum Finset.univ
                (fun x : LongCodePoint q R =>
                  longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  rw [hscale]
  have havg (α : LongCodePoint q R) :
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      if α = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) α β)
  simp_rw [havg]
  by_cases hβ : longCodeDegree (q := q) β ≤ d
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · have : β ∈ s := by
        simp [s, hβ]
      simp [s, this]
  · have hnot :
        β ∉ s := by
          simp [s, hβ]
    rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hnot hα
      simp [this]

theorem longCodeFourierCoeff_highDegreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeHighDegreePartC (q := q) (R := R) d h) β =
      if d < longCodeDegree (q := q) β then
        longCodeFourierCoeff (q := q) (R := R) h β
      else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α
  unfold longCodeFourierCoeff longCodeHighDegreePartC
  have hswap :
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x))) := by
    calc
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
          =
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [Finset.sum_mul]
      _ =
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            simp_rw [mul_assoc]
            rw [Finset.mul_sum]
  rw [hswap]
  have hscale :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum s
            (fun α =>
              longCodeFourierCoeff (q := q) (R := R) h α *
                Finset.sum Finset.univ
                  (fun x : LongCodePoint q R =>
                    longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              Finset.sum Finset.univ
                (fun x : LongCodePoint q R =>
                  longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  rw [hscale]
  have havg (α : LongCodePoint q R) :
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      if α = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) α β)
  simp_rw [havg]
  by_cases hβ : d < longCodeDegree (q := q) β
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · have : β ∈ s := by
        simp [s, hβ]
      simp [s, this]
  · have hnot :
        β ∉ s := by
          simp [s, hβ]
    rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hnot hα
      simp [this]

theorem longCodeLowDegreePartC_l2_eq
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreePartC (q := q) (R := R) d h x *
            conj (longCodeLowDegreePartC (q := q) (R := R) d h x)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreePartC (q := q) (R := R) d h x *
            conj (longCodeLowDegreePartC (q := q) (R := R) d h x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeLowDegreePartC (q := q) (R := R) d h) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreePartC (q := q) (R := R) d h) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeLowDegreePartC (q := q) (R := R) d h)
            (longCodeLowDegreePartC (q := q) (R := R) d h)
    _ =
    ((∑ α : LongCodePoint q R,
      Complex.normSq
        (longCodeFourierCoeff (q := q) (R := R) (longCodeLowDegreePartC (q := q) (R := R) d h) α)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [Complex.mul_conj]
    _ =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeLowDegreePartC (q := q) (R := R) d h) α)
                =
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
                (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  by_cases hdeg : longCodeDegree (q := q) α ≤ d
                  · simp [longCodeFourierCoeff_lowDegreePartC, hdeg, Complex.normSq]
                  · simp [longCodeFourierCoeff_lowDegreePartC, hdeg]
          exact_mod_cast hsum

theorem longCodeHighDegreePartC_l2_eq
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeComplexFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeHighDegreePartC (q := q) (R := R) d h x *
            conj (longCodeHighDegreePartC (q := q) (R := R) d h x)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeHighDegreePartC (q := q) (R := R) d h x *
            conj (longCodeHighDegreePartC (q := q) (R := R) d h x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) (longCodeHighDegreePartC (q := q) (R := R) d h) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeHighDegreePartC (q := q) (R := R) d h) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeHighDegreePartC (q := q) (R := R) d h)
            (longCodeHighDegreePartC (q := q) (R := R) d h)
    _ =
    ((∑ α : LongCodePoint q R,
      Complex.normSq
        (longCodeFourierCoeff (q := q) (R := R) (longCodeHighDegreePartC (q := q) (R := R) d h) α)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [Complex.mul_conj]
    _ =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeHighDegreePartC (q := q) (R := R) d h) α)
                =
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
                (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) h α)) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  by_cases hdeg : d < longCodeDegree (q := q) α
                  · simp [longCodeFourierCoeff_highDegreePartC, hdeg, Complex.normSq]
                  · simp [longCodeFourierCoeff_highDegreePartC, hdeg]
          exact_mod_cast hsum

theorem longCodeHighDegreePartC_l2_eq_real
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h) x *
            conj
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h) x)
      =
    longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
  unfold longCodeHighDegreeFourierMass
  simpa [longCodeFourierCoeffReal] using
    longCodeHighDegreePartC_l2_eq (q := q) (R := R) d (longCodeComplexify h)

theorem longCodeNoiseC_highDegreePartC_l2_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeNoiseC (q := q) (R := R) ρ
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x *
            conj
              (longCodeNoiseC (q := q) (R := R) ρ
                (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α =>
        Complex.normSq (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeNoiseC (q := q) (R := R) ρ
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x *
            conj
              (longCodeNoiseC (q := q) (R := R) ρ
                (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeNoiseC (q := q) (R := R) ρ
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h))) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeNoiseC (q := q) (R := R) ρ
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h))) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeNoiseC (q := q) (R := R) ρ
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)))
            (longCodeNoiseC (q := q) (R := R) ρ
              (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h)))
    _ =
    ((∑ α : LongCodePoint q R,
      Complex.normSq
        (longCodeFourierCoeff (q := q) (R := R)
          (longCodeNoiseC (q := q) (R := R) ρ
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h))) α)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [Complex.mul_conj]
    _ =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α =>
        Complex.normSq (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeNoiseC (q := q) (R := R) ρ
                      (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify h))) α)
                =
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
                (fun α =>
                  Complex.normSq (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
                    longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  by_cases hdeg : d < longCodeDegree (q := q) α
                  · simp [longCodeNoiseC_fourierCoeff_eq, longCodeFourierCoeff_highDegreePartC,
                      longCodeFourierCoeffReal, hdeg, Complex.normSq]
                  · simp [longCodeNoiseC_fourierCoeff_eq, longCodeFourierCoeff_highDegreePartC,
                      hdeg]
          exact_mod_cast hsum

theorem longCodeNoiseC_highDegreePartC_l2_le_exp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
      ≤
    Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
  exact longCodeSmoothedHighDegreeFourierMass_le_exp
    (q := q) (R := R) γ d h hγ0 hγ1

lemma longCodeHighDegreeWeightedFourierMass_nonneg
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) :
    0 ≤ longCodeHighDegreeWeightedFourierMass (q := q) (R := R) ρ d h := by
  unfold longCodeHighDegreeWeightedFourierMass
  refine Finset.sum_nonneg ?_
  intro α hα
  refine mul_nonneg ?_ (Complex.normSq_nonneg _)
  exact pow_nonneg hρ0 _

/-- For `0 ≤ γ ≤ 1`, the high-degree weighted mass with weight `1 - γ` is at most
`e^{-γ d} Var h`. -/
lemma longCodeHighDegreeWeightedFourierMass_le_noteExp_mul_variance
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    longCodeHighDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h
      ≤ Real.exp (-γ * d) * longCodeVariance h := by
  have hρ0 : 0 ≤ 1 - γ := by linarith
  calc
    longCodeHighDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h
      ≤ Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => d < longCodeDegree (q := q) α)
          (fun α =>
            Real.exp (-γ * d) *
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          unfold longCodeHighDegreeWeightedFourierMass
          exact Finset.sum_le_sum (fun α hα => by
            have hαdeg : d < longCodeDegree (q := q) α := by
              simpa using hα
            have hpowle : (1 - γ) ^ longCodeDegree (q := q) α ≤ Real.exp (-γ * d) := by
              have hstep :=
                one_sub_pow_le_exp_neg_mul (γ := γ) hγ1 (longCodeDegree (q := q) α)
              have hexpmono : Real.exp (-γ * longCodeDegree (q := q) α) ≤ Real.exp (-γ * d) := by
                apply Real.exp_le_exp.mpr
                have hαdeg' : (d : ℝ) < longCodeDegree (q := q) α := by
                  exact_mod_cast hαdeg
                nlinarith
              exact le_trans hstep hexpmono
            exact mul_le_mul_of_nonneg_right hpowle (Complex.normSq_nonneg _))
    _ = Real.exp (-γ * d) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
          unfold longCodeHighDegreeFourierMass
          rw [← Finset.mul_sum]
    _ ≤ Real.exp (-γ * d) * longCodeVariance h := by
          gcongr
          exact longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h

/-- The noise stability `⟨h, T_{1-γ} h⟩` splits as the low-degree plus the high-degree weighted
Fourier mass. -/
theorem longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) (1 - γ) h)
      =
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h +
      longCodeHighDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h := by
  unfold longCodeLowDegreeWeightedFourierMass longCodeHighDegreeWeightedFourierMass
  rw [longCodeInner_eq_realFourierWeightedSum (q := q) (R := R) (ρ := 1 - γ) h]
  rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ)
      (p := fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)]
  simp

/-- For `0 ≤ γ ≤ 1`, `⟨h, T_{1-γ} h⟩ ≤ ∑_{|α| ≤ d} (1-γ)^{|α|} |ĥ(α)|² + e^{-γ d} Var h`. -/
theorem longCodeInner_le_lowDegreeWeightedFourierMass_add_expTail
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) (1 - γ) h)
      ≤
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h +
      Real.exp (-γ * d) * longCodeVariance h := by
  rw [longCodeInner_eq_lowDegreeWeightedFourierMass_add_highDegreeWeightedFourierMass
      (q := q) (R := R) γ d h]
  gcongr
  exact longCodeHighDegreeWeightedFourierMass_le_noteExp_mul_variance
    (q := q) (R := R) γ d h hγ0 hγ1

/-- The same bound as `longCodeInner_le_lowDegreeWeightedFourierMass_add_expTail`. -/
theorem longCodeInner_le_lowDegreeWeightedFourierMass_add_noteExpTail
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) (1 - γ) h)
      ≤
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h +
      Real.exp (-γ * d) * longCodeVariance h := by
  exact longCodeInner_le_lowDegreeWeightedFourierMass_add_expTail
    (q := q) (R := R) γ d h hγ0 hγ1

end

end
end UniqueGames
