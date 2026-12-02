import PCP.BSVW03.LowDegree.PlaneBivariate
import Probability.Average.Fubini

/-!
# Friedl–Sudan's bivariate low-degree analysis

This file follows Katalin Friedl and Madhu Sudan, *Some Improvements to Total Degree Tests*
(arXiv:1307.3975), Theorem 13 and its bivariate strengthening lemma: a family of row
polynomials and a family of column polynomials that mostly agree on the grid `F × F` are, apart
from a small fraction of rows and columns, the slices of one bivariate polynomial.

The theorems `friedlSudan_bivariate_strengthening` and `friedlSudan_mainBivariateStrengthening`
fix constants suitable for the strict-decrease argument of the low-degree analysis in
`PCP.GoldreichSudan.Codes.TruncatedFS`, which uses the second. Both keep the paper's order of
operations: assemble all rows and columns, apply the Polishchuk–Spielman bivariate theorem
(`PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem`, Theorem 6.15 of Ben-Sasson–Sudan,
whose proof is repaired in `PCP/BenSassonSudan/ERRATA.md` E148) to their joint grid, and only
then use univariate rigidity to upgrade point agreement to equality of whole row and column
polynomials.
-/

namespace PCP.GoldreichSudan
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## The pairwise-independent ruled surface -/

/-- The line chart of row `i` in Friedl--Sudan's ruled surface
`x + i*h₁ + j*h₂ + i*j*h₃`. -/
def friedlSudanRowChart {m : ℕ}
    (q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)))
    (i : F) : (Fin m → F) × (Fin m → F) :=
  (q.1.1 + i • q.1.2, q.2.1 + i • q.2.2)

/-- The line chart of column `j` in the same ruled surface. -/
def friedlSudanColumnChart {m : ℕ}
    (q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)))
    (j : F) : (Fin m → F) × (Fin m → F) :=
  (q.1.1 + j • q.2.1, q.1.2 + j • q.2.2)

/-- Swap the two ruled-surface directions, carrying columns to rows. -/
def friedlSudanSwapDirectionsEquiv {m : ℕ} :
    (((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F))) ≃
      (((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F))) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv := by rintro ⟨⟨x, h₁⟩, ⟨h₂, h₃⟩⟩; rfl
  right_inv := by rintro ⟨⟨x, h₂⟩, ⟨h₁, h₃⟩⟩; rfl

/-- Evaluation at two distinct row indices is a bijection from the four
surface parameters `(x,h₁,h₂,h₃)` to the two resulting line charts. -/
def friedlSudanRowPairEquiv {m : ℕ} (i₁ i₂ : F) (hi : i₁ ≠ i₂) :
    ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) ≃
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) where
  toFun q := (friedlSudanRowChart q i₁, friedlSudanRowChart q i₂)
  invFun q :=
    let db := (i₂ - i₁)⁻¹ • (q.2.1 - q.1.1)
    let dd := (i₂ - i₁)⁻¹ • (q.2.2 - q.1.2)
    ((q.1.1 - i₁ • db, db), (q.1.2 - i₁ • dd, dd))
  left_inv := by
    rintro ⟨⟨x, h₁⟩, ⟨h₂, h₃⟩⟩
    have hsub : i₂ - i₁ ≠ 0 := sub_ne_zero.mpr hi.symm
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      funext k <;> simp [friedlSudanRowChart] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨⟨b₁, d₁⟩, ⟨b₂, d₂⟩⟩
    have hsub : i₂ - i₁ ≠ 0 := sub_ne_zero.mpr hi.symm
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      funext k <;> simp [friedlSudanRowChart] <;> field_simp <;> ring

/-- Friedl–Sudan's pairwise-independence claim for distinct rows of the ruled surface used in
their main lemma. -/
theorem friedlSudan_rowCharts_pairwiseIndependent {m : ℕ}
    (i₁ i₂ : F) (hi : i₁ ≠ i₂)
    (E₁ E₂ : ((Fin m → F) × (Fin m → F)) → Prop) :
    eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        E₁ (friedlSudanRowChart q i₁) ∧ E₂ (friedlSudanRowChart q i₂)) =
      eventProb E₁ * eventProb E₂ := by
  classical
  rw [eventProb_equiv (friedlSudanRowPairEquiv i₁ i₂ hi)
    (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        E₁ (friedlSudanRowChart q i₁) ∧ E₂ (friedlSudanRowChart q i₂))
    (fun q => E₁ q.1 ∧ E₂ q.2) (fun _ => by rfl)]
  rw [eventProb_prod_eq_avg_right]
  have hfiber : ∀ a : (Fin m → F) × (Fin m → F),
      eventProb (fun b : (Fin m → F) × (Fin m → F) => E₁ a ∧ E₂ b) =
        (if E₁ a then (1 : ℝ) else 0) * eventProb E₂ := by
    intro a
    by_cases ha : E₁ a
    · simp [ha]
    · simp [ha, eventProb_false]
  calc
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
        eventProb (fun b : (Fin m → F) × (Fin m → F) => E₁ a ∧ E₂ b)) =
        Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
          (if E₁ a then (1 : ℝ) else 0) * eventProb E₂) := by
          exact Probability.avg_eq_of_const hfiber
    _ = eventProb E₁ * eventProb E₂ := by
          unfold eventProb Probability.avg
          rw [← Finset.sum_mul]
          ring

/-- The second-moment estimate used in Friedl--Sudan's equations (1)--(4).
A pairwise-independent family of `[0,1]`-valued variables with common mean
`μ` has the usual Chebyshev tail for its empirical average. -/
theorem friedlSudan_pairwiseAverage_tail
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    (X : I → Ω → ℝ) (μ t : ℝ)
    (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (hmean : ∀ i, Probability.avg (X i) = μ)
    (hpair : ∀ i j, i ≠ j →
      Probability.avg (fun ω => X i ω * X j ω) = μ ^ 2)
    (ht : 0 < t) :
    eventProb (fun ω => μ + t ≤ Probability.avg (fun i => X i ω)) ≤
      μ * (1 - μ) / ((Fintype.card I : ℝ) * t ^ 2) := by
  classical
  let q : ℝ := Fintype.card I
  let S : Ω → ℝ := fun ω => ∑ i : I, X i ω
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hqsub : ((Fintype.card I - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)]
    simp [q]
  have hdiag (i : I) : Probability.avg (fun ω => X i ω ^ 2) ≤ μ := by
    rw [← hmean i]
    apply Probability.avg_le_avg
    intro ω
    nlinarith [hX i ω]
  have hinner (i : I) :
      ∑ j : I, Probability.avg (fun ω => X i ω * X j ω) ≤
        (q - 1) * μ ^ 2 + μ := by
    calc
      ∑ j : I, Probability.avg (fun ω => X i ω * X j ω) =
          ∑ j ∈ (Finset.univ : Finset I).erase i,
              Probability.avg (fun ω => X i ω * X j ω) +
            Probability.avg (fun ω => X i ω ^ 2) := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
              congr 1
              apply Probability.avg_eq_of_const
              intro ω
              ring
      _ ≤ ∑ _j ∈ (Finset.univ : Finset I).erase i, μ ^ 2 + μ := by
        gcongr with j hj
        · exact le_of_eq (hpair i j (Ne.symm (Finset.ne_of_mem_erase hj)))
        · exact hdiag i
      _ = (q - 1) * μ ^ 2 + μ := by
        rw [Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        rw [← hqsub]
  have hsecond : Probability.avg (fun ω => S ω ^ 2) ≤
      q * ((q - 1) * μ ^ 2 + μ) := by
    have hexpand : Probability.avg (fun ω => S ω ^ 2) =
        ∑ i : I, ∑ j : I, Probability.avg (fun ω => X i ω * X j ω) := by
      calc
        Probability.avg (fun ω => S ω ^ 2) =
            Probability.avg (fun ω => ∑ i : I, ∑ j : I, X i ω * X j ω) := by
              apply Probability.avg_eq_of_const
              intro ω
              simp only [S]
              rw [pow_two, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
        _ = ∑ i : I, ∑ j : I,
            Probability.avg (fun ω => X i ω * X j ω) := by
              rw [Probability.avg_sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Probability.avg_sum_comm]
    rw [hexpand]
    calc
      ∑ i : I, ∑ j : I, Probability.avg (fun ω => X i ω * X j ω) ≤
          ∑ _i : I, ((q - 1) * μ ^ 2 + μ) :=
            Finset.sum_le_sum fun i _ => hinner i
      _ = q * ((q - 1) * μ ^ 2 + μ) := by
        simp [q, Finset.sum_const, nsmul_eq_mul]
        ring
  have hmeanS : Probability.avg S = q * μ := by
    change Probability.avg (fun ω => ∑ i : I, X i ω) = q * μ
    rw [Probability.avg_sum_comm]
    simp_rw [hmean]
    simp [q, Finset.sum_const, nsmul_eq_mul]
  have hvarianceIdentity :
      Probability.avg (fun ω => (S ω - q * μ) ^ 2) =
        Probability.avg (fun ω => S ω ^ 2) - (q * μ) ^ 2 := by
    calc
      Probability.avg (fun ω => (S ω - q * μ) ^ 2) =
          Probability.avg (fun ω => S ω ^ 2 - 2 * (q * μ) * S ω + (q * μ) ^ 2) := by
            apply Probability.avg_eq_of_const
            intro ω
            ring
      _ = Probability.avg (fun ω => S ω ^ 2) -
          2 * (q * μ) * Probability.avg S + (q * μ) ^ 2 := by
            rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left, Probability.avg_const]
      _ = Probability.avg (fun ω => S ω ^ 2) - (q * μ) ^ 2 := by
            rw [hmeanS]
            ring
  have hvariance : Probability.avg (fun ω => (S ω - q * μ) ^ 2) ≤
      q * μ * (1 - μ) := by
    rw [hvarianceIdentity]
    nlinarith [hsecond]
  change Probability.avg (fun ω =>
      if μ + t ≤ Probability.avg (fun i => X i ω) then (1 : ℝ) else 0) ≤ _
  calc
    Probability.avg (fun ω =>
        if μ + t ≤ Probability.avg (fun i => X i ω) then (1 : ℝ) else 0) ≤
        Probability.avg (fun ω =>
          if (q * t) ^ 2 ≤ (S ω - q * μ) ^ 2 then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro ω
      by_cases hbad : μ + t ≤ Probability.avg (fun i => X i ω)
      · have havg : Probability.avg (fun i => X i ω) = S ω / q := by
          rfl
        have hlinear : q * t ≤ S ω - q * μ := by
          rw [havg] at hbad
          have hscaled := (le_div_iff₀ hq).mp hbad
          nlinarith
        have hsquare : (q * t) ^ 2 ≤ (S ω - q * μ) ^ 2 := by
          nlinarith [mul_pos hq ht]
        simp [hbad, hsquare]
      · simp [hbad]
        split <;> norm_num
    _ ≤ Probability.avg (fun ω => (S ω - q * μ) ^ 2) / (q * t) ^ 2 :=
      Probability.avg_indicator_ge_le_div_avg _ (fun ω => sq_nonneg _) _
        (sq_pos_of_pos (mul_pos hq ht))
    _ ≤ q * μ * (1 - μ) / (q * t) ^ 2 := by
      exact div_le_div_of_nonneg_right hvariance (sq_nonneg _)
    _ = μ * (1 - μ) / ((Fintype.card I : ℝ) * t ^ 2) := by
      change q * μ * (1 - μ) / (q * t) ^ 2 = μ * (1 - μ) / (q * t ^ 2)
      field_simp [ne_of_gt hq]

/-- Friedl–Sudan's first concentration equation for the rows of the ruled surface, stated for an
arbitrary `[0,1]`-valued line statistic. -/
theorem friedlSudan_rowAverage_tail {m : ℕ}
    (g : ((Fin m → F) × (Fin m → F)) → ℝ) (μ t : ℝ)
    (hg : ∀ line, 0 ≤ g line ∧ g line ≤ 1)
    (hmean : Probability.avg g = μ) (ht : 0 < t) :
    eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        μ + t ≤ Probability.avg (fun i : F => g (friedlSudanRowChart q i))) ≤
      μ * (1 - μ) / ((Fintype.card F : ℝ) * t ^ 2) := by
  classical
  apply friedlSudan_pairwiseAverage_tail
      (X := fun i q => g (friedlSudanRowChart q i)) μ t
  · intro i q
    exact hg (friedlSudanRowChart q i)
  · intro i
    let e :
        (((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F))) ≃
          (((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F))) :=
      friedlSudanRowPairEquiv i (i + 1) (by simp)
    calc
      Probability.avg (fun q => g (friedlSudanRowChart q i)) =
          Probability.avg (fun q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g q.1) := by
            change Probability.avg (fun q => (fun p : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g p.1) (e q)) =
              Probability.avg (fun q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g q.1)
            exact Probability.avg_equiv e (fun q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g q.1)
      _ = Probability.avg g := Probability.avg_product_right_const g
      _ = μ := hmean
  · intro i j hij
    let e := friedlSudanRowPairEquiv (m := m) i j hij
    calc
      Probability.avg (fun q =>
          g (friedlSudanRowChart q i) * g (friedlSudanRowChart q j)) =
          Probability.avg (fun q :
            ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
              g q.1 * g q.2) := by
                change Probability.avg (fun q =>
                    (fun p : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g p.1 * g p.2) (e q)) =
                  Probability.avg (fun q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g q.1 * g q.2)
                exact Probability.avg_equiv e
                  (fun q : ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) => g q.1 * g q.2)
      _ = Probability.avg (fun a => Probability.avg (fun b => g a * g b)) :=
        Probability.avg_prod_eq_avg_avg (fun a b => g a * g b)
      _ = Probability.avg (fun a => g a * μ) := by
        apply Probability.avg_eq_of_const
        intro a
        rw [Probability.avg_mul_left, hmean]
      _ = μ ^ 2 := by
        rw [show Probability.avg (fun a => g a * μ) =
          Probability.avg (fun a => μ * g a) by
            apply Probability.avg_eq_of_const
            intro a
            ring]
        rw [Probability.avg_mul_left, hmean]
        ring
  · exact ht

/-- Friedl--Sudan's second concentration equation, obtained from the first by
the paper's swap of the two surface directions. -/
theorem friedlSudan_columnAverage_tail {m : ℕ}
    (g : ((Fin m → F) × (Fin m → F)) → ℝ) (μ t : ℝ)
    (hg : ∀ line, 0 ≤ g line ∧ g line ≤ 1)
    (hmean : Probability.avg g = μ) (ht : 0 < t) :
    eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        μ + t ≤ Probability.avg (fun j : F => g (friedlSudanColumnChart q j))) ≤
      μ * (1 - μ) / ((Fintype.card F : ℝ) * t ^ 2) := by
  rw [eventProb_equiv (friedlSudanSwapDirectionsEquiv (F := F) (m := m))
    (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        μ + t ≤ Probability.avg (fun j : F => g (friedlSudanColumnChart q j)))
    (fun q => μ + t ≤ Probability.avg (fun i : F => g (friedlSudanRowChart q i)))
    (fun _ => by rfl)]
  exact friedlSudan_rowAverage_tail g μ t hg hmean ht

/-- **Friedl–Sudan's strengthening lemma, fixed-constant form.**

If degree-`d` row and column polynomial families disagree on at most `1/16` of
their joint grid and `11*d ≤ |F|`, one bidegree-`(d,d)` polynomial agrees
identically with all but a `9/40` fraction of both families.  In particular,
both exceptional fractions are strictly below `1/4`, as required in the proof
of the strict-decrease lemma. -/
theorem friedlSudan_bivariate_strengthening
    (d : ℕ) (hd : 11 * d ≤ Fintype.card F)
    (row column : F → Polynomial F)
    (hrowdeg : ∀ i, (row i).natDegree ≤ d)
    (hcoldeg : ∀ j, (column j).natDegree ≤ d)
    (hdis : eventProb (fun p : F × F =>
      (row p.1).eval p.2 ≠ (column p.2).eval p.1) ≤ 1 / 16) :
    ∃ Q : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 Q ≤ d ∧
      MvPolynomial.degreeOf 1 Q ≤ d ∧
      eventProb (fun i : F => ¬ ∀ j : F,
        (row i).eval j = MvPolynomial.eval ![i, j] Q) ≤ 9 / 40 ∧
      eventProb (fun j : F => ¬ ∀ i : F,
        (column j).eval i = MvPolynomial.eval ![i, j] Q) ≤ 9 / 40 := by
  classical
  let R := PCP.BSVW03.colAssembly column
  let C := PCP.BSVW03.rowAssembly row
  have hR₀ : MvPolynomial.degreeOf 0 R ≤ d :=
    PCP.BSVW03.degreeOf_colAssembly_fst_le hcoldeg
  have hC₁ : MvPolynomial.degreeOf 1 C ≤ d :=
    PCP.BSVW03.degreeOf_rowAssembly_snd_le hrowdeg
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F :=
    Finset.card_univ
  have hdis' : eventProb (fun p :
      {a : F // a ∈ (Finset.univ : Finset F)} ×
        {b : F // b ∈ (Finset.univ : Finset F)} =>
      PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
        PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p) <
      (3 / 10 : ℝ) ^ 2 := by
    rw [Probability.eventProb_equiv (PCP.BSVW03.planeCoordEquiv F) _
      (fun p : F × F => (column p.2).eval p.1 ≠ (row p.1).eval p.2)
      (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, R, C])]
    have hdisSymm :
        eventProb (fun p : F × F => (column p.2).eval p.1 ≠ (row p.1).eval p.2) =
          eventProb (fun p : F × F => (row p.1).eval p.2 ≠ (column p.2).eval p.1) := by
      apply congrArg eventProb
      funext p
      exact propext ne_comm
    rw [hdisSymm]
    norm_num
    linarith
  have hthreshold :
      2 * ((d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
        (d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) + 3 / 10) < 1 := by
    rw [hcard]
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hdreal : (11 : ℝ) * d ≤ Fintype.card F := by
      exact_mod_cast hd
    have hratio : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 11 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    nlinarith
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ :=
    PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem
      (Finset.univ : Finset F) Finset.univ Finset.univ_nonempty Finset.univ_nonempty
      d d (3 / 10) R C hR₀ hC₁ (by norm_num) hdis' hthreshold
  have hQgrid : eventProb (fun p : F × F =>
      (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
        (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) < 9 / 50 := by
    have htrans :
        eventProb (fun p :
          {a : F // a ∈ (Finset.univ : Finset F)} ×
            {b : F // b ∈ (Finset.univ : Finset F)} =>
          PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
              PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p ∨
            PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p ≠
              PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p) =
          eventProb (fun p : F × F =>
            (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
              (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) :=
      Probability.eventProb_equiv (PCP.BSVW03.planeCoordEquiv F) _ _
        (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, R, C])
    rw [← htrans]
    norm_num at hQ ⊢
    exact hQ
  have hrowPoint : eventProb (fun p : F × F =>
      (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 9 / 50 :=
    le_trans (eventProb_mono fun _ h => Or.inr h) (le_of_lt hQgrid)
  have hcolPoint : eventProb (fun p : F × F =>
      (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 9 / 50 :=
    le_trans (eventProb_mono fun _ h => Or.inl h) (le_of_lt hQgrid)
  have hd5 : 5 * d ≤ Fintype.card F := by omega
  refine ⟨Q, hQ₀, hQ₁, ?_, ?_⟩
  · have hbad := PCP.BSVW03.eventProb_badRow_le hd5
      (fun i j => (row i).eval j) Q hQ₁
      (fun i => ⟨row i, hrowdeg i, fun j => rfl⟩) hrowPoint
    norm_num at hbad ⊢
    exact hbad
  · have hbad := PCP.BSVW03.eventProb_badColumn_le hd5
      (fun i j => (column j).eval i) Q hQ₀
      (fun j => ⟨column j, hcoldeg j, fun i => rfl⟩) hcolPoint
    norm_num at hbad ⊢
    exact hbad

/-- **Friedl–Sudan's strengthening lemma, final row/column count.**

Once a common bivariate polynomial `Q` has been found, count disagreements on
the two disjoint rectangles `bad rows × good columns` and
`good rows × bad columns`.  A bad degree-`d` slice can agree with the
corresponding slice of `Q` at at most `d` field points. -/
theorem friedlSudan_badSlices_counting
    (d : ℕ) (row column : F → Polynomial F)
    (Q : MvPolynomial (Fin 2) F)
    (hrowdeg : ∀ i, (row i).natDegree ≤ d)
    (hcoldeg : ∀ j, (column j).natDegree ≤ d)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ d)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d) :
    let badRow := fun i : F => ¬ ∀ j : F,
      (row i).eval j = MvPolynomial.eval ![i, j] Q
    let badColumn := fun j : F => ¬ ∀ i : F,
      (column j).eval i = MvPolynomial.eval ![i, j] Q
    eventProb badRow *
          (1 - eventProb badColumn - (d : ℝ) / Fintype.card F) +
        eventProb badColumn *
          (1 - eventProb badRow - (d : ℝ) / Fintype.card F) ≤
      eventProb (fun p : F × F =>
        (row p.1).eval p.2 ≠ (column p.2).eval p.1) := by
  classical
  dsimp only
  let badRow := fun i : F => ¬ ∀ j : F,
    (row i).eval j = MvPolynomial.eval ![i, j] Q
  let badColumn := fun j : F => ¬ ∀ i : F,
    (column j).eval i = MvPolynomial.eval ![i, j] Q
  let mismatch := fun p : F × F =>
    (row p.1).eval p.2 ≠ (column p.2).eval p.1
  let rowRectangle := fun p : F × F =>
    badRow p.1 ∧ ¬ badColumn p.2 ∧ mismatch p
  let columnRectangle := fun p : F × F =>
    badColumn p.2 ∧ ¬ badRow p.1 ∧ mismatch p
  let ρ : ℝ := (d : ℝ) / Fintype.card F
  have hrowAgreement (i : F) (hi : badRow i) :
      eventProb (fun j : F =>
        (row i).eval j = MvPolynomial.eval ![i, j] Q) ≤ ρ := by
    have hne : row i ≠ PCP.BSVW03.sliceSnd Q i := by
      intro heq
      apply hi
      intro j
      rw [heq, PCP.BSVW03.eval_sliceSnd]
    simpa [ρ, PCP.BSVW03.eval_sliceSnd] using
      (PCP.BSVW03.eventProb_eval_eq_le_of_ne (hrowdeg i)
        ((PCP.BSVW03.natDegree_sliceSnd_le Q i).trans hQ₁) hne)
  have hcolumnAgreement (j : F) (hj : badColumn j) :
      eventProb (fun i : F =>
        (column j).eval i = MvPolynomial.eval ![i, j] Q) ≤ ρ := by
    have hne : column j ≠ PCP.BSVW03.sliceFst Q j := by
      intro heq
      apply hj
      intro i
      rw [heq, PCP.BSVW03.eval_sliceFst]
    simpa [ρ, PCP.BSVW03.eval_sliceFst] using
      (PCP.BSVW03.eventProb_eval_eq_le_of_ne (hcoldeg j)
        ((PCP.BSVW03.natDegree_sliceFst_le Q j).trans hQ₀) hne)
  have hrowFiber (i : F) :
      Probability.propIndicator (badRow i) *
          (1 - eventProb badColumn - ρ) ≤
        eventProb (fun j : F => rowRectangle (i, j)) := by
    by_cases hi : badRow i
    · have hagree := hrowAgreement i hi
      have hor := Probability.eventProb_or_le badColumn (fun j : F =>
        (row i).eval j = MvPolynomial.eval ![i, j] Q)
      have hnot := Probability.eventProb_not_eq_one_sub (fun j : F =>
        badColumn j ∨ (row i).eval j = MvPolynomial.eval ![i, j] Q)
      have hmono : eventProb (fun j : F =>
          ¬ (badColumn j ∨
            (row i).eval j = MvPolynomial.eval ![i, j] Q)) ≤
          eventProb (fun j : F => rowRectangle (i, j)) := by
        apply Probability.eventProb_mono
        intro j hj
        rcases not_or.mp hj with ⟨hjColumn, hjRow⟩
        refine ⟨hi, hjColumn, ?_⟩
        intro heq
        have hgoodColumn : ∀ k : F,
            (column j).eval k = MvPolynomial.eval ![k, j] Q :=
          not_not.mp hjColumn
        exact hjRow (heq.trans (hgoodColumn i))
      simp only [Probability.propIndicator, hi, ite_true, one_mul]
      rw [hnot] at hmono
      linarith
    · simp [Probability.propIndicator, hi, Probability.eventProb_nonneg]
  have hcolumnFiber (j : F) :
      Probability.propIndicator (badColumn j) *
          (1 - eventProb badRow - ρ) ≤
        eventProb (fun i : F => columnRectangle (i, j)) := by
    by_cases hj : badColumn j
    · have hagree := hcolumnAgreement j hj
      have hor := Probability.eventProb_or_le badRow (fun i : F =>
        (column j).eval i = MvPolynomial.eval ![i, j] Q)
      have hnot := Probability.eventProb_not_eq_one_sub (fun i : F =>
        badRow i ∨ (column j).eval i = MvPolynomial.eval ![i, j] Q)
      have hmono : eventProb (fun i : F =>
          ¬ (badRow i ∨
            (column j).eval i = MvPolynomial.eval ![i, j] Q)) ≤
          eventProb (fun i : F => columnRectangle (i, j)) := by
        apply Probability.eventProb_mono
        intro i hi
        rcases not_or.mp hi with ⟨hiRow, hiColumn⟩
        refine ⟨hj, hiRow, ?_⟩
        intro heq
        have hgoodRow : ∀ k : F,
            (row i).eval k = MvPolynomial.eval ![i, k] Q :=
          not_not.mp hiRow
        exact hiColumn (heq.symm.trans (hgoodRow j))
      simp only [Probability.propIndicator, hj, ite_true, one_mul]
      rw [hnot] at hmono
      linarith
    · simp [Probability.propIndicator, hj, Probability.eventProb_nonneg]
  have hrowRectangle :
      eventProb badRow * (1 - eventProb badColumn - ρ) ≤
        eventProb rowRectangle := by
    rw [PCP.BSVW03.eventProb_eq_avg_propIndicator]
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun i : F => Probability.propIndicator (badRow i)) *
            (1 - eventProb badColumn - ρ) =
          Probability.avg (fun i : F => Probability.propIndicator (badRow i) *
            (1 - eventProb badColumn - ρ)) := by
              calc
                _ = (1 - eventProb badColumn - ρ) *
                    Probability.avg (fun i : F => Probability.propIndicator (badRow i)) := by ring
                _ = Probability.avg (fun i : F =>
                    (1 - eventProb badColumn - ρ) *
                      Probability.propIndicator (badRow i)) :=
                  (Probability.avg_mul_left _ _).symm
                _ = _ := Probability.avg_eq_of_const (fun i => by ring)
      _ ≤ Probability.avg (fun i : F => eventProb (fun j : F => rowRectangle (i, j))) :=
        Probability.avg_le_avg hrowFiber
  have hcolumnRectangle :
      eventProb badColumn * (1 - eventProb badRow - ρ) ≤
        eventProb columnRectangle := by
    rw [PCP.BSVW03.eventProb_eq_avg_propIndicator]
    rw [Probability.eventProb_prod_eq_avg_left]
    calc
      Probability.avg (fun j : F => Probability.propIndicator (badColumn j)) *
            (1 - eventProb badRow - ρ) =
          Probability.avg (fun j : F => Probability.propIndicator (badColumn j) *
            (1 - eventProb badRow - ρ)) := by
              calc
                _ = (1 - eventProb badRow - ρ) *
                    Probability.avg (fun j : F => Probability.propIndicator (badColumn j)) := by ring
                _ = Probability.avg (fun j : F =>
                    (1 - eventProb badRow - ρ) *
                      Probability.propIndicator (badColumn j)) :=
                  (Probability.avg_mul_left _ _).symm
                _ = _ := Probability.avg_eq_of_const (fun j => by ring)
      _ ≤ Probability.avg (fun j : F => eventProb (fun i : F => columnRectangle (i, j))) :=
        Probability.avg_le_avg hcolumnFiber
  have hrectangles :
      eventProb rowRectangle + eventProb columnRectangle ≤
        eventProb mismatch := by
    have hdisjoint : ∀ p : F × F,
        ¬ (rowRectangle p ∧ columnRectangle p) := by
      intro p hp
      exact hp.2.2.1 hp.1.1
    have hor : eventProb rowRectangle + eventProb columnRectangle =
        eventProb (fun p : F × F => rowRectangle p ∨ columnRectangle p) := by
      unfold eventProb
      rw [← Probability.avg_add]
      apply Probability.avg_eq_of_const
      intro p
      by_cases hr : rowRectangle p <;>
        by_cases hc : columnRectangle p <;> simp [hr, hc]
      exact (hdisjoint p ⟨hr, hc⟩).elim
    rw [hor]
    apply Probability.eventProb_mono
    intro p hp
    exact hp.elim (fun h => h.2.2) (fun h => h.2.2)
  linarith

/-- The numerical step that closes Friedl–Sudan's bad-slice count. The preliminary `< 9/16`
bounds rule out the large root of the quadratic counting inequality, leaving the required
`< 1/4` bound. -/
theorem friedlSudan_badSlice_endpoint_one {x y ρ z : ℝ}
    (hy₀ : 0 ≤ y)
    (hx : x < 9 / 16) (hy : y < 9 / 16)
    (hρ : ρ ≤ 1 / 65)
    (hcount : x * (1 - y - ρ) + y * (1 - x - ρ) ≤ z)
    (hz : z < 3 / 16) :
    x < 1 / 4 := by
  by_contra hxQuarter
  have hxQuarter' : 1 / 4 ≤ x := le_of_not_gt hxQuarter
  have hlower : 3 / 16 < x * (1 - y - ρ) + y * (1 - x - ρ) := by
    by_cases hslope : 0 ≤ 1 - ρ - 2 * y
    · have hfirst : 0 ≤ (x - 1 / 4) * (1 - ρ - 2 * y) :=
        mul_nonneg (sub_nonneg.mpr hxQuarter') hslope
      have hsecondSlope : 0 ≤ 1 - ρ - 2 * (1 / 4 : ℝ) := by
        nlinarith
      have hsecond : 0 ≤ y * (1 - ρ - 2 * (1 / 4 : ℝ)) :=
        mul_nonneg hy₀ hsecondSlope
      nlinarith
    · have hslope' : 1 - ρ - 2 * y < 0 := lt_of_not_ge hslope
      have hxTop : x - 9 / 16 < 0 := by linarith
      have hyTop : y - 9 / 16 < 0 := by linarith
      have hfirst : 0 ≤ (x - 9 / 16) * (1 - ρ - 2 * y) :=
        mul_nonneg_of_nonpos_of_nonpos (le_of_lt hxTop) (le_of_lt hslope')
      have hsecondSlope : 1 - ρ - 2 * (9 / 16 : ℝ) < 0 := by
        nlinarith
      have hsecond : 0 ≤ (y - 9 / 16) *
          (1 - ρ - 2 * (9 / 16 : ℝ)) :=
        mul_nonneg_of_nonpos_of_nonpos (le_of_lt hyTop) (le_of_lt hsecondSlope)
      nlinarith
  linarith

/-- **Friedl–Sudan's best-fit overlap step, left implicit in the paper.**

If a degree-`d` candidate fails on less than `11/32` of a field word and
`best` is at least as good a fit, then the two polynomials are equal once
`65*d ≤ |F|`.  Indeed, both agree with the word on enough points that they
agree with each other on far more than `d` points. -/
theorem friedlSudan_bestFit_eq_candidate
    (d : ℕ) (hd : 65 * d ≤ Fintype.card F)
    (word : F → F) (best candidate : Polynomial F)
    (hbestDegree : best.natDegree ≤ d)
    (hcandidateDegree : candidate.natDegree ≤ d)
    (hbest : eventProb (fun t : F => best.eval t ≠ word t) ≤
      eventProb (fun t : F => candidate.eval t ≠ word t))
    (hcandidate : eventProb (fun t : F => candidate.eval t ≠ word t) < 11 / 32) :
    best = candidate := by
  by_contra hne
  have hagree := PCP.BSVW03.eventProb_eval_eq_le_of_ne
    hbestDegree hcandidateDegree hne
  have hratio : (d : ℝ) / Fintype.card F ≤ 1 / 65 := by
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    have hdreal : (65 : ℝ) * d ≤ Fintype.card F := by
      exact_mod_cast hd
    nlinarith
  have hmismatch : eventProb (fun t : F => best.eval t ≠ candidate.eval t) < 22 / 32 := by
    have hmono : eventProb (fun t : F => best.eval t ≠ candidate.eval t) ≤
        eventProb (fun t : F =>
          best.eval t ≠ word t ∨ candidate.eval t ≠ word t) := by
      apply eventProb_mono
      intro t hneValue
      by_cases hb : best.eval t = word t
      · exact Or.inr fun hc => hneValue (hb.trans hc.symm)
      · exact Or.inl hb
    have hor := eventProb_or_le
      (fun t : F => best.eval t ≠ word t)
      (fun t : F => candidate.eval t ≠ word t)
    linarith
  have hcomplement := eventProb_not_eq_one_sub
    (fun t : F => best.eval t = candidate.eval t)
  linarith

/-- The fixed-constant form of Friedl–Sudan's bivariate step used by the strict-decrease
argument. This matches the `< 3/16` mismatch supplied by equations (1)–(2) at `ε = 1/16`. The
preliminary `< 9/16` exceptional-slice bound selects the smaller root of the paper's final
counting inequality, which then sharpens both exceptional fractions below `1/4`. -/
theorem friedlSudan_mainBivariateStrengthening
    (d : ℕ) (hd : 65 * d ≤ Fintype.card F)
    (row column : F → Polynomial F)
    (hrowdeg : ∀ i, (row i).natDegree ≤ d)
    (hcoldeg : ∀ j, (column j).natDegree ≤ d)
    (hdis : eventProb (fun p : F × F =>
      (row p.1).eval p.2 ≠ (column p.2).eval p.1) < 3 / 16) :
    ∃ Q : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 Q ≤ d ∧
      MvPolynomial.degreeOf 1 Q ≤ d ∧
      eventProb (fun i : F => ¬ ∀ j : F,
        (row i).eval j = MvPolynomial.eval ![i, j] Q) < 1 / 4 ∧
      eventProb (fun j : F => ¬ ∀ i : F,
        (column j).eval i = MvPolynomial.eval ![i, j] Q) < 1 / 4 := by
  classical
  let R := PCP.BSVW03.colAssembly column
  let C := PCP.BSVW03.rowAssembly row
  have hR₀ : MvPolynomial.degreeOf 0 R ≤ d :=
    PCP.BSVW03.degreeOf_colAssembly_fst_le hcoldeg
  have hC₁ : MvPolynomial.degreeOf 1 C ≤ d :=
    PCP.BSVW03.degreeOf_rowAssembly_snd_le hrowdeg
  have hcard : ((Finset.univ : Finset F)).card = Fintype.card F :=
    Finset.card_univ
  have hdis' : eventProb (fun p :
      {a : F // a ∈ (Finset.univ : Finset F)} ×
        {b : F // b ∈ (Finset.univ : Finset F)} =>
      PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
        PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p) <
      (15 / 32 : ℝ) ^ 2 := by
    rw [Probability.eventProb_equiv (PCP.BSVW03.planeCoordEquiv F) _
      (fun p : F × F => (column p.2).eval p.1 ≠ (row p.1).eval p.2)
      (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, R, C])]
    have hdisSymm :
        eventProb (fun p : F × F => (column p.2).eval p.1 ≠ (row p.1).eval p.2) =
          eventProb (fun p : F × F => (row p.1).eval p.2 ≠ (column p.2).eval p.1) := by
      apply congrArg eventProb
      funext p
      exact propext ne_comm
    rw [hdisSymm]
    norm_num
    linarith
  have hthreshold :
      2 * ((d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) +
        (d : ℝ) / (((Finset.univ : Finset F)).card : ℝ) + 15 / 32) < 1 := by
    rw [hcard]
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hdreal : (65 : ℝ) * d ≤ Fintype.card F := by
      exact_mod_cast hd
    have hratio : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 65 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    nlinarith
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ :=
    PCP.BenSassonSudan.polishchukSpielman_bivariateTheorem
      (Finset.univ : Finset F) Finset.univ Finset.univ_nonempty Finset.univ_nonempty
      d d (15 / 32) R C hR₀ hC₁ (by norm_num) hdis' hthreshold
  have hQgrid : eventProb (fun p : F × F =>
      (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
        (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) < 225 / 512 := by
    have htrans :
        eventProb (fun p :
          {a : F // a ∈ (Finset.univ : Finset F)} ×
            {b : F // b ∈ (Finset.univ : Finset F)} =>
          PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ R p ≠
              PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p ∨
            PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ C p ≠
              PCP.BenSassonSudan.psBivariateEval (Finset.univ : Finset F) Finset.univ Q p) =
          eventProb (fun p : F × F =>
            (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q ∨
              (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) :=
      Probability.eventProb_equiv (PCP.BSVW03.planeCoordEquiv F) _ _
        (fun p => by simp [PCP.BenSassonSudan.psBivariateEval, R, C])
    rw [← htrans]
    norm_num at hQ ⊢
    exact hQ
  have hrowPoint : eventProb (fun p : F × F =>
      (row p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 225 / 512 :=
    le_trans (eventProb_mono fun _ h => Or.inr h) (le_of_lt hQgrid)
  have hcolPoint : eventProb (fun p : F × F =>
      (column p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] Q) ≤ 225 / 512 :=
    le_trans (eventProb_mono fun _ h => Or.inl h) (le_of_lt hQgrid)
  have hd5 : 5 * d ≤ Fintype.card F := by omega
  let x : ℝ := eventProb (fun i : F => ¬ ∀ j : F,
    (row i).eval j = MvPolynomial.eval ![i, j] Q)
  let y : ℝ := eventProb (fun j : F => ¬ ∀ i : F,
    (column j).eval i = MvPolynomial.eval ![i, j] Q)
  let ρ : ℝ := (d : ℝ) / Fintype.card F
  let z : ℝ := eventProb (fun p : F × F =>
    (row p.1).eval p.2 ≠ (column p.2).eval p.1)
  have hx : x < 9 / 16 := by
    have hbad := PCP.BSVW03.eventProb_badRow_le hd5
      (fun i j => (row i).eval j) Q hQ₁
      (fun i => ⟨row i, hrowdeg i, fun j => rfl⟩) hrowPoint
    change x < 9 / 16
    dsimp only [x]
    norm_num at hbad ⊢
    linarith
  have hy : y < 9 / 16 := by
    have hbad := PCP.BSVW03.eventProb_badColumn_le hd5
      (fun i j => (column j).eval i) Q hQ₀
      (fun j => ⟨column j, hcoldeg j, fun i => rfl⟩) hcolPoint
    change y < 9 / 16
    dsimp only [y]
    norm_num at hbad ⊢
    linarith
  have hcount : x * (1 - y - ρ) + y * (1 - x - ρ) ≤ z := by
    dsimp only [x, y, ρ, z]
    exact friedlSudan_badSlices_counting d row column Q
      hrowdeg hcoldeg hQ₀ hQ₁
  have hratio : ρ ≤ 1 / 65 := by
    have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    dsimp only [ρ]
    rw [div_le_iff₀ hpos]
    have hdreal : (65 : ℝ) * d ≤ Fintype.card F := by
      exact_mod_cast hd
    nlinarith
  have hxNonneg : 0 ≤ x := by dsimp only [x]; exact eventProb_nonneg _
  have hyNonneg : 0 ≤ y := by dsimp only [y]; exact eventProb_nonneg _
  have hz : z < 3 / 16 := by dsimp only [z]; exact hdis
  have hxQuarter : x < 1 / 4 :=
    friedlSudan_badSlice_endpoint_one hyNonneg hx hy hratio hcount hz
  have hcountSwap : y * (1 - x - ρ) + x * (1 - y - ρ) ≤ z := by
    calc
      y * (1 - x - ρ) + x * (1 - y - ρ) =
          x * (1 - y - ρ) + y * (1 - x - ρ) := by ring
      _ ≤ z := hcount
  have hyQuarter : y < 1 / 4 :=
    friedlSudan_badSlice_endpoint_one hxNonneg hy hx hratio hcountSwap hz
  refine ⟨Q, hQ₀, hQ₁, ?_, ?_⟩
  · exact hxQuarter
  · exact hyQuarter

end

end
end PCP.GoldreichSudan

