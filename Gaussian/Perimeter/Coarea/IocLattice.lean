import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.DistributionalDerivative
import Gaussian.Perimeter.SuperlevelSets
import Gaussian.Perimeter.SmoothDuality
import Gaussian.Calculus.Gradient.Continuity
import Gaussian.Perimeter.Coarea.SmoothGrowth
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Perimeter.Coarea.Superlevel
import Gaussian.Perimeter.SmoothStep
import Gaussian.Perimeter.Coarea.StrictStep
import Gaussian.BakryLedoux.ChainRule
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Gaussian.Perimeter.Coarea.BoundarySelection

/-! # Coarea identities on `(0, 1]`: strict versus closed superlevel sets

For `u : ℝⁿ → [0, 1]`, this file relates the Gaussian perimeters of the strict superlevel sets
`superlevelSet u t = {u > t}` and the closed superlevel sets `superlevelSetGE u t = {u ≥ t}`,
integrated over `t ∈ (0, 1]`, to `∫ |∇u| dγ`. It converts between the various measurability,
a.e.-finiteness, integrability and duality hypotheses under which the coarea inequalities and the
coarea identity `∫₀¹ Per_γ({u ≥ t}) dt = ∫ |∇u| dγ` are proved. The structure
`StrictCoareaIocInputs` collects the hypotheses on the strict superlevel sets used in
`Gaussian.Perimeter.Coarea.Basic`.
-/

namespace Gaussian

open scoped BigOperators _root_.MeasureTheory
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/--
For measurable `u` whose strict superlevel perimeters are a.e. finite and integrable on `(0, 1]`,
there is a sequence of test fields `Fseq` such that for every `ε > 0` some single `Fseq k`
satisfies `∫₀¹ Per_γ({u > t}) dt - ε ≤ |∫₀¹ BF({u > t}, Fseq k) dt|`, where `BF` is
`gaussianBoundaryFunctional`.

The hypothesis `hupgradeRep` is a strong universal assumption about sequences `Fseq` that
represent every strict superlevel perimeter as `sSup_k |BF({u > t}, Fseq k)|`: for such a
sequence, any lower bound `S - ε` on a finite sum `∑_{j ≤ N} ∫ |BF({u > t}, Fseq j)| dt` must also
hold for a single `|∫ BF({u > t}, Fseq k) dt|`, with the absolute value outside the integral. It
is weaker than the hypothesis of
`strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgrade`, which asks
for the same implication for all sequences.
-/
theorem strictCoareaIoc_hdualCountExists_of_countable_rep_strictFiniteInputs_and_upgradeRep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hupgradeRep :
      ∀ (Fseq : ℕ → GaussianTestField n),
        (∀ t : ℝ,
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
            sSup
              (Set.range fun k : ℕ =>
                ENNReal.ofReal
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|)) →
        ∀ (ε : ℝ), 0 < ε →
          ∀ S : ℝ, ∀ N : ℕ,
            S - ε ≤
              Finset.sum (Finset.range (N + 1)) (fun j =>
                ∫ t in Set.Ioc (0 : ℝ) 1,
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) →
            ∃ k : ℕ,
              S - ε ≤
                |∫ t in Set.Ioc (0 : ℝ) 1,
                  gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ k : ℕ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
            |∫ t in Set.Ioc (0 : ℝ) 1,
              gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  rcases exists_countable_superlevel_rep_of_measurable (n := n) (u := u) hu_meas with ⟨Fseq, hrep⟩
  have hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    intro k
    exact measurable_boundaryFunctional_superlevelSet
      (n := n) (u := u) (F := Fseq k) hu_meas
  have hglobalData :
      ∀ ε > 0,
        ∃ S : ℝ,
          (∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤ S ∧
          ∃ N : ℕ,
            S - ε ≤
              Finset.sum (Finset.range (N + 1)) (fun j =>
                ∫ t in Set.Ioc (0 : ℝ) 1,
                  |gaussianBoundaryFunctional (n := n)
                      (A := superlevelSet (n := n) u t)
                      (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
    intro ε hε
    exact exists_selectedProfileGlobalizationData_of_countable_rep
      (n := n) (u := u) hu_meas Fseq hmeasBoundary hrep hfin_ae hint ε hε
  refine ⟨Fseq, ?_⟩
  intro ε hε
  rcases hglobalData (ε / 2) (by positivity) with ⟨S, hSleft, N, hSsum⟩
  rcases hupgradeRep Fseq hrep (ε / 2) (by positivity) S N hSsum with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  linarith

/--
Let `Fseq` be a sequence of test fields representing every strict superlevel perimeter of `u` as
`sSup_k |BF({u > t}, Fseq k)|`, and suppose these perimeters are a.e. finite and integrable on
`(0, 1]`. Then for every `ε > 0` there is `N` with
`∫₀¹ Per_γ({u > t}) dt - ε ≤ ∑_{j=0}^N ∫₀¹ |BF({u > t}, Fseq j)| dt`.
-/
lemma exists_finiteSum_absBoundaryFunctional_sub_le_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ,
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
        Finset.sum (Finset.range (N + 1)) (fun j =>
          ∫ t in Set.Ioc (0 : ℝ) 1,
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
  rcases exists_measurable_selected_boundaryFunctionalIndex_integral_sub_le_of_countable_rep
      (n := n) (u := u) Fseq hmeasBoundary hrep hfin_ae hint (ε := ε / 2) (hε := by linarith)
      with ⟨k, hk_meas, hsel_int, hsub_int⟩
  let g : ℝ → ℝ := fun t =>
    |gaussianBoundaryFunctional (n := n)
        (A := superlevelSet (n := n) u t)
        (F := ((Fseq (k t)) : (Fin n → ℝ) → (Fin n → ℝ)))|
  have hg_int :
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [g] using hsel_int
  rcases exists_nat_integral_truncByIndex_sub_le
      (k := k) hk_meas (g := g) hg_int (ε := ε / 2) (hε := by linarith) with ⟨N, hN⟩
  have htrunc_le :
      (∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0)) ≤
        Finset.sum (Finset.range (N + 1)) (fun j =>
          ∫ t in Set.Ioc (0 : ℝ) 1,
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|) := by
    simpa [g] using
      integral_truncSelectedIndex_le_sum_integral_abs_boundaryFunctional_of_measurable
        (n := n) (u := u) hu_meas Fseq k hk_meas N
  have hstep :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (if k t ≤ N then g t else 0)) := by
    linarith [hsub_int, hN]
  exact ⟨N, le_trans hstep htrunc_le⟩

/--
If `A ≤ ∑_{i ∈ s} a i` over a nonempty finset `s`, then some `a i` is at least the average
`A / card s`.
-/
lemma exists_mem_ge_of_le_finset_sum
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ)
    {A : ℝ}
    (hA : A ≤ Finset.sum s a) :
    ∃ i ∈ s, A / (s.card : ℝ) ≤ a i := by
  have hs_card_pos : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  by_cases hAll : ∀ i ∈ s, a i < A / (s.card : ℝ)
  · have hsum_lt :
      (Finset.sum s a) < Finset.sum s (fun _i => A / (s.card : ℝ)) := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro i hi
        exact le_of_lt (hAll i hi)
      · rcases hs with ⟨i, hi⟩
        exact ⟨i, hi, hAll i hi⟩
    have hsum_const :
        Finset.sum s (fun _i => A / (s.card : ℝ)) = A := by
      calc
        Finset.sum s (fun _i => A / (s.card : ℝ))
            = (s.card : ℝ) * (A / (s.card : ℝ)) := by simp
        _ = A := by
            field_simp [hs_card_pos.ne']
    have hlt : Finset.sum s a < A := by
      simpa [hsum_const] using hsum_lt
    exact (not_lt_of_ge hA hlt).elim
  · push Not at hAll
    rcases hAll with ⟨i, hi_mem, hi_ge⟩
    exact ⟨i, hi_mem, hi_ge⟩

/--
Under the hypotheses of `exists_finiteSum_absBoundaryFunctional_sub_le_of_countable_rep`, for
every `ε > 0` there are `N` and `j ≤ N` with
`(∫₀¹ Per_γ({u > t}) dt - ε) / (N + 1) ≤ ∫₀¹ |BF({u > t}, Fseq j)| dt`.
-/
lemma exists_index_absBoundaryFunctional_integral_large_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ j ∈ Finset.range (N + 1),
      ((∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε) /
          (N + 1 : ℝ) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          |gaussianBoundaryFunctional (n := n)
              (A := superlevelSet (n := n) u t)
              (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  rcases exists_finiteSum_absBoundaryFunctional_sub_le_of_countable_rep
      (n := n) (u := u) hu_meas Fseq hmeasBoundary hrep hfin_ae hint hε with ⟨N, hN⟩
  let s : Finset ℕ := Finset.range (N + 1)
  let a : ℕ → ℝ := fun j =>
    ∫ t in Set.Ioc (0 : ℝ) 1,
      |gaussianBoundaryFunctional (n := n)
          (A := superlevelSet (n := n) u t)
          (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))|
  have hs_ne : s.Nonempty := by
    simp [s]
  rcases exists_mem_ge_of_le_finset_sum (s := s) hs_ne (a := a) (A := (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε) hN with ⟨j, hj, hjge⟩
  refine ⟨N, j, ?_, ?_⟩
  · simpa [s] using hj
  · simpa [s, a] using hjge

/--
The conclusion of `exists_index_absBoundaryFunctional_integral_large_of_countable_rep`, stated
for all `ε > 0` at once: one index `j ≤ N` controls the integrated strict superlevel perimeter up
to the averaging factor `1 / (N + 1)`.
-/
lemma strictCoareaIoc_hdualCountAvg_of_countable_rep
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (Fseq : ℕ → GaussianTestField n)
    (hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))))
    (hrep :
      ∀ t : ℝ,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) =
          sSup
            (Set.range fun k : ℕ =>
              ENNReal.ofReal
                |gaussianBoundaryFunctional (n := n)
                    (A := superlevelSet (n := n) u t)
                    (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))|))
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∀ ε > 0,
      ∃ N : ℕ, ∃ j ∈ Finset.range (N + 1),
        ((∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε) /
            (N + 1 : ℝ) ≤
          ∫ t in Set.Ioc (0 : ℝ) 1,
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  intro ε hε
  exact exists_index_absBoundaryFunctional_integral_large_of_countable_rep
    (n := n) (u := u) hu_meas Fseq hmeasBoundary hrep hfin_ae hint hε

/--
For measurable `u` whose strict superlevel perimeters are a.e. finite and integrable on `(0, 1]`,
there is a sequence of test fields `Fseq` such that, for every `ε > 0`, some `N` and `j ≤ N`
satisfy `(∫₀¹ Per_γ({u > t}) dt - ε) / (N + 1) ≤ ∫₀¹ |BF({u > t}, Fseq j)| dt`.
-/
lemma exists_countable_strictCoareaIoc_hdualCountAvg_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∃ Fseq : ℕ → GaussianTestField n,
      ∀ ε > 0,
        ∃ N : ℕ, ∃ j ∈ Finset.range (N + 1),
          ((∫ t in Set.Ioc (0 : ℝ) 1,
            (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) - ε) /
              (N + 1 : ℝ) ≤
            ∫ t in Set.Ioc (0 : ℝ) 1,
              |gaussianBoundaryFunctional (n := n)
                  (A := superlevelSet (n := n) u t)
                  (F := ((Fseq j) : (Fin n → ℝ) → (Fin n → ℝ)))| := by
  rcases exists_countable_superlevel_rep_of_measurable (n := n) (u := u) hu_meas with ⟨Fseq, hrep⟩
  have hmeasBoundary :
      ∀ k : ℕ,
        Measurable (fun t : ℝ =>
          gaussianBoundaryFunctional (n := n)
            (A := superlevelSet (n := n) u t)
            (F := ((Fseq k) : (Fin n → ℝ) → (Fin n → ℝ)))) := by
    intro k
    exact measurable_boundaryFunctional_superlevelSet
      (n := n) (u := u) (F := Fseq k) hu_meas
  refine ⟨Fseq, ?_⟩
  intro ε hε
  exact strictCoareaIoc_hdualCountAvg_of_countable_rep
    (n := n) (u := u) hu_meas Fseq hmeasBoundary hrep hfin_ae hint ε hε

lemma gaussian_coarea_contDiff_Ioc_ge_of_duality_and_perlevel_finite
    (u : (Fin n → ℝ) → ℝ)
    (hdual :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          MeasureTheory.Integrable (fun t : ℝ =>
            |gaussianBoundaryFunctional (n := n)
                (A := superlevelSet (n := n) u t)
                (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))|)
            (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε ≤
            |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)|)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  rcases hdual ε hε with ⟨F, hFabsInt, hFdual⟩
  have hFbound :
      |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)| ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
    abs_integral_mul_gaussianDiv_le_integral_perimeter_toReal
      (n := n) (u := u) (F := F) hu_meas hu01 hFabsInt hfin_ae hint
  have hsub :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
    le_trans hFdual hFbound
  linarith

lemma gaussian_coarea_contDiff_Ioc_ge_of_dot_duality_pairing_and_absIntegrable
    (u : (Fin n → ℝ) → ℝ)
    (hdot :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε ≤
            ∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n))
    (hpair :
      ∀ F : GaussianTestField n,
        (∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n)) ≤
          |∫ x : Fin n → ℝ, u x * gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x ∂(gaussianPi n)|)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  refine gaussian_coarea_contDiff_Ioc_ge_of_duality_and_perlevel_finite
    (n := n) (u := u) ?_ hu_meas hu01 hfin_ae hint
  intro ε hε
  rcases hdot ε hε with ⟨F, hFdot⟩
  refine ⟨F, integrable_abs_boundaryFunctional_superlevelSet (n := n) (u := u) (F := F) hu_meas, ?_⟩
  exact le_trans hFdot (hpair F)

lemma gaussian_coarea_contDiff_Ioc_ge_of_dot_duality_and_absIntegrable
    (u : (Fin n → ℝ) → ℝ)
    (hdot :
      ∀ ε > 0,
        ∃ F : GaussianTestField n,
          (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) - ε ≤
            ∫ x : Fin n → ℝ, (∑ i : Fin n, gradient' u x i * (F x) i) ∂(gaussianPi n))
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  refine gaussian_coarea_contDiff_Ioc_ge_of_dot_duality_pairing_and_absIntegrable
    (n := n) (u := u) hdot ?_ hu_meas hu01 hfin_ae hint
  intro F
  exact integral_grad_dot_le_abs_integral_mul_gaussianDiv (n := n) (u := u) hu_smooth F

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_absIntegrable
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  refine gaussian_coarea_contDiff_Ioc_ge_of_dot_duality_and_absIntegrable
    (n := n) (u := u) ?_ hu_smooth hu_meas hu01 hfin_ae hint
  intro ε hε
  exact exists_gaussianTestField_integral_l2Norm_grad_sub_le_integral_dot
    (n := n) (u := u) hu_smooth hu_int hε

lemma ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
    (u : (Fin n → ℝ) → ℝ)
    (hmeas :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ := by
  have hlt :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) < ⊤ := by
    exact MeasureTheory.ae_lt_top
      (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
      hmeas hlin
  filter_upwards [hlt] with t ht
  exact ne_of_lt ht

lemma integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
    (u : (Fin n → ℝ) → ℝ)
    (hmeas :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    MeasureTheory.Integrable
      (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  exact MeasureTheory.integrable_toReal_of_lintegral_ne_top
    (f := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    hmeas.aemeasurable hlin

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := by
  have hfin_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
      (n := n) (u := u) hmeas hlin
  have hint :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
      (n := n) (u := u) hmeas hlin
  exact gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_absIntegrable
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hfin_ae hint

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_GE
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤)
    (hGE_eq_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hstrict :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
    gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas hlin
  calc
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := hstrict
    _ = ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
          simpa using hGE_eq_strict.symm

lemma gaussian_coarea_contDiff_Ioc_le_of_contDiff_strict_and_GE_le
    (u : (Fin n → ℝ) → ℝ)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hGE_le_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) :=
  le_trans hGE_le_strict hstrict

lemma lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSetGE u t)) =
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hper_ae] with t ht
  simp [ht]

lemma integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hper_ae] with t ht
  simp [ht]

lemma hlin_superlevel_of_hlin_superlevelGE_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  rw [← lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u) hper_ae]
  exact hlinGE

lemma lintegral_ne_top_of_integrable_toReal_of_ae_ne_top_Ioc
    (f : ℝ → ENNReal)
    (hf_meas :
      AEMeasurable f (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hf_ne_top_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        f t ≠ ⊤)
    (hf_int :
      MeasureTheory.Integrable (fun t : ℝ => (f t).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, f t) ≠ ⊤ := by
  exact (MeasureTheory.integrable_toReal_iff hf_meas hf_ne_top_ae).1 hf_int

lemma hlin_superlevel_of_ae_finite_and_integrable_toReal
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  exact lintegral_ne_top_of_integrable_toReal_of_ae_ne_top_Ioc
    (f := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    hmeas_strict.aemeasurable hfin_strict_ae hint_strict

lemma hlin_superlevelGE_of_hlin_superlevel_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  rw [lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u) hper_ae]
  exact hlin

lemma hlin_superlevelGE_of_ae_eq_of_ae_finite_and_integrable_toReal
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  have hfin_GE_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≠ ⊤ :=
    by
      filter_upwards [hper_ae, hfin_strict_ae] with t hEq hfin
      simpa [hEq] using hfin
  have hper_ae_eq :
      (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSetGE u t)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
    filter_upwards [hper_ae] with t hEq
    simp [hEq]
  have hmeas_GE :
      AEMeasurable (fun t : ℝ =>
        gaussianPerimeter (n := n) (superlevelSetGE u t))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    exact hmeas_strict.aemeasurable.congr hper_ae_eq.symm
  exact lintegral_ne_top_of_integrable_toReal_of_ae_ne_top_Ioc
    (f := fun t : ℝ => gaussianPerimeter (n := n) (superlevelSetGE u t))
    hmeas_GE hfin_GE_ae hint_GE

lemma hlin_superlevelGE_of_ae_eq_of_ae_finite_and_integrable_toReal_strict
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_ae_finite_and_integrable_toReal
      (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict
  exact hlin_superlevelGE_of_hlin_superlevel_of_ae_eq
    (n := n) (u := u) hper_ae hlin_strict

lemma ae_gaussianPerimeter_superlevelGE_ne_top_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) ≠ ⊤ := by
  filter_upwards [hper_ae, hfin_strict] with t hEq hfin
  simpa [hEq] using hfin

lemma ae_perimeter_superlevelGE_le_superlevel_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
  filter_upwards [hper_ae] with t hEq
  simp [hEq]

lemma integrable_toReal_gaussianPerimeter_superlevelGE_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine hint_strict.congr ?_
  filter_upwards [hper_ae] with t ht
  simp [ht]

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_GE_of_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlin_superlevelGE_of_ae_eq
      (n := n) (u := u) hper_ae hlinGE
  have hstrict :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
    gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas hlin
  have hEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_ae_eq
      (n := n) (u := u) hper_ae
  calc
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := hstrict
    _ = ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
          simpa using hEq.symm

lemma gaussianBoundaryFunctional_eq_of_ae_eq
    (A B : Set (Fin n → ℝ))
    (hAB : A =ᵐ[gaussianPi n] B)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    gaussianBoundaryFunctional (n := n) (A := A) F =
      gaussianBoundaryFunctional (n := n) (A := B) F := by
  unfold gaussianBoundaryFunctional
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hAB] with x hx
  by_cases hAx : x ∈ A
  · have hBx : x ∈ B := hx.mp hAx
    simp [Set.indicator_of_mem, hAx, hBx]
  · have hBx : x ∉ B := by
      intro hxB
      exact hAx (hx.mpr hxB)
    simp [Set.indicator_of_notMem, hAx, hBx]

lemma gaussianPerimeter_eq_of_ae_eq
    (A B : Set (Fin n → ℝ))
    (hAB : A =ᵐ[gaussianPi n] B) :
    gaussianPerimeter (n := n) A = gaussianPerimeter (n := n) B := by
  have hle_of_ae :
      ∀ {S T : Set (Fin n → ℝ)}, S =ᵐ[gaussianPi n] T →
        gaussianPerimeter (n := n) S ≤ gaussianPerimeter (n := n) T := by
    intro S T hST
    change sSup
        ({I : ENNReal |
            ∃ F : GaussianTestField n,
              I = ENNReal.ofReal
                (gaussianBoundaryFunctional (n := n) (A := S)
                  (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))} ∪ {0})
      ≤ gaussianPerimeter (n := n) T
    refine sSup_le ?_
    intro I hI
    rcases hI with hI | hI
    · rcases hI with ⟨F, rfl⟩
      have hEq :
          gaussianBoundaryFunctional (n := n) (A := S)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) =
            gaussianBoundaryFunctional (n := n) (A := T)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) :=
        gaussianBoundaryFunctional_eq_of_ae_eq (n := n) (A := S) (B := T) hST F
      simpa [hEq] using
        (ofReal_gaussianBoundaryFunctional_le_gaussianPerimeter
          (n := n) (A := T) F)
    · rcases Set.mem_singleton_iff.mp hI with rfl
      exact zero_le_gaussianPerimeter (n := n) T
  exact le_antisymm (hle_of_ae hAB) (hle_of_ae hAB.symm)

lemma ae_eq_superlevelSetGE_superlevelSet_of_levelSet_measure_zero
    (u : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hlevel_zero : gaussianPi n {x : Fin n → ℝ | u x = t} = 0) :
    superlevelSetGE u t =ᵐ[gaussianPi n] superlevelSet (n := n) u t := by
  have hne :
      ∀ᵐ x ∂(gaussianPi n), u x ≠ t := by
    rw [MeasureTheory.ae_iff]
    simpa using hlevel_zero
  filter_upwards [hne] with x hx
  constructor
  · intro hxge
    by_cases hxt : t < u x
    · exact hxt
    · exact False.elim (hx (le_antisymm (le_of_not_gt hxt) hxge))
  · intro hxgt
    change t < u x at hxgt
    exact le_of_lt hxgt

lemma ae_levelSet_measure_zero_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPi n {x : Fin n → ℝ | u x = t} = 0 := by
  let bad : Set ℝ := {t : ℝ | gaussianPi n {x : Fin n → ℝ | u x = t} ≠ 0}
  have hbad_countable_pos : {t : ℝ | 0 < gaussianPi n {x : Fin n → ℝ | u x = t}}.Countable := by
    simpa using
      (MeasureTheory.Measure.countable_meas_level_set_pos
        (μ := gaussianPi n) (g_mble := hu_meas))
  have hbad_countable : bad.Countable := by
    refine hbad_countable_pos.mono ?_
    intro t ht
    have hne0 : (0 : ENNReal) ≠ gaussianPi n {x : Fin n → ℝ | u x = t} := by
      simpa [bad, eq_comm] using ht
    exact lt_of_le_of_ne bot_le hne0
  have hbad_zero : MeasureTheory.volume bad = 0 := by
    simpa using (Set.Countable.measure_zero (s := bad) (μ := MeasureTheory.volume) hbad_countable)
  have hbad_zero_restrict :
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) bad = 0 := by
    have hsubset : bad ∩ Set.Ioc (0 : ℝ) 1 ⊆ bad := by
      intro t ht
      exact ht.1
    have hzero_inter : MeasureTheory.volume (bad ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
      MeasureTheory.measure_mono_null hsubset hbad_zero
    simpa [MeasureTheory.Measure.restrict_apply, measurableSet_Ioc, Set.inter_comm] using hzero_inter
  have hbad_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∉ bad := by
    rw [MeasureTheory.ae_iff]
    simpa [bad] using hbad_zero_restrict
  filter_upwards [hbad_ae] with t ht
  exact by simpa [bad] using ht

lemma ae_perimeter_superlevelGE_eq_superlevel_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) =
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
  have hlevel_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPi n {x : Fin n → ℝ | u x = t} = 0 :=
    ae_levelSet_measure_zero_of_measurable (n := n) (u := u) hu_meas
  filter_upwards [hlevel_ae] with t ht
  have hset_ae :
      superlevelSetGE u t =ᵐ[gaussianPi n] superlevelSet (n := n) u t :=
    ae_eq_superlevelSetGE_superlevelSet_of_levelSet_measure_zero
      (n := n) (u := u) (t := t) ht
  exact gaussianPerimeter_eq_of_ae_eq (n := n)
    (A := superlevelSetGE u t) (B := superlevelSet (n := n) u t) hset_ae

lemma integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
  exact integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)

lemma lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSetGE u t)) =
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  exact lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)

lemma hlin_superlevelGE_of_hlin_superlevel_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  rw [lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_measurable
    (n := n) (u := u) hu_meas]
  exact hlin_strict

lemma hlin_superlevel_of_hlin_superlevelGE_of_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hlin_GE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  rw [← lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_measurable
    (n := n) (u := u) hu_meas]
  exact hlin_GE

lemma ae_gaussianPerimeter_superlevelGE_ne_top_of_measurable_of_ae_finite_strict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) ≠ ⊤ := by
  exact ae_gaussianPerimeter_superlevelGE_ne_top_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae

lemma integrable_toReal_gaussianPerimeter_superlevelGE_of_measurable_of_ae_finite_and_integrable_strict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  exact integrable_toReal_gaussianPerimeter_superlevelGE_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hint_strict

lemma hlin_superlevelGE_of_measurable_of_ae_finite_and_integrable_toReal_strict
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  exact hlin_superlevelGE_of_ae_eq_of_ae_finite_and_integrable_toReal_strict
    (n := n) (u := u) hmeas_strict
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae hint_strict

lemma ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hper :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) =
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) := by
  filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
    (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht
  exact hper t ht

lemma integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hper :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
  exact integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper)

lemma lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hper :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSetGE u t)) =
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) := by
  exact lintegral_Ioc_gaussianPerimeter_superlevelGE_eq_superlevel_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper)

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤)
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_GE_of_ae_eq
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers
    (u : (Fin n → ℝ) → ℝ)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hGE_le_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact gaussian_coarea_contDiff_Ioc_le_of_contDiff_strict_and_GE_le
    (n := n) (u := u) hstrict hGE_le_strict

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlinGE
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hu_meas : Measurable u) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_measurable
      (n := n) (u := u) hu_meas
  have hGE_le_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
    simp [hEq]
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers
    (n := n) (u := u) hstrict hGE_le_strict

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable
      (n := n) (u := u) hstrict hu_meas
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlinGE

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_strict_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hstrict_ge :
      (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal :=
    gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlin_strict
  have hEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_eq_superlevel_of_measurable
      (n := n) (u := u) hu_meas
  calc
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal := hstrict_ge
    _ = ∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
          simpa using hEq.symm

lemma gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_strict_finite_inputs_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_ae_finite_and_integrable_toReal
      (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict
  exact gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_strict_measurable
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlin_strict

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable_of_strict_lintegral
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable
      (n := n) (u := u) hstrict hu_meas
  · exact gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_lintegral_ne_top_strict_measurable
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlin_strict

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable_of_strict_finite_inputs_via_lintegral
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_ae_finite_and_integrable_toReal
      (n := n) (u := u) hmeas_strict hfin_strict_ae hint_strict
  exact gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable_of_strict_lintegral
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlin_strict hstrict

lemma integral_Ioc_gaussianPerimeter_toReal_superlevelGE_le_superlevel_of_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hper_le :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
  have hmono :
      (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
      (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht
    exact ENNReal.toReal_mono (hfin_strict t ht) (hper_le t ht)
  exact MeasureTheory.integral_mono_ae hint_GE hint_strict hmono

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_le :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hGE_le_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_le_superlevel_of_forall_Ioc
      (n := n) (u := u) hper_le hfin_strict hint_GE hint_strict
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers
    (n := n) (u := u) hstrict hGE_le_strict

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤)
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlinGE
    (ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq)

lemma integral_Ioc_gaussianPerimeter_toReal_superlevelGE_le_superlevel_of_ae
    (u : (Fin n → ℝ) → ℝ)
    (hper_le_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
  have hmono :
      (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun t : ℝ => (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) := by
    filter_upwards [hper_le_ae, hfin_strict_ae] with t hle hfin
    exact ENNReal.toReal_mono hfin hle
  exact MeasureTheory.integral_mono_ae hint_GE hint_strict hmono

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_ae
    (u : (Fin n → ℝ) → ℝ)
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_le_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hGE_le_strict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) :=
    integral_Ioc_gaussianPerimeter_toReal_superlevelGE_le_superlevel_of_ae
      (n := n) (u := u) hper_le_ae hfin_strict_ae hint_GE hint_strict
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers
    (n := n) (u := u) hstrict hGE_le_strict

lemma ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlin_superlevelGE_of_ae_eq
      (n := n) (u := u) hper_ae hlinGE
  exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
    (n := n) (u := u) hmeas_strict hlin_strict

lemma integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlin_superlevelGE_of_ae_eq
      (n := n) (u := u) hper_ae hlinGE
  exact integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
    (n := n) (u := u) hmeas_strict hlin_strict

lemma integrable_toReal_gaussianPerimeter_superlevelGE_of_hlinGE_and_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  exact integrable_toReal_gaussianPerimeter_superlevelGE_of_ae_eq
    (n := n) (u := u) hper_ae hint_strict

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  have hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  have hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevelGE_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  have hper_le_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_le_superlevel_of_ae_eq (n := n) (u := u) hper_ae
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae
    (n := n) (u := u) hstrict hper_le_ae hfin_strict_ae hint_GE hint_strict

lemma ae_gaussianPerimeter_superlevelGE_ne_top_of_hlinGE_and_ae_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) ≠ ⊤ := by
  have hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  exact ae_gaussianPerimeter_superlevelGE_ne_top_of_ae_eq
    (n := n) (u := u) hper_ae hfin_strict_ae

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlinGE hper_ae

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_ae_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_hlinGE
      (n := n) (u := u) hmeas_strict hstrict hper_ae hlinGE
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_hlinGE
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ :=
    hlin_superlevelGE_of_ae_eq_of_ae_finite_and_integrable_toReal
      (n := n) (u := u) hmeas_strict hper_ae hfin_strict_ae hint_GE
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_hlinGE
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ :=
    hlin_superlevelGE_of_ae_eq_of_ae_finite_and_integrable_toReal
      (n := n) (u := u) hmeas_strict hper_ae hfin_strict_ae hint_GE
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_hlinGE
    (n := n) (u := u) hmeas_strict hstrict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_ae_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_finite_inputs
      (n := n) (u := u) hmeas_strict hstrict hper_ae hfin_strict_ae hint_GE
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_finite_inputs
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hper_ae hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevelGE_of_ae_eq
      (n := n) (u := u) hper_ae hint_strict
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01
    hmeas_strict hper_ae hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevelGE_of_ae_eq
      (n := n) (u := u) hper_ae hint_strict
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hmeas_strict hstrict hper_ae hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_ae_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_strict_finite_inputs
      (n := n) (u := u) hmeas_strict hstrict hper_ae hfin_strict_ae hint_strict
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_strict_finite_inputs
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01
      hmeas_strict hper_ae hfin_strict_ae hint_strict

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hu_meas : Measurable u)
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hmeas_strict hstrict
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable_of_finite_inputs
      (n := n) (u := u) hmeas_strict hstrict hu_meas hfin_strict_ae hint_GE
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable_of_finite_inputs
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_strict_finite_inputs
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae hint_strict

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hu_meas : Measurable u)
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_strict_finite_inputs
    (n := n) (u := u) hmeas_strict hstrict
    (ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas)
    hfin_strict_ae hint_strict

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_measurable_of_strict_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable_of_strict_finite_inputs
      (n := n) (u := u) hmeas_strict hstrict hu_meas hfin_strict_ae hint_strict
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_measurable_of_strict_finite_inputs
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hfin_strict_ae hint_strict

lemma hlin_superlevel_of_hlinGE_of_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  exact hlin_superlevel_of_hlin_superlevelGE_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq)
    hlinGE

lemma hlin_superlevelGE_of_hlin_of_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlin :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  exact hlin_superlevelGE_of_hlin_superlevel_of_ae_eq
    (n := n) (u := u)
    (ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq)
    hlin

lemma ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlinGE_of_forall_Ioc_eq
      (n := n) (u := u) hper_eq hlinGE
  exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
    (n := n) (u := u) hmeas_strict hlin_strict

lemma integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlinGE_of_forall_Ioc_eq
      (n := n) (u := u) hper_eq hlinGE
  exact integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
    (n := n) (u := u) hmeas_strict hlin_strict

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hlinGE hper_eq

lemma ae_gaussianPerimeter_superlevelGE_ne_top_of_hlinGE_and_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSetGE u t) ≠ ⊤ := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  exact ae_gaussianPerimeter_superlevelGE_ne_top_of_hlinGE_and_ae_eq
    (n := n) (u := u) hmeas_strict hper_ae hlinGE

lemma integrable_toReal_gaussianPerimeter_superlevelGE_of_hlinGE_and_forall_Ioc_eq
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  exact integrable_toReal_gaussianPerimeter_superlevelGE_of_hlinGE_and_ae_eq
    (n := n) (u := u) hmeas_strict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_forall_Ioc_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  have hper_le_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) ≤
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_le_superlevel_of_ae_eq (n := n) (u := u) hper_ae
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_hlinGE
    (n := n) (u := u) hmeas_strict hstrict hper_ae hlinGE

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_forall_Ioc_of_hlinGE
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_forall_Ioc_of_hlinGE
      (n := n) (u := u) hmeas_strict hstrict hper_eq hlinGE
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc_of_hlinGE
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01 hmeas_strict hper_eq hlinGE

lemma gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01
    hmeas_strict hper_ae hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_le_of_blockers_forall_Ioc_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_ae_of_finite_inputs
    (n := n) (u := u) hmeas_strict hstrict hper_ae hfin_strict_ae hint_GE

lemma gaussian_coarea_contDiff_Ioc_eq_of_blockers_forall_Ioc_of_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hu_meas : Measurable u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_GE :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_blockers_forall_Ioc_of_finite_inputs
      (n := n) (u := u) hmeas_strict hstrict hper_eq hfin_strict_ae hint_GE
  · exact gaussian_coarea_contDiff_Ioc_ge_of_blockers_forall_Ioc_of_finite_inputs
      (n := n) (u := u) hu_smooth hu_int hu_meas hu01
      hmeas_strict hper_eq hfin_strict_ae hint_GE

/-- Hypotheses on the strict superlevel sets `{u > t}`, `t ∈ (0, 1]`, of `u`: their Gaussian
perimeter is measurable in `t`, a.e. finite and integrable, and satisfies the strict coarea
inequality `∫₀¹ Per_γ({u > t}) dt ≤ ∫ |∇u| dγ` (the field `hstrict`). From these the coarea
identity for the closed superlevel sets follows
(`gaussian_coarea_contDiff_Ioc_eq_of_strictInputs`). -/
structure StrictCoareaIocInputs (u : (Fin n → ℝ) → ℝ) : Prop where
  hmeas_strict :
    Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
  hstrict :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
    ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)
  hfin_strict_ae :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤
  hint_strict :
    MeasureTheory.Integrable (fun t : ℝ =>
      (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))

lemma strictCoareaIocInputs_of_components
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    StrictCoareaIocInputs (n := n) u := by
  exact ⟨hmeas_strict, hstrict, hfin_strict_ae, hint_strict⟩

lemma strictCoareaIocInputs_of_components'
    (u : (Fin n → ℝ) → ℝ)
    (h :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ∧
      (∫ t in Set.Ioc (0 : ℝ) 1,
          (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
        ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤) ∧
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    StrictCoareaIocInputs (n := n) u := by
  rcases h with ⟨hmeas_strict, hstrict, hfin_strict_ae, hint_strict⟩
  exact strictCoareaIocInputs_of_components
    (n := n) (u := u) hmeas_strict hstrict hfin_strict_ae hint_strict

lemma StrictCoareaIocInputs.hlin_strict
    {u : (Fin n → ℝ) → ℝ}
    (h : StrictCoareaIocInputs (n := n) u) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ := by
  exact hlin_superlevel_of_ae_finite_and_integrable_toReal
    (n := n) (u := u) h.hmeas_strict h.hfin_strict_ae h.hint_strict

lemma StrictCoareaIocInputs.hlin_GE_of_measurable
    {u : (Fin n → ℝ) → ℝ}
    (h : StrictCoareaIocInputs (n := n) u)
    (hu_meas : Measurable u) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ := by
  exact hlin_superlevelGE_of_hlin_superlevel_of_measurable
    (n := n) (u := u) hu_meas h.hlin_strict

lemma strictCoareaIocInputs_of_lintegral_ne_top
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
      (n := n) (u := u) hmeas_strict hlin_strict
  have hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
      (n := n) (u := u) hmeas_strict hlin_strict
  exact strictCoareaIocInputs_of_components
    (n := n) (u := u) hmeas_strict hstrict hfin_strict_ae hint_strict

lemma strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hu_meas : Measurable u)
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_measurable (n := n) (u := u) hu_meas
  have hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤ :=
    ae_gaussianPerimeter_superlevel_ne_top_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  have hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_toReal_gaussianPerimeter_superlevel_strict_of_hlinGE_and_ae_eq
      (n := n) (u := u) hmeas_strict hper_ae hlinGE
  exact strictCoareaIocInputs_of_components
    (n := n) (u := u) hmeas_strict hstrict hfin_strict_ae hint_strict

lemma strictCoareaIocInputs_of_strictEq_and_lintegral
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
    simp [hstrictEq]
  exact strictCoareaIocInputs_of_lintegral_ne_top
    (n := n) (u := u) hmeas_strict hstrict hlin_strict

lemma strictCoareaIocInputs_of_strictEq_and_finite_inputs
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hfin_strict_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t) ≠ ⊤)
    (hint_strict :
      MeasureTheory.Integrable (fun t : ℝ =>
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    StrictCoareaIocInputs (n := n) u := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
    simp [hstrictEq]
  exact strictCoareaIocInputs_of_components
    (n := n) (u := u) hmeas_strict hstrict hfin_strict_ae hint_strict

lemma strictCoareaIocInputs_of_strictEq_and_hlinGE_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
    simp [hstrictEq]
  exact strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hmeas_strict hstrict hu_meas hlinGE

lemma strictCoareaIocInputs_of_strictEq_and_hlinGE_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hper_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t) :=
    ae_perimeter_superlevelGE_eq_superlevel_of_forall_Ioc (n := n) (u := u) hper_eq
  have hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤ :=
    hlin_superlevel_of_hlin_superlevelGE_of_ae_eq (n := n) (u := u) hper_ae hlinGE
  exact strictCoareaIocInputs_of_strictEq_and_lintegral
    (n := n) (u := u) hmeas_strict hstrictEq hlin_strict

/-- Coarea upper bound for closed superlevel sets: under `StrictCoareaIocInputs`,
`∫₀¹ Per_γ({u ≥ t}) dt ≤ ∫ |∇u| dγ`. -/
lemma gaussian_coarea_contDiff_Ioc_le_of_strictInputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hstrictData : StrictCoareaIocInputs (n := n) u) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact gaussian_coarea_contDiff_Ioc_le_of_blockers_measurable_of_strict_finite_inputs
    (n := n) (u := u)
    hstrictData.hmeas_strict hstrictData.hstrict hu_meas
    hstrictData.hfin_strict_ae hstrictData.hint_strict

/-- Coarea lower bound for closed superlevel sets: for `C¹` `u` with values in `[0, 1]`,
integrable `|∇u|`, and `StrictCoareaIocInputs`, `∫ |∇u| dγ ≤ ∫₀¹ Per_γ({u ≥ t}) dt`. -/
lemma gaussian_coarea_contDiff_Ioc_ge_of_strictInputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hstrictData : StrictCoareaIocInputs (n := n) u) :
    (∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n)) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal := by
  exact gaussian_coarea_contDiff_Ioc_ge_of_contDiff_and_strict_finite_inputs_measurable
    (n := n) (u := u) hu_smooth hu_int hu_meas hu01
    hstrictData.hmeas_strict hstrictData.hfin_strict_ae hstrictData.hint_strict

/-- Gaussian coarea identity for closed superlevel sets: for `C¹` `u` with values in `[0, 1]`,
integrable `|∇u|`, and `StrictCoareaIocInputs`, `∫₀¹ Per_γ({u ≥ t}) dt = ∫ |∇u| dγ`. -/
lemma gaussian_coarea_contDiff_Ioc_eq_of_strictInputs
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hstrictData : StrictCoareaIocInputs (n := n) u) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  refine le_antisymm ?_ ?_
  · exact gaussian_coarea_contDiff_Ioc_le_of_strictInputs
      (n := n) (u := u) hu_meas hstrictData
  · exact gaussian_coarea_contDiff_Ioc_ge_of_strictInputs
      (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrictData

lemma gaussian_coarea_contDiff_Ioc_eq_of_hstrict_and_hlinGE_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  let hstrictData : StrictCoareaIocInputs (n := n) u :=
    strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
      (n := n) (u := u) hmeas_strict hstrict hu_meas hlinGE
  exact gaussian_coarea_contDiff_Ioc_eq_of_strictInputs
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrictData

lemma gaussian_coarea_contDiff_Ioc_eq_of_hstrict_and_hlin_strict_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  have hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ :=
    hlin_superlevelGE_of_hlin_superlevel_of_measurable
      (n := n) (u := u) hu_meas hlin_strict
  exact gaussian_coarea_contDiff_Ioc_eq_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hmeas_strict hstrict hlinGE

lemma gaussian_coarea_contDiff_Ioc_eq_of_strictEq_and_hlinGE_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  exact gaussian_coarea_contDiff_Ioc_eq_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hmeas_strict
    (by simp [hstrictEq]) hlinGE

lemma gaussian_coarea_contDiff_Ioc_eq_of_strictEq_and_hlinGE_forall_Ioc
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hper_eq :
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t) =
          gaussianPerimeter (n := n) (superlevelSet (n := n) u t))
    (hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  let hstrictData : StrictCoareaIocInputs (n := n) u :=
    strictCoareaIocInputs_of_strictEq_and_hlinGE_forall_Ioc
      (n := n) (u := u) hmeas_strict hstrictEq hper_eq hlinGE
  exact gaussian_coarea_contDiff_Ioc_eq_of_strictInputs
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrictData

lemma strictCoareaIocInputs_of_core_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrict :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    StrictCoareaIocInputs (n := n) u := by
  have hlinGE :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSetGE u t)) ≠ ⊤ :=
    hlin_superlevelGE_of_hlin_superlevel_of_measurable
      (n := n) (u := u) hu_meas hlin_strict
  exact strictCoareaIocInputs_of_hstrict_and_hlinGE_measurable
    (n := n) (u := u) hmeas_strict hstrict hu_meas hlinGE

/-- The coarea identity `∫₀¹ Per_γ({u ≥ t}) dt = ∫ |∇u| dγ` for `C¹` `u` with values in `[0, 1]`
and integrable `|∇u|`, from the strict coarea identity `∫₀¹ Per_γ({u > t}) dt = ∫ |∇u| dγ`, the
measurability of `t ↦ Per_γ({u > t})`, and finiteness of `∫⁻₀¹ Per_γ({u > t}) dt`. -/
lemma gaussian_coarea_contDiff_Ioc_eq_of_strictEq_and_lintegral_measurable
    (u : (Fin n → ℝ) → ℝ)
    (hu_meas : Measurable u)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' u x i))
        (gaussianPi n))
    (hmeas_strict :
      Measurable (fun t : ℝ => gaussianPerimeter (n := n) (superlevelSet (n := n) u t)))
    (hstrictEq :
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (gaussianPerimeter (n := n) (superlevelSet (n := n) u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n))
    (hlin_strict :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (superlevelSet (n := n) u t)) ≠ ⊤) :
    (∫ t in Set.Ioc (0 : ℝ) 1,
      (gaussianPerimeter (n := n) (superlevelSetGE u t)).toReal) =
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' u x i) ∂(gaussianPi n) := by
  let hstrictData : StrictCoareaIocInputs (n := n) u :=
    strictCoareaIocInputs_of_strictEq_and_lintegral
      (n := n) (u := u) hmeas_strict hstrictEq hlin_strict
  exact gaussian_coarea_contDiff_Ioc_eq_of_strictInputs
    (n := n) (u := u) hu_meas hu_smooth hu01 hu_int hstrictData


end
end Gaussian
