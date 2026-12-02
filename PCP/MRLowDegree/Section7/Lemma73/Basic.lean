import PCP.MRLowDegree.Section7.Selection.AgreementExtractor
import PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation

/-!
# Lemma 7.3 large-clique interpolation (Moshkovitz–Raz)

This module states the Raz–Safra / Moshkovitz–Raz (MR) large-clique interpolation theorem
at the density-clique level.  The concrete geometry supplies the
pairwise cut-agreement model for each selected rich transverse family; the
theorems below perform the two-family selection and polynomial propagation.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K V Direction Slice Rest : Type*}

namespace ComponentLargeClique

/--
MR/Raz--Safra large-clique interpolation theorem.

If a clique `U` in the product direction/slice parameter space has density
above the `2*d` large-clique threshold, and if concrete pairwise consistency
implies the required cut-agreement equations for every selected rich transverse
family, then one global polynomial of degree `≤ 2*d` explains every local view
in `U`.

This is the abstract form of Lemma 7.3.  The represented-hyperplane files
transport this candidate to ambient `Fin k` coordinates when the concrete
hyperplane chart data is available.
-/
theorem largeClique_exists_global_polynomial
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ direction : Direction, Module.finrank K (V ⧸ dir direction) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {d : ℕ}
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hClique :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v)
    (hLarge :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ))
    (hmodels :
      ∀ Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        SelectedRichTransverseFamilies.PairwiseCutAgreementModel
          (K := K) (V := V) (Rest := Rest) Fsel targetPoly Consistent) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  classical
  rcases exists_selectedRichTransverseFamilies_of_finset_density_gt
      (K := K) (V := V) (Direction := Direction) (Slice := Slice)
      dir hdir_codim hdir_inj U hLarge with
    ⟨Fsel⟩
  let model :
      SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel
        (K := K) (V := V) (Rest := Rest) Fsel targetPoly Consistent :=
    (hmodels Fsel).toCliqueCoordinateAgreementModel
  exact (model.toCoordinateAgreementData hClique).exists_candidate

/--
MR/Raz--Safra large-clique interpolation theorem in the Lemma 7.3 cardinality
form.

Lemma 7.3 states the hypothesis as
`|U| > (2*d / |Slice| + 1 / |Direction|) * |Direction × Slice|`.  This theorem
keeps that displayed form and converts it internally to the density hypothesis
used by `largeClique_exists_global_polynomial`.
-/
theorem largeClique_exists_global_polynomial_of_card_gt
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ direction : Direction, Module.finrank K (V ⧸ dir direction) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {d : ℕ}
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hClique :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v)
    (hLarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
            1 / (Fintype.card Direction : ℝ)) *
          (Fintype.card (Direction × Slice) : ℝ) <
        (U.card : ℝ))
    (hmodels :
      ∀ Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        SelectedRichTransverseFamilies.PairwiseCutAgreementModel
          (K := K) (V := V) (Rest := Rest) Fsel targetPoly Consistent) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  have htotal_pos :
      0 < (Fintype.card (Direction × Slice) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Direction × Slice))
  have hLargeDensity :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ) := by
    exact (lt_div_iff₀ htotal_pos).2 hLarge
  exact
    largeClique_exists_global_polynomial
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir hdir_codim hdir_inj U targetPoly Consistent hClique hLargeDensity hmodels

/--
MR/Raz--Safra large-clique interpolation theorem in the Lemma 7.3
quotient-target form.

This is the density-clique version of Lemma 7.3 used in the Section 8 argument.
The large-clique selection theorem chooses two transverse
rich parallel families; a hypothesis supplies the paper's target-local quotient
data for those selected families, and the selected-family interpolation
lemmas return one degree-`≤ 2*d` polynomial explaining every vertex of the
large clique.
-/
theorem largeClique_exists_global_polynomial_lemma73QuotientTarget
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ direction : Direction, Module.finrank K (V ⧸ dir direction) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {d : ℕ}
    (rep : Direction → Slice → V)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hClique :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v)
    (hLarge :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ))
    (hdata :
      ∀ Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        (∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v) →
          SelectedRichTransverseFamilies.Lemma73QuotientCandidateData
            (K := K) (V := V) (Rest := Rest) Fsel rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  classical
  rcases exists_selectedRichTransverseFamilies_of_finset_density_gt
      (K := K) (V := V) (Direction := Direction) (Slice := Slice)
      dir hdir_codim hdir_inj U hLarge with
    ⟨Fsel⟩
  exact (hdata Fsel hClique).exists_candidate

/--
Quotient-target large-clique theorem in the Lemma 7.3 cardinality form.

This is the same statement of Lemma 7.3 as
`largeClique_exists_global_polynomial_lemma73QuotientTarget`, but with the
displayed cardinal inequality from the paper instead of a pre-normalized
density hypothesis.
-/
theorem largeClique_exists_global_polynomial_lemma73QuotientTarget_of_card_gt
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    (hdir_codim : ∀ direction : Direction, Module.finrank K (V ⧸ dir direction) = 1)
    (hdir_inj : Function.Injective dir)
    (U : Finset (Direction × Slice)) {d : ℕ}
    (rep : Direction → Slice → V)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hClique :
      ∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v)
    (hLarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
            1 / (Fintype.card Direction : ℝ)) *
          (Fintype.card (Direction × Slice) : ℝ) <
        (U.card : ℝ))
    (hdata :
      ∀ Fsel : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d),
        (∀ u v : Direction × Slice, u ∈ U → v ∈ U → u ≠ v → Consistent u v) →
          SelectedRichTransverseFamilies.Lemma73QuotientCandidateData
            (K := K) (V := V) (Rest := Rest) Fsel rep targetPoly) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, v ∈ U →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  have htotal_pos :
      0 < (Fintype.card (Direction × Slice) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Direction × Slice))
  have hLargeDensity :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) <
        (U.card : ℝ) / (Fintype.card (Direction × Slice) : ℝ) := by
    exact (lt_div_iff₀ htotal_pos).2 hLarge
  exact
    largeClique_exists_global_polynomial_lemma73QuotientTarget
      (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
      dir hdir_codim hdir_inj U rep targetPoly Consistent hClique hLargeDensity hdata

end ComponentLargeClique

end

end
end PCP.MRLowDegree
