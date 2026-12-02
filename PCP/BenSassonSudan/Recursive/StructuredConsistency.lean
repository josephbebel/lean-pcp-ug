import PCP.BenSassonSudan.Bivariate.Interpolation
import PCP.BenSassonSudan.Recursive.Verifier

/-!
# Bivariate distance of the structured product word

For one recursive step of the Reed–Solomon PCPP of Ben-Sasson–Sudan (Section 6), the product word
is the extended function `f̂` read on `L₀₀ × q(L₁)`, where `L₀₀` is the paper's `L₀''` and `q` is
the vanishing polynomial of `L₀`. This file bounds its bivariate distance by averages of the row
and column child distances
(`psBivariateDistance_structuredProductWord_le_childDistanceAverages`). Each row `L_β` contains
`L₀₀` as half of its points, so the row distances enter with a factor `2`
(`psFirstDegreeDistance_le_two_mul_structured_row_average`); the columns are read in full. The
bivariate step uses `psBivariateDistance_le_128_mul`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The elements of `L₀₀`, as a `Finset` of the field. -/
def structuredL00Coordinates (L00 : AddSubgroup F) [Fintype L00] : Finset F := by
  classical
  exact Finset.univ.image (fun a : L00 => (a : F))

omit [Fintype F] [CharP F 2] in
theorem structuredL00Coordinates_card (L00 : AddSubgroup F) [Fintype L00] :
    (structuredL00Coordinates L00).card = Fintype.card L00 := by
  classical
  rw [structuredL00Coordinates]
  rw [Finset.card_image_of_injective _ Subtype.coe_injective]
  simp

omit [Fintype F] [CharP F 2] in
theorem structuredL00Coordinates_nonempty (L00 : AddSubgroup F) [Fintype L00] :
    (structuredL00Coordinates L00).Nonempty := by
  refine ⟨0, ?_⟩
  simp [structuredL00Coordinates]

/-- The bijection between `L₀₀` and `structuredL00Coordinates L₀₀`. -/
noncomputable def structuredL00CoordinateEquiv
    (L00 : AddSubgroup F) [Fintype L00] :
    L00 ≃ structuredL00Coordinates L00 := by
  let f : L00 → structuredL00Coordinates L00 := fun a =>
    ⟨(a : F), by simp [structuredL00Coordinates]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : structuredL00Coordinates L00 => (z : F)) hab
    · intro s
      have hs : (s : F) ∈
          Finset.univ.image (fun a : L00 => (a : F)) := by
        simpa [structuredL00Coordinates] using s.property
      rcases Finset.mem_image.mp hs with ⟨a, _, ha⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      exact ha
  exact Equiv.ofBijective f hf

theorem structuredL00Coordinates_subset_rowCoordinates
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) :
    structuredL00Coordinates L00 ⊆
      structuredRowCoordinates L0 L1 L00 extra β := by
  intro a ha
  have ha' : a ∈ L00 := by
    have ha_image : a ∈
        Finset.univ.image (fun a' : L00 => (a' : F)) := by
      simpa [structuredL00Coordinates] using ha
    rcases Finset.mem_image.mp ha_image with ⟨a', _, ha'eq⟩
    rw [← ha'eq]
    exact a'.property
  have hset : a ∈
      (structuredRowCoordinates L0 L1 L00 extra β : Set F) := by
    rw [structuredRowCoordinates_coe]
    exact AddSubgroup.mem_sup_left ha'
  exact hset

/-- The map `β ↦ q(β)` from `L₁` to the column coordinates `q(L₁)`, where `q` is the vanishing
polynomial of `L₀`. -/
def structuredColumnCoordinateMap
    (L0 L1 : AddSubgroup F) [Fintype L0] :
    L1 → structuredColumnCoordinates L0 L1 := by
  intro β
  have hq : (additiveVanishingPolynomial L0).eval (β : F) ∈
      (additiveVanishingPolynomialImage L0 L1 : Set F) := by
    exact ⟨β, rfl⟩
  refine ⟨(additiveVanishingPolynomial L0).eval (β : F), ?_⟩
  change (additiveVanishingPolynomial L0).eval (β : F) ∈
    (structuredColumnCoordinates L0 L1 : Set F)
  rw [structuredColumnCoordinates_coe]
  exact hq

omit [DecidableEq F] in
theorem structuredColumnCoordinateMap_injective
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (hdisj : L0 ⊓ L1 = ⊥) :
    Function.Injective (structuredColumnCoordinateMap L0 L1) := by
  intro β γ hβγ
  apply additiveVanishingPolynomial_eval_injective_of_inf_eq_bot L0 L1 hdisj
  have hq := congrArg (fun s : structuredColumnCoordinates L0 L1 => (s : F)) hβγ
  simpa [structuredColumnCoordinateMap] using hq

omit [DecidableEq F] in
theorem structuredColumnCoordinateMap_surjective
    (L0 L1 : AddSubgroup F) [Fintype L0] :
    Function.Surjective (structuredColumnCoordinateMap L0 L1) := by
  intro s
  have hs : (s : F) ∈ (additiveVanishingPolynomialImage L0 L1 : Set F) := by
    rw [← structuredColumnCoordinates_coe]
    exact s.property
  rcases (mem_additiveVanishingPolynomialImage_iff L0 L1 (s : F)).mp hs with
    ⟨β, hβ⟩
  refine ⟨β, ?_⟩
  apply Subtype.ext
  simpa [structuredColumnCoordinateMap] using hβ

/-- The bijection `L₁ ≃ q(L₁)`, `β ↦ q(β)`, when `L₀ ⊓ L₁ = ⊥`. -/
noncomputable def structuredColumnCoordinateEquiv
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (hdisj : L0 ⊓ L1 = ⊥) :
    L1 ≃ structuredColumnCoordinates L0 L1 :=
  Equiv.ofBijective (structuredColumnCoordinateMap L0 L1)
    ⟨structuredColumnCoordinateMap_injective L0 L1 hdisj,
      structuredColumnCoordinateMap_surjective L0 L1⟩

/-- The product word on `L₀₀ × q(L₁)`: its value at `(α, s)` is the extended function `f̂` at the
point `(α, s)` of column `α`. -/
noncomputable def structuredProductWord
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) :
    Word (structuredL00Coordinates L00 × structuredColumnCoordinates L0 L1) F :=
  fun z => structuredExtendedFunction L0 L1 L00 extra f p
    (structuredColumnPoint L0 L1 L00 extra hL0
      ((structuredL00CoordinateEquiv L00).symm z.1) z.2)

theorem structuredProductWord_row_eq
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (a : structuredL00Coordinates L00)
    (s : structuredColumnCoordinates L0 L1) :
    structuredProductWord L0 L1 L00 extra hL0 f p (a, s) =
      structuredRowRestriction L0 L1 L00 extra hL0 f p
        ((structuredColumnCoordinateEquiv L0 L1 hdisj).symm s)
        ⟨(a : F), structuredL00Coordinates_subset_rowCoordinates L0 L1 L00
          extra ((structuredColumnCoordinateEquiv L0 L1 hdisj).symm s) a.property⟩ := by
  let e₀ := structuredL00CoordinateEquiv L00
  let e₁ := structuredColumnCoordinateEquiv L0 L1 hdisj
  let α := e₀.symm a
  let β := e₁.symm s
  let x : structuredRowCoordinates L0 L1 L00 extra β :=
    ⟨(a : F), structuredL00Coordinates_subset_rowCoordinates L0 L1 L00 extra β
      a.property⟩
  have hα : (α : F) = (a : F) := by
    have h := congrArg (fun z : structuredL00Coordinates L00 => (z : F))
      (e₀.apply_symm_apply a)
    exact h
  have hβ : (additiveVanishingPolynomial L0).eval (β : F) = (s : F) := by
    have h := congrArg (fun z : structuredColumnCoordinates L0 L1 => (z : F))
      (e₁.apply_symm_apply s)
    change (structuredColumnCoordinateMap L0 L1 β : F) = (s : F) at h
    simpa [structuredColumnCoordinateMap] using h
  have hp : structuredColumnPoint L0 L1 L00 extra hL0 α s =
      structuredRowPoint L0 L1 L00 extra hL0 β x := by
    apply Subtype.ext
    change ((α : F), (s : F)) =
      ((x : F), (additiveVanishingPolynomial L0).eval (β : F))
    exact Prod.ext hα hβ.symm
  simp [structuredProductWord, structuredRowRestriction, e₀, e₁, α, β, x, hp]

theorem avg_comp_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) :
    Probability.avg (fun a : α => g (e a)) = Probability.avg g := by
  unfold Probability.avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun a : α => g (e a)) g (fun a => rfl)

omit [DecidableEq F] in
theorem structuredColumnCoordinate_avg_comp_equiv
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    (hdisj : L0 ⊓ L1 = ⊥) (g : structuredColumnCoordinates L0 L1 → ℝ) :
    Probability.avg (fun β : L1 =>
      g (structuredColumnCoordinateEquiv L0 L1 hdisj β)) = Probability.avg g := by
  exact avg_comp_equiv (structuredColumnCoordinateEquiv L0 L1 hdisj) g

omit [Fintype F] [CharP F 2] in
theorem degreeLessThan_natDegree_le
    (P : Polynomial F) (d : ℕ) (hP : DegreeLessThan d P) :
    P.natDegree ≤ d - 1 := by
  by_cases hzero : P = 0
  · simp [hzero]
  · have hlt : P.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hP
    omega

omit [CharP F 2] in
theorem exists_closest_reedSolomon_polynomial
    (S : Finset F) (d : ℕ) (x : Word S F) :
    ∃ P : Polynomial F, DegreeLessThan d P ∧
      distanceFromCode (reedSolomonCode S d) x =
        relativeDistance x (evaluationTable S P) := by
  classical
  have hcode : (reedSolomonCode S d).Nonempty := by
    exact ⟨fun _ : S => 0, zero_mem_reedSolomonCode S d⟩
  obtain ⟨c, hc, hmin⟩ := ps_exists_closest_word hcode x
  rcases hc with ⟨P, hP, hword⟩
  refine ⟨P, hP, ?_⟩
  simpa [hword] using hmin

theorem exists_structuredRow_closest_polynomial
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (β : L1) :
    ∃ P : Polynomial F,
      DegreeLessThan
          ((structuredRowCoordinates L0 L1 L00 extra β).card / 8) P ∧
        distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β) =
          relativeDistance
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
            (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β) P) := by
  exact exists_closest_reedSolomon_polynomial
    (structuredRowCoordinates L0 L1 L00 extra β)
    ((structuredRowCoordinates L0 L1 L00 extra β).card / 8)
    (structuredRowRestriction L0 L1 L00 extra hL0 f p β)

theorem structuredRowCoordinates_card_ratio_eq_two
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (hextra : extra ∉ L00) :
    ((structuredRowCoordinates L0 L1 L00 extra β).card : ℝ) /
        ((structuredL00Coordinates L00).card : ℝ) = 2 := by
  have hrow := structuredRowCoordinates_card_eq_two_mul_card
    L0 L1 L00 extra β hextra
  have hL00 : (structuredL00Coordinates L00).card = Fintype.card L00 :=
    structuredL00Coordinates_card L00
  have hpos : (0 : ℝ) < Fintype.card L00 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L00)
  rw [hrow, hL00]
  field_simp [ne_of_gt hpos]
  norm_num [Nat.cast_mul]
  exact mul_comm _ _

/-- The first-variable (row) bivariate distance of a word `f` on `L₀₀ × B` is at most twice the
average distance of the full rows from the evaluations of given row polynomials of degree `≤ d`,
when each row of `f` is the restriction to `L₀₀` of a word on the row `L_β`. The factor `2` is
`|L_β| / |L₀₀|`. The row polynomials are arbitrary, so the bound applies to the closest ones. -/
theorem psFirstDegreeDistance_le_two_mul_structured_row_average
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (B : Finset F) (hextra : extra ∉ L00)
    (β : B → L1)
    (d : ℕ)
    (f : Word (structuredL00Coordinates L00 × B) F)
    (fullRow : ∀ b : B,
      Word (structuredRowCoordinates L0 L1 L00 extra (β b)) F)
    (row : B → Polynomial F)
    (hrow : ∀ b, (row b).natDegree ≤ d)
    (hrestriction : ∀ (a : structuredL00Coordinates L00) (b : B),
      f (a, b) = fullRow b ⟨(a : F),
        structuredL00Coordinates_subset_rowCoordinates L0 L1 L00 extra (β b)
          a.property⟩) :
    psFirstDegreeDistance (structuredL00Coordinates L00) B d f ≤
      2 * Probability.avg (fun b : B =>
        relativeDistance (fullRow b)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra (β b))
            (row b))) := by
  have hA : (structuredL00Coordinates L00).Nonempty :=
    structuredL00Coordinates_nonempty L00
  apply psFirstDegreeDistance_le_restricted_row_average
    (structuredL00Coordinates L00) B hA
    (fun b : B => structuredRowCoordinates L0 L1 L00 extra (β b))
    (fun b : B => structuredL00Coordinates_subset_rowCoordinates
      L0 L1 L00 extra (β b))
    d f fullRow row hrow hrestriction 2
  intro b
  exact structuredRowCoordinates_card_ratio_eq_two
    L0 L1 L00 extra (β b) hextra

theorem psFirstDegreeDistance_structuredProductWord_le_two_mul_avg_row
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (d : ℕ)
    (row : structuredColumnCoordinates L0 L1 → Polynomial F)
    (hrow : ∀ s, (row s).natDegree ≤ d) :
    psFirstDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) d
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      2 * Probability.avg (fun β : L1 =>
        relativeDistance
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
            (row (structuredColumnCoordinateEquiv L0 L1 hdisj β)))) := by
  let e := structuredColumnCoordinateEquiv L0 L1 hdisj
  let B := structuredColumnCoordinates L0 L1
  have hbase := psFirstDegreeDistance_le_two_mul_structured_row_average
    L0 L1 L00 extra B hextra e.symm
    d
    (structuredProductWord L0 L1 L00 extra hL0 f p)
    (fun s : B => structuredRowRestriction L0 L1 L00 extra hL0 f p (e.symm s))
    row hrow (by
      intro a s
      exact structuredProductWord_row_eq L0 L1 L00 extra hL0 hdisj f p a s)
  let g : B → ℝ := fun s =>
    relativeDistance
      (structuredRowRestriction L0 L1 L00 extra hL0 f p (e.symm s))
      (evaluationTable (structuredRowCoordinates L0 L1 L00 extra (e.symm s))
        (row s))
  calc
    psFirstDegreeDistance (structuredL00Coordinates L00) B
        d
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
        2 * Probability.avg g := by
      simpa [g, B, e] using hbase
    _ = 2 * Probability.avg (fun β : L1 => g (e β)) := by
      rw [structuredColumnCoordinate_avg_comp_equiv L0 L1 hdisj g]
    _ = 2 * Probability.avg (fun β : L1 =>
        relativeDistance
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
            (row (e β)))) := by
      congr 1
      apply Probability.avg_eq_of_const
      intro β
      simp only [g]
      rw [e.symm_apply_apply]

theorem psFirstDegreeDistance_structuredProductWord_le_two_mul_avg_childDistance
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (hextra : extra ∉ L00)
    (hrowcard : ∀ β : L1,
      (structuredRowCoordinates L0 L1 L00 extra β).card =
        8 * Fintype.card L0)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) :
    psFirstDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) (Fintype.card L0 - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      2 * Probability.avg (fun β : L1 =>
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) := by
  let e := structuredColumnCoordinateEquiv L0 L1 hdisj
  let B := structuredColumnCoordinates L0 L1
  let row : B → Polynomial F := fun s =>
    Classical.choose (exists_structuredRow_closest_polynomial
      L0 L1 L00 extra hL0 f p (e.symm s))
  have hrow : ∀ s : B, (row s).natDegree ≤ Fintype.card L0 - 1 := by
    intro s
    have hdeg := (Classical.choose_spec (exists_structuredRow_closest_polynomial
      L0 L1 L00 extra hL0 f p (e.symm s))).1
    have hnat := degreeLessThan_natDegree_le (row s)
      ((structuredRowCoordinates L0 L1 L00 extra (e.symm s)).card / 8) hdeg
    have hdiv :
        (structuredRowCoordinates L0 L1 L00 extra (e.symm s)).card / 8 =
          Fintype.card L0 := by
      rw [hrowcard]
      omega
    simpa [hdiv] using hnat
  have hbase := psFirstDegreeDistance_structuredProductWord_le_two_mul_avg_row
    L0 L1 L00 extra hL0 hdisj hextra f p (Fintype.card L0 - 1) row hrow
  calc
    psFirstDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) (Fintype.card L0 - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
        2 * Probability.avg (fun β : L1 =>
          relativeDistance
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
            (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
              (row (e β)))) := hbase
    _ = 2 * Probability.avg (fun β : L1 =>
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) := by
      have havg :
          Probability.avg (fun β : L1 =>
            relativeDistance
              (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
              (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
                (row (e β)))) =
            Probability.avg (fun β : L1 =>
              distanceFromCode
                (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
                  ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
                (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) := by
        apply Probability.avg_eq_of_const
        intro β
        have hspec := Classical.choose_spec (exists_structuredRow_closest_polynomial
          L0 L1 L00 extra hL0 f p β)
        have hrowβ : row (e β) = Classical.choose
            (exists_structuredRow_closest_polynomial
              L0 L1 L00 extra hL0 f p β) := by
          dsimp [row]
          rw [e.symm_apply_apply]
        rw [hrowβ]
        exact hspec.2.symm
      exact congrArg (fun z : ℝ => 2 * z) havg

theorem psSecondDegreeDistance_structuredProductWord_le_avg_column
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (d : ℕ)
    (column : structuredL00Coordinates L00 → Polynomial F)
    (hcolumn : ∀ a, (column a).natDegree ≤ d) :
    psSecondDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) d
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      Probability.avg (fun α : L00 =>
        relativeDistance
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)
          (evaluationTable (structuredColumnCoordinates L0 L1)
            (column (structuredL00CoordinateEquiv L00 α)))) := by
  let e₀ := structuredL00CoordinateEquiv L00
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  have hA : A.Nonempty := structuredL00Coordinates_nonempty L00
  have hbase := psSecondDegreeDistance_le_full_column_average
    A B d (structuredProductWord L0 L1 L00 extra hL0 f p)
    (fun a : A => structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a))
    column hcolumn (by
      intro a s
      rfl)
  let g : A → ℝ := fun a =>
    relativeDistance
      (structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a))
      (evaluationTable B (column a))
  calc
    psSecondDegreeDistance A B d
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
        Probability.avg g := by
      simpa [g, A, B, e₀] using hbase
    _ = Probability.avg (fun α : L00 => g (e₀ α)) := by
      symm
      exact avg_comp_equiv e₀ g
    _ = Probability.avg (fun α : L00 =>
        relativeDistance
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)
          (evaluationTable B (column (e₀ α)))) := by
      apply Probability.avg_eq_of_const
      intro α
      simp only [g]
      rw [e₀.symm_apply_apply]

theorem psSecondDegreeDistance_structuredProductWord_le_avg_childDistance
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) :
    psSecondDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) (Fintype.card L1 / 8 - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode (structuredColumnCoordinates L0 L1)
            ((structuredColumnCoordinates L0 L1).card / 8))
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
  let e₀ := structuredL00CoordinateEquiv L00
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let column : A → Polynomial F := fun a =>
    Classical.choose (exists_closest_reedSolomon_polynomial B (B.card / 8)
      (structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a)))
  have hBcard : B.card = Fintype.card L1 := by
    exact structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
  have hcolumn : ∀ a : A,
      (column a).natDegree ≤ Fintype.card L1 / 8 - 1 := by
    intro a
    have hdeg := (Classical.choose_spec
      (exists_closest_reedSolomon_polynomial B (B.card / 8)
        (structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a)))).1
    have hnat := degreeLessThan_natDegree_le (column a) (B.card / 8) hdeg
    simpa [column, hBcard] using hnat
  have hbase := psSecondDegreeDistance_structuredProductWord_le_avg_column
    L0 L1 L00 extra hL0 f p (Fintype.card L1 / 8 - 1) column hcolumn
  calc
    psSecondDegreeDistance A B (Fintype.card L1 / 8 - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
        Probability.avg (fun α : L00 =>
          relativeDistance
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)
            (evaluationTable B (column (e₀ α)))) := by
      simpa [A, B, e₀] using hbase
    _ = Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode B (B.card / 8))
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
      apply Probability.avg_eq_of_const
      intro α
      have hspec := Classical.choose_spec
        (exists_closest_reedSolomon_polynomial B (B.card / 8)
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))
      have hcolα : column (e₀ α) = Classical.choose
          (exists_closest_reedSolomon_polynomial B (B.card / 8)
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
        dsimp [column]
        rw [e₀.symm_apply_apply]
      rw [hcolα]
      exact hspec.2.symm

/-- The bivariate distance of the product word, with degrees `< |L₀|` in the first variable and
`< |L₁| / 8` in the second, is at most `128 · (2 · avg_β δ_row(β) + avg_α δ_col(α))`, where
`δ_row(β)` and `δ_col(α)` are the distances of the row and column restrictions of `f̂` from their
Reed–Solomon codes of degree one eighth of their length. -/
theorem psBivariateDistance_structuredProductWord_le_childDistanceAverages
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) :
    psBivariateDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1)
        (Fintype.card L0 - 1) (Fintype.card L1 / 8 - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      128 *
        (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
        Probability.avg (fun α : L00 =>
          distanceFromCode
            (reedSolomonCode (structuredColumnCoordinates L0 L1)
              ((structuredColumnCoordinates L0 L1).card / 8))
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let productWord := structuredProductWord L0 L1 L00 extra hL0 f p
  have hL00card : Fintype.card L00 = 4 * Fintype.card L0 := by
    rw [Fintype.card_eq_nat_card, hL00]
    exact additiveSupTwoClosure_card_eq_four_mul L0 u v hu hv
  have hAcard : A.card = 4 * Fintype.card L0 := by
    dsimp [A]
    rw [structuredL00Coordinates_card, hL00card]
  have hBcard : B.card = Fintype.card L1 := by
    exact structuredColumnCoordinates_card_eq_card_L1 L0 L1 hdisj
  have hA : A.Nonempty := structuredL00Coordinates_nonempty L00
  have hB : B.Nonempty := by
    let e := structuredColumnCoordinateEquiv L0 L1 hdisj
    exact ⟨(e 0 : F), (e 0).property⟩
  have hd₁ : Fintype.card L0 - 1 ≤ A.card / 4 := by
    rw [hAcard]
    omega
  have hd₂ : Fintype.card L1 / 8 - 1 ≤ B.card / 8 := by
    rw [hBcard]
    omega
  have hrowcard : ∀ β : L1,
      (structuredRowCoordinates L0 L1 L00 extra β).card =
        8 * Fintype.card L0 := by
    intro β
    exact structuredRowCoordinates_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  have hrow := psFirstDegreeDistance_structuredProductWord_le_two_mul_avg_childDistance
    L0 L1 L00 extra hL0 hdisj hextra hrowcard f p
  have hcolumn := psSecondDegreeDistance_structuredProductWord_le_avg_childDistance
    L0 L1 L00 extra hL0 hdisj f p
  have hproduct := psBivariateDistance_le_128_mul A B hA hB
    (Fintype.card L0 - 1) (Fintype.card L1 / 8 - 1) hd₁ hd₂ productWord
  have hsum :
      psFirstDegreeDistance A B (Fintype.card L0 - 1) productWord +
          psSecondDegreeDistance A B (Fintype.card L1 / 8 - 1) productWord ≤
        2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
        Probability.avg (fun α : L00 =>
          distanceFromCode
            (reedSolomonCode (structuredColumnCoordinates L0 L1)
              ((structuredColumnCoordinates L0 L1).card / 8))
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
    exact add_le_add (by simpa [A, B, productWord] using hrow)
      (by simpa [A, B, productWord] using hcolumn)
  calc
    psBivariateDistance A B (Fintype.card L0 - 1) (Fintype.card L1 / 8 - 1)
        productWord ≤
        128 *
          (psFirstDegreeDistance A B (Fintype.card L0 - 1) productWord +
            psSecondDegreeDistance A B (Fintype.card L1 / 8 - 1) productWord) := by
      exact hproduct
    _ ≤ 128 *
        (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
          Probability.avg (fun α : L00 =>
            distanceFromCode
              (reedSolomonCode (structuredColumnCoordinates L0 L1)
                ((structuredColumnCoordinates L0 L1).card / 8))
              (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end
end
end PCP.BenSassonSudan
