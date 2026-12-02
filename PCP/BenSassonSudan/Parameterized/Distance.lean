import PCP.BenSassonSudan.Recursive.GlobalConsistency
import PCP.BenSassonSudan.Recursive.StructuredConsistency

/-!
# Distance bounds for the recursive step with an explicit column degree

In the standard recursive Reed–Solomon PCPP family of Ben-Sasson–Sudan the column degree is
`card L1 / 8`. The assignment verifier of the Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan
formalization (`PCP.BGHSV05.FieldCSP.AssignmentVerifier`) needs the same argument at a smaller
column degree `d`, so the declarations here keep `d` as a parameter in the graph-code and
bivariate-distance steps. The main result, `parentDistance_le_childDistanceAverages_at_degree`,
bounds the distance of the parent word from the Reed–Solomon code of degree `|L0| · d` by the
average distances of its row and column restrictions from their codes.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- The graph polynomial `Q(X, Z_{L0}(X))` of a bivariate `Q` of degree `< |L0|` in the first
variable and `< d` in the second is a codeword of the Reed–Solomon code of degree `|L0| · d` on
`L0 ⊔ L1`. -/
theorem graphPolynomial_mem_parentCode_of_degree
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    [Fintype (↥(L0 ⊔ L1))]
    (Q : MvPolynomial (Fin 2) F) (d : ℕ) (hd : 0 < d)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d - 1) :
    (fun x : parentCoordinates (L0 ⊔ L1) =>
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval (x : F)) ∈
      reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * d) := by
  apply evaluationTable_mem_reedSolomonCode
  by_cases hzero : graphPolynomial (additiveVanishingPolynomial L0) Q = 0
  · unfold DegreeLessThan
    rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · apply (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
    have hbound := graphPolynomial_natDegree_le
      (additiveVanishingPolynomial L0) Q
      (Fintype.card L0 - 1) (d - 1) (Fintype.card L0)
      hQ₀ hQ₁
      (by rw [additiveVanishingPolynomial_natDegree])
    have htarget :
        (Fintype.card L0 - 1) + Fintype.card L0 * (d - 1) <
          Fintype.card L0 * d := by
      rw [Nat.mul_sub_left_distrib]
      have hcard : 0 < Fintype.card L0 := Fintype.card_pos
      have hmul : Fintype.card L0 ≤ Fintype.card L0 * d :=
        Nat.le_mul_of_pos_right _ hd
      omega
    exact lt_of_le_of_lt hbound htarget

theorem psSecondDegreeDistance_structuredProductWord_le_avg_childDistance_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (d : ℕ) :
    psSecondDegreeDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) (d - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
  let e₀ := structuredL00CoordinateEquiv L00
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let k := d - 1
  let column : A → Polynomial F := fun a =>
    Classical.choose (exists_closest_reedSolomon_polynomial B d
      (structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a)))
  have hcolumn : ∀ a : A, (column a).natDegree ≤ k := by
    intro a
    have hdeg := (Classical.choose_spec
      (exists_closest_reedSolomon_polynomial B d
        (structuredColumnRestriction L0 L1 L00 extra hL0 f p (e₀.symm a)))).1
    have hnat := degreeLessThan_natDegree_le (column a) d hdeg
    simpa [k] using hnat
  have hbase := psSecondDegreeDistance_structuredProductWord_le_avg_column
    L0 L1 L00 extra hL0 f p k column hcolumn
  calc
    psSecondDegreeDistance A B (d - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
        Probability.avg (fun α : L00 =>
          relativeDistance
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)
            (evaluationTable B (column (e₀ α)))) := by
      simpa [A, B, e₀, k] using hbase
    _ = Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode B d)
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
      apply Probability.avg_eq_of_const
      intro α
      have hspec := Classical.choose_spec
        (exists_closest_reedSolomon_polynomial B d
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))
      have hcolα : column (e₀ α) = Classical.choose
          (exists_closest_reedSolomon_polynomial B d
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
        dsimp [column]
        rw [e₀.symm_apply_apply]
      rw [hcolα]
      exact hspec.2.symm

theorem psBivariateDistance_structuredProductWord_le_childDistanceAverages_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (d : ℕ)
    (hd : d ≤ (structuredColumnCoordinates L0 L1).card / 8) :
    psBivariateDistance (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1)
        (Fintype.card L0 - 1) (d - 1)
        (structuredProductWord L0 L1 L00 extra hL0 f p) ≤
      128 *
        (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
        Probability.avg (fun α : L00 =>
          distanceFromCode
            (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let productWord := structuredProductWord L0 L1 L00 extra hL0 f p
  let k := d - 1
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
  have hd₂ : k ≤ B.card / 8 := by
    change k ≤ (structuredColumnCoordinates L0 L1).card / 8
    omega
  have hrowcard : ∀ β : L1,
      (structuredRowCoordinates L0 L1 L00 extra β).card =
        8 * Fintype.card L0 := by
    intro β
    exact structuredRowCoordinates_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  have hrow := psFirstDegreeDistance_structuredProductWord_le_two_mul_avg_childDistance
    L0 L1 L00 extra hL0 hdisj hextra hrowcard f p
  have hcolumn :=
    psSecondDegreeDistance_structuredProductWord_le_avg_childDistance_at_degree
      L0 L1 L00 extra hL0 f p d
  have hproduct := psBivariateDistance_le_128_mul A B hA hB
    (Fintype.card L0 - 1) k hd₁ hd₂ productWord
  have hsum :
      psFirstDegreeDistance A B (Fintype.card L0 - 1) productWord +
          psSecondDegreeDistance A B k productWord ≤
        2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
        Probability.avg (fun α : L00 =>
          distanceFromCode
            (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
    exact add_le_add (by simpa [A, B, productWord] using hrow)
      (by simpa [A, B, productWord] using hcolumn)
  calc
    psBivariateDistance A B (Fintype.card L0 - 1) (d - 1) productWord ≤
        128 *
          (psFirstDegreeDistance A B (Fintype.card L0 - 1) productWord +
            psSecondDegreeDistance A B k productWord) := by
      simpa [k] using hproduct
    _ ≤ 128 *
        (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
          Probability.avg (fun α : L00 =>
            distanceFromCode
              (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
              (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end
end
end PCP.BenSassonSudan

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

theorem parentCodeDistanceCharge_of_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (Q : MvPolynomial (Fin 2) F)
    (d : ℕ) (hd : 0 < d)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ d - 1)
    (row : L1 → Polynomial F)
    (hrow : ∀ β : L1, (row β).natDegree ≤ Fintype.card L0 - 1) :
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * d))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
      (4 / 3 : ℝ) * Probability.avg (fun β : L1 =>
        Probability.eventProb (fun a : structuredL00Coordinates L00 =>
          structuredProductWord L0 L1 L00 extra hL0 f p
              (a, structuredColumnCoordinateEquiv L0 L1 hdisj β) ≠
            psBivariateEval (structuredL00Coordinates L00)
              (structuredColumnCoordinates L0 L1) Q
              (a, structuredColumnCoordinateEquiv L0 L1 hdisj β))) +
      (32 / 3 : ℝ) * Probability.avg (fun β : L1 =>
        relativeDistance
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
            (row β))) := by
  have hmem := graphPolynomial_mem_parentCode_of_degree
    L0 L1 Q d hd hQ₀ hQ₁
  have hdist := distanceFromCode_le
    (C := reedSolomonCode (parentCoordinates (L0 ⊔ L1))
      (Fintype.card L0 * d))
    (x := fun z : parentCoordinates (L0 ⊔ L1) =>
      p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) hmem
  have htransport := parentRelativeDistance_eq_parentCoordinates
    (L0 ⊔ L1) p (graphPolynomial (additiveVanishingPolynomial L0) Q)
  have hparent := parentGraphDistanceCharge L0 L1 L00 extra hL0 hdisj
    u v hL00 hu hv hextra f p Q hQ₀ row hrow
  calc
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * d))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
        relativeDistance
          (fun z : parentCoordinates (L0 ⊔ L1) =>
            p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z))
          (evaluationTable (parentCoordinates (L0 ⊔ L1))
            (graphPolynomial (additiveVanishingPolynomial L0) Q)) := hdist
    _ = relativeDistance p (fun x : (↥(L0 ⊔ L1)) =>
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval (x : F)) := by
      simpa [evaluationTable] using htransport.symm
    _ ≤ _ := hparent

/-- The distance of the parent word `p` from the Reed–Solomon code of degree `|L0| · d` on
`L0 ⊔ L1` is at most `352` times the average distance of the row restrictions from their
degree-`/8` codes plus `512/3` times the average distance of the column restrictions from the
degree-`d` code, provided `0 < d ≤ |Z_{L0}(L₁)| / 8`. -/
theorem parentDistance_le_childDistanceAverages_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (d : ℕ) (hd : 0 < d)
    (hdmax : d ≤ (structuredColumnCoordinates L0 L1).card / 8) :
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * d))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
      352 * Probability.avg (fun β : L1 =>
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
      (512 / 3 : ℝ) * Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let productWord := structuredProductWord L0 L1 L00 extra hL0 f p
  let k := d - 1
  have hC :
      (psBivariateCode A B (Fintype.card L0 - 1) k).Nonempty := by
    exact ⟨psBivariateEval A B 0,
      psBivariateCode_zero_mem A B (Fintype.card L0 - 1) k⟩
  obtain ⟨c, hc, hmin⟩ := ps_exists_closest_word hC productWord
  rcases hc with ⟨Q, hQ₀, hQ₁, hQword⟩
  have hQdist :
      relativeDistance productWord (psBivariateEval A B Q) =
        psBivariateDistance A B (Fintype.card L0 - 1) k productWord := by
    rw [← hQword]
    exact hmin.symm
  have hrowcard : ∀ β : L1,
      (structuredRowCoordinates L0 L1 L00 extra β).card =
        8 * Fintype.card L0 := by
    intro β
    exact structuredRowCoordinates_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  let row : L1 → Polynomial F := fun β =>
    Classical.choose (exists_structuredRow_closest_polynomial
      L0 L1 L00 extra hL0 f p β)
  have hrow : ∀ β : L1, (row β).natDegree ≤ Fintype.card L0 - 1 := by
    intro β
    have hdeg : DegreeLessThan
        ((structuredRowCoordinates L0 L1 L00 extra β).card / 8)
        (row β) := by
      dsimp [row]
      exact (Classical.choose_spec (exists_structuredRow_closest_polynomial
        L0 L1 L00 extra hL0 f p β)).1
    have hnat := degreeLessThan_natDegree_le (row β)
      ((structuredRowCoordinates L0 L1 L00 extra β).card / 8) hdeg
    rw [hrowcard β] at hnat
    omega
  have hrowdist : ∀ β : L1,
      relativeDistance
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
            (row β)) =
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β) := by
    intro β
    have hspec := Classical.choose_spec
      (exists_structuredRow_closest_polynomial
        L0 L1 L00 extra hL0 f p β)
    dsimp [row]
    exact hspec.2.symm
  have hrowavg :
      Probability.avg (fun β : L1 =>
        relativeDistance
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
          (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
            (row β))) =
      Probability.avg (fun β : L1 =>
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) := by
    apply Probability.avg_eq_of_const
    intro β
    exact hrowdist β
  have hQ₁' : MvPolynomial.degreeOf 1 Q ≤ d - 1 := by
    simpa [k] using hQ₁
  have hparent := parentCodeDistanceCharge_of_degree
    L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra f p Q d hd hQ₀ hQ₁'
      row hrow
  have hprodEvent :
      Probability.avg (fun β : L1 =>
        Probability.eventProb (fun a : A =>
          productWord (a, structuredColumnCoordinateEquiv L0 L1 hdisj β) ≠
            psBivariateEval A B Q
              (a, structuredColumnCoordinateEquiv L0 L1 hdisj β))) =
      Probability.eventProb (fun z : A × B =>
        productWord z ≠ psBivariateEval A B Q z) := by
    let e := structuredColumnCoordinateEquiv L0 L1 hdisj
    let g : B → ℝ := fun b => Probability.eventProb (fun a : A =>
      productWord (a, b) ≠ psBivariateEval A B Q (a, b))
    calc
      Probability.avg (fun β : L1 =>
          Probability.eventProb (fun a : A =>
            productWord (a, e β) ≠ psBivariateEval A B Q (a, e β))) =
          Probability.avg (fun β : L1 => g (e β)) := by
        rfl
      _ = Probability.avg g := structuredColumnCoordinate_avg_comp_equiv
        L0 L1 hdisj g
      _ = Probability.eventProb (fun z : A × B =>
          productWord z ≠ psBivariateEval A B Q z) := by
        symm
        exact Probability.eventProb_prod_eq_avg_left _
  have hdistCharge :
      distanceFromCode
          (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
            (Fintype.card L0 * d))
          (fun z : parentCoordinates (L0 ⊔ L1) =>
            p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
        (4 / 3 : ℝ) *
            Probability.eventProb (fun z : A × B =>
              productWord z ≠ psBivariateEval A B Q z) +
          (32 / 3 : ℝ) *
            Probability.avg (fun β : L1 =>
              relativeDistance
                (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
                (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
                  (row β))) := by
    calc
      distanceFromCode
          (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
            (Fintype.card L0 * d))
          (fun z : parentCoordinates (L0 ⊔ L1) =>
            p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
        (4 / 3 : ℝ) * Probability.avg (fun β : L1 =>
          Probability.eventProb (fun a : structuredL00Coordinates L00 =>
            structuredProductWord L0 L1 L00 extra hL0 f p
                (a, structuredColumnCoordinateEquiv L0 L1 hdisj β) ≠
              psBivariateEval (structuredL00Coordinates L00)
                (structuredColumnCoordinates L0 L1) Q
                (a, structuredColumnCoordinateEquiv L0 L1 hdisj β))) +
          (32 / 3 : ℝ) * Probability.avg (fun β : L1 =>
            relativeDistance
              (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
              (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
                (row β))) := by
          simpa [A, B, productWord] using hparent
      _ = _ := by rw [hprodEvent]
  have hDprod :
      Probability.eventProb (fun z : A × B =>
        productWord z ≠ psBivariateEval A B Q z) =
      psBivariateDistance A B (Fintype.card L0 - 1) k productWord := by
    calc
      Probability.eventProb (fun z : A × B =>
          productWord z ≠ psBivariateEval A B Q z) =
          relativeDistance productWord (psBivariateEval A B Q) :=
        eventProb_mismatch_eq_relativeDistance _ _
      _ = psBivariateDistance A B (Fintype.card L0 - 1) k productWord := hQdist
  have hproduct :=
    psBivariateDistance_structuredProductWord_le_childDistanceAverages_at_degree
      L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra f p d hdmax
  have hproduct' :
      psBivariateDistance A B (Fintype.card L0 - 1) k productWord ≤
        128 * (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
          Probability.avg (fun α : L00 =>
            distanceFromCode
              (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
              (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
    simpa [A, B, productWord] using hproduct
  calc
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * d))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
      (4 / 3 : ℝ) *
          psBivariateDistance A B (Fintype.card L0 - 1) k productWord +
        (32 / 3 : ℝ) *
          Probability.avg (fun β : L1 =>
            relativeDistance
              (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
              (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
                (row β))) := by
      rw [← hDprod]
      exact hdistCharge
    _ ≤ (4 / 3 : ℝ) *
          (128 * (2 * Probability.avg (fun β : L1 =>
            distanceFromCode
              (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
                ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
              (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
            Probability.avg (fun α : L00 =>
              distanceFromCode
                (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
                (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)))) +
        (32 / 3 : ℝ) *
          Probability.avg (fun β : L1 =>
            relativeDistance
              (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
              (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β)
                (row β))) := by
      gcongr
    _ = 352 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
        (512 / 3 : ℝ) * Probability.avg (fun α : L00 =>
          distanceFromCode
            (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
      rw [← hrowavg]
      ring

end
end
end PCP.BenSassonSudan
