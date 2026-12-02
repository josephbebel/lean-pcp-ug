import PCP.BenSassonSudan.Recursive.StructuredConsistency
import PCP.BenSassonSudan.Distance
import Probability.Events.FiniteField

/-!
# Global consistency for the structured RS-PCPP

This file formalizes Steps 2–3 of the proof of Lemma 6.11 of Ben-Sasson–Sudan (full version):
the distance of the parent word `p` on `L₀ ⊕ L₁` from the Reed–Solomon code is bounded by
averages of the distances of the row and column restrictions from their own Reed–Solomon codes
(`parentDistance_le_childDistanceAverages`). The argument goes through a closest bivariate
polynomial `Q` to the product word, the univariate graph polynomial `Q(x, q(x))` with `q` the
vanishing polynomial of `L₀`, a root-counting charge for rows whose closest polynomial is not
the slice of `Q` (`badRowCharge`), the transversal restriction for the other rows
(`goodRowCharge`), and the reindexing of `L₀ ⊕ L₁` as `L₀ × L₁` (`supEquiv`). No soundness of
the child verifiers is assumed.
-/

namespace PCP.BenSassonSudan
section
noncomputable section
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable {L1 : AddSubgroup F}

/-- The univariate polynomial `Q(X, q(X))` obtained by substituting `q` for the second variable
of the bivariate polynomial `Q`. -/
noncomputable def graphPolynomial (q : Polynomial F)
    (Q : MvPolynomial (Fin 2) F) : Polynomial F :=
  ∑ m ∈ Q.support,
    Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * q ^ m 1

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem graphPolynomial_eval (q : Polynomial F)
    (Q : MvPolynomial (Fin 2) F) (x : F) :
    (graphPolynomial q Q).eval x =
      MvPolynomial.eval ![x, q.eval x] Q := by
  rw [graphPolynomial]
  calc
    Polynomial.eval x
        (∑ m ∈ Q.support,
          Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * q ^ m 1) =
        ∑ m ∈ Q.support, Polynomial.eval x
          (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * q ^ m 1) := by
      rw [Polynomial.eval_finsetSum]
    _ = ∑ m ∈ Q.support,
        Q.coeff m * x ^ m 0 * (q.eval x) ^ m 1 := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    _ = MvPolynomial.eval ![x, q.eval x] Q := by
      change _ = MvPolynomial.eval₂ (RingHom.id F) ![x, q.eval x] Q
      rw [MvPolynomial.eval₂_eq']
      apply Finset.sum_congr rfl
      intro m hm
      simp
      ring

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem graphPolynomial_natDegree_le
    (q : Polynomial F) (Q : MvPolynomial (Fin 2) F)
    (d₀ d₁ e : ℕ) (h₀ : MvPolynomial.degreeOf 0 Q ≤ d₀)
    (h₁ : MvPolynomial.degreeOf 1 Q ≤ d₁)
    (hq : q.natDegree ≤ e) :
    (graphPolynomial q Q).natDegree ≤ d₀ + e * d₁ := by
  unfold graphPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le _ _
  intro m hm
  have hm₀ : m 0 ≤ d₀ := by
    apply (show m 0 ≤ MvPolynomial.degreeOf 0 Q from ?_).trans h₀
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun n => n 0) hm
  have hm₁ : m 1 ≤ d₁ := by
    apply (show m 1 ≤ MvPolynomial.degreeOf 1 Q from ?_).trans h₁
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun n => n 1) hm
  calc
    (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * q ^ m 1).natDegree ≤
        (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0).natDegree +
          (q ^ m 1).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (Q.coeff m)).natDegree +
          (Polynomial.X ^ m 0).natDegree) + (q ^ m 1).natDegree := by
      exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ 0 + (m 0 + (q ^ m 1).natDegree) := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      omega
    _ ≤ m 0 + m 1 * q.natDegree := by
      have hpow : (q ^ m 1).natDegree ≤ m 1 * q.natDegree :=
        Polynomial.natDegree_pow_le
      rw [zero_add]
      exact Nat.add_le_add_left hpow (m 0)
    _ ≤ m 0 + m 1 * e := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    _ ≤ d₀ + d₁ * e := by
      exact Nat.add_le_add hm₀ (Nat.mul_le_mul_right e hm₁)
    _ = d₀ + e * d₁ := by rw [Nat.mul_comm]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem graphPolynomial_natDegree_le_paper_bound
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ Fintype.card L1 / 8 - 1)
    (hdiv : 8 ∣ Fintype.card L1) :
    (graphPolynomial (additiveVanishingPolynomial L0) Q).natDegree <
      Fintype.card L0 * (Fintype.card L1 / 8) := by
  have hq : (additiveVanishingPolynomial L0).natDegree = Fintype.card L0 :=
    additiveVanishingPolynomial_natDegree L0
  have hdeg := graphPolynomial_natDegree_le
    (additiveVanishingPolynomial L0) Q
    (Fintype.card L0 - 1) (Fintype.card L1 / 8 - 1)
    (Fintype.card L0) hQ₀ hQ₁ (by simp [hq])
  have hn0 : 1 ≤ Fintype.card L0 := by
    exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  rcases hdiv with ⟨k, hk⟩
  have hkdiv : Fintype.card L1 / 8 = k := by omega
  have hkpos : 1 ≤ k := by
    have hn1 : 0 < Fintype.card L1 := Fintype.card_pos
    omega
  rw [hkdiv] at hdeg ⊢
  have hnk : Fintype.card L0 ≤ Fintype.card L0 * k := by
    calc
      Fintype.card L0 = Fintype.card L0 * 1 := by simp
      _ ≤ Fintype.card L0 * k := Nat.mul_le_mul_left _ hkpos
  have hdeg' :
      (graphPolynomial (additiveVanishingPolynomial L0) Q).natDegree ≤
        Fintype.card L0 * k - 1 := by
    calc
      (graphPolynomial (additiveVanishingPolynomial L0) Q).natDegree ≤
          (Fintype.card L0 - 1) + Fintype.card L0 * (k - 1) := hdeg
      _ = Fintype.card L0 * k - 1 := by
        rw [Nat.mul_sub_left_distrib]
        omega
  have hprodpos : 0 < Fintype.card L0 * k :=
    Nat.mul_pos (by omega) (by omega)
  exact hdeg'.trans_lt (Nat.sub_lt hprodpos (by omega))

/-- The elements of the subgroup `L`, as a `Finset` of the field: the coordinate set of the
Reed–Solomon code on `L`. -/
noncomputable def parentCoordinates (L : AddSubgroup F) [Fintype L] : Finset F :=
  (Finset.univ : Finset L).image (fun x : L => (x : F))

/-- The bijection between `L` and its coordinate set `parentCoordinates L`. -/
noncomputable def parentCoordinateEquiv (L : AddSubgroup F) [Fintype L] :
    L ≃ parentCoordinates L := by
  apply Equiv.ofBijective
    (fun x : L => ⟨(x : F), by
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : parentCoordinates L => (z : F)) h)
  · intro z
    rcases Finset.mem_image.mp z.property with ⟨x, _hx, hxz⟩
    exact ⟨x, Subtype.ext hxz⟩

omit [Fintype F] [CharP F 2] in
theorem parentCoordinateEquiv_apply (L : AddSubgroup F) [Fintype L]
    (x : L) : (parentCoordinateEquiv L x : F) = (x : F) := by
  rfl

omit [Fintype F] [CharP F 2] in
theorem parentCoordinates_card (L : AddSubgroup F) [Fintype L] :
    (parentCoordinates L).card = Fintype.card L := by
  unfold parentCoordinates
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact Subtype.ext h

omit [CharP F 2] in
theorem parentRelativeDistance_eq_parentCoordinates
    (L : AddSubgroup F) [Fintype L]
    (p : L → F) (P : Polynomial F) :
    relativeDistance p (fun x : L => P.eval (x : F)) =
      relativeDistance
        (fun z : parentCoordinates L =>
          p ((parentCoordinateEquiv L).symm z))
        (evaluationTable (parentCoordinates L) P) := by
  let e := parentCoordinateEquiv L
  rw [← eventProb_mismatch_eq_relativeDistance p
    (fun x : L => P.eval (x : F))]
  rw [Probability.eventProb_equiv e]
  · exact eventProb_mismatch_eq_relativeDistance
      (fun z : parentCoordinates L => p (e.symm z))
      (evaluationTable (parentCoordinates L) P)
  · intro x
    simp [e, parentCoordinateEquiv_apply]

omit [Fintype F] [CharP F 2] in
/-- If `deg_X Q < |L₀|` and `deg_Y Q < |L₁| / 8` with `8 ∣ |L₁|`, then the graph polynomial
`Q(x, q(x))`, with `q` the vanishing polynomial of `L₀`, evaluated on `L₀ ⊔ L₁` is a codeword of
the Reed–Solomon code of degree `|L₀| · (|L₁| / 8)`. -/
theorem graphPolynomial_mem_parentCode
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    [Fintype (↥(L0 ⊔ L1))]
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ Fintype.card L1 / 8 - 1)
    (hdiv : 8 ∣ Fintype.card L1) :
    (fun x : parentCoordinates (L0 ⊔ L1) =>
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval (x : F)) ∈
      reedSolomonCode (parentCoordinates (L0 ⊔ L1))
        (Fintype.card L0 * (Fintype.card L1 / 8)) := by
  apply evaluationTable_mem_reedSolomonCode
  by_cases hzero : graphPolynomial (additiveVanishingPolynomial L0) Q = 0
  · unfold DegreeLessThan
    rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · apply (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
    exact graphPolynomial_natDegree_le_paper_bound L0 L1 Q hQ₀ hQ₁ hdiv

/-- The slice `X ↦ Q(X, y)` of the bivariate polynomial `Q` at the second coordinate `y`. -/
noncomputable def slicePolynomial (Q : MvPolynomial (Fin 2) F)
    (y : F) : Polynomial F :=
  ∑ m ∈ Q.support,
    Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * Polynomial.C y ^ m 1

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem slicePolynomial_eval (Q : MvPolynomial (Fin 2) F)
    (y x : F) :
    (slicePolynomial Q y).eval x =
      MvPolynomial.eval ![x, y] Q := by
  rw [slicePolynomial]
  calc
    Polynomial.eval x
        (∑ m ∈ Q.support,
          Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * Polynomial.C y ^ m 1) =
        ∑ m ∈ Q.support, Polynomial.eval x
          (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * Polynomial.C y ^ m 1) := by
      rw [Polynomial.eval_finsetSum]
    _ = ∑ m ∈ Q.support,
        Q.coeff m * x ^ m 0 * y ^ m 1 := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    _ = MvPolynomial.eval ![x, y] Q := by
      change _ = MvPolynomial.eval₂ (RingHom.id F) ![x, y] Q
      rw [MvPolynomial.eval₂_eq']
      apply Finset.sum_congr rfl
      intro m hm
      simp
      ring

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem slicePolynomial_natDegree_le
    (Q : MvPolynomial (Fin 2) F) (d : ℕ)
    (hQ : MvPolynomial.degreeOf 0 Q ≤ d) (y : F) :
    (slicePolynomial Q y).natDegree ≤ d := by
  unfold slicePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le _ _
  intro m hm
  have hm₀ : m 0 ≤ d := by
    apply (show m 0 ≤ MvPolynomial.degreeOf 0 Q from ?_).trans hQ
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun n => n 0) hm
  calc
    (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0 * Polynomial.C y ^ m 1).natDegree ≤
        (Polynomial.C (Q.coeff m) * Polynomial.X ^ m 0).natDegree +
          (Polynomial.C y ^ m 1).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (Q.coeff m)).natDegree +
          (Polynomial.X ^ m 0).natDegree) + (Polynomial.C y ^ m 1).natDegree := by
      exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ 0 + (m 0 + 0) := by
      have hpow : (Polynomial.C y ^ m 1).natDegree ≤ 0 := by
        calc
          (Polynomial.C y ^ m 1).natDegree ≤
              m 1 * (Polynomial.C y).natDegree :=
            Polynomial.natDegree_pow_le
          _ = 0 := by simp
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      omega
    _ ≤ d := by omega

omit [CharP F 2] in
theorem eval_mismatch_lower
    (A : Finset F) (hA : A.Nonempty) (d : ℕ)
    (P R : Polynomial F) (hP : P.natDegree ≤ d) (hR : R.natDegree ≤ d)
    (hne : P ≠ R) :
    1 - (d : ℝ) / (A.card : ℝ) ≤
      relativeDistance (evaluationTable A P) (evaluationTable A R) := by
  have hPdeg : DegreeLessThan (d + 1) P := by
    by_cases hzero : P = 0
    · simp [hzero, DegreeLessThan]
    · apply (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
      omega
  have hRdeg : DegreeLessThan (d + 1) R := by
    by_cases hzero : R = 0
    · simp [hzero, DegreeLessThan]
    · apply (Polynomial.natDegree_lt_iff_degree_lt hzero).mp
      omega
  simpa using relativeDistance_evaluationTable_ge A hA.card_pos hPdeg hRdeg hne

/-- Charge for a bad row (Lemma 6.11, Step 2). If the polynomial `R` (of degree `< |L₀|`)
chosen for row `β` differs from the slice of `Q` at `q(β)`, then the fraction of points of `L₀₀`
where the product word in column-coordinate `β` disagrees with `Q`, plus twice the distance of the
row restriction from `R`, is at least `3/4`. This is a root count: two distinct polynomials of
degree `< |L₀|` agree on fewer than `|L₀|` of the `4 |L₀|` points of `L₀₀`, and `L₀₀` is half of
the row. -/
theorem badRowCharge
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (Q : MvPolynomial (Fin 2) F)
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (R : Polynomial F) (β : L1)
    (hRdeg : R.natDegree ≤ Fintype.card L0 - 1)
    (hbad : R ≠ slicePolynomial Q
      ((additiveVanishingPolynomial L0).eval (β : F))) :
    (3 / 4 : ℝ) ≤
      Probability.eventProb (fun a : structuredL00Coordinates L00 =>
        structuredProductWord L0 L1 L00 extra hL0 f p
            (a, structuredColumnCoordinateEquiv L0 L1 hdisj β) ≠
          psBivariateEval (structuredL00Coordinates L00)
            (structuredColumnCoordinates L0 L1) Q
            (a, structuredColumnCoordinateEquiv L0 L1 hdisj β)) +
      2 * relativeDistance
        (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
        (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β) R) := by
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let e := structuredColumnCoordinateEquiv L0 L1 hdisj
  let C := structuredRowCoordinates L0 L1 L00 extra β
  let fullRow := structuredRowRestriction L0 L1 L00 extra hL0 f p β
  let slice := slicePolynomial Q
    ((additiveVanishingPolynomial L0).eval (β : F))
  have hL00card : Fintype.card L00 = 4 * Fintype.card L0 := by
    rw [Fintype.card_eq_nat_card, hL00]
    exact additiveSupTwoClosure_card_eq_four_mul L0 u v hu hv
  have hAcard : (structuredL00Coordinates L00).card = 4 * Fintype.card L0 := by
    rw [structuredL00Coordinates_card, hL00card]
  have hrowcard : ∀ β : L1,
      (structuredRowCoordinates L0 L1 L00 extra β).card =
        8 * Fintype.card L0 := by
    intro β
    exact structuredRowCoordinates_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  have hA : A.Nonempty := structuredL00Coordinates_nonempty L00
  have hAC : A ⊆ C := by
    intro a ha
    exact structuredL00Coordinates_subset_rowCoordinates
      L0 L1 L00 extra β ha
  have hratio : (C.card : ℝ) / (A.card : ℝ) = 2 := by
    dsimp [A, C]
    exact structuredRowCoordinates_card_ratio_eq_two
      L0 L1 L00 extra β hextra
  have hrestrict := psRelativeDistance_restrict_le hA hAC fullRow
    (evaluationTable C R)
  have hprodrow : ∀ a : A,
      structuredProductWord L0 L1 L00 extra hL0 f p (a, e β) =
        fullRow ⟨(a : F), hAC a.property⟩ := by
    intro a
    have hbase := structuredProductWord_row_eq L0 L1 L00 extra hL0 hdisj f p a (e β)
    rw [e.symm_apply_apply] at hbase
    simpa [A, B, C, fullRow, hAC] using hbase
  have hqrow : ∀ a : A,
      psBivariateEval A B Q (a, e β) =
        evaluationTable A slice a := by
    intro a
    simp only [psBivariateEval_apply, evaluationTable, slice]
    exact (slicePolynomial_eval Q (e β : F) (a : F)).symm
  have hrowrestrict :
      relativeDistance
          (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
          (fun a : A => evaluationTable A R a) ≤
        2 * relativeDistance fullRow (evaluationTable C R) := by
    calc
      relativeDistance
          (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
          (fun a : A => evaluationTable A R a) =
          relativeDistance
            (fun a : A => fullRow ⟨(a : F), hAC a.property⟩)
            (fun a : A => evaluationTable C R ⟨(a : F), hAC a.property⟩) := by
        congr 1
        · funext a
          exact hprodrow a
      _ ≤ (C.card : ℝ) / (A.card : ℝ) *
          relativeDistance fullRow (evaluationTable C R) := hrestrict
      _ = 2 * relativeDistance fullRow (evaluationTable C R) := by
        rw [hratio]
  have hsliceDeg : slice.natDegree ≤ Fintype.card L0 - 1 := by
    exact slicePolynomial_natDegree_le Q (Fintype.card L0 - 1)
      hQ₀ _
  have hlow := eval_mismatch_lower A hA (Fintype.card L0 - 1)
    slice R hsliceDeg hRdeg hbad.symm
  have htri := relativeDistance_triangle
    (fun a : A => evaluationTable A slice a)
    (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
    (fun a : A => evaluationTable A R a)
  have htri' :
      relativeDistance (evaluationTable A slice)
          (evaluationTable A R) ≤
        Probability.eventProb (fun a : A =>
          structuredProductWord L0 L1 L00 extra hL0 f p (a, e β) ≠
            psBivariateEval A B Q (a, e β)) +
          2 * relativeDistance fullRow (evaluationTable C R) := by
    have hsym := ps_relativeDistance_symm
      (fun a : A => evaluationTable A slice a)
      (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
    have hprodrel :
        relativeDistance
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
            (fun a : A => evaluationTable A slice a) =
          Probability.eventProb (fun a : A =>
            structuredProductWord L0 L1 L00 extra hL0 f p (a, e β) ≠
              psBivariateEval A B Q (a, e β)) := by
      calc
        relativeDistance
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
            (fun a : A => evaluationTable A slice a) =
            relativeDistance
              (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
              (fun a : A => psBivariateEval A B Q (a, e β)) := by
          congr 1
          funext a
          exact (hqrow a).symm
        _ = Probability.eventProb (fun a : A =>
            structuredProductWord L0 L1 L00 extra hL0 f p (a, e β) ≠
              psBivariateEval A B Q (a, e β)) :=
          (eventProb_mismatch_eq_relativeDistance _ _).symm
    calc
      relativeDistance (evaluationTable A slice)
          (evaluationTable A R) ≤
          relativeDistance (evaluationTable A slice)
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β)) +
            relativeDistance
              (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
              (evaluationTable A R) := htri
      _ = relativeDistance
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
              (evaluationTable A slice) +
            relativeDistance
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
              (evaluationTable A R) := by rw [hsym]
      _ ≤ relativeDistance
            (fun a : A => structuredProductWord L0 L1 L00 extra hL0 f p (a, e β))
              (evaluationTable A slice) +
            2 * relativeDistance fullRow (evaluationTable C R) := by
        exact add_le_add_right hrowrestrict _
      _ = Probability.eventProb (fun a : A =>
            structuredProductWord L0 L1 L00 extra hL0 f p (a, e β) ≠
              psBivariateEval A B Q (a, e β)) +
            2 * relativeDistance fullRow (evaluationTable C R) := by
        rw [hprodrel]
  have hnum :
      (3 / 4 : ℝ) ≤ 1 -
        ((Fintype.card L0 - 1 : ℕ) : ℝ) / (A.card : ℝ) := by
    have hpos : (0 : ℝ) < Fintype.card L0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L0)
    rw [hAcard, Nat.cast_mul]
    have hn1 : 1 ≤ Fintype.card L0 := by
      exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.cast_sub hn1]
    have hden : (0 : ℝ) < 4 * (Fintype.card L0 : ℝ) := by
      positivity
    apply (le_sub_iff_add_le).2
    field_simp [ne_of_gt hden]
    ring_nf
    linarith
  dsimp [A, B, C, fullRow, slice] at hlow htri' hnum ⊢
  nlinarith [hlow, htri', hnum]

/-- A choice of decomposition `x = a + b` with `a ∈ L₀`, `b ∈ L₁`, for `x ∈ L₀ ⊔ L₁`. -/
noncomputable def supInv (L0 L1 : AddSubgroup F)
    (x : ↥(L0 ⊔ L1)) : L0 × L1 :=
  let h := AddSubgroup.mem_sup.mp x.property
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩,
    ⟨Classical.choose ((Classical.choose_spec h).2),
      (Classical.choose_spec ((Classical.choose_spec h).2)).1⟩⟩

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem supInv_spec (L0 L1 : AddSubgroup F)
    (x : ↥(L0 ⊔ L1)) :
    ((supInv L0 L1 x).1 : F) + ((supInv L0 L1 x).2 : F) = (x : F) := by
  let h := AddSubgroup.mem_sup.mp x.property
  change (Classical.choose h : F) +
      (Classical.choose ((Classical.choose_spec h).2) : F) = (x : F)
  exact (Classical.choose_spec ((Classical.choose_spec h).2)).2

omit [Fintype F] [DecidableEq F] in
theorem sum_injective (L0 L1 : AddSubgroup F)
    (hdisj : L0 ⊓ L1 = ⊥) {a a' : L0} {b b' : L1}
    (h : (a : F) + (b : F) = (a' : F) + (b' : F)) :
    a = a' ∧ b = b' := by
  have hsum0 :
      ((a : F) + (a' : F)) + ((b : F) + (b' : F)) = 0 := by
    calc
      ((a : F) + (a' : F)) + ((b : F) + (b' : F)) =
          ((a : F) + (b : F)) + ((a' : F) + (b' : F)) := by ac_rfl
      _ = ((a' : F) + (b' : F)) + ((a' : F) + (b' : F)) := by rw [h]
      _ = 0 := CharTwo.add_self_eq_zero _
  have hsum : (a : F) + (a' : F) = (b : F) + (b' : F) :=
    CharTwo.add_eq_zero.mp hsum0
  have hL0 : (a : F) + (a' : F) ∈ L0 := L0.add_mem a.property a'.property
  have hL1 : (a : F) + (a' : F) ∈ L1 := by
    rw [hsum]
    exact L1.add_mem b.property b'.property
  have hbot : (a : F) + (a' : F) ∈ (⊥ : AddSubgroup F) := by
    rw [← hdisj]
    exact ⟨hL0, hL1⟩
  have hzero : (a : F) + (a' : F) = 0 := hbot
  have ha : a = a' := by
    apply Subtype.ext
    exact CharTwo.add_eq_zero.mp hzero
  have hbzero : (b : F) + (b' : F) = 0 := by rw [← hsum, hzero]
  have hb : b = b' := by
    apply Subtype.ext
    exact CharTwo.add_eq_zero.mp hbzero
  exact ⟨ha, hb⟩

/-- The direct-sum equivalence `L₀ × L₁ ≃ L₀ ⊔ L₁`, `(a, b) ↦ a + b`, when `L₀ ⊓ L₁ = ⊥`. -/
noncomputable def supEquiv (L0 L1 : AddSubgroup F)
    (hdisj : L0 ⊓ L1 = ⊥) : L0 × L1 ≃ ↥(L0 ⊔ L1) where
  toFun z := ⟨(z.1 : F) + (z.2 : F),
    (L0 ⊔ L1).add_mem (AddSubgroup.mem_sup_left z.1.property)
      (AddSubgroup.mem_sup_right z.2.property)⟩
  invFun := supInv L0 L1
  left_inv := by
    intro z
    dsimp [supInv]
    have hsum :
        ((supInv L0 L1
          ⟨(z.1 : F) + (z.2 : F),
            (L0 ⊔ L1).add_mem (AddSubgroup.mem_sup_left z.1.property)
              (AddSubgroup.mem_sup_right z.2.property)⟩).1 : F) +
          ((supInv L0 L1
            ⟨(z.1 : F) + (z.2 : F),
              (L0 ⊔ L1).add_mem (AddSubgroup.mem_sup_left z.1.property)
                (AddSubgroup.mem_sup_right z.2.property)⟩).2 : F) =
        (z.1 : F) + (z.2 : F) := by
      exact supInv_spec L0 L1
        ⟨(z.1 : F) + (z.2 : F),
          (L0 ⊔ L1).add_mem (AddSubgroup.mem_sup_left z.1.property)
            (AddSubgroup.mem_sup_right z.2.property)⟩
    have hpair := sum_injective L0 L1 hdisj hsum
    exact Prod.ext hpair.1 hpair.2
  right_inv := by
    intro x
    dsimp [supInv]
    apply Subtype.ext
    exact supInv_spec L0 L1 x

/-- The transversal point `(a + b, q(b))` of the extended domain, for `(a, b) ∈ L₀ × L₁`, where
`q` is the vanishing polynomial of `L₀`. -/
noncomputable def graphPoint
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (z : L0 × L1) :
    structuredExtendedDomain L0 L1 L00 extra := by
  let pt : F × F := ((z.1 : F) + (z.2 : F),
    (additiveVanishingPolynomial L0).eval (z.2 : F))
  have ht : pt ∈ structuredTransversalDomain L0 L1 := by
    change ∃ β : L1, pt.1 ∈ additiveAffineCoset L0 (β : F) ∧
      pt.2 = (additiveVanishingPolynomial L0).eval (β : F)
    refine ⟨z.2, ?_, rfl⟩
    exact ⟨z.1, rfl⟩
  exact ⟨pt, Or.inr ht⟩

omit [Fintype F] [DecidableEq F] in
theorem graphPoint_mem_transversal
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (z : L0 × L1) :
    (graphPoint L0 L1 L00 extra z).1 ∈
      structuredTransversalDomain L0 L1 := by
  change ((z.1 : F) + (z.2 : F),
      (additiveVanishingPolynomial L0).eval (z.2 : F)) ∈
    structuredTransversalDomain L0 L1
  change ∃ β : L1, ((z.1 : F) + (z.2 : F),
      (additiveVanishingPolynomial L0).eval (z.2 : F)).1 ∈
        additiveAffineCoset L0 (β : F) ∧
      ((z.1 : F) + (z.2 : F),
        (additiveVanishingPolynomial L0).eval (z.2 : F)).2 =
        (additiveVanishingPolynomial L0).eval (β : F)
  exact ⟨z.2, ⟨z.1, rfl⟩, rfl⟩

/-- The extended function `f̂` read on the transversal, as a word on `L₀ × L₁`: its value at
`(a, b)` is `f̂(a + b, q(b))`. -/
noncomputable def transversalWord
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) : L0 × L1 → F :=
  fun z => structuredExtendedFunction L0 L1 L00 extra f p
    (graphPoint L0 L1 L00 extra z)

omit [Fintype F] [DecidableEq F] in
theorem transversalWord_eq_parent
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hdisj : L0 ⊓ L1 = ⊥)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (z : L0 × L1) :
    transversalWord L0 L1 L00 extra f p z =
      p (supEquiv L0 L1 hdisj z) := by
  have ht := graphPoint_mem_transversal L0 L1 L00 extra z
  rw [transversalWord,
    structuredExtendedFunction_of_transversal L0 L1 L00 extra f p
      (graphPoint L0 L1 L00 extra z) ht]
  simp only [structuredTransversalFunction]
  apply congrArg p
  apply Subtype.ext
  rfl

theorem graph_parent_distance_eq
    (L0 L1 : AddSubgroup F) [Fintype L0] [Fintype L1]
    [Fintype (↥(L0 ⊔ L1))]
    (hdisj : L0 ⊓ L1 = ⊥)
    (p : (↥(L0 ⊔ L1)) → F) (P : Polynomial F) :
    relativeDistance p (fun x => P.eval (x : F)) =
      relativeDistance
        (fun z : L0 × L1 => p (supEquiv L0 L1 hdisj z))
        (fun z : L0 × L1 => P.eval ((z.1 : F) + (z.2 : F))) := by
  rw [← eventProb_mismatch_eq_relativeDistance,
    ← eventProb_mismatch_eq_relativeDistance]
  refine (Probability.eventProb_equiv (supEquiv L0 L1 hdisj)
    (fun z : L0 × L1 =>
      p (supEquiv L0 L1 hdisj z) ≠
        P.eval ((supEquiv L0 L1 hdisj z : F)))
    (fun x : ↥(L0 ⊔ L1) => p x ≠ P.eval (x : F)) ?_).symm
  intro z
  rfl

/-- The coset `L₀ + β` as a `Finset` of the field: the transversal part of row `β`. -/
def transversalCoordinates (L0 : AddSubgroup F) (β : L1)
    [Fintype L0] : Finset F :=
  Finset.univ.image (fun a : L0 => (a : F) + (β : F))

omit [Fintype F] [CharP F 2] in
theorem transversalCoordinates_card
    (L0 : AddSubgroup F) (β : L1) [Fintype L0] :
    (transversalCoordinates L0 β).card = Fintype.card L0 := by
  classical
  rw [transversalCoordinates]
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    apply Subtype.ext
    exact add_right_cancel hab)]
  simp

theorem transversalCoordinates_subset
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (β : L1) :
    transversalCoordinates L0 β ⊆
      structuredRowCoordinates L0 L1 L00 extra β := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  change (a : F) + (β : F) ∈
    (structuredRowCoordinates L0 L1 L00 extra β : Set F)
  rw [structuredRowCoordinates_coe]
  exact additiveAffineCoset_mem_structuredRowSpace
    L0 L1 L00 extra hL0 a β

/-- The bijection `L₀ ≃ L₀ + β`, `a ↦ a + β`. -/
noncomputable def transversalCoordinateEquiv
    (L0 : AddSubgroup F) (β : L1) [Fintype L0] :
    L0 ≃ transversalCoordinates L0 β := by
  let f : L0 → transversalCoordinates L0 β := fun a =>
    ⟨(a : F) + (β : F), by
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact add_right_cancel (congrArg (fun z : transversalCoordinates L0 β =>
        (z : F)) hab)
    · intro s
      have hs : (s : F) ∈
          Finset.univ.image (fun a : L0 => (a : F) + (β : F)) := by
        simpa [transversalCoordinates] using s.property
      rcases Finset.mem_image.mp hs with ⟨a, _, ha⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      exact ha
  exact Equiv.ofBijective f hf

omit [Fintype F] [CharP F 2] in
theorem transversalCoordinateEquiv_apply
    (L0 : AddSubgroup F) (β : L1) [Fintype L0]
    (a : L0) :
    (transversalCoordinateEquiv L0 β a : F) =
      (a : F) + (β : F) := by
  rfl

theorem rowTransversal_eq
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (β : L1)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (a : L0) :
    structuredRowRestriction L0 L1 L00 extra hL0 f p β
        ⟨(a : F) + (β : F),
          transversalCoordinates_subset L0 L1 L00 extra hL0 β
            (by simp [transversalCoordinates])⟩ =
      transversalWord L0 L1 L00 extra f p (a, β) := by
  apply congrArg (structuredExtendedFunction L0 L1 L00 extra f p)
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · rfl

omit [Fintype F] [DecidableEq F] in
theorem graph_eval_add
    (L0 : AddSubgroup F) [Fintype L0] (Q : MvPolynomial (Fin 2) F)
    (a : L0) (β : L1) :
    (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
        ((a : F) + (β : F)) =
      MvPolynomial.eval
        ![((a : F) + (β : F)),
          (additiveVanishingPolynomial L0).eval (β : F)] Q := by
  rw [graphPolynomial_eval]
  rw [additiveVanishingPolynomial_eval_add]
  rw [additiveVanishingPolynomial_eval_mem L0 a.property, zero_add]

theorem goodRowPointwise
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (Q : MvPolynomial (Fin 2) F) (R : Polynomial F) (β : L1)
    (hgood : R = slicePolynomial Q
      ((additiveVanishingPolynomial L0).eval (β : F))) (a : L0) :
    transversalWord L0 L1 L00 extra f p (a, β) ≠
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
          ((a : F) + (β : F)) ↔
      structuredRowRestriction L0 L1 L00 extra hL0 f p β
          ⟨(a : F) + (β : F),
            transversalCoordinates_subset L0 L1 L00 extra hL0 β
              (by simp [transversalCoordinates])⟩ ≠
        evaluationTable (transversalCoordinates L0 (β : L1)) R
          ⟨(a : F) + (β : F), by
            simp [transversalCoordinates]⟩ := by
  rw [rowTransversal_eq]
  rw [graph_eval_add]
  rw [hgood]
  simp only [evaluationTable_apply]
  rw [slicePolynomial_eval]

/-- Charge for a good row (Lemma 6.11, Step 2). If the polynomial `R` chosen for row `β` is the
slice of `Q` at `q(β)`, then the fraction of `a ∈ L₀` where the transversal word at `(a, β)`
disagrees with the graph polynomial is at most `8` times the distance of the row restriction from
`R`; the factor `8` is the ratio of the row size to `|L₀|`. -/
theorem goodRowCharge
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (hL0 : L0 ≤ L00)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (Q : MvPolynomial (Fin 2) F) (R : Polynomial F) (β : L1)
    (hgood : R = slicePolynomial Q
      ((additiveVanishingPolynomial L0).eval (β : F))) :
    Probability.eventProb (fun a : L0 =>
      transversalWord L0 L1 L00 extra f p (a, β) ≠
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
          ((a : F) + (β : F))) ≤
      8 * relativeDistance
        (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
        (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β) R) := by
  let T := transversalCoordinates L0 β
  let C := structuredRowCoordinates L0 L1 L00 extra β
  let e := transversalCoordinateEquiv L0 β
  let fullRow := structuredRowRestriction L0 L1 L00 extra hL0 f p β
  have hTC : T ⊆ C := by
    dsimp [T, C]
    exact transversalCoordinates_subset L0 L1 L00 extra hL0 β
  have hTcard : T.card = Fintype.card L0 := by
    exact transversalCoordinates_card L0 β
  have hCcard : C.card = 8 * Fintype.card L0 := by
    exact structuredRowCoordinates_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  have hT : T.Nonempty := by
    refine ⟨(β : F), ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hratio : (C.card : ℝ) / (T.card : ℝ) = 8 := by
    rw [hCcard, hTcard]
    have hpos : (0 : ℝ) < Fintype.card L0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L0)
    field_simp [ne_of_gt hpos]
    norm_num [Nat.cast_mul]
    ring
  have hrestrict := psRelativeDistance_restrict_le
    (A := T) (C := C) hT hTC
    fullRow (evaluationTable C R)
  have hdist :
      relativeDistance
          (fun a : L0 => transversalWord L0 L1 L00 extra f p (a, β))
          (fun a : L0 =>
            (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
              ((a : F) + (β : F))) =
        relativeDistance
          (fun t : T => fullRow ⟨(t : F), hTC t.property⟩)
          (evaluationTable T R) := by
    have hleft :
        (fun a : L0 => transversalWord L0 L1 L00 extra f p (a, β)) =
          (fun a : L0 => fullRow ⟨(e a : F), hTC (e a).property⟩) := by
      funext a
      symm
      calc
        fullRow ⟨(e a : F), hTC (e a).property⟩ =
            fullRow ⟨(a : F) + (β : F),
              transversalCoordinates_subset L0 L1 L00 extra hL0 β
                (by simp [transversalCoordinates])⟩ := by
          apply congrArg fullRow
          apply Subtype.ext
          rfl
        _ = transversalWord L0 L1 L00 extra f p (a, β) :=
          rowTransversal_eq L0 L1 L00 extra hL0 β f p a
    have hright :
        (fun a : L0 =>
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((a : F) + (β : F))) =
          (fun a : L0 => evaluationTable T R (e a)) := by
      funext a
      simp only [evaluationTable_apply]
      rw [transversalCoordinateEquiv_apply, hgood,
        slicePolynomial_eval]
      exact graph_eval_add L0 Q a β
    rw [hleft, hright]
    rw [← eventProb_mismatch_eq_relativeDistance,
      ← eventProb_mismatch_eq_relativeDistance]
    exact Probability.eventProb_equiv e _ _ (by intro a; rfl)
  rw [eventProb_mismatch_eq_relativeDistance]
  calc
    relativeDistance
        (fun a : L0 => transversalWord L0 L1 L00 extra f p (a, β))
        (fun a : L0 =>
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((a : F) + (β : F))) =
      relativeDistance
        (fun t : T => fullRow ⟨(t : F), hTC t.property⟩)
        (evaluationTable T R) := hdist
    _ ≤ (C.card : ℝ) / (T.card : ℝ) *
        relativeDistance fullRow (evaluationTable C R) := hrestrict
    _ = 8 * relativeDistance fullRow (evaluationTable C R) := by
      rw [hratio]

/-- Aggregate charge (Lemma 6.11, Step 2). For any row polynomials of degree `< |L₀|`, the
fraction of `L₀ × L₁` where the transversal word disagrees with the graph polynomial of `Q` is at
most `4/3` times the average over `β` of the row-`β` disagreement between the product word and
`Q`, plus `32/3` times the average distance of the row restrictions from the row polynomials. -/
theorem aggregateGraphCharge
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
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
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (row : L1 → Polynomial F)
    (hrow : ∀ β : L1, (row β).natDegree ≤ Fintype.card L0 - 1) :
    Probability.eventProb (fun z : L0 × L1 =>
      transversalWord L0 L1 L00 extra f p z ≠
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
          ((z.1 : F) + (z.2 : F))) ≤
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
  let q := additiveVanishingPolynomial L0
  let D : L1 → ℝ := fun β => Probability.eventProb (fun a : L0 =>
    transversalWord L0 L1 L00 extra f p (a, β) ≠
      (graphPolynomial q Q).eval ((a : F) + (β : F)))
  let M : L1 → ℝ := fun β => Probability.eventProb (fun a : structuredL00Coordinates L00 =>
    structuredProductWord L0 L1 L00 extra hL0 f p
        (a, structuredColumnCoordinateEquiv L0 L1 hdisj β) ≠
      psBivariateEval (structuredL00Coordinates L00)
        (structuredColumnCoordinates L0 L1) Q
        (a, structuredColumnCoordinateEquiv L0 L1 hdisj β))
  let R : L1 → ℝ := fun β => relativeDistance
    (structuredRowRestriction L0 L1 L00 extra hL0 f p β)
    (evaluationTable (structuredRowCoordinates L0 L1 L00 extra β) (row β))
  have hpoint : ∀ β : L1, D β ≤
      (4 / 3 : ℝ) * M β + (32 / 3 : ℝ) * R β := by
    intro β
    by_cases hgood : row β = slicePolynomial Q (q.eval (β : F))
    · have hgood0 : row β = slicePolynomial Q
          ((additiveVanishingPolynomial L0).eval (β : F)) := by
        simpa [q] using hgood
      have hgood' : D β ≤ 8 * R β := by
        dsimp [D, R, q]
        exact goodRowCharge L0 L1 L00 extra hL0
          u v hL00 hu hv hextra f p Q (row β) β hgood0
      have hM : 0 ≤ M β := by
        exact Probability.eventProb_nonneg _
      have hR : 0 ≤ R β := by
        dsimp [R]
        exact relativeDistance_nonneg _ _
      nlinarith [hgood', hM, hR]
    · have hbad := badRowCharge L0 L1 L00 extra hL0 hdisj
        u v hL00 hu hv hextra f p Q hQ₀ (row β) β (hrow β) (by
          simpa [q] using hgood)
      have hbad' : (3 / 4 : ℝ) ≤ M β + 2 * R β := by
        simpa [M, R] using hbad
      have hD : D β ≤ 1 := by
        dsimp [D]
        exact Probability.eventProb_le_one _
      have hR : 0 ≤ R β := by
        dsimp [R]
        exact relativeDistance_nonneg _ _
      nlinarith [hbad', hD, hR]
  have havg : Probability.avg D ≤ Probability.avg (fun β : L1 =>
      (4 / 3 : ℝ) * M β + (32 / 3 : ℝ) * R β) := by
    exact Probability.avg_le_avg' hpoint
  have havg_linear : Probability.avg (fun β : L1 =>
      (4 / 3 : ℝ) * M β + (32 / 3 : ℝ) * R β) =
      (4 / 3 : ℝ) * Probability.avg M + (32 / 3 : ℝ) * Probability.avg R := by
    unfold Probability.avg
    by_cases hcard : Fintype.card L1 = 0
    · have huniv : (Finset.univ : Finset L1) = ∅ := by
        simp only [Fintype.card] at hcard
        exact Finset.card_eq_zero.mp hcard
      rw [huniv, Finset.sum_empty, hcard]
      norm_num
    · have hden : (Fintype.card L1 : ℝ) ≠ 0 := by
        exact_mod_cast hcard
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      field_simp [hden]
  have hproduct : Probability.eventProb (fun z : L0 × L1 =>
      transversalWord L0 L1 L00 extra f p z ≠
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
          ((z.1 : F) + (z.2 : F))) = Probability.avg D := by
    simpa [D, q] using
      (Probability.eventProb_prod_eq_avg_left (fun z : L0 × L1 =>
        transversalWord L0 L1 L00 extra f p z ≠
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((z.1 : F) + (z.2 : F))))
  calc
    Probability.eventProb (fun z : L0 × L1 =>
        transversalWord L0 L1 L00 extra f p z ≠
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((z.1 : F) + (z.2 : F))) = Probability.avg D := hproduct
    _ ≤ Probability.avg (fun β : L1 =>
        (4 / 3 : ℝ) * M β + (32 / 3 : ℝ) * R β) := havg
    _ = (4 / 3 : ℝ) * Probability.avg M + (32 / 3 : ℝ) * Probability.avg R :=
      havg_linear
    _ =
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
        rfl

/-- The bound of `aggregateGraphCharge` for the distance of the parent word `p` on `L₀ ⊔ L₁`
from the evaluation of the graph polynomial of `Q`, after reindexing `L₀ ⊔ L₁` as `L₀ × L₁`. -/
theorem parentGraphDistanceCharge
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
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (row : L1 → Polynomial F)
    (hrow : ∀ β : L1, (row β).natDegree ≤ Fintype.card L0 - 1) :
    relativeDistance p (fun x : (↥(L0 ⊔ L1)) =>
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval (x : F)) ≤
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
  have haggr := aggregateGraphCharge L0 L1 L00 extra hL0 hdisj
    u v hL00 hu hv hextra f p Q hQ₀ row hrow
  have htrans :
      (fun z : L0 × L1 =>
        transversalWord L0 L1 L00 extra f p z) =
      (fun z : L0 × L1 => p (supEquiv L0 L1 hdisj z)) := by
    funext z
    exact transversalWord_eq_parent L0 L1 L00 extra hdisj f p z
  have hdist := graph_parent_distance_eq L0 L1 hdisj p
    (graphPolynomial (additiveVanishingPolynomial L0) Q)
  calc
    relativeDistance p (fun x : (↥(L0 ⊔ L1)) =>
        (graphPolynomial (additiveVanishingPolynomial L0) Q).eval (x : F)) =
      relativeDistance
        (fun z : L0 × L1 => p (supEquiv L0 L1 hdisj z))
        (fun z : L0 × L1 =>
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((z.1 : F) + (z.2 : F))) := hdist
    _ = relativeDistance
        (fun z : L0 × L1 =>
          transversalWord L0 L1 L00 extra f p z)
        (fun z : L0 × L1 =>
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((z.1 : F) + (z.2 : F))) := by
      rw [htrans]
    _ = Probability.eventProb (fun z : L0 × L1 =>
        transversalWord L0 L1 L00 extra f p z ≠
          (graphPolynomial (additiveVanishingPolynomial L0) Q).eval
            ((z.1 : F) + (z.2 : F))) :=
      (eventProb_mismatch_eq_relativeDistance _ _).symm
    _ ≤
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
              (row β))) := haggr

/-- The bound of `parentGraphDistanceCharge` for the distance of `p` from the Reed–Solomon code
of degree `|L₀| · (|L₁| / 8)` on `L₀ ⊔ L₁`, when `Q` also has `deg_Y Q < |L₁| / 8`, so that its
graph polynomial is a codeword (`graphPolynomial_mem_parentCode`). -/
theorem parentCodeDistanceCharge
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
    (hQ₀ : MvPolynomial.degreeOf 0 Q ≤ Fintype.card L0 - 1)
    (hQ₁ : MvPolynomial.degreeOf 1 Q ≤ Fintype.card L1 / 8 - 1)
    (hdiv : 8 ∣ Fintype.card L1)
    (row : L1 → Polynomial F)
    (hrow : ∀ β : L1, (row β).natDegree ≤ Fintype.card L0 - 1) :
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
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
  have hmem := graphPolynomial_mem_parentCode L0 L1 Q hQ₀ hQ₁ hdiv
  have hdist := distanceFromCode_le
    (C := reedSolomonCode (parentCoordinates (L0 ⊔ L1))
      (Fintype.card L0 * (Fintype.card L1 / 8)))
    (x := fun z : parentCoordinates (L0 ⊔ L1) =>
      p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) hmem
  have htransport := parentRelativeDistance_eq_parentCoordinates
    (L0 ⊔ L1) p (graphPolynomial (additiveVanishingPolynomial L0) Q)
  have hparent := parentGraphDistanceCharge L0 L1 L00 extra hL0 hdisj
    u v hL00 hu hv hextra f p Q hQ₀ row hrow
  calc
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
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

/-- Lemma 6.11, Steps 2–3, of Ben-Sasson–Sudan: the distance of the parent word `p` on
`L₀ ⊔ L₁` from the Reed–Solomon code of degree `|L₀| · (|L₁| / 8)` is at most `352` times the
average distance of the row restrictions from their Reed–Solomon codes plus `512/3` times the
average distance of the column restrictions from theirs. The proof takes `Q` closest to the
product word in the bivariate code and the closest row polynomials, and combines
`parentCodeDistanceCharge` with the bivariate bounds of
`PCP.BenSassonSudan.Recursive.StructuredConsistency`. -/
theorem parentDistance_le_childDistanceAverages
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
    (hdiv : 8 ∣ Fintype.card L1) :
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
      352 * Probability.avg (fun β : L1 =>
        distanceFromCode
          (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
            ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
          (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
      (512 / 3 : ℝ) * Probability.avg (fun α : L00 =>
        distanceFromCode
          (reedSolomonCode (structuredColumnCoordinates L0 L1)
            ((structuredColumnCoordinates L0 L1).card / 8))
          (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
  let A := structuredL00Coordinates L00
  let B := structuredColumnCoordinates L0 L1
  let productWord := structuredProductWord L0 L1 L00 extra hL0 f p
  have hC :
      (psBivariateCode A B (Fintype.card L0 - 1)
        (Fintype.card L1 / 8 - 1)).Nonempty := by
    exact ⟨psBivariateEval A B 0,
      psBivariateCode_zero_mem A B (Fintype.card L0 - 1)
        (Fintype.card L1 / 8 - 1)⟩
  obtain ⟨c, hc, hmin⟩ := ps_exists_closest_word hC productWord
  rcases hc with ⟨Q, hQ₀, hQ₁, hQword⟩
  have hQdist :
      relativeDistance productWord (psBivariateEval A B Q) =
        psBivariateDistance A B (Fintype.card L0 - 1)
          (Fintype.card L1 / 8 - 1) productWord := by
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
  have hparent := parentCodeDistanceCharge L0 L1 L00 extra hL0 hdisj
    u v hL00 hu hv hextra f p Q hQ₀ hQ₁ hdiv row hrow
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
            (Fintype.card L0 * (Fintype.card L1 / 8)))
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
            (Fintype.card L0 * (Fintype.card L1 / 8)))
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
      psBivariateDistance A B (Fintype.card L0 - 1)
        (Fintype.card L1 / 8 - 1) productWord := by
    calc
      Probability.eventProb (fun z : A × B =>
          productWord z ≠ psBivariateEval A B Q z) =
          relativeDistance productWord (psBivariateEval A B Q) :=
        eventProb_mismatch_eq_relativeDistance _ _
      _ = psBivariateDistance A B (Fintype.card L0 - 1)
          (Fintype.card L1 / 8 - 1) productWord := hQdist
  have hproduct := psBivariateDistance_structuredProductWord_le_childDistanceAverages
    L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra f p
  have hproduct' :
      psBivariateDistance A B (Fintype.card L0 - 1)
          (Fintype.card L1 / 8 - 1) productWord ≤
        128 * (2 * Probability.avg (fun β : L1 =>
          distanceFromCode
            (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
              ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
            (structuredRowRestriction L0 L1 L00 extra hL0 f p β)) +
          Probability.avg (fun α : L00 =>
            distanceFromCode
              (reedSolomonCode (structuredColumnCoordinates L0 L1)
                ((structuredColumnCoordinates L0 L1).card / 8))
              (structuredColumnRestriction L0 L1 L00 extra hL0 f p α))) := by
    simpa [A, B, productWord] using hproduct
  calc
    distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) ≤
      (4 / 3 : ℝ) *
          psBivariateDistance A B (Fintype.card L0 - 1)
            (Fintype.card L1 / 8 - 1) productWord +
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
                (reedSolomonCode (structuredColumnCoordinates L0 L1)
                  ((structuredColumnCoordinates L0 L1).card / 8))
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
            (reedSolomonCode (structuredColumnCoordinates L0 L1)
              ((structuredColumnCoordinates L0 L1).card / 8))
            (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)) := by
      rw [← hrowavg]
      ring

end
end
end PCP.BenSassonSudan
