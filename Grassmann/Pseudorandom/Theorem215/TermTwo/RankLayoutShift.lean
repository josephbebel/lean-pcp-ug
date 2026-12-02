import Grassmann.Pseudorandom.Theorem215.TermOne.SourcePairFreqBound

/-!
# Term₂ rank-layout row shift and common-ambient moments

For `Term₂` of equation (30), the term pairing `M₄` with `M₂` that Lemma 7.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), bounds. The
first result concerns the whole rank-layout `D1` sum: `D1` labels the form of `Term₂` with the
basis-(26) coordinates split into static coordinates (held fixed) and live coordinates (the `K_s`
variables, Fourier-expanded), and a rank layout of a frequency is its decomposition
`(pref, Qt, shared, left)` into a free prefix, the private `t`-block `Qt` of Lemma 3.20 and the
shared and left role blocks of equation (29). Rows are numbered by the Lean index, so row 1 is
`M₂` and row 3 is `M₄`. The file shows that in this sum the split `M₄` frequency can be
reassembled into the full row-3 frequency.

The file also proves that a uniform average over tuples indexed by `α ⊕ β` (or by a subtype and
its complement) is an iterated average, and basic facts about common-ambient fourth moments and
pair-square masses: nonnegativity, symmetry, their expression as the Section 7 hidden and
shifted-pair terms with singleton index sets, and the Parseval form.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The whole Term₂ rank-layout D1 sum, over pairs of rank layouts giving `T₁, T₃` and over
`T₂, T₄`, of `ĥ(T₁) ĥ(T₃) ĥ(T₂) ĥ(T₄)` restricted by the indicator that the row-1 frequency of
`T₂ + T₄` equals the M₄ frequency of `T₁ + T₃` written in static/live split coordinates, equals
the same sum with that indicator replaced by equality with the full row-3 frequency of
`T₁ + T₃`. This is the summed form of
`MainTheorem.Boundary.termTwo_rowOne_shift_indicator_eq_rowThree_indicator`.
-/
theorem MainTheorem.Boundary.termTwoRankLayoutPair_rowOneShift_eq_rowThreeFilter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      let T1 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 1)
                                (fun k => T2 k + T4 k) =
                              fun j =>
                                Sum.elim
                                  (fun static =>
                                    dualFrequencyAction
                                      (data.reprCoeffMapFun 3 :
                                        (Fin idx.1 → F2) →ₗ[F2]
                                          (data.form18BasisIndex → F2))
                                      (fun k => T1 k + T3 k)
                                      (data.blockSplitEquiv.symm (Sum.inl static)))
                                  (fun live =>
                                    dualFrequencyAction data.m4LiveCoeffMap
                                      (fun k => T1 k + T3 k) live)
                                  ((termOneReprSplit data) j) then
                            (1 : ℝ) else 0) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      let T1 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 1)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 3)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  rw [MainTheorem.Boundary.termTwo_rowOne_shift_indicator_eq_rowThree_indicator
    data
    (termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1) T2
    (termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2) T4]

/--
Uniform average over tuples indexed by `α ⊕ β` as an iterated average over the two coordinate
blocks: `avg F = avg_a avg_b F (Sum.elim a b)`.
-/
theorem avg_sumIndexTuple_eq_avg_avg
    {α β : Type*} {V : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype V] [Nonempty V]
    (F : HVertex (α ⊕ β) V → ℝ) :
    Probability.avg F =
      Probability.avg (fun a : HVertex α V =>
        Probability.avg (fun b : HVertex β V => F (Sum.elim a b))) := by
  classical
  calc
    Probability.avg F =
        Probability.avg (fun x : HVertex (α ⊕ β) V =>
          F (Sum.elim (fun a => x (Sum.inl a)) (fun b => x (Sum.inr b)))) := by
          apply Probability.avg_eq_of_const
          intro x
          congr 1
          funext i
          cases i <;> rfl
    _ = Probability.avg (fun a : HVertex α V =>
          Probability.avg (fun b : HVertex β V => F (Sum.elim a b))) := by
          exact Fourier.NormalForm.avg_sumArrow_eq_avg_avg
            (A := α) (B := β) (V := V)
            (F := fun a b => F (Sum.elim a b))

/--
Uniform average over tuples indexed by `α`, split by a decidable predicate `p` into an iterated
average over the coordinates in `{a // p a}` and those in its complement. This is the
predicate form of `avg_sumIndexTuple_eq_avg_avg`.
-/
theorem avg_subtypeComplIndexTuple_eq_avg_avg
    {α : Type*} {V : Type v}
    [Fintype α] [DecidableEq α] [Fintype V] [Nonempty V]
    (p : α → Prop) [DecidablePred p] (F : HVertex α V → ℝ) :
    Probability.avg F =
      Probability.avg (fun selected : HVertex {a // p a} V =>
        Probability.avg (fun complement : HVertex {a // ¬ p a} V =>
          F (fun a =>
            Sum.elim selected complement ((Equiv.sumCompl p).symm a)))) := by
  classical
  let e : {a // p a} ⊕ {a // ¬ p a} ≃ α := Equiv.sumCompl p
  calc
    Probability.avg F =
        Probability.avg (fun x : HVertex ({a // p a} ⊕ {a // ¬ p a}) V =>
          F (fun a => x (e.symm a))) := by
          exact
            (avg_comp_equiv
              (Equiv.arrowCongr e (Equiv.refl V))
              F).symm
    _ = Probability.avg (fun selected : HVertex {a // p a} V =>
          Probability.avg (fun complement : HVertex {a // ¬ p a} V =>
            F (fun a =>
              Sum.elim selected complement ((Equiv.sumCompl p).symm a)))) := by
          exact avg_sumIndexTuple_eq_avg_avg
            (F := fun x : HVertex ({a // p a} ⊕ {a // ¬ p a}) V =>
              F (fun a => x ((Equiv.sumCompl p).symm a)))

/-- The fourth moment `E_y[(commonAmbientFactor F idx C s y)⁴]` of the `s`-th common-ambient
Theorem 2.15 local factor. -/
def MainTheorem.Boundary.commonAmbientFourthMoment
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) : ℝ :=
  Probability.avg (fun y : HVertex (Fin d) V =>
    (CommonAmbient.Factor.commonAmbientFactor F idx C s y) ^ 4)

/-- Common-ambient factor fourth moments are nonnegative. -/
theorem MainTheorem.Boundary.commonAmbientFourthMoment_nonneg
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) :
    0 ≤ MainTheorem.Boundary.commonAmbientFourthMoment F idx C s := by
  unfold MainTheorem.Boundary.commonAmbientFourthMoment
  apply Probability.avg_nonneg
  intro y
  positivity

/-- The product of the fourth moments of the `s`-th and `t`-th common-ambient local factors, the
quantity that controls the pair-square mass of `s` and `t`. -/
def MainTheorem.Boundary.commonAmbientFourthMomentProduct
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) : ℝ :=
  MainTheorem.Boundary.commonAmbientFourthMoment F idx C s *
    MainTheorem.Boundary.commonAmbientFourthMoment F idx C t

/-- Common-ambient fourth-moment products are nonnegative. -/
theorem MainTheorem.Boundary.commonAmbientFourthMomentProduct_nonneg
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    0 ≤ MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t := by
  exact mul_nonneg
    (MainTheorem.Boundary.commonAmbientFourthMoment_nonneg F idx C s)
    (MainTheorem.Boundary.commonAmbientFourthMoment_nonneg F idx C t)

/-- Common-ambient pair-square masses are nonnegative. -/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_nonneg
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    0 ≤ MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass
  apply Probability.avg_nonneg
  intro y
  exact sq_nonneg _

/-- Common-ambient pair-square mass is symmetric in the two factors. -/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_comm
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C t s := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass
  apply Probability.avg_eq_of_const
  intro y
  ring

/--
A common-ambient pair-square mass is exactly the Section 7 first/third term
with singleton frequency set and the two Theorem 2.15 local factors as
coefficients.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_section7HiddenTerm13_unit
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      Fourier.Section7.hiddenTerm13
        (fun y : HVertex (Fin d) V =>
          fun _ : Unit => CommonAmbient.Factor.commonAmbientFactor F idx C s y)
        (fun y : HVertex (Fin d) V =>
          fun _ : Unit => CommonAmbient.Factor.commonAmbientFactor F idx C t y) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass Fourier.Section7.hiddenTerm13
  apply Probability.avg_eq_of_const
  intro y
  simp
  ring

/--
A common-ambient pair-square mass is also the Section 7 fourth/second term
with singleton hidden and frequency sets.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_section7HiddenTerm42_unit
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      Fourier.Section7.hiddenTerm42
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y)
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C t y) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass Fourier.Section7.hiddenTerm42
  apply Probability.avg_eq_of_const
  intro y
  simp [Probability.avg_const]
  ring

/--
A common-ambient pair-square mass is the Section 7 shifted first/third term
with singleton additive-pair and frequency sets.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_section7ShiftedPairTerm13_unit
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      Fourier.Section7.shiftedPairTerm13
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y)
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C t y) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass Fourier.Section7.shiftedPairTerm13
  apply Probability.avg_eq_of_const
  intro y
  simp [Probability.avg_const]
  ring

/--
A common-ambient pair-square mass is the Section 7 shifted fourth/second term
with singleton additive-pair and frequency sets.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_section7ShiftedPairTerm42_unit
    {l d : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      Fourier.Section7.shiftedPairTerm42
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s y)
        (fun y : HVertex (Fin d) V => fun _ : Unit => fun _ : Unit =>
          CommonAmbient.Factor.commonAmbientFactor F idx C t y) := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass Fourier.Section7.shiftedPairTerm42
  apply Probability.avg_eq_of_const
  intro y
  simp [Probability.avg_const]
  ring

/--
Parseval form of a common-ambient pair-square mass: it is the full Fourier
coefficient-square mass of the product of the two local factors.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_fourierCoeff_sq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      ∑ T : Fin d → V,
        (fourierCoeff B
          (fun y : HVertex (Fin d) V =>
            CommonAmbient.Factor.commonAmbientFactor F idx C s y *
              CommonAmbient.Factor.commonAmbientFactor F idx C t y) T) ^ 2 := by
  rw [sum_fourierCoeff_sq_eq_avg_sq B hB]
  rfl


end Grassmann.Pseudorandom
