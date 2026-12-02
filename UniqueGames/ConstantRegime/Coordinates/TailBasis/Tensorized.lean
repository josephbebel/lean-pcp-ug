import Invariance.MOO.PropHyperconCoeff
import Gaussian.Measure.MeanComplex
import UniqueGames.LongCode.Fourier
import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import Gaussian.Linear.MultilinearParseval

/-!
# Tensorized coordinate basis and its factorization
-/

namespace UniqueGames.ConstantRegime.TailBasisTensorizedLegacy

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

def longCodePaperCoordinateTailDiscretePoint
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) : LongCodePoint q R :=
  fun j => if r ≤ j.1 then β j else 0

noncomputable def longCodePaperCoordinateHeadGaussianSupport
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) : Finset (longCodePaperGaussianIndex q R) :=
  ((Finset.univ.filter (fun j : Fin R => j.1 < r ∧ β j ≠ 0)).attach.image
    (fun j =>
      (j.1, ⟨β j.1, (Finset.mem_filter.mp j.2).2.2⟩)))

def longCodePaperCoordinateHeadGaussianMonomial
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.prod
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β)
    (fun p => (z ((longCodePaperGaussianEquiv q R) p) : ℂ))

def longCodePaperCoordinateTailDiscreteProd
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) : ℂ :=
  Finset.prod
    (Finset.univ.filter (fun j : Fin R => r ≤ j.1))
    (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)

theorem mem_longCodePaperCoordinateHeadGaussianSupport
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (p : longCodePaperGaussianIndex q R) :
    p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
      ↔
    p.1.1 < r ∧ β p.1 = p.2.1 := by
  classical
  unfold longCodePaperCoordinateHeadGaussianSupport
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    rcases Finset.mem_filter.mp j.2 with ⟨_, hjlt, _⟩
    refine ⟨hjlt, ?_⟩
    rfl
  · intro hp
    rcases hp with ⟨hpr, hpβ⟩
    let j : {j // j ∈ Finset.univ.filter (fun j : Fin R => j.1 < r ∧ β j ≠ 0)} :=
      ⟨p.1, by
        refine Finset.mem_filter.mpr ?_
        refine ⟨by simp, hpr, ?_⟩
        rw [hpβ]
        exact p.2.2⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨j, Finset.mem_attach _ _, ?_⟩
    ext <;> simp [j, hpβ]

theorem longCodePaperCoordinateHeadGaussianSupport_eq_iff
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
      =
    longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
      ↔
    ∀ j : Fin R, j.1 < r → β j = β' j := by
  constructor
  · intro hsupport j hj
    by_cases hβ : β j = 0
    · by_cases hβ' : β' j = 0
      · simp [hβ, hβ']
      · let p : longCodePaperGaussianIndex q R := (j, ⟨β' j, hβ'⟩)
        have hp' :
            p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' := by
          exact (mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' p).2
            ⟨hj, by simp [p]⟩
        have hp :
            p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β := by
          simpa [hsupport] using hp'
        have hEq : β j = β' j := by
          simpa [p] using
            (mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β p).1 hp |>.2
        have hzero' : β' j = 0 := hEq.symm.trans hβ
        exact (hβ' hzero').elim
    · let p : longCodePaperGaussianIndex q R := (j, ⟨β j, hβ⟩)
      have hp :
          p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β := by
        exact (mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β p).2
          ⟨hj, by simp [p]⟩
      have hp' :
          p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' := by
        simpa [hsupport] using hp
      simpa [p] using
        ((mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' p).1 hp' |>.2).symm
  · intro hβ
    ext p
    by_cases hp : p.1.1 < r
    · simp [mem_longCodePaperCoordinateHeadGaussianSupport, hp, hβ p.1 hp]
    · simp [mem_longCodePaperCoordinateHeadGaussianSupport, hp]

theorem longCodePaperCoordinateTailDiscretePoint_eq_iff
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β
      =
    longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β'
      ↔
    ∀ j : Fin R, r ≤ j.1 → β j = β' j := by
  constructor
  · intro h j hj
    have hfun := congrArg (fun f : LongCodePoint q R => f j) h
    simpa [longCodePaperCoordinateTailDiscretePoint, hj] using hfun
  · intro hβ
    funext j
    by_cases hj : r ≤ j.1
    · simp [longCodePaperCoordinateTailDiscretePoint, hj, hβ j hj]
    · simp [longCodePaperCoordinateTailDiscretePoint, hj]

theorem prod_filter_ge_longCodePaperDiscreteFactor_eq_longCodeChar_tail
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β x : LongCodePoint q R) :
    longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β x
      =
    longCodeChar (q := q)
      (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) x := by
  calc
    longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β x
      =
    ∏ j : Fin R,
      longCodePaperDiscreteFactor (q := q) (R := R)
        (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) j x := by
      unfold longCodePaperCoordinateTailDiscreteProd
      symm
      rw [show
          (∏ j : Fin R,
            longCodePaperDiscreteFactor (q := q) (R := R)
              (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) j x)
            =
          ∏ j : Fin R,
            if r ≤ j.1 then
              longCodePaperDiscreteFactor (q := q) (R := R) β j x
            else
              1 by
            refine Finset.prod_congr rfl ?_
            intro j hj
            by_cases hjr : r ≤ j.1
            · simp [longCodePaperCoordinateTailDiscretePoint, longCodePaperDiscreteFactor, hjr]
            · simp [longCodePaperCoordinateTailDiscretePoint, longCodePaperDiscreteFactor, hjr]]
      simpa [longCodePaperCoordinateTailDiscreteProd] using
        (Finset.prod_ite_mem
          (s := (Finset.univ : Finset (Fin R)))
          (t := Finset.univ.filter (fun j : Fin R => r ≤ j.1))
          (f := fun j : Fin R =>
            longCodePaperDiscreteFactor (q := q) (R := R) β j x))
    _ = longCodeChar (q := q)
          (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) x := by
      simpa using
        (prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar (q := q) (R := R)
          (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) x)

theorem longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z
      =
    Finset.prod
      ((longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).image
        (longCodePaperGaussianEquiv q R))
      (fun i => (z i : ℂ)) := by
  classical
  unfold longCodePaperCoordinateHeadGaussianMonomial
  exact
    (Finset.prod_image
      (s := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β)
      (g := longCodePaperGaussianEquiv q R)
      (f := fun i => (z i : ℂ))
      (fun _ _ _ _ hpp' => (longCodePaperGaussianEquiv q R).injective hpp')).symm

theorem avg_longCodePaperCoordinateTailDiscreteProd_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    avgC (fun x : LongCodePoint q R =>
      longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β' x *
        conj (longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β x))
      =
    if longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β'
        =
        longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β
      then 1 else 0 := by
  calc
    avgC (fun x : LongCodePoint q R =>
        longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β' x *
          conj (longCodePaperCoordinateTailDiscreteProd (q := q) (R := R) r β x))
      =
    avgC (fun x : LongCodePoint q R =>
      longCodeChar (q := q)
        (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β') x *
        conj
          (longCodeChar (q := q)
            (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β) x)) := by
        refine avgC_eq_of_const ?_
        intro x
        simp [prod_filter_ge_longCodePaperDiscreteFactor_eq_longCodeChar_tail]
    _ =
    if longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β'
          =
          longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β
      then 1 else 0 := by
        simpa [avgC] using
          (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R)
            (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β')
            (longCodePaperCoordinateTailDiscretePoint (q := q) (R := R) r β))

theorem integrable_longCodePaperCoordinateHeadGaussianMonomial_mul_conj
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    Integrable
      (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
          conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))
      (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) := by
  classical
  let S :=
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β').image
      (longCodePaperGaussianEquiv q R)
  let T :=
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).image
      (longCodePaperGaussianEquiv q R)
  have hpoint :
      (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
          conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))
        =
      fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ) := by
    funext z
    rw [longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image,
      longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image]
    simp [S, T]
  have hreal :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      Gaussian.Multilinear.integrable_monomial_mul_monomial
        (n := longCodePaperGaussianDim q R) S T
  have hcomplex :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) :=
    hreal.ofReal
  simpa [hpoint] using hcomplex

/-- Noisy `(2,3,η)` input for the paper-coordinate tail basis. -/
def MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      ∀ c : LongCodePoint q R → ℂ,
        MemLp
          (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              p.1 p.2)
          3
          μ
        ∧
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          ≤
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

theorem mooUniformQaryPaperCoordinateTailBasisAveragedCubeBound_of_hypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η) :
    MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound q := by
  intro d R k
  by_cases hd0 : d = 0
  · subst d
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp
    · dsimp
      intro c
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      have hzero :
          (fun p : LongCodePoint q (R + 1) ×
              (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2)
            =
          (fun _ => (0 : ℂ)) := by
        funext p
        simp [longCodePaperCoordinateTailBasisSumC]
      have hzero_point :
          ∀ p : LongCodePoint q (R + 1) ×
              (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2 = 0 := by
        intro p
        simpa using congrFun hzero p
      have hint0 :
          ∫ p : LongCodePoint q (R + 1) ×
              (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
              ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2‖ ^ (3 : ℝ)
            ∂μ
            =
          0 := by
        simp [hzero_point]
      refine ⟨?_, ?_⟩
      · simp [hzero]
      · rw [hint0]
        simp
  · rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨d0, rfl⟩
    refine ⟨(η⁻¹ : ℝ) ^ (3 * d0 : ℕ), by positivity, ?_, ?_⟩
    · have hsqrt : Real.sqrt q + 2 ≤ 8 * Real.sqrt q := by
        have hsq : (1 : ℝ) ≤ Real.sqrt q := by
          have hq : (1 : ℝ) ≤ q := by
            exact_mod_cast (show 1 ≤ q from Nat.succ_le_of_lt (Nat.pos_of_neZero q))
          nlinarith [Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity),
            Real.sqrt_nonneg (q : ℝ)]
        linarith
      calc
        (Real.sqrt q + 2) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ))
          ≤
        (8 * Real.sqrt q) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) := by
            exact mul_le_mul_of_nonneg_right hsqrt (by positivity)
        _ = (η⁻¹ : ℝ) ^ (3 : ℕ) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) := by rw [hηcube]
        _ = (η⁻¹ : ℝ) ^ (3 * (d0 + 1) : ℕ) := by
            rw [← pow_add]
            congr 1
            omega
        _ = (8 * Real.sqrt q) ^ (d0 + 1) := by
            rw [pow_mul, hηcube]
    · dsimp
      intro c
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      let s : Finset (LongCodePoint q R) :=
        Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d0 + 1)
      let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) (d0 + 1) k a p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
      let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (a β) else 0
      let a : LongCodePoint q R → ℂ := fun β =>
        ((((η ^ longCodeDegree (q := q) β)⁻¹ : ℝ) : ℂ) * c β)
      have hscale :
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * a β)) = c := by
        funext β
        dsimp [a]
        have hpow_ne : (η ^ longCodeDegree (q := q) β : ℝ) ≠ 0 := by
          exact pow_ne_zero _ (ne_of_gt hη0)
        have hmulR : (η ^ longCodeDegree (q := q) β : ℝ) *
              (η ^ longCodeDegree (q := q) β)⁻¹ = 1 := by
          field_simp [hpow_ne]
        have hmulC :
            (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) *
              (((η ^ longCodeDegree (q := q) β)⁻¹ : ℝ) : ℂ)) = 1 := by
          exact_mod_cast hmulR
        have hmulCc := congrArg (fun z : ℂ => z * c β) hmulC
        simpa [mul_assoc] using hmulCc
      have hsdeg :
          ∀ β ∈ s, longCodeDegree (q := q) β ≤ d0 := by
        intro β hβ
        exact Nat.lt_succ_iff.mp ((Finset.mem_filter.mp hβ).2)
      have hnoise :
          ∀ a0 : LongCodePoint q R → ℂ,
            moment3 (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * a0 β))
              ≤
            (moment2 a0) ^ (3 / 2 : ℝ) := by
        intro a0
        unfold moment3 moment2
        simpa [μx, μz, μ] using (hHC (d0 + 1) k a0).2
      have hdiag :
          ∀ a0 : LongCodePoint q R → ℂ,
            moment2 a0 = Finset.sum s (fun β => Complex.normSq (a0 β)) := by
        intro a0
        simp [moment2, s, Finset.sum_filter]
      have hmain :=
        Invariance.MOO.cubicMoment_le_of_noisy23 s (fun β => longCodeDegree (q := q) β) d0
          moment3 moment2 η hη0 hη1 hnoise hdiag c hsdeg
      have hmem :
          MemLp
            (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
              longCodePaperCoordinateTailBasisSumC (q := q) (R := R) (d0 + 1) k c p.1 p.2)
            3
            μ := by
        have hscaled_mem := (hHC (d0 + 1) k a).1
        convert hscaled_mem using 1
        funext p
        rw [hscale]
      refine ⟨?_, ?_⟩
      · simpa [μx, μz, μ] using hmem
      · unfold moment3 at hmain
        have hmoment2 :
            moment2 c
              =
            ∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0 := rfl
        have hpow :
            ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ)
              =
            ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) *
              (∑ β : LongCodePoint q R,
                if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          rw [hmoment2]
        simpa [μx, μz, μ] using hmain.trans_eq hpow

end

end UniqueGames.ConstantRegime.TailBasisTensorizedLegacy
