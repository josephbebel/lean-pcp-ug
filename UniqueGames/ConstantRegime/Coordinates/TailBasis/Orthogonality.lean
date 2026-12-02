import Gaussian.Measure.MeanComplex
import UniqueGames.ConstantRegime.Coordinates.TailBasis.Core
import Gaussian.Linear.MultilinearParseval

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.Orthogonality

Orthogonality of the mixed paper-coordinate tail basis in `avg × gaussianMean`.

This file continues the clean tail-basis route from
`LongCodeMOOPaperCoordinateTailBasisCore`. The discrete tail factor is already handled there;
here we isolate the head Gaussian monomial and prove the mixed orthogonality theorem
for a single basis element.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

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
    exact ⟨hjlt, rfl⟩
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
            ((mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β p).1 hp).2
        exact (hβ' (hEq.symm.trans hβ)).elim
    · let p : longCodePaperGaussianIndex q R := (j, ⟨β j, hβ⟩)
      have hp :
          p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β := by
        exact (mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β p).2
          ⟨hj, by simp [p]⟩
      have hp' :
          p ∈ longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' := by
        simpa [hsupport] using hp
      simpa [p] using
        (((mem_longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β' p).1 hp').2).symm
  · intro hβ
    ext p
    by_cases hp : p.1.1 < r
    · simp [mem_longCodePaperCoordinateHeadGaussianSupport, hp, hβ p.1 hp]
    · simp [mem_longCodePaperCoordinateHeadGaussianSupport, hp]

theorem longCodePaperCoordinateTailBasisDiscretePoint_eq_iff
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β
      =
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β'
      ↔
    ∀ j : Fin R, r ≤ j.1 → β j = β' j := by
  constructor
  · intro h j hj
    have hfun := congrArg (fun f : LongCodePoint q R => f j) h
    simpa [longCodePaperCoordinateTailBasisDiscretePoint, hj] using hfun
  · intro hβ
    funext j
    by_cases hj : r ≤ j.1
    · simp [longCodePaperCoordinateTailBasisDiscretePoint, hj, hβ j hj]
    · simp [longCodePaperCoordinateTailBasisDiscretePoint, hj]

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

theorem longCodePaperCoordinateTailBasisHeadGaussianProd_eq_headGaussianMonomial
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateTailBasisHeadGaussianProd (q := q) (R := R) r β z
      =
    longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z := by
  classical
  let s : Finset (Fin R) := Finset.univ.filter (fun j : Fin R => j.1 < r)
  let t : Finset (Fin R) := s.filter (fun j : Fin R => β j ≠ 0)
  have hs :
      Finset.prod t
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)
        =
      Finset.prod s
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) := by
    exact Finset.prod_filter_of_ne (s := s)
      (f := fun j : Fin R => longCodePaperGaussianFactor (q := q) (R := R) β j z)
      (p := fun j : Fin R => β j ≠ 0)
      (by
        intro j hj hne
        by_cases hβ : β j = 0
        · simp [longCodePaperGaussianFactor, hβ] at hne
        · exact hβ)
  have ht :
      Finset.prod t
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)
        =
      Finset.prod t.attach
        (fun j =>
          (z ((longCodePaperGaussianEquiv q R)
            (j.1, ⟨β j.1, (Finset.mem_filter.mp j.2).2⟩)) : ℂ)) := by
    rw [← Finset.prod_attach t]
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hβ : β j.1 ≠ 0 := (Finset.mem_filter.mp j.2).2
    simp [longCodePaperGaussianFactor, hβ]
  calc
    longCodePaperCoordinateTailBasisHeadGaussianProd (q := q) (R := R) r β z
      = Finset.prod s
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) := rfl
    _ = Finset.prod t
          (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) := by
      simpa [s, t] using hs.symm
    _ =
        Finset.prod t.attach
          (fun j =>
            (z ((longCodePaperGaussianEquiv q R)
              (j.1, ⟨β j.1, (Finset.mem_filter.mp j.2).2⟩)) : ℂ)) := ht
    _ =
        Finset.prod (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β)
          (fun p => (z ((longCodePaperGaussianEquiv q R) p) : ℂ)) := by
      let e :
          {j // j ∈ t} → longCodePaperGaussianIndex q R :=
        fun j => (j.1, ⟨β j.1, (Finset.mem_filter.mp j.2).2⟩)
      have himage :
          Finset.prod t.attach
            (fun j => (z ((longCodePaperGaussianEquiv q R) (e j)) : ℂ))
            =
          Finset.prod (t.attach.image e)
            (fun p => (z ((longCodePaperGaussianEquiv q R) p) : ℂ)) := by
        symm
        rw [Finset.prod_image]
        · intro j _ j' _ hEq
          exact Subtype.ext (congrArg Prod.fst hEq)
      have hsupp :
          t.attach.image e
            =
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β := by
        ext p
        constructor
        · intro hp
          rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
          have hjt : j.1 ∈ t := j.2
          have hjs : j.1 ∈ s := (Finset.mem_filter.mp hjt).1
          have hjr : j.1.1 < r := (Finset.mem_filter.mp hjs).2
          exact (mem_longCodePaperCoordinateHeadGaussianSupport
            (q := q) (R := R) r β (e j)).2 ⟨hjr, rfl⟩
        · intro hp
          have hp' := (mem_longCodePaperCoordinateHeadGaussianSupport
            (q := q) (R := R) r β p).1 hp
          refine Finset.mem_image.mpr ?_
          refine ⟨⟨p.1, ?_⟩, Finset.mem_attach _ _, ?_⟩
          · refine Finset.mem_filter.mpr ?_
            refine ⟨?_, ?_⟩
            · refine Finset.mem_filter.mpr ?_
              exact ⟨by simp, hp'.1⟩
            · rw [hp'.2]
              exact p.2.2
          · ext <;> simp [e, hp'.2]
      simpa [hsupp] using himage
    _ = longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z := by
      unfold longCodePaperCoordinateHeadGaussianMonomial
      rfl

theorem longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z
      =
    longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z *
      longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x := by
  rw [longCodePaperCoordinateTailBasisC_eq_headGaussianProd_mul_discreteProd,
    longCodePaperCoordinateTailBasisHeadGaussianProd_eq_headGaussianMonomial]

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
    simpa [_root_.gaussianPi] using
      Gaussian.Multilinear.integrable_monomial_mul_monomial
        (n := longCodePaperGaussianDim q R) S T
  have hcomplex :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) := by
    exact (MeasureTheory.Integrable.ofReal (𝕜 := ℂ) hreal)
  simpa [hpoint] using hcomplex

theorem gaussianMeanC_longCodePaperCoordinateHeadGaussianMonomial_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
          conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))
      =
    if longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
        =
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
      then 1 else 0 := by
  classical
  let S0 := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
  let T0 := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
  let S := S0.image (longCodePaperGaussianEquiv q R)
  let T := T0.image (longCodePaperGaussianEquiv q R)
  have hpoint :
      ∀ z : Fin (longCodePaperGaussianDim q R) → ℝ,
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
            conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)
          =
        (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ) := by
    intro z
    rw [longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image,
      longCodePaperCoordinateHeadGaussianMonomial_eq_prod_image]
    simp [S0, T0, S, T, Complex.ofReal_mul]
  have hgaussR :
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          (Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)))
        =
      if S = T then 1 else 0 := by
    exact Gaussian.Multilinear.gaussianMean_monomial_mul_monomial
      (n := longCodePaperGaussianDim q R) S T
  have hgauss :
      gaussianMeanC (longCodePaperGaussianDim q R)
        (fun z =>
          (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ))
        =
      (if S = T then 1 else 0 : ℂ) := by
    calc
      gaussianMeanC (longCodePaperGaussianDim q R)
          (fun z =>
            (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ))
        =
          (Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => (Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i))) : ℂ) := by
              rw [gaussianMeanC_ofReal]
      _ = ((if S = T then 1 else 0 : ℝ) : ℂ) := by
        simpa using congrArg (fun t : ℝ => (t : ℂ)) hgaussR
      _ = (if S = T then 1 else 0 : ℂ) := by
        by_cases hST : S = T <;> simp [hST]
  have himage :
      (if S = T then 1 else 0 : ℂ)
        =
      if S0 = T0 then 1 else 0 := by
    by_cases hST : S0 = T0
    · simp [S, T, hST]
    · have hST' : S ≠ T := by
        intro hEq
        apply hST
        ext p
        constructor
        · intro hp
          have hp' : (longCodePaperGaussianEquiv q R) p ∈ S := by
            exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rw [hEq] at hp'
          rcases Finset.mem_image.mp hp' with ⟨p', hp'T0, hp'eq⟩
          exact (longCodePaperGaussianEquiv q R).injective hp'eq ▸ hp'T0
        · intro hp
          have hp' : (longCodePaperGaussianEquiv q R) p ∈ T := by
            exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rw [← hEq] at hp'
          rcases Finset.mem_image.mp hp' with ⟨p', hp'S0, hp'eq⟩
          exact (longCodePaperGaussianEquiv q R).injective hp'eq ▸ hp'S0
      simp [S, T, hST, hST']
  calc
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
          conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))
      =
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        (((Finset.prod S (fun i => z i)) * (Finset.prod T (fun i => z i)) : ℝ) : ℂ)) := by
        apply gaussianMeanC_eq_of_pointwise
        exact hpoint
    _ = (if S = T then 1 else 0 : ℂ) := hgauss
    _ = if S0 = T0 then 1 else 0 := himage

theorem integrable_longCodePaperCoordinateTailBasisC_mul_conj
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Integrable
      (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
          conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
      (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) := by
  have hmono :=
    integrable_longCodePaperCoordinateHeadGaussianMonomial_mul_conj
      (q := q) (R := R) r β β'
  let c :=
    longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
      conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
  have hpoint :
      (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
          conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
        =
      fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
        c *
          (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
            conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)) := by
    funext z
    rw [longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd,
      longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd]
    simp [c]
    ring
  simpa [hpoint] using hmono.const_mul c

theorem avg_gaussianMean_longCodePaperCoordinateTailBasisC_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β β' : LongCodePoint q R) :
    avgC (fun x : LongCodePoint q R =>
      gaussianMeanC (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
            conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z)))
      =
    if β' = β then 1 else 0 := by
  let Sβ' := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β'
  let Sβ := longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β
  let τβ' := longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β'
  let τβ := longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β
  have hgauss :
      ∀ x : LongCodePoint q R,
        gaussianMeanC (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
              conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
          =
        (if Sβ' = Sβ then
          longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
            conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
        else 0) := by
    intro x
    let c :=
      longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
        conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
    have hpoint :
        ∀ z,
          longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
            conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z)
          =
          c *
            (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
              conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)) := by
      intro z
      rw [longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd,
        longCodePaperCoordinateTailBasisC_eq_headMonomial_mul_discreteProd]
      simp [c]
      ring
    calc
      gaussianMeanC (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
              conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z))
        =
          gaussianMeanC (longCodePaperGaussianDim q R)
            (fun z =>
              c *
                (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
                  conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z))) := by
                    apply gaussianMeanC_eq_of_pointwise
                    exact hpoint
      _ =
          c * gaussianMeanC (longCodePaperGaussianDim q R)
            (fun z =>
              longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β' z *
                conj (longCodePaperCoordinateHeadGaussianMonomial (q := q) (R := R) r β z)) := by
                  rw [gaussianMeanC_const_mul]
      _ =
          c * (if Sβ' = Sβ then 1 else 0) := by
            simp [Sβ', Sβ,
              gaussianMeanC_longCodePaperCoordinateHeadGaussianMonomial_mul_conj_eq_ite]
      _ =
          if Sβ' = Sβ then
            longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
              conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
          else 0 := by
            by_cases hS : Sβ' = Sβ <;> simp [c, hS]
  have htail :
      avgC (fun x : LongCodePoint q R =>
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
          conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x))
        =
      if τβ' = τβ then 1 else 0 := by
    simpa [τβ', τβ] using
      avg_longCodePaperCoordinateTailBasisDiscreteProd_mul_conj_eq_ite
        (q := q) (R := R) r β β'
  have hfinal :
      (if Sβ' = Sβ then if τβ' = τβ then 1 else 0 else 0 : ℂ)
        =
      if β' = β then 1 else 0 := by
    by_cases hEq : β' = β
    · subst hEq
      simp [Sβ', Sβ, τβ', τβ]
    · have hne : ¬ (Sβ' = Sβ ∧ τβ' = τβ) := by
        intro hboth
        have hhead :
            ∀ j : Fin R, j.1 < r → β' j = β j := by
          exact (longCodePaperCoordinateHeadGaussianSupport_eq_iff
            (q := q) (R := R) r β' β).mp hboth.1
        have htail' :
            ∀ j : Fin R, r ≤ j.1 → β' j = β j := by
          exact (longCodePaperCoordinateTailBasisDiscretePoint_eq_iff
            (q := q) (R := R) r β' β).mp hboth.2
        apply hEq
        funext j
        by_cases hj : j.1 < r
        · exact hhead j hj
        · exact htail' j (Nat.le_of_not_gt hj)
      by_cases hS : Sβ' = Sβ
      · by_cases hτ : τβ' = τβ
        · exact (hne ⟨hS, hτ⟩).elim
        · simp [hEq, hS, hτ]
      · simp [hEq, hS]
  calc
    avgC (fun x : LongCodePoint q R =>
        gaussianMeanC (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateTailBasisC (q := q) (R := R) r β' x z *
              conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) r β x z)))
      =
    avgC (fun x : LongCodePoint q R =>
      if Sβ' = Sβ then
        longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
          conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
      else 0) := by
        apply avgC_eq_of_const
        exact hgauss
    _ =
      (if Sβ' = Sβ then
        avgC (fun x : LongCodePoint q R =>
          longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β' x *
            conj (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x))
      else 0) := by
        by_cases hS : Sβ' = Sβ
        · simp [hS]
        · unfold avgC
          simp [hS]
    _ = (if Sβ' = Sβ then if τβ' = τβ then 1 else 0 else 0) := by
        by_cases hS : Sβ' = Sβ
        · simp [hS, htail]
        · simp [hS]
    _ = if β' = β then 1 else 0 := hfinal

end

end UniqueGames.ConstantRegime
