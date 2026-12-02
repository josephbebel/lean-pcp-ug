import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedBlockReduction
import UniqueGames.LongCode.FourierExpansion

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.SingleSupportDiscreteReduction

Reduce the current paper-coordinate cubic blocker
`MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt`
to an ordinary finite-support noisy cube theorem for `q`-ary long-code characters.

For a fixed head Gaussian support `S`, the paper-coordinate block sum is indexed by frequencies
`β` with:

* fixed head support `S`, and
* arbitrary tail discrete point.

On that fixed-support slice, the map
`β ↦ longCodePaperCoordinateTailBasisDiscretePoint ... β`
is injective. Therefore a single block really is an ordinary finite character sum on the tail
discrete points, with exactly the same diagonal `∑ normSq` mass.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Finite long-code character sum on an arbitrary support. -/
def longCodeFiniteSupportSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q R) : ℂ :=
  Finset.sum s fun γ => c γ * longCodeChar (q := q) (R := R) γ x

/-- Honest ordinary discrete noisy cube surface below the current paper-coordinate
single-block theorem. -/
def MooUniformQaryLongCodeFiniteSupportNoisyCubeAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ s : Finset (LongCodePoint q R),
    ∀ c : LongCodePoint q R → ℂ,
      Probability.avg
        (fun x : LongCodePoint q R =>
          ‖longCodeFiniteSupportSumC
              (q := q) (R := R) s
              (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
              x‖ ^ (3 : ℝ))
      ≤
    (Finset.sum s fun γ => Complex.normSq (c γ)) ^ (3 / 2 : ℝ)

lemma avg_longCodePointTail_eq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : LongCodePoint q R → ℝ) :
    Probability.avg (fun x : LongCodePoint q (R + 1) => F (longCodePointTail (q := q) k x))
      =
    Probability.avg F := by
  calc
    Probability.avg (fun x : LongCodePoint q (R + 1) => F (longCodePointTail (q := q) k x))
      =
    Probability.avg (fun p : LongCodeValue q × LongCodePoint q R => F p.2) := by
        unfold Probability.avg
        rw [Fintype.sum_equiv
          (longCodePointSplitEquiv (q := q) (R := R) k).symm
          (fun x : LongCodePoint q (R + 1) => F (longCodePointTail (q := q) k x))
          (fun p : LongCodeValue q × LongCodePoint q R => F p.2)
          (fun _ => rfl)]
        simp [Fintype.card_congr (longCodePointSplitEquiv (q := q) (R := R) k).symm]
    _ =
    Probability.avg (fun p : LongCodePoint q R × LongCodeValue q => F p.1) := by
        unfold Probability.avg
        rw [Fintype.sum_equiv
          (Equiv.prodComm (LongCodeValue q) (LongCodePoint q R))
          (fun p : LongCodeValue q × LongCodePoint q R => F p.2)
          (fun p : LongCodePoint q R × LongCodeValue q => F p.1)
          (fun _ => rfl)]
        simp [Fintype.card_congr (Equiv.prodComm (LongCodeValue q) (LongCodePoint q R))]
    _ =
    Probability.avg (fun β : LongCodePoint q R => Probability.avg (fun _ : LongCodeValue q => F β)) := by
        simpa using
          (avg_avg_eq_avg_prod
            (f := fun β : LongCodePoint q R => fun _ : LongCodeValue q => F β)).symm
    _ = Probability.avg F := by
        apply Probability.avg_eq_of_const
        intro β
        have hconst : Probability.avg (fun _ : LongCodeValue q => F β) = F β := by
          have hq : (q : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne q)
          unfold Probability.avg
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hqcard : (Fintype.card (LongCodeValue q) : ℝ) = q := by
            simp [LongCodeValue, ZMod.card]
          rw [hqcard]
          field_simp [hq]
        simpa using hconst

/-- Frequencies in one fixed head-support block, reindexed by their tail discrete point. -/
def longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteSupport
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (S : Finset (longCodePaperGaussianIndex q R)) : Finset (LongCodePoint q R) :=
  (s.filter
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)).image
    (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1)

/-- Coefficient family on the reindexed tail discrete support. -/
def longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R)) :
    LongCodePoint q R → ℂ :=
  fun γ =>
    Finset.sum
        (s.filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
      fun β =>
        if longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1 β = γ then
          a β
        else
          0

theorem longCodePaperCoordinateTailBasisDiscretePoint_injective_of_headSupport
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    {S : Finset (longCodePaperGaussianIndex q R)}
    {β β' : LongCodePoint q R}
    (hβ : longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)
    (hβ' : longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β' = S)
    (htail :
      longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1 β
        =
      longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1 β') :
    β = β' := by
  have hhead :
      ∀ j : Fin R, j.1 < k.1 → β j = β' j := by
    exact
      (longCodePaperCoordinateHeadGaussianSupport_eq_iff
        (q := q) (R := R) k.1 β β').mp (hβ.trans hβ'.symm)
  have htail' :
      ∀ j : Fin R, k.1 ≤ j.1 → β j = β' j := by
    exact
      (longCodePaperCoordinateTailBasisDiscretePoint_eq_iff
        (q := q) (R := R) k.1 β β').mp htail
  funext j
  by_cases hj : j.1 < k.1
  · exact hhead j hj
  · exact htail' j (Nat.le_of_not_gt hj)

theorem longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff_apply_image
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R))
    {β : LongCodePoint q R}
    (hβ :
      β ∈
        s.filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
        (q := q) (R := R) s k a S
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1 β)
      =
    a β := by
  classical
  let u : Finset (LongCodePoint q R) :=
    s.filter
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)
  let f : LongCodePoint q R → LongCodePoint q R :=
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1
  have hsingle :
      u.filter (fun β' => f β' = f β) = {β} := by
    ext β'
    constructor
    · intro hβ'
      rw [Finset.mem_singleton]
      have hβS := (Finset.mem_filter.mp hβ).2
      have hβ'u : β' ∈ u := (Finset.mem_filter.mp hβ').1
      have hβ'S := (Finset.mem_filter.mp hβ'u).2
      exact
        longCodePaperCoordinateTailBasisDiscretePoint_injective_of_headSupport
          (q := q) (R := R) k hβ'S hβS (Finset.mem_filter.mp hβ').2
    · intro hEq
      rw [Finset.mem_singleton] at hEq
      subst hEq
      exact Finset.mem_filter.mpr ⟨hβ, rfl⟩
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
  calc
    Finset.sum
      (s.filter
        (fun β' =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β' = S))
      (fun β' => if f β' = f β then a β' else 0)
      =
    Finset.sum (u.filter (fun β' => f β' = f β)) (fun β' => a β') := by
        simp [u, f, Finset.sum_filter]
    _ = Finset.sum ({β} : Finset (LongCodePoint q R)) (fun β' => a β') := by
        rw [hsingle]
    _ = a β := by
        simp

theorem longCodePaperCoordinateTailBasisHeadSupportBlockSumC_eq_longCodeFiniteSupportSumC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R))
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockSumC
        (q := q) (R := R) s k
        (fun β =>
          (((η ^
                longCodeDegree
                  (q := q)
                  (longCodePaperCoordinateTailBasisDiscretePoint
                    (q := q) (R := R) k.1 β) : ℝ) : ℂ) * a β))
        S
        x
      =
    longCodeFiniteSupportSumC
      (q := q) (R := R)
      (longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteSupport
        (q := q) (R := R) s k S)
      (fun γ =>
        (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) *
          longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
            (q := q) (R := R) s k a S γ))
      (longCodePointTail (q := q) k x) := by
  let u : Finset (LongCodePoint q R) :=
    s.filter
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)
  let f : LongCodePoint q R → LongCodePoint q R :=
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1
  let y : LongCodePoint q R := longCodePointTail (q := q) k x
  let b : LongCodePoint q R → ℂ :=
    longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
      (q := q) (R := R) s k a S
  have hinj :
      ∀ {β β' : LongCodePoint q R},
        β ∈ u →
        β' ∈ u →
        f β = f β' →
        β = β' := by
    intro β β' hβ hβ' hEq
    exact
      longCodePaperCoordinateTailBasisDiscretePoint_injective_of_headSupport
        (q := q) (R := R) k (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp hβ').2 hEq
  have hinjSet : Set.InjOn f ↑u := by
    intro β hβ β' hβ' hEq
    exact hinj hβ hβ' hEq
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockSumC longCodeFiniteSupportSumC
  change
      Finset.sum u
        (fun β =>
        ((((η ^ longCodeDegree (q := q) (f β) : ℝ) : ℂ) * a β) *
          longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β y))
      =
    Finset.sum (u.image f) fun γ =>
      ((((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ) *
        longCodeChar (q := q) (R := R) γ y)
  calc
    Finset.sum u
      (fun β =>
        ((((η ^ longCodeDegree (q := q) (f β) : ℝ) : ℂ) * a β) *
          longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β y))
      =
    Finset.sum u
      (fun β =>
        ((((η ^ longCodeDegree (q := q) (f β) : ℝ) : ℂ) * a β) *
          longCodeChar (q := q) (R := R) (f β) y)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [longCodePaperCoordinateTailBasisDiscreteProd_eq_longCodeChar]
    _ =
    Finset.sum u
      (fun β =>
        ((((η ^ longCodeDegree (q := q) (f β) : ℝ) : ℂ) * b (f β)) *
          longCodeChar (q := q) (R := R) (f β) y)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hb :
            b (f β) = a β := by
          simpa [b, f] using
            longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff_apply_image
              (q := q) (R := R) s k a S hβ
        rw [hb]
    _ =
    Finset.sum (u.image f) fun γ =>
      ((((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ) *
        longCodeChar (q := q) (R := R) γ y) := by
        symm
        exact Finset.sum_image
          (s := u)
          (g := f)
          (f := fun γ =>
            ((((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ) *
              longCodeChar (q := q) (R := R) γ y))
          hinjSet

theorem sum_normSq_longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff_eq
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ)
    (S : Finset (longCodePaperGaussianIndex q R)) :
    (Finset.sum
      (longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteSupport
        (q := q) (R := R) s k S)
      (fun γ =>
        Complex.normSq
          (longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
            (q := q) (R := R) s k a S γ)))
      =
    (Finset.sum (Finset.univ : Finset (LongCodePoint q R)) (fun β =>
      if β ∈ s ∧
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
        Complex.normSq (a β)
      else
        0)) := by
  let u : Finset (LongCodePoint q R) :=
    s.filter
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)
  let f : LongCodePoint q R → LongCodePoint q R :=
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) k.1
  let b : LongCodePoint q R → ℂ :=
    longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
      (q := q) (R := R) s k a S
  have hinj :
      ∀ {β β' : LongCodePoint q R},
        β ∈ u →
        β' ∈ u →
        f β = f β' →
        β = β' := by
    intro β β' hβ hβ' hEq
    exact
      longCodePaperCoordinateTailBasisDiscretePoint_injective_of_headSupport
        (q := q) (R := R) k (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp hβ').2 hEq
  have hinjSet : Set.InjOn f ↑u := by
    intro β hβ β' hβ' hEq
    exact hinj hβ hβ' hEq
  calc
    (Finset.sum (u.image f) fun γ => Complex.normSq (b γ))
      =
    (Finset.sum u fun β => Complex.normSq (b (f β))) := by
        exact Finset.sum_image
          (s := u)
          (g := f)
          (f := fun γ => Complex.normSq (b γ))
          hinjSet
    _ =
    (Finset.sum u fun β => Complex.normSq (a β)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hb :
            b (f β) = a β := by
          simpa [b, f] using
            longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff_apply_image
              (q := q) (R := R) s k a S hβ
        rw [hb]
    _ =
    (Finset.sum Finset.univ fun β =>
      if β ∈ s ∧
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
        Complex.normSq (a β)
      else
        0) := by
        have hunivFilter :
            Finset.univ.filter
                (fun β =>
                  β ∈ s ∧
                    longCodePaperCoordinateHeadGaussianSupport
                      (q := q) (R := R) k.1 β = S)
              = u := by
          ext β
          simp [u]
        calc
          (Finset.sum u fun β => Complex.normSq (a β))
            =
          (Finset.sum
            (Finset.univ.filter
              (fun β =>
                β ∈ s ∧
                  longCodePaperCoordinateHeadGaussianSupport
                    (q := q) (R := R) k.1 β = S))
            fun β => Complex.normSq (a β)) := by
              rw [hunivFilter]
          _ = (Finset.sum Finset.univ fun β =>
                if β ∈ s ∧
                    longCodePaperCoordinateHeadGaussianSupport
                      (q := q) (R := R) k.1 β = S then
                  Complex.normSq (a β)
                else
                  0) := by
              rw [Finset.sum_filter]

theorem
    mooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt_of_longCodeFiniteSupportNoisyCubeAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hCube : MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η) :
    MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt q η := by
  intro R d k
  dsimp
  intro S a
  let s : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
  let t : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteSupport
      (q := q) (R := R) s k S
  let b : LongCodePoint q R → ℂ :=
    longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff
      (q := q) (R := R) s k a S
  calc
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        ‖longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k
            (fun β =>
              (((η ^
                    longCodeDegree
                      (q := q)
                      (longCodePaperCoordinateTailBasisDiscretePoint
                        (q := q) (R := R) k.1 β) : ℝ) : ℂ) * a β))
            S
            x‖ ^ (3 : ℝ))
      =
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R) t
            (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ))
            (longCodePointTail (q := q) k x)‖ ^ (3 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro x
        rw [longCodePaperCoordinateTailBasisHeadSupportBlockSumC_eq_longCodeFiniteSupportSumC
          (q := q) (R := R) η s k a S x]
    _ =
    Probability.avg
      (fun y : LongCodePoint q R =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R) t
            (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ))
            y‖ ^ (3 : ℝ)) := by
        exact
          avg_longCodePointTail_eq (q := q) (R := R) k
            (fun y : LongCodePoint q R =>
              ‖longCodeFiniteSupportSumC
                  (q := q) (R := R) t
                  (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * b γ))
                  y‖ ^ (3 : ℝ))
    _ ≤
    (Finset.sum t fun γ => Complex.normSq (b γ)) ^ (3 / 2 : ℝ) := hCube t b
    _ =
    (Finset.sum Finset.univ fun β =>
      if β ∈ s ∧
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
        Complex.normSq (a β)
      else
        0) ^ (3 / 2 : ℝ) := by
        congr 1
        exact
          sum_normSq_longCodePaperCoordinateTailBasisHeadSupportBlockDiscreteCoeff_eq
            (q := q) (R := R) s k a S

theorem
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_of_longCodeFiniteSupportNoisyCubeAt
    {q : ℕ} [NeZero q]
    (hCube :
      MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q (mooPaperWolffEta q)) :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff q := by
  exact
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_of_headSupportSingleBlockCubeNoisyAt
      (q := q)
      (mooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt_of_longCodeFiniteSupportNoisyCubeAt
        (q := q) (η := mooPaperWolffEta q) hCube)

end

end UniqueGames.ConstantRegime
