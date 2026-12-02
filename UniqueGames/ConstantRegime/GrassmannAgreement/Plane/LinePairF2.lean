import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.F2Counting

/-!
# Concrete binary plane-line-pair sampler

This file defines the ordered pair-of-distinct-lines sampler over binary Grassmann planes and
proves that its plane marginal is uniform.  This is the first concrete sampler fact needed by
the planar BLR endpoint.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section FiniteAverage

/-- Uniform averages are invariant under reindexing by an equivalence. -/
theorem avg_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (F : β → ℝ) :
    Probability.avg (fun a : α => F (e a)) = Probability.avg F := by
  classical
  unfold Probability.avg
  rw [Equiv.sum_comp e F, Fintype.card_congr e]

/--
If every fiber of a finite sigma type has the same nonzero cardinality, projecting the uniform
sigma sample to the base gives the uniform base sample.
-/
theorem avg_sigma_fst_of_fiber_card_const
    {α : Type*} {β : α → Type*}
    [Fintype α] [Nonempty α] [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)]
    (n : ℕ) (hcard : ∀ a, Fintype.card (β a) = n)
    (F : α → ℝ) :
    Probability.avg (fun x : Sigma β => F x.1) = Probability.avg F := by
  classical
  have hn_pos_nat : 0 < n := by
    rcases (inferInstance : Nonempty α) with ⟨a⟩
    rw [← hcard a]
    exact Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn_pos_nat
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  have hsum :
      (∑ x : Sigma β, F x.1) = (n : ℝ) * ∑ a : α, F a := by
    rw [Fintype.sum_sigma]
    calc
      (∑ a : α, ∑ b : β a, F a)
          = ∑ a : α, (n : ℝ) * F a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard a]
      _ = (n : ℝ) * ∑ a : α, F a := by
            rw [Finset.mul_sum]
  have hcard_sigma :
      Fintype.card (Sigma β) = Fintype.card α * n := by
    rw [Fintype.card_sigma]
    calc
      (∑ a : α, Fintype.card (β a)) = ∑ _a : α, n := by
        apply Finset.sum_congr rfl
        intro a _
        exact hcard a
      _ = Fintype.card α * n := by
        simp
  unfold Probability.avg
  rw [hsum, hcard_sigma, Nat.cast_mul]
  field_simp [hn_ne, hα_ne]

end FiniteAverage

section OrderedDistinctPair

/-- Ordered distinct pairs from a finite type. -/
abbrev OrderedDistinctPair (α : Type*) :=
  {p : α × α // p.1 ≠ p.2}

theorem orderedDistinctPair_card_eq
    (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (OrderedDistinctPair α) =
      Fintype.card α * Fintype.card α - Fintype.card α := by
  classical
  rw [Fintype.card_subtype]
  let s : Finset α := Finset.univ
  have hfilter :
      (Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)) = s.offDiag := by
    ext p
    simp [s, Finset.mem_offDiag]
  rw [hfilter, Finset.offDiag_card]
  simp [s]

theorem orderedDistinctPair_card_eq_six_of_card_three
    (α : Type*) [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3) :
    Fintype.card (OrderedDistinctPair α) = 6 := by
  rw [orderedDistinctPair_card_eq, hcard]

end OrderedDistinctPair

section PlaneLinePair

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePair : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePair : NeZero 2 :=
  ⟨by decide⟩

/-- A binary plane equipped with an ordered pair of distinct lines inside it. -/
structure PlaneLinePair where
  plane : GrassmannSubspace F2 V 2
  line₁ : GrassmannFaceUnder F2 V (r := 1) plane
  line₂ : GrassmannFaceUnder F2 V (r := 1) plane
  distinct : line₁ ≠ line₂

namespace PlaneLinePair

variable {V}

/-- The sigma-type presentation of `PlaneLinePair`. -/
noncomputable def equivSigma :
    PlaneLinePair V ≃
      Sigma (fun P : GrassmannSubspace F2 V 2 =>
        OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) where
  toFun p := ⟨p.plane, ⟨(p.line₁, p.line₂), p.distinct⟩⟩
  invFun p :=
    { plane := p.1
      line₁ := p.2.1.1
      line₂ := p.2.1.2
      distinct := p.2.2 }
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p with
    | mk P q =>
        cases q with
        | mk q hq =>
            cases q
            rfl

noncomputable instance instFintype
    [Fintype (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)] :
    Fintype (PlaneLinePair V) := by
  classical
  exact Fintype.ofEquiv _ equivSigma.symm

instance instNonempty
    [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)] :
    Nonempty (PlaneLinePair V) := by
  classical
  rcases (inferInstance : Nonempty (GrassmannSubspace F2 V 2)) with ⟨P⟩
  have hcard :
      Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) = 2 ^ 2 - 1 :=
    grassmann_hyperplane_count_F2 V (by norm_num) P
  have htwo :
      2 ≤ Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) := by
    rw [hcard]
    norm_num
  have hfaces_three :
      Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) = 3 := by
    norm_num at hcard
    exact hcard
  have hpair_card :
      Fintype.card (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) = 6 :=
    orderedDistinctPair_card_eq_six_of_card_three
      (GrassmannFaceUnder F2 V (r := 1) P) hfaces_three
  rcases Fintype.card_pos_iff.mp (by rw [hpair_card]; norm_num) with ⟨q⟩
  exact ⟨{ plane := P, line₁ := q.1.1, line₂ := q.1.2, distinct := q.2 }⟩

end PlaneLinePair

/-- Every binary plane has exactly six ordered pairs of distinct lines. -/
theorem planeLinePair_fiber_card_eq_six
    (P : GrassmannSubspace F2 V 2)
    [Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)] :
    Fintype.card (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) = 6 := by
  have hfaces :
      Fintype.card (GrassmannFaceUnder F2 V (r := 1) P) = 3 := by
    have h := grassmann_hyperplane_count_F2 V (by norm_num) P
    norm_num at h
    exact h
  exact orderedDistinctPair_card_eq_six_of_card_three
    (GrassmannFaceUnder F2 V (r := 1) P) hfaces

/--
The ordered pair-of-distinct-lines sampler has uniform plane marginal: averaging a function of
the plane over `PlaneLinePair` is the same as averaging it uniformly over planes.
-/
theorem planeLinePair_pushforward_plane_uniform
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : GrassmannSubspace F2 V 2 → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.plane) =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 => F P) := by
  classical
  calc
    Probability.avg (fun p : PlaneLinePair V => F p.plane)
        =
      Probability.avg (fun p :
          Sigma (fun P : GrassmannSubspace F2 V 2 =>
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
          F p.1) := by
        rw [← avg_comp_equiv (PlaneLinePair.equivSigma (V := V))
          (fun p :
            Sigma (fun P : GrassmannSubspace F2 V 2 =>
              OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) =>
            F p.1)]
        rfl
    _ = Probability.avg (fun P : GrassmannSubspace F2 V 2 => F P) := by
        have :
            ∀ P : GrassmannSubspace F2 V 2,
              Nonempty (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := 1) P)) := by
          intro P
          exact Fintype.card_pos_iff.mp (by
            rw [planeLinePair_fiber_card_eq_six V P]
            norm_num)
        exact avg_sigma_fst_of_fiber_card_const 6
          (fun P => planeLinePair_fiber_card_eq_six V P) F

end PlaneLinePair

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
