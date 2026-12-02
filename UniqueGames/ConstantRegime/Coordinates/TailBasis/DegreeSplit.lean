import UniqueGames.ConstantRegime.Coordinates.TailBasis.Orthogonality

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.DegreeSplit

Degree bookkeeping for the paper-coordinate tail basis.

For the later grouped block theorem, the noisy weight `η ^ longCodeDegree β` needs to be split
into:

* a head-support contribution, coming from the Gaussian monomial part;
* a tail contribution, coming from the discrete tail character.

This file formalizes that exact decomposition.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem card_longCodePaperCoordinateHeadGaussianSupport
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) :
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
      =
    (Finset.univ.filter (fun j : Fin R => j.1 < r ∧ β j ≠ 0)).card := by
  classical
  let s : Finset (Fin R) :=
    Finset.univ.filter (fun j : Fin R => j.1 < r ∧ β j ≠ 0)
  let f : {j // j ∈ s} → longCodePaperGaussianIndex q R := fun j =>
    (j.1, ⟨β j.1, (Finset.mem_filter.mp j.2).2.2⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg Prod.fst hab
  unfold longCodePaperCoordinateHeadGaussianSupport
  simpa [s, f] using
    (Finset.card_image_of_injective (s := s.attach) (f := f) hinj).trans
      (Finset.card_attach (s := s))

theorem longCodeDegree_longCodePaperCoordinateTailBasisDiscretePoint
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) :
    longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β)
      =
    (Finset.univ.filter (fun j : Fin R => r ≤ j.1 ∧ β j ≠ 0)).card := by
  have hsupp :
      longCodeSupport
          (q := q)
          (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β)
        =
      Finset.univ.filter (fun j : Fin R => r ≤ j.1 ∧ β j ≠ 0) := by
    ext j
    simp [longCodeSupport, longCodePaperCoordinateTailBasisDiscretePoint]
  simpa [longCodeDegree] using congrArg Finset.card hsupp

theorem longCodeDegree_eq_card_headSupport_add_tailDegree
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) :
    longCodeDegree (q := q) β
      =
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
      +
    longCodeDegree
      (q := q)
      (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) := by
  classical
  let sh : Finset (Fin R) :=
    Finset.univ.filter (fun j : Fin R => j.1 < r ∧ β j ≠ 0)
  let st : Finset (Fin R) :=
    Finset.univ.filter (fun j : Fin R => r ≤ j.1 ∧ β j ≠ 0)
  have hdisj : Disjoint sh st := by
    rw [Finset.disjoint_left]
    intro j hjh hjt
    exact not_lt_of_ge ((Finset.mem_filter.mp hjt).2.1) ((Finset.mem_filter.mp hjh).2.1)
  have hunion : sh.disjUnion st hdisj = longCodeSupport (q := q) β := by
    ext j
    by_cases hβ : β j = 0
    · simp [sh, st, longCodeSupport, hβ]
    · by_cases hj : j.1 < r
      · have hng : ¬ r ≤ j.1 := Nat.not_le_of_gt hj
        simp [sh, st, longCodeSupport, hβ, hj, hng]
      · have hge : r ≤ j.1 := Nat.not_lt.mp hj
        simp [sh, st, longCodeSupport, hβ, hj, hge]
  calc
    longCodeDegree (q := q) β
      = (longCodeSupport (q := q) β).card := by
          rfl
    _ = (sh.disjUnion st hdisj).card := by
          rw [hunion.symm]
    _ = sh.card + st.card := by
          simpa using Finset.card_disjUnion (s := sh) (t := st) hdisj
    _ =
      (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
        +
      longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) := by
          rw [card_longCodePaperCoordinateHeadGaussianSupport,
            longCodeDegree_longCodePaperCoordinateTailBasisDiscretePoint]

theorem card_longCodePaperCoordinateHeadGaussianSupport_le_longCodeDegree
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) :
    (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
      ≤
    longCodeDegree (q := q) β := by
  have hsplit :
      longCodeDegree (q := q) β
        =
      (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
        +
      longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) :=
    longCodeDegree_eq_card_headSupport_add_tailDegree (q := q) (R := R) r β
  omega

theorem longCodeDegree_tailBasisDiscretePoint_le_longCodeDegree
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β : LongCodePoint q R) :
    longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β)
      ≤
    longCodeDegree (q := q) β := by
  have hsplit :
      longCodeDegree (q := q) β
        =
      (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
        +
      longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) :=
    longCodeDegree_eq_card_headSupport_add_tailDegree (q := q) (R := R) r β
  omega

theorem pow_longCodeDegree_eq_headSupport_card_mul_tailDegree
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (r : ℕ)
    (β : LongCodePoint q R) :
    η ^ longCodeDegree (q := q) β
      =
    η ^ (longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) r β).card
      *
    η ^
      longCodeDegree
        (q := q)
        (longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β) := by
  rw [longCodeDegree_eq_card_headSupport_add_tailDegree, pow_add]

end

end UniqueGames.ConstantRegime
