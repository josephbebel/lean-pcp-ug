import UniqueGames.ConstantRegime.ShortCodeUG.Basic

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Value

Value bridge for the shortcode Unique-Games package.

This file proves that the finite Unique-Games instance from
`LongCodeVerifierShortCodeUG` has satisfied weight and normalized value exactly matching the
denominator-cleared shortcode verifier game.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem longCodeVerifierTripleMultiplicityNat_cast_real_of_unitInterval
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x y : LongCodePoint q (n + 1)) :
    ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ)
      =
    ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
      ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y : ℚ) : ℝ) := by
  rw [← Rat.cast_natCast]
  rw [longCodeVerifierTripleMultiplicityNat_cast_of_unitInterval
    (q := q) (n := n) G hρ x y]
  norm_num

theorem longCodeShortCodeUG_satWeight_eq_groupedCountSum
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)]
    (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).satWeight
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) : NNReal) : ℝ)
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q (n + 1),
        ∑ y : LongCodePoint q (n + 1),
          ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ) *
            longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y := by
  classical
  calc
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).satWeight
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) : NNReal) : ℝ)
      =
        ∑ s : LongCodeVerifierSample (q := q) G,
          if (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).sat
              (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
          then ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ
            (longCodeVerifierSampleX s) (longCodeVerifierSampleY s) : ℕ) : ℝ)
          else 0 := by
          unfold Games.Unique.UG.satWeight longCodeShortCodeUG
          rw [NNReal.coe_sum]
          refine Finset.sum_congr rfl ?_
          intro s hs
          let Gexp :
              Games.Unique.UG
                (LongCodeShortCodeVertex (q := q) (n := n) G)
                (LongCodeValue q)
                (LongCodeVerifierSample (q := q) G) :=
            { src := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).u
            , tgt := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).v
            , π := fun s => (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).pi
            , w := fun s =>
                (((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ
                  (longCodeVerifierSampleX s) (longCodeVerifierSampleY s) : ℕ) : NNReal))
            }
          by_cases hsat :
              (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G s).sat
                (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
          · have hsat' :
                Gexp.sat (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) s := by
              simpa [Gexp, Games.Unique.UG.sat, Games.Unique.UGConstraint.sat, eq_comm] using hsat
            rw [ite_eq_left hsat', ite_eq_left hsat]
            simp
          · have hsat' :
                ¬ Gexp.sat (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) s := by
              simpa [Gexp, Games.Unique.UG.sat, Games.Unique.UGConstraint.sat, eq_comm] using hsat
            rw [ite_eq_right hsat', ite_eq_right hsat]
            simp
    _ =
        ∑ u : G.U,
          ∑ x : LongCodePoint q (n + 1),
            ∑ y : LongCodePoint q (n + 1),
              ∑ kk : Fin D × Fin D,
                if (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G (u, x, y, kk)).sat
                    (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
                then ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ)
                else 0 := by
          simp [LongCodeVerifierSample, Fintype.sum_prod_type,
            longCodeVerifierSampleX, longCodeVerifierSampleY]
  refine Finset.sum_congr rfl ?_
  intro u hu
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  let c : ℝ := ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ)
  have hsat :
      ∑ kk : Fin D × Fin D,
        (if (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G (u, x, y, kk)).sat
              (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
         then c else 0)
        =
      ∑ kk : Fin D × Fin D,
        (if longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk
         then c else 0) := by
    refine Finset.sum_congr rfl ?_
    intro kk hkk
    by_cases hacc :
        longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk
    · have hs :
          (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G (u, x, y, kk)).sat
            (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) := by
        exact (longCodeVerifierShortCodeUGConstraint_sat_iff (q := q) (n := n) G L
          (u, x, y, kk)).2 hacc
      rw [ite_eq_left hs, ite_eq_left hacc]
    · have hs :
          ¬ (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G (u, x, y, kk)).sat
              (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) := by
        intro hs
        exact hacc ((longCodeVerifierShortCodeUGConstraint_sat_iff (q := q) (n := n) G L
          (u, x, y, kk)).1 hs)
      rw [ite_eq_right hs, ite_eq_right hacc]
  calc
    ∑ kk : Fin D × Fin D,
      (if (longCodeVerifierShortCodeUGConstraint (q := q) (n := n) G (u, x, y, kk)).sat
            (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
       then c else 0)
      =
        ∑ kk : Fin D × Fin D,
          (if longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk
           then c else 0) := hsat
    _ =
        Finset.sum
          (Finset.univ.filter
            (fun kk : Fin D × Fin D =>
              longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk))
          (fun _ => c) := by
          simpa using
            (Finset.sum_filter
              (s := Finset.univ)
              (p := fun kk : Fin D × Fin D =>
                longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk)
              (f := fun _ => c)).symm
    _ =
        ((Finset.univ.filter
            (fun kk : Fin D × Fin D =>
              longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk)).card :
            ℝ) * c := by
          simp [c]
    _ =
        c *
          ((Finset.univ.filter
            (fun kk : Fin D × Fin D =>
              longCodeVerifierShortCodeConstraintAccepts (q := q) (n := n) G L u x y kk)).card :
            ℝ) := by
          ring
    _ =
        ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ) *
          longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y := by
          simp [c, longCodeVerifierShortCodeConstraintCount]

theorem longCodeShortCodeUG_satWeight_eq_commonDen_mul_gameValue
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).satWeight
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) : NNReal) : ℝ)
      =
    ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
      longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L := by
  calc
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).satWeight
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L) : NNReal) : ℝ)
      =
        ∑ u : G.U,
          ∑ x : LongCodePoint q (n + 1),
            ∑ y : LongCodePoint q (n + 1),
              ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ) *
                longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y := by
          exact longCodeShortCodeUG_satWeight_eq_groupedCountSum
            (q := q) (n := n) G ρ L
    _ =
        ∑ u : G.U,
          ∑ x : LongCodePoint q (n + 1),
            ∑ y : LongCodePoint q (n + 1),
              ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
                ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                  longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                    (longCodeShortCodeLabelFamilyToQuotientLabelFamily
                      (q := q) (n := n) G L)
                    u x y : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine Finset.sum_congr rfl ?_
          intro y hy
          have hnatz :
              ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ)
                =
              ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
                ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y : ℚ) : ℝ) := by
            exact longCodeVerifierTripleMultiplicityNat_cast_real_of_unitInterval
              (q := q) (n := n) G hρ x y
          calc
            ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ x y : ℕ) : ℝ) *
                longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y
              =
                (((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
                  ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y : ℚ) : ℝ)) *
                  longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y := by
                    rw [hnatz]
            _ =
                ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
                  (((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y : ℚ) : ℝ) *
                    longCodeVerifierShortCodeConstraintCount (q := q) (n := n) G L u x y) := by
                    ring
            _ =
                ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
                  ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                    longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                      (longCodeShortCodeLabelFamilyToQuotientLabelFamily
                        (q := q) (n := n) G L)
                      u x y : ℚ) : ℝ) := by
                    rw [longCodeVerifierShortCodeConstraintCount_eq, Rat.cast_mul, Rat.cast_natCast]
                    norm_num
    _ =
        ∑ u : G.U,
          ∑ x : LongCodePoint q (n + 1),
            ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
              ∑ y : LongCodePoint q (n + 1),
                ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                  longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                    (longCodeShortCodeLabelFamilyToQuotientLabelFamily
                      (q := q) (n := n) G L)
                    u x y : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [← Finset.mul_sum]
    _ =
        ∑ u : G.U,
          ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
            ∑ x : LongCodePoint q (n + 1),
              ∑ y : LongCodePoint q (n + 1),
                ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                  longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                    (longCodeShortCodeLabelFamilyToQuotientLabelFamily
                      (q := q) (n := n) G L)
                    u x y : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [← Finset.mul_sum]
    _ =
        ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
          ∑ u : G.U,
            ∑ x : LongCodePoint q (n + 1),
              ∑ y : LongCodePoint q (n + 1),
                ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                  longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                    (longCodeShortCodeLabelFamilyToQuotientLabelFamily
                      (q := q) (n := n) G L)
                    u x y : ℚ) : ℝ) := by
          rw [← Finset.mul_sum]
    _ =
        ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
          longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L := by
          rw [longCodeShortCodeGameValue_eq_ratWeightedTripleSum
            (q := q) (n := n) (D := D) G ρ L]

theorem longCodeShortCodeUG_tot_eq_commonDen
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).tot : NNReal) : ℝ)
      =
    ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) := by
  calc
    (((longCodeShortCodeUG (q := q) (n := n) G ρ).tot : NNReal) : ℝ)
      =
        ∑ s : LongCodeVerifierSample (q := q) G,
          ((longCodeVerifierTripleMultiplicityNat (q := q) (n := n) G ρ
            (longCodeVerifierSampleX s) (longCodeVerifierSampleY s) : ℕ) : ℝ) := by
          unfold Games.Unique.UG.tot longCodeShortCodeUG
          simp [longCodeVerifierSampleX, longCodeVerifierSampleY]
    _ =
        ∑ s : LongCodeVerifierSample (q := q) G,
          ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
            ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ
              (longCodeVerifierSampleX s) (longCodeVerifierSampleY s) : ℚ) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro s hs
          exact longCodeVerifierTripleMultiplicityNat_cast_real_of_unitInterval
            (q := q) (n := n) G hρ (longCodeVerifierSampleX s) (longCodeVerifierSampleY s)
    _ =
        ∑ s : LongCodeVerifierSample (q := q) G,
          ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
            longCodeVerifierSampleWeight (q := q) (R := n + 1) G (ρ : ℝ) s := by
          refine Finset.sum_congr rfl ?_
          intro s hs
          rcases s with ⟨u, x, y, kk⟩
          rw [longCodeVerifierTripleWeightRat_cast]
          simp only [longCodeVerifierSampleWeight, longCodeVerifierSampleX,
            longCodeVerifierSampleY]
          ring
    _ =
        ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) *
          ∑ s : LongCodeVerifierSample (q := q) G,
            longCodeVerifierSampleWeight (q := q) (R := n + 1) G (ρ : ℝ) s := by
          rw [← Finset.mul_sum]
    _ =
        ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) * 1 := by
          rw [sum_longCodeVerifierSampleWeight_eq_one (q := q) (R := n + 1) (D := D) G (ρ : ℝ)]
    _ =
        ((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ) := by
          ring

theorem longCodeVerifierShortCodeCommonDen_pos
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℚ) :
    0 < longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ := by
  classical
  unfold longCodeVerifierShortCodeCommonDen
  refine Finset.prod_pos ?_
  intro s hs
  exact Rat.den_pos _

theorem longCodeShortCodeUG_val_eq_shortCodeGameValue
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    (longCodeShortCodeUG (q := q) (n := n) G ρ).val
        (longCodeShortCodeVertexLabeling (q := q) (n := n) G L)
      =
    longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L := by
  have hposDenNat :
      0 < longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ :=
    longCodeVerifierShortCodeCommonDen_pos (q := q) (n := n) G ρ
  have hposTot :
      (0 : ℝ) <
        (((longCodeShortCodeUG (q := q) (n := n) G ρ).tot : NNReal) : ℝ) := by
    rw [longCodeShortCodeUG_tot_eq_commonDen (q := q) (n := n) (D := D) G hρ]
    exact_mod_cast hposDenNat
  rw [Games.Unique.UG.val_eq_div_of_tot_pos
    (G := longCodeShortCodeUG (q := q) (n := n) G ρ)
    (ℓ := longCodeShortCodeVertexLabeling (q := q) (n := n) G L) hposTot]
  rw [longCodeShortCodeUG_satWeight_eq_commonDen_mul_gameValue
    (q := q) (n := n) (D := D) G hρ L]
  rw [longCodeShortCodeUG_tot_eq_commonDen (q := q) (n := n) (D := D) G hρ]
  have hne :
      (((longCodeVerifierShortCodeCommonDen (q := q) (n := n) G ρ : ℚ) : ℝ)) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hposDenNat)
  simpa [mul_comm] using
    (mul_div_cancel_left₀ (longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L) hne)

theorem longCodeVerifierAcceptance_eq_shortCodeUG_val_of_folded
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    {ρ : ℚ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) :
    longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F
      =
    (longCodeShortCodeUG (q := q) (n := n) G ρ).val
      (longCodeShortCodeVertexLabeling (q := q) (n := n) G
        (longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
          (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := n + 1) G F hF))) := by
  rw [longCodeShortCodeUG_val_eq_shortCodeGameValue (q := q) (n := n) (D := D) G hρ]
  exact longCodeVerifierAcceptance_eq_shortCodeGameValue_of_folded
    (q := q) (n := n) G (ρ : ℝ) F hF

end

end UniqueGames.ConstantRegime
