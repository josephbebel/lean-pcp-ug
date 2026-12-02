import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LineChecksF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairSumF2

/-!
# Nondegenerate point pairs and binary plane-line pairs

Over `F₂`, a nondegenerate BLR pair `(x, y)` is the same geometric data as a binary
`PlaneLinePair`: the plane `span{x,y}` together with the two lines `span{x}` and `span{y}`.
This file records the forward map and the basic identities needed to compare the concrete
point-pair line checks with the `PlaneLinePair` sampler.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open Boolean

section NondegeneratePair

variable (X : Type*) [AddCommGroup X] [Module F2 X]

local instance instFactNatPrimeTwo_nondegeneratePair : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_nondegeneratePair : NeZero 2 :=
  ⟨by decide⟩

/-- Nondegenerate point pairs for the binary BLR test. -/
abbrev NondegenerateBLRPair :=
  {p : X × X // ¬ BLRDegenerate X p.1 p.2}

namespace NondegenerateBLRPair
open UniqueGames.GrassmannAgreement

variable {X}

noncomputable instance instFintype [Fintype X] [DecidableEq X] :
    Fintype (NondegenerateBLRPair X) := by
  classical
  unfold NondegenerateBLRPair
  infer_instance

omit [Module F2 X] in
theorem left_ne_zero (p : NondegenerateBLRPair X) : p.1.1 ≠ 0 :=
  not_BLRDegenerate_left_ne_zero X p.2

omit [Module F2 X] in
theorem right_ne_zero (p : NondegenerateBLRPair X) : p.1.2 ≠ 0 :=
  not_BLRDegenerate_right_ne_zero X p.2

omit [Module F2 X] in
theorem left_ne_right (p : NondegenerateBLRPair X) : p.1.1 ≠ p.1.2 :=
  not_BLRDegenerate_ne X p.2

theorem line₀_ne_line₁ (p : NondegenerateBLRPair X) :
    grassmannPlanePairLine₀ X p.2 ≠ grassmannPlanePairLine₁ X p.2 := by
  intro hline
  have hcarrier :
      ((grassmannPlanePairLine₀ X p.2).1 : Submodule F2 X) =
        ((grassmannPlanePairLine₁ X p.2).1 : Submodule F2 X) := by
    exact congrArg (fun S =>
      (S.1 : Submodule F2 X)) hline
  have hy_mem_line_x :
      p.1.2 ∈ ((grassmannPlanePairLine₀ X p.2).1 : Submodule F2 X) := by
    rw [hcarrier]
    exact mem_grassmannLineOfNonzero X p.1.2 p.right_ne_zero
  have hx_point :
      grassmannLinePoint X (grassmannPlanePairLine₀ X p.2).1 = p.1.1 := by
    exact grassmannLinePoint_eq_of_mem X (grassmannPlanePairLine₀ X p.2).1
      p.left_ne_zero
      (mem_grassmannLineOfNonzero X p.1.1 p.left_ne_zero)
  have hy_point :
      grassmannLinePoint X (grassmannPlanePairLine₀ X p.2).1 = p.1.2 := by
    exact grassmannLinePoint_eq_of_mem X (grassmannPlanePairLine₀ X p.2).1
      p.right_ne_zero hy_mem_line_x
  exact p.left_ne_right (hx_point.symm.trans hy_point)

/-- The binary `PlaneLinePair` determined by a nondegenerate point pair. -/
noncomputable def toPlaneLinePair (p : NondegenerateBLRPair X) : PlaneLinePair X where
  plane := grassmannPlaneOfNondegeneratePair X p.1.1 p.1.2 p.2
  line₁ := grassmannPlanePairLine₀ X p.2
  line₂ := grassmannPlanePairLine₁ X p.2
  distinct := p.line₀_ne_line₁

@[simp]
theorem toPlaneLinePair_plane (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.plane = grassmannPlaneOfNondegeneratePair X p.1.1 p.1.2 p.2 :=
  rfl

@[simp]
theorem toPlaneLinePair_line₁ (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.line₁ = grassmannPlanePairLine₀ X p.2 :=
  rfl

@[simp]
theorem toPlaneLinePair_line₂ (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.line₂ = grassmannPlanePairLine₁ X p.2 :=
  rfl

theorem toPlaneLinePair_point₁ (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.point₁ = p.1.1 := by
  unfold toPlaneLinePair PlaneLinePair.point₁ grassmannPlanePairLine₀
  exact grassmannLinePoint_eq_of_mem X (grassmannLineOfNonzero X p.1.1 p.left_ne_zero)
    p.left_ne_zero
    (mem_grassmannLineOfNonzero X p.1.1 p.left_ne_zero)

theorem toPlaneLinePair_point₂ (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.point₂ = p.1.2 := by
  unfold toPlaneLinePair PlaneLinePair.point₂ grassmannPlanePairLine₁
  exact grassmannLinePoint_eq_of_mem X (grassmannLineOfNonzero X p.1.2 p.right_ne_zero)
    p.right_ne_zero
    (mem_grassmannLineOfNonzero X p.1.2 p.right_ne_zero)

theorem toPlaneLinePair_sumLineFace (p : NondegenerateBLRPair X) :
    p.toPlaneLinePair.sumLineFace = grassmannPlanePairLine₂ X p.2 := by
  apply Subtype.ext
  have hpoint :
      p.toPlaneLinePair.point₁ + p.toPlaneLinePair.point₂ = p.1.1 + p.1.2 := by
    rw [toPlaneLinePair_point₁, toPlaneLinePair_point₂]
  have hleft :
      p.toPlaneLinePair.sumLineFace.1 =
        grassmannLineOfNonzero X (p.1.1 + p.1.2)
          (not_BLRDegenerate_add_ne_zero X p.2) := by
    exact grassmannSubspace_one_eq_lineOfNonzero_of_mem X
      p.toPlaneLinePair.sumLineFace.1
      (not_BLRDegenerate_add_ne_zero X p.2)
      (by
        rw [← hpoint]
        exact mem_grassmannLineOfNonzero X
          (p.toPlaneLinePair.point₁ + p.toPlaneLinePair.point₂)
          p.toPlaneLinePair.point₁_add_point₂_ne_zero)
  exact hleft

/-- The nondegenerate point pair sampled by a binary `PlaneLinePair`. -/
noncomputable def ofPlaneLinePair (p : PlaneLinePair X) : NondegenerateBLRPair X :=
  ⟨(p.point₁, p.point₂), by
    intro hdeg
    rcases hdeg with hzero₁ | hzero₂ | heq
    · exact p.point₁_ne_zero hzero₁
    · exact p.point₂_ne_zero hzero₂
    · exact p.point₁_add_point₂_ne_zero (by
        have hpoints : p.point₁ = p.point₂ := by
          simpa using heq
        rw [hpoints, f2_add_self_eq_zero X p.point₂])⟩

@[simp]
theorem ofPlaneLinePair_fst (p : PlaneLinePair X) :
    (ofPlaneLinePair (X := X) p).1.1 = p.point₁ :=
  rfl

@[simp]
theorem ofPlaneLinePair_snd (p : PlaneLinePair X) :
    (ofPlaneLinePair (X := X) p).1.2 = p.point₂ :=
  rfl

theorem of_toPlaneLinePair (p : NondegenerateBLRPair X) :
    ofPlaneLinePair (X := X) p.toPlaneLinePair = p := by
  apply Subtype.ext
  ext <;> simp [ofPlaneLinePair, toPlaneLinePair_point₁, toPlaneLinePair_point₂]

theorem planeOf_points_eq (p : PlaneLinePair X) :
    grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
        (ofPlaneLinePair (X := X) p).2 =
      p.plane := by
  apply GrassmannSubspace.ext
  have : FiniteDimensional F2 (p.plane : Submodule F2 X) :=
    FiniteDimensional.of_finrank_pos (by
      rw [p.plane.finrank_eq]
      norm_num)
  apply Submodule.eq_of_le_of_finrank_eq
  · unfold grassmannPlaneOfNondegeneratePair
    refine Submodule.span_le.mpr ?_
    rintro z ⟨i, rfl⟩
    fin_cases i
    · exact p.point₁_mem_plane
    · exact p.point₂_mem_plane
  · rw [(grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
        (ofPlaneLinePair (X := X) p).2).finrank_eq, p.plane.finrank_eq]

theorem to_ofPlaneLinePair (p : PlaneLinePair X) :
    (ofPlaneLinePair (X := X) p).toPlaneLinePair = p := by
  cases p with
  | mk P L₁ L₂ hdistinct =>
      simp [ofPlaneLinePair, toPlaneLinePair]
      let p : PlaneLinePair X := { plane := P, line₁ := L₁, line₂ := L₂, distinct := hdistinct }
      have hP :
          grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
              (ofPlaneLinePair (X := X) p).2 = P := by
        simpa [p] using planeOf_points_eq (X := X) p
      constructor
      · exact hP
      constructor
      · refine heq_iff_exists_cast_eq.mpr ?_
        let hType :
            GrassmannFaceUnder F2 X (r := 1)
                (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                  (ofPlaneLinePair (X := X) p).2) =
              GrassmannFaceUnder F2 X (r := 1) P :=
          congrArg (fun Q : GrassmannSubspace F2 X 2 =>
            GrassmannFaceUnder F2 X (r := 1) Q) hP
        refine ⟨hType, ?_⟩
        apply Subtype.ext
        have hcast :
            ((cast hType
                (grassmannPlanePairLine₀ X (ofPlaneLinePair (X := X) p).2)).1 :
              GrassmannSubspace F2 X 1) =
              (grassmannPlanePairLine₀ X (ofPlaneLinePair (X := X) p).2).1 := by
          have hheq :
              cast hType (grassmannPlanePairLine₀ X (ofPlaneLinePair (X := X) p).2) ≍
                grassmannPlanePairLine₀ X (ofPlaneLinePair (X := X) p).2 := by
            simp
          have hfunc :
              (fun S : GrassmannFaceUnder F2 X (r := 1) P =>
                  (S.1 : GrassmannSubspace F2 X 1)) ≍
                (fun S : GrassmannFaceUnder F2 X (r := 1)
                    (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                      (ofPlaneLinePair (X := X) p).2) =>
                  (S.1 : GrassmannSubspace F2 X 1)) := by
            exact congr_arg_heq
              (fun Q : GrassmannSubspace F2 X 2 =>
                fun S : GrassmannFaceUnder F2 X (r := 1) Q =>
                  (S.1 : GrassmannSubspace F2 X 1))
              hP.symm
          exact congr_heq
            (f := fun S : GrassmannFaceUnder F2 X (r := 1) P =>
              (S.1 : GrassmannSubspace F2 X 1))
            (g := fun S : GrassmannFaceUnder F2 X (r := 1)
                (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                  (ofPlaneLinePair (X := X) p).2) =>
              (S.1 : GrassmannSubspace F2 X 1))
            hfunc hheq
        exact hcast.trans (by
          simpa [p, grassmannPlanePairLine₀, grassmannLineFaceOfNonzeroMem] using
            congrArg Subtype.val (PlaneLinePair.line₁_eq_lineFaceOf_point₁ p).symm)
      · refine heq_iff_exists_cast_eq.mpr ?_
        let hType :
            GrassmannFaceUnder F2 X (r := 1)
                (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                  (ofPlaneLinePair (X := X) p).2) =
              GrassmannFaceUnder F2 X (r := 1) P :=
          congrArg (fun Q : GrassmannSubspace F2 X 2 =>
            GrassmannFaceUnder F2 X (r := 1) Q) hP
        refine ⟨hType, ?_⟩
        apply Subtype.ext
        have hcast :
            ((cast hType
                (grassmannPlanePairLine₁ X (ofPlaneLinePair (X := X) p).2)).1 :
              GrassmannSubspace F2 X 1) =
              (grassmannPlanePairLine₁ X (ofPlaneLinePair (X := X) p).2).1 := by
          have hheq :
              cast hType (grassmannPlanePairLine₁ X (ofPlaneLinePair (X := X) p).2) ≍
                grassmannPlanePairLine₁ X (ofPlaneLinePair (X := X) p).2 := by
            simp
          have hfunc :
              (fun S : GrassmannFaceUnder F2 X (r := 1) P =>
                  (S.1 : GrassmannSubspace F2 X 1)) ≍
                (fun S : GrassmannFaceUnder F2 X (r := 1)
                    (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                      (ofPlaneLinePair (X := X) p).2) =>
                  (S.1 : GrassmannSubspace F2 X 1)) := by
            exact congr_arg_heq
              (fun Q : GrassmannSubspace F2 X 2 =>
                fun S : GrassmannFaceUnder F2 X (r := 1) Q =>
                  (S.1 : GrassmannSubspace F2 X 1))
              hP.symm
          exact congr_heq
            (f := fun S : GrassmannFaceUnder F2 X (r := 1) P =>
              (S.1 : GrassmannSubspace F2 X 1))
            (g := fun S : GrassmannFaceUnder F2 X (r := 1)
                (grassmannPlaneOfNondegeneratePair X p.point₁ p.point₂
                  (ofPlaneLinePair (X := X) p).2) =>
              (S.1 : GrassmannSubspace F2 X 1))
            hfunc hheq
        exact hcast.trans (by
          simpa [p, grassmannPlanePairLine₁, grassmannLineFaceOfNonzeroMem] using
            congrArg Subtype.val (PlaneLinePair.line₂_eq_lineFaceOf_point₂ p).symm)

/-- Nondegenerate binary point pairs are equivalent to binary plane-line pairs. -/
noncomputable def equivPlaneLinePair :
    NondegenerateBLRPair X ≃ PlaneLinePair X where
  toFun := toPlaneLinePair
  invFun := ofPlaneLinePair
  left_inv := of_toPlaneLinePair
  right_inv := to_ofPlaneLinePair

theorem avg_toPlaneLinePair
    [Fintype (NondegenerateBLRPair X)] [Fintype (PlaneLinePair X)]
    (F : PlaneLinePair X → ℝ) :
    Probability.avg (fun p : NondegenerateBLRPair X => F p.toPlaneLinePair) = Probability.avg F := by
  exact avg_comp_equiv (equivPlaneLinePair (X := X)) F

end NondegenerateBLRPair

end NondegeneratePair

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
