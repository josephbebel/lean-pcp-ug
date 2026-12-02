import PCP.DHK.BLR.Plane.AgreementFormula
import PCP.DHK.BLR.Plane.ProjectiveLower

/-!
# Final homogeneous two-dimensional folded BLR lower bound

This file assembles the finite projective count, the arithmetic projective
inequality, and the homogeneous zero-fiber agreement formula into the
two-dimensional folded BLR lower bound: for a homogeneous word `h` on `F²`, the cube of its
best linear agreement is at most its BLR acceptance probability. This is the plane-local
input to the folded BLR inverse theorem of Moshkovitz–Raz Appendix C used in the
analysis of DHK Lemma 6.11.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem two_le_card_field : 2 ≤ Fintype.card F := by
  have hcard : ({0, 1} : Finset F).card ≤ Fintype.card F :=
    Finset.card_le_univ _
  simpa [zero_ne_one] using hcard

theorem zeroPlaneDirectionCount_le_card_field_add_one (h : HadAmbient F 2 → F) :
    zeroPlaneDirectionCount h ≤ Fintype.card F + 1 := by
  unfold zeroPlaneDirectionCount zeroPlaneDirections PlaneDirection
  calc
    (Finset.univ.filter fun d : Option F => h (PlaneDirection.point d) = 0).card
        ≤ Fintype.card (Option F) := Finset.card_le_univ _
    _ = Fintype.card F + 1 := by
        simp

theorem nat_cast_ordered_triple_factor (r : ℕ) :
    ((r * (r - 1) * (r - 2) : ℕ) : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
  by_cases h2 : 2 ≤ r
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h2]
    ring
  · have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> norm_num

theorem nat_cast_projective_count (q r : ℕ) (hq : 1 ≤ q) :
    ((q ^ (3 : ℕ) + q ^ (2 : ℕ) - q +
        (q - 1) * r * (r - 1) * (r - 2) : ℕ) : ℝ) =
      (q : ℝ) ^ (3 : ℕ) + (q : ℝ) ^ (2 : ℕ) - (q : ℝ) +
        ((q : ℝ) - 1) * (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
  rw [Nat.cast_add]
  rw [Nat.cast_sub]
  · rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [Nat.cast_sub hq]
    by_cases hr2 : 2 ≤ r
    · rw [Nat.cast_sub (by omega), Nat.cast_sub hr2]
      ring
    · have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl <;> norm_num
  · nlinarith [sq_nonneg (q : ℤ), hq]

theorem planeDegenerateOrZeroTriple_eventProb_eq_card_div
    (h : HadAmbient F 2 → F) :
    eventProb (planeDegenerateOrZeroTriple (F := F) h) =
      (Fintype.card {uv : HadPlaneParam F × HadPlaneParam F //
        planeDegenerateOrZeroTriple (F := F) h uv} : ℝ) /
        (Fintype.card (HadPlaneParam F × HadPlaneParam F) : ℝ) := by
  calc
    eventProb (planeDegenerateOrZeroTriple (F := F) h)
        =
      ((Finset.univ.filter fun uv : HadPlaneParam F × HadPlaneParam F =>
          planeDegenerateOrZeroTriple (F := F) h uv).card : ℝ) /
        (Fintype.card (HadPlaneParam F × HadPlaneParam F) : ℝ) := by
        rw [eventProb_eq_filter_card_div]
        congr 1
        apply congrArg Nat.cast
        congr
    _ =
      (Fintype.card {uv : HadPlaneParam F × HadPlaneParam F //
        planeDegenerateOrZeroTriple (F := F) h uv} : ℝ) /
        (Fintype.card (HadPlaneParam F × HadPlaneParam F) : ℝ) := by
        rw [Fintype.card_subtype]

omit [Field F] [DecidableEq F] in
theorem planeParamPair_card_real :
    (Fintype.card (HadPlaneParam F × HadPlaneParam F) : ℝ) =
      (Fintype.card F : ℝ) ^ (4 : ℕ) := by
  norm_num [HadPlaneParam, Fintype.card_fun]
  ring

theorem zeroPlaneDirectionCount_cube_le_degenerate_or_zeroTriple_eventProb
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    let q : ℝ := (Fintype.card F : ℝ)
    let r : ℝ := (zeroPlaneDirectionCount h : ℝ)
    ((1 + r * (q - 1)) / q ^ (2 : ℕ)) ^ (3 : ℕ) ≤
      eventProb (planeDegenerateOrZeroTriple (F := F) h) := by
  dsimp
  let q : ℝ := (Fintype.card F : ℝ)
  let r : ℝ := (zeroPlaneDirectionCount h : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty F)
  have hq_ge_two : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (two_le_card_field (F := F))
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact Nat.cast_nonneg _
  have hr_le : r ≤ q + 1 := by
    dsimp [r, q]
    exact_mod_cast zeroPlaneDirectionCount_le_card_field_add_one (F := F) h
  have hprojective :=
    blrPlane_projective_count_ineq (q := q) (r := r)
      hq_ge_two hr_nonneg hr_le
  let U := {uv : HadPlaneParam F × HadPlaneParam F //
    planeDegenerateOrZeroTriple (F := F) h uv}
  have hcount_nat :
      Fintype.card U ≥
        Fintype.card F ^ (3 : ℕ) +
          Fintype.card F ^ (2 : ℕ) -
          Fintype.card F +
        (Fintype.card F - 1) *
          zeroPlaneDirectionCount h *
          (zeroPlaneDirectionCount h - 1) *
          (zeroPlaneDirectionCount h - 2) := by
    dsimp [U]
    exact degenerate_or_zeroTriple_subtype_card_lower (F := F) hh
  have hq_one : 1 ≤ Fintype.card F := by
    exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty F))
  have hcount_real :
      q ^ (3 : ℕ) + q ^ (2 : ℕ) - q +
          (q - 1) * r * (r - 1) * (r - 2) ≤
        (Fintype.card U : ℝ) := by
    have hcast :
        ((Fintype.card F ^ (3 : ℕ) +
            Fintype.card F ^ (2 : ℕ) -
            Fintype.card F +
          (Fintype.card F - 1) *
            zeroPlaneDirectionCount h *
            (zeroPlaneDirectionCount h - 1) *
            (zeroPlaneDirectionCount h - 2) : ℕ) : ℝ) ≤
          (Fintype.card U : ℝ) := by
      exact_mod_cast hcount_nat
    rw [nat_cast_projective_count
      (q := Fintype.card F) (r := zeroPlaneDirectionCount h) hq_one] at hcast
    simpa [q, r, mul_assoc] using hcast
  have hnum :
      (1 + r * (q - 1)) ^ (3 : ℕ) ≤
        q ^ (2 : ℕ) * (Fintype.card U : ℝ) := by
    exact hprojective.trans
      (mul_le_mul_of_nonneg_left hcount_real (sq_nonneg q))
  rw [planeDegenerateOrZeroTriple_eventProb_eq_card_div (F := F) h]
  rw [planeParamPair_card_real (F := F)]
  calc
    ((1 + r * (q - 1)) / q ^ (2 : ℕ)) ^ (3 : ℕ)
        ≤ (Fintype.card U : ℝ) / q ^ (4 : ℕ) := by
        have hq6_nonneg : 0 ≤ q ^ (6 : ℕ) := by positivity
        calc
          ((1 + r * (q - 1)) / q ^ (2 : ℕ)) ^ (3 : ℕ)
              =
            (1 + r * (q - 1)) ^ (3 : ℕ) / q ^ (6 : ℕ) := by
            field_simp [ne_of_gt hq_pos]
          _ ≤ (q ^ (2 : ℕ) * (Fintype.card U : ℝ)) / q ^ (6 : ℕ) := by
            exact div_le_div_of_nonneg_right hnum hq6_nonneg
          _ = (Fintype.card U : ℝ) / q ^ (4 : ℕ) := by
            field_simp [ne_of_gt hq_pos]
    _ =
      (Fintype.card U : ℝ) / (Fintype.card F : ℝ) ^ (4 : ℕ) := by
        rfl

omit [DecidableEq F] in
theorem planeWordBLRAcceptProb_discrepancy_eq
    (h : HadAmbient F 2 → F) (L : HadAmbient F 2 →ₗ[F] F) :
    planeWordBLRAcceptProb (F := F) (planeLinearDiscrepancy h L) =
      planeWordBLRAcceptProb (F := F) h := by
  unfold planeWordBLRAcceptProb globalBLRAcceptProb planeLinearDiscrepancy
  apply congrArg eventProb
  funext uv
  apply propext
  simp only [map_add]
  constructor
  · intro hp
    have hcongr := congrArg (fun x => x + L uv.1 + L uv.2) hp
    ring_nf at hcongr ⊢
    exact hcongr
  · intro hp
    have hcongr := congrArg (fun x => x - (L uv.1 + L uv.2)) hp
    ring_nf at hcongr ⊢
    exact hcongr

theorem linearAgreementProb_cube_le_planeWordBLR
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h)
    (L : HadAmbient F 2 →ₗ[F] F) :
    linearAgreementProb h L ^ (3 : ℕ) ≤ planeWordBLRAcceptProb (F := F) h := by
  let g : HadAmbient F 2 → F := planeLinearDiscrepancy h L
  have hg : HomogeneousWord g := planeLinearDiscrepancy_homogeneous (F := F) hh L
  have hagree :
      linearAgreementProb h L =
        (1 + (zeroPlaneDirectionCount g : ℝ) * ((Fintype.card F : ℝ) - 1)) /
          ((Fintype.card F : ℝ) ^ (2 : ℕ)) := by
    rw [linearAgreementProb_eq_planeLinearAgreementDirectionCount_formula_cardField
      (F := F) hh L]
    have hq1 : 1 ≤ Fintype.card F :=
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty F))
    have hnum :
        ((1 + planeLinearAgreementDirectionCount h L * (Fintype.card F - 1) : ℕ) : ℝ) =
          1 + (zeroPlaneDirectionCount g : ℝ) * ((Fintype.card F : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1]
      norm_num [g, planeLinearAgreementDirectionCount]
    rw [hnum]
  have hcube :=
    zeroPlaneDirectionCount_cube_le_degenerate_or_zeroTriple_eventProb (F := F) (h := g) hg
  have hzero_to_blr :
      eventProb (planeDegenerateOrZeroTriple (F := F) g) ≤
        planeWordBLRAcceptProb (F := F) g := by
    simpa [planeDegenerateOrZeroTriple, planeDetZeroPair, planeZeroTriple] using
      degenerate_or_zeroTriple_eventProb_le_planeWordBLR (F := F) hg
  calc
    linearAgreementProb h L ^ (3 : ℕ)
        =
      ((1 + (zeroPlaneDirectionCount g : ℝ) * ((Fintype.card F : ℝ) - 1)) /
        ((Fintype.card F : ℝ) ^ (2 : ℕ))) ^ (3 : ℕ) := by
        rw [hagree]
    _ ≤ eventProb (planeDegenerateOrZeroTriple (F := F) g) := hcube
    _ ≤ planeWordBLRAcceptProb (F := F) g := hzero_to_blr
    _ = planeWordBLRAcceptProb (F := F) h := by
        rw [planeWordBLRAcceptProb_discrepancy_eq]

/-- For a homogeneous word `h` on `F²`, the cube of the best agreement of `h` with a linear
form is at most the BLR acceptance probability of `h`. -/
theorem planeWordBestLinearAgreement_cube_le_planeWordBLR
    {h : HadAmbient F 2 → F} (hh : HomogeneousWord h) :
    planeWordBestLinearAgreement (F := F) h ^ (3 : ℕ) ≤
      planeWordBLRAcceptProb (F := F) h := by
  unfold planeWordBestLinearAgreement
  let values : Finset ℝ :=
    (Finset.univ : Finset (HadPlaneParam F)).image
      (fun c => linearAgreementProb h (planeLinearForm c))
  have hne : values.Nonempty := by
    refine Finset.image_nonempty.mpr ?_
    exact ⟨0, Finset.mem_univ _⟩
  have hmem : values.max' hne ∈ values := Finset.max'_mem values hne
  rcases Finset.mem_image.mp hmem with ⟨c, _hc, hcmax⟩
  rw [← hcmax]
  exact linearAgreementProb_cube_le_planeWordBLR (F := F) hh (planeLinearForm c)

/-- The plane-local folded BLR lower bound in every dimension `m`: for every homogeneous
word and every plane, best linear agreement cubed is at most the plane BLR acceptance
probability. -/
theorem foldedBLRLocalLowerBounds (m : ℕ) :
    FoldedBLRLocalLowerBounds F m :=
  foldedBLRLocalLowerBoundsOfDimTwoHomogeneousLower (F := F) (m := m)
    (fun _ hh => planeWordBestLinearAgreement_cube_le_planeWordBLR (F := F) hh)

/-- The folded BLR inverse theorem (Moshkovitz–Raz Appendix C) for homogeneous words on
`F^m`, as a `FoldedLinTestInverseBLRContract`, obtained from `foldedBLRLocalLowerBounds`. -/
def foldedLinTestInverseBLRContract (m : ℕ) [Nonempty (HadAmbient F m)] :
    FoldedLinTestInverseBLRContract F m :=
  foldedLinTestInverseBLRContractOfLocalLower
    (F := F) (m := m) (foldedBLRLocalLowerBounds (F := F) m)

end HadLintest

end

end PCP.DHK
