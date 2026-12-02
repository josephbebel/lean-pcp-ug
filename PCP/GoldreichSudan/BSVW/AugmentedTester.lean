import PCP.GoldreichSudan.BSVW.ProjectiveOrigin
import PCP.DHK.Filler.CoordinateRandom
import PCP.BGHSV04.Verifier.CarrierDistance

/-!
# The augmented two-query tester for Lemma 5.1 of Ben-Sasson–Sudan–Vadhan–Wigderson

This file builds the two-query linear tester for the augmented Friedl–Sudan (FS) code used in
Lemma 5.1 of Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW03). A word assigns a univariate
polynomial symbol to each canonical pseudorandom line and to each normalized line through the
origin (index type `BSVWAugmentedCarrier`). The tester `bsvwAugmentedTester` picks one of two
tests with probability `1/2` each: two pseudorandom lines through a common point, or a
pseudorandom line against the line through the origin and the same point; these are the two
losses bounded in `PCP.GoldreichSudan.BSVW.ProjectiveOrigin`.

The main results are perfect completeness (`bsvwAugmentedTester_perfectCompleteness`), the
rejection probability as half the sum of the two losses (`bsvwAugmentedTester_rejProb_eq_half_add`),
decoding a word of small rejection probability to a nearby codeword
(`exists_augmentedFSWord_close_of_rejProb_le`, via Theorem A.6 of BSVW03), and the resulting
rejection of far words with coefficient `2^-45` (`bsvwAugmentedTester_rejectsFar`). The file also
proves distance and injectivity for the code (`bsvwAugmentedFSWordFin_distance_ge`,
`bsvwAugmentedBlockCode_encode_injective`).
-/

namespace PCP.GoldreichSudan
section

open PCP.MRLowDegree
open PCP.BGHSV04
open DHK.HadLintest

noncomputable section

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] {n d : ℕ}

/-- Concatenate two block symbols in the coordinate order used by a two-query linear tester. -/
def twoSymbolView (a b : Sym F (d + 1)) : Fin (2 * (d + 1)) → F :=
  fun i => ![a, b] (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Two distinct degree-`≤ d` coefficient vectors disagree on at least a
`1 - d / |F|` fraction of field parameters. -/
theorem symEval_disagreementProb_ge_one_sub
    (a b : Sym F (d + 1)) (hab : a ≠ b) :
    1 - (d : ℝ) / Fintype.card F ≤
      Probability.eventProb (fun t : F => symEval a t ≠ symEval b t) := by
  classical
  by_cases hdF : d ≤ Fintype.card F
  · let q : Polynomial F := symPoly a - symPoly b
    have hq : q ≠ 0 := by
      intro hzero
      apply hab
      funext i
      have hcoeff := congrArg (fun p : Polynomial F => p.coeff (i : ℕ))
        (sub_eq_zero.mp hzero)
      simpa using hcoeff
    have hqdeg : q.natDegree ≤ d := by
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (symPoly_natDegree_le a) (symPoly_natDegree_le b))
    have hagree :
        (Finset.univ.filter fun t : F => symEval a t = symEval b t).card ≤ d := by
      have hroots := card_filter_eval_eq_zero_le hq
      have hset :
          (Finset.univ.filter fun t : F => symEval a t = symEval b t) =
            Finset.univ.filter fun t : F => q.eval t = 0 := by
        apply Finset.filter_congr
        intro t _
        simp [q, Polynomial.eval_sub, symPoly_eval, sub_eq_zero]
      rw [hset]
      exact hroots.trans hqdeg
    rw [Probability.eventProb_eq_filter_card_div]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F))
      (p := fun t : F => symEval a t = symEval b t)
    have hnot :
        (Finset.univ.filter fun t : F => ¬symEval a t = symEval b t) =
          Finset.univ.filter fun t : F => symEval a t ≠ symEval b t := by
      rfl
    rw [hnot] at hsplit
    have hdisagree :
        Fintype.card F - d ≤
          (Finset.univ.filter fun t : F => symEval a t ≠ symEval b t).card := by
      simp only [Finset.card_univ] at hsplit
      omega
    have hcardPos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    rw [show 1 - (d : ℝ) / Fintype.card F =
        ((Fintype.card F : ℝ) - d) / Fintype.card F by field_simp]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcardPos)
    exact_mod_cast hdisagree
  · have hdF' : (Fintype.card F : ℝ) < d := by
      exact_mod_cast Nat.lt_of_not_ge hdF
    have hcardPos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    have hnonneg := Probability.eventProb_nonneg
      (fun t : F => symEval a t ≠ symEval b t)
    have hratio : 1 < (d : ℝ) / Fintype.card F :=
      (lt_div_iff₀ hcardPos).2 (by simpa using hdF')
    linarith

/-- After omitting the zero parameter, two distinct degree-`≤ d` symbols still disagree on at
least a `1 - (d+1)/|F|` fraction of the nonzero parameters; this is the bound used for the
lines through the origin. -/
theorem symEval_units_disagreementProb_ge_one_sub_succ
    (a b : Sym F (d + 1)) (hab : a ≠ b) :
    1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F ≤
      Probability.eventProb (fun u : Fˣ => symEval a (u : F) ≠ symEval b (u : F)) := by
  classical
  by_cases hdF : d + 1 ≤ Fintype.card F
  · let q : Polynomial F := symPoly a - symPoly b
    have hq : q ≠ 0 := by
      intro hzero
      apply hab
      funext i
      have hcoeff := congrArg (fun p : Polynomial F => p.coeff (i : ℕ))
        (sub_eq_zero.mp hzero)
      simpa using hcoeff
    have hqdeg : q.natDegree ≤ d := by
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (symPoly_natDegree_le a) (symPoly_natDegree_le b))
    let agreeUnits : Finset Fˣ :=
      Finset.univ.filter fun u : Fˣ => symEval a (u : F) = symEval b (u : F)
    let agreeField : Finset F :=
      Finset.univ.filter fun t : F => symEval a t = symEval b t
    have hagreeField : agreeField.card ≤ d := by
      have hroots := card_filter_eval_eq_zero_le hq
      have hset : agreeField = Finset.univ.filter fun t : F => q.eval t = 0 := by
        apply Finset.filter_congr
        intro t _
        simp [agreeField, q, Polynomial.eval_sub, symPoly_eval, sub_eq_zero]
      rw [hset]
      exact hroots.trans hqdeg
    have himage : agreeUnits.image (fun u : Fˣ => (u : F)) ⊆ agreeField := by
      intro t ht
      simp only [Finset.mem_image] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      simpa [agreeUnits, agreeField] using hu
    have hagreeUnits : agreeUnits.card ≤ d := by
      calc
        agreeUnits.card = (agreeUnits.image (fun u : Fˣ => (u : F))).card := by
          symm
          exact Finset.card_image_of_injective agreeUnits Units.val_injective
        _ ≤ agreeField.card := Finset.card_le_card himage
        _ ≤ d := hagreeField
    rw [Probability.eventProb_eq_filter_card_div]
    have hcardUnits : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    have hdUnits : d ≤ Fintype.card Fˣ := by
      rw [hcardUnits]
      omega
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Fˣ))
      (p := fun u : Fˣ => symEval a (u : F) = symEval b (u : F))
    have hnot :
        (Finset.univ.filter fun u : Fˣ =>
            ¬symEval a (u : F) = symEval b (u : F)) =
          Finset.univ.filter fun u : Fˣ =>
            symEval a (u : F) ≠ symEval b (u : F) := by
      rfl
    rw [hnot] at hsplit
    have hdisagree :
        Fintype.card Fˣ - d ≤
          (Finset.univ.filter fun u : Fˣ =>
            symEval a (u : F) ≠ symEval b (u : F)).card := by
      change agreeUnits.card + _ = _ at hsplit
      simp only [Finset.card_univ] at hsplit
      omega
    have hcardPos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    have hunitPos : (0 : ℝ) < Fintype.card Fˣ := by
      exact_mod_cast Fintype.card_pos
    have hunitDenPos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
      exact sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
    have hnum : (0 : ℝ) ≤ (Fintype.card F : ℝ) - (d + 1 : ℕ) :=
      sub_nonneg.mpr (by exact_mod_cast hdF)
    push_cast at hnum
    apply le_trans (show
      1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F ≤
        ((Fintype.card Fˣ : ℝ) - d) / Fintype.card Fˣ by
          rw [hcardUnits]
          push_cast [Nat.cast_sub (Fintype.one_lt_card.le)]
          calc
            1 - ((d : ℝ) + 1) / Fintype.card F =
                ((Fintype.card F : ℝ) - ((d : ℝ) + 1)) / Fintype.card F := by
              rw [sub_div]
              field_simp
            _ = ((Fintype.card F : ℝ) - 1 - d) / Fintype.card F := by
              congr 1
              ring
            _ ≤ ((Fintype.card F : ℝ) - 1 - d) /
                ((Fintype.card F : ℝ) - 1) :=
              div_le_div_of_nonneg_left (by linarith) hunitDenPos (by linarith))
    apply div_le_div_of_nonneg_right _ (le_of_lt hunitPos)
    norm_cast
  · have hdF' : (Fintype.card F : ℝ) < (d + 1 : ℕ) := by
      exact_mod_cast Nat.lt_of_not_ge hdF
    have hcardPos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    have hnonneg := Probability.eventProb_nonneg
      (fun u : Fˣ => symEval a (u : F) ≠ symEval b (u : F))
    have hratio : 1 < ((d + 1 : ℕ) : ℝ) / Fintype.card F :=
      (lt_div_iff₀ hcardPos).2 (by simpa using hdF')
    linarith

/-- On `Option A` with `A` nonempty, the event "`some a` with `E a`" has at least half the
probability of `E` on `A`. -/
theorem half_eventProb_le_option_some
    {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) :
    (1 / 2 : ℝ) * Probability.eventProb E ≤
      Probability.eventProb (fun o : Option A =>
        match o with
        | none => False
        | some a => E a) := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.sum_option, Fintype.card_option]
  simp only [ite_false, zero_add, Nat.cast_add, Nat.cast_one]
  let S : ℝ := ∑ a : A, if E a then 1 else 0
  let N : ℝ := Fintype.card A
  have hS : 0 ≤ S := by
    exact Finset.sum_nonneg fun a _ => by
      by_cases ha : E a <;> simp [ha]
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have hNone : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  change (1 / 2 : ℝ) * (S / N) ≤ S / (N + 1)
  rw [show (1 / 2 : ℝ) * (S / N) = S / (2 * N) by ring]
  exact div_le_div_of_nonneg_left hS (by linarith) (by linarith)

/-- On `Option A` with `A` nonempty, the event "`some a` with `E a`" has at most the
probability of `E` on `A`. -/
theorem eventProb_option_some_le
    {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) :
    Probability.eventProb (fun o : Option A =>
        match o with
        | none => False
        | some a => E a) ≤
      Probability.eventProb E := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.sum_option, Fintype.card_option]
  simp only [ite_false, zero_add, Nat.cast_add, Nat.cast_one]
  let S : ℝ := ∑ a : A, if E a then 1 else 0
  let N : ℝ := Fintype.card A
  have hS : 0 ≤ S := by
    exact Finset.sum_nonneg fun a _ => by
      by_cases ha : E a <;> simp [ha]
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  change S / (N + 1) ≤ S / N
  exact div_le_div_of_nonneg_left hS hN (by linarith)

omit [DecidableEq F] in
/-- The BSVW field-size hypothesis leaves at least a quarter of the line-symbol root-count
factor. -/
theorem one_fourth_le_lineRootFactor (hd : 5 * d ≤ Fintype.card F) :
    (1 / 4 : ℝ) ≤ 1 - (d : ℝ) / Fintype.card F := by
  have hcardPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hdReal : 5 * (d : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hd
  have hratio : (d : ℝ) / Fintype.card F ≤ 1 / 5 := by
    rw [div_le_iff₀ hcardPos]
    nlinarith
  linarith

omit [DecidableEq F] in
/-- If `5d ≤ |F|`, then `1/4 ≤ (1/2)(1 - (d+1)/|F|)`: the root-count factor for origin symbols
restricted to nonzero parameters, with the factor `1/2` of `half_eventProb_le_option_some`. -/
theorem one_fourth_le_originRootFactor (hd : 5 * d ≤ Fintype.card F) :
    (1 / 4 : ℝ) ≤
      (1 / 2 : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) := by
  have hcardPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have htwo : 2 * (d + 1) ≤ Fintype.card F := by
    cases d with
    | zero =>
        have hF := (Fintype.one_lt_card : 1 < Fintype.card F)
        omega
    | succ d => omega
  have htwoReal : 2 * (((d + 1 : ℕ) : ℝ)) ≤ Fintype.card F := by
    exact_mod_cast htwo
  have hratio : (((d + 1 : ℕ) : ℝ)) / Fintype.card F ≤ 1 / 2 := by
    rw [div_le_iff₀ hcardPos]
    nlinarith
  linarith

/-- Root counting bounds the canonical-line symbol distance from the FS word of `P` by the
line-vs-polynomial disagreement over all canonical lines. -/
theorem canonicalLineSymbolDistance_le_testRejection
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d) :
    (1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance w (canonicalFSWord d direction pivot P) ≤
      canonicalLineTestRejectionProb direction pivot
        (fun x => MvPolynomial.eval x P) (fun line => symPoly (w line)) := by
  classical
  unfold canonicalLineTestRejectionProb
  calc
    (1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance w (canonicalFSWord d direction pivot P) =
      Probability.avg (fun line =>
        (1 - (d : ℝ) / Fintype.card F) *
          if w line ≠ canonicalFSWord d direction pivot P line then 1 else 0) := by
      unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
      rw [← Finset.mul_sum, Finset.sum_boole]
      ring
    _ ≤ Probability.avg (fun line =>
        Probability.eventProb (fun t : F =>
          (symPoly (w line)).eval t ≠
            MvPolynomial.eval (canonicalLinePoint direction pivot line t) P)) := by
      apply Probability.avg_le_avg
      intro line
      by_cases hline : w line = canonicalFSWord d direction pivot P line
      · simp only [hline, ne_eq, not_true_eq_false, ite_false]
        have hnonneg := Probability.eventProb_nonneg (fun t : F =>
          (symPoly (canonicalFSWord d direction pivot P line)).eval t ≠
            MvPolynomial.eval (canonicalLinePoint direction pivot line t) P)
        convert hnonneg using 1 <;> simp
      · have hroot :=
          symEval_disagreementProb_ge_one_sub (w line)
            (canonicalFSWord d direction pivot P line) hline
        have hevent :
            Probability.eventProb (fun t : F =>
              symEval (w line) t ≠ symEval (canonicalFSWord d direction pivot P line) t) =
            Probability.eventProb (fun t : F =>
              (symPoly (w line)).eval t ≠
                MvPolynomial.eval (canonicalLinePoint direction pivot line t) P) := by
          apply congrArg Probability.eventProb
          funext t
          rw [symPoly_eval, canonicalFSWord, symEval_fsEncode hP, canonicalFSLine_eval]
        rw [hevent] at hroot
        simpa [hline] using hroot

/-- The line-vs-polynomial disagreement on canonical lines is at most the point–line loss of
the fixed anchor direction plus the disagreement of the decoded point table with the
polynomial. -/
theorem canonicalLineTestRejection_le_anchor_add_point
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) :
    canonicalLineTestRejectionProb direction pivot
        (fun x => MvPolynomial.eval x P) (fun line => symPoly (w line)) ≤
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir w y₀ x ≠
            MvPolynomial.eval x P) := by
  classical
  rw [canonicalLineTestRejectionProb_eq_ldTestRejectionProb direction pivot hdir]
  let f := canonicalLinePointTable d direction pivot hdir w y₀
  let g := canonicalReceivedLinePolynomial d direction pivot hdir w
  let read : ((Fin (n + 1) → F) × Y) → F := fun s =>
    PCP.BSVW03.lineReadback (canonicalLineSystem direction pivot hdir) g
      ((canonicalLineSystem direction pivot hdir).through s.1 s.2) s.1
  have hmono :
      Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
          read s ≠ MvPolynomial.eval s.1 P) ≤
        Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
          read s ≠ f s.1 ∨ f s.1 ≠ MvPolynomial.eval s.1 P) := by
    apply Probability.eventProb_mono
    intro s hs
    by_contra hnone
    push Not at hnone
    exact hs (hnone.1.trans hnone.2)
  have hpoint :
      Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
          f s.1 ≠ MvPolynomial.eval s.1 P) =
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          f x ≠ MvPolynomial.eval x P) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    unfold Probability.propIndicator Probability.eventProb
    apply congrArg Probability.avg
    funext x
    by_cases hx : f x ≠ MvPolynomial.eval x P <;> simp [hx]
  have hanchor :
      Probability.eventProb (fun s : (Fin (n + 1) → F) × Y => read s ≠ f s.1) =
        canonicalAnchorPointLineLoss d direction pivot hdir w y₀ := by
    rw [canonicalAnchorPointLineLoss_eq_ldTestRejectionProb]
    rfl
  calc
    PCP.BSVW03.ldTestRejectionProb (canonicalLineSystem direction pivot hdir)
        (fun x => MvPolynomial.eval x P) (fun line => symPoly (w line)) =
      Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
        read s ≠ MvPolynomial.eval s.1 P) := by
      rfl
    _ ≤ Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
        read s ≠ f s.1 ∨ f s.1 ≠ MvPolynomial.eval s.1 P) := hmono
    _ ≤ Probability.eventProb (fun s : (Fin (n + 1) → F) × Y => read s ≠ f s.1) +
        Probability.eventProb (fun s : (Fin (n + 1) → F) × Y =>
          f s.1 ≠ MvPolynomial.eval s.1 P) := Probability.eventProb_or_le _ _
    _ = canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir w y₀ x ≠
            MvPolynomial.eval x P) := by
      rw [hanchor, hpoint]

/-- The canonical-line part of a received augmented word is close to `P` whenever its selected
anchor table is close to `P` and its point--line loss is small. -/
theorem canonicalLineSymbolDistance_le_anchor_add_point
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d) :
    (1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance w (canonicalFSWord d direction pivot P) ≤
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir w y₀ x ≠
            MvPolynomial.eval x P) := by
  exact (canonicalLineSymbolDistance_le_testRejection direction pivot w P hP).trans
    (canonicalLineTestRejection_le_anchor_add_point direction pivot hdir w y₀ P)

/-- The intersecting-lines matrix accepts two arbitrary symbols exactly when their
univariate evaluations agree at its two parameters. -/
theorem intersectingCondition_sat_twoSymbolView_iff
    (R : IntersectingRand F (n + 1)) (a b : Sym F (d + 1)) :
    ((intersectingLinesTester F (n + 1) d).cond R).Sat (twoSymbolView a b) ↔
      symEval a R.2.1 = symEval b R.2.2 := by
  constructor
  · intro h
    unfold LinearConditions.Sat at h
    have h0 := congrFun h (0 : Fin (2 * (d + 1)))
    simp only [intersectingLinesTester, Matrix.mulVec, Matrix.of_apply, dotProduct,
      Pi.zero_apply] at h0
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))] at h0
    simp only [intersectRow, twoSymbolView, Equiv.symm_apply_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
      ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      Finset.sum_neg_distrib] at h0
    have hsum : (∑ i : Fin (d + 1), R.2.1 ^ (i : ℕ) * a i) =
        ∑ i : Fin (d + 1), R.2.2 ^ (i : ℕ) * b i :=
      sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
    simpa [symEval, mul_comm] using hsum
  · intro h
    have hsum : (∑ i : Fin (d + 1), R.2.1 ^ (i : ℕ) * a i) =
        ∑ i : Fin (d + 1), R.2.2 ^ (i : ℕ) * b i := by
      simpa [symEval, mul_comm] using h
    unfold LinearConditions.Sat
    funext row
    by_cases hrow : row = 0
    · subst row
      simp only [intersectingLinesTester, Matrix.mulVec, Matrix.of_apply, dotProduct,
        Pi.zero_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [intersectRow, twoSymbolView, Equiv.symm_apply_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
        ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
        Finset.sum_neg_distrib]
      rw [hsum]
      simp
    · simp [intersectingLinesTester, Matrix.mulVec, dotProduct, hrow]

/-- The index type of an augmented FS word: the canonical pseudorandom lines
(`canonicalLineCarrier`) together with the normalized directions of lines through the origin. -/
abbrev BSVWAugmentedCarrier (F Y : Type) [Field F] (n : ℕ)
    (pivot : Y → Fin (n + 1)) :=
  Sum (canonicalLineCarrier (F := F) pivot) (CoordinateDirection F (n + 1))

/-- An enumeration of `BSVWAugmentedCarrier` by `Fin (card _)`, the indexing used by
`LinearCodewordTester`. -/
def bsvwAugmentedIdx
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Y : Type) [Fintype Y] (n : ℕ) (pivot : Y → Fin (n + 1)) :
    BSVWAugmentedCarrier F Y n pivot ≃
      Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) :=
  Fintype.equivFin _

/-- The FS symbols of `p` on the normalized lines through the origin: the restriction of `p` to
the line `t ↦ t · dir`. -/
def projectiveOriginFSWord (d : ℕ) (p : MvPolynomial (Fin (n + 1)) F) :
    CoordinateDirection F (n + 1) → Sym F (d + 1) :=
  fun dir => fsEncode d p ⟨0, dir.point⟩

omit [Fintype F] [Fintype Y] [Nonempty Y] in
/-- For `p` of total degree `≤ d`, reading the origin-line FS symbol of `p` at a nonzero point
`x` gives `p(x)`. -/
theorem projectiveOriginFSReadback_eq_eval
    (p : MvPolynomial (Fin (n + 1)) F) (hp : p.totalDegree ≤ d)
    {x : Fin (n + 1) → F} (hx : x ≠ 0) :
    projectiveOriginRead (projectiveOriginFSWord d p) x =
      MvPolynomial.eval x p := by
  cases henc : coordinateSectionEncode x with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) x
      rw [henc] at hdecode
      exact False.elim (hx (by simpa using hdecode.symm))
  | some du =>
      rcases du with ⟨dir, u⟩
      have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) x
      rw [henc] at hdecode
      simp only [projectiveOriginRead, henc]
      change symEval (fsEncode d p ⟨0, dir.point⟩) (u : F) = _
      rw [symEval_fsEncode hp]
      rw [show (Line.mk 0 dir.point).eval (u : F) = x by
        calc
          (Line.mk 0 dir.point).eval (u : F) = (u : F) • dir.point := by
            funext j
            simp [Line.eval, Pi.smul_apply]
          _ = x := hdecode]

/-- Ambient evaluation disagreement is no larger than disagreement of the normalized
projective-origin FS symbols.  The zero vector is handled as its own atom: if the values at
zero differ then every origin symbol differs; otherwise the coordinate-section chart sends all
remaining disagreements to direction-and-unit disagreements. -/
theorem evalDisagreement_le_projectiveOriginFSWordDistance
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) ≤
      PCP.RobustLTC.relativeDistance
        (projectiveOriginFSWord d P) (projectiveOriginFSWord d Q) := by
  classical
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  by_cases hzero : MvPolynomial.eval 0 P ≠ MvPolynomial.eval 0 Q
  · have hall : ∀ dir : CoordinateDirection F (n + 1),
        projectiveOriginFSWord d P dir ≠ projectiveOriginFSWord d Q dir := by
      intro dir hsymbol
      apply hzero
      have hread := congrArg
        (fun s => symEval (F := F) (d := d) s 0) hsymbol
      change symEval (fsEncode d P ⟨0, dir.point⟩) 0 =
        symEval (fsEncode d Q ⟨0, dir.point⟩) 0 at hread
      rw [symEval_fsEncode hP, symEval_fsEncode hQ] at hread
      simpa [Line.eval] using hread
    have hdistance : PCP.RobustLTC.relativeDistance
        (projectiveOriginFSWord d P) (projectiveOriginFSWord d Q) = 1 := by
      unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
      simp [hall]
    rw [hdistance]
    exact Probability.eventProb_le_one _
  · have hzeroEq : MvPolynomial.eval 0 P = MvPolynomial.eval 0 Q :=
      not_ne_iff.mp hzero
    let productEvent : CoordinateDirection F (n + 1) × Fˣ → Prop := fun du =>
      symEval (projectiveOriginFSWord d P du.1) (du.2 : F) ≠
        symEval (projectiveOriginFSWord d Q du.1) (du.2 : F)
    let optionEvent : Option (CoordinateDirection F (n + 1) × Fˣ) → Prop
      | none => False
      | some du => productEvent du
    have hchart :
        Probability.eventProb (fun x : Fin (n + 1) → F =>
            MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
          Probability.eventProb optionEvent := by
      refine Probability.eventProb_equiv
        (coordinateSectionEquiv (F := F) (m := n + 1)) _ _ ?_
      intro x
      cases henc : coordinateSectionEncode x with
      | none =>
          have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) x
          rw [henc] at hdecode
          have hx : x = 0 := by simpa using hdecode.symm
          simp [optionEvent, coordinateSectionEquiv, hx]
          simpa using hzeroEq
      | some du =>
          rcases du with ⟨dir, u⟩
          have hx : x ≠ 0 := by
            intro hx
            rw [hx, coordinateSectionEncode_zero] at henc
            contradiction
          have hPread := projectiveOriginFSReadback_eq_eval
            (d := d) P hP hx
          have hQread := projectiveOriginFSReadback_eq_eval
            (d := d) Q hQ hx
          rw [projectiveOriginRead, henc] at hPread hQread
          simp [optionEvent, productEvent, coordinateSectionEquiv, henc,
            hPread, hQread]
    have hoptionLe : Probability.eventProb optionEvent ≤ Probability.eventProb productEvent := by
      have hraw := eventProb_option_some_le productEvent
      convert hraw using 1
      unfold Probability.eventProb
      congr 1
      funext o
      cases o <;> rfl
    have hproductMono : Probability.eventProb productEvent ≤
        Probability.eventProb (fun du : CoordinateDirection F (n + 1) × Fˣ =>
          projectiveOriginFSWord d P du.1 ≠ projectiveOriginFSWord d Q du.1) := by
      apply Probability.eventProb_mono
      intro du hvalue hsymbol
      apply hvalue
      exact congrArg
        (fun s => symEval (F := F) (d := d) s (du.2 : F)) hsymbol
    have hproductProject :
        Probability.eventProb (fun du : CoordinateDirection F (n + 1) × Fˣ =>
            projectiveOriginFSWord d P du.1 ≠ projectiveOriginFSWord d Q du.1) =
          Probability.eventProb (fun dir : CoordinateDirection F (n + 1) =>
            projectiveOriginFSWord d P dir ≠ projectiveOriginFSWord d Q dir) := by
      rw [Probability.eventProb_prod_eq_avg_right]
      simp_rw [Probability.eventProb_const]
      unfold Probability.propIndicator Probability.eventProb
      apply congrArg Probability.avg
      funext dir
      by_cases hdir : projectiveOriginFSWord d P dir ≠
          projectiveOriginFSWord d Q dir <;> simp [hdir]
    have hdistance :
        PCP.RobustLTC.relativeDistance
            (projectiveOriginFSWord d P) (projectiveOriginFSWord d Q) =
          Probability.eventProb (fun dir : CoordinateDirection F (n + 1) =>
            projectiveOriginFSWord d P dir ≠ projectiveOriginFSWord d Q dir) := by
      unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
      rw [Probability.eventProb_eq_filter_card_div]
      simp
    calc
      Probability.eventProb (fun x : Fin (n + 1) → F =>
          MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
          Probability.eventProb optionEvent := hchart
      _ ≤ Probability.eventProb productEvent := hoptionLe
      _ ≤ Probability.eventProb (fun du : CoordinateDirection F (n + 1) × Fˣ =>
          projectiveOriginFSWord d P du.1 ≠ projectiveOriginFSWord d Q du.1) :=
        hproductMono
      _ = Probability.eventProb (fun dir : CoordinateDirection F (n + 1) =>
          projectiveOriginFSWord d P dir ≠ projectiveOriginFSWord d Q dir) :=
        hproductProject
      _ = _ := hdistance.symm

/-- Root counting on the nonzero parameters, averaged over normalized origin directions: the
origin-symbol distance from the FS word of `P`, times `1 - (d+1)/|F|`, is at most the
disagreement probability over pairs (direction, unit). -/
theorem projectiveOriginSymbolDistance_le_productReadDisagreement
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance originWord
          (projectiveOriginFSWord d P) ≤
      Probability.eventProb (fun du : CoordinateDirection F (n + 1) × Fˣ =>
        symEval (originWord du.1) (du.2 : F) ≠
          symEval (projectiveOriginFSWord d P du.1) (du.2 : F)) := by
  classical
  rw [show PCP.RobustLTC.relativeDistance originWord
      (projectiveOriginFSWord d P) =
        Probability.eventProb (fun dir : CoordinateDirection F (n + 1) =>
          originWord dir ≠ projectiveOriginFSWord d P dir) by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp]
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [show (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) *
        Probability.eventProb (fun dir : CoordinateDirection F (n + 1) =>
          originWord dir ≠ projectiveOriginFSWord d P dir) =
      Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
        (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) *
          Probability.propIndicator
            (originWord dir ≠ projectiveOriginFSWord d P dir)) by
    unfold Probability.eventProb
    rw [Probability.avg_mul_left]
    congr 1]
  apply Probability.avg_le_avg
  intro dir
  by_cases hdir : originWord dir = projectiveOriginFSWord d P dir
  · simp [hdir, Probability.propIndicator, Probability.eventProb, Probability.avg]
  · simpa [Probability.propIndicator, hdir] using
      symEval_units_disagreementProb_ge_one_sub_succ
        (originWord dir) (projectiveOriginFSWord d P dir) hdir

/-- Half the disagreement probability over pairs (normalized direction, unit) is at most the
probability that a uniform point `x` of `F^(n+1)` is nonzero and the origin-line read at `x`
differs from `P(x)`. The pairs parametrize the nonzero points; the factor `1/2` accounts for the
zero vector. -/
theorem half_projectiveOriginProductDisagreement_le_nonzeroAmbient
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d) :
    (1 / 2 : ℝ) *
        Probability.eventProb (fun du : CoordinateDirection F (n + 1) × Fˣ =>
          symEval (originWord du.1) (du.2 : F) ≠
            symEval (projectiveOriginFSWord d P du.1) (du.2 : F)) ≤
      Probability.eventProb (fun x : Fin (n + 1) → F =>
        x ≠ 0 ∧ projectiveOriginRead originWord x ≠ MvPolynomial.eval x P) := by
  classical
  let productEvent : CoordinateDirection F (n + 1) × Fˣ → Prop := fun du =>
    symEval (originWord du.1) (du.2 : F) ≠
      symEval (projectiveOriginFSWord d P du.1) (du.2 : F)
  let optionEvent : Option (CoordinateDirection F (n + 1) × Fˣ) → Prop
    | none => False
    | some du => productEvent du
  letI : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  have hoptionRaw := half_eventProb_le_option_some productEvent
  have hoption : (1 / 2 : ℝ) * Probability.eventProb productEvent ≤
      Probability.eventProb optionEvent := by
    convert hoptionRaw using 1
    unfold Probability.eventProb
    congr 1
    funext o
    cases o <;> rfl
  have hreindex :
      Probability.eventProb (fun x : Fin (n + 1) → F =>
          x ≠ 0 ∧ projectiveOriginRead originWord x ≠ MvPolynomial.eval x P) =
        Probability.eventProb optionEvent := by
    refine Probability.eventProb_equiv
      (coordinateSectionEquiv (F := F) (m := n + 1)) _ _ ?_
    intro x
    cases henc : coordinateSectionEncode x with
    | none =>
        have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) x
        rw [henc] at hdecode
        have hx : x = 0 := by simpa using hdecode.symm
        simp [optionEvent, coordinateSectionEquiv, hx]
    | some du =>
        rcases du with ⟨dir, u⟩
        have hx : x ≠ 0 := by
          intro hx
          rw [hx, coordinateSectionEncode_zero] at henc
          contradiction
        have hhonest := projectiveOriginFSReadback_eq_eval
          (d := d) P hP hx
        rw [projectiveOriginRead, henc] at hhonest
        simp [optionEvent, productEvent, coordinateSectionEquiv,
          projectiveOriginRead, henc, hx, hhonest]
  exact hoption.trans_eq hreindex.symm

/-- The projective-origin part of a word is close to the FS origin symbols of the decoded
polynomial: its distance is bounded by the sum of the selected anchor's point–line loss, the
observed pseudoline–origin loss, and the distance of the decoded point table from the polynomial
given by the augmented low-degree analysis. -/
theorem projectiveOriginSymbolDistance_le_anchor_add_origin_add_point
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : canonicalLineCarrier (F := F) pivot → Sym F (d + 1))
    (originWord : CoordinateDirection F (n + 1) → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d) :
    (1 / 2 : ℝ) *
        (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) *
        PCP.RobustLTC.relativeDistance originWord (projectiveOriginFSWord d P) ≤
      canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
        canonicalOriginObservedLoss d direction pivot hdir w originWord +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir w y₀ x ≠
            MvPolynomial.eval x P) := by
  classical
  let f := canonicalLinePointTable d direction pivot hdir w y₀
  let productEvent : CoordinateDirection F (n + 1) × Fˣ → Prop := fun du =>
    symEval (originWord du.1) (du.2 : F) ≠
      symEval (projectiveOriginFSWord d P du.1) (du.2 : F)
  have hroot := projectiveOriginSymbolDistance_le_productReadDisagreement
    (d := d) originWord P
  have hcarrier := half_projectiveOriginProductDisagreement_le_nonzeroAmbient
    (d := d) originWord P hP
  have hrootHalf :
      (1 / 2 : ℝ) *
          (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance originWord (projectiveOriginFSWord d P) ≤
        (1 / 2 : ℝ) * Probability.eventProb productEvent := by
    have h := mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa [productEvent, mul_assoc] using h
  have htriangle :
      Probability.eventProb (fun x : Fin (n + 1) → F =>
          x ≠ 0 ∧ projectiveOriginRead originWord x ≠ MvPolynomial.eval x P) ≤
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          x ≠ 0 ∧ projectiveOriginRead originWord x ≠ f x) +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          f x ≠ MvPolynomial.eval x P) := by
    calc
      _ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
          (x ≠ 0 ∧ projectiveOriginRead originWord x ≠ f x) ∨
            f x ≠ MvPolynomial.eval x P) := by
        apply Probability.eventProb_mono
        intro x hx
        by_cases hfirst : projectiveOriginRead originWord x ≠ f x
        · exact Or.inl ⟨hx.1, hfirst⟩
        · exact Or.inr (by
            intro hsecond
            exact hx.2 ((not_ne_iff.mp hfirst).trans hsecond))
      _ ≤ _ := Probability.eventProb_or_le _ _
  have hdecoded :
      Probability.eventProb (fun x : Fin (n + 1) → F =>
          x ≠ 0 ∧ projectiveOriginRead originWord x ≠ f x) =
        canonicalDecodedOriginLoss d direction pivot hdir w originWord y₀ := by
    unfold canonicalDecodedOriginLoss
    dsimp only [f]
    unfold Probability.eventProb
    apply congrArg Probability.avg
    funext x
    by_cases hx : x = 0
    · subst x
      simp [projectiveOriginPolynomial_eval_one_zero]
    · rw [projectiveOriginPolynomial_eval_one_of_ne_zero f originWord hx]
      by_cases hread : projectiveOriginRead originWord x = f x <;>
        simp [hx, hread]
  calc
    _ ≤ (1 / 2 : ℝ) * Probability.eventProb productEvent := hrootHalf
    _ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
        x ≠ 0 ∧ projectiveOriginRead originWord x ≠ MvPolynomial.eval x P) := by
      simpa [productEvent] using hcarrier
    _ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
          x ≠ 0 ∧ projectiveOriginRead originWord x ≠ f x) +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          f x ≠ MvPolynomial.eval x P) := htriangle
    _ = canonicalDecodedOriginLoss d direction pivot hdir w originWord y₀ +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          f x ≠ MvPolynomial.eval x P) := by rw [hdecoded]
    _ ≤ (canonicalAnchorPointLineLoss d direction pivot hdir w y₀ +
          canonicalOriginObservedLoss d direction pivot hdir w originWord) +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          f x ≠ MvPolynomial.eval x P) :=
      add_le_add
        (canonicalDecodedOriginLoss_le d direction pivot hdir w originWord y₀) le_rfl
    _ = _ := by rfl

/-- The augmented FS word of a polynomial `p`: its FS symbols on the canonical lines and on the
normalized lines through the origin. -/
def bsvwAugmentedFSWord (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) :
    BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1)
  | Sum.inl line => canonicalFSWord d direction pivot p line
  | Sum.inr dir => projectiveOriginFSWord d p dir

/-- Each of the two parts of the augmented word bounds the ambient evaluation disagreement, so the
distance on `BSVWAugmentedCarrier`, a weighted average of the two, does as well. -/
theorem evalDisagreement_le_bsvwAugmentedFSWordDistance
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) ≤
      PCP.RobustLTC.relativeDistance
        (bsvwAugmentedFSWord d direction pivot P)
        (bsvwAugmentedFSWord d direction pivot Q) := by
  classical
  let _ : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let pointDistance := Probability.eventProb (fun x : Fin (n + 1) → F =>
    MvPolynomial.eval x P ≠ MvPolynomial.eval x Q)
  let lineDistance := PCP.RobustLTC.relativeDistance
    (canonicalFSWord d direction pivot P) (canonicalFSWord d direction pivot Q)
  let originDistance := PCP.RobustLTC.relativeDistance
    (projectiveOriginFSWord d P) (projectiveOriginFSWord d Q)
  let lineWeight :=
    (Fintype.card (canonicalLineCarrier (F := F) pivot) : ℝ) /
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ)
  let originWeight :=
    (Fintype.card (CoordinateDirection F (n + 1)) : ℝ) /
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ)
  have hline : pointDistance ≤ lineDistance := by
    simpa [pointDistance, lineDistance] using
      evalDisagreement_le_canonicalFSWordDistance
        (d := d) direction pivot hdir P Q hP hQ
  have horigin : pointDistance ≤ originDistance := by
    simpa [pointDistance, originDistance] using
      evalDisagreement_le_projectiveOriginFSWordDistance
        (d := d) P Q hP hQ
  have hlineWeight : 0 ≤ lineWeight := by
    dsimp [lineWeight]
    positivity
  have horiginWeight : 0 ≤ originWeight := by
    dsimp [originWeight]
    positivity
  have hweightSum : lineWeight + originWeight = 1 := by
    dsimp [lineWeight, originWeight]
    rw [Fintype.card_sum]
    push_cast
    have hden : (0 : ℝ) <
        Fintype.card (canonicalLineCarrier (F := F) pivot) +
          Fintype.card (CoordinateDirection F (n + 1)) := by
      positivity
    field_simp [ne_of_gt hden]
  rw [PCP.BGHSV04.relativeDistance_sum_eq_weighted]
  change pointDistance ≤ lineWeight * lineDistance + originWeight * originDistance
  calc
    pointDistance = lineWeight * pointDistance + originWeight * pointDistance := by
      rw [← add_mul, hweightSum, one_mul]
    _ ≤ lineWeight * lineDistance + originWeight * originDistance :=
      add_le_add (mul_le_mul_of_nonneg_left hline hlineWeight)
        (mul_le_mul_of_nonneg_left horigin horiginWeight)

/-- Relative distance on `BSVWAugmentedCarrier` is at most the sum of the relative distances on
its two parts (the distance is a weighted sum of the two, with weights at most one). -/
theorem augmentedRawDistance_le_branchDistanceAdd
    (pivot : Y → Fin (n + 1))
    (received honest : BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1)) :
    PCP.RobustLTC.relativeDistance received honest ≤
      PCP.RobustLTC.relativeDistance
          (fun line => received (Sum.inl line)) (fun line => honest (Sum.inl line)) +
        PCP.RobustLTC.relativeDistance
          (fun dir => received (Sum.inr dir)) (fun dir => honest (Sum.inr dir)) := by
  classical
  letI : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  letI : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  rw [PCP.BGHSV04.relativeDistance_sum_eq_weighted]
  have hlineWeight :
      (Fintype.card (canonicalLineCarrier (F := F) pivot) : ℝ) /
          (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ) ≤ 1 := by
    rw [div_le_one]
    · rw [Fintype.card_sum]
      norm_cast
      omega
    · exact_mod_cast (Fintype.card_pos :
        0 < Fintype.card (BSVWAugmentedCarrier F Y n pivot))
  have horiginWeight :
      (Fintype.card (CoordinateDirection F (n + 1)) : ℝ) /
          (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ) ≤ 1 := by
    rw [div_le_one]
    · rw [Fintype.card_sum]
      norm_cast
      omega
    · exact_mod_cast (Fintype.card_pos :
        0 < Fintype.card (BSVWAugmentedCarrier F Y n pivot))
  have hlineNonneg := PCP.RobustLTC.relativeDistance_nonneg
    (fun line => received (Sum.inl line)) (fun line => honest (Sum.inl line))
  have horiginNonneg := PCP.RobustLTC.relativeDistance_nonneg
    (fun dir => received (Sum.inr dir)) (fun dir => honest (Sum.inr dir))
  nlinarith

/-- Categorywise BSVW correction on `BSVWAugmentedCarrier`.  Under the paper's field-size
hypothesis, one quarter of the full symbol distance is bounded by two copies of the selected
line-collision loss, one observed origin loss, and two copies of the decoded point error. -/
theorem augmentedRawCategorywiseDistance_le
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (received : BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d)
    (hd : 5 * d ≤ Fintype.card F)
    (hanchor : canonicalAnchorPointLineLoss d direction pivot hdir
        (fun line => received (Sum.inl line)) y₀ ≤
      canonicalLinePairLoss d direction pivot hdir
        (fun line => received (Sum.inl line))) :
    (1 / 4 : ℝ) * PCP.RobustLTC.relativeDistance received
        (bsvwAugmentedFSWord d direction pivot P) ≤
      2 * canonicalLinePairLoss d direction pivot hdir
          (fun line => received (Sum.inl line)) +
        canonicalOriginObservedLoss d direction pivot hdir
          (fun line => received (Sum.inl line))
          (fun dir => received (Sum.inr dir)) +
        2 * Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir
              (fun line => received (Sum.inl line)) y₀ x ≠
            MvPolynomial.eval x P) := by
  let lineWord := fun line => received (Sum.inl line)
  let originWord := fun dir => received (Sum.inr dir)
  let pointError := Probability.eventProb (fun x : Fin (n + 1) → F =>
    canonicalLinePointTable d direction pivot hdir lineWord y₀ x ≠
      MvPolynomial.eval x P)
  let lineDistance := PCP.RobustLTC.relativeDistance lineWord
    (canonicalFSWord d direction pivot P)
  let originDistance := PCP.RobustLTC.relativeDistance originWord
    (projectiveOriginFSWord d P)
  have hsplit := augmentedRawDistance_le_branchDistanceAdd
    (d := d) pivot received (bsvwAugmentedFSWord d direction pivot P)
  have hline := canonicalLineSymbolDistance_le_anchor_add_point
    (d := d) direction pivot hdir lineWord y₀ P hP
  have horigin := projectiveOriginSymbolDistance_le_anchor_add_origin_add_point
    (d := d) direction pivot hdir lineWord originWord y₀ P hP
  have hlineNonneg : 0 ≤ lineDistance :=
    PCP.RobustLTC.relativeDistance_nonneg _ _
  have horiginNonneg : 0 ≤ originDistance :=
    PCP.RobustLTC.relativeDistance_nonneg _ _
  have hlineQuarter : (1 / 4 : ℝ) * lineDistance ≤
      canonicalAnchorPointLineLoss d direction pivot hdir lineWord y₀ + pointError := by
    calc
      (1 / 4 : ℝ) * lineDistance ≤
          (1 - (d : ℝ) / Fintype.card F) * lineDistance :=
        mul_le_mul_of_nonneg_right (one_fourth_le_lineRootFactor hd) hlineNonneg
      _ ≤ _ := by simpa [lineWord, lineDistance, pointError] using hline
  have horiginQuarter : (1 / 4 : ℝ) * originDistance ≤
      canonicalAnchorPointLineLoss d direction pivot hdir lineWord y₀ +
        canonicalOriginObservedLoss d direction pivot hdir lineWord originWord +
        pointError := by
    calc
      (1 / 4 : ℝ) * originDistance ≤
          ((1 / 2 : ℝ) *
            (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F)) * originDistance :=
        mul_le_mul_of_nonneg_right (one_fourth_le_originRootFactor hd)
          horiginNonneg
      _ ≤ _ := by simpa [lineWord, originWord, originDistance, pointError, mul_assoc] using horigin
  have hfullQuarter :
      (1 / 4 : ℝ) * PCP.RobustLTC.relativeDistance received
          (bsvwAugmentedFSWord d direction pivot P) ≤
        (1 / 4 : ℝ) * lineDistance + (1 / 4 : ℝ) * originDistance := by
    have h := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa [lineWord, originWord, lineDistance, originDistance, mul_add,
      bsvwAugmentedFSWord] using h
  nlinarith

/-- `bsvwAugmentedFSWord`, reindexed by `Fin (card BSVWAugmentedCarrier)` via
`bsvwAugmentedIdx`. -/
def bsvwAugmentedFSWordFin (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) F) :
    Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1) :=
  fun j => bsvwAugmentedFSWord d direction pivot p
    ((bsvwAugmentedIdx F Y n pivot).symm j)

/-- The finite augmented FS encoding preserves at least the ambient Reed--Muller evaluation
distance. -/
theorem reedMullerDistance_le_bsvwAugmentedFSWordFin
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) ≤
      PCP.RobustLTC.relativeDistance
        (bsvwAugmentedFSWordFin d direction pivot P)
        (bsvwAugmentedFSWordFin d direction pivot Q) := by
  classical
  have hraw := evalDisagreement_le_bsvwAugmentedFSWordDistance
    (d := d) direction pivot hdir P Q hP hQ
  have hreindex := PCP.RobustLTC.Proximity.relativeDistance_comp_equiv
    (bsvwAugmentedIdx F Y n pivot)
    (bsvwAugmentedFSWordFin d direction pivot P)
    (bsvwAugmentedFSWordFin d direction pivot Q)
  rw [show PCP.RobustLTC.relativeDistance
      (bsvwAugmentedFSWord d direction pivot P)
      (bsvwAugmentedFSWord d direction pivot Q) =
        PCP.RobustLTC.relativeDistance
          (bsvwAugmentedFSWordFin d direction pivot P)
          (bsvwAugmentedFSWordFin d direction pivot Q) by
    simpa [bsvwAugmentedFSWordFin] using hreindex] at hraw
  exact hraw

/-- Distinct degree-bounded messages have the Reed--Muller relative-distance lower bound after
the finite augmented FS encoding. -/
theorem bsvwAugmentedFSWordFin_distance_ge
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hne : P ≠ Q) (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    1 - (d : ℝ) / Fintype.card F ≤
      PCP.RobustLTC.relativeDistance
        (bsvwAugmentedFSWordFin d direction pivot P)
        (bsvwAugmentedFSWordFin d direction pivot Q) := by
  have hagree := Codes.ReedMuller.distance_eventProb_le hne hP hQ
  have hcomplement := Probability.eventProb_not_eq_one_sub
    (fun x : Fin (n + 1) → F => MvPolynomial.eval x P = MvPolynomial.eval x Q)
  have hdisagree :
      Probability.eventProb (fun x : Fin (n + 1) → F =>
          MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
        1 - Probability.eventProb (fun x : Fin (n + 1) → F =>
          MvPolynomial.eval x P = MvPolynomial.eval x Q) := by
    simpa using hcomplement
  have hreedMuller : 1 - (d : ℝ) / Fintype.card F ≤
      Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) := by
    rw [hdisagree]
    linarith
  exact hreedMuller.trans
    (reedMullerDistance_le_bsvwAugmentedFSWordFin
      (d := d) direction pivot hdir P Q hP hQ)

/-- Below the field size, finite augmented FS encoding is injective on the bounded-degree
polynomial message space. -/
theorem bsvwAugmentedFSWordFin_injective
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (hd : d < Fintype.card F) :
    Function.Injective (fun P : {P : MvPolynomial (Fin (n + 1)) F //
        P.totalDegree ≤ d} =>
      bsvwAugmentedFSWordFin d direction pivot P.1) := by
  intro P Q hword
  apply Subtype.ext
  by_contra hne
  have hlower := bsvwAugmentedFSWordFin_distance_ge
    (d := d) direction pivot hdir P.1 Q.1 hne P.2 Q.2
  change bsvwAugmentedFSWordFin d direction pivot P.1 =
    bsvwAugmentedFSWordFin d direction pivot Q.1 at hword
  rw [hword] at hlower
  have hzero : PCP.RobustLTC.relativeDistance
      (bsvwAugmentedFSWordFin d direction pivot Q.1)
      (bsvwAugmentedFSWordFin d direction pivot Q.1) = 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    simp
  rw [hzero] at hlower
  have hcardPos : (0 : ℝ) < Fintype.card F := by positivity
  have hdReal : (d : ℝ) < Fintype.card F := by exact_mod_cast hd
  have hratio : (d : ℝ) / Fintype.card F < 1 :=
    (div_lt_one hcardPos).2 hdReal
  linarith

/-- The augmented FS code: the words `bsvwAugmentedFSWordFin d direction pivot p` for `p` of
total degree `≤ d`. -/
def bsvwAugmentedFSCodewords (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    Set (Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :=
  {w | ∃ p : MvPolynomial (Fin (n + 1)) F,
    p.totalDegree ≤ d ∧ w = bsvwAugmentedFSWordFin d direction pivot p}

omit [Nonempty Y] in
/-- The finite augmented FS encoder is `F`-linear in the polynomial. -/
theorem bsvwAugmentedFSWordFin_linear
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (a b : F) (P Q : MvPolynomial (Fin (n + 1)) F) :
    bsvwAugmentedFSWordFin d direction pivot (a • P + b • Q) =
      a • bsvwAugmentedFSWordFin d direction pivot P +
        b • bsvwAugmentedFSWordFin d direction pivot Q := by
  funext j
  let q := (bsvwAugmentedIdx F Y n pivot).symm j
  change bsvwAugmentedFSWord d direction pivot (a • P + b • Q) q =
    a • bsvwAugmentedFSWord d direction pivot P q +
      b • bsvwAugmentedFSWord d direction pivot Q q
  cases q with
  | inl line =>
      simpa [bsvwAugmentedFSWord, canonicalFSWord] using
        congrFun (fsEncode_linear (d := d) a b P Q)
          (canonicalFSLine direction pivot line)
  | inr dir =>
      simpa [bsvwAugmentedFSWord, projectiveOriginFSWord] using
        congrFun (fsEncode_linear (d := d) a b P Q) (Line.mk 0 dir.point)

/-- The augmented FS code as a `BlockCode`: a coefficient vector indexed by the monomials of
total degree `≤ d` is encoded by `bsvwAugmentedFSWordFin` of the corresponding polynomial. -/
noncomputable def bsvwAugmentedBlockCode
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    BlockCode F (d + 1) (Fintype.card (ExpLE (n + 1) d))
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) where
  encode c := bsvwAugmentedFSWordFin d direction pivot
    (msgPoly d fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e))

omit [Nonempty Y] in
/-- `bsvwAugmentedBlockCode` is block-linear. -/
theorem bsvwAugmentedBlockCode_isBlockLinearCode
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    BlockCode.IsBlockLinearCode
      (bsvwAugmentedBlockCode (d := d) direction pivot) := by
  intro a b p q
  have hc : (fun e =>
      (a • p + b • q) (Fintype.equivFin (ExpLE (n + 1) d) e)) =
      a • (fun e => p (Fintype.equivFin (ExpLE (n + 1) d) e)) +
        b • (fun e => q (Fintype.equivFin (ExpLE (n + 1) d) e)) := by
    funext e
    simp
  change bsvwAugmentedFSWordFin d direction pivot (msgPoly d (fun e =>
      (a • p + b • q) (Fintype.equivFin (ExpLE (n + 1) d) e))) =
    a • bsvwAugmentedFSWordFin d direction pivot
        (msgPoly d (fun e => p (Fintype.equivFin (ExpLE (n + 1) d) e))) +
      b • bsvwAugmentedFSWordFin d direction pivot
        (msgPoly d (fun e => q (Fintype.equivFin (ExpLE (n + 1) d) e)))
  rw [hc, msgPoly_linear, bsvwAugmentedFSWordFin_linear]

omit [Nonempty Y] in
/-- Coefficient messages parameterize exactly all degree-bounded augmented FS codewords. -/
theorem bsvwAugmentedBlockCode_codewords_eq
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    (bsvwAugmentedBlockCode (d := d) direction pivot).codewords =
      bsvwAugmentedFSCodewords d direction pivot := by
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨msgPoly d (fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e)),
      msgPoly_totalDegree_le _, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    let c₀ : ExpLE (n + 1) d → F :=
      polySpaceCoeffEquiv (F := F) (m := n + 1) (d := d)
        ⟨P, mem_polySpace.mpr hP⟩
    let c : Fin (Fintype.card (ExpLE (n + 1) d)) → F :=
      fun i => c₀ ((Fintype.equivFin (ExpLE (n + 1) d)).symm i)
    refine ⟨c, ?_⟩
    change bsvwAugmentedFSWordFin d direction pivot
      (msgPoly d (fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e))) =
        bsvwAugmentedFSWordFin d direction pivot P
    have hc : (fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e)) = c₀ := by
      funext e
      simp [c]
    rw [hc]
    have hpoly : (msgPoly d c₀ : MvPolynomial (Fin (n + 1)) F) = P := by
      exact congrArg Subtype.val
        ((polySpaceCoeffEquiv (F := F) (m := n + 1) (d := d)).left_inv
          ⟨P, mem_polySpace.mpr hP⟩)
    rw [hpoly]

/-- Below the field size, the coefficient-vector augmented block encoder is injective. -/
theorem bsvwAugmentedBlockCode_encode_injective
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (hd : d < Fintype.card F) :
    Function.Injective
      (bsvwAugmentedBlockCode (d := d) direction pivot).encode := by
  intro c c' hword
  change bsvwAugmentedFSWordFin d direction pivot
      (msgPoly d fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e)) =
    bsvwAugmentedFSWordFin d direction pivot
      (msgPoly d fun e => c' (Fintype.equivFin (ExpLE (n + 1) d) e)) at hword
  let P : {R : MvPolynomial (Fin (n + 1)) F // R.totalDegree ≤ d} :=
    ⟨msgPoly d (fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e)),
      msgPoly_totalDegree_le _⟩
  let Q : {R : MvPolynomial (Fin (n + 1)) F // R.totalDegree ≤ d} :=
    ⟨msgPoly d (fun e => c' (Fintype.equivFin (ExpLE (n + 1) d) e)),
      msgPoly_totalDegree_le _⟩
  have hPQ : P = Q := by
    have hinj := bsvwAugmentedFSWordFin_injective
      (d := d) direction pivot hdir hd
    apply hinj
    exact hword
  have hPQval : P.1 = Q.1 := congrArg Subtype.val hPQ
  funext i
  let e := (Fintype.equivFin (ExpLE (n + 1) d)).symm i
  have hcoeff := congrArg (fun R : MvPolynomial (Fin (n + 1)) F =>
    R.coeff e.toMono) hPQval
  dsimp [P, Q] at hcoeff
  rw [msgPoly_coeff, msgPoly_coeff] at hcoeff
  simpa [e] using hcoeff

/-- Recover the pseudoline part of a finite augmented word. -/
def bsvwAugmentedLinePart
    (pivot : Y → Fin (n + 1))
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :
    canonicalLineCarrier (F := F) pivot → Sym F (d + 1) :=
  fun line => w (bsvwAugmentedIdx F Y n pivot (Sum.inl line))

/-- Recover the projective-origin part of a finite augmented word. -/
def bsvwAugmentedOriginPart
    (pivot : Y → Fin (n + 1))
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :
    CoordinateDirection F (n + 1) → Sym F (d + 1) :=
  fun dir => w (bsvwAugmentedIdx F Y n pivot (Sum.inr dir))

/-- The categorywise augmented-distance inequality `augmentedRawCategorywiseDistance_le`,
restated in the finite indexing used by `LinearCodewordTester`. -/
theorem augmentedFiniteCategorywiseDistance_le
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d)
    (hd : 5 * d ≤ Fintype.card F)
    (hanchor : canonicalAnchorPointLineLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) y₀ ≤
      canonicalLinePairLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w)) :
    (1 / 4 : ℝ) * PCP.RobustLTC.relativeDistance w
        (bsvwAugmentedFSWordFin d direction pivot P) ≤
      2 * canonicalLinePairLoss d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) +
        canonicalOriginObservedLoss d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w) +
        2 * Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir
              (bsvwAugmentedLinePart pivot w) y₀ x ≠
            MvPolynomial.eval x P) := by
  classical
  let received : BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1) := fun q =>
    w (bsvwAugmentedIdx F Y n pivot q)
  have hraw := augmentedRawCategorywiseDistance_le
    (d := d) direction pivot hdir received y₀ P hP hd hanchor
  have hreindex := PCP.RobustLTC.Proximity.relativeDistance_comp_equiv
    (bsvwAugmentedIdx F Y n pivot) w
      (bsvwAugmentedFSWordFin d direction pivot P)
  have hreindex' :
      PCP.RobustLTC.relativeDistance received (bsvwAugmentedFSWord d direction pivot P) =
        PCP.RobustLTC.relativeDistance w (bsvwAugmentedFSWordFin d direction pivot P) := by
    simpa [received, bsvwAugmentedFSWordFin] using hreindex
  rw [hreindex'] at hraw
  have hlinePart : (fun line => received (Sum.inl line)) =
      bsvwAugmentedLinePart pivot w := by rfl
  have horiginPart : (fun dir => received (Sum.inr dir)) =
      bsvwAugmentedOriginPart pivot w := by rfl
  rw [hlinePart, horiginPart] at hraw
  exact hraw

/-- The random choices of the augmented tester: a Boolean selecting one of the two tests with
probability `1/2`, and a point with two pseudorandom directions, shared by both tests. -/
abbrev BSVWAugmentedRand (F Y : Type) (n : ℕ) :=
  Bool × CanonicalLineLineRand F Y n

/-- A system with no constraints, used only at the degenerate origin point. -/
def acceptAllLinearConditions (F : Type) [Field F] (m : ℕ) : LinearConditions F m :=
  ⟨0⟩

/-- The second coordinate queried by the origin test. At a nonzero point this is the normalized
direction of the line through the origin and the point; at zero the first pseudoline is queried
again and the test accepts. -/
def bsvwOriginQueryCarrier
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) : BSVWAugmentedCarrier F Y n pivot :=
  match coordinateSectionEncode R.point with
  | none => Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R)
  | some du => Sum.inr du.1

/-- The scalar parameter of the ambient point on its normalized projective origin line. -/
def bsvwOriginParam (x : Fin (n + 1) → F) : F :=
  match coordinateSectionEncode x with
  | none => 0
  | some du => du.2

/-- An intersecting-lines random choice holding the two evaluation parameters of the origin
test; its directions do not affect the condition matrix. -/
def bsvwOriginConditionRaw
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) : IntersectingRand F (n + 1) :=
  ((R.point, (direction R.direction₁, 0)),
    (CanonicalLineLineRand.param₁ direction pivot hdir R, bsvwOriginParam R.point))

/-- The augmented canonical-line tester of BSVW03. With probability `1/2` it compares two
pseudorandom lines through a common point, and otherwise a pseudorandom line with the line
through the origin and the same point. Both tests make two block queries and check homogeneous
linear conditions over `F`. -/
def bsvwAugmentedTester (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    LinearCodewordTester F
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) (d + 1) 2
      (BSVWAugmentedRand F Y n) where
  query R :=
    if R.1 then
      ![
        bsvwAugmentedIdx F Y n pivot
          (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2)),
        bsvwAugmentedIdx F Y n pivot
          (Sum.inl (CanonicalLineLineRand.line₂ direction pivot hdir R.2))]
    else
      ![
        bsvwAugmentedIdx F Y n pivot
          (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2)),
        bsvwAugmentedIdx F Y n pivot
          (bsvwOriginQueryCarrier direction pivot hdir R.2)]
  cond R :=
    if R.1 then
      (intersectingLinesTester F (n + 1) d).cond
        (CanonicalLineLineRand.raw direction pivot hdir R.2)
    else
      match coordinateSectionEncode R.2.point with
      | none => acceptAllLinearConditions F (2 * (d + 1))
      | some _ =>
          (intersectingLinesTester F (n + 1) d).cond
            (bsvwOriginConditionRaw direction pivot hdir R.2)

/-- Perfect completeness: every word of the augmented FS code is accepted for every random
choice. -/
theorem bsvwAugmentedTester_perfectCompleteness
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0) :
    (bsvwAugmentedTester d direction pivot hdir).PerfectCompleteness
      (bsvwAugmentedFSCodewords d direction pivot) := by
  rintro _w ⟨p, hp, rfl⟩ R
  unfold LinearCodewordTester.accepts
  have hview :
      (bsvwAugmentedTester d direction pivot hdir).view
          (bsvwAugmentedFSWordFin d direction pivot p) R =
        twoSymbolView
          (bsvwAugmentedFSWordFin d direction pivot p
            ((bsvwAugmentedTester d direction pivot hdir).query R 0))
          (bsvwAugmentedFSWordFin d direction pivot p
            ((bsvwAugmentedTester d direction pivot hdir).query R 1)) := by
    funext i
    unfold LinearCodewordTester.view twoSymbolView
    let j : Fin 2 := (finProdFinEquiv.symm i).1
    change bsvwAugmentedFSWordFin d direction pivot p
        ((bsvwAugmentedTester d direction pivot hdir).query R j)
          (finProdFinEquiv.symm i).2 =
      ![
        bsvwAugmentedFSWordFin d direction pivot p
          ((bsvwAugmentedTester d direction pivot hdir).query R 0),
        bsvwAugmentedFSWordFin d direction pivot p
          ((bsvwAugmentedTester d direction pivot hdir).query R 1)]
        j (finProdFinEquiv.symm i).2
    by_cases hj : j = 0
    · rw [hj]
      rfl
    · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [hj1]
      rfl
  rw [hview]
  by_cases hbranch : R.1
  · simp only [bsvwAugmentedTester, hbranch, ite_true]
    apply (intersectingCondition_sat_twoSymbolView_iff
      (CanonicalLineLineRand.raw direction pivot hdir R.2) _ _).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      CanonicalLineLineRand.raw]
    rw [show symEval
          (bsvwAugmentedFSWordFin d direction pivot p
            (bsvwAugmentedIdx F Y n pivot
              (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2))))
          (CanonicalLineLineRand.param₁ direction pivot hdir R.2) =
        MvPolynomial.eval R.2.point p by
      simpa [bsvwAugmentedFSWordFin, bsvwAugmentedFSWord, bsvwAugmentedIdx,
        CanonicalLineLineRand.line₁, CanonicalLineLineRand.param₁] using
        canonicalFSReadback_eq_eval direction pivot hdir p hp R.2.point R.2.direction₁]
    rw [show symEval
          (bsvwAugmentedFSWordFin d direction pivot p
            (bsvwAugmentedIdx F Y n pivot
              (Sum.inl (CanonicalLineLineRand.line₂ direction pivot hdir R.2))))
          (CanonicalLineLineRand.param₂ direction pivot hdir R.2) =
        MvPolynomial.eval R.2.point p by
      simpa [bsvwAugmentedFSWordFin, bsvwAugmentedFSWord, bsvwAugmentedIdx,
        CanonicalLineLineRand.line₂, CanonicalLineLineRand.param₂] using
        canonicalFSReadback_eq_eval direction pivot hdir p hp R.2.point R.2.direction₂]
  · have hfalse : R.1 = false := by
      cases hbool : R.1
      · rfl
      · simp [hbool] at hbranch
    cases henc : coordinateSectionEncode R.2.point with
    | none =>
        simp [bsvwAugmentedTester, hfalse, henc, acceptAllLinearConditions,
          LinearConditions.Sat]
    | some du =>
        rcases du with ⟨dir, u⟩
        have hx : R.2.point ≠ 0 := by
          intro hx
          rw [hx, coordinateSectionEncode_zero] at henc
          contradiction
        simp only [bsvwAugmentedTester, hfalse, ite_false, henc]
        apply (intersectingCondition_sat_twoSymbolView_iff
          (bsvwOriginConditionRaw direction pivot hdir R.2) _ _).2
        simp only [Bool.false_eq_true, ite_false, Matrix.cons_val_zero,
          Matrix.cons_val_one, bsvwOriginConditionRaw, bsvwOriginParam, henc,
          bsvwOriginQueryCarrier]
        rw [show symEval
              (bsvwAugmentedFSWordFin d direction pivot p
                (bsvwAugmentedIdx F Y n pivot
                  (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2))))
              (CanonicalLineLineRand.param₁ direction pivot hdir R.2) =
            MvPolynomial.eval R.2.point p by
          simpa [bsvwAugmentedFSWordFin, bsvwAugmentedFSWord, bsvwAugmentedIdx,
            CanonicalLineLineRand.line₁, CanonicalLineLineRand.param₁] using
            canonicalFSReadback_eq_eval direction pivot hdir p hp R.2.point R.2.direction₁]
        rw [show symEval
              (bsvwAugmentedFSWordFin d direction pivot p
                (bsvwAugmentedIdx F Y n pivot (Sum.inr dir))) (u : F) =
            MvPolynomial.eval R.2.point p by
          simpa [projectiveOriginRead, henc, bsvwAugmentedFSWordFin,
            bsvwAugmentedFSWord, bsvwAugmentedIdx] using
            projectiveOriginFSReadback_eq_eval (d := d) p hp hx]

/-- On the pseudoline test, the tester accepts if and only if the two received line symbols
agree at the common point. -/
theorem bsvwAugmentedTester_accepts_line_iff
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (R : CanonicalLineLineRand F Y n) :
    (bsvwAugmentedTester d direction pivot hdir).accepts w (true, R) ↔
      canonicalLineRead d direction pivot hdir (bsvwAugmentedLinePart pivot w)
          R.point R.direction₁ =
        canonicalLineRead d direction pivot hdir (bsvwAugmentedLinePart pivot w)
          R.point R.direction₂ := by
  unfold LinearCodewordTester.accepts
  have hview :
      (bsvwAugmentedTester d direction pivot hdir).view w (true, R) =
        twoSymbolView
          (w ((bsvwAugmentedTester d direction pivot hdir).query (true, R) 0))
          (w ((bsvwAugmentedTester d direction pivot hdir).query (true, R) 1)) := by
    funext i
    unfold LinearCodewordTester.view twoSymbolView
    let j : Fin 2 := (finProdFinEquiv.symm i).1
    change w ((bsvwAugmentedTester d direction pivot hdir).query (true, R) j)
        (finProdFinEquiv.symm i).2 =
      ![
        w ((bsvwAugmentedTester d direction pivot hdir).query (true, R) 0),
        w ((bsvwAugmentedTester d direction pivot hdir).query (true, R) 1)]
        j (finProdFinEquiv.symm i).2
    by_cases hj : j = 0
    · rw [hj]
      rfl
    · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [hj1]
      rfl
  rw [hview]
  simp only [bsvwAugmentedTester, eq_self, ite_true]
  rw [intersectingCondition_sat_twoSymbolView_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    CanonicalLineLineRand.raw]
  rfl

/-- On the origin test, the tester accepts at the point zero; at a nonzero point it accepts if
and only if the pseudoline read and the origin-line read at that point agree. -/
theorem bsvwAugmentedTester_accepts_origin_iff
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (R : CanonicalLineLineRand F Y n) :
    (bsvwAugmentedTester d direction pivot hdir).accepts w (false, R) ↔
      R.point = 0 ∨
        canonicalLineRead d direction pivot hdir (bsvwAugmentedLinePart pivot w)
            R.point R.direction₁ =
          projectiveOriginRead (bsvwAugmentedOriginPart pivot w) R.point := by
  unfold LinearCodewordTester.accepts
  have hview :
      (bsvwAugmentedTester d direction pivot hdir).view w (false, R) =
        twoSymbolView
          (w ((bsvwAugmentedTester d direction pivot hdir).query (false, R) 0))
          (w ((bsvwAugmentedTester d direction pivot hdir).query (false, R) 1)) := by
    funext i
    unfold LinearCodewordTester.view twoSymbolView
    let j : Fin 2 := (finProdFinEquiv.symm i).1
    change w ((bsvwAugmentedTester d direction pivot hdir).query (false, R) j)
        (finProdFinEquiv.symm i).2 =
      ![
        w ((bsvwAugmentedTester d direction pivot hdir).query (false, R) 0),
        w ((bsvwAugmentedTester d direction pivot hdir).query (false, R) 1)]
        j (finProdFinEquiv.symm i).2
    by_cases hj : j = 0
    · rw [hj]
      rfl
    · have hj1 : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [hj1]
      rfl
  rw [hview]
  cases henc : coordinateSectionEncode R.point with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) R.point
      rw [henc] at hdecode
      have hx : R.point = 0 := by simpa using hdecode.symm
      simp [bsvwAugmentedTester, henc, hx, acceptAllLinearConditions,
        LinearConditions.Sat]
  | some du =>
      rcases du with ⟨dir, u⟩
      have hx : R.point ≠ 0 := by
        intro hx
        rw [hx, coordinateSectionEncode_zero] at henc
        contradiction
      simp only [bsvwAugmentedTester, Bool.false_eq_true, ite_false, henc]
      rw [intersectingCondition_sat_twoSymbolView_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        bsvwOriginConditionRaw, bsvwOriginParam, henc, bsvwOriginQueryCarrier]
      simp [hx, canonicalLineRead, bsvwAugmentedLinePart,
        bsvwAugmentedOriginPart, projectiveOriginRead, henc,
        CanonicalLineLineRand.line₁, CanonicalLineLineRand.param₁]

/-- The rejection probability on the pseudoline test equals the canonical line-collision
loss. -/
theorem bsvwAugmentedTester_lineBranchRejection_eq
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :
    Probability.eventProb (fun R : CanonicalLineLineRand F Y n =>
      ¬(bsvwAugmentedTester d direction pivot hdir).accepts w (true, R)) =
      canonicalLinePairLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [show Probability.avg (fun xy : (Fin (n + 1) → F) × Y =>
        Probability.eventProb (fun z : Y =>
          ¬(bsvwAugmentedTester d direction pivot hdir).accepts
            w (true, (xy, z)))) =
      Probability.avg (fun x : Fin (n + 1) → F =>
        Probability.avg (fun y : Y =>
          Probability.eventProb (fun z : Y =>
            ¬(bsvwAugmentedTester d direction pivot hdir).accepts
              w (true, ((x, y), z))))) by
    exact Probability.avg_prod_eq_avg_avg
      (α := (Fin (n + 1) → F)) (β := Y)
      (fun x y => Probability.eventProb (fun z : Y =>
        ¬(bsvwAugmentedTester d direction pivot hdir).accepts
          w (true, ((x, y), z))))]
  rw [Probability.avg_avg_comm
    (α := (Fin (n + 1) → F)) (β := Y)
    (fun x y => Probability.eventProb (fun z : Y =>
      ¬(bsvwAugmentedTester d direction pivot hdir).accepts
        w (true, ((x, y), z))))]
  unfold Probability.eventProb canonicalLinePairLoss
  apply congrArg Probability.avg
  funext y
  apply congrArg Probability.avg
  funext x
  apply congrArg Probability.avg
  funext z
  have haccept :=
    bsvwAugmentedTester_accepts_line_iff d direction pivot hdir w ((x, y), z)
  by_cases h :
      canonicalLineRead d direction pivot hdir (bsvwAugmentedLinePart pivot w) x y =
        canonicalLineRead d direction pivot hdir (bsvwAugmentedLinePart pivot w) x z
  · have ha := haccept.mpr h
    simp [ha, h]
  · have hr : ¬(bsvwAugmentedTester d direction pivot hdir).accepts
        w (true, ((x, y), z)) := fun ha => h (haccept.mp ha)
    simp [hr, h]

/-- The rejection probability on the origin test equals the observed pseudoline–origin loss
`canonicalOriginObservedLoss` (the second pseudorandom direction is unused and averages out). -/
theorem bsvwAugmentedTester_originBranchRejection_eq
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :
    Probability.eventProb (fun R : CanonicalLineLineRand F Y n =>
      ¬(bsvwAugmentedTester d direction pivot hdir).accepts w (false, R)) =
      canonicalOriginObservedLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [show Probability.avg (fun xy : (Fin (n + 1) → F) × Y =>
        Probability.eventProb (fun z : Y =>
          ¬(bsvwAugmentedTester d direction pivot hdir).accepts
            w (false, (xy, z)))) =
      Probability.avg (fun x : Fin (n + 1) → F =>
        Probability.avg (fun y : Y =>
          Probability.eventProb (fun z : Y =>
            ¬(bsvwAugmentedTester d direction pivot hdir).accepts
              w (false, ((x, y), z))))) by
    exact Probability.avg_prod_eq_avg_avg
      (α := (Fin (n + 1) → F)) (β := Y)
      (fun x y => Probability.eventProb (fun z : Y =>
        ¬(bsvwAugmentedTester d direction pivot hdir).accepts
          w (false, ((x, y), z))))]
  unfold canonicalOriginObservedLoss
  apply congrArg Probability.avg
  funext x
  apply congrArg Probability.avg
  funext y
  have hevent :
      (fun z : Y => ¬(bsvwAugmentedTester d direction pivot hdir).accepts
          w (false, ((x, y), z))) =
        fun _z : Y =>
          ¬(x = 0 ∨
            canonicalLineRead d direction pivot hdir
                (bsvwAugmentedLinePart pivot w) x y =
              projectiveOriginRead (bsvwAugmentedOriginPart pivot w) x) := by
    funext z
    apply propext
    exact not_congr
      (bsvwAugmentedTester_accepts_origin_iff d direction pivot hdir
        w ((x, y), z))
  rw [hevent, Probability.eventProb_const]
  unfold Probability.propIndicator
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hread :
        canonicalLineRead d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) x y =
          projectiveOriginRead (bsvwAugmentedOriginPart pivot w) x
    · simp [hx, hread]
    · simp [hx, hread]

/-- The rejection probability of the tester is half the sum of the line-collision loss and the
observed origin-query loss. -/
theorem bsvwAugmentedTester_rejProb_eq_half_add
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1)) :
    (bsvwAugmentedTester d direction pivot hdir).rejProb w =
      (1 / 2 : ℝ) *
          canonicalLinePairLoss d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) +
        (1 / 2 : ℝ) *
          canonicalOriginObservedLoss d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w) := by
  unfold LinearCodewordTester.rejProb
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg
  rw [Fintype.sum_bool]
  norm_num [Fintype.card_bool]
  rw [bsvwAugmentedTester_lineBranchRejection_eq,
    bsvwAugmentedTester_originBranchRejection_eq]
  ring

/-- Theorem A.6 of BSVW03 applied to the augmented tester: if the rejection probability is at
most `δ/2` with `δ > 0`, then for some seed `y₀` the point table decoded along direction `y₀` is
within `2^40 · δ` of a polynomial `P` of total degree `≤ d`, and the point–line loss of `y₀` is
at most the line-collision loss `canonicalLinePairLoss`. -/
theorem exists_augmentedFSPointTable_close_of_rejProb_le
    {lambda delta : ℝ}
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((n + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
    (hdelta : 0 < delta)
    (hrej : (bsvwAugmentedTester d direction pivot hdir).rejProb w ≤ delta / 2) :
    ∃ y₀ : Y, ∃ P : MvPolynomial (Fin (n + 1)) F,
      P.totalDegree ≤ d ∧
      Probability.eventProb (fun x : Fin (n + 1) → F =>
        canonicalLinePointTable d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) y₀ x ≠
          MvPolynomial.eval x P) ≤ 2 ^ 40 * delta ∧
      canonicalAnchorPointLineLoss d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) y₀ ≤
        canonicalLinePairLoss d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) := by
  obtain ⟨y₀, hanchor, haug⟩ :=
    exists_anchorDirection_augRejectionProb_le d direction pivot hdir
      (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w)
  have hsum :
      canonicalLinePairLoss d direction pivot hdir (bsvwAugmentedLinePart pivot w) +
          canonicalOriginObservedLoss d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w) =
        2 * (bsvwAugmentedTester d direction pivot hdir).rejProb w := by
    rw [bsvwAugmentedTester_rejProb_eq_half_add]
    ring
  have haugDelta :
      PCP.BSVW03.augRejectionProb
          (canonicalLineSystem direction pivot hdir)
          (canonicalLinePointTable d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) y₀)
          (canonicalReceivedLinePolynomial d direction pivot hdir
            (bsvwAugmentedLinePart pivot w))
          (projectiveOriginPolynomial
            (canonicalLinePointTable d direction pivot hdir
              (bsvwAugmentedLinePart pivot w) y₀)
            (bsvwAugmentedOriginPart pivot w)) ≤ delta := by
    calc
      _ ≤ canonicalLinePairLoss d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) +
          canonicalOriginObservedLoss d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w) := haug
      _ = 2 * (bsvwAugmentedTester d direction pivot hdir).rejProb w := hsum
      _ ≤ delta := by linarith
  have hdirne : ∀ y : Y, direction y ≠ 0 := by
    intro y hy
    exact hdir y (by rw [hy]; rfl)
  obtain ⟨P, hPdeg, hPclose⟩ :=
    PCP.BSVW03.exists_augmentedLowDegreeAnalysis
      (d := d) (lambda := lambda) (δ := delta)
      (canonicalLineSystem direction pivot hdir)
      (canonicalLinePointTable d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) y₀)
      (canonicalReceivedLinePolynomial d direction pivot hdir
        (bsvwAugmentedLinePart pivot w))
      (projectiveOriginPolynomial
        (canonicalLinePointTable d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) y₀)
        (bsvwAugmentedOriginPart pivot w))
      (isCanonicalLineSystem_canonicalLineSystem direction pivot hdir)
      hdirne (Nat.le_add_left 1 n) hd
      (fun line => symPoly_natDegree_le ((bsvwAugmentedLinePart pivot w) line))
      (fun z => projectiveOriginPolynomial_natDegree_le
        (canonicalLinePointTable d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) y₀)
        (bsvwAugmentedOriginPart pivot w) z)
      (projectiveOriginPolynomial_isOriginRescaling
        (canonicalLinePointTable d direction pivot hdir
          (bsvwAugmentedLinePart pivot w) y₀)
        (bsvwAugmentedOriginPart pivot w))
      hmd hFbig hlambda hbias hlam hcardY hdelta haugDelta
  exact ⟨y₀, P, hPdeg, hPclose, hanchor⟩

/-- Decoding for the augmented tester: under the field-size and small-bias hypotheses, if the
rejection probability on `w` is at most `δ/2` with `δ > 0`, then some polynomial `P` of total
degree `≤ d` has augmented FS word within relative distance `2^44 · δ` of `w`. -/
theorem exists_augmentedFSWord_close_of_rejProb_le
    {lambda delta : ℝ}
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((n + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
    (hdelta : 0 < delta)
    (hrej : (bsvwAugmentedTester d direction pivot hdir).rejProb w ≤ delta / 2) :
    ∃ P : MvPolynomial (Fin (n + 1)) F,
      P.totalDegree ≤ d ∧
      PCP.RobustLTC.relativeDistance w
        (bsvwAugmentedFSWordFin d direction pivot P) ≤ 2 ^ 44 * delta := by
  obtain ⟨y₀, P, hP, hpoint, hanchor⟩ :=
    exists_augmentedFSPointTable_close_of_rejProb_le
      (d := d) (lambda := lambda) direction pivot hdir w hd hmd hFbig hlambda hbias
        hlam hcardY hdelta hrej
  refine ⟨P, hP, ?_⟩
  have hcategory := augmentedFiniteCategorywiseDistance_le
    (d := d) direction pivot hdir w y₀ P hP hd hanchor
  let pairLoss := canonicalLinePairLoss d direction pivot hdir
    (bsvwAugmentedLinePart pivot w)
  let originLoss := canonicalOriginObservedLoss d direction pivot hdir
    (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w)
  have hsum : pairLoss + originLoss =
      2 * (bsvwAugmentedTester d direction pivot hdir).rejProb w := by
    dsimp only [pairLoss, originLoss]
    rw [bsvwAugmentedTester_rejProb_eq_half_add]
    ring
  have hloss : pairLoss + originLoss ≤ delta := by
    rw [hsum]
    linarith
  have hpairNonneg : 0 ≤ pairLoss := by
    dsimp only [pairLoss]
    unfold canonicalLinePairLoss
    apply Probability.avg_nonneg
    intro y
    apply Probability.avg_nonneg
    intro x
    apply Probability.avg_nonneg
    intro z
    split <;> norm_num
  have horiginNonneg : 0 ≤ originLoss := by
    dsimp only [originLoss]
    unfold canonicalOriginObservedLoss
    apply Probability.avg_nonneg
    intro x
    apply Probability.avg_nonneg
    intro y
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hread :
        canonicalLineRead d direction pivot hdir
            (bsvwAugmentedLinePart pivot w) x y =
          projectiveOriginRead (bsvwAugmentedOriginPart pivot w) x
      · simp [hx, hread]
      · simp [hx, hread]
  have hbudget (distance pair origin point : ℝ)
      (hcategory : (1 / 4 : ℝ) * distance ≤ 2 * pair + origin + 2 * point)
      (hloss : pair + origin ≤ delta) (horigin : 0 ≤ origin)
      (hpoint : point ≤ 2 ^ 40 * delta) : distance ≤ 2 ^ 44 * delta := by
    norm_num at hpoint ⊢
    linarith
  exact hbudget _ _ _ _ hcategory hloss horiginNonneg hpoint

/-- Under the field-size and small-bias hypotheses, the augmented tester rejects every word with
probability at least `2^-45` times its relative distance to the augmented FS code. Words of
rejection probability `0` are handled by applying the decoder at a positive threshold, since it
needs `δ > 0`. -/
theorem bsvwAugmentedTester_rejectsFar
    {lambda : ℝ}
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((n + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) :
    (bsvwAugmentedTester d direction pivot hdir).RejectsFar
      (bsvwAugmentedFSCodewords d direction pivot) (1 / 2 ^ 45) 0 := by
  intro w
  simp only [sub_zero]
  let D := PCP.RobustLTC.distanceToCode
    (bsvwAugmentedFSCodewords d direction pivot) w
  let r := (bsvwAugmentedTester d direction pivot hdir).rejProb w
  have hDnonneg : 0 ≤ D := PCP.RobustLTC.distanceToCode_nonneg _ _
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    exact Probability.eventProb_nonneg _
  by_cases hrzero : r = 0
  · have hDzero : D = 0 := by
      apply le_antisymm
      · by_contra hnot
        have hDpos : 0 < D := lt_of_not_ge hnot
        let delta : ℝ := D / 2 ^ 45
        have hdelta : 0 < delta := by
          dsimp [delta]
          positivity
        obtain ⟨P, hP, hclose⟩ := exists_augmentedFSWord_close_of_rejProb_le
          (d := d) (lambda := lambda) direction pivot hdir w hd hmd hFbig
            hlambda hbias hlam hcardY hdelta (by
              dsimp [r] at hrzero
              rw [hrzero]
              positivity)
        have hmem : bsvwAugmentedFSWordFin d direction pivot P ∈
            bsvwAugmentedFSCodewords d direction pivot := ⟨P, hP, rfl⟩
        have hmin : D ≤ PCP.RobustLTC.relativeDistance w
            (bsvwAugmentedFSWordFin d direction pivot P) := by
          dsimp [D]
          exact PCP.RobustLTC.distanceToCode_le (r := w) hmem
        dsimp [delta] at hclose
        norm_num at hclose
        linarith
      · exact hDnonneg
    rw [show PCP.RobustLTC.distanceToCode
        (bsvwAugmentedFSCodewords d direction pivot) w = D by rfl]
    rw [show (bsvwAugmentedTester d direction pivot hdir).rejProb w = r by rfl]
    rw [hDzero, hrzero]
    norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hrnonneg (Ne.symm hrzero)
    let delta : ℝ := 2 * r
    have hdelta : 0 < delta := by
      dsimp [delta]
      positivity
    obtain ⟨P, hP, hclose⟩ := exists_augmentedFSWord_close_of_rejProb_le
      (d := d) (lambda := lambda) direction pivot hdir w hd hmd hFbig
        hlambda hbias hlam hcardY hdelta (by
          change r ≤ delta / 2
          dsimp [delta]
          linarith)
    have hmem : bsvwAugmentedFSWordFin d direction pivot P ∈
        bsvwAugmentedFSCodewords d direction pivot := ⟨P, hP, rfl⟩
    have hmin : D ≤ PCP.RobustLTC.relativeDistance w
        (bsvwAugmentedFSWordFin d direction pivot P) := by
      dsimp [D]
      exact PCP.RobustLTC.distanceToCode_le (r := w) hmem
    change (1 / 2 ^ 45 : ℝ) * D ≤ r
    calc
      (1 / 2 ^ 45 : ℝ) * D ≤ (1 / 2 ^ 45 : ℝ) * (2 ^ 44 * (2 * r)) :=
        mul_le_mul_of_nonneg_left (hmin.trans hclose) (by positivity)
      _ = r := by ring

end
end
end PCP.GoldreichSudan
