import Codes.ReedMuller.Distance
import PCP.BGHSV04.Claim85.CharacterSurvival
import Probability.Average.Basic
import Probability.Average.Fubini
import Probability.Average.Lemmas
import Probability.Events.Basic
import Probability.Events.Bounds
import Probability.Events.Card
import Probability.Events.Logic
import Probability.Events.Product
import PCP.GoldreichSudan.BSVW.AugmentedTester
import PCP.DHK.Filler.CoordinateRandom
import PCP.BGHSV04.Verifier.CarrierDistance

namespace PCP.GoldreichSudan

open PCP.MRLowDegree
open PCP.BGHSV04
open DHK.HadLintest

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

def scratchProjectiveOriginPolynomial
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) : Polynomial F :=
  match coordinateSectionEncode z with
  | none => Polynomial.C (f 0)
  | some du =>
      (symPoly (originWord du.1)).comp
        (Polynomial.C (du.2 : F) * Polynomial.X)

theorem scratchProjectiveOriginPolynomial_natDegree_le
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) :
    (scratchProjectiveOriginPolynomial f originWord z).natDegree ≤ d := by
  unfold scratchProjectiveOriginPolynomial
  split
  · simp
  · rename_i du hdu
    calc
      ((symPoly (originWord du.1)).comp
          (Polynomial.C (du.2 : F) * Polynomial.X)).natDegree ≤
          (symPoly (originWord du.1)).natDegree *
            (Polynomial.C (du.2 : F) * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (symPoly_natDegree_le (originWord du.1)) (by simp)
      _ = d := Nat.mul_one d

theorem scratchProjectiveOriginPolynomial_rescaling
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1)) :
    PCP.BSVW03.IsOriginRescaling
      (scratchProjectiveOriginPolynomial f originWord) := by
  intro c hc z hz t
  let cu : Fˣ := Units.mk0 c hc
  have hcz : c • z = (cu : F) • z := by
    simp [cu]
  rw [hcz]
  have hsmul := coordinateSectionEncode_smul (F := F) (m := m) cu z
  cases henc : coordinateSectionEncode z with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := m) z
      rw [henc] at hdecode
      exact False.elim (hz (by simpa using hdecode.symm))
  | some du =>
      rw [henc] at hsmul
      rcases du with ⟨dir, u⟩
      simp only at hsmul
      unfold scratchProjectiveOriginPolynomial
      rw [henc, hsmul]
      simp [Polynomial.eval_comp, cu, mul_assoc, mul_left_comm]

def scratchProjectiveOriginRead
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    (z : Fin m → F) : F :=
  match coordinateSectionEncode z with
  | none => 0
  | some du => symEval (originWord du.1) (du.2 : F)

theorem scratchProjectiveOriginPolynomial_eval_one_of_ne_zero
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1))
    {z : Fin m → F} (hz : z ≠ 0) :
    (scratchProjectiveOriginPolynomial f originWord z).eval 1 =
      scratchProjectiveOriginRead originWord z := by
  cases henc : coordinateSectionEncode z with
  | none =>
      have hdecode := coordinateSectionDecode_encode (F := F) (m := m) z
      rw [henc] at hdecode
      exact False.elim (hz (by simpa using hdecode.symm))
  | some du =>
      simp [scratchProjectiveOriginPolynomial, scratchProjectiveOriginRead, henc,
        Polynomial.eval_comp]

theorem scratchProjectiveOriginPolynomial_eval_one_zero
    (f : (Fin m → F) → F)
    (originWord : CoordinateDirection F m → Sym F (d + 1)) :
    (scratchProjectiveOriginPolynomial f originWord 0).eval 1 = f 0 := by
  simp [scratchProjectiveOriginPolynomial]

theorem scratch_half_eventProb_le_option_some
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

theorem scratch_projectiveOriginSymbolDistance_le_productReadDisagreement
    {n : ℕ}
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

theorem scratch_half_productReadDisagreement_le_nonzeroAmbient
    {n : ℕ}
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
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  have hoptionRaw := scratch_half_eventProb_le_option_some productEvent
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
        simp [optionEvent, coordinateSectionEquiv, henc, hx]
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

theorem scratch_projectiveOriginSymbolDistance_le_anchor_add_origin_add_point
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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
  have hroot := scratch_projectiveOriginSymbolDistance_le_productReadDisagreement
    (d := d) originWord P
  have hcarrier := scratch_half_productReadDisagreement_le_nonzeroAmbient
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

theorem scratch_one_fourth_le_lineRootFactor (hd : 5 * d ≤ Fintype.card F) :
    (1 / 4 : ℝ) ≤ 1 - (d : ℝ) / Fintype.card F := by
  have hcardPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hdReal : 5 * (d : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hd
  have hratio : (d : ℝ) / Fintype.card F ≤ 1 / 5 := by
    rw [div_le_iff₀ hcardPos]
    nlinarith
  linarith

theorem scratch_one_fourth_le_originRootFactor (hd : 5 * d ≤ Fintype.card F) :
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

theorem scratch_augmentedRawDistance_le_branchDistanceAdd
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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

theorem scratch_augmentedRawCategorywiseDistance_le
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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
  have hsplit := scratch_augmentedRawDistance_le_branchDistanceAdd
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
        mul_le_mul_of_nonneg_right (scratch_one_fourth_le_lineRootFactor hd) hlineNonneg
      _ ≤ _ := by simpa [lineWord, lineDistance, pointError] using hline
  have horiginQuarter : (1 / 4 : ℝ) * originDistance ≤
      canonicalAnchorPointLineLoss d direction pivot hdir lineWord y₀ +
        canonicalOriginObservedLoss d direction pivot hdir lineWord originWord +
        pointError := by
    calc
      (1 / 4 : ℝ) * originDistance ≤
          ((1 / 2 : ℝ) *
            (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F)) * originDistance :=
        mul_le_mul_of_nonneg_right (scratch_one_fourth_le_originRootFactor hd)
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

theorem scratch_augmentedFiniteCategorywiseDistance_le
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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
  have hraw := scratch_augmentedRawCategorywiseDistance_le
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

theorem scratch_exists_augmentedFSWord_close_of_rejProb_le
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ} {lambda delta : ℝ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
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
  change _ ≤ 2 * pairLoss + originLoss + _ at hcategory
  norm_num at hcategory hpoint ⊢
  linarith only [hcategory, hpoint, hloss, horiginNonneg, hdelta]

/-- Equality of complete augmented canonical-line words determines the underlying low-degree
polynomial.  The proof reads one intact canonical symbol at every ambient point and then uses
finite-field Reed--Muller uniqueness. -/
theorem scratch_bsvwAugmentedFSWordFin_injective
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hd : d < Fintype.card F)
    (hword : bsvwAugmentedFSWordFin d direction pivot P =
      bsvwAugmentedFSWordFin d direction pivot Q) :
    P = Q := by
  classical
  have hraw : bsvwAugmentedFSWord d direction pivot P =
      bsvwAugmentedFSWord d direction pivot Q := by
    funext q
    have hq := congrFun hword (bsvwAugmentedIdx F Y n pivot q)
    simpa [bsvwAugmentedFSWordFin] using hq
  have hline : canonicalFSWord d direction pivot P =
      canonicalFSWord d direction pivot Q := by
    funext line
    exact congrFun hraw (Sum.inl line)
  let y₀ : Y := Classical.choice inferInstance
  have heval (x : Fin (n + 1) → F) :
      MvPolynomial.eval x P = MvPolynomial.eval x Q := by
    have hPread := canonicalFSReadback_eq_eval
      (d := d) direction pivot hdir P hP x y₀
    have hQread := canonicalFSReadback_eq_eval
      (d := d) direction pivot hdir Q hQ x y₀
    rw [← hPread, ← hQread, hline]
  by_contra hne
  have hdistance := Codes.ReedMuller.distance_eventProb_le hne hP hQ
  have hall : Probability.eventProb (fun x : Fin (n + 1) → F =>
      MvPolynomial.eval x P = MvPolynomial.eval x Q) = 1 := by
    have hevent : (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P = MvPolynomial.eval x Q) = fun _ => True := by
      funext x
      exact propext ⟨fun _ => trivial, fun _ => heval x⟩
    rw [hevent, eventProb_true]
  rw [hall] at hdistance
  have hcardPos : (0 : ℝ) < Fintype.card F := by positivity
  have hdReal : (d : ℝ) < Fintype.card F := by exact_mod_cast hd
  have : (d : ℝ) / Fintype.card F < 1 := (div_lt_one hcardPos).2 hdReal
  linarith

/-- Point disagreement is no larger than disagreement of the intact canonical-line symbols.
The proof is the exact `(line,t) ≃ (point,direction)` chart reindex. -/
theorem scratch_evalDisagreement_le_canonicalFSWordDistance
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) F)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) ≤
      PCP.RobustLTC.relativeDistance
        (canonicalFSWord d direction pivot P)
        (canonicalFSWord d direction pivot Q) := by
  classical
  have hchart :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) =
        Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) := by
    refine Probability.eventProb_equiv
      (canonicalLineChartEquiv direction pivot hdir) _ _ ?_
    rintro ⟨line, t⟩
    rfl
  have hpointProduct :
      Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) =
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    unfold Probability.propIndicator Probability.eventProb
    apply congrArg Probability.avg
    funext x
    by_cases hx : MvPolynomial.eval x P ≠ MvPolynomial.eval x Q <;> simp [hx]
  have hmono :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) ≤
        Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) := by
    apply Probability.eventProb_mono
    intro lt hvalue hsymbol
    apply hvalue
    rw [← canonicalFSLine_eval]
    rw [← symEval_fsEncode hP, ← symEval_fsEncode hQ]
    exact congrArg (fun s => symEval (F := F) (d := d) s lt.2) hsymbol
  have hsymbolProduct :
      Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) =
        Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    unfold Probability.propIndicator Probability.eventProb
    apply congrArg Probability.avg
    funext line
    by_cases hline : canonicalFSWord d direction pivot P line ≠
        canonicalFSWord d direction pivot Q line <;> simp [hline]
  have hdistance :
      PCP.RobustLTC.relativeDistance
          (canonicalFSWord d direction pivot P)
          (canonicalFSWord d direction pivot Q) =
        Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  calc
    Probability.eventProb (fun x : Fin (n + 1) → F =>
        MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
        Probability.eventProb (fun xy : (Fin (n + 1) → F) × Y =>
          MvPolynomial.eval xy.1 P ≠ MvPolynomial.eval xy.1 Q) := hpointProduct.symm
    _ = Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) P ≠
            MvPolynomial.eval
              (canonicalLinePoint direction pivot lt.1 lt.2) Q) := hchart.symm
    _ ≤ Probability.eventProb (fun lt : canonicalLineCarrier (F := F) pivot × F =>
          canonicalFSWord d direction pivot P lt.1 ≠
            canonicalFSWord d direction pivot Q lt.1) := hmono
    _ = Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          canonicalFSWord d direction pivot P line ≠
            canonicalFSWord d direction pivot Q line) := hsymbolProduct
    _ = _ := hdistance.symm

/-- Declaring the extra `none` atom false can only dilute an event on a nonempty finite
probability space. -/
theorem scratch_eventProb_option_some_le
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

/-- Ambient evaluation disagreement is no larger than disagreement of the normalized
projective-origin FS symbols.  The zero vector is handled as its own atom: if the values at
zero differ then every origin symbol differs; otherwise the coordinate-section chart sends all
remaining disagreements to direction-and-unit disagreements. -/
theorem scratch_evalDisagreement_le_projectiveOriginFSWordDistance
    {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) F)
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
      have hraw := scratch_eventProb_option_some_le productEvent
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

/-- Each of the two augmented categories covers the ambient evaluation disagreements, so their
exact cardinal-weighted Sum-carrier distance does as well. -/
theorem scratch_evalDisagreement_le_bsvwAugmentedFSWordDistance
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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
      scratch_evalDisagreement_le_canonicalFSWordDistance
        (d := d) direction pivot hdir P Q hP hQ
  have horigin : pointDistance ≤ originDistance := by
    simpa [pointDistance, originDistance] using
      scratch_evalDisagreement_le_projectiveOriginFSWordDistance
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

/-- Finite-coordinate form of the augmented minimum-distance comparison consumed by the
eventual ALMSS code family. -/
theorem scratch_reedMullerDistance_le_bsvwAugmentedFSWordFin
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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
  have hraw := scratch_evalDisagreement_le_bsvwAugmentedFSWordDistance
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

theorem scratch_bsvwAugmentedFSWord_linear
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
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

noncomputable def scratch_bsvwAugmentedBlockCode
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    BlockCode F (d + 1) (Fintype.card (ExpLE (n + 1) d))
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) where
  encode c := bsvwAugmentedFSWordFin d direction pivot
    (msgPoly d fun e => c (Fintype.equivFin (ExpLE (n + 1) d) e))

theorem scratch_bsvwAugmentedBlockCode_isBlockLinearCode
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    BlockCode.IsBlockLinearCode
      (scratch_bsvwAugmentedBlockCode (d := d) direction pivot) := by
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
  rw [hc, msgPoly_linear, scratch_bsvwAugmentedFSWord_linear]

theorem scratch_bsvwAugmentedBlockCode_codewords_eq
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)) :
    (scratch_bsvwAugmentedBlockCode (d := d) direction pivot).codewords =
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

theorem scratch_bsvwAugmentedBlockCode_encode_injective
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (hd : d < Fintype.card F) :
    Function.Injective
      (scratch_bsvwAugmentedBlockCode (d := d) direction pivot).encode := by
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

/-- The threshold-form finite decoder yields a uniform exact soundness coefficient.  The
zero-rejection branch uses a positive distance-dependent threshold rather than applying the
decoder at the forbidden endpoint `delta = 0`. -/
theorem scratch_bsvwAugmentedTester_rejectsFar
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ} {lambda : ℝ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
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
    dsimp [delta] at hclose
    norm_num at hclose ⊢
    linarith only [hmin, hclose]

/-!
## Category averages for the BSVW03 outer tester

The paper-level source is the uniform average of a nonnegative function over the complete
`Sum (canonicalLineCarrier ...) (CoordinateDirection ...)` carrier.  The target is the
query average of the two exact BSVW tester slots.  We first split the source by the two
carrier categories, then use the canonical-line chart for the line category and the
coordinate-section equivalence for the origin category.  The line parameter, line direction,
origin direction, and nonzero scalar remain summed until the corresponding category average is
identified; only the exceptional zero point and other nonnegative summands are discarded.

The two irreversible paper steps represented below are the exact category decomposition and the
loss of at most the exceptional zero atom.  They are consumed by the eventual categorywise
correction argument; no pointwise marginal or contract is introduced here.
-/

theorem scratch_avg_sum_weighted
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : Sum A B → ℝ) :
    Probability.avg f =
      ((Fintype.card A : ℝ) / Fintype.card (Sum A B)) *
          Probability.avg (fun a : A => f (Sum.inl a)) +
        ((Fintype.card B : ℝ) / Fintype.card (Sum A B)) *
          Probability.avg (fun b : B => f (Sum.inr b)) := by
  classical
  unfold Probability.avg
  rw [Fintype.sum_sum_type, Fintype.card_sum]
  simp only [Nat.cast_add]
  field_simp

theorem scratch_avg_option_some_weighted
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : Option (A × B) → ℝ) (hf : ∀ o, 0 ≤ f o) :
    ((Fintype.card (A × B) : ℝ) / Fintype.card (Option (A × B))) *
        Probability.avg (fun ab : A × B => f (some ab)) ≤ Probability.avg f := by
  classical
  have hs : 0 ≤ ∑ x : A × B, f (some x) := by
    exact Finset.sum_nonneg (fun x _ => hf (some x))
  have hn : 0 ≤ f none := hf none
  have hc : 0 < (Fintype.card (A × B) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc' : 0 < (Fintype.card (Option (A × B)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp only [Probability.avg, Fintype.sum_option, Fintype.card_option]
  rw [Fintype.sum_prod_type]
  field_simp
  nlinarith

theorem scratch_half_avg_option_some
    {A : Type} [Fintype A] [Nonempty A] (f : Option A → ℝ)
    (hf : ∀ o, 0 ≤ f o) :
    (1 / 2 : ℝ) * Probability.avg (fun a : A => f (some a)) ≤ Probability.avg f := by
  classical
  simp only [Probability.avg, Fintype.sum_option, Fintype.card_option]
  have hs : 0 ≤ ∑ x : A, f (some x) := by
    exact Finset.sum_nonneg (fun x _ => hf (some x))
  have hn : 0 ≤ f none := hf none
  have hc : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc1 : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hprod : 0 ≤ ((Fintype.card A : ℝ) - 1) *
      (∑ x : A, f (some x)) := by
    positivity
  push_cast
  field_simp
  nlinarith

def scratch_bsvwAugmentedQuery
    {Y : Type} [Fintype Y] [Nonempty Y]
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : BSVWAugmentedRand F Y n) (t : Fin 2) :
    BSVWAugmentedCarrier F Y n pivot :=
  (bsvwAugmentedIdx F Y n pivot).symm
    ((bsvwAugmentedTester d direction pivot hdir).query R t)

theorem scratch_avg_bool_left_const
    {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    Probability.avg (fun ba : Bool × A => f ba.2) = Probability.avg f := by
  unfold Probability.avg
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fintype.card_bool]
  ring

theorem scratch_bsvwAugmentedQuery_slot0_line_avg
    {Y : Type} [Fintype Y] [Nonempty Y]
    (d : ℕ)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : BSVWAugmentedCarrier F Y n pivot → ℝ) :
    Probability.avg (fun R : BSVWAugmentedRand F Y n =>
      f (scratch_bsvwAugmentedQuery d direction pivot hdir R 0)) =
      Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        f (Sum.inl line)) := by
  classical
  letI : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  have hpoint (R : BSVWAugmentedRand F Y n) :
      scratch_bsvwAugmentedQuery d direction pivot hdir R 0 =
        Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2) := by
    simp only [scratch_bsvwAugmentedQuery, bsvwAugmentedTester]
    split <;> simp
  rw [show (fun R : BSVWAugmentedRand F Y n =>
      f (scratch_bsvwAugmentedQuery d direction pivot hdir R 0)) =
      (fun R => f (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2))) by
    funext R
    rw [hpoint]]
  have hb := scratch_avg_bool_left_const
    (f := fun R : CanonicalLineLineRand F Y n =>
      f (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R)))
  have hb' :
      Probability.avg (fun R : BSVWAugmentedRand F Y n =>
        f (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R.2))) =
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R))) := by
    simpa using hb
  rw [hb']
  have hdrop := Probability.avg_product_right_const
    (α := (Fin (n + 1) → F) × Y) (β := Y)
    (fun p : (Fin (n + 1) → F) × Y =>
      f (Sum.inl (canonicalLineThrough direction pivot hdir p.1 p.2)))
  have hdrop' :
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (Sum.inl (CanonicalLineLineRand.line₁ direction pivot hdir R))) =
      Probability.avg (fun p : (Fin (n + 1) → F) × Y =>
        f (Sum.inl (canonicalLineThrough direction pivot hdir p.1 p.2))) := by
    simpa [CanonicalLineLineRand.line₁, CanonicalLineLineRand.point,
      CanonicalLineLineRand.direction₁] using hdrop
  rw [hdrop']
  rw [← Probability.avg_equiv (canonicalLineChartEquiv direction pivot hdir)]
  have hfun :
      (fun a : canonicalLineCarrier (F := F) pivot × F =>
        f (Sum.inl (canonicalLineThrough direction pivot hdir
          (canonicalLineChartEquiv direction pivot hdir a).1
          (canonicalLineChartEquiv direction pivot hdir a).2))) =
      (fun a : canonicalLineCarrier (F := F) pivot × F =>
        f (Sum.inl a.1)) := by
    funext a
    change f (Sum.inl (canonicalLineThrough direction pivot hdir
      (canonicalLinePoint direction pivot a.1 a.2) a.1.1)) = f (Sum.inl a.1)
    exact congrArg (fun z => f (Sum.inl z))
      (congrArg Prod.fst
        ((canonicalLineChartEquiv direction pivot hdir).left_inv a))
  rw [hfun]
  exact Probability.avg_product_right_const (fun line : canonicalLineCarrier (F := F) pivot =>
    f (Sum.inl line))

def scratch_bsvwOriginQuery
    {Y : Type} [Fintype Y] [Nonempty Y]
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (p : (Fin (n + 1) → F) × Y) :
    BSVWAugmentedCarrier F Y n pivot :=
  match coordinateSectionEncode p.1 with
  | none => Sum.inl (canonicalLineThrough direction pivot hdir p.1 p.2)
  | some du => Sum.inr du.1

theorem scratch_bsvwAugmentedQuery_origin_eq_pair
    {Y : Type} [Fintype Y] [Nonempty Y] {n d : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (R : CanonicalLineLineRand F Y n) :
    scratch_bsvwAugmentedQuery d direction pivot hdir (false, R) 1 =
      scratch_bsvwOriginQuery direction pivot hdir
        (R.point, R.direction₁) := by
  simp [scratch_bsvwAugmentedQuery, bsvwAugmentedTester,
    scratch_bsvwOriginQuery, bsvwOriginQueryCarrier,
    CanonicalLineLineRand.line₁]
  rfl

theorem scratch_bsvwOriginQuery_avg_ge_half
    {Y : Type} [Fintype Y] [Nonempty Y] {n : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : BSVWAugmentedCarrier F Y n pivot → ℝ)
    (hf : ∀ q, 0 ≤ f q) :
    (1 / 2 : ℝ) *
        Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
          f (Sum.inr dir)) ≤
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (scratch_bsvwOriginQuery direction pivot hdir
          (R.point, R.direction₁))) := by
  classical
  letI : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let φ : Option (CoordinateDirection F (n + 1) × Fˣ) → ℝ := fun o =>
    match o with
    | none =>
        f (Sum.inl (canonicalLineThrough direction pivot hdir 0
          (Classical.choice (inferInstance : Nonempty Y))))
    | some du => f (Sum.inr du.1)
  have hφ : ∀ o, 0 ≤ φ o := by
    intro o
    cases o <;> exact hf _
  have hfixed : ∀ y : Y,
      (1 / 2 : ℝ) * Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
        f (Sum.inr dir)) ≤
        Probability.avg (fun x : Fin (n + 1) → F =>
          f (scratch_bsvwOriginQuery direction pivot hdir (x, y))) := by
    intro y
    let ψ : Option (CoordinateDirection F (n + 1) × Fˣ) → ℝ := fun o =>
      match o with
      | none =>
          f (Sum.inl (canonicalLineThrough direction pivot hdir 0 y))
      | some du => f (Sum.inr du.1)
    have hψ : ∀ o, 0 ≤ ψ o := by
      intro o
      cases o <;> exact hf _
    have hopt := scratch_half_avg_option_some ψ hψ
    have hreindex :
        Probability.avg (fun x : Fin (n + 1) → F =>
          f (scratch_bsvwOriginQuery direction pivot hdir (x, y))) =
          Probability.avg ψ := by
      rw [← Probability.avg_equiv (coordinateSectionEquiv (F := F) (m := n + 1))]
      apply congrArg Probability.avg
      funext x
      cases henc : coordinateSectionEncode x with
      | none =>
          have hdecode := coordinateSectionDecode_encode (F := F) (m := n + 1) x
          rw [henc] at hdecode
          have hx : x = 0 := by simpa using hdecode.symm
          simp [scratch_bsvwOriginQuery, ψ, coordinateSectionEquiv, henc, hx]
      | some du =>
          simp [scratch_bsvwOriginQuery, ψ, coordinateSectionEquiv, henc]
    have hunit := Probability.avg_product_right_const
      (α := CoordinateDirection F (n + 1)) (β := Fˣ)
      (fun dir : CoordinateDirection F (n + 1) => f (Sum.inr dir))
    have hunit' :
        Probability.avg (fun du : CoordinateDirection F (n + 1) × Fˣ => ψ (some du)) =
          Probability.avg (fun dir : CoordinateDirection F (n + 1) => f (Sum.inr dir)) := by
      simpa [ψ] using hunit
    rw [hunit'] at hopt
    rw [← hreindex] at hopt
    exact hopt
  have havg := Probability.avg_le_avg (f := fun _y : Y =>
      (1 / 2 : ℝ) * Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
        f (Sum.inr dir)))
    (g := fun y : Y => Probability.avg (fun x : Fin (n + 1) → F =>
      f (scratch_bsvwOriginQuery direction pivot hdir (x, y)))) (by
        intro y
        exact hfixed y)
  rw [Probability.avg_mul_left, Probability.avg_const] at havg
  have hprod := Probability.avg_product_right_const
    (α := (Fin (n + 1) → F) × Y) (β := Y)
    (fun p : (Fin (n + 1) → F) × Y =>
      f (scratch_bsvwOriginQuery direction pivot hdir p))
  have hprod' :
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (scratch_bsvwOriginQuery direction pivot hdir
          (R.point, R.direction₁))) =
        Probability.avg (fun p : (Fin (n + 1) → F) × Y =>
          f (scratch_bsvwOriginQuery direction pivot hdir p)) := by
    simpa [CanonicalLineLineRand.point, CanonicalLineLineRand.direction₁] using hprod
  rw [hprod']
  have hswap := Probability.avg_equiv (Equiv.prodComm (Fin (n + 1) → F) Y)
    (fun p : Y × (Fin (n + 1) → F) =>
      f (scratch_bsvwOriginQuery direction pivot hdir (p.2, p.1)))
  have hprod2 := Probability.avg_prod_eq_avg_avg
    (α := Y) (β := (Fin (n + 1) → F))
    (fun y : Y => fun x : Fin (n + 1) → F =>
      f (scratch_bsvwOriginQuery direction pivot hdir (x, y)))
  have hprod2' :
      Probability.avg (fun p : (Fin (n + 1) → F) × Y =>
        f (scratch_bsvwOriginQuery direction pivot hdir p)) =
      Probability.avg (fun y : Y => Probability.avg (fun x : Fin (n + 1) → F =>
        f (scratch_bsvwOriginQuery direction pivot hdir (x, y)))) := by
    simpa using hswap.trans hprod2
  rw [hprod2']
  simpa using havg

theorem scratch_avg_bool_branch_ge_half
    {A : Type} [Fintype A] [Nonempty A] (g h : A → ℝ)
    (hg : ∀ a, 0 ≤ g a) (hh : ∀ a, 0 ≤ h a) :
    (1 / 2 : ℝ) * Probability.avg h ≤
      Probability.avg (fun ba : Bool × A => if ba.1 then g ba.2 else h ba.2) := by
  classical
  simp only [Probability.avg, Fintype.sum_prod_type, Fintype.sum_bool]
  have hs : 0 ≤ ∑ a : A, g a := by
    exact Finset.sum_nonneg (fun a _ => hg a)
  have ht : 0 ≤ ∑ a : A, h a := by
    exact Finset.sum_nonneg (fun a _ => hh a)
  have hc : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc1 : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  simp [Fintype.card_bool]
  field_simp
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card A) ht]

theorem scratch_bsvwAugmentedQuery_category_coverage
    {Y : Type} [Fintype Y] [Nonempty Y] {n d : ℕ}
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : BSVWAugmentedCarrier F Y n pivot → ℝ)
    (hf : ∀ q, 0 ≤ f q) :
    Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        f (Sum.inl line)) +
        (1 / 4 : ℝ) *
          Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
            f (Sum.inr dir)) ≤
      Probability.avg (fun R : BSVWAugmentedRand F Y n =>
        f (scratch_bsvwAugmentedQuery d direction pivot hdir R 0) +
          f (scratch_bsvwAugmentedQuery d direction pivot hdir R 1)) := by
  classical
  letI : Nonempty (canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  have hline := scratch_bsvwAugmentedQuery_slot0_line_avg
    (d := d) direction pivot hdir f
  have horigin := scratch_bsvwOriginQuery_avg_ge_half
    direction pivot hdir f hf
  have hfalse :
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (scratch_bsvwAugmentedQuery d direction pivot hdir (false, R) 1)) =
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (scratch_bsvwOriginQuery direction pivot hdir
          (R.point, R.direction₁))) := by
    apply congrArg Probability.avg
    funext R
    rw [scratch_bsvwAugmentedQuery_origin_eq_pair]
  have hbranch := scratch_avg_bool_branch_ge_half
    (g := fun R : CanonicalLineLineRand F Y n =>
      f (scratch_bsvwAugmentedQuery d direction pivot hdir (true, R) 1))
    (h := fun R : CanonicalLineLineRand F Y n =>
      f (scratch_bsvwAugmentedQuery d direction pivot hdir (false, R) 1))
    (by intro R; exact hf _) (by intro R; exact hf _)
  rw [hfalse] at hbranch
  have hq1 :
      (fun ba : Bool × CanonicalLineLineRand F Y n =>
        if ba.1 then
          f (scratch_bsvwAugmentedQuery d direction pivot hdir (true, ba.2) 1)
        else
          f (scratch_bsvwAugmentedQuery d direction pivot hdir (false, ba.2) 1)) =
      (fun R : BSVWAugmentedRand F Y n =>
        f (scratch_bsvwAugmentedQuery d direction pivot hdir R 1)) := by
    funext R
    rcases R with ⟨b, R⟩
    cases b <;> rfl
  rw [hq1] at hbranch
  have hhalf := mul_le_mul_of_nonneg_left horigin
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hbranch' := hhalf.trans hbranch
  have hadd := add_le_add hline.ge hbranch'
  rw [Probability.avg_add]
  have hcoef :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
          Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
            f (Sum.inr dir))) =
        (1 / 4 : ℝ) * Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
          f (Sum.inr dir)) := by
    ring
  rw [hcoef] at hadd
  exact hadd

end
end PCP.GoldreichSudan
