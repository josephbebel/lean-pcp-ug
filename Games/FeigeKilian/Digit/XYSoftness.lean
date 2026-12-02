import Games.FeigeKilian.XYSoftness
import Games.FeigeKilian.Digit.Softness
import Games.FeigeKilian.Digit.StraightRepetition

/-!
# Feige–Kilian: `XY`-softness after digitization

The straight-repetition form of the digitized Section 5.3 game
(`digitOrientationStraightPairAccept`, which accepts a dart when each digit coordinate is listed
by at least one prover) inherits both asymmetric softness properties of the orientation game:
`XSoftExtension` (protected left answers) and `YSoftExtension` (protected right answers), hence
the paper's `XY`-softness. The paper's `XY`-softness claim uses both directions; the
clever-verifier theorem uses only the right one.
-/

namespace Games.FeigeKilian

noncomputable section

section

open Classical

/-- If the orientation game is `X`-soft with parameter `t`, so is its straight-repetition
digitized game. -/
theorem feigeKilian_digit_orientation_x_soft_of_orientation
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (q ell k t : ℕ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hxsoft : XSoftExtension (orientationGameSupport H)
      (orientationPairAccept H k) t) :
    XSoftExtension (orientationGameSupport H)
      (digitOrientationStraightPairAccept H q ell k codeLeft codeRight) t := by
  have hleft_answer_of_point_eq :
      ∀ (o₁ o₂ : V → V → Bool) (v : V), o₁ v = o₂ v →
        leftDigitAnswerOfOrientation (k := k) H codeLeft o₁ v =
          leftDigitAnswerOfOrientation (k := k) H codeLeft o₂ v := by
    intro o₁ o₂ v h
    by_cases hf : orientationFed H k v (o₂ v)
    · have hf1 : orientationFed H k v (o₁ v) := by simpa [h] using hf
      simp only [leftDigitAnswerOfOrientation, dite_eq_left, hf1, hf]
      have hout : outgoingDartFinsetLeft H o₁ v =
          outgoingDartFinsetLeft H o₂ v := by
        ext e
        simp [outgoingDartFinsetLeft, h]
      apply Subtype.ext
      funext i
      change
        (outgoingDartFinsetLeft H o₁ v).image (fun e => codeLeft e i) =
          (outgoingDartFinsetLeft H o₂ v).image (fun e => codeLeft e i)
      rw [hout]
    · have hf1 : ¬ orientationFed H k v (o₁ v) := by
        intro hbad
        apply hf
        simpa [h] using hbad
      simp [leftDigitAnswerOfOrientation, hf1, hf]
  intro C_X hCX
  obtain ⟨f, hf⟩ := hxsoft C_X hCX
  let f' : C_X → DigitListAnswer q ell k := fun x =>
    leftDigitAnswerOfOrientation (k := k) H codeLeft (fun _ => f x) x
  refine ⟨f', ?_⟩
  intro C hCsub hCcard
  obtain ⟨σ, hσfix, hσwin⟩ := hf C hCsub hCcard
  let σ' : (V → DigitListAnswer q ell k) × (V → DigitListAnswer q ell k) :=
    (fun x => leftDigitAnswerOfOrientation (k := k) H codeLeft σ.1 x,
      fun y => rightDigitAnswerOfOrientation (k := k) H codeRight σ.2 y)
  refine ⟨σ', ?_, ?_⟩
  · intro x
    dsimp [σ', f']
    exact hleft_answer_of_point_eq (σ.1) (fun _ => f x) x (hσfix x)
  · intro p hp e hefst hesnd
    have hwin' :
        orientationFed H k p.1 (σ.1 p.1) ∧
          orientationFed H k p.2 (σ.2 p.2) ∧
            (σ.1 p.1) p.2 = Bool.not ((σ.2 p.2) p.1) := by
      simpa [orientationPairAccept] using hσwin p hp
    have hleftEq :
        σ'.1 p.1 =
          leftDigitAnswerOfFedOrientation (k := k) H codeLeft σ.1 p.1
            hwin'.1 := by
      dsimp [σ']
      simp [leftDigitAnswerOfOrientation, hwin'.1]
    have hrightEq :
        σ'.2 p.2 =
          rightDigitAnswerOfFedOrientation (k := k) H codeRight σ.2 p.2
            hwin'.2.1 := by
      dsimp [σ']
      simp [rightDigitAnswerOfOrientation, hwin'.2.1]
    by_cases hdir : (σ.1 p.1) p.2 = false
    · have hleftOut :
          e ∈ outgoingDartFinsetLeft H σ.1 p.1 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hefst, by simpa [hesnd] using hdir⟩⟩
      have hleftAll : ∀ i, codeLeft e i ∈ (σ'.1 p.1).1 i := by
        intro i
        rw [hleftEq]
        change codeLeft e i ∈
          (outgoingDartFinsetLeft H σ.1 p.1).image (fun e => codeLeft e i)
        exact Finset.mem_image.mpr ⟨e, hleftOut, rfl⟩
      intro i
      exact Or.inl (hleftAll i)
    · have hrightDir : (σ.2 p.2) p.1 = false := by
        by_cases hright : (σ.2 p.2) p.1 = false
        · exact hright
        · have hleftTrue : (σ.1 p.1) p.2 = true :=
            Bool.eq_true_of_not_eq_false hdir
          have hrightTrue : (σ.2 p.2) p.1 = true :=
            Bool.eq_true_of_not_eq_false hright
          have hcontr : (true : Bool) = Bool.not true := by
            simpa [hleftTrue, hrightTrue] using hwin'.2.2
          simp at hcontr
      have hrightOut :
          e ∈ outgoingDartFinsetRight H σ.2 p.2 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hesnd, by simpa [hefst] using hrightDir⟩⟩
      have hrightAll : ∀ i, codeRight e i ∈ (σ'.2 p.2).1 i := by
        intro i
        rw [hrightEq]
        change codeRight e i ∈
          (outgoingDartFinsetRight H σ.2 p.2).image (fun e => codeRight e i)
        exact Finset.mem_image.mpr ⟨e, hrightOut, rfl⟩
      intro i
      exact Or.inr (hrightAll i)

/-- If the orientation game is `Y`-soft with parameter `t`, so is its straight-repetition
digitized game. -/
theorem feigeKilian_digit_orientation_y_soft_of_orientation_straight
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (q ell k t : ℕ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hysoft : YSoftExtension (orientationGameSupport H)
      (orientationPairAccept H k) t) :
    YSoftExtension (orientationGameSupport H)
      (digitOrientationStraightPairAccept H q ell k codeLeft codeRight) t := by
  have hright_answer_of_point_eq :
      ∀ (o₁ o₂ : V → V → Bool) (v : V), o₁ v = o₂ v →
        rightDigitAnswerOfOrientation (k := k) H codeRight o₁ v =
          rightDigitAnswerOfOrientation (k := k) H codeRight o₂ v := by
    intro o₁ o₂ v h
    by_cases hf : orientationFed H k v (o₂ v)
    · have hf1 : orientationFed H k v (o₁ v) := by simpa [h] using hf
      simp only [rightDigitAnswerOfOrientation, dite_eq_left, hf1, hf]
      have hout : outgoingDartFinsetRight H o₁ v =
          outgoingDartFinsetRight H o₂ v := by
        ext e
        simp [outgoingDartFinsetRight, h]
      apply Subtype.ext
      funext i
      change
        (outgoingDartFinsetRight H o₁ v).image (fun e => codeRight e i) =
          (outgoingDartFinsetRight H o₂ v).image (fun e => codeRight e i)
      rw [hout]
    · have hf1 : ¬ orientationFed H k v (o₁ v) := by
        intro hbad
        apply hf
        simpa [h] using hbad
      simp [rightDigitAnswerOfOrientation, hf1, hf]
  intro C_Y hCY
  obtain ⟨f, hf⟩ := hysoft C_Y hCY
  let f' : C_Y → DigitListAnswer q ell k := fun y =>
    rightDigitAnswerOfOrientation (k := k) H codeRight (fun _ => f y) y
  refine ⟨f', ?_⟩
  intro C hCsub hCcard
  obtain ⟨σ, hσfix, hσwin⟩ := hf C hCsub hCcard
  let σ' : (V → DigitListAnswer q ell k) × (V → DigitListAnswer q ell k) :=
    (fun x => leftDigitAnswerOfOrientation (k := k) H codeLeft σ.1 x,
      fun y => rightDigitAnswerOfOrientation (k := k) H codeRight σ.2 y)
  refine ⟨σ', ?_, ?_⟩
  · intro y
    dsimp [σ', f']
    exact hright_answer_of_point_eq (σ.2) (fun _ => f y) y (hσfix y)
  · intro p hp e hefst hesnd
    have hwin' :
        orientationFed H k p.1 (σ.1 p.1) ∧
          orientationFed H k p.2 (σ.2 p.2) ∧
            (σ.1 p.1) p.2 = Bool.not ((σ.2 p.2) p.1) := by
      simpa [orientationPairAccept] using hσwin p hp
    have hleftEq :
        σ'.1 p.1 =
          leftDigitAnswerOfFedOrientation (k := k) H codeLeft σ.1 p.1
            hwin'.1 := by
      dsimp [σ']
      simp [leftDigitAnswerOfOrientation, hwin'.1]
    have hrightEq :
        σ'.2 p.2 =
          rightDigitAnswerOfFedOrientation (k := k) H codeRight σ.2 p.2
            hwin'.2.1 := by
      dsimp [σ']
      simp [rightDigitAnswerOfOrientation, hwin'.2.1]
    by_cases hdir : (σ.1 p.1) p.2 = false
    · have hleftOut :
          e ∈ outgoingDartFinsetLeft H σ.1 p.1 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hefst, by simpa [hesnd] using hdir⟩⟩
      have hleftAll : ∀ i, codeLeft e i ∈ (σ'.1 p.1).1 i := by
        intro i
        rw [hleftEq]
        change codeLeft e i ∈
          (outgoingDartFinsetLeft H σ.1 p.1).image (fun e => codeLeft e i)
        exact Finset.mem_image.mpr ⟨e, hleftOut, rfl⟩
      intro i
      exact Or.inl (hleftAll i)
    · have hrightDir : (σ.2 p.2) p.1 = false := by
        by_cases hright : (σ.2 p.2) p.1 = false
        · exact hright
        · have hleftTrue : (σ.1 p.1) p.2 = true :=
            Bool.eq_true_of_not_eq_false hdir
          have hrightTrue : (σ.2 p.2) p.1 = true :=
            Bool.eq_true_of_not_eq_false hright
          have hcontr : (true : Bool) = Bool.not true := by
            simpa [hleftTrue, hrightTrue] using hwin'.2.2
          simp at hcontr
      have hrightOut :
          e ∈ outgoingDartFinsetRight H σ.2 p.2 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hesnd, by simpa [hefst] using hrightDir⟩⟩
      have hrightAll : ∀ i, codeRight e i ∈ (σ'.2 p.2).1 i := by
        intro i
        rw [hrightEq]
        change codeRight e i ∈
          (outgoingDartFinsetRight H σ.2 p.2).image (fun e => codeRight e i)
        exact Finset.mem_image.mpr ⟨e, hrightOut, rfl⟩
      intro i
      exact Or.inr (hrightAll i)

/-- If the orientation game is `XY`-soft with parameter `t`, so is its straight-repetition
digitized game. -/
theorem feigeKilian_digit_orientation_xy_soft_of_orientation
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (q ell k t : ℕ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hxysoft : XYSoftExtension (orientationGameSupport H)
      (orientationPairAccept H k) t) :
    XYSoftExtension (orientationGameSupport H)
      (digitOrientationStraightPairAccept H q ell k codeLeft codeRight) t := by
  exact ⟨feigeKilian_digit_orientation_x_soft_of_orientation H q ell k t
      codeLeft codeRight hxysoft.1,
    feigeKilian_digit_orientation_y_soft_of_orientation_straight H q ell k t
      codeLeft codeRight hxysoft.2⟩

/-- The straight-repetition digitized orientation game on a `d`-regular graph is `XY`-soft with
parameter `t` when `0 < k`, `7t < 2m`, and every vertex set of size at most `m` satisfies
`edgeExpansionAtLeast H d k` (the expansion hypothesis of Lemma 15). -/
theorem feigeKilian_digit_orientation_xy_soft_of_expansion_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (q ell k d m t : ℕ)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H d k Q)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    XYSoftExtension (orientationGameSupport H)
      (digitOrientationStraightPairAccept H q ell k codeLeft codeRight) t := by
  apply feigeKilian_digit_orientation_xy_soft_of_orientation
    H q ell k t codeLeft codeRight
  exact feigeKilian_orientation_game_xy_soft_of_expansion_range
    H d k m t hreg hk hsize hexpand

end

end

end Games.FeigeKilian
