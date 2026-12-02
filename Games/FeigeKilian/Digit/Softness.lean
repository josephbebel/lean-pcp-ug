import Games.FeigeKilian.Digit.Counting
import Games.FeigeKilian.CleverOrientation

/-!
# Feige–Kilian: softness of the digitized orientation game

Section 5.3 of Feige–Kilian replaces each edge sent to a prover in the orientation game by its
`q`-ary digit word of length `ell`, and answers become lists of at most `k` digits per coordinate.
This file shows that the digitized game keeps the `Y`-softness of the orientation game
(`YSoftExtension`: for every set of at most `t` right questions there are fixed answers to them
that extend, on every set of at most `t` question pairs of the support, to a strategy winning on
those pairs), first in general
(`feigeKilian_digit_orientation_y_soft_of_orientation`) and then for regular graphs with the
edge-expansion property (`feigeKilian_digit_orientation_y_soft_of_expansion_range`).
-/

namespace Games.FeigeKilian

noncomputable section

section

open Classical

/-- The acceptance relation of the digitized orientation game on a pair `(x, y)` of vertices:
the answers `a, b` win on every dart from `x` to `y`. -/
def digitOrientationPairAccept
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (q ell h k : ℕ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (x y : V) (a b : DigitListAnswer q ell k) : Prop :=
  ∀ e : H.Dart, e.fst = x → e.snd = y →
    digitOrientationWins (h := h) codeLeft codeRight e a b

/--
The digitized orientation game inherits `YSoftExtension` from the orientation game, provided
`h ≤ ell`.

The proof keeps the orientation strategy given by the softness of the orientation game and turns
each endpoint orientation into digit lists. An accepted dart is charged to the endpoint at which
its orientation is outgoing; every digit of the dart is in that endpoint's list, so all `ell`
coordinates are listed and the threshold `h ≤ ell` is met.
-/
theorem feigeKilian_digit_orientation_y_soft_of_orientation
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q ell h k t : ℕ) (hhalf : h ≤ ell)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hysoft : YSoftExtension (orientationGameSupport H)
      (orientationPairAccept H k) t) :
    YSoftExtension (orientationGameSupport H)
      (digitOrientationPairAccept H q ell h k codeLeft codeRight) t := by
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
    rcases hwin' with ⟨hfeedLeft, hfeedRight, hcons⟩
    have hleftEq :
        σ'.1 p.1 =
          leftDigitAnswerOfFedOrientation (k := k) H codeLeft σ.1 p.1 hfeedLeft := by
      dsimp [σ']
      simp [leftDigitAnswerOfOrientation, hfeedLeft]
    have hrightEq :
        σ'.2 p.2 =
          rightDigitAnswerOfFedOrientation (k := k) H codeRight σ.2 p.2 hfeedRight := by
      dsimp [σ']
      simp [rightDigitAnswerOfOrientation, hfeedRight]
    by_cases hdir : (σ.1 p.1) p.2 = false
    · have hleftOut : e ∈ outgoingDartFinsetLeft H σ.1 p.1 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hefst, by simpa [hesnd] using hdir⟩⟩
      have hleftAll : ∀ i, codeLeft e i ∈ (σ'.1 p.1).1 i := by
        intro i
        rw [hleftEq]
        change codeLeft e i ∈
          (outgoingDartFinsetLeft H σ.1 p.1).image (fun e => codeLeft e i)
        exact Finset.mem_image.mpr ⟨e, hleftOut, rfl⟩
      have hgoodLeft : digitAnswerGoodAt (h := h) codeLeft e (σ'.1 p.1) := by
        unfold digitAnswerGoodAt
        have hfilter :
            (Finset.univ : Finset (Fin ell)).filter
                (fun i => codeLeft e i ∈ (σ'.1 p.1).1 i) = Finset.univ := by
          apply Finset.filter_eq_self.mpr
          intro i hi
          exact hleftAll i
        rw [hfilter]
        simpa using hhalf
      exact Or.inl hgoodLeft
    · have hrightDir : (σ.2 p.2) p.1 = false := by
        by_cases hright : (σ.2 p.2) p.1 = false
        · exact hright
        · have hleftTrue : (σ.1 p.1) p.2 = true :=
            Bool.eq_true_of_not_eq_false hdir
          have hrightTrue : (σ.2 p.2) p.1 = true :=
            Bool.eq_true_of_not_eq_false hright
          have hcontr : (true : Bool) = Bool.not true := by
            simp [hleftTrue, hrightTrue] at hcons
          simp at hcontr
      have hrightOut : e ∈ outgoingDartFinsetRight H σ.2 p.2 := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hesnd, by simpa [hefst] using hrightDir⟩⟩
      have hrightAll : ∀ i, codeRight e i ∈ (σ'.2 p.2).1 i := by
        intro i
        rw [hrightEq]
        change codeRight e i ∈
          (outgoingDartFinsetRight H σ.2 p.2).image (fun e => codeRight e i)
        exact Finset.mem_image.mpr ⟨e, hrightOut, rfl⟩
      have hgoodRight : digitAnswerGoodAt (h := h) codeRight e (σ'.2 p.2) := by
        unfold digitAnswerGoodAt
        have hfilter :
            (Finset.univ : Finset (Fin ell)).filter
                (fun i => codeRight e i ∈ (σ'.2 p.2).1 i) = Finset.univ := by
          apply Finset.filter_eq_self.mpr
          intro i hi
          exact hrightAll i
        rw [hfilter]
        simpa using hhalf
      exact Or.inr hgoodRight

/-- The digitized orientation game on a `d`-regular graph `H` is `Y`-soft with parameter `t` when
`0 < k`, `h ≤ ell`, `7t < 2m`, and every vertex set of size at most `m` satisfies
`edgeExpansionAtLeast H d k`. -/
theorem feigeKilian_digit_orientation_y_soft_of_expansion_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (q ell h k d m t : ℕ) (hhalf : h ≤ ell)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m →
      edgeExpansionAtLeast H d k Q)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    YSoftExtension (orientationGameSupport H)
      (digitOrientationPairAccept H q ell h k codeLeft codeRight) t := by
  apply feigeKilian_digit_orientation_y_soft_of_orientation
    H q ell h k t hhalf codeLeft codeRight
  exact feigeKilian_orientation_game_y_soft_of_expansion_range
    H d k m t hreg hk hsize hexpand

end

end

end Games.FeigeKilian
