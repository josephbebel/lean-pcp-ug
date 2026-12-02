import PCP.Dinur.LongCode.Prop73
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Constant-distance Hadamard source encoding for Dinur §7

The fixed-alphabet §7 tester of `PCP.Dinur.LongCode.AssignmentTester` (for §7 of Dinur,
*The PCP theorem by gap amplification*) uses a one-hot source encoding, so a decoded edge
failure only gives an `X`-distance floor `1 / (2 * |S|)`.  That is enough for a fixed source
alphabet, but an assignment tester whose rejection probability is a constant independent of
the source alphabet needs a source code of constant relative distance.

This file proves the finite coding facts for the standard Hadamard
coordinate encoding.  A symbol `s : S` is encoded by the Boolean word
`q ↦ q s` over coordinates `q : S → Bool`.  Distinct codewords are exactly
`1/2` apart (`hadEnc_half_far`).  Decoding by nearest codeword gives the robustness fact
`hadPair_far_of_nearestPair_not_mem`:
if the nearest decoded pair is not in a relation `rel`, then the paired
word is at distance at least `1/8` from the encoding of every pair in `rel`.
This supplies the constant `δ = 1/8` for Proposition 7.3.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Hadamard coordinates for a source alphabet `S`: all Boolean tests on `S`. -/
abbrev HadCoord (S : Type*) := S → Bool

/-- Paired endpoint coordinates: one Hadamard block for the left endpoint and one
for the right endpoint. -/
abbrev HadPairCoord (S : Type*) := HadCoord S ⊕ HadCoord S

/-- Hamming relative distance on an arbitrary finite Boolean coordinate set. -/
noncomputable def boolDist {ι : Type*} [Fintype ι] (x y : ι → Bool) : ℝ :=
  ((Finset.univ.filter (fun i : ι => x i ≠ y i)).card : ℝ) /
    (Fintype.card ι : ℝ)

theorem boolDist_nonneg {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    0 ≤ boolDist x y := by
  unfold boolDist
  positivity

theorem boolDist_comm {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    boolDist x y = boolDist y x := by
  unfold boolDist
  have hcard :
      (Finset.univ.filter (fun i : ι => x i ≠ y i)).card =
        (Finset.univ.filter (fun i : ι => y i ≠ x i)).card := by
    apply congrArg Finset.card
    ext i
    simp [eq_comm]
  rw [hcard]

theorem boolDist_triangle {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y z : ι → Bool) :
    boolDist x z ≤ boolDist x y + boolDist y z := by
  classical
  unfold boolDist
  have hsub :
      Finset.univ.filter (fun i : ι => x i ≠ z i) ⊆
        (Finset.univ.filter (fun i : ι => x i ≠ y i)) ∪
          (Finset.univ.filter (fun i : ι => y i ≠ z i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxy : x i = y i
    · right
      intro hyz
      exact hi (hxy.trans hyz)
    · left
      exact hxy
  have hcard₀ := Finset.card_le_card hsub
  have hcard₁ :
      ((Finset.univ.filter (fun i : ι => x i ≠ y i)) ∪
          (Finset.univ.filter (fun i : ι => y i ≠ z i))).card ≤
        (Finset.univ.filter (fun i : ι => x i ≠ y i)).card +
          (Finset.univ.filter (fun i : ι => y i ≠ z i)).card :=
    Finset.card_union_le _ _
  have hcard :
      (Finset.univ.filter (fun i : ι => x i ≠ z i)).card ≤
        (Finset.univ.filter (fun i : ι => x i ≠ y i)).card +
          (Finset.univ.filter (fun i : ι => y i ≠ z i)).card :=
    le_trans hcard₀ hcard₁
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  calc
    ((Finset.univ.filter (fun i : ι => x i ≠ z i)).card : ℝ) /
        (Fintype.card ι : ℝ)
        ≤ (((Finset.univ.filter (fun i : ι => x i ≠ y i)).card +
            (Finset.univ.filter (fun i : ι => y i ≠ z i)).card : ℕ) : ℝ) /
            (Fintype.card ι : ℝ) := by
          gcongr
    _ = ((Finset.univ.filter (fun i : ι => x i ≠ y i)).card : ℝ) /
          (Fintype.card ι : ℝ) +
        ((Finset.univ.filter (fun i : ι => y i ≠ z i)).card : ℝ) /
          (Fintype.card ι : ℝ) := by
          rw [Nat.cast_add, add_div]

/-- Hadamard encoding of one source symbol. -/
def hadEnc (s : S) : HadCoord S → Bool :=
  fun q => q s

/-- Flip one coordinate of a Boolean test. -/
def hadFlipAt (x : S) (q : HadCoord S) : HadCoord S :=
  Function.update q x (!(q x))

omit [Fintype S] in
theorem hadFlipAt_self (x : S) (q : HadCoord S) : hadFlipAt x q x = !(q x) := by
  simp [hadFlipAt]

omit [Fintype S] in
theorem hadFlipAt_of_ne {x y : S} (hxy : y ≠ x) (q : HadCoord S) :
    hadFlipAt x q y = q y := by
  simp [hadFlipAt, Function.update_of_ne hxy]

/-- Flipping coordinate `x` bijects tests separating `x,y` with tests not
separating `x,y`. -/
noncomputable def sepFlipEquiv {x y : S} (hxy : x ≠ y) :
    {q : HadCoord S // q x ≠ q y} ≃ {q : HadCoord S // ¬ q x ≠ q y} where
  toFun q := by
    refine ⟨hadFlipAt x q.1, ?_⟩
    have hyx : y ≠ x := hxy.symm
    have hq : q.1 x ≠ q.1 y := q.2
    rw [hadFlipAt_self, hadFlipAt_of_ne hyx]
    cases hx : q.1 x <;> cases hy : q.1 y <;> simp [hx, hy] at hq ⊢
  invFun q := by
    refine ⟨hadFlipAt x q.1, ?_⟩
    have hyx : y ≠ x := hxy.symm
    have hq : ¬ q.1 x ≠ q.1 y := q.2
    rw [hadFlipAt_self, hadFlipAt_of_ne hyx]
    cases hx : q.1 x <;> cases hy : q.1 y <;> simp [hx, hy] at hq ⊢
  left_inv q := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [hadFlipAt]
    · simp [hadFlipAt, Function.update_of_ne hzx]
  right_inv q := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [hadFlipAt]
    · simp [hadFlipAt, Function.update_of_ne hzx]

theorem card_sep_eq_card_nonsep {x y : S} (hxy : x ≠ y) :
    Fintype.card {q : HadCoord S // q x ≠ q y} =
      Fintype.card {q : HadCoord S // ¬ q x ≠ q y} :=
  Fintype.card_congr (sepFlipEquiv hxy)

theorem two_mul_card_sep {x y : S} (hxy : x ≠ y) :
    2 * (Finset.univ.filter (fun q : HadCoord S => q x ≠ q y)).card =
      Fintype.card (HadCoord S) := by
  classical
  have hsep :
      Fintype.card {q : HadCoord S // q x ≠ q y} =
        (Finset.univ.filter (fun q : HadCoord S => q x ≠ q y)).card :=
    Fintype.card_of_subtype _ (by intro q; simp)
  have hnonsep :
      Fintype.card {q : HadCoord S // ¬ q x ≠ q y} =
        (Finset.univ.filter (fun q : HadCoord S => ¬ q x ≠ q y)).card :=
    Fintype.card_of_subtype _ (by intro q; simp)
  have hcards :
      (Finset.univ.filter (fun q : HadCoord S => q x ≠ q y)).card =
        (Finset.univ.filter (fun q : HadCoord S => ¬ q x ≠ q y)).card := by
    rw [← hsep, ← hnonsep, card_sep_eq_card_nonsep hxy]
  have hpart :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (HadCoord S))) (p := fun q => q x ≠ q y)
  rw [← hcards] at hpart
  change 2 * (Finset.univ.filter (fun q : HadCoord S => q x ≠ q y)).card =
    (Finset.univ : Finset (HadCoord S)).card
  simpa [two_mul] using hpart

/-- Distinct Hadamard codewords are at relative distance exactly `1/2`. -/
theorem hadEnc_half_far {x y : S} (hxy : x ≠ y) :
    boolDist (hadEnc x) (hadEnc y) = 1 / 2 := by
  classical
  unfold boolDist hadEnc
  have htwo := two_mul_card_sep (S := S) hxy
  have hden : (0 : ℝ) < (Fintype.card (HadCoord S) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have htwoR :
      (2 : ℝ) *
          ((Finset.univ.filter (fun q : HadCoord S => q x ≠ q y)).card : ℝ) =
        (Fintype.card (HadCoord S) : ℝ) := by
    exact_mod_cast htwo
  field_simp [hden.ne']
  linarith

/-- Nearest-Hadamard decoder for one source block. -/
noncomputable def nearestHad [Nonempty S] (σ : HadCoord S → Bool) : S :=
  (Finset.exists_min_image Finset.univ (fun s => boolDist σ (hadEnc s))
    Finset.univ_nonempty).choose

theorem nearestHad_min [Nonempty S] (σ : HadCoord S → Bool) (s : S) :
    boolDist σ (hadEnc (nearestHad σ)) ≤ boolDist σ (hadEnc s) :=
  (Finset.exists_min_image Finset.univ (fun s => boolDist σ (hadEnc s))
    Finset.univ_nonempty).choose_spec.2 s (Finset.mem_univ s)

/-- If `s` is not the nearest Hadamard codeword to `σ`, then `σ` is at least
`1/4`-far from `s`. -/
theorem nearestHad_quarter_far_of_ne [Nonempty S] (σ : HadCoord S → Bool) {s : S}
    (hne : nearestHad σ ≠ s) :
    1 / 4 ≤ boolDist σ (hadEnc s) := by
  by_contra hlt
  push Not at hlt
  have hmin := nearestHad_min σ s
  have hnear : boolDist σ (hadEnc (nearestHad σ)) < 1 / 4 :=
    lt_of_le_of_lt hmin hlt
  have htri := boolDist_triangle (hadEnc (nearestHad σ)) σ (hadEnc s)
  rw [boolDist_comm (hadEnc (nearestHad σ)) σ, hadEnc_half_far hne] at htri
  nlinarith

/-- Paired Hadamard encoding of a source edge assignment. -/
def hadPairEnc (p : S × S) : HadPairCoord S → Bool
  | Sum.inl q => hadEnc p.1 q
  | Sum.inr q => hadEnc p.2 q

/-- Left block of a paired Hadamard proof. -/
def hadLeftBits (σ : HadPairCoord S → Bool) : HadCoord S → Bool :=
  fun q => σ (Sum.inl q)

/-- Right block of a paired Hadamard proof. -/
def hadRightBits (σ : HadPairCoord S → Bool) : HadCoord S → Bool :=
  fun q => σ (Sum.inr q)

/-- Decode a paired Hadamard proof by nearest codeword in each block. -/
noncomputable def nearestHadPair [Nonempty S] (σ : HadPairCoord S → Bool) : S × S :=
  (nearestHad (hadLeftBits σ), nearestHad (hadRightBits σ))

theorem pairDist_ge_half_left (σ : HadPairCoord S → Bool) (p : S × S) :
    (1 / 2 : ℝ) * boolDist (hadLeftBits σ) (hadEnc p.1) ≤
      boolDist σ (hadPairEnc p) := by
  classical
  unfold boolDist hadLeftBits hadPairEnc
  let leftBad : Finset (HadCoord S) :=
    Finset.univ.filter (fun q : HadCoord S => σ (Sum.inl q) ≠ hadEnc p.1 q)
  let pairBad : Finset (HadPairCoord S) :=
    Finset.univ.filter (fun c : HadPairCoord S => σ c ≠
      match c with
      | Sum.inl q => hadEnc p.1 q
      | Sum.inr q => hadEnc p.2 q)
  let inlFn : HadCoord S → HadPairCoord S := fun q => Sum.inl q
  have hmap : Set.MapsTo inlFn
      (leftBad : Set (HadCoord S)) (pairBad : Set (HadPairCoord S)) := by
    intro q hq
    simp [leftBad, pairBad] at hq ⊢
    exact hq
  have hinj : (leftBad : Set (HadCoord S)).InjOn inlFn := by
    intro a ha b hb h
    exact Sum.inl.inj h
  have hcard : leftBad.card ≤ pairBad.card :=
    Finset.card_le_card_of_injOn inlFn hmap hinj
  have hpairCard :
      Fintype.card (HadPairCoord S) = 2 * Fintype.card (HadCoord S) := by
    simp [HadPairCoord, Fintype.card_sum, two_mul]
  have hcoord_pos : (0 : ℝ) < (Fintype.card (HadCoord S) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hleft_eq :
      (Finset.univ.filter (fun q : HadCoord S => σ (Sum.inl q) ≠ hadEnc p.1 q)).card =
        leftBad.card := rfl
  have hpair_eq :
      (Finset.univ.filter (fun c : HadPairCoord S => σ c ≠
        match c with
        | Sum.inl q => hadEnc p.1 q
        | Sum.inr q => hadEnc p.2 q)).card = pairBad.card := rfl
  rw [hleft_eq, hpair_eq, hpairCard]
  calc
    (1 / 2 : ℝ) * ((leftBad.card : ℝ) / (Fintype.card (HadCoord S) : ℝ))
        = (leftBad.card : ℝ) / ((2 : ℝ) * Fintype.card (HadCoord S)) := by
          field_simp [hcoord_pos.ne']
    _ ≤ (pairBad.card : ℝ) / ((2 : ℝ) * Fintype.card (HadCoord S)) := by
          gcongr
    _ = (pairBad.card : ℝ) / ↑(2 * Fintype.card (HadCoord S)) := by
          norm_num

theorem pairDist_ge_half_right (σ : HadPairCoord S → Bool) (p : S × S) :
    (1 / 2 : ℝ) * boolDist (hadRightBits σ) (hadEnc p.2) ≤
      boolDist σ (hadPairEnc p) := by
  classical
  unfold boolDist hadRightBits hadPairEnc
  let rightBad : Finset (HadCoord S) :=
    Finset.univ.filter (fun q : HadCoord S => σ (Sum.inr q) ≠ hadEnc p.2 q)
  let pairBad : Finset (HadPairCoord S) :=
    Finset.univ.filter (fun c : HadPairCoord S => σ c ≠
      match c with
      | Sum.inl q => hadEnc p.1 q
      | Sum.inr q => hadEnc p.2 q)
  let inrFn : HadCoord S → HadPairCoord S := fun q => Sum.inr q
  have hmap : Set.MapsTo inrFn
      (rightBad : Set (HadCoord S)) (pairBad : Set (HadPairCoord S)) := by
    intro q hq
    simp [rightBad, pairBad] at hq ⊢
    exact hq
  have hinj : (rightBad : Set (HadCoord S)).InjOn inrFn := by
    intro a ha b hb h
    exact Sum.inr.inj h
  have hcard : rightBad.card ≤ pairBad.card :=
    Finset.card_le_card_of_injOn inrFn hmap hinj
  have hpairCard :
      Fintype.card (HadPairCoord S) = 2 * Fintype.card (HadCoord S) := by
    simp [HadPairCoord, Fintype.card_sum, two_mul]
  have hcoord_pos : (0 : ℝ) < (Fintype.card (HadCoord S) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hright_eq :
      (Finset.univ.filter (fun q : HadCoord S => σ (Sum.inr q) ≠ hadEnc p.2 q)).card =
        rightBad.card := rfl
  have hpair_eq :
      (Finset.univ.filter (fun c : HadPairCoord S => σ c ≠
        match c with
        | Sum.inl q => hadEnc p.1 q
        | Sum.inr q => hadEnc p.2 q)).card = pairBad.card := rfl
  rw [hright_eq, hpair_eq, hpairCard]
  calc
    (1 / 2 : ℝ) * ((rightBad.card : ℝ) / (Fintype.card (HadCoord S) : ℝ))
        = (rightBad.card : ℝ) / ((2 : ℝ) * Fintype.card (HadCoord S)) := by
          field_simp [hcoord_pos.ne']
    _ ≤ (pairBad.card : ℝ) / ((2 : ℝ) * Fintype.card (HadCoord S)) := by
          gcongr
    _ = (pairBad.card : ℝ) / ↑(2 * Fintype.card (HadCoord S)) := by
          norm_num

/-- Constant-distance robustization for a paired Hadamard source encoding: if
the nearest decoded pair is not accepted by `rel`, then the proof is `1/8`-far
from every satisfying pair in `rel`. -/
theorem hadPair_far_of_nearestPair_not_mem [Nonempty S] (rel : Finset (S × S))
    (σ : HadPairCoord S → Bool)
    (hfail : nearestHadPair σ ∉ rel) :
    ∀ p : S × S, p ∈ rel → 1 / 8 ≤ boolDist σ (hadPairEnc p) := by
  intro p hp
  have hp_ne : nearestHadPair σ ≠ p := by
    intro h
    exact hfail (h.symm ▸ hp)
  have hcases : nearestHad (hadLeftBits σ) ≠ p.1 ∨ nearestHad (hadRightBits σ) ≠ p.2 := by
    by_contra h
    push Not at h
    apply hp_ne
    ext <;> simp [nearestHadPair, h.1, h.2]
  rcases hcases with hleft | hright
  · have hblock := nearestHad_quarter_far_of_ne (hadLeftBits σ) hleft
    have hpair := pairDist_ge_half_left σ p
    nlinarith
  · have hblock := nearestHad_quarter_far_of_ne (hadRightBits σ) hright
    have hpair := pairDist_ge_half_right σ p
    nlinarith

end LongCode
end
end PCP.Dinur
