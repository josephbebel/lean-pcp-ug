import UniqueGames.InfluenceList.Replacement.LongCodeBorell
import UniqueGames.LongCode.NoisePairMass
import UniqueGames.InfluenceList.Replacement.Tensorization
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging
import UniqueGames.LongCodeMOO.Coordinates.ReplacementChain

/-!
# Tensorized Doob/Lindeberg replacement for the long-code cube

This file starts the all-coordinate reveal-chain implementation for the
regularized Borell replacement theorem.  The definitions here name the Doob
conditional expectations and one-coordinate fiber variances so later endpoint
theorems can state the tensorized replacement estimate without exposing large
inline `fun ... => ...` types.
-/

namespace UniqueGames.ConstantRegime
open Probability Gaussian

open scoped BigOperators

noncomputable section

/-- Keep the first `k` coordinates from `observed` and average the rest through
`hidden`. -/
def longCodePrefixRevealPoint
    {q R : ℕ} [NeZero q] (k : ℕ)
    (observed hidden : LongCodePoint q R) : LongCodePoint q R :=
  mooReplacePrefix k hidden observed

/-- Doob reveal of the first `k` coordinates of a long-code function. -/
def longCodeDoobReveal
    {q R : ℕ} [NeZero q] (k : ℕ)
    (F : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x : LongCodePoint q R =>
    Probability.avg (fun z : LongCodePoint q R =>
      F (longCodePrefixRevealPoint (q := q) (R := R) k x z))

@[simp] theorem longCodePrefixRevealPoint_zero
    {q R : ℕ} [NeZero q]
    (x z : LongCodePoint q R) :
    longCodePrefixRevealPoint (q := q) (R := R) 0 x z = z := by
  rfl

@[simp] theorem longCodePrefixRevealPoint_all
    {q R : ℕ} [NeZero q]
    (x z : LongCodePoint q R) :
    longCodePrefixRevealPoint (q := q) (R := R) R x z = x := by
  simp [longCodePrefixRevealPoint]

@[simp] theorem longCodeDoobReveal_zero
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) :
    longCodeDoobReveal (q := q) (R := R) 0 F =
      fun _x : LongCodePoint q R => Probability.avg F := by
  funext x
  simp [longCodeDoobReveal]

@[simp] theorem longCodeDoobReveal_all
    {q R : ℕ} [NeZero q] (F : LongCodeRealFunc q R) :
    longCodeDoobReveal (q := q) (R := R) R F = F := by
  funext x
  simp [longCodeDoobReveal]
  simpa using
    (avg_const (α := LongCodePoint q R) (c := F x))

/-- The one-coordinate Doob increment on the `k`-fiber. -/
def longCodeDoobFiberIncrement
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    LongCodeValue q → ℝ :=
  fun a : LongCodeValue q =>
    longCodeDoobReveal (q := q) (R := R) (k + 1) F
        (Function.update x ⟨k, hk⟩ a) -
      longCodeDoobReveal (q := q) (R := R) k F x

/-- Fiber variance of a one-coordinate Doob increment. -/
def longCodeDoobFiberVariance
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a ^ (2 : ℕ))

/-- The endpoint value for the active coordinate at the next reveal step. -/
def longCodeDoobFiberEndpoint
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    LongCodeValue q → ℝ :=
  fun a : LongCodeValue q =>
    longCodeDoobReveal (q := q) (R := R) (k + 1) F
      (Function.update x ⟨k, hk⟩ a)

/-- The base value before revealing coordinate `k`. -/
def longCodeDoobFiberBase
    {q R : ℕ} [NeZero q] (k : ℕ)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) : ℝ :=
  longCodeDoobReveal (q := q) (R := R) k F x

theorem longCodeDoobFiberBase_add_increment
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R)
    (a : LongCodeValue q) :
    longCodeDoobFiberBase (q := q) (R := R) k F x +
        longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a =
      longCodeDoobFiberEndpoint (q := q) (R := R) k hk F x a := by
  simp [longCodeDoobFiberBase, longCodeDoobFiberIncrement,
    longCodeDoobFiberEndpoint]

theorem avg_avg_comm
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) =
      Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
  calc
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b))
        =
      Probability.avg (fun p : α × β => f p.1 p.2) := by
        exact avg_avg_eq_avg_prod f
    _ =
      Probability.avg (fun p : β × α => f p.2 p.1) := by
        exact avg_equiv (Equiv.prodComm α β)
          (fun p : α × β => f p.1 p.2)
          (fun p : β × α => f p.2 p.1)
          (fun p => rfl)
    _ =
      Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
        exact (avg_avg_eq_avg_prod (fun b : β => fun a : α => f a b)).symm

theorem longCodeAvg_sub
    {α : Type*} [Fintype α] (f g : α → ℝ) :
    Probability.avg (fun x : α => f x - g x) = Probability.avg f - Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_sub_distrib]
  ring

theorem longCodeAvg_le_of_pointwise
    {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ x : α, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _hx => hfg x)
    (Nat.cast_nonneg _)

theorem longCodeDoobReveal_mem_Icc
    {q R : ℕ} [NeZero q] (k : ℕ)
    (F : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (x : LongCodePoint q R) :
    longCodeDoobReveal (q := q) (R := R) k F x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Probability.avg_nonneg fun z : LongCodePoint q R =>
      (hF (longCodePrefixRevealPoint (q := q) (R := R) k x z)).1
  · have hle :
        Probability.avg (fun z : LongCodePoint q R =>
          F (longCodePrefixRevealPoint (q := q) (R := R) k x z))
          ≤
        Probability.avg (fun _z : LongCodePoint q R => (1 : ℝ)) :=
      longCodeAvg_le_of_pointwise fun z : LongCodePoint q R =>
        (hF (longCodePrefixRevealPoint (q := q) (R := R) k x z)).2
    have hone :
        Probability.avg (fun _z : LongCodePoint q R => (1 : ℝ)) = 1 := by
      simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))
    simpa [longCodeDoobReveal, hone] using hle

theorem longCodePrefixRevealPoint_succ_update
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (x z : LongCodePoint q R) (a : LongCodeValue q) :
    longCodePrefixRevealPoint (q := q) (R := R) (k + 1)
        (Function.update x ⟨k, hk⟩ a) z =
      longCodePrefixRevealPoint (q := q) (R := R) k x
        (Function.update z ⟨k, hk⟩ a) := by
  funext j
  by_cases hji : j = ⟨k, hk⟩
  · subst hji
    simp [longCodePrefixRevealPoint, mooReplacePrefix]
  · have hj_ne : j.1 ≠ k := by
      intro h
      apply hji
      ext
      exact h
    by_cases hjlt : j.1 < k
    · have hjlt_succ : j.1 < k + 1 := Nat.lt_succ_of_lt hjlt
      simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update,
        hji, hjlt, hjlt_succ]
    · have hkltj : k < j.1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjlt) hj_ne.symm
      have hnot_succ : ¬j.1 < k + 1 :=
        not_lt_of_ge (Nat.succ_le_of_lt hkltj)
      simp [longCodePrefixRevealPoint, mooReplacePrefix, Function.update,
        hji, hjlt, hnot_succ]

theorem longCodeDoobReveal_succ_avg_update_eq
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeDoobReveal (q := q) (R := R) (k + 1) F
        (Function.update x ⟨k, hk⟩ a))
      =
    longCodeDoobReveal (q := q) (R := R) k F x := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      longCodeDoobReveal (q := q) (R := R) (k + 1) F
        (Function.update x ⟨k, hk⟩ a))
        =
      Probability.avg (fun a : LongCodeValue q =>
        Probability.avg (fun z : LongCodePoint q R =>
          F (longCodePrefixRevealPoint (q := q) (R := R) k x
            (Function.update z ⟨k, hk⟩ a)))) := by
        apply avg_congr
        intro a
        change
          Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) (k + 1)
              (Function.update x ⟨k, hk⟩ a) z))
            =
          Probability.avg (fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x
              (Function.update z ⟨k, hk⟩ a)))
        apply avg_congr
        intro z
        rw [longCodePrefixRevealPoint_succ_update]
    _ =
      Probability.avg (fun z : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          F (longCodePrefixRevealPoint (q := q) (R := R) k x
            (Function.update z ⟨k, hk⟩ a)))) := by
        exact avg_avg_comm _
    _ =
      Probability.avg (fun z : LongCodePoint q R =>
        F (longCodePrefixRevealPoint (q := q) (R := R) k x z)) := by
        rw [avg_avg_update_eq_avg
          (q := q) (R := R) ⟨k, hk⟩
          (f := fun z : LongCodePoint q R =>
            F (longCodePrefixRevealPoint (q := q) (R := R) k x z))]
    _ =
      longCodeDoobReveal (q := q) (R := R) k F x := by
        rfl

theorem longCodeDoobFiberIncrement_mean_zero
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (longCodeDoobFiberIncrement (q := q) (R := R) k hk F x) = 0 := by
  change
    Probability.avg (fun a : LongCodeValue q =>
      longCodeDoobReveal (q := q) (R := R) (k + 1) F
          (Function.update x ⟨k, hk⟩ a) -
        longCodeDoobReveal (q := q) (R := R) k F x) = 0
  rw [longCodeAvg_sub]
  rw [longCodeDoobReveal_succ_avg_update_eq]
  have hconst :
      Probability.avg (fun _a : LongCodeValue q =>
        longCodeDoobReveal (q := q) (R := R) k F x)
        =
      longCodeDoobReveal (q := q) (R := R) k F x := by
    simpa using
      (avg_const (α := LongCodeValue q)
        (c := longCodeDoobReveal (q := q) (R := R) k F x))
  rw [hconst]
  ring

theorem longCodeDoobFiberEndpoint_mem_Icc
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeDoobFiberEndpoint (q := q) (R := R) k hk F x a ∈
      Set.Icc (0 : ℝ) 1 := by
  exact longCodeDoobReveal_mem_Icc
    (q := q) (R := R) (k + 1) F hF
    (Function.update x ⟨k, hk⟩ a)

def longCodePairCoordResample
    {q R : ℕ} [NeZero q] (i : Fin R)
    (xy : LongCodePoint q R × LongCodePoint q R)
    (ab : LongCodeValue q × LongCodeValue q) :
    LongCodePoint q R × LongCodePoint q R :=
  (Function.update xy.1 i ab.1, Function.update xy.2 i ab.2)

def longCodePairCoordResampleOld
    {q R : ℕ} [NeZero q] (i : Fin R)
    (xy : LongCodePoint q R × LongCodePoint q R) :
    LongCodeValue q × LongCodeValue q :=
  (xy.1 i, xy.2 i)

def longCodePairCoordResampleSwapEquiv
    {q R : ℕ} [NeZero q] (i : Fin R) :
    (LongCodePoint q R × LongCodePoint q R) ×
        (LongCodeValue q × LongCodeValue q) ≃
      (LongCodePoint q R × LongCodePoint q R) ×
        (LongCodeValue q × LongCodeValue q) where
  toFun p :=
    (longCodePairCoordResample (q := q) (R := R) i p.1 p.2,
      longCodePairCoordResampleOld (q := q) (R := R) i p.1)
  invFun p :=
    (longCodePairCoordResample (q := q) (R := R) i p.1 p.2,
      longCodePairCoordResampleOld (q := q) (R := R) i p.1)
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, ⟨a, b⟩⟩
    simp [longCodePairCoordResample, longCodePairCoordResampleOld]
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, ⟨a, b⟩⟩
    simp [longCodePairCoordResample, longCodePairCoordResampleOld]

theorem longCodeKernel_mul_coordKernel_update_swap
    {q R : ℕ} [NeZero q] (ρ : ℝ) (i : Fin R)
    (x y : LongCodePoint q R) (a b : LongCodeValue q) :
    longCodeKernel (q := q) (R := R) ρ x y *
        longCodeCoordKernel (q := q) ρ a b =
      longCodeKernel (q := q) (R := R) ρ
          (Function.update x i a) (Function.update y i b) *
        longCodeCoordKernel (q := q) ρ (x i) (y i) := by
  classical
  let K : LongCodeValue q → LongCodeValue q → ℝ :=
    longCodeCoordKernel (q := q) ρ
  have hi : i ∈ (Finset.univ : Finset (Fin R)) := by
    simp
  have hprod :
      longCodeKernel (q := q) (R := R) ρ x y =
        (∏ j ∈ (Finset.univ.erase i), K (x j) (y j)) * K (x i) (y i) := by
    unfold longCodeKernel
    rw [Finset.prod_eq_prod_sdiff_singleton_mul hi]
    simp [K, Finset.sdiff_singleton_eq_erase]
  have hprod_update :
      longCodeKernel (q := q) (R := R) ρ
          (Function.update x i a) (Function.update y i b) =
        (∏ j ∈ (Finset.univ.erase i), K (x j) (y j)) * K a b := by
    unfold longCodeKernel
    rw [Finset.prod_eq_prod_sdiff_singleton_mul hi]
    have hinactive :
        (∏ j ∈ (Finset.univ \ {i}),
            longCodeCoordKernel (q := q) ρ
              (Function.update x i a j) (Function.update y i b j)) =
          ∏ j ∈ (Finset.univ \ {i}),
            longCodeCoordKernel (q := q) ρ (x j) (y j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst h
        simp at hj
      simp [Function.update, hji]
    calc
      (∏ x_1 ∈ Finset.univ \ {i},
          longCodeCoordKernel (q := q) ρ
            (Function.update x i a x_1) (Function.update y i b x_1)) *
          longCodeCoordKernel (q := q) ρ
            (Function.update x i a i) (Function.update y i b i)
          =
        (∏ j ∈ Finset.univ \ {i},
          longCodeCoordKernel (q := q) ρ (x j) (y j)) *
          longCodeCoordKernel (q := q) ρ a b := by
        rw [hinactive]
        simp [Function.update]
      _ =
        (∏ j ∈ (Finset.univ.erase i), K (x j) (y j)) * K a b := by
        simp [K, Finset.sdiff_singleton_eq_erase]
  rw [hprod, hprod_update]
  ring

theorem longCodeNoisePairMass_weight_mul_coordPairMass_weight_swap
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (i : Fin R)
    (xy : LongCodePoint q R × LongCodePoint q R)
    (ab : LongCodeValue q × LongCodeValue q) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).weight xy *
        (longCodeCoordPairMass (q := q) ρ hρ).weight ab =
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ).weight
          (longCodePairCoordResample (q := q) (R := R) i xy ab) *
        (longCodeCoordPairMass (q := q) ρ hρ).weight
          (longCodePairCoordResampleOld (q := q) (R := R) i xy) := by
  rcases xy with ⟨x, y⟩
  rcases ab with ⟨a, b⟩
  unfold longCodeNoisePairMass longCodeCoordPairMass
    longCodePairCoordResample longCodePairCoordResampleOld
  simp
  have hswap :=
    longCodeKernel_mul_coordKernel_update_swap
      (q := q) (R := R) ρ i x y a b
  calc
    (↑q ^ R)⁻¹ * longCodeKernel (q := q) (R := R) ρ x y *
          ((↑q)⁻¹ * longCodeCoordKernel (q := q) ρ a b)
        =
      (↑q ^ R)⁻¹ * (↑q)⁻¹ *
        (longCodeKernel (q := q) (R := R) ρ x y *
          longCodeCoordKernel (q := q) ρ a b) := by
        ring
    _ =
      (↑q ^ R)⁻¹ * (↑q)⁻¹ *
        (longCodeKernel (q := q) (R := R) ρ
            (Function.update x i a) (Function.update y i b) *
          longCodeCoordKernel (q := q) ρ (x i) (y i)) := by
        rw [hswap]
    _ =
      (↑q ^ R)⁻¹ *
        longCodeKernel (q := q) (R := R) ρ
          (Function.update x i a) (Function.update y i b) *
          ((↑q)⁻¹ * longCodeCoordKernel (q := q) ρ (x i) (y i)) := by
        ring

theorem longCodeNoisePairMass_avg_coord_resample_eq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (i : Fin R)
    (H : LongCodePoint q R × LongCodePoint q R → ℝ) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy =>
          (longCodeCoordPairMass (q := q) ρ hρ).avg
            (fun ab =>
              H (longCodePairCoordResample (q := q) (R := R) i xy ab)))
      =
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg H := by
  classical
  let prob : FiniteProbabilityMass (LongCodePoint q R × LongCodePoint q R) :=
    longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord : FiniteProbabilityMass (LongCodeValue q × LongCodeValue q) :=
    longCodeCoordPairMass (q := q) ρ hρ
  let swap := longCodePairCoordResampleSwapEquiv (q := q) (R := R) i
  calc
    FiniteProbabilityMass.avg prob
        (fun xy =>
          FiniteProbabilityMass.avg coord
            (fun ab =>
              H (longCodePairCoordResample (q := q) (R := R) i xy ab)))
        =
      ∑ p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q),
        FiniteProbabilityMass.weight prob p.1 *
          FiniteProbabilityMass.weight coord p.2 *
          H (longCodePairCoordResample (q := q) (R := R) i p.1 p.2) := by
        unfold FiniteProbabilityMass.avg
        rw [show
            (∑ p : (LongCodePoint q R × LongCodePoint q R) ×
                (LongCodeValue q × LongCodeValue q),
              FiniteProbabilityMass.weight prob p.1 *
                FiniteProbabilityMass.weight coord p.2 *
                H (longCodePairCoordResample (q := q) (R := R) i p.1 p.2))
              =
            ∑ xy : LongCodePoint q R × LongCodePoint q R,
              ∑ ab : LongCodeValue q × LongCodeValue q,
                FiniteProbabilityMass.weight prob xy *
                  FiniteProbabilityMass.weight coord ab *
                  H (longCodePairCoordResample (q := q) (R := R) i xy ab) by
          rw [Fintype.sum_prod_type]]
        refine Finset.sum_congr rfl ?_
        intro xy _hxy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro ab _hab
        ring_nf
    _ =
      ∑ p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q),
        FiniteProbabilityMass.weight prob
            (longCodePairCoordResample (q := q) (R := R) i p.1 p.2) *
          FiniteProbabilityMass.weight coord
            (longCodePairCoordResampleOld (q := q) (R := R) i p.1) *
          H (longCodePairCoordResample (q := q) (R := R) i p.1 p.2) := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        rw [← longCodeNoisePairMass_weight_mul_coordPairMass_weight_swap
          (q := q) (R := R) hρ i p.1 p.2]
    _ =
      ∑ p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q),
        FiniteProbabilityMass.weight prob p.1 *
          FiniteProbabilityMass.weight coord p.2 *
          H p.1 := by
        exact Fintype.sum_equiv swap
          (fun p : (LongCodePoint q R × LongCodePoint q R) ×
              (LongCodeValue q × LongCodeValue q) =>
            FiniteProbabilityMass.weight prob
                (longCodePairCoordResample (q := q) (R := R) i p.1 p.2) *
              FiniteProbabilityMass.weight coord
                (longCodePairCoordResampleOld (q := q) (R := R) i p.1) *
              H (longCodePairCoordResample (q := q) (R := R) i p.1 p.2))
          (fun p : (LongCodePoint q R × LongCodePoint q R) ×
              (LongCodeValue q × LongCodeValue q) =>
            FiniteProbabilityMass.weight prob p.1 *
              FiniteProbabilityMass.weight coord p.2 * H p.1)
          (fun p => rfl)
    _ =
      FiniteProbabilityMass.avg prob H := by
        unfold FiniteProbabilityMass.avg
        calc
          ∑ p : (LongCodePoint q R × LongCodePoint q R) ×
              (LongCodeValue q × LongCodeValue q),
            FiniteProbabilityMass.weight prob p.1 *
              FiniteProbabilityMass.weight coord p.2 * H p.1
              =
            ∑ xy : LongCodePoint q R × LongCodePoint q R,
              ∑ ab : LongCodeValue q × LongCodeValue q,
                FiniteProbabilityMass.weight prob xy *
                  FiniteProbabilityMass.weight coord ab * H xy := by
              rw [Fintype.sum_prod_type]
          _ =
            ∑ xy : LongCodePoint q R × LongCodePoint q R,
              FiniteProbabilityMass.weight prob xy * H xy *
                (∑ ab : LongCodeValue q × LongCodeValue q,
                  FiniteProbabilityMass.weight coord ab) := by
              refine Finset.sum_congr rfl ?_
              intro xy _hxy
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro ab _hab
              ring
          _ =
            ∑ xy : LongCodePoint q R × LongCodePoint q R,
              FiniteProbabilityMass.weight prob xy * H xy := by
              rw [FiniteProbabilityMass.total coord]
              simp

/-- Regularized Borell energy along the Doob reveal chain. -/
def longCodeDoobRegularizedBorellEnergy
    {q R : ℕ} [NeZero q] (ρ δ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (F G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (fun xy : LongCodePoint q R × LongCodePoint q R =>
      borellJRegularized ρ δ
        (longCodeDoobReveal (q := q) (R := R) k F xy.1)
        (longCodeDoobReveal (q := q) (R := R) k G xy.2))

/-- Fiberwise common-influence error for coordinate `k` at one correlated state. -/
def longCodeDoobFiberCommonInfluenceError
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (xy : LongCodePoint q R × LongCodePoint q R) : ℝ :=
  commonInfluenceError
    (longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1)
    (longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2)

/-- Averaged one-coordinate Doob/Lindeberg error at coordinate `k`. -/
def longCodeDoobFiberAveragedError
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R) : ℝ :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
    (fun xy : LongCodePoint q R × LongCodePoint q R =>
      C * longCodeDoobFiberCommonInfluenceError
        (q := q) (R := R) k hk F G xy)

def longCodeDoobFiberAveragedErrorOfNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (F G : LongCodeRealFunc q R) (k : ℕ) : ℝ :=
  if hk : k < R then
    longCodeDoobFiberAveragedError
      (q := q) (R := R) ρ hρ C k hk F G
  else 0

@[simp] theorem longCodeDoobRegularizedBorellEnergy_zero
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ 0 F G =
      borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) := by
  unfold longCodeDoobRegularizedBorellEnergy
  simp [longCodeDoobReveal_zero]
  exact FiniteProbabilityMass.avg_const
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ)
    (borellJRegularized ρ δ (Probability.avg F) (Probability.avg G))

@[simp] theorem longCodeDoobRegularizedBorellEnergy_all
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ R F G =
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          borellJRegularized ρ δ (F xy.1) (G xy.2)) := by
  unfold longCodeDoobRegularizedBorellEnergy
  apply congrArg
    (FiniteProbabilityMass.avg
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ))
  funext xy
  simp [longCodeDoobReveal_all]

theorem longCodeDoobRegularizedBorellEnergy_succ_eq_resample
    {q R : ℕ} [NeZero q] {ρ δ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ (k + 1) F G =
      (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          (longCodeCoordPairMass (q := q) ρ hρ).avg
            (fun ab : LongCodeValue q × LongCodeValue q =>
              borellJRegularized ρ δ
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk F xy.1 ab.1)
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk G xy.2 ab.2))) := by
  let H : LongCodePoint q R × LongCodePoint q R → ℝ :=
    fun xy =>
      borellJRegularized ρ δ
        (longCodeDoobReveal (q := q) (R := R) (k + 1) F xy.1)
        (longCodeDoobReveal (q := q) (R := R) (k + 1) G xy.2)
  have hresample :=
    longCodeNoisePairMass_avg_coord_resample_eq
      (q := q) (R := R) hρ ⟨k, hk⟩ H
  unfold longCodeDoobRegularizedBorellEnergy
  rw [← hresample]
  rfl

theorem longCodeDoobRegularizedBorellEnergy_step_le_of_fiber_bound
    {q R : ℕ} [NeZero q] {ρ δ C : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        (longCodeCoordPairMass (q := q) ρ hρ).avg
            (fun ab : LongCodeValue q × LongCodeValue q =>
              borellJRegularized ρ δ
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk F xy.1 ab.1)
                (longCodeDoobFiberEndpoint
                  (q := q) (R := R) k hk G xy.2 ab.2))
          ≤
        borellJRegularized ρ δ
            (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
            (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) +
          C * longCodeDoobFiberCommonInfluenceError
            (q := q) (R := R) k hk F G xy) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ (k + 1) F G
      ≤
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ k F G +
      longCodeDoobFiberAveragedError
        (q := q) (R := R) ρ hρ C k hk F G := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  have havg :=
    FiniteProbabilityMass.avg_le_of_pointwise prob hfiber
  rw [FiniteProbabilityMass.avg_add] at havg
  rw [longCodeDoobRegularizedBorellEnergy_succ_eq_resample
    (q := q) (R := R) hρ k hk F G]
  simpa [longCodeDoobRegularizedBorellEnergy,
    longCodeDoobFiberAveragedError, longCodeDoobFiberBase] using havg

theorem longCodeDoobRegularizedBorellEnergy_le_initial_add_sum_fiberErrors
    {q R : ℕ} [NeZero q] {ρ δ C : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          (longCodeCoordPairMass (q := q) ρ hρ).avg
              (fun ab : LongCodeValue q × LongCodeValue q =>
                borellJRegularized ρ δ
                  (longCodeDoobFiberEndpoint
                    (q := q) (R := R) k hk F xy.1 ab.1)
                  (longCodeDoobFiberEndpoint
                    (q := q) (R := R) k hk G xy.2 ab.2))
            ≤
          borellJRegularized ρ δ
              (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
              (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) +
            C * longCodeDoobFiberCommonInfluenceError
              (q := q) (R := R) k hk F G xy) :
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ R F G
      ≤
    longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ 0 F G +
      (Finset.range R).sum
        (fun k =>
          longCodeDoobFiberAveragedErrorOfNat
            (q := q) (R := R) ρ hρ C F G k) := by
  apply telescoping_le_initial_add_sum_range
    (E := fun k =>
      longCodeDoobRegularizedBorellEnergy
        (q := q) (R := R) ρ δ hρ k F G)
    (err := fun k =>
      longCodeDoobFiberAveragedErrorOfNat
        (q := q) (R := R) ρ hρ C F G k)
    R
  intro k hk
  have hstep :=
    longCodeDoobRegularizedBorellEnergy_step_le_of_fiber_bound
      (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
      hρ k hk F G (hfiber k hk)
  simpa [longCodeDoobFiberAveragedErrorOfNat, hk] using hstep

theorem longCodeDoob_regularizedBorell_productReplacement_le_sum_fiberErrors
    {q R : ℕ} [NeZero q] {ρ δ C : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R)
    (hfiber :
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ xy : LongCodePoint q R × LongCodePoint q R,
          (longCodeCoordPairMass (q := q) ρ hρ).avg
              (fun ab : LongCodeValue q × LongCodeValue q =>
                borellJRegularized ρ δ
                  (longCodeDoobFiberEndpoint
                    (q := q) (R := R) k hk F xy.1 ab.1)
                  (longCodeDoobFiberEndpoint
                    (q := q) (R := R) k hk G xy.2 ab.2))
            ≤
          borellJRegularized ρ δ
              (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
              (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) +
            C * longCodeDoobFiberCommonInfluenceError
              (q := q) (R := R) k hk F G xy) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          borellJRegularized ρ δ (F xy.1) (G xy.2))
      ≤
    borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
      (Finset.range R).sum
        (fun k =>
          longCodeDoobFiberAveragedErrorOfNat
            (q := q) (R := R) ρ hρ C F G k) := by
  simpa using
    longCodeDoobRegularizedBorellEnergy_le_initial_add_sum_fiberErrors
      (q := q) (R := R) (ρ := ρ) (δ := δ) (C := C)
      hρ F G hfiber

/-- Local regularized-Borell analytic controls needed by an `x`-first
one-coordinate Doob replacement step. -/
structure RegularizedBorellLocalXControls
    (ρ δ C₃ x y : ℝ) : Prop where
  xTaylor :
    MooIccThirdDerivBound
      (fun z : ℝ => borellJRegularized ρ δ z y) 0 1 C₃
  yTaylor :
    MooIccThirdDerivBound
      (fun z : ℝ => borellJRegularized ρ δ x z) 0 1 C₃
  mixed :
    XMixedPartialControl
      (fun u v : ℝ => borellJRegularized ρ δ u v)
      x y (borellJRegularizedMixedXY ρ δ x y) C₃

/--
One Doob/Lindeberg step for the actual q-ary long-code coordinate law.

The mean-zero and fourth-moment hypotheses are proved from the reveal
definitions and the finite q-ary coordinate replacement theorem; the remaining
analytic assumptions are the local regularized Borell Taylor controls at the
base point.
-/
theorem exists_constants_longCodeDoobFiber_regularizedBorell_IccTaylor_xMixedPartial
    {q R : ℕ} [NeZero q] {ρ δ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ y : LongCodePoint q R, G y ∈ Set.Icc (0 : ℝ) 1)
    (x y : LongCodePoint q R)
    {C₃ : ℝ}
    (hcontrols :
      RegularizedBorellLocalXControls ρ δ C₃
        (longCodeDoobFiberBase (q := q) (R := R) k F x)
        (longCodeDoobFiberBase (q := q) (R := R) k G y)) :
    ∃ c₀ Cxy : ℝ, 0 < c₀ ∧ 0 < Cxy ∧
      (longCodeCoordPairMass (q := q) ρ hρ).avg (fun ab =>
          borellJRegularized ρ δ
            (longCodeDoobFiberEndpoint (q := q) (R := R) k hk F x ab.1)
            (longCodeDoobFiberEndpoint (q := q) (R := R) k hk G y ab.2))
        ≤
      borellJRegularized ρ δ
        (longCodeDoobFiberBase (q := q) (R := R) k F x)
        (longCodeDoobFiberBase (q := q) (R := R) k G y) +
        oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
          commonInfluenceError
            (longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
            (longCodeDoobFiberVariance (q := q) (R := R) k hk G y) := by
  let x₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k F x
  let y₀ : ℝ := longCodeDoobFiberBase (q := q) (R := R) k G y
  let A : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F x
  let B : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk G y
  have hx_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc (q := q) (R := R) k F hF x
  have hy_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := by
    exact longCodeDoobReveal_mem_Icc (q := q) (R := R) k G hG y
  have hAmean : Probability.avg A = 0 := by
    exact longCodeDoobFiberIncrement_mean_zero (q := q) (R := R) k hk F x
  have hBmean : Probability.avg B = 0 := by
    exact longCodeDoobFiberIncrement_mean_zero (q := q) (R := R) k hk G y
  have hA2 :
      Probability.avg (fun u : LongCodeValue q => A u ^ (2 : ℕ)) =
        longCodeDoobFiberVariance (q := q) (R := R) k hk F x := by
    rfl
  have hB2 :
      Probability.avg (fun v : LongCodeValue q => B v ^ (2 : ℕ)) =
        longCodeDoobFiberVariance (q := q) (R := R) k hk G y := by
    rfl
  have hA_range :
      ∀ u : LongCodeValue q, x₀ + A u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk F hF x u
    simpa [x₀, A] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk F x u ▸ hend)
  have hB_range :
      ∀ v : LongCodeValue q, y₀ + B v ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    have hend :=
      longCodeDoobFiberEndpoint_mem_Icc
        (q := q) (R := R) k hk G hG y v
    simpa [y₀, B] using
      (longCodeDoobFiberBase_add_increment
        (q := q) (R := R) k hk G y v ▸ hend)
  rcases
    exists_constants_longCodeCoordPair_regularizedBorell_IccTaylor_xMixedPartial
      (q := q) (ρ := ρ) (δ := δ) (x := x₀) (y := y₀)
      hρ hρ_pos hρ_lt hδ_pos hδ_lt A B
      (α := longCodeDoobFiberVariance (q := q) (R := R) k hk F x)
      (β := longCodeDoobFiberVariance (q := q) (R := R) k hk G y)
      (C₃ := C₃)
      hAmean hBmean hA2 hB2
      hcontrols.xTaylor hcontrols.yTaylor
      hx_mem hy_mem hA_range hB_range hcontrols.mixed with
    ⟨c₀, Cxy, hc₀, hCxy, hstep⟩
  refine ⟨c₀, Cxy, hc₀, hCxy, ?_⟩
  simpa [x₀, y₀, A, B, longCodeDoobFiberBase_add_increment]
    using hstep

end

end UniqueGames.ConstantRegime
