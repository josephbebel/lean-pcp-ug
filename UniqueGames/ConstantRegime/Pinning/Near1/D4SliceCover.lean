import UniqueGames.ConstantRegime.Pinning.Near1.ExistsFromForcingCore
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadNoVecDualDot

import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: `d = 4` triangular cover from a slice-line cover

This file formalizes the `d = 4` local endpoint:

* define the slice kernel cut out by a prefix `p : Tensor [n2]`,
* show that the unique `C₂` triangular constraint forces the head-contraction range into that
  kernel,
* combine this with the `P`-constraint and a slice-line cover hypothesis on an admissible
  good-prefix set to obtain a triangular cover,
* then invoke the existing `TailForcingCore` → `Near1PinningParams` reduction.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open TailForcingCore

noncomputable section

section SliceKer

variable {n2 n3 n4 : ℕ}

/-- The `d = 4` slice map attached to a prefix `p : Tensor [n2]`. Its kernel is `sliceKer p`. -/
noncomputable def sliceMap (p : Tensor [n2]) :
    Tensor [n2, n3, n4] →ₗ[F2] Tensor [n3, n4] :=
  (prefixContractLinear (dims₁ := [n2]) (dims₂ := [n3, n4]) p).comp
    (castTensorLinear (dims := [n2, n3, n4]) (dims' := [n2] ++ [n3, n4])
      (pref_append_suf_eq_tail (tailDims := [n2, n3, n4]) (j := 2)).symm)

/-- For `tailDims = [n2,n3,n4]`, `sliceKer p` is the submodule of tensors whose contraction by the
prefix `p : Tensor [n2]` vanishes in the last two factors. -/
noncomputable def sliceKer (p : Tensor [n2]) : Submodule F2 (Tensor [n2, n3, n4]) :=
  (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).ker

@[simp] theorem sliceKer_eq_ker_sliceMap (p : Tensor [n2]) :
    sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p =
      LinearMap.ker (sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p) := rfl

@[simp] theorem toTailForcingFamily_T_twoFactor_eq_bot (C : TailForcingCore 4) (m n : ℕ) :
    (C.toTailForcingFamily.T [m, n]) = (⊥ : Submodule F2 (Tensor [m, n])) := by
  rfl

@[simp] theorem sliceKer_zero_eq_top :
    sliceKer (n2 := n2) (n3 := n3) (n4 := n4) (0 : Tensor [n2]) = ⊤ := by
  rw [sliceKer]
  ext x
  constructor
  · intro _hx
    trivial
  · intro _hx
    rw [LinearMap.mem_ker]
    ext idx
    change prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) (0 : Tensor [n2])
      ((castTensorLinear (dims := [n2, n3, n4]) (dims' := [n2] ++ [n3, n4])
        (pref_append_suf_eq_tail (tailDims := [n2, n3, n4]) (j := 2)).symm) x) idx = 0
    simp [prefixContract]

theorem range_contractHeadLinear_le_sliceKer_of_range_cjSliceLinear_le_bot
    {n1 : ℕ} (r : Tensor [n1, n2, n3, n4]) (p : Tensor [n2])
    (h :
      LinearMap.range (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
        (⊥ : Submodule F2 (Tensor [n3, n4]))) :
    LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
      sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
  intro x hx
  rcases hx with ⟨a, rfl⟩
  have hzero_mem :
      cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p a ∈
        (⊥ : Submodule F2 (Tensor [n3, n4])) := by
    exact h ⟨a, rfl⟩
  have hzero :
      cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p a = 0 := by
    exact hzero_mem
  rw [sliceKer_eq_ker_sliceMap]
  change
    sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
        (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r a) = 0
  exact hzero

end SliceKer

section D4

variable (C : TailForcingCore 4)

abbrev D4GoodPrefixFamily := ∀ dims : ℕ × ℕ × ℕ, Set (Tensor [dims.1])

abbrev liftD4GoodPrefix (GoodPrefix : D4GoodPrefixFamily) : GoodPrefixFamily :=
  fun {tailDims} k =>
    match tailDims, k with
    | [n2, n3, n4], 0 => GoodPrefix (n2, n3, n4)
    | _, _ => Set.univ

def D4GoodPrefixWitness
    (τ : ℝ) (GoodPrefix : D4GoodPrefixFamily) : Prop :=
  ∀ {n1 n2 n3 n4 : ℕ} {r : Tensor [n1, n2, n3, n4]},
    mixedEigenvalue (n1 := n1) (tailDims := [n2, n3, n4]) r ≥ 1 - τ →
      TriangularConstraints (F := C.toTailForcingFamily) (n1 := n1) (tailDims := [n2, n3, n4]) r →
        ∃ p : Tensor [n2],
          p ∈ GoodPrefix (n2, n3, n4) ∧
            LinearMap.range
                (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
              (⊥ : Submodule F2 (Tensor [n3, n4]))

def d4DimDepK (K : ℕ × ℕ × ℕ → ℕ) : List ℕ → ℕ
  | [n2, n3, n4] => K (n2, n3, n4)
  | _ => 0

theorem triangularCoverParamsSupported_d4_of_sliceKer_lineCover_dimDep
    {τ : ℝ} {K : ℕ × ℕ × ℕ → ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (GoodPrefix : D4GoodPrefixFamily)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin (K (n2, n3, n4)) → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin (K (n2, n3, n4)),
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParamsSupportedDimDep
      (F := C.toTailForcingFamily) (GoodPrefix := liftD4GoodPrefix GoodPrefix)
      (τ := τ) (d4DimDepK K) := by
  refine ⟨hτpos, hτlt, ?_⟩
  intro n1 tailDims hlen
  have hlen3 : tailDims.length = 3 := by
    exact Nat.succ.inj (by simpa using hlen)
  cases tailDims with
  | nil =>
      cases hlen3
  | cons n2 tail1 =>
      cases tail1 with
      | nil =>
          cases hlen3
      | cons n3 tail2 =>
          cases tail2 with
          | nil =>
              cases hlen3
          | cons n4 tail3 =>
              cases tail3 with
              | nil =>
                  rcases hSlice (n2 := n2) (n3 := n3) (n4 := n4) with ⟨ys, σ, hσ⟩
                  refine ⟨ys, ?_⟩
                  intro r hr hTri
                  have hP := hTri.hP
                  have hC0 :
                      ∃ p : Tensor [n2],
                        p ∈ liftD4GoodPrefix GoodPrefix (tailDims := [n2, n3, n4]) 0 ∧
                          LinearMap.range
                              (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
                            C.toTailForcingFamily.T [n3, n4] :=
                    hTri.hC 0 (by simp)
                  rcases hC0 with ⟨p, hpGood, hp⟩
                  have hpGood' : p ∈ GoodPrefix (n2, n3, n4) := by
                    change p ∈ liftD4GoodPrefix GoodPrefix (tailDims := [n2, n3, n4]) 0
                    exact hpGood
                  have hpbot :
                      LinearMap.range
                          (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
                        (⊥ : Submodule F2 (Tensor [n3, n4])) := by
                    simpa using hp
                  let pGood : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} := ⟨p, hpGood'⟩
                  have hKer :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p :=
                    range_contractHeadLinear_le_sliceKer_of_range_cjSliceLinear_le_bot
                      (n2 := n2) (n3 := n3) (n4 := n4) (n1 := n1) (r := r) (p := p) hpbot
                  have hInf :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        (C.toTailForcingFamily.T [n2, n3, n4]
                          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
                    intro x hx
                    exact ⟨hP hx, hKer hx⟩
                  have hspan :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        Submodule.span F2 ({ys (σ pGood)} : Set (Tensor [n2, n3, n4])) := by
                    intro x hx
                    exact hσ pGood (hInf hx)
                  have hΛ :
                      r ∈ Lambda (n1 := n1) (tailDims := [n2, n3, n4]) (ys (σ pGood)) :=
                    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
                      (n1 := n1) (tailDims := [n2, n3, n4]) (r := r) (y := ys (σ pGood)) hspan
                  exact Set.mem_iUnion.2
                    ⟨σ pGood,
                      (show r ∈ (Lambda (n1 := n1) (tailDims := [n2, n3, n4])
                        (ys (σ pGood)) : Set (Tensor [n1, n2, n3, n4])) from hΛ)⟩
              | cons n5 rest =>
                  cases hlen3

theorem triangularCoverParamsSupported_d4_of_sliceKer_lineCover
    {τ : ℝ} {K : ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (GoodPrefix : D4GoodPrefixFamily)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParamsSupported
      (F := C.toTailForcingFamily) (GoodPrefix := liftD4GoodPrefix GoodPrefix) (τ := τ) K := by
  refine ⟨hτpos, hτlt, ?_⟩
  intro n1 tailDims hlen
  have hlen3 : tailDims.length = 3 := by
    exact Nat.succ.inj (by simpa using hlen)
  cases tailDims with
  | nil =>
      cases hlen3
  | cons n2 tail1 =>
      cases tail1 with
      | nil =>
          cases hlen3
      | cons n3 tail2 =>
          cases tail2 with
          | nil =>
              cases hlen3
          | cons n4 tail3 =>
              cases tail3 with
              | nil =>
                  rcases hSlice (n2 := n2) (n3 := n3) (n4 := n4) with ⟨ys, σ, hσ⟩
                  refine ⟨ys, ?_⟩
                  intro r hr hTri
                  have hP := hTri.hP
                  have hC0 :
                      ∃ p : Tensor [n2],
                        p ∈ liftD4GoodPrefix GoodPrefix (tailDims := [n2, n3, n4]) 0 ∧
                          LinearMap.range
                              (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
                            C.toTailForcingFamily.T [n3, n4] :=
                    hTri.hC 0 (by simp)
                  rcases hC0 with ⟨p, hpGood, hp⟩
                  have hpGood' : p ∈ GoodPrefix (n2, n3, n4) := by
                    change p ∈ liftD4GoodPrefix GoodPrefix (tailDims := [n2, n3, n4]) 0
                    exact hpGood
                  have hpbot :
                      LinearMap.range
                          (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
                        (⊥ : Submodule F2 (Tensor [n3, n4])) := by
                    simpa using hp
                  let pGood : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} := ⟨p, hpGood'⟩
                  have hKer :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p :=
                    range_contractHeadLinear_le_sliceKer_of_range_cjSliceLinear_le_bot
                      (n2 := n2) (n3 := n3) (n4 := n4) (n1 := n1) (r := r) (p := p) hpbot
                  have hInf :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        (C.toTailForcingFamily.T [n2, n3, n4]
                          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
                    intro x hx
                    exact ⟨hP hx, hKer hx⟩
                  have hspan :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        Submodule.span F2 ({ys (σ pGood)} : Set (Tensor [n2, n3, n4])) := by
                    intro x hx
                    exact hσ pGood (hInf hx)
                  have hΛ :
                      r ∈ Lambda (n1 := n1) (tailDims := [n2, n3, n4]) (ys (σ pGood)) :=
                    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
                      (n1 := n1) (tailDims := [n2, n3, n4]) (r := r) (y := ys (σ pGood)) hspan
                  exact Set.mem_iUnion.2
                    ⟨σ pGood,
                      (show r ∈ (Lambda (n1 := n1) (tailDims := [n2, n3, n4])
                        (ys (σ pGood)) : Set (Tensor [n1, n2, n3, n4])) from hΛ)⟩
              | cons n5 rest =>
                  cases hlen3

theorem triangularConstraintsSupported_of_d4GoodPrefixWitness
    {τ : ℝ}
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) τ GoodPrefix)
    {n1 n2 n3 n4 : ℕ} {r : Tensor [n1, n2, n3, n4]}
    (hr : mixedEigenvalue (n1 := n1) (tailDims := [n2, n3, n4]) r ≥ 1 - τ)
    (hTri : TriangularConstraints (F := C.toTailForcingFamily) (n1 := n1) (tailDims := [n2, n3, n4]) r) :
    TriangularConstraintsSupported
      (F := C.toTailForcingFamily) (n1 := n1) (tailDims := [n2, n3, n4])
      (liftD4GoodPrefix GoodPrefix) r := by
  refine ⟨hTri.1, ?_⟩
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    rcases hGood (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) (r := r) hr hTri with
      ⟨p, hpGood, hpbot⟩
    refine ⟨p, ?_, ?_⟩
    · change p ∈ GoodPrefix (n2, n3, n4)
      exact hpGood
    · exact hpbot.trans bot_le
  · cases k with
    | zero =>
        exact False.elim (hk0 rfl)
    | succ k' =>
        cases k' with
        | zero =>
            rcases hTri.2 1 (by simp at hk ⊢) with ⟨p, hp⟩
            refine ⟨p, ?_, hp⟩
            change p ∈ (Set.univ : Set (Tensor ([n2, n3, n4].take (1 + 1))))
            exact Set.mem_univ p
        | succ k'' =>
            have hklt : k'' + 1 + 1 < 2 := by
              simp [Finset.mem_range] at hk
            have hnot : ¬ k'' + 1 + 1 < 2 := by
              omega
            exact False.elim (hnot hklt)

theorem triangularCoverParams_d4_of_sliceKer_lineCover_dimDep
    {τ : ℝ} {K : ℕ × ℕ × ℕ → ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) τ GoodPrefix)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin (K (n2, n3, n4)) → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin (K (n2, n3, n4)),
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParamsDimDep (F := C.toTailForcingFamily) (τ := τ) (d4DimDepK K) := by
  refine ⟨hτpos, hτlt, ?_⟩
  intro n1 tailDims hlen
  have hlen3 : tailDims.length = 3 := by
    exact Nat.succ.inj (by simpa using hlen)
  cases tailDims with
  | nil =>
      cases hlen3
  | cons n2 tail1 =>
      cases tail1 with
      | nil =>
          cases hlen3
      | cons n3 tail2 =>
          cases tail2 with
          | nil =>
              cases hlen3
          | cons n4 tail3 =>
              cases tail3 with
              | nil =>
                  rcases hSlice (n2 := n2) (n3 := n3) (n4 := n4) with ⟨ys, σ, hσ⟩
                  refine ⟨ys, ?_⟩
                  intro r hr hTri
                  rcases hGood (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) (r := r) hr hTri with
                    ⟨p, hpGood, hpbot⟩
                  rcases hTri with ⟨hP, _hC⟩
                  let pGood :
                      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} :=
                    ⟨p, hpGood⟩
                  have hKer :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p :=
                    range_contractHeadLinear_le_sliceKer_of_range_cjSliceLinear_le_bot
                      (n2 := n2) (n3 := n3) (n4 := n4) (n1 := n1) (r := r) (p := p) hpbot
                  have hInf :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        (C.toTailForcingFamily.T [n2, n3, n4]
                          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
                    intro x hx
                    exact ⟨hP hx, hKer hx⟩
                  have hspan :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        Submodule.span F2 ({ys (σ pGood)} : Set (Tensor [n2, n3, n4])) := by
                    intro x hx
                    exact hσ pGood (hInf hx)
                  have hΛ :
                      r ∈ Lambda (n1 := n1) (tailDims := [n2, n3, n4]) (ys (σ pGood)) :=
                    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
                      (n1 := n1) (tailDims := [n2, n3, n4]) (r := r) (y := ys (σ pGood)) hspan
                  exact Set.mem_iUnion.2
                    ⟨σ pGood,
                      (show r ∈ (Lambda (n1 := n1) (tailDims := [n2, n3, n4])
                        (ys (σ pGood)) : Set (Tensor [n1, n2, n3, n4])) from hΛ)⟩
              | cons n5 rest =>
                  cases hlen3

theorem triangularCoverParams_d4_of_sliceKer_lineCover
    {τ : ℝ} {K : ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) τ GoodPrefix)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParams (F := C.toTailForcingFamily) (τ := τ) K := by
  refine ⟨hτpos, hτlt, ?_⟩
  intro n1 tailDims hlen
  have hlen3 : tailDims.length = 3 := by
    exact Nat.succ.inj (by simpa using hlen)
  cases tailDims with
  | nil =>
      cases hlen3
  | cons n2 tail1 =>
      cases tail1 with
      | nil =>
          cases hlen3
      | cons n3 tail2 =>
          cases tail2 with
          | nil =>
              cases hlen3
          | cons n4 tail3 =>
              cases tail3 with
              | nil =>
                  rcases hSlice (n2 := n2) (n3 := n3) (n4 := n4) with ⟨ys, σ, hσ⟩
                  refine ⟨ys, ?_⟩
                  intro r hr hTri
                  rcases hGood (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) (r := r) hr hTri with
                    ⟨p, hpGood, hpbot⟩
                  rcases hTri with ⟨hP, _hC⟩
                  let pGood :
                      {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} :=
                    ⟨p, hpGood⟩
                  have hKer :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p :=
                    range_contractHeadLinear_le_sliceKer_of_range_cjSliceLinear_le_bot
                      (n2 := n2) (n3 := n3) (n4 := n4) (n1 := n1) (r := r) (p := p) hpbot
                  have hInf :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        (C.toTailForcingFamily.T [n2, n3, n4]
                          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) := by
                    intro x hx
                    exact ⟨hP hx, hKer hx⟩
                  have hspan :
                      LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := [n2, n3, n4]) r) ≤
                        Submodule.span F2 ({ys (σ pGood)} : Set (Tensor [n2, n3, n4])) := by
                    intro x hx
                    exact hσ pGood (hInf hx)
                  have hΛ :
                      r ∈ Lambda (n1 := n1) (tailDims := [n2, n3, n4]) (ys (σ pGood)) :=
                    noVecDual_mem_Lambda_of_range_contractHeadLinear_le_span
                      (n1 := n1) (tailDims := [n2, n3, n4]) (r := r) (y := ys (σ pGood)) hspan
                  exact Set.mem_iUnion.2 ⟨σ pGood, hΛ⟩
              | cons n5 rest =>
                  cases hlen3

theorem triangularCoverParams_d4_of_supported_sliceKer_lineCover
    {τ : ℝ} {K : ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) τ GoodPrefix)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParams (F := C.toTailForcingFamily) (τ := τ) K := by
  exact triangularCoverParams_d4_of_sliceKer_lineCover (C := C)
    (τ := τ) (K := K) hτpos hτlt GoodPrefix hGood hSlice

theorem near1Pinning_exists_of_sliceKer_lineCover
    {K : ℕ}
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    ∃ τ K', Near1PinningParams 4 τ K' := by
  refine near1Pinning_exists_of_triangularCover_exists_core (C := C) (hd3 := by decide) ?_
  refine ⟨(1 : ℝ) / 2, K, ?_⟩
  exact triangularCoverParams_d4_of_sliceKer_lineCover (C := C)
    (τ := (1 : ℝ) / 2) (K := K) (by norm_num) (by norm_num) GoodPrefix hGood hSlice

theorem triangularCoverParams_d4_of_sliceKer_lineCover_allPrefixes
    {τ : ℝ} {K : ℕ}
    (hτpos : 0 < τ) (hτlt : τ < 1)
    (hSlice :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : Tensor [n2] → Fin K,
          ∀ p : Tensor [n2],
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4]))) :
    TriangularCoverParams (F := C.toTailForcingFamily) (τ := τ) K := by
  let GoodPrefix : D4GoodPrefixFamily := fun _ => Set.univ
  have hGood : D4GoodPrefixWitness (C := C) τ GoodPrefix := by
    intro n1 n2 n3 n4 r hr hTri
    rcases hTri with ⟨_hP, hC⟩
    have hC0 :
        ∃ p : Tensor [n2],
          LinearMap.range
              (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) 2 r p) ≤
            (C.toTailForcingFamily.T [n3, n4]) := by
      rcases hC 0 (by simp) with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      change LinearMap.range
        (cjSliceLinear (n1 := n1) (tailDims := [n2, n3, n4]) (0 + 2) r p) ≤ _
      simpa only [List.drop, toTailForcingFamily_T_twoFactor_eq_bot] using hp
    rcases hC0 with ⟨p, hp⟩
    refine ⟨p, trivial, ?_⟩
    simpa using hp
  have hSlice' :
      ∀ {n2 n3 n4 : ℕ},
        ∃ ys : Fin K → Tensor [n2, n3, n4],
        ∃ σ : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Fin K,
          ∀ p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)},
            (C.toTailForcingFamily.T [n2, n3, n4]
                ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
              ≤ Submodule.span F2 ({ys (σ p)} : Set (Tensor [n2, n3, n4])) := by
    intro n2 n3 n4
    rcases hSlice (n2 := n2) (n3 := n3) (n4 := n4) with ⟨ys, σ, hσ⟩
    refine ⟨ys, fun p => σ p.1, ?_⟩
    intro p
    exact hσ p.1
  exact triangularCoverParams_d4_of_sliceKer_lineCover (C := C)
    (τ := τ) (K := K) hτpos hτlt GoodPrefix hGood hSlice'

end D4

end

end UniqueGames.ConstantRegime
