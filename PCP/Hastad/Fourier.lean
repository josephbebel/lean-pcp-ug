import PCP.Max3Lin.Basic
import Probability.FDist.Prod

/-!
# Fourier analysis of folded long codes for Håstad's verifier

This file collects the Fourier facts used in the analysis of Håstad's verifier: global negation of
the cube and the behaviour of characters under it, the noise eigenvalue `(1 - 2ρ)^|S|`, Parseval
for `±1`-valued long codes, and the vanishing of Fourier coefficients of folded long codes on even
levels.  It defines Fourier decoding (`decodedLabelDist`: pick `S` with probability `f̂(S)²`, then a
uniform element of `S`), the parity image of a set under a projection, and the probability
`decodedEdgeSatisfaction` that independent decodings of two long codes satisfy a projection
constraint `a = π b`.  The main estimate `decodedEdgeSatisfaction_ge_parityImage_oddSum` bounds
this probability below by `∑_{|S| odd} ĝ(S)² f̂(π(S))² / |S|`.
-/

namespace PCP.Hastad

open scoped BigOperators

noncomputable section

namespace Fourier
open PCP.Fourier

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- Global sign negation on a Boolean cube, as an equivalence. -/
def negEquiv (α : Type*) : BoolCube α ≃ BoolCube α where
  toFun := BoolCube.neg
  invFun := BoolCube.neg
  left_inv := by
    intro x
    funext a
    simp [BoolCube.neg]
  right_inv := by
    intro x
    funext a
    simp [BoolCube.neg]

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem negEquiv_apply (x : BoolCube α) :
    negEquiv α x = BoolCube.neg x :=
  rfl

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem negEquiv_symm (α : Type*) :
    (negEquiv α).symm = negEquiv α := by
  ext x a
  simp [negEquiv, BoolCube.neg]

/-- Reindexing a finite cube sum by global negation preserves the sum. -/
theorem sum_comp_neg (g : BoolCube α → ℝ) :
    (∑ x : BoolCube α, g (BoolCube.neg x)) = ∑ x : BoolCube α, g x := by
  let e := negEquiv α
  have he : e.symm = e := by
    simp [e]
  have h : (∑ x : BoolCube α, g (e x)) = ∑ x : BoolCube α, g x := by
    rw [← he, Fintype.sum_equiv e]
    intro x
    rw [he]
  simpa [e] using h

omit [Fintype α] [DecidableEq α] in
/-- Walsh characters under global sign negation. -/
theorem chi_neg (S : Finset α) (x : BoolCube α) :
    Boolean.Cube.χ S (BoolCube.neg x) = (-1 : ℝ) ^ S.card * Boolean.Cube.χ S x := by
  classical
  unfold Boolean.Cube.χ BoolCube.neg
  calc
    (∏ i ∈ S, Boolean.Cube.sgn (!x i))
        = ∏ i ∈ S, ((-1 : ℝ) * Boolean.Cube.sgn (x i)) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          rw [BoolCube.sgn_not]
          ring
    _ = (∏ i ∈ S, (-1 : ℝ)) * ∏ i ∈ S, Boolean.Cube.sgn (x i) := by
          rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ) ^ S.card * ∏ i ∈ S, Boolean.Cube.sgn (x i) := by
          simp

omit [Fintype α] [DecidableEq α] in
theorem chi_neg_of_even (S : Finset α) (x : BoolCube α) (hS : Even S.card) :
    Boolean.Cube.χ S (BoolCube.neg x) = Boolean.Cube.χ S x := by
  rw [chi_neg]
  rw [hS.neg_one_pow]
  simp

omit [Fintype α] [DecidableEq α] in
theorem chi_neg_of_odd (S : Finset α) (x : BoolCube α) (hS : Odd S.card) :
    Boolean.Cube.χ S (BoolCube.neg x) = -Boolean.Cube.χ S x := by
  rw [chi_neg]
  rw [hS.neg_one_pow]
  simp

omit [Fintype α] [DecidableEq α] in
/-- Walsh characters turn pointwise cube multiplication into real multiplication. -/
theorem chi_mul_cube (S : Finset α) (x y : BoolCube α) :
    Boolean.Cube.χ S (BoolCube.mul x y) = Boolean.Cube.χ S x * Boolean.Cube.χ S y := by
  unfold Boolean.Cube.χ
  calc
    (∏ i ∈ S, Boolean.Cube.sgn (BoolCube.mul x y i))
        = ∏ i ∈ S, Boolean.Cube.sgn (x i) * Boolean.Cube.sgn (y i) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          rw [BoolCube.sgn_mul_apply]
    _ = (∏ i ∈ S, Boolean.Cube.sgn (x i)) * ∏ i ∈ S, Boolean.Cube.sgn (y i) := by
          rw [Finset.prod_mul_distrib]

omit [Fintype α] [DecidableEq α] in
theorem chi_mul_cube_three (S : Finset α) (x y z : BoolCube α) :
    Boolean.Cube.χ S (BoolCube.mul (BoolCube.mul x y) z) =
      Boolean.Cube.χ S x * Boolean.Cube.χ S y * Boolean.Cube.χ S z := by
  rw [chi_mul_cube, chi_mul_cube]

omit [Fintype α] [DecidableEq α] in
/-- Powers of a sign only depend on parity. -/
theorem sgn_pow_card_eq_if_odd (b : Bool) (n : ℕ) :
    Boolean.Cube.sgn b ^ n = if Odd n then Boolean.Cube.sgn b else 1 := by
  by_cases hn : Odd n
  · rw [ite_eq_left hn]
    cases b
    · simp [Boolean.Cube.sgn]
    · simpa [Boolean.Cube.sgn] using (hn.neg_one_pow (α := ℝ))
  · rw [ite_eq_right hn]
    have he : Even n := Nat.not_odd_iff_even.mp hn
    cases b
    · simp [Boolean.Cube.sgn]
    · simpa [Boolean.Cube.sgn] using (he.neg_one_pow (α := ℝ))

/-- For the noise cube with independent bits of bias `ρ`, `E[χ_S(z)] = (1 - 2ρ)^|S|`. -/
theorem noiseCube_chi_expectation (S : Finset α) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (∑ z : BoolCube α, ((PCP.FDist.noiseCube α ρ hρ).p z : ℝ) * Boolean.Cube.χ S z) =
      (1 - 2 * (ρ : ℝ)) ^ S.card := by
  classical
  let g : α → Bool → ℝ := fun a b =>
    ((PCP.FDist.noiseBit ρ hρ).p b : ℝ) * if a ∈ S then Boolean.Cube.sgn b else 1
  have hintegrand :
      (fun z : BoolCube α => ((PCP.FDist.noiseCube α ρ hρ).p z : ℝ) * Boolean.Cube.χ S z) =
        fun z : BoolCube α => ∏ a : α, g a (z a) := by
    funext z
    unfold Boolean.Cube.χ
    simp only [PCP.FDist.noiseCube, Probability.FDist.pi_apply, g, NNReal.coe_prod]
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [← Finset.prod_filter]
    simp
  calc
    (∑ z : BoolCube α, ((PCP.FDist.noiseCube α ρ hρ).p z : ℝ) * Boolean.Cube.χ S z)
        = ∑ z : BoolCube α, ∏ a : α, g a (z a) := by
          rw [hintegrand]
    _ = ∏ a : α, ∑ b : Bool, g a b := by
          rw [← Fintype.piFinset_univ]
          simp_rw [Finset.sum_prod_piFinset]
    _ = ∏ a : α, if a ∈ S then 1 - 2 * (ρ : ℝ) else 1 := by
          refine Finset.prod_congr rfl ?_
          intro a _ha
          by_cases haS : a ∈ S
          · rw [ite_eq_left haS]
            calc
              (∑ b : Bool, g a b) =
                  ∑ b : Bool, ((PCP.FDist.noiseBit ρ hρ).p b : ℝ) * Boolean.Cube.sgn b := by
                    simp [g, haS]
              _ = 1 - 2 * (ρ : ℝ) := PCP.FDist.noiseBit_sgn_expectation ρ hρ
          · rw [ite_eq_right haS]
            calc
              (∑ b : Bool, g a b) =
                  ∑ b : Bool, ((PCP.FDist.noiseBit ρ hρ).p b : ℝ) := by
                    simp [g, haS]
              _ = 1 := by
                    exact_mod_cast (PCP.FDist.noiseBit ρ hρ).mass_one
    _ = (1 - 2 * (ρ : ℝ)) ^ S.card := by
          rw [← Finset.prod_filter]
          simp [Finset.prod_const]

theorem cube_avg_const (c : ℝ) :
    Boolean.Cube.avg (ι := α) (fun _ : BoolCube α => c) = c := by
  unfold Boolean.Cube.avg
  rw [Finset.sum_const]
  rw [Finset.card_univ]
  rw [nsmul_eq_mul]
  have hcard : (Fintype.card (BoolCube α) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard]

/-- Uniform cube average commutes with finite sums. -/
theorem cube_avg_sum {γ : Type*} [Fintype γ] (F : γ → BoolCube α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x : BoolCube α => ∑ i : γ, F i x) =
      ∑ i : γ, Boolean.Cube.avg (ι := α) (F i) := by
  unfold Boolean.Cube.avg
  calc
    (1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, ∑ i : γ, F i x)
        = ∑ x : BoolCube α, ∑ i : γ, (1 / ↑(Fintype.card (Boolean.Cube.Ω α))) * F i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.mul_sum]
    _ = ∑ i : γ, ∑ x : BoolCube α, (1 / ↑(Fintype.card (Boolean.Cube.Ω α))) * F i x := by
          rw [Finset.sum_comm]
    _ = ∑ i : γ, 1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, F i x := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Finset.mul_sum]

/-- Pull a constant out of the left side of a uniform cube average. -/
theorem cube_avg_const_mul (c : ℝ) (f : BoolCube α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x => c * f x) = c * Boolean.Cube.avg (ι := α) f := by
  unfold Boolean.Cube.avg
  calc
    (1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, c * f x)
        = 1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * (c * ∑ x : BoolCube α, f x) := by
          congr 1
          rw [Finset.mul_sum]
    _ = c * (1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, f x) := by
          ring

/-- Pull a constant out of the right side of a uniform cube average. -/
theorem cube_avg_mul_const (c : ℝ) (f : BoolCube α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x => f x * c) = Boolean.Cube.avg (ι := α) f * c := by
  unfold Boolean.Cube.avg
  calc
    (1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, f x * c)
        = 1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ((∑ x : BoolCube α, f x) * c) := by
          congr 1
          rw [Finset.sum_mul]
    _ = (1 / ↑(Fintype.card (Boolean.Cube.Ω α)) * ∑ x : BoolCube α, f x) * c := by
          ring

/-- A Fourier coefficient is the average of `f` multiplied by the corresponding character. -/
theorem cube_avg_mul_chi_eq_fhat (f : BoolCube α → ℝ) (S : Finset α) :
    Boolean.Cube.avg (ι := α) (fun x => f x * Boolean.Cube.χ S x) = Boolean.Cube.fhat f S :=
  rfl

theorem cube_avg_chi_eq_zero_of_nonempty (S : Finset α) (hS : S.Nonempty) :
    Boolean.Cube.avg (ι := α) (fun x : BoolCube α => Boolean.Cube.χ S x) = 0 := by
  have hne : (∅ : Finset α) ≠ S := by
    intro h
    rw [← h] at hS
    simp at hS
  have h := Boolean.Cube.χ_orthonormal (A := (∅ : Finset α)) (B := S)
  simpa [hne] using h

omit [Fintype α] [DecidableEq α] in
theorem signEval_sq (f : BoolCube α → Bool) (x : BoolCube α) :
    BoolCube.signEval f x ^ 2 = 1 := by
  unfold BoolCube.signEval
  cases f x <;> norm_num [Boolean.Cube.sgn]

/-- Parseval specialized to Boolean sign-valued long-code functions. -/
theorem signEval_parseval (f : BoolCube α → Bool) :
    (∑ S : Finset α, Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2) = 1 := by
  rw [Boolean.Cube.parseval_coeffs]
  unfold Boolean.Cube.ip
  have hpoint :
      (fun x : BoolCube α => BoolCube.signEval f x * BoolCube.signEval f x)
        = fun _ : BoolCube α => (1 : ℝ) := by
    funext x
    have hs := signEval_sq (α := α) f x
    simpa [sq] using hs
  rw [hpoint]
  exact cube_avg_const (α := α) 1

/-- A folded long code `f` (one with `f(-x) = ¬f(x)`) has `f̂(S) = 0` whenever `|S|` is even. -/
theorem folded_fhat_eq_zero_of_even
    {f : BoolCube α → Bool} (hf : BoolCube.Folded f)
    {S : Finset α} (hS : Even S.card) :
    Boolean.Cube.fhat (BoolCube.signEval f) S = 0 := by
  classical
  let g : BoolCube α → ℝ := fun x => BoolCube.signEval f x * Boolean.Cube.χ S x
  let s : ℝ := ∑ x : BoolCube α, g x
  have hreindex : (∑ x : BoolCube α, g (BoolCube.neg x)) = s := by
    simpa [s] using sum_comp_neg (α := α) g
  have hneg_point : ∀ x : BoolCube α, g (BoolCube.neg x) = -g x := by
    intro x
    rw [show g (BoolCube.neg x) =
        BoolCube.signEval f (BoolCube.neg x) * Boolean.Cube.χ S (BoolCube.neg x) by rfl]
    rw [BoolCube.folded_signEval_neg hf x, chi_neg_of_even S x hS]
    ring
  have hneg_sum : (∑ x : BoolCube α, g (BoolCube.neg x)) = -s := by
    calc
      (∑ x : BoolCube α, g (BoolCube.neg x))
          = ∑ x : BoolCube α, -g x := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            exact hneg_point x
      _ = -s := by
            simp [s]
  have hs_zero : s = 0 := by
    linarith
  unfold Boolean.Cube.fhat Boolean.Cube.ip Boolean.Cube.avg
  change (1 : ℝ) / Fintype.card (BoolCube α) * s = 0
  rw [hs_zero, mul_zero]

theorem folded_fhat_empty_eq_zero {f : BoolCube α → Bool} (hf : BoolCube.Folded f) :
    Boolean.Cube.fhat (BoolCube.signEval f) (∅ : Finset α) = 0 :=
  folded_fhat_eq_zero_of_even (α := α) hf (by simp)

/-- The Fourier decoding weight of a label `a`: `∑_{S ∋ a} f̂(S)² / |S|`, the probability of `a`
when one picks a set `S` with probability `f̂(S)²` and then a uniform element of `S`. -/
def decodedLabelMass (f : BoolCube α → Bool) (a : α) : ℝ :=
  ∑ S : Finset α,
    if a ∈ S then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) else 0

theorem decodedLabelMass_nonneg (f : BoolCube α → Bool) (a : α) :
    0 ≤ decodedLabelMass f a := by
  classical
  unfold decodedLabelMass
  refine Finset.sum_nonneg ?_
  intro S _hS
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    have hden : 0 ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.zero_le S.card
    exact div_nonneg (sq_nonneg _) hden
  · simp [ha]

theorem sum_decodedLabelMass_eq_sum_nonempty (f : BoolCube α → Bool) :
    (∑ a : α, decodedLabelMass f a) =
      ∑ S : Finset α,
        if S.Nonempty then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 else 0 := by
  classical
  unfold decodedLabelMass
  calc
    (∑ a : α,
        ∑ S : Finset α,
          if a ∈ S then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) else 0)
        =
        ∑ S : Finset α,
          ∑ a : α,
            if a ∈ S then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ S : Finset α,
          if S.Nonempty then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          by_cases hSnonempty : S.Nonempty
          · have hcard_ne : (S.card : ℝ) ≠ 0 := by
              exact_mod_cast (Finset.card_ne_zero.mpr hSnonempty)
            calc
              (∑ a : α,
                  if a ∈ S then
                    Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ)
                  else 0)
                  =
                  ∑ a ∈ (Finset.univ.filter fun a : α => a ∈ S),
                    Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) := by
                    rw [Finset.sum_filter]
              _ =
                  ∑ a ∈ S,
                    Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) := by
                    refine Finset.sum_congr ?_ ?_
                    · ext a
                      simp
                    · intro a _ha
                      rfl
              _ =
                  (S.card : ℝ) *
                    (Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ)) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
              _ = Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 := by
                    field_simp [hcard_ne]
              _ =
                  if S.Nonempty then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 else 0 := by
                    simp [hSnonempty]
          · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSnonempty
            simp [hSempty]

/-- For a folded long code the decoding weights sum to `1` (folding removes the empty set's
coefficient, and Parseval gives total mass `1`). -/
theorem sum_decodedLabelMass_eq_one
    {f : BoolCube α → Bool} (hf : BoolCube.Folded f) :
    (∑ a : α, decodedLabelMass f a) = 1 := by
  classical
  rw [sum_decodedLabelMass_eq_sum_nonempty]
  calc
    (∑ S : Finset α,
        if S.Nonempty then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 else 0)
        = ∑ S : Finset α, Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          by_cases hSnonempty : S.Nonempty
          · simp [hSnonempty]
          · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSnonempty
            simp [hSempty, folded_fhat_empty_eq_zero (α := α) hf]
    _ = 1 := signEval_parseval (α := α) f

/-- The Fourier decoding distribution attached to a folded Boolean long code. -/
def decodedLabelDist (f : BoolCube α → Bool) (hf : BoolCube.Folded f) :
    Probability.FDist α where
  p := fun a => NNReal.mk (decodedLabelMass f a) (decodedLabelMass_nonneg f a)
  mass_one := by
    have hmass : (∑ a : α, decodedLabelMass f a) = 1 :=
      sum_decodedLabelMass_eq_one (α := α) hf
    rw [← NNReal.coe_inj]
    rw [NNReal.coe_sum]
    exact hmass

@[simp]
theorem decodedLabelDist_apply
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f) (a : α) :
    (((decodedLabelDist f hf).p a : NNReal) : ℝ) = decodedLabelMass f a :=
  rfl

variable [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- `χ_S(y ∘ π) = χ_{π(S)}(y)`: pulling back along a projection sends a character to the character
of the parity image. -/
theorem chi_pullback_parityImage (π : β → α) (S : Finset β) (y : BoolCube α) :
    Boolean.Cube.χ S (BoolCube.pullback π y) = Boolean.Cube.χ (parityImage π S) y := by
  classical
  unfold Boolean.Cube.χ BoolCube.pullback parityImage
  calc
    (∏ b ∈ S, Boolean.Cube.sgn (y (π b)))
        =
        ∏ a ∈ (Finset.univ : Finset α),
          ∏ b ∈ S with π b = a, Boolean.Cube.sgn (y a) := by
          symm
          simpa using
            (Finset.prod_fiberwise_eq_prod_filter'
              (s := S) (t := (Finset.univ : Finset α)) (g := π)
              (f := fun a => Boolean.Cube.sgn (y a))).trans (by simp)
    _ =
        ∏ a ∈ (Finset.univ : Finset α),
          Boolean.Cube.sgn (y a) ^ (S.filter fun b => π b = a).card := by
          refine Finset.prod_congr rfl ?_
          intro a _ha
          simp [Finset.prod_const]
    _ =
        ∏ a ∈ (Finset.univ : Finset α),
          if Odd ((S.filter fun b => π b = a).card) then Boolean.Cube.sgn (y a) else 1 := by
          refine Finset.prod_congr rfl ?_
          intro a _ha
          rw [sgn_pow_card_eq_if_odd]
    _ =
        ∏ a ∈ (Finset.univ.filter fun a : α =>
          Odd ((S.filter fun b => π b = a).card)), Boolean.Cube.sgn (y a) := by
          rw [Finset.prod_filter]

omit [Fintype β] [DecidableEq β] in
/-- `χ_S(x · (y ∘ π) · z) = χ_S(x) · χ_{π(S)}(y) · χ_S(z)`, where `π(S)` is the parity image. -/
theorem chi_mul_pullback_mul
    (π : β → α) (S : Finset β) (x : BoolCube β) (y : BoolCube α) (z : BoolCube β) :
    Boolean.Cube.χ S (BoolCube.mul (BoolCube.mul x (BoolCube.pullback π y)) z) =
      Boolean.Cube.χ S x * Boolean.Cube.χ (parityImage π S) y * Boolean.Cube.χ S z := by
  rw [chi_mul_cube_three, chi_pullback_parityImage]

/-- Fourier expansion of `f` at the third query `x · (y ∘ π) · z`. -/
theorem fourier_expand_mul_pullback_mul
    (π : β → α) (f : BoolCube β → ℝ)
    (x : BoolCube β) (y : BoolCube α) (z : BoolCube β) :
    f (BoolCube.mul (BoolCube.mul x (BoolCube.pullback π y)) z) =
      ∑ S : Finset β,
        Boolean.Cube.fhat f S * Boolean.Cube.χ S x * Boolean.Cube.χ (parityImage π S) y * Boolean.Cube.χ S z := by
  have h := congrFun (Boolean.Cube.fourier_expand f)
    (BoolCube.mul (BoolCube.mul x (BoolCube.pullback π y)) z)
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro S _hS
  rw [chi_mul_pullback_mul]
  ring

omit [Fintype β] [DecidableEq β] in
/-- Every element of the parity image `π(S)` is `π b` for some `b ∈ S`. -/
theorem exists_mem_of_mem_parityImage
    (π : β → α) (S : Finset β) {a : α} (ha : a ∈ parityImage π S) :
    ∃ b, b ∈ S ∧ π b = a := by
  rw [mem_parityImage_iff] at ha
  by_contra h
  have hzero : (S.filter fun b => π b = a).card = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro b hbS hbπ
    exact h ⟨b, hbS, hbπ⟩
  rw [hzero] at ha
  norm_num at ha

omit [Fintype β] [DecidableEq β] in
/-- An odd-size Fourier set has nonempty parity image under any projection. -/
theorem parityImage_nonempty_of_odd
    (π : β → α) (S : Finset β) (hS : Odd S.card) :
    (parityImage π S).Nonempty := by
  classical
  by_contra hnone
  have hempty : parityImage π S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
  have hfiber_even : ∀ a : α, Even ((S.filter fun b => π b = a).card) := by
    intro a
    have ha : a ∉ parityImage π S := by
      simp [hempty]
    rw [mem_parityImage_iff] at ha
    exact Nat.not_odd_iff_even.mp ha
  have hsum_even : Even (∑ a : α, (S.filter fun b => π b = a).card) := by
    refine Finset.induction_on (Finset.univ : Finset α) ?base ?step
    · simp
    · intro a s has ih
      rw [Finset.sum_insert has]
      rw [Nat.even_add]
      exact ⟨fun _ => ih, fun _ => hfiber_even a⟩
  have hcard : S.card = ∑ a : α, (S.filter fun b => π b = a).card := by
    simpa using
      (Finset.card_eq_sum_card_fiberwise (f := π) (s := S) (t := (Finset.univ : Finset α))
        (by intro b _hb; simp))
  have hS_even : Even S.card := by
    rw [hcard]
    exact hsum_even
  exact (Nat.not_odd_iff_even.mpr hS_even) hS

omit [Fintype β] [DecidableEq β] in
/-- The parity image cannot contain more coordinates than the original Fourier set. -/
theorem parityImage_card_le (π : β → α) (S : Finset β) :
    (parityImage π S).card ≤ S.card := by
  classical
  calc
    (parityImage π S).card ≤ (S.image π).card := by
      refine Finset.card_le_card ?_
      intro a ha
      rcases exists_mem_of_mem_parityImage π S ha with ⟨b, hbS, hbπ⟩
      exact Finset.mem_image.mpr ⟨b, hbS, hbπ⟩
    _ ≤ S.card := Finset.card_image_le

omit [Fintype β] [DecidableEq β] in
/-- Odd-size Fourier sets have parity image of positive cardinality. -/
theorem parityImage_card_pos_of_odd (π : β → α) (S : Finset β) (hS : Odd S.card) :
    0 < (parityImage π S).card :=
  Finset.card_pos.mpr (parityImage_nonempty_of_odd π S hS)

omit [Fintype α] [Fintype β] [DecidableEq β] in
/-- Probability that independent uniform labels from `T` and `S` satisfy `a = π b`. -/
def projectionHitFraction (π : β → α) (T : Finset α) (S : Finset β) : ℝ :=
  ∑ b ∈ S, if π b ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem projectionHitFraction_eq_card (π : β → α) (T : Finset α) (S : Finset β) :
    projectionHitFraction π T S =
      ((S.filter fun b => π b ∈ T).card : ℝ) *
        ((1 / (T.card : ℝ)) * (1 / (S.card : ℝ))) := by
  classical
  unfold projectionHitFraction
  calc
    (∑ b ∈ S, if π b ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0)
        = ∑ b ∈ (S.filter fun b => π b ∈ T),
            (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) := by
          rw [← Finset.sum_filter]
    _ = ((S.filter fun b => π b ∈ T).card : ℝ) *
        ((1 / (T.card : ℝ)) * (1 / (S.card : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem projectionHitFraction_nonneg (π : β → α) (T : Finset α) (S : Finset β) :
    0 ≤ projectionHitFraction π T S := by
  classical
  unfold projectionHitFraction
  refine Finset.sum_nonneg ?_
  intro b _hb
  by_cases hbT : π b ∈ T
  · simp only [hbT, ↓reduceIte]
    exact mul_nonneg (one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le T.card))
      (one_div_nonneg.mpr (by exact_mod_cast Nat.zero_le S.card))
  · simp [hbT]

omit [Fintype β] [DecidableEq β] in
theorem parityImage_card_le_hit_count (π : β → α) (S : Finset β) :
    (parityImage π S).card ≤ (S.filter fun b => π b ∈ parityImage π S).card := by
  classical
  calc
    (parityImage π S).card ≤ ((S.filter fun b => π b ∈ parityImage π S).image π).card := by
      refine Finset.card_le_card ?_
      intro a ha
      rcases exists_mem_of_mem_parityImage π S ha with ⟨b, hbS, hbπ⟩
      have hbT : π b ∈ parityImage π S := by
        simpa [hbπ] using ha
      refine Finset.mem_image.mpr ?_
      refine ⟨b, ?_, hbπ⟩
      exact Finset.mem_filter.mpr ⟨hbS, hbT⟩
    _ ≤ (S.filter fun b => π b ∈ parityImage π S).card := Finset.card_image_le

omit [Fintype β] [DecidableEq β] in
theorem projectionHitFraction_parityImage_ge_inv_card
    (π : β → α) (S : Finset β) (hS : Odd S.card) :
    1 / (S.card : ℝ) ≤ projectionHitFraction π (parityImage π S) S := by
  classical
  rw [projectionHitFraction_eq_card]
  let T := parityImage π S
  let m : ℝ := ((S.filter fun b => π b ∈ T).card : ℝ)
  let t : ℝ := (T.card : ℝ)
  let s : ℝ := (S.card : ℝ)
  have ht_pos_nat : 0 < T.card := by
    exact parityImage_card_pos_of_odd π S hS
  have hs_pos_nat : 0 < S.card := Nat.pos_of_ne_zero (by
    intro hzero
    rw [hzero] at hS
    norm_num at hS)
  have hle_nat : T.card ≤ (S.filter fun b => π b ∈ T).card := by
    simpa [T] using parityImage_card_le_hit_count π S
  have ht_pos : 0 < t := by
    simpa [t] using (show (0 : ℝ) < (T.card : ℝ) by exact_mod_cast ht_pos_nat)
  have hs_pos : 0 < s := by
    simpa [s] using (show (0 : ℝ) < (S.card : ℝ) by exact_mod_cast hs_pos_nat)
  have hle : t ≤ m := by
    simpa [t, m] using
      (show (T.card : ℝ) ≤ ((S.filter fun b => π b ∈ T).card : ℝ) by
        exact_mod_cast hle_nat)
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  change 1 / s ≤ m * ((1 / t) * (1 / s))
  field_simp [ht_ne, hs_ne]
  nlinarith [hle, ht_pos, hs_pos]

/-- Contribution of one left Fourier set and one right Fourier set to decoded edge satisfaction. -/
theorem fourierPairContribution_eq
    (π : β → α) (F G : ℝ) (T : Finset α) (S : Finset β) :
    (∑ ab : α × β,
      (if ab.1 ∈ T then F / (T.card : ℝ) else 0) *
        (if ab.2 ∈ S then G / (S.card : ℝ) else 0) *
          (if ab.1 = π ab.2 then (1 : ℝ) else 0)) =
      F * G * projectionHitFraction π T S := by
  classical
  unfold projectionHitFraction
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : α, ∑ b : β,
      (if a ∈ T then F / (T.card : ℝ) else 0) *
        (if b ∈ S then G / (S.card : ℝ) else 0) *
          (if a = π b then (1 : ℝ) else 0))
        = ∑ b : β, ∑ a : α,
      (if a ∈ T then F / (T.card : ℝ) else 0) *
        (if b ∈ S then G / (S.card : ℝ) else 0) *
          (if a = π b then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ b : β,
        if b ∈ S then if π b ∈ T then F / (T.card : ℝ) * (G / (S.card : ℝ)) else 0
        else 0 := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          by_cases hbS : b ∈ S
          · by_cases hπ : π b ∈ T
            · calc
                (∑ a : α,
                  (if a ∈ T then F / (T.card : ℝ) else 0) *
                    (if b ∈ S then G / (S.card : ℝ) else 0) *
                    if a = π b then (1 : ℝ) else 0)
                    = ∑ a : α,
                      (if a ∈ T then F / (T.card : ℝ) else 0) * (G / (S.card : ℝ)) *
                        if a = π b then (1 : ℝ) else 0 := by
                      refine Finset.sum_congr rfl ?_
                      intro a _ha
                      simp [hbS]
                _ =
                  ∑ a : α,
                    (if a ∈ T then F / (T.card : ℝ) else 0) * (G / (S.card : ℝ)) *
                      if a = π b then (1 : ℝ) else 0 := rfl
                _ =
                  ∑ a : α,
                    if a = π b then F / (T.card : ℝ) * (G / (S.card : ℝ)) else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro a _ha
                    by_cases haeq : a = π b <;> simp [haeq, hπ]
                _ = F / (T.card : ℝ) * (G / (S.card : ℝ)) := by
                      simp
                _ = if b ∈ S then
                      if π b ∈ T then F / (T.card : ℝ) * (G / (S.card : ℝ)) else 0
                    else 0 := by
                      simp [hbS, hπ]
            · calc
                (∑ a : α,
                  (if a ∈ T then F / (T.card : ℝ) else 0) *
                    (if b ∈ S then G / (S.card : ℝ) else 0) *
                    if a = π b then (1 : ℝ) else 0)
                    = ∑ a : α,
                      (if a ∈ T then F / (T.card : ℝ) else 0) * (G / (S.card : ℝ)) *
                        if a = π b then (1 : ℝ) else 0 := by
                      refine Finset.sum_congr rfl ?_
                      intro a _ha
                      simp [hbS]
                _ = 0 := by
                      refine Finset.sum_eq_zero ?_
                      intro a _ha
                      by_cases haeq : a = π b <;> simp [haeq, hπ]
                _ = if b ∈ S then
                      if π b ∈ T then F / (T.card : ℝ) * (G / (S.card : ℝ)) else 0
                    else 0 := by
                      simp [hbS, hπ]
          · simp [hbS]
    _ = F * G *
        (∑ b ∈ S, if π b ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0) := by
          rw [← Finset.sum_filter]
          calc
            (∑ x ∈ (Finset.univ.filter fun b => b ∈ S),
                if π x ∈ T then F / (T.card : ℝ) * (G / (S.card : ℝ)) else 0)
                = ∑ x ∈ (Finset.univ.filter fun b => b ∈ S),
                    F * G *
                      (if π x ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0) := by
                    refine Finset.sum_congr rfl ?_
                    intro b _hb
                    by_cases hπ : π b ∈ T
                    · simp [hπ]
                      ring
                    · simp [hπ]
            _ = F * G * ∑ x ∈ (Finset.univ.filter fun b => b ∈ S),
                    if π x ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0 := by
                    rw [Finset.mul_sum]
            _ = F * G *
                ∑ b ∈ S, if π b ∈ T then (1 / (T.card : ℝ)) * (1 / (S.card : ℝ)) else 0 := by
                    congr 1
                    refine Finset.sum_congr ?_ ?_
                    · ext b
                      simp
                    · intro b _hb
                      rfl

/-- Satisfaction probability of one projection edge after independently Fourier-decoding the
left and right folded long codes.  The orientation follows this library's projection games:
`a = π b`. -/
def decodedEdgeSatisfaction
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) : ℝ :=
  ((decodedLabelDist f hf).prod (decodedLabelDist g hg)).prob fun ab => ab.1 = π ab.2

theorem decodedEdgeSatisfaction_nonneg
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) :
    0 ≤ decodedEdgeSatisfaction π f hf g hg := by
  classical
  exact ((decodedLabelDist f hf).prod (decodedLabelDist g hg)).prob_nonneg _

theorem decodedEdgeSatisfaction_le_one
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) :
    decodedEdgeSatisfaction π f hf g hg ≤ 1 := by
  classical
  exact ((decodedLabelDist f hf).prod (decodedLabelDist g hg)).prob_le_one _

/-- Expanded finite-sum form of decoded edge satisfaction. -/
theorem decodedEdgeSatisfaction_eq_sum
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) :
    decodedEdgeSatisfaction π f hf g hg =
      ∑ ab : α × β,
        decodedLabelMass f ab.1 * decodedLabelMass g ab.2 *
          if ab.1 = π ab.2 then (1 : ℝ) else 0 := by
  classical
  unfold decodedEdgeSatisfaction Probability.FDist.prob
    Probability.FDist.probNNReal
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro ab _hab
  rw [Probability.FDist.prod_apply]
  by_cases h : ab.1 = π ab.2
  · simp [h]
  · simp [h]

/-- Decoded edge satisfaction expanded over the two Fourier-decoding set choices. -/
theorem decodedEdgeSatisfaction_eq_fourierSetSum
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) :
    decodedEdgeSatisfaction π f hf g hg =
      ∑ T : Finset α, ∑ S : Finset β,
        Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
  classical
  rw [decodedEdgeSatisfaction_eq_sum]
  unfold decodedLabelMass
  calc
    (∑ ab : α × β,
        (∑ S : Finset α,
          if ab.1 ∈ S then Boolean.Cube.fhat (BoolCube.signEval f) S ^ 2 / (S.card : ℝ) else 0) *
          (∑ S : Finset β,
            if ab.2 ∈ S then Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 / (S.card : ℝ) else 0) *
            if ab.1 = π ab.2 then (1 : ℝ) else 0)
        = ∑ ab : α × β, ∑ T : Finset α, ∑ S : Finset β,
            (if ab.1 ∈ T then Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 / (T.card : ℝ)
              else 0) *
              (if ab.2 ∈ S then Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 / (S.card : ℝ)
                else 0) *
                (if ab.1 = π ab.2 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro ab _hab
          rw [Finset.sum_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (Finset α)) = Finset.univ) ?_
          intro T _hT
          rw [Finset.mul_sum]
          rw [Finset.sum_mul]
    _ = ∑ T : Finset α, ∑ S : Finset β, ∑ ab : α × β,
            (if ab.1 ∈ T then Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 / (T.card : ℝ)
              else 0) *
              (if ab.2 ∈ S then Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 / (S.card : ℝ)
                else 0) *
                (if ab.1 = π ab.2 then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro T _hT
          rw [Finset.sum_comm]
    _ = ∑ T : Finset α, ∑ S : Finset β,
        Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
          refine Finset.sum_congr rfl ?_
          intro T _hT
          refine Finset.sum_congr rfl ?_
          intro S _hS
          rw [fourierPairContribution_eq]

/-- Lower bound on decoded edge satisfaction: keeping only the pairs `(π(S), S)` with `|S|` odd,
`∑_{|S| odd} ĝ(S)² f̂(π(S))² / |S| ≤ decodedEdgeSatisfaction π f hf g hg`. -/
theorem decodedEdgeSatisfaction_ge_parityImage_oddSum
    (π : β → α)
    (f : BoolCube α → Bool) (hf : BoolCube.Folded f)
    (g : BoolCube β → Bool) (hg : BoolCube.Folded g) :
    (∑ S : Finset β,
      if Odd S.card then
        Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval f) (parityImage π S) ^ 2 / (S.card : ℝ)
      else 0) ≤ decodedEdgeSatisfaction π f hf g hg := by
  classical
  rw [decodedEdgeSatisfaction_eq_fourierSetSum]
  calc
    (∑ S : Finset β,
      if Odd S.card then
        Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval f) (parityImage π S) ^ 2 / (S.card : ℝ)
      else 0)
        ≤ ∑ S : Finset β, ∑ T : Finset α,
            Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
              Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
          refine Finset.sum_le_sum ?_
          intro S _hS
          by_cases hodd : Odd S.card
          · simp only [hodd, ↓reduceIte]
            let T := parityImage π S
            have hterm_nonneg : ∀ U ∈ (Finset.univ : Finset (Finset α)),
                0 ≤ Boolean.Cube.fhat (BoolCube.signEval f) U ^ 2 *
                  Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π U S := by
              intro U _hU
              exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                (projectionHitFraction_nonneg π U S)
            have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ T)
            have hhit := projectionHitFraction_parityImage_ge_inv_card π S hodd
            have hcoef_nonneg : 0 ≤ Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
                Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 := by
              exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
            have hterm_lower :
                Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
                    Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 / (S.card : ℝ) ≤
                  Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
                    Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
              calc
                Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
                    Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 / (S.card : ℝ)
                    = (Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
                        Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2) * (1 / (S.card : ℝ)) := by
                      ring
                _ ≤ (Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 *
                        Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2) * projectionHitFraction π T S := by
                      exact mul_le_mul_of_nonneg_left hhit hcoef_nonneg
                _ = Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
                    Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
                      ring
            exact le_trans hterm_lower hsingle
          · simp only [hodd, ↓reduceIte]
            refine Finset.sum_nonneg ?_
            intro T _hT
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (projectionHitFraction_nonneg π T S)
    _ = ∑ T : Finset α, ∑ S : Finset β,
        Boolean.Cube.fhat (BoolCube.signEval f) T ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval g) S ^ 2 * projectionHitFraction π T S := by
          rw [Finset.sum_comm]

end Fourier

end

end PCP.Hastad
