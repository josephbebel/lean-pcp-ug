import PCP.BSVW03.Basic

/-!
# BSVW §3.2 — Derandomized Affineness Testing

This file sets up the *definitions* underlying §3.2 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

The derandomized affineness test (§3.2), a derandomization of the Blum–Luby–Rubinfeld (BLR)
linearity test, is:

> **Derandomized AffTest`_S^f`**: choose `x ∈ Z_p^m` uniformly at random, and `y ∈ S` uniformly
> at random; accept if `f(x) f(y) = f(x+y) f(0)`.

Theorem 3.5 (§3.2), the "Derandomized Linearity Analysis", states that if `S` is `ε`-biased and
`f` preserves scalar multiplication, then a high acceptance probability for this test forces some
Fourier coefficient of `f` to be large (hence `f` is close to affine). That theorem is proved in
`PCP.BSVW03.AffineTestSoundness`, and the Fourier expansion Lemma 3.6 (§3.3) it rests on in
`PCP.BSVW03.AffineTestFourier`. This file sets up the definitions those proofs use, and compares
them with the full-cube (`S = Z_p^m`) BLR test of `PCP.HastadWigderson.ZpGraphTest`.

## Main definitions

* `zpDerandBLRTerm f a S`: the paper's character term `T_a` (the analogue of `zpBLRTerm`) with
  the `y` sample restricted to `S`, i.e. the `a`-twisted acceptance indicator of Derandomized
  AffTest`_S^f`, written additively as `𝔼_{x, y ∈ S} ψ(a · (f(x) + f(y) − f(x+y)))`.
* `zpDerandAffAcceptance f S`: the acceptance probability of Derandomized AffTest`_S^f` itself,
  `(1/p) · ∑_a T_a`.
* `IsZpAffine f`: the paper's affineness condition `f(x) f(y) = f(x+y) f(0)` for all `x, y`,
  written additively.

## Main results

* `zpDerandBLRTerm_eq_zpBLRTerm`, `zpDerandAffAcceptance_eq_zpBLRAcceptance`: taking the sample
  space `Y := ZpCube p m` and `S := id` recovers exactly the full-cube definitions
  `zpBLRTerm` / `zpBLRAcceptance`, so the derandomized definitions generalize the full-cube ones
  (with the same addition idiom `f (fun i => _ i + _ i)`).
* `zpDerandBLRTerm_eq_of_isZpAffine`: for `f` affine and `Y` nonempty, every character term equals
  the constant `ψ(a · f 0)`, whatever `S` is; this matches the paper's use of
  `f(x) f(y) (f(x+y))⁻¹` in the *normalized* case (`f(0) = 1`, additively `f 0 = 0`).
* `zpDerandAffAcceptance_eq_one_of_isZpAffine`: perfect completeness (§3.2). If `f` is affine
  with `f 0 = 0` (the normalization "wlog `f(0) = 1`" of §3.3, also assumed by
  `zpBLRTerm`/`zpBLRAcceptance`), then `zpDerandAffAcceptance f S = 1` for every sample set `S`.
-/

namespace PCP.BSVW03
section

open PCP.HastadWigderson.ZpGraphTest
open PCP (complexAvg)
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-! ## The derandomized BLR character term `T_a^S` and acceptance probability -/

section Defs

variable {Y : Type*} [Fintype Y]

/-- The paper's derandomized BLR character term `T_a` (§3.2), with the `y` sample
restricted to a family `S : Y → ZpCube p m` instead of ranging over the whole cube:
`T_a(f) := 𝔼_{x ∈ ZpCube p m, s ∈ Y} ψ(a · (f(x) + f(S s) − f(x + S s)))`.

This is exactly `zpBLRTerm` (`PCP.HastadWigderson.ZpGraphTest.zpBLRTerm`) with the
second sample restricted from all of `ZpCube p m` to the image of `S`; see
`zpDerandBLRTerm_eq_zpBLRTerm` for the precise sense in which it generalizes `zpBLRTerm`. -/
def zpDerandBLRTerm (f : ZpCube p m → ZMod p) (a : ZMod p) (S : Y → ZpCube p m) : ℂ :=
  complexAvg (fun s : ZpCube p m × Y =>
    psi p (a * (f s.1 + f (S s.2) - f (fun i => s.1 i + S s.2 i))))

/-- The acceptance probability of Derandomized AffTest`_S^f` (§3.2), as the
`(1/p) · ∑_a T_a` expansion (the derandomized analogue of `zpBLRAcceptance_eq_sum`). -/
def zpDerandAffAcceptance (f : ZpCube p m → ZMod p) (S : Y → ZpCube p m) : ℂ :=
  (1 / (Fintype.card (ZMod p) : ℂ)) * ∑ a : ZMod p, zpDerandBLRTerm f a S

/-- `zpDerandAffAcceptance` unfolds to its `(1/p) · ∑_a T_a` expansion, the derandomized
analogue of `zpBLRAcceptance_eq_sum`. -/
theorem zpDerandAffAcceptance_eq_sum (f : ZpCube p m → ZMod p) (S : Y → ZpCube p m) :
    zpDerandAffAcceptance f S =
      (1 / (Fintype.card (ZMod p) : ℂ)) * ∑ a : ZMod p, zpDerandBLRTerm f a S := rfl

/-- The `a = 0` derandomized character term is exactly `1`, mirroring `zpBLRTerm_zero`. -/
theorem zpDerandBLRTerm_zero [Nonempty Y] (f : ZpCube p m → ZMod p) (S : Y → ZpCube p m) :
    zpDerandBLRTerm f 0 S = 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold zpDerandBLRTerm complexAvg
  have h_eq :
      (fun s : ZpCube p m × Y =>
        psi p (0 * (f s.1 + f (S s.2) - f (fun i => s.1 i + S s.2 i)))) =
        fun _ : ZpCube p m × Y => (1 : ℂ) := by
    funext s
    rw [zero_mul]
    simp [AddChar.map_zero_eq_one]
  rw [h_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h_card_ne : (Fintype.card (ZpCube p m × Y) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p m × Y) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

end Defs

/-! ## Perfect completeness for affine `f` -/

/-- The paper's affineness condition (§3.1, `f(x) f(y) = f(x+y) f(0)`), written
additively for `f : ZpCube p m → ZMod p`. -/
def IsZpAffine (f : ZpCube p m → ZMod p) : Prop :=
  ∀ x y : ZpCube p m, f x + f y = f (fun i => x i + y i) + f 0

section Completeness

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- For `f` affine, every derandomized character term equals the constant `ψ(a · f 0)`, whatever
`S` is (with `Y` nonempty): the character argument `f(x) + f(y) − f(x+y)` is `f 0` for every
`x, y`, by `IsZpAffine`. -/
theorem zpDerandBLRTerm_eq_of_isZpAffine {f : ZpCube p m → ZMod p} (hf : IsZpAffine f)
    (a : ZMod p) (S : Y → ZpCube p m) :
    zpDerandBLRTerm f a S = psi p (a * f 0) := by
  classical
  unfold zpDerandBLRTerm complexAvg
  have h_const : ∀ s : ZpCube p m × Y,
      psi p (a * (f s.1 + f (S s.2) - f (fun i => s.1 i + S s.2 i))) = psi p (a * f 0) := by
    intro s
    have h_arg : f s.1 + f (S s.2) - f (fun i => s.1 i + S s.2 i) = f 0 := by
      have h := hf s.1 (S s.2)
      linear_combination h
    rw [h_arg]
  rw [Finset.sum_congr rfl (fun s _ => h_const s)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_card_ne : (Fintype.card (ZpCube p m × Y) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZpCube p m × Y) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

/-- If, in addition, `f 0 = 0` (the normalization "wlog `f(0) = 1`" of §3.3, also assumed by
`zpBLRTerm`/`zpBLRAcceptance`), every derandomized character term is exactly `1`. -/
theorem zpDerandBLRTerm_eq_one_of_isZpAffine {f : ZpCube p m → ZMod p} (hf : IsZpAffine f)
    (hf0 : f 0 = 0) (a : ZMod p) (S : Y → ZpCube p m) :
    zpDerandBLRTerm f a S = 1 := by
  rw [zpDerandBLRTerm_eq_of_isZpAffine hf a S, hf0, mul_zero, AddChar.map_zero_eq_one]

/-- **Perfect completeness** (§3.2): "It is easy to see that if `f` is affine then for
any `S`, the acceptance probability of the derandomized test is 1." For `f` affine with
`f 0 = 0`, `zpDerandAffAcceptance f S = 1` for every sample set `S`. -/
theorem zpDerandAffAcceptance_eq_one_of_isZpAffine {f : ZpCube p m → ZMod p} (hf : IsZpAffine f)
    (hf0 : f 0 = 0) (S : Y → ZpCube p m) :
    zpDerandAffAcceptance f S = 1 := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold zpDerandAffAcceptance
  rw [Finset.sum_congr rfl (fun a _ => zpDerandBLRTerm_eq_one_of_isZpAffine hf hf0 a S)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h_card_ne : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    exact_mod_cast h.ne'
  field_simp

end Completeness

/-! ## The derandomized test with `S = id` on `Y := ZpCube p m` is the full-cube BLR test -/

/-- Taking the sample space `Y := ZpCube p m` and `S := id`, the derandomized character term is
exactly `zpBLRTerm`. -/
theorem zpDerandBLRTerm_eq_zpBLRTerm (f : ZpCube p m → ZMod p) (a : ZMod p) :
    zpDerandBLRTerm f a (id : ZpCube p m → ZpCube p m) = zpBLRTerm f a := by
  unfold zpDerandBLRTerm zpBLRTerm complexAvg
  simp only [id_eq]
  ring

/-- Taking the sample space `Y := ZpCube p m` and `S := id`, the derandomized acceptance
probability is exactly `zpBLRAcceptance`. -/
theorem zpDerandAffAcceptance_eq_zpBLRAcceptance (f : ZpCube p m → ZMod p) :
    zpDerandAffAcceptance f (id : ZpCube p m → ZpCube p m) = zpBLRAcceptance f := by
  rw [zpBLRAcceptance_eq_sum]
  unfold zpDerandAffAcceptance
  congr 1
  exact Finset.sum_congr rfl (fun a _ => zpDerandBLRTerm_eq_zpBLRTerm f a)

end

end
end PCP.BSVW03
