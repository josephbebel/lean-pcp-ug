import PCP.BSVW03.Basic

/-!
# BSVW §3 — the agreement formula for scalar-multiplication-preserving functions

Section 3.1 of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03)

records the following consequence of `f` preserving scalar multiplication
(Definition 3.3; `PCP.HastadWigderson.ZpGraphTest.RespectsExp` here):

> It is not hard to see that all Fourier coefficients of a multiplication preserving `f` are real
> numbers.  Furthermore, the agreement of such an `f` with the homomorphism `χ_α` is
> `1/p + (1 - 1/p) · f̂_α`.

That agreement identity is what converts the Fourier bound of Theorem 3.5 into the paper's
stated agreement conclusion. It combines two facts from `PCP.HastadWigderson.ZpGraphTest`:

* `PCP.HastadWigderson.ZpGraphTest.zpAgreementRate` expresses the agreement rate as
  `(1/p)(1 + ∑_{a ≠ 0} σ_a(f̂_α))`, with the *twisted* coefficients `linFhatTwisted`; and
* `linFhat_real_of_respectsExp`, which gives realness but says nothing about the twists.

This file collapses the twisted sum: under `RespectsExp` every
twist is the untwisted coefficient (`linFhatTwisted_eq_linFhat_of_respectsExp`), so the sum over
the `p - 1` nonzero twists is `(p - 1) · f̂_α` and the paper's formula follows.

The proof of the twist collapse is the same reindexing `x ↦ a · x` that
`zpBLRTerm_eq_one_of_respectsExp` uses for the BLR character terms.
-/

namespace PCP.BSVW03
section

open PCP.HastadWigderson.ZpGraphTest
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Scaling the argument scales a linear form: `linearOf α (a · x) = a · linearOf α x`. -/
theorem linearOf_mulEquiv {n : ℕ} (α : Fin n → ZMod p) {a : ZMod p} (ha : a ≠ 0)
    (x : ZpCube p n) :
    linearOf α (mulEquiv a ha x) = a * linearOf α x := by
  show (∑ i : Fin n, α i * (a * x i)) = a * ∑ i : Fin n, α i * x i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The twist collapse.**  For `f` preserving scalar multiplication and `a ≠ 0`, the
`a`-twisted Fourier coefficient is the ordinary one:  `σ_a(f̂_α) = f̂_α`.

*Proof.*  Reindex the defining sum by the bijection `x ↦ a · x` (`mulEquiv a ha`).  Under
`RespectsExp`, `a · f(x) = f(a · x)`, and `a · linearOf α x = linearOf α (a · x)` by
`linearOf_mulEquiv`, so the `a`-twisted summand at `x` is the untwisted summand at `a · x`. -/
theorem linFhatTwisted_eq_linFhat_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) {a : ZMod p} (ha : a ≠ 0) (α : Fin n → ZMod p) :
    linFhatTwisted a f α = linFhat f α := by
  classical
  unfold linFhatTwisted linFhat
  congr 1
  have h_integrand : ∀ x : ZpCube p n,
      psi p (a * (f x - linearOf α x)) =
        psi p (f (mulEquiv a ha x) - linearOf α (mulEquiv a ha x)) := by
    intro x
    rw [linearOf_mulEquiv α ha x]
    have hfx : f (mulEquiv a ha x) = a * f x := (hf a ha x).symm
    rw [hfx]
    congr 1
    ring
  calc (∑ x : ZpCube p n, psi p (a * (f x - linearOf α x)))
      = ∑ x : ZpCube p n, psi p (f (mulEquiv a ha x) - linearOf α (mulEquiv a ha x)) :=
        Finset.sum_congr rfl fun x _ => h_integrand x
    _ = ∑ u : ZpCube p n, psi p (f u - linearOf α u) :=
        Equiv.sum_comp (mulEquiv a ha) (fun u : ZpCube p n => psi p (f u - linearOf α u))

/-- The sum of the `p - 1` nonzero twists is `(p - 1) · f̂_α`. -/
theorem sum_linFhatTwisted_erase_zero_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) (α : Fin n → ZMod p) :
    (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, linFhatTwisted a f α) =
      ((Fintype.card (ZMod p) : ℂ) - 1) * linFhat f α := by
  classical
  have hconst : (∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, linFhatTwisted a f α) =
      ∑ _a ∈ (Finset.univ : Finset (ZMod p)).erase 0, linFhat f α := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact linFhatTwisted_eq_linFhat_of_respectsExp hf (Finset.mem_erase.mp ha).1 α
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hsub : ((Finset.univ : Finset (ZMod p)).erase 0).card = Fintype.card (ZMod p) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hone : 1 ≤ Fintype.card (ZMod p) := Fintype.card_pos
  rw [hsub, Nat.cast_sub hone]
  norm_num

/-- **The paper's agreement formula** (§3.1).

For `f : Z_p^m → Z_p` preserving scalar multiplication, the agreement of `f` with the
homomorphism `χ_α` is `1/p + (1 - 1/p) · f̂_α`.

This is `zpAgreementRate` with the twisted coefficients collapsed by
`sum_linFhatTwisted_erase_zero_of_respectsExp`. -/
theorem zpAgreementRate_of_respectsExp {n : ℕ} {f : ZpCube p n → ZMod p}
    (hf : RespectsExp f) (α : Fin n → ZMod p) :
    ((Finset.univ.filter (fun x : ZpCube p n => f x = linearOf α x)).card : ℂ) /
        (Fintype.card (ZpCube p n) : ℂ) =
      1 / (Fintype.card (ZMod p) : ℂ) +
        (1 - 1 / (Fintype.card (ZMod p) : ℂ)) * linFhat f α := by
  classical
  have hp : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [zpAgreementRate f α, sum_linFhatTwisted_erase_zero_of_respectsExp hf α]
  field_simp

end

end
end PCP.BSVW03
