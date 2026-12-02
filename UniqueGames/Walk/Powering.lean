import UniqueGames.Walk.EqualityTest
import UniqueGames.Walk.Lazy
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Ring

/-!
# Convolution powering and mass on near-`1` eigenvalues

This file proves the basic powering facts for Cayley walks on a finite `F₂`-vector space:

* convolution power `μ^{(*L)}` (distribution of `b = b₁ + ... + b_L` for i.i.d. `bᵢ ~ μ`),
* eigenvalue powering `λ_{μ^{(*L)}}(r) = (λ_μ(r))^L` (`cayleyEigenvalue_convPow`),
* the mass-on-good lemma `powering_mass_on_good`: if the equality test with increments from
  `μ^{(*L)}` accepts with probability at least `δ`, and all eigenvalues of `μ` lie in `[0,1]`,
  then the fiber Fourier mass on frequencies with eigenvalue at least `1 - τ` is bounded below.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Convolution of two weight functions on an additive group. -/
noncomputable def conv (μ ν : G → NNReal) : G → NNReal :=
  fun b => ∑ a : G, μ a * ν (b - a)

/-- Convolution power `μ^{(*L)}`. -/
noncomputable def convPow (μ : G → NNReal) : ℕ → G → NNReal
  | 0 => delta0 (G := G)
  | n + 1 => conv (convPow μ n) μ

lemma convPow_zero (μ : G → NNReal) : convPow (G := G) μ 0 = delta0 (G := G) := rfl

lemma convPow_succ (μ : G → NNReal) (n : ℕ) :
    convPow (G := G) μ (n + 1) = conv (convPow (G := G) μ n) μ := rfl

end Convolution

section EigenPower

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable (B : Pairing G)

omit [DecidableEq G] [Module F2 G] in
lemma cayleyOp_mul_const (μ : G → NNReal) (c : ℝ) (f : G → ℝ) (x : G) :
    cayleyOp (μ := μ) (fun y : G => c * f y) x = c * cayleyOp (μ := μ) f x := by
  classical
  unfold cayleyOp wavg
  -- Distribute `c` through the sum.
  have hrew :
      (∑ b : G, (μ b : ℝ) * (c * f (x + b)))
        =
      ∑ b : G, c * ((μ b : ℝ) * f (x + b)) := by
    refine Finset.sum_congr rfl ?_
    intro b _hb
    simp [mul_assoc, mul_comm]
  calc
    (∑ b : G, (μ b : ℝ) * (c * f (x + b)))
        =
      ∑ b : G, c * ((μ b : ℝ) * f (x + b)) := hrew
    _ =
      c * (∑ b : G, (μ b : ℝ) * f (x + b)) := by
      simpa using
        (Finset.mul_sum (s := (Finset.univ : Finset G))
          (f := fun b : G => (μ b : ℝ) * f (x + b)) (a := c)).symm

omit [DecidableEq G] in
/-- The Cayley eigenvalue of a convolution is the product of the eigenvalues:
`λ_{μ * ν}(r) = λ_μ(r) λ_ν(r)`. -/
lemma cayleyEigenvalue_conv (μ ν : G → NNReal) (r : G) :
    cayleyEigenvalue (B := B) (μ := conv (G := G) μ ν) r
      =
    cayleyEigenvalue (B := B) (μ := μ) r * cayleyEigenvalue (B := B) (μ := ν) r := by
  classical
  -- Expand the convolution and rearrange sums.
  unfold cayleyEigenvalue wavg conv
  -- Move the `NNReal` coercions inside the sums.
  have hcoe :
      ∀ b : G,
        ((∑ a : G, μ a * ν (b - a) : NNReal) : ℝ)
          =
        ∑ a : G, (μ a : ℝ) * (ν (b - a) : ℝ) := by
    intro b
    simp
  let χ : G → ℝ := chi B r
  have hchi_add : ∀ a c : G, χ (a + c) = χ a * χ c := by
    intro a c
    simpa [χ] using (chi_add_right (B := B) (r := r) (x := a) (y := c))
  calc
    (∑ b : G, ((∑ a : G, μ a * ν (b - a) : NNReal) : ℝ) * χ b)
        =
      ∑ b : G, (∑ a : G, (μ a : ℝ) * (ν (b - a) : ℝ)) * χ b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [hcoe b, χ]
    _ =
      ∑ b : G, ∑ a : G, ((μ a : ℝ) * (ν (b - a) : ℝ)) * χ b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simpa using
          (Finset.sum_mul (s := (Finset.univ : Finset G))
            (f := fun a : G => (μ a : ℝ) * (ν (b - a) : ℝ)) (a := χ b))
    _ =
      ∑ a : G, ∑ b : G, ((μ a : ℝ) * (ν (b - a) : ℝ)) * χ b := by
        simpa using
          (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
            (f := fun b a => ((μ a : ℝ) * (ν (b - a) : ℝ)) * χ b))
    _ =
      ∑ a : G, (μ a : ℝ) * (∑ b : G, (ν (b - a) : ℝ) * χ b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- Factor out `(μ a : ℝ)` from the `b`-sum.
        calc
          (∑ b : G, ((μ a : ℝ) * (ν (b - a) : ℝ)) * χ b)
              =
            ∑ b : G, (μ a : ℝ) * ((ν (b - a) : ℝ) * χ b) := by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              simp only [mul_comm, mul_left_comm]
          _ =
            (μ a : ℝ) * (∑ b : G, (ν (b - a) : ℝ) * χ b) := by
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset G))
                  (f := fun b : G => (ν (b - a) : ℝ) * χ b) (a := (μ a : ℝ))).symm
    _ =
      ∑ a : G, (μ a : ℝ) * (χ a * (∑ c : G, (ν c : ℝ) * χ c)) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- Reindex `b` by `c = b - a`, i.e. `b = a + c`.
        have hreindex :
            (∑ b : G, (ν (b - a) : ℝ) * χ b)
              =
            ∑ c : G, (ν c : ℝ) * χ (a + c) := by
          have := (Equiv.sum_comp (Equiv.addLeft a)
            (g := fun b : G => (ν (b - a) : ℝ) * χ b))
          simpa [sub_eq_add_neg, add_assoc, χ] using this.symm
        -- Now use `χ(a+c) = χ(a)χ(c)` and factor out `χ(a)`.
        have hinner :
            (∑ b : G, (ν (b - a) : ℝ) * χ b) = χ a * (∑ c : G, (ν c : ℝ) * χ c) := by
          calc
            (∑ b : G, (ν (b - a) : ℝ) * χ b)
                =
              ∑ c : G, (ν c : ℝ) * χ (a + c) := by
                simp only [hreindex]
            _ =
              ∑ c : G, (ν c : ℝ) * (χ a * χ c) := by
                refine Finset.sum_congr rfl ?_
                intro c _hc
                simp only [hchi_add a c]
            _ =
              χ a * (∑ c : G, (ν c : ℝ) * χ c) := by
                calc
                  (∑ c : G, (ν c : ℝ) * (χ a * χ c))
                      =
                    ∑ c : G, χ a * ((ν c : ℝ) * χ c) := by
                      refine Finset.sum_congr rfl ?_
                      intro c _hc
                      simp only [mul_comm, mul_assoc]
                  _ =
                    χ a * (∑ c : G, (ν c : ℝ) * χ c) := by
                      simpa using
                        (Finset.mul_sum (s := (Finset.univ : Finset G))
                          (f := fun c : G => (ν c : ℝ) * χ c) (a := χ a)).symm
        simp only [hinner]
    _ =
      (∑ a : G, (μ a : ℝ) * χ a) * (∑ c : G, (ν c : ℝ) * χ c) := by
        calc
          (∑ a : G, (μ a : ℝ) * (χ a * (∑ c : G, (ν c : ℝ) * χ c)))
              =
            ∑ a : G, ((μ a : ℝ) * χ a) * (∑ c : G, (ν c : ℝ) * χ c) := by
              refine Finset.sum_congr rfl ?_
              intro a _ha
              simp [mul_assoc, mul_left_comm, mul_comm]
          _ =
            (∑ a : G, (μ a : ℝ) * χ a) * (∑ c : G, (ν c : ℝ) * χ c) := by
              simpa using
                (Finset.sum_mul (s := (Finset.univ : Finset G))
                  (f := fun a : G => (μ a : ℝ) * χ a) (a := (∑ c : G, (ν c : ℝ) * χ c))).symm
    _ = cayleyEigenvalue (B := B) (μ := μ) r * cayleyEigenvalue (B := B) (μ := ν) r := by
        simp only [mul_comm, cayleyEigenvalue, wavg, χ]

/-- Eigenvalue powering: `λ_{μ^{(*L)}}(r) = (λ_μ(r))^L`. -/
theorem cayleyEigenvalue_convPow (μ : G → NNReal) (L : ℕ) (r : G) :
    cayleyEigenvalue (B := B) (μ := convPow (G := G) μ L) r
      =
    (cayleyEigenvalue (B := B) (μ := μ) r) ^ L := by
  classical
  induction L with
  | zero =>
      -- `μ^{(*0)} = δ₀`.
      simp [convPow, cayleyEigenvalue_delta0 (B := B), pow_zero]
  | succ L ih =>
      -- `μ^{(*(L+1))} = μ^{(*L)} ⋆ μ`.
      simp only [convPow, cayleyEigenvalue_conv (B := B), ih, mul_comm, pow_succ]

end EigenPower

section MassOnGood

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable [Fintype S] [DecidableEq S]

variable (B : Pairing G) (μ : G → NNReal)

/-- A frequency `r` is *good* for threshold `τ` if its eigenvalue satisfies `λ_μ(r) ≥ 1 - τ`. -/
def Good (τ : ℝ) (r : G) : Prop :=
  (1 - τ) ≤ cayleyEigenvalue (B := B) (μ := μ) r

/-- Mass on good frequencies: let `0 < τ < 1`, `0 < L`, and assume all eigenvalues of `μ` lie
in `[0,1]` and the pairing is nondegenerate. If the equality test with increment distribution
`μ^{(*L)}` accepts `F` with probability at least `δ`, then the fiber Fourier mass
`∑_a ∑_{r good} f̂_a(r)²` on frequencies with eigenvalue at least `1 - τ` is at least
`(δ - (1 - τ)^L) / (1 - (1 - τ)^L)`. -/
theorem powering_mass_on_good
    (hB : B.flip.Nondegenerate)
    (L : ℕ) (τ δ : ℝ)
    [DecidablePred (Good (B := B) (μ := μ) τ)]
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hL : 0 < L)
    (hEig : ∀ r : G, 0 ≤ cayleyEigenvalue (B := B) (μ := μ) r ∧
      cayleyEigenvalue (B := B) (μ := μ) r ≤ 1)
    (F : G → S)
    (hAcc : δ ≤ equalityAcceptance (μ := convPow (G := G) μ L) F) :
    (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r,
        (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2)
      ≥
    (δ - (1 - τ) ^ L) / (1 - (1 - τ) ^ L) := by
  classical
  have : (r : G) → Decidable ¬ Good (B := B) (μ := μ) τ r := fun r => inferInstance
  let b : ℝ := (1 - τ) ^ L
  have hb1 : b < 1 := by
    have h0 : 0 ≤ (1 - τ) := sub_nonneg.2 (le_of_lt hτ1)
    have h1 : (1 - τ) < 1 := sub_lt_self 1 hτ0
    simpa [b] using (pow_lt_one₀ h0 h1 (Nat.ne_of_gt hL))
  have hbpos : 0 < 1 - b := sub_pos.2 hb1
  let m : S → G → ℝ := fun a r => (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2
  have hm_nonneg : ∀ a : S, ∀ r : G, 0 ≤ m a r := by
    intro a r
    exact sq_nonneg _
  -- Total Fourier mass over all fibers is `1`.
  have hmass1 : (∑ a : S, ∑ r : G, m a r) = 1 := by
    simpa [m] using (fiber_parseval_normalization (B := B) hB F)
  -- Expand acceptance using decomposition + diagonalization + eigenvalue powering.
  have hAcc' :
      δ ≤
        ∑ a : S, ∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L := by
    have hdecomp := equalityAcceptance_decomposition (μ := convPow (G := G) μ L) F
    have : δ ≤ ∑ a : S,
        ip (fiberIndicator F a) (cayleyOp (μ := convPow (G := G) μ L) (fiberIndicator F a)) := by
      simpa [hdecomp] using hAcc
    refine le_trans this ?_
    refine le_of_eq ?_
    have heig :
        ∀ r : G,
          cayleyEigenvalue (B := B) (μ := convPow (G := G) μ L) r =
            (cayleyEigenvalue (B := B) (μ := μ) r) ^ L := by
      intro r
      simpa using (cayleyEigenvalue_convPow (B := B) (μ := μ) (L := L) (r := r))
    calc
      (∑ a : S,
          ip (fiberIndicator F a)
            (cayleyOp (μ := convPow (G := G) μ L) (fiberIndicator F a)))
          =
        ∑ a : S, ∑ r : G,
          (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2 *
            cayleyEigenvalue (B := B) (μ := convPow (G := G) μ L) r := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          simpa using
            (quadraticForm_diagonalization (B := B) (μ := convPow (G := G) μ L) hB
              (f := fiberIndicator F a))
      _ =
        ∑ a : S, ∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro r _hr
          simp only [heig r, mul_comm, m]
  -- Define good/bad Fourier masses.
  let M : ℝ := ∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r
  let Mbad : ℝ := ∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r
  have hMsum : M + Mbad = 1 := by
    -- Split the `r`-sum into good and bad for each fiber, then sum over `a`.
    have hsplit : ∀ a : S,
        (∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
          (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)
            =
          ∑ r ∈ (Finset.univ : Finset G), m a r := by
      intro a
      simpa using
        (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
          (p := fun r : G => Good (B := B) (μ := μ) τ r) (f := m a))
    -- Sum over `a` and use `hmass1`.
    have hsum_a :
        (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
            (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)
          =
        ∑ a : S, ∑ r : G, m a r := by
      have hcombine :
          (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
              (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)
            =
          ∑ a : S,
            ((∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
              (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)) := by
        simp only [Finset.sum_add_distrib]
      calc
        (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
            (∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)
            =
          ∑ a : S,
            ((∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
              (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)) := hcombine
        _ =
          ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), m a r := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          simpa using hsplit a
        _ = ∑ a : S, ∑ r : G, m a r := by
          simp
    have hMsum' : M + Mbad = ∑ a : S, ∑ r : G, m a r := by
      simp [M, Mbad, hsum_a]
    simpa [hMsum'] using hmass1
  -- Upper bound acceptance by `M + b * Mbad`.
  have hupper :
      (∑ a : S, ∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
        ≤
      M + Mbad * b := by
    -- Split the `r`-sum for each `a` and bound each part.
    have hbound_a : ∀ a : S,
        (∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
          ≤
        (∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
          b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r) := by
      intro a
      have hsplit :
          (∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
            =
          (∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r,
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L) +
            (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r,
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L) := by
        have := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset G))
          (p := fun r : G => Good (B := B) (μ := μ) τ r)
          (f := fun r : G => m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L))
        simpa [Finset.sum_filter] using this.symm
      -- Bound the good part by `∑ m a r`.
      have hgood :
          (∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r,
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
            ≤
          ∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r := by
        refine Finset.sum_le_sum ?_
        intro r hr
        have hm0 : 0 ≤ m a r := hm_nonneg a r
        have hpow : (cayleyEigenvalue (B := B) (μ := μ) r) ^ L ≤ 1 := by
          exact pow_le_one₀ (hEig r).1 (hEig r).2
        have := mul_le_mul_of_nonneg_left hpow hm0
        simpa [mul_assoc] using this
      -- Bound the bad part by `b * ∑ m a r`.
      have hbad :
          (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r,
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
            ≤
          b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r) := by
        have hterm : ∀ r : G,
            ¬ Good (B := B) (μ := μ) τ r →
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L ≤
                b * m a r := by
          intro r hng
          have hm0 : 0 ≤ m a r := hm_nonneg a r
          have h0 : 0 ≤ cayleyEigenvalue (B := B) (μ := μ) r := (hEig r).1
          have hle : cayleyEigenvalue (B := B) (μ := μ) r ≤ 1 - τ := by
            have : cayleyEigenvalue (B := B) (μ := μ) r < 1 - τ := lt_of_not_ge hng
            exact le_of_lt this
          have hpow : (cayleyEigenvalue (B := B) (μ := μ) r) ^ L ≤ b := by
            simpa [b] using (pow_le_pow_left₀ (a := cayleyEigenvalue (B := B) (μ := μ) r)
              (b := (1 - τ)) h0 hle L)
          have := mul_le_mul_of_nonneg_left hpow hm0
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        calc
          (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r,
              m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
              ≤
            ∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, b * m a r := by
              refine Finset.sum_le_sum ?_
              intro r hr
              have : ¬ Good (B := B) (μ := μ) τ r := by
                simpa using (Finset.mem_filter.1 hr).2
              simpa using hterm r this
          _ = b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r) := by
              simpa using
                (Finset.mul_sum (s := ((Finset.univ : Finset G).filter
                  (fun r : G => ¬ Good (B := B) (μ := μ) τ r)))
                  (f := fun r : G => m a r) (a := b)).symm
      have : (∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
          ≤
        (∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
          b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r) := by
        rw [hsplit]
        exact add_le_add hgood hbad
      simpa using this
    -- Sum `hbound_a` over `a` and rearrange.
    have hineq :
        (∑ a : S, ∑ r : G, m a r * (cayleyEigenvalue (B := B) (μ := μ) r) ^ L)
          ≤
        (∑ a : S,
          ((∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
            b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r))) := by
      refine Finset.sum_le_sum ?_
      intro a _ha
      simpa using hbound_a a
    have heq :
        (∑ a : S,
          ((∑ r ∈ (Finset.univ : Finset G) with Good (B := B) (μ := μ) τ r, m a r) +
            b * (∑ r ∈ (Finset.univ : Finset G) with ¬ Good (B := B) (μ := μ) τ r, m a r)))
          =
        M + Mbad * b := by
      unfold M Mbad
      simp only [Finset.mul_sum, mul_comm, Finset.sum_add_distrib]
    simpa [heq] using hineq
  -- Combine lower and upper bounds: `δ ≤ ... ≤ M + Mbad*b`.
  have hδle : δ ≤ M + Mbad * b := le_trans hAcc' hupper
  -- Replace `Mbad` by `1 - M` using `hMsum`.
  have hMbad : Mbad = 1 - M := by
    have := congrArg (fun t => t - M) hMsum
    simpa [add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using this
  have hδle' : δ ≤ M + (1 - M) * b := by
    simpa [hMbad, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hδle
  -- Rearrange to get `M ≥ (δ-b)/(1-b)`.
  have hrew : M + (1 - M) * b = b + M * (1 - b) := by ring
  have hδle'' : δ ≤ b + M * (1 - b) := by simpa [hrew] using hδle'
  have hsub : δ - b ≤ M * (1 - b) :=
    (sub_le_iff_le_add').2 (by simpa [add_comm, add_left_comm, add_assoc] using hδle'')
  have hdiv : (δ - b) / (1 - b) ≤ M := by
    exact (div_le_iff₀ hbpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsub)
  simpa [M, b] using hdiv

end MassOnGood

end

end
end UniqueGames
