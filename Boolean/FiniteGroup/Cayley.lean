import Boolean.FiniteGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Cayley operators and Fourier analysis over `F₂`

On a finite `F₂`-vector space `G` with a bilinear pairing `B` (nondegenerate where needed):

* the sign map `signF2` and the weighted sum `wavg` against a weight `μ : G → NNReal`;
* the Cayley (averaging) operator `T_μ f(x) = ∑_b μ(b) f(x + b)` (`cayleyOp`);
* Fourier coefficients `f̂(r) = 𝔼_x[f(x) χ_r(x)]`, the character-sum relation, Fourier inversion
  and Parseval (`parseval`);
* the eigenvalues `λ_μ(r) = ∑_b μ(b) χ_r(b)` of `T_μ` on the characters (`cayleyOp_chi`), and the
  diagonalization `⟪f, T_μ f⟫ = ∑_r f̂(r)² λ_μ(r)` (`quadraticForm_diagonalization`).
-/

namespace Boolean

open scoped BigOperators

noncomputable section

section ZMod2Sign

/-- The `{±1}`-valued sign map on `F₂ = ZMod 2`. -/
noncomputable def signF2 (a : F2) : ℝ :=
  if a = 0 then (1 : ℝ) else (-1 : ℝ)

lemma zmod2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  -- `a.val < 2`, so `a.val = 0` or `a.val = 1`.
  have hv : a.val = 0 ∨ a.val = 1 := by
    have hlt : a.val < 2 := ZMod.val_lt a
    have hle : a.val ≤ 1 := (Nat.lt_succ_iff).1 hlt
    exact (Nat.le_one_iff_eq_zero_or_eq_one).1 hle
  rcases hv with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).1 h0
  · right
    have hlt : (1 : ℕ) < 2 := by decide
    exact (ZMod.val_eq_one hlt a).1 h1

lemma signF2_add (a b : F2) : signF2 (a + b) = signF2 a * signF2 b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [signF2]
  · simp [signF2]
  · simp [signF2]
  · -- `1 + 1 = 0` in `ZMod 2`.
    have h11 : ((1 : F2) + 1) = 0 := by decide
    simp [signF2, h11]

end ZMod2Sign

section Cayley

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable (μ : G → NNReal)

/-- The weighted sum `∑_b μ(b) f(b)` against a weight function `μ : G → NNReal`. -/
noncomputable def wavg (f : G → ℝ) : ℝ :=
  ∑ b : G, (μ b : ℝ) * f b

/-- The Cayley (averaging) operator `T_μ f(x) = ∑_b μ(b) f(x + b)`. -/
noncomputable def cayleyOp (f : G → ℝ) : G → ℝ :=
  fun x => wavg (μ := μ) (fun b => f (x + b))

end Cayley

section Characters

variable {G : Type*} [AddCommGroup G] [Module F2 G]
variable (B : Pairing G)

lemma chi_eq_signF2 (r x : G) : chi B r x = signF2 (B r x) := rfl

lemma chi_add_right (r x y : G) :
    chi B r (x + y) = chi B r x * chi B r y := by
  have := signF2_add (a := B r x) (b := B r y)
  simpa [chi_eq_signF2 (B := B), signF2, map_add, mul_assoc, mul_left_comm, mul_comm] using this

lemma chi_add_left (r₁ r₂ x : G) :
    chi B (r₁ + r₂) x = chi B r₁ x * chi B r₂ x := by
  have := signF2_add (a := B r₁ x) (b := B r₂ x)
  simpa [chi_eq_signF2 (B := B), signF2, map_add, LinearMap.add_apply,
    mul_assoc, mul_left_comm, mul_comm] using this

lemma chi_mul_chi (r s x : G) :
    chi B r x * chi B s x = chi B (r + s) x := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using (chi_add_left (B := B) (r₁ := r) (r₂ := s) x).symm

@[simp] lemma chi_zero_right (r : G) : chi B r 0 = 1 := by
  simp [chi, map_zero]

@[simp] lemma chi_zero_left (x : G) : chi B 0 x = 1 := by
  simp [chi]

end Characters

section CharacterSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [Module F2 G]
variable (B : Pairing G)

lemma exists_pairing_ne_zero_of_ne_zero_of_flip_nondegenerate (hB : B.flip.Nondegenerate) {z : G}
    (hz : z ≠ 0) : ∃ r : G, B r z ≠ 0 := by
  classical
  -- If all pairings were `0`, then `z` would be in the right kernel.
  by_contra h
  apply hz
  -- Use the left-separating part of nondegeneracy for `B.flip`.
  apply hB.1 z
  intro r
  have : ¬ B r z ≠ 0 := by
    intro hne
    exact h ⟨r, hne⟩
  exact not_ne_iff.mp this

lemma sum_chi_eq_zero_of_ne_zero (hB : B.flip.Nondegenerate) {z : G} (hz : z ≠ 0) :
    (∑ r : G, chi B r z) = 0 := by
  classical
  rcases exists_pairing_ne_zero_of_ne_zero_of_flip_nondegenerate (B := B) hB hz with ⟨r₀, hr₀⟩
  have hsign : chi B r₀ z = (-1 : ℝ) := by simp [chi, hr₀]
  -- Let `S = ∑_r χ_r(z)`. Reindexing by `r ↦ r + r₀` multiplies every term by
  -- `χ_{r₀}(z) = -1`.
  let S : ℝ := ∑ r : G, chi B r z
  have hshift : S = ∑ r : G, chi B (r + r₀) z := by
    have := (Equiv.sum_comp (Equiv.addRight r₀) (g := fun r : G => chi B r z)).symm
    simpa [S] using this
  have hmul :
      (∑ r : G, chi B (r + r₀) z)
        =
      (chi B r₀ z) * (∑ r : G, chi B r z) := by
    -- Pointwise: `χ_{r+r₀}(z) = χ_r(z) * χ_{r₀}(z)`.
    have hpoint : (fun r : G => chi B (r + r₀) z) = fun r : G => (chi B r z) * (chi B r₀ z) := by
      funext r
      simpa only [add_comm] using (chi_add_left (B := B) (r₁ := r) (r₂ := r₀) (x := z))
    -- Pull out the constant factor `χ_{r₀}(z)`.
    calc
      (∑ r : G, chi B (r + r₀) z)
          = ∑ r : G, chi B r z * chi B r₀ z := by
              simp only [hpoint]
      _ = (∑ r : G, chi B r z) * chi B r₀ z := by
              simpa using (Finset.sum_mul (s := (Finset.univ : Finset G)) (f := fun r : G => chi B r z)
                (a := chi B r₀ z)).symm
      _ = (chi B r₀ z) * (∑ r : G, chi B r z) := by
              simp only [mul_comm]
  have : S = (chi B r₀ z) * S := by
    simpa [S] using (hshift.trans (hmul.trans rfl))
  -- Since `chi B r₀ z = -1`, this forces `S = 0`.
  have hneg : S = -S := by simpa [hsign, one_mul] using this
  have h0 : S + S = 0 := (eq_neg_iff_add_eq_zero).1 hneg
  have hmul0 : (2 : ℝ) * S = 0 := by simpa [two_mul] using h0
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have : S = 0 := (mul_eq_zero.mp hmul0).resolve_left htwo
  simpa [S] using this

lemma sum_chi [DecidableEq G] (hB : B.flip.Nondegenerate) (z : G) :
    (∑ r : G, chi B r z) = if z = 0 then (Fintype.card G : ℝ) else 0 := by
  classical
  by_cases hz : z = 0
  · subst hz
    simp
  · have := sum_chi_eq_zero_of_ne_zero (B := B) hB (z := z) hz
    simp [hz, this]

lemma sum_chi_mul_chi [DecidableEq G] (hB : B.flip.Nondegenerate) (x y : G) :
    (∑ r : G, chi B r x * chi B r y) = if x = y then (Fintype.card G : ℝ) else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy
    -- Every term is `χ_r(x)^2 = 1`.
    have hterm : ∀ r : G, chi B r x * chi B r x = (1 : ℝ) := by
      intro r
      by_cases h : B r x = 0 <;> simp [chi, h]
    simp [hterm]
  · -- Reduce to the character sum at `z = x + y`, which is zero when `z ≠ 0`.
    have hz : x + y ≠ 0 := by
      intro h0
      have : x = -y := (add_eq_zero_iff_eq_neg).1 h0
      have : x = y := by simpa [ZModModule.neg_eq_self] using this
      exact hxy this
    have hsum0 : (∑ r : G, chi B r (x + y)) = 0 :=
      sum_chi_eq_zero_of_ne_zero (B := B) hB (z := x + y) hz
    have hrew :
        (∑ r : G, chi B r x * chi B r y) = ∑ r : G, chi B r (x + y) := by
      refine Finset.sum_congr rfl ?_
      intro r _hr
      symm
      simpa using (chi_add_right (B := B) (r := r) (x := x) (y := y))
    simp [hxy, hrew, hsum0]

end CharacterSums

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable (B : Pairing G)

/-- Fourier coefficient `f̂(r) = 𝔼_x [f(x) χ_r(x)]`. -/
noncomputable def fourierCoeff (f : G → ℝ) (r : G) : ℝ :=
  avg (fun x : G => f x * chi B r x)

omit [AddCommGroup G] [DecidableEq G] [Module F2 G] in
lemma avg_mul_const (c : ℝ) (f : G → ℝ) : avg (fun x : G => c * f x) = c * avg f := by
  classical
  unfold avg Probability.avg
  have hsum : (∑ x : G, c * f x) = c * ∑ x : G, f x := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset G)) (f := fun x : G => f x) (a := c)).symm
  simp [hsum, mul_div_assoc]

lemma avg_sum {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    avg (fun a : α => ∑ b : β, g a b) = ∑ b : β, avg (fun a : α => g a b) := by
  classical
  unfold avg Probability.avg
  -- Both sides are `(1/|α|) * ∑_{a,b} g a b`, differing only by sum order.
  have hswap :
      (∑ a : α, ∑ b : β, g a b) = ∑ b : β, ∑ a : α, g a b := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))
        (f := fun a b => g a b))
  simp only [hswap, div_eq_mul_inv, mul_comm, Finset.mul_sum]

lemma fourierInversion (hB : B.flip.Nondegenerate) (f : G → ℝ) :
    ∀ x : G, f x = ∑ r : G, fourierCoeff (B := B) f r * chi B r x := by
  classical
  intro x
  symm
  have hN0 : (Fintype.card G : ℝ) ≠ 0 := by
    have : Fintype.card G ≠ 0 := Fintype.card_ne_zero (α := G)
    intro h0
    exact this (Nat.cast_eq_zero.mp h0)
  unfold fourierCoeff avg Probability.avg
  -- Reduce to the kernel sum `∑_r χ_r(y)χ_r(x)`.
  have hkern : ∀ y : G, (∑ r : G, chi B r y * chi B r x) = if y = x then (Fintype.card G : ℝ) else 0 := by
    intro y
    simpa using (sum_chi_mul_chi (B := B) hB y x)
  calc
    (∑ r : G, ((∑ y : G, f y * chi B r y) / (Fintype.card G : ℝ)) * chi B r x)
        =
      (1 / (Fintype.card G : ℝ)) *
        ∑ y : G, f y * (∑ r : G, chi B r y * chi B r x) := by
          have hswap :
              (∑ r : G, ∑ y : G, (f y * chi B r y) * chi B r x)
                =
              ∑ y : G, ∑ r : G, (f y * chi B r y) * chi B r x := by
            simpa using
              (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
                (f := fun r y => (f y * chi B r y) * chi B r x))
          calc
            (∑ r : G, ((∑ y : G, f y * chi B r y) / (Fintype.card G : ℝ)) * chi B r x)
                =
              (∑ r : G,
                (1 / (Fintype.card G : ℝ)) * ((∑ y : G, f y * chi B r y) * chi B r x)) := by
                simp only [div_eq_mul_inv, mul_comm, mul_one, mul_left_comm]
            _ =
              (1 / (Fintype.card G : ℝ)) *
                (∑ r : G, (∑ y : G, f y * chi B r y) * chi B r x) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset G))
                    (f := fun r : G => (∑ y : G, f y * chi B r y) * chi B r x)
                    (a := (1 / (Fintype.card G : ℝ)))).symm
            _ =
              (1 / (Fintype.card G : ℝ)) *
                (∑ r : G, ∑ y : G, (f y * chi B r y) * chi B r x) := by
                refine congrArg (fun t => (1 / (Fintype.card G : ℝ)) * t) ?_
                refine Finset.sum_congr rfl ?_
                intro r _hr
                simpa only [mul_comm, mul_left_comm] using
                  (Finset.sum_mul (s := (Finset.univ : Finset G)) (f := fun y : G =>
                    f y * chi B r y) (a := chi B r x))
            _ =
              (1 / (Fintype.card G : ℝ)) *
                (∑ y : G, ∑ r : G, (f y * chi B r y) * chi B r x) := by
                simp [hswap]
            _ =
              (1 / (Fintype.card G : ℝ)) *
                ∑ y : G, f y * (∑ r : G, chi B r y * chi B r x) := by
                refine congrArg (fun t => (1 / (Fintype.card G : ℝ)) * t) ?_
                refine Finset.sum_congr rfl ?_
                intro y _hy
                have :
                    (∑ r : G, (f y * chi B r y) * chi B r x)
                      =
                    f y * (∑ r : G, chi B r y * chi B r x) := by
                  calc
                    (∑ r : G, (f y * chi B r y) * chi B r x)
                        =
                      ∑ r : G, f y * (chi B r y * chi B r x) := by
                        refine Finset.sum_congr rfl ?_
                        intro r _hr
                        simp only [mul_comm, mul_left_comm]
                    _ =
                      f y * (∑ r : G, chi B r y * chi B r x) := by
                        simpa using
                          (Finset.mul_sum (s := (Finset.univ : Finset G))
                            (f := fun r : G => chi B r y * chi B r x) (a := f y)).symm
                simp [this]
    _ =
      (1 / (Fintype.card G : ℝ)) *
        ∑ y : G, f y * (if y = x then (Fintype.card G : ℝ) else 0) := by
          refine congrArg (fun t => (1 / (Fintype.card G : ℝ)) * t) ?_
          refine Finset.sum_congr rfl ?_
          intro y _hy
          simp only [hkern y, mul_ite, mul_zero]
    _ = f x := by
          -- Only the `y = x` term contributes.
          have hsum :
              (∑ y : G, f y * (if y = x then (Fintype.card G : ℝ) else 0))
                =
              f x * (Fintype.card G : ℝ) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          -- Cancel the `|G|` factors.
          simp only [one_div, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            mul_comm, ne_eq, hN0, not_false_eq_true, mul_inv_cancel_right₀]

lemma ip_eq_sum_fourierCoeff_mul (hB : B.flip.Nondegenerate) (f g : G → ℝ) :
    ip f g = ∑ r : G, fourierCoeff (B := B) f r * fourierCoeff (B := B) g r := by
  classical
  have hinv := fourierInversion (B := B) hB g
  unfold ip
  -- Replace `g` by its Fourier expansion inside the average.
  have hrew : (fun x : G => f x * g x) = fun x : G =>
      f x * (∑ r : G, fourierCoeff (B := B) g r * chi B r x) := by
    funext x
    simp only [hinv x]
  -- Distribute and swap sums.
  have hdist :
      (fun x : G => f x * (∑ r : G, fourierCoeff (B := B) g r * chi B r x))
        =
      fun x : G => ∑ r : G, f x * (fourierCoeff (B := B) g r * chi B r x) := by
    funext x
    simp only [mul_comm, Finset.mul_sum]
  calc
    avg (fun x : G => f x * g x)
        =
      avg (fun x : G => f x * (∑ r : G, fourierCoeff (B := B) g r * chi B r x)) := by
        simp only [hrew]
    _ =
      avg (fun x : G => ∑ r : G, f x * (fourierCoeff (B := B) g r * chi B r x)) := by
        simp only [hdist]
    _ =
      ∑ r : G, avg (fun x : G => f x * (fourierCoeff (B := B) g r * chi B r x)) := by
        simpa only [avg] using
          (avg_sum (g := fun x r : G => f x * (fourierCoeff (B := B) g r * chi B r x)))
    _ =
      ∑ r : G, fourierCoeff (B := B) f r * fourierCoeff (B := B) g r := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        -- Pull the constant `fourierCoeff g r` out of the average.
        have hpull :
            avg (fun x : G => f x * (fourierCoeff (B := B) g r * chi B r x))
              =
            fourierCoeff (B := B) g r * avg (fun x : G => f x * chi B r x) := by
          have hfun :
              (fun x : G => f x * (fourierCoeff (B := B) g r * chi B r x))
                =
              fun x : G => (fourierCoeff (B := B) g r) * (f x * chi B r x) := by
            funext x
            simp only [mul_comm, mul_left_comm]
          simp only [hfun, avg_mul_const]
        -- Replace the remaining average by `fourierCoeff f r` and commute.
        calc
          avg (fun x : G => f x * (fourierCoeff (B := B) g r * chi B r x))
              =
            fourierCoeff (B := B) g r * avg (fun x : G => f x * chi B r x) := by
              simpa using hpull
          _ =
            fourierCoeff (B := B) g r * fourierCoeff (B := B) f r := by
              rfl
          _ =
            fourierCoeff (B := B) f r * fourierCoeff (B := B) g r := by
              simp [mul_comm]

/-- Parseval's identity: if `B.flip` is nondegenerate, `‖f‖₂² = ∑_r f̂(r)²`. -/
theorem parseval (hB : B.flip.Nondegenerate) (f : G → ℝ) :
    l2sq f = ∑ r : G, (fourierCoeff (B := B) f r) ^ 2 := by
  classical
  unfold l2sq
  -- Parseval is `⟪f,f⟫ = ∑_r f̂(r)^2`.
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
    (ip_eq_sum_fourierCoeff_mul (B := B) hB f f)

end Fourier

section CayleyEigen

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable [Module F2 G]

variable (B : Pairing G)
variable (μ : G → NNReal)

/-- The eigenvalue `λ_μ(r) = ∑_b μ(b) χ_r(b)` of `T_μ` on the character `χ_r`. -/
noncomputable def cayleyEigenvalue (r : G) : ℝ :=
  wavg (μ := μ) (fun b : G => chi B r b)

lemma cayleyOp_chi (r x : G) :
    cayleyOp (μ := μ) (chi B r) x = cayleyEigenvalue (B := B) (μ := μ) r * chi B r x := by
  classical
  -- Expand and use `χ_r(x+b) = χ_r(x) χ_r(b)`.
  unfold cayleyOp cayleyEigenvalue wavg
  have hmul : ∀ b : G, chi B r (x + b) = chi B r x * chi B r b := by
    intro b
    simpa [add_assoc] using (chi_add_right (B := B) (r := r) (x := x) (y := b))
  calc
    (∑ b : G, (μ b : ℝ) * chi B r (x + b))
        =
      ∑ b : G, (μ b : ℝ) * (chi B r x * chi B r b) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp only [hmul b]
    _ =
      chi B r x * (∑ b : G, (μ b : ℝ) * chi B r b) := by
        calc
          (∑ b : G, (μ b : ℝ) * (chi B r x * chi B r b))
              =
            ∑ b : G, chi B r x * ((μ b : ℝ) * chi B r b) := by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              simp only [mul_comm, mul_assoc]
          _ =
            chi B r x * (∑ b : G, (μ b : ℝ) * chi B r b) := by
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset G))
                  (f := fun b : G => (μ b : ℝ) * chi B r b) (a := chi B r x)).symm
    _ = (∑ b : G, (μ b : ℝ) * chi B r b) * chi B r x := by
        simp only [mul_comm]

end CayleyEigen

section CayleyFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable [Module F2 G]

variable (B : Pairing G)
variable (μ : G → NNReal)

/-- The quadratic form `⟪f, T_μ f⟫` of the Cayley operator. -/
noncomputable def cayleyAcceptance (f : G → ℝ) : ℝ :=
  ip f (cayleyOp (μ := μ) f)

omit [Module F2 G] in
lemma avg_addRight (b : G) (f : G → ℝ) : avg (fun x : G => f (x + b)) = avg f := by
  classical
  unfold avg Probability.avg
  have hsum : (∑ x : G, f (x + b)) = ∑ x : G, f x := by
    simpa using (Equiv.sum_comp (Equiv.addRight b) (g := f))
  simp [hsum]

lemma avg_translate_mul_chi (f : G → ℝ) (r b : G) :
    avg (fun x : G => f (x + b) * chi B r x) = chi B r b * fourierCoeff (B := B) f r := by
  classical
  -- Change variables using translation-invariance of `avg`.
  let g : G → ℝ := fun y : G => f y * chi B r (y - b)
  have hrewrite : (fun x : G => f (x + b) * chi B r x) = fun x : G => g (x + b) := by
    funext x
    simp only [add_sub_cancel_right, g]
  calc
    avg (fun x : G => f (x + b) * chi B r x)
        = avg (fun x : G => g (x + b)) := by
            simp only [hrewrite]
    _ = avg g := by
          simpa using (avg_addRight (b := b) (f := g))
    _ = chi B r b * fourierCoeff (B := B) f r := by
          -- Rewrite `χ_r(y - b)` as `χ_r(y) χ_r(b)` using `-b = b`.
          have hchi : ∀ y : G, chi B r (y - b) = chi B r y * chi B r b := by
            intro y
            have : y - b = y + b := by
              simp only [sub_eq_add_neg, ZModModule.neg_eq_self]
            simp only [this, chi_add_right (B := B) (r := r) (x := y) (y := b)]
          have hfun :
              (fun y : G => f y * chi B r (y - b)) =
                fun y : G => (chi B r b) * (f y * chi B r y) := by
            funext y
            simp only [hchi y, mul_comm, mul_left_comm]
          calc
            avg g = avg (fun y : G => (chi B r b) * (f y * chi B r y)) := by
              simp [g, hfun]
            _ = (chi B r b) * avg (fun y : G => f y * chi B r y) := by
              simpa using
                (avg_mul_const (G := G) (c := chi B r b) (f := fun y : G => f y * chi B r y))
            _ = chi B r b * fourierCoeff (B := B) f r := by
              rfl

lemma fourierCoeff_cayleyOp (f : G → ℝ) (r : G) :
    fourierCoeff (B := B) (cayleyOp (μ := μ) f) r
      =
    cayleyEigenvalue (B := B) (μ := μ) r * fourierCoeff (B := B) f r := by
  classical
  -- Expand definitions and swap the `b` sum with `avg`.
  unfold fourierCoeff cayleyOp wavg cayleyEigenvalue
  have hdist :
      (fun x : G => (∑ b : G, (μ b : ℝ) * f (x + b)) * chi B r x)
        =
      fun x : G => ∑ b : G, (μ b : ℝ) * (f (x + b) * chi B r x) := by
    funext x
    calc
      (∑ b : G, (μ b : ℝ) * f (x + b)) * chi B r x
          =
        ∑ b : G, ((μ b : ℝ) * f (x + b)) * chi B r x := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset G)) (f := fun b : G => (μ b : ℝ) * f (x + b))
              (a := chi B r x))
      _ =
        ∑ b : G, (μ b : ℝ) * (f (x + b) * chi B r x) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          simp [mul_assoc]
  calc
    avg (fun x : G => (∑ b : G, (μ b : ℝ) * f (x + b)) * chi B r x)
        =
      avg (fun x : G => ∑ b : G, (μ b : ℝ) * (f (x + b) * chi B r x)) := by
        simp [hdist]
    _ =
      ∑ b : G, avg (fun x : G => (μ b : ℝ) * (f (x + b) * chi B r x)) := by
        simpa [avg] using
          (avg_sum (g := fun x b : G => (μ b : ℝ) * (f (x + b) * chi B r x)))
    _ =
      ∑ b : G, (μ b : ℝ) * avg (fun x : G => f (x + b) * chi B r x) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simpa using
          (avg_mul_const (G := G) (c := (μ b : ℝ)) (f := fun x : G => f (x + b) * chi B r x))
    _ =
      ∑ b : G, (μ b : ℝ) * (chi B r b * fourierCoeff (B := B) f r) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [avg_translate_mul_chi (B := B) (f := f) (r := r) (b := b)]
    _ =
      (∑ b : G, (μ b : ℝ) * chi B r b) * fourierCoeff (B := B) f r := by
        calc
          (∑ b : G, (μ b : ℝ) * (chi B r b * fourierCoeff (B := B) f r))
              =
            ∑ b : G, ((μ b : ℝ) * chi B r b) * fourierCoeff (B := B) f r := by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              simp [mul_assoc, mul_left_comm, mul_comm]
          _ =
            (∑ b : G, (μ b : ℝ) * chi B r b) * fourierCoeff (B := B) f r := by
              simpa using
                (Finset.sum_mul (s := (Finset.univ : Finset G))
                  (f := fun b : G => (μ b : ℝ) * chi B r b) (a := fourierCoeff (B := B) f r)).symm
    _ = cayleyEigenvalue (B := B) (μ := μ) r * fourierCoeff (B := B) f r := by
        simp [cayleyEigenvalue, wavg]

/-- Diagonalization of the Cayley operator: if `B.flip` is nondegenerate,
`⟪f, T_μ f⟫ = ∑_r f̂(r)² λ_μ(r)`. -/
theorem quadraticForm_diagonalization (hB : B.flip.Nondegenerate) (f : G → ℝ) :
    ip f (cayleyOp (μ := μ) f)
      =
    ∑ r : G, (fourierCoeff (B := B) f r) ^ 2 * cayleyEigenvalue (B := B) (μ := μ) r := by
  classical
  -- Use Plancherel `⟪f,g⟫ = ∑ f̂(r) ĝ(r)` with `g = T_μ f`.
  have hip :=
    ip_eq_sum_fourierCoeff_mul (B := B) hB f (cayleyOp (μ := μ) f)
  -- Substitute `ĝ(r) = λ(r) f̂(r)`.
  simp only [hip, fourierCoeff_cayleyOp (B := B) (μ := μ) (f := f), mul_left_comm, pow_two,
    mul_comm]

/-- `quadraticForm_diagonalization` stated for `cayleyAcceptance`. -/
theorem cayleyAcceptance_diagonalization (hB : B.flip.Nondegenerate) (f : G → ℝ) :
    cayleyAcceptance (μ := μ) f
      =
    ∑ r : G, (fourierCoeff (B := B) f r) ^ 2 * cayleyEigenvalue (B := B) (μ := μ) r := by
  simpa only [cayleyAcceptance] using quadraticForm_diagonalization (B := B) (μ := μ) hB f

end CayleyFourier

end

end Boolean
