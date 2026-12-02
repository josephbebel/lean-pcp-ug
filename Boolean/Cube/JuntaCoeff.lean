import Boolean.Cube.Character
open Finset

namespace Boolean

open BigOperators Real

namespace MultilinearPoly

open scoped BigOperators

noncomputable section

/-!
# Biased-cube Fourier coefficients of juntas

If `f : {0,1}ⁿ⁺¹ → ℝ` does not depend on coordinate `i`, then its `μ_p`-Fourier coefficient
`cubeFourierCoeff (n + 1) p f S` vanishes for every `S ∋ i`
(`cubeFourierCoeff_eq_zero_of_insertNth_indep`): summing over the `i`-th bit first, the centred
factor `(x_i - p)/√(p(1-p))` has mean zero. The weight factorization `cubeWeight_insertNth` is the
supporting identity.
-/

lemma cubeWeight_insertNth {n : ℕ} (p : ℝ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    cubeWeight (n + 1) p (i.insertNth b y) =
      (if b then p else (1 - p)) * cubeWeight n p y := by
  classical
  -- Split the product over `Fin (n+1)` into the distinguished coordinate `i` and the rest.
  unfold cubeWeight
  simpa [Fin.prod_univ_succAbove, mul_assoc] using
    (Fin.prod_univ_succAbove
      (f := fun j : Fin (n + 1) =>
        (if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then p else (1 - p)))
      (x := i))

/-- For `0 < p < 1`, if `f` does not depend on coordinate `i` (its value at `i.insertNth b y` is
independent of `b`), then `cubeFourierCoeff (n + 1) p f S = 0` for every `S` containing `i`. -/
lemma cubeFourierCoeff_eq_zero_of_insertNth_indep {n : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) (i : Fin (n + 1))
    (hindep : ∀ (b1 b2 : Bool) (y : Fin n → Bool), f (i.insertNth b1 y) = f (i.insertNth b2 y))
    (S : Finset (Fin (n + 1))) (hiS : i ∈ S) :
    cubeFourierCoeff (n + 1) p f S = 0 := by
  classical
  -- Expand the coefficient as an explicit cube sum, then change variables to isolate
  -- coordinate `i`.
  unfold cubeFourierCoeff cubeInner
  -- `cubeCharacter` is a product over `S`; split off the `i`-factor.
  have hchar_split (b : Bool) (y : Fin n → Bool) :
      cubeCharacter (n + 1) p S (i.insertNth b y) =
        (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
          (∏ j ∈ S.erase i,
            ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then 1 else 0) - p) /
              Real.sqrt (p * (1 - p))) := by
    unfold cubeCharacter
    let g : Fin (n + 1) → ℝ := fun j =>
      ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then 1 else 0) - p) /
        Real.sqrt (p * (1 - p))
    have hmul : g i * (∏ j ∈ S.erase i, g j) = ∏ j ∈ S, g j :=
      Finset.mul_prod_erase S g hiS
    have hgi : g i = (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) := by
      simp [g]
    calc
      (∏ j ∈ S, g j)
          = g i * (∏ j ∈ S.erase i, g j) := by
              simpa [mul_assoc] using hmul.symm
      _ = (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
            (∏ j ∈ S.erase i, g j) := by
              simp [hgi]
      _ = (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
            (∏ j ∈ S.erase i,
              ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then 1 else 0) - p) /
                Real.sqrt (p * (1 - p))) := by
              rfl

  -- The rest of the character does not depend on `b`, since all coordinates in `S.erase i`
  -- are `≠ i`.
  have hchar_rest_indep (b1 b2 : Bool) (y : Fin n → Bool) :
      (∏ j ∈ S.erase i,
          ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b1 y j then 1 else 0) - p) /
            Real.sqrt (p * (1 - p))) =
        ∏ j ∈ S.erase i,
          ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b2 y j then 1 else 0) - p) /
            Real.sqrt (p * (1 - p)) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hji : j ≠ i := by
      exact Finset.ne_of_mem_erase hj
    rcases Fin.exists_succAbove_eq hji with ⟨t, rfl⟩
    simp

  -- Change variables: `x : Fin (n+1) → Bool` corresponds to `(b, y)` with `x = i.insertNth b y`.
  have hsum :
      (∑ x : Fin (n + 1) → Bool, f x * cubeCharacter (n + 1) p S x * cubeWeight (n + 1) p x) =
        ∑ t : Bool × (Fin n → Bool),
          let b := t.1
          let y := t.2
          f (i.insertNth b y) *
            cubeCharacter (n + 1) p S (i.insertNth b y) *
            cubeWeight (n + 1) p (i.insertNth b y) := by
    let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Bool) i
    simpa [e] using
      (Fintype.sum_equiv e
        (fun t : Bool × (Fin n → Bool) =>
          let b := t.1
          let y := t.2
          f (i.insertNth b y) *
            cubeCharacter (n + 1) p S (i.insertNth b y) *
            cubeWeight (n + 1) p (i.insertNth b y))
        (fun x : Fin (n + 1) → Bool =>
          f x * cubeCharacter (n + 1) p S x * cubeWeight (n + 1) p x)
        (by intro t; rfl)).symm

  -- The inner sum over `b : Bool` is zero for each fixed `y`.
  have hinner (y : Fin n → Bool) :
      (∑ b : Bool,
          f (i.insertNth b y) *
            cubeCharacter (n + 1) p S (i.insertNth b y) *
            cubeWeight (n + 1) p (i.insertNth b y)) = 0 := by
    -- Replace `f (insertNth b y)` by `f (insertNth false y)` using independence.
    have hf0 : ∀ b : Bool, f (i.insertNth b y) = f (i.insertNth false y) := by
      intro b
      simpa using (hindep b false y)
    -- Factor out the `y`-dependent terms: the rest of the character and the rest of the weight
    -- are independent of `b`.
    have hrest :
        ∀ b : Bool,
          cubeCharacter (n + 1) p S (i.insertNth b y) *
              cubeWeight (n + 1) p (i.insertNth b y)
            =
            (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
              (if b then p else (1 - p)) *
              ((∏ j ∈ S.erase i,
                  ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) false y j then 1 else 0) - p) /
                      Real.sqrt (p * (1 - p))) *
                cubeWeight n p y) := by
      intro b
      have hW : cubeWeight (n + 1) p (i.insertNth b y) =
          (if b then p else (1 - p)) * cubeWeight n p y :=
        cubeWeight_insertNth (p := p) (i := i) (b := b) (y := y)
      have hC := hchar_split (b := b) (y := y)
      have hCrest :
          (∏ j ∈ S.erase i,
              ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then 1 else 0) - p) /
                Real.sqrt (p * (1 - p))) =
            ∏ j ∈ S.erase i,
              ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) false y j then 1 else 0) - p) /
                Real.sqrt (p * (1 - p)) :=
        hchar_rest_indep (b1 := b) (b2 := false) (y := y)
      calc
        cubeCharacter (n + 1) p S (i.insertNth b y) * cubeWeight (n + 1) p (i.insertNth b y)
            =
            ((((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
                (∏ j ∈ S.erase i,
                  ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) b y j then 1 else 0) - p) /
                    Real.sqrt (p * (1 - p))))
              * ((if b then p else (1 - p)) * cubeWeight n p y) := by
                simp [hC, hW, mul_assoc, mul_left_comm, mul_comm]
        _ =
            (((if b then 1 else 0) - p) / Real.sqrt (p * (1 - p))) *
              (if b then p else (1 - p)) *
              ((∏ j ∈ S.erase i,
                  ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) false y j then 1 else 0) - p) /
                      Real.sqrt (p * (1 - p))) *
                cubeWeight n p y) := by
              simp [hCrest, mul_assoc, mul_left_comm, mul_comm]
    -- Expand the `Bool` sum and use `cubeCharacter_single_avg_zero`.
    set K : ℝ :=
      ((∏ j ∈ S.erase i,
            ((if i.insertNth (α := fun _ : Fin (n + 1) => Bool) false y j then 1 else 0) - p) /
              Real.sqrt (p * (1 - p))) *
        cubeWeight n p y)
    have hsum_expand :
        (∑ b : Bool,
            f (i.insertNth b y) *
              cubeCharacter (n + 1) p S (i.insertNth b y) *
              cubeWeight (n + 1) p (i.insertNth b y))
          =
          (f (i.insertNth false y)) * K *
            (p * ((1 - p) / Real.sqrt (p * (1 - p))) +
              (1 - p) * ((-p) / Real.sqrt (p * (1 - p)))) := by
      classical
      simp [hf0, hrest, K, mul_assoc, mul_left_comm, mul_comm]
      ring
    have hz := cubeCharacter_single_avg_zero (p := p) hp_pos hp_lt_one
    rw [hsum_expand, hz]
    simp

  -- Each inner sum over `b` is zero.
  have : (∑ x : Fin (n + 1) → Bool, f x * cubeCharacter (n + 1) p S x * cubeWeight (n + 1) p x) = 0 := by
    rw [hsum]
    classical
    have hswap :
        (∑ t : Bool × (Fin n → Bool),
            let b := t.1
            let y := t.2
            f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
              cubeWeight (n + 1) p (i.insertNth b y))
          =
          ∑ y : Fin n → Bool, ∑ b : Bool,
            f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
              cubeWeight (n + 1) p (i.insertNth b y) := by
      let F : Bool × (Fin n → Bool) → ℝ := fun t =>
        let b := t.1
        let y := t.2
        f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
          cubeWeight (n + 1) p (i.insertNth b y)
      have hcomm :
          (∑ t : Bool × (Fin n → Bool), F t) =
            ∑ t : (Fin n → Bool) × Bool, F (t.2, t.1) := by
        let e : (Fin n → Bool) × Bool ≃ Bool × (Fin n → Bool) :=
          Equiv.prodComm (Fin n → Bool) Bool
        have :=
          (Fintype.sum_equiv e
            (fun t : (Fin n → Bool) × Bool => F (t.2, t.1))
            (fun t : Bool × (Fin n → Bool) => F t)
            (by intro t; rfl))
        simpa [e, F] using this.symm
      have hprod :
          (∑ t : (Fin n → Bool) × Bool, F (t.2, t.1)) =
            ∑ y : Fin n → Bool, ∑ b : Bool,
              f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
                cubeWeight (n + 1) p (i.insertNth b y) := by
        simp [F, Fintype.sum_prod_type]
      exact hcomm.trans hprod
    rw [hswap]
    have h0 :
        (∀ y : Fin n → Bool,
          (∑ b : Bool,
              f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
                cubeWeight (n + 1) p (i.insertNth b y)) = 0) := hinner
    have : (∑ y : Fin n → Bool,
        (∑ b : Bool,
            f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
              cubeWeight (n + 1) p (i.insertNth b y))) = ∑ _y : Fin n → Bool, (0 : ℝ) := by
      refine Fintype.sum_congr
        (fun y : Fin n → Bool =>
          (∑ b : Bool,
              f (i.insertNth b y) * cubeCharacter (n + 1) p S (i.insertNth b y) *
                cubeWeight (n + 1) p (i.insertNth b y)))
        (fun _y : Fin n → Bool => (0 : ℝ)) ?_
      intro y
      exact h0 y
    simpa [this]
  simpa [cubeFourierCoeff, cubeInner] using this

end

end MultilinearPoly

end Boolean
