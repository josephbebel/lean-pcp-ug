import Boolean.FiniteGroup.Cayley

/-!
# Equality test acceptance in fiber-indicator form

For a map `F : G → S` and an increment distribution `μ` on a finite `F₂`-vector space `G`:

* fiber indicators `f_a(x) = 1[F(x)=a]`,
* equality-test acceptance `Acc_μ(F)`,
* acceptance decomposition `Acc_μ(F) = ∑_a ⟪f_a, T_μ f_a⟫`,
* normalization `∑_{a,r} f̂_a(r)^2 = 1` (via Parseval).
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section Fibers

variable {G S : Type*} [AddCommGroup G]
variable [Fintype S] [DecidableEq S]

/-- Fiber indicator `f_a(x) = 1[F(x)=a]` as an `ℝ`-valued function. -/
noncomputable def fiberIndicator (F : G → S) (a : S) : G → ℝ :=
  fun x => if F x = a then (1 : ℝ) else 0

omit [AddCommGroup G] [Fintype S] in
lemma fiberIndicator_mul_self (F : G → S) (a : S) (x : G) :
    fiberIndicator F a x * fiberIndicator F a x = fiberIndicator F a x := by
  by_cases h : F x = a <;> simp only [fiberIndicator, h, ↓reduceIte, mul_zero, mul_one]

omit [AddCommGroup G] in
lemma sum_fiberIndicator (F : G → S) (x : G) :
    (∑ a : S, fiberIndicator F a x) = 1 := by
  classical
  -- Exactly one fiber contains `x`.
  simp [fiberIndicator]

lemma eqIndicator_eq_sum_fiberIndicator (F : G → S) (x b : G) :
    (if F (x + b) = F x then (1 : ℝ) else 0)
      =
    ∑ a : S, fiberIndicator F a x * fiberIndicator F a (x + b) := by
  classical
  by_cases h : F (x + b) = F x
  · -- Only the `a = F x` term contributes.
    simp only [h, ↓reduceIte, fiberIndicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ]
  · -- Every term in the sum is `0`.
    have hterm : ∀ a : S, fiberIndicator F a x * fiberIndicator F a (x + b) = 0 := by
      intro a
      by_cases hx : F x = a
      · have hxb : F (x + b) ≠ a := by
          intro hb
          apply h
          simp only [hb, hx]
        simp only [fiberIndicator, hx, ↓reduceIte, hxb, mul_zero]
      · simp only [fiberIndicator, hx, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self]
    simp only [h, ↓reduceIte, hterm, Finset.sum_const_zero]

end Fibers

section Acceptance

variable {G S : Type*} [AddCommGroup G] [Fintype G]
variable [Fintype S] [DecidableEq S]
variable (μ : G → NNReal) (F : G → S)

/-- Equality-test acceptance for an increment distribution `μ`:
`𝔼_{x uniform} 𝔼_{b∼μ} [1[F(x+b)=F(x)]]`. -/
noncomputable def equalityAcceptance : ℝ :=
  avg (fun x : G =>
    wavg (μ := μ) (fun b : G => if F (x + b) = F x then (1 : ℝ) else 0))

lemma wavg_mul_const {G : Type*} [Fintype G] (μ : G → NNReal) (c : ℝ) (f : G → ℝ) :
    wavg (μ := μ) (fun b : G => c * f b) = c * wavg (μ := μ) f := by
  classical
  unfold wavg
  -- Distribute `c` through the sum and factor it out.
  have hrew :
      (∑ b : G, (μ b : ℝ) * (c * f b)) = ∑ b : G, c * ((μ b : ℝ) * f b) := by
    refine Finset.sum_congr rfl ?_
    intro b _hb
    simp only [mul_comm, mul_assoc]
  calc
    (∑ b : G, (μ b : ℝ) * (c * f b))
        =
      ∑ b : G, c * ((μ b : ℝ) * f b) := hrew
    _ =
      c * (∑ b : G, (μ b : ℝ) * f b) := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset G))
            (f := fun b : G => (μ b : ℝ) * f b) (a := c)).symm

lemma wavg_sum {G α : Type*} [Fintype G] [Fintype α] (μ : G → NNReal) (g : α → G → ℝ) :
    wavg (μ := μ) (fun b : G => ∑ a : α, g a b) = ∑ a : α, wavg (μ := μ) (g a) := by
  classical
  unfold wavg
  -- Swap the `a` and `b` sums, keeping the weights `μ b`.
  have hdist :
      (∑ b : G, (μ b : ℝ) * (∑ a : α, g a b))
        =
      ∑ b : G, ∑ a : α, (μ b : ℝ) * g a b := by
    refine Finset.sum_congr rfl ?_
    intro b _hb
    simp only [Finset.mul_sum, mul_comm]
  have hswap :
      (∑ b : G, ∑ a : α, (μ b : ℝ) * g a b) = ∑ a : α, ∑ b : G, (μ b : ℝ) * g a b := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset α))
        (f := fun b a => (μ b : ℝ) * g a b))
  calc
    (∑ b : G, (μ b : ℝ) * (∑ a : α, g a b))
        =
      ∑ b : G, ∑ a : α, (μ b : ℝ) * g a b := hdist
    _ =
      ∑ a : α, ∑ b : G, (μ b : ℝ) * g a b := hswap
    _ =
      ∑ a : α, wavg (μ := μ) (g a) := by
        rfl

lemma ip_cayleyOp_eq_avg_wavg {G : Type*} [AddCommGroup G] [Fintype G]
    (μ : G → NNReal) (f : G → ℝ) :
    ip f (cayleyOp (μ := μ) f) = avg (fun x : G => wavg (μ := μ) (fun b : G => f x * f (x + b))) := by
  classical
  unfold ip
  unfold cayleyOp
  unfold avg Probability.avg wavg
  refine congrArg (fun s => s / (Fintype.card G : ℝ)) ?_
  refine Finset.sum_congr rfl ?_
  intro x _hx
  -- Pointwise, distribute the factor `f x` into the `b`-sum.
  have :
      f x * (∑ b : G, (μ b : ℝ) * f (x + b)) = ∑ b : G, (μ b : ℝ) * (f x * f (x + b)) := by
    calc
      f x * (∑ b : G, (μ b : ℝ) * f (x + b))
          =
        ∑ b : G, f x * ((μ b : ℝ) * f (x + b)) := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset G))
              (f := fun b : G => (μ b : ℝ) * f (x + b)) (a := f x))
      _ =
        ∑ b : G, (μ b : ℝ) * (f x * f (x + b)) := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          simp only [mul_comm, mul_assoc]
  simpa [this, mul_assoc, mul_left_comm, mul_comm]

/-- The equality-test acceptance decomposes over fibers:
`Acc_μ(F) = ∑_a ⟪f_a, T_μ f_a⟫`, where `f_a` is the indicator of `F⁻¹(a)` and `T_μ` the Cayley
operator of `μ`. -/
theorem equalityAcceptance_decomposition :
    equalityAcceptance (μ := μ) F
      =
    ∑ a : S, ip (fiberIndicator F a) (cayleyOp (μ := μ) (fiberIndicator F a)) := by
  classical
  unfold equalityAcceptance
  -- Replace the equality indicator by the fiber-indicator sum.
  have hpoint : ∀ x : G,
      wavg (μ := μ) (fun b : G => if F (x + b) = F x then (1 : ℝ) else 0)
        =
      wavg (μ := μ) (fun b : G => ∑ a : S, fiberIndicator F a x * fiberIndicator F a (x + b)) := by
    intro x
    unfold wavg
    refine Finset.sum_congr rfl ?_
    intro b _hb
    simp only [eqIndicator_eq_sum_fiberIndicator (F := F) (x := x) (b := b)]
  calc
    avg (fun x : G => wavg (μ := μ) (fun b : G => if F (x + b) = F x then (1 : ℝ) else 0))
        =
      avg (fun x : G =>
        wavg (μ := μ) (fun b : G => ∑ a : S, fiberIndicator F a x * fiberIndicator F a (x + b))) := by
          refine congrArg avg ?_
          funext x
          simp [hpoint x]
    _ =
      avg (fun x : G =>
        ∑ a : S, wavg (μ := μ) (fun b : G => fiberIndicator F a x * fiberIndicator F a (x + b))) := by
          refine congrArg avg ?_
          funext x
          -- Swap `wavg` with the `a`-sum.
          simpa using (wavg_sum (μ := μ)
            (g := fun a : S => fun b : G => fiberIndicator F a x * fiberIndicator F a (x + b)))
    _ =
      ∑ a : S, avg (fun x : G => wavg (μ := μ) (fun b : G => fiberIndicator F a x * fiberIndicator F a (x + b))) := by
          -- Swap `avg` with the `a`-sum.
          simpa using
            (avg_sum (α := G) (β := S)
              (g := fun (x : G) (a : S) =>
                wavg (μ := μ) (fun b : G => fiberIndicator F a x * fiberIndicator F a (x + b))))
    _ =
      ∑ a : S, ip (fiberIndicator F a) (cayleyOp (μ := μ) (fiberIndicator F a)) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          symm
          simpa using
            (ip_cayleyOp_eq_avg_wavg (μ := μ) (f := fiberIndicator F a))

end Acceptance

section FiberParseval

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable [Fintype S] [DecidableEq S]
variable (B : Pairing G)

/-- For a nondegenerate pairing `B`, the squared Fourier coefficients of all fiber indicators of
`F : G → S` sum to `1`: `∑_{a,r} f̂_a(r)² = 1`. -/
theorem fiber_parseval_normalization (hB : B.flip.Nondegenerate) (F : G → S) :
    (∑ a : S, ∑ r : G, (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2) = 1 := by
  classical
  -- Use Parseval on each fiber, then sum over `a`, and note the fibers partition `G`.
  have hparseval : ∀ a : S,
      (∑ r : G, (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2) = l2sq (fiberIndicator F a) := by
    intro a
    symm
    simpa using (parseval (B := B) hB (fiberIndicator F a))
  -- Convert `l2sq` of a fiber indicator to its mean.
  have hl2 : ∀ a : S, l2sq (fiberIndicator F a) = avg (fun x : G => fiberIndicator F a x) := by
    intro a
    unfold l2sq ip
    refine congrArg avg ?_
    funext x
    simpa using (fiberIndicator_mul_self (F := F) (a := a) (x := x))
  calc
    (∑ a : S, ∑ r : G, (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2)
        =
      ∑ a : S, l2sq (fiberIndicator F a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simpa using (hparseval a)
    _ =
      ∑ a : S, avg (fun x : G => fiberIndicator F a x) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp [hl2 a]
    _ =
      avg (fun x : G => ∑ a : S, fiberIndicator F a x) := by
        -- Swap `avg` with the `a`-sum.
        simpa [avg] using
          (avg_sum (g := fun (x : G) (a : S) => fiberIndicator F a x)).symm
    _ =
      avg (fun _x : G => (1 : ℝ)) := by
        refine congrArg avg ?_
        funext x
        simp [sum_fiberIndicator (F := F) (x := x)]
    _ = 1 := by
        classical
        unfold avg Probability.avg
        simp

end FiberParseval

end

end
end UniqueGames
