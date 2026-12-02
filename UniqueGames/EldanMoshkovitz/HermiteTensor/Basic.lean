import UniqueGames.EldanMoshkovitz.LevelDecomposition

/-!
# Hermite tensors, Hilbert–Schmidt norms, and the `k`-barycenter `b_k(f)`

This file defines the tensor and barycenter notation used in §5–6 and in the statement of
Theorem 6.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*
(ECCC TR20-093).

## The definition used here

The paper defines the `k`-th Hermite tensor by the Rodrigues formula
`H^{(k)}(x) = (-1)^k φ(x)^{-1} ∇^k φ(x)` with `φ(x) = exp(-|x|²/2)`.  Because `φ` is a *product*
`∏ᵢ exp(-xᵢ²/2)`, the mixed partial derivative `∂_{i₁} ⋯ ∂_{i_k} φ` factorises across
coordinates, and the entry of `H^{(k)}(x)` at the index tuple `I = (i₁, …, i_k)` is exactly the
univariate Rodrigues formula applied in each coordinate to the *multiplicity* of that coordinate
in `I`:

`H^{(k)}(x)_{i₁,…,i_k} = ∏ⱼ He_{m_j}(xⱼ)`  where `m_j = #{ l : i_l = j }`.

That is `hermiteMulti (multIdx I) x`, with `hermiteMulti` the multivariate probabilists' Hermite
polynomial of `Gaussian.Hermite.Multi`.  So we *define* the tensor entry that way
(`hermiteTensorEntry`) rather than by differentiating, which keeps the whole development
algebraic and lets it reuse the Hermite library `Gaussian.Hermite` directly.
`hermiteTensorEntry_zero`, `hermiteTensorEntry_one` and `hermiteTensorEntry_two` check the
definition against the three examples printed in the paper (`H^{(0)} = 1`, `H^{(1)}(x) = x`,
`H^{(2)}(x) = x^{⊗2} - I`).

## What is proved

The main result is the **Parseval identity relating the Hilbert–Schmidt norm of the
barycenter to the level-`k` `L²` norm**:

`‖b_k(f)‖²_HS = k! · ‖f^{=k}‖²_{L²(γⁿ)}`   (`hsNormSqBarycenter_eq_factorial_mul_levelProj`)

with the *exact* constant `k!`, uniform in the dimension `n`. This makes the paper's
`Q_k(f) = O_k(1/n²)` and the level-defect statement of
`UniqueGames.EldanMoshkovitz.LevelDecomposition` the same assertion up to a `k`-dependent
constant.

The combinatorial heart is the **multinomial fibre count**

`#{ I : Fin k → Fin n | multIdx I = α } = multinomial(α)`   (`card_filter_multIdx_eq`),

which is not in Mathlib (Mathlib has `Nat.multinomial` and the multinomial theorem, but no
statement counting the tuples with a prescribed multiplicity vector).  It is proved here by
induction on `k` along `Fin.cons`.

Together with the reconstruction identity `⟨H^{(k)}(x), b_k(f)⟩_HS = k!·f^{=k}(x)`
(`hsInner_hermiteTensor_barycenter`), this says `b_k(f)` carries exactly the information of the
level-`k` part of `f`, with dictionary `k!`.

## Related files

The identity `P_{θ^⊥} b_k(f) = b_k(f_θ)` of the paper's (15) needs the tensor evaluated at
*arbitrary* vectors, not just at basis tuples; `hermiteTensorForm` below is that multilinear
extension.  Its structure theory — the three-term recursion and the resulting `O(n)`-equivariance
— is in `UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion`, and (15) itself is
`projPerp_barycenter_eq_barycenter_marginal` in `UniqueGames.EldanMoshkovitz.Marginal`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {k n : ℕ}

/-! ## Multiplicity multi-indices

A tensor index is a tuple `I : Fin k → Fin n`.  Its *multiplicity multi-index* records how often
each coordinate occurs. -/

/-- The multiplicity multi-index of a tensor index tuple: `multIdx I i = #{ j | I j = i }`. -/
def multIdx (I : Fin k → Fin n) : Fin n → ℕ :=
  fun i => ∑ j : Fin k, if I j = i then 1 else 0

lemma multIdx_apply (I : Fin k → Fin n) (i : Fin n) :
    multIdx I i = ∑ j : Fin k, if I j = i then 1 else 0 := rfl

/-- A `k`-tuple has multiplicity multi-index of total degree exactly `k`. -/
@[simp] lemma multiDegree_multIdx (I : Fin k → Fin n) :
    Gaussian.multiDegree (n := n) (multIdx I) = k := by
  classical
  simp only [Gaussian.multiDegree, multIdx]
  rw [Finset.sum_comm]
  simp

lemma multIdx_mem_levelMultiIndexFinset (I : Fin k → Fin n) :
    multIdx I ∈ levelMultiIndexFinset n k :=
  mem_levelMultiIndexFinset_iff.2 (multiDegree_multIdx I)

/-- Prepending a coordinate bumps the multiplicity there by one. -/
lemma multIdx_cons (a : Fin n) (I : Fin k → Fin n) :
    multIdx (Fin.cons a I : Fin (k + 1) → Fin n)
      = fun i => (if a = i then 1 else 0) + multIdx I i := by
  classical
  funext i
  simp only [multIdx]
  rw [Fin.sum_univ_succ]
  simp

/-! ## The multinomial fibre count

`#{ I : Fin k → Fin n | multIdx I = α } = multinomial(α)`.  Mathlib has `Nat.multinomial` and
`Nat.multinomial_spec : (∏ i ∈ s, (f i)!) * multinomial s f = (∑ i ∈ s, f i)!`, but no counting
lemma; this is it. -/

/-- The set of `k`-tuples with a prescribed multiplicity multi-index. -/
def multIdxFiber (k n : ℕ) (α : Fin n → ℕ) : Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter (fun I : Fin k → Fin n => multIdx I = α)

lemma mem_multIdxFiber {α : Fin n → ℕ} {I : Fin k → Fin n} :
    I ∈ multIdxFiber k n α ↔ multIdx I = α := by
  classical
  simp [multIdxFiber]

/-- The fibre is empty unless the multi-index has total degree `k`. -/
lemma multIdxFiber_eq_empty_of_multiDegree_ne {α : Fin n → ℕ} (hα : Gaussian.multiDegree (n := n) α ≠ k) :
    multIdxFiber k n α = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem (fun I hI => ?_)
  exact hα (by rw [← mem_multIdxFiber.1 hI, multiDegree_multIdx])

/-- Splitting a fibre over `Fin (k+1)` according to the value at `0`.  The piece at `a` is in
bijection with the fibre over `Fin k` of `α − eₐ`, and is empty when `α a = 0`. -/
lemma card_multIdxFiber_succ_slice (α : Fin n → ℕ) (a : Fin n) (ha : α a ≠ 0) :
    ((multIdxFiber (k + 1) n α).filter (fun I => I 0 = a)).card
      = (multIdxFiber k n (Gaussian.subUnit (n := n) α a)).card := by
  classical
  refine Finset.card_bij' (fun I _ => Fin.tail I) (fun J _ => Fin.cons a J) ?_ ?_ ?_ ?_
  · -- `Fin.tail` of a member lands in the smaller fibre
    intro I hI
    rw [Finset.mem_filter, mem_multIdxFiber] at hI
    obtain ⟨hmul, h0⟩ := hI
    refine mem_multIdxFiber.2 ?_
    funext i
    have hcons : (Fin.cons (I 0) (Fin.tail I) : Fin (k + 1) → Fin n) = I := Fin.cons_self_tail I
    have := congrFun (multIdx_cons (k := k) (I 0) (Fin.tail I)) i
    rw [hcons, hmul] at this
    -- `α i = (if I 0 = i then 1 else 0) + multIdx (tail I) i`, and `I 0 = a`
    rw [h0] at this
    simp only [Gaussian.subUnit]
    split_ifs at this ⊢ with hia <;> omega
  · -- `Fin.cons a` of a member of the smaller fibre lands back
    intro J hJ
    rw [mem_multIdxFiber] at hJ
    refine Finset.mem_filter.2 ⟨mem_multIdxFiber.2 ?_, by simp⟩
    rw [multIdx_cons, hJ]
    funext i
    simp only [Gaussian.subUnit]
    split_ifs with hia
    · subst hia
      omega
    · omega
  · intro I hI
    rw [Finset.mem_filter] at hI
    rw [← hI.2]
    exact Fin.cons_self_tail I
  · intro J _
    funext i
    simp [Fin.tail]

/-- **The multinomial fibre count.**  The number of `k`-tuples from `Fin n` whose multiplicity
multi-index is `α` is the multinomial coefficient `k! / ∏ᵢ (αᵢ)!`. -/
theorem card_multIdxFiber (k n : ℕ) (α : Fin n → ℕ) (hα : Gaussian.multiDegree (n := n) α = k) :
    (multIdxFiber k n α).card = Nat.multinomial Finset.univ α := by
  classical
  induction k generalizing α with
  | zero =>
      have hα0 : α = 0 := by
        funext i
        have : ∑ j : Fin n, α j = 0 := hα
        have := (Finset.sum_eq_zero_iff.1 this) i (Finset.mem_univ i)
        simpa using this
      subst hα0
      have huniv : multIdxFiber 0 n (0 : Fin n → ℕ) = Finset.univ := by
        refine Finset.eq_univ_of_forall (fun I => mem_multIdxFiber.2 ?_)
        funext i
        simp [multIdx]
      rw [huniv]
      have : Fintype.card (Fin 0 → Fin n) = 1 := by simp
      rw [Finset.card_univ, this]
      -- `multinomial univ 0 = 1`
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) (0 : Fin n → ℕ)
      simpa using hspec.symm
  | succ k ih =>
      -- Split the fibre according to the value at `0`.
      have hsplit : (multIdxFiber (k + 1) n α).card
          = ∑ a : Fin n, ((multIdxFiber (k + 1) n α).filter (fun I => I 0 = a)).card :=
        Finset.card_eq_sum_card_fiberwise (fun I _ => Finset.mem_univ (I 0))
      -- Each slice has cardinality `multinomial (α − eₐ)`, and `0` when `α a = 0`.
      have hslice : ∀ a : Fin n,
          ((multIdxFiber (k + 1) n α).filter (fun I => I 0 = a)).card
            * ∏ i : Fin n, (α i).factorial
          = Nat.factorial k * α a := by
        intro a
        by_cases ha : α a = 0
        · -- the slice is empty
          have hempty : (multIdxFiber (k + 1) n α).filter (fun I => I 0 = a) = ∅ := by
            refine Finset.eq_empty_of_forall_notMem (fun I hI => ?_)
            rw [Finset.mem_filter, mem_multIdxFiber] at hI
            obtain ⟨hmul, h0⟩ := hI
            have : multIdx I a = α a := congrFun hmul a
            rw [ha] at this
            have hpos : 0 < multIdx I a := by
              rw [multIdx_apply]
              refine Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨0, Finset.mem_univ 0, ?_⟩
              rw [h0]
              simp
            omega
          rw [hempty, ha]
          simp
        · -- the slice is the fibre of `α − eₐ`
          have hdeg : Gaussian.multiDegree (n := n) (Gaussian.subUnit (n := n) α a) = k := by
            rw [Gaussian.multiDegree_subUnit (n := n) α a (Nat.one_le_iff_ne_zero.2 ha), hα]
            omega
          rw [card_multIdxFiber_succ_slice (k := k) α a ha, ih _ hdeg]
          -- `multinomial (α − eₐ) * ∏ (α i)! = k! * α a`
          have hprod : ∏ i : Fin n, (α i).factorial
              = α a * ∏ i : Fin n, ((Gaussian.subUnit (n := n) α a) i).factorial := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase _ (fun i => ((Gaussian.subUnit (n := n) α a) i).factorial)
                (Finset.mem_univ a)]
            have herase : ∏ i ∈ Finset.univ.erase a, ((Gaussian.subUnit (n := n) α a) i).factorial
                = ∏ i ∈ Finset.univ.erase a, (α i).factorial := by
              refine Finset.prod_congr rfl (fun i hi => ?_)
              have hai : a ≠ i := fun h => (Finset.mem_erase.1 hi).1 h.symm
              simp [Gaussian.subUnit, hai]
            rw [herase]
            have hfa : (α a).factorial = α a * ((Gaussian.subUnit (n := n) α a) a).factorial := by
              simp only [Gaussian.subUnit]
              obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero ha
              rw [hp]
              simp [Nat.factorial_succ]
            rw [hfa, mul_assoc]
          rw [hprod, ← mul_assoc, mul_comm (Nat.multinomial Finset.univ (Gaussian.subUnit (n := n) α a))
            (α a), mul_assoc]
          have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin n))
            (Gaussian.subUnit (n := n) α a)
          have : (∏ i : Fin n, ((Gaussian.subUnit (n := n) α a) i).factorial)
              * Nat.multinomial Finset.univ (Gaussian.subUnit (n := n) α a) = Nat.factorial k := by
            rw [hspec]
            exact congrArg Nat.factorial hdeg
          rw [mul_comm (Nat.multinomial Finset.univ (Gaussian.subUnit (n := n) α a)), this, mul_comm]
      -- Sum the slices.
      have hP : 0 < ∏ i : Fin n, (α i).factorial :=
        Finset.prod_pos (fun i _ => Nat.factorial_pos _)
      have hsum : (multIdxFiber (k + 1) n α).card * ∏ i : Fin n, (α i).factorial
          = Nat.factorial (k + 1) := by
        rw [hsplit, Finset.sum_mul]
        rw [Finset.sum_congr rfl (fun a _ => hslice a), ← Finset.mul_sum]
        have : ∑ a : Fin n, α a = k + 1 := hα
        rw [this, mul_comm, Nat.factorial_succ]
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) α
      have hrhs : Nat.multinomial Finset.univ α * ∏ i : Fin n, (α i).factorial
          = Nat.factorial (k + 1) := by
        rw [mul_comm, hspec]
        exact congrArg Nat.factorial hα
      exact Nat.eq_of_mul_eq_mul_right hP (by rw [hsum, hrhs])

/-- Restatement of `card_multIdxFiber` as a filter over `Finset.univ`. -/
theorem card_filter_multIdx_eq (k n : ℕ) (α : Fin n → ℕ) (hα : Gaussian.multiDegree (n := n) α = k) :
    (Finset.univ.filter (fun I : Fin k → Fin n => multIdx I = α)).card
      = Nat.multinomial Finset.univ α := by
  classical
  simpa [multIdxFiber] using card_multIdxFiber k n α hα

/-! ## The Hermite tensors

`H^{(k)}(x)` is the symmetric `k`-tensor with entries `H^{(k)}(x)_{i₁,…,i_k}`.  Since
`φ(x) = ∏ᵢ e^{-xᵢ²/2}` is a product, `(-1)^k φ(x)^{-1} ∂_{i₁}⋯∂_{i_k} φ(x)` factorises across
coordinates into univariate Rodrigues formulas, one per coordinate, with exponent the
multiplicity of that coordinate in `(i₁,…,i_k)`.  That is the definition used here. -/

/-- The entry of the `k`-th Hermite tensor `H^{(k)}(x)` at the index tuple `I`. -/
def hermiteTensorEntry (x : Fin n → ℝ) (I : Fin k → Fin n) : ℝ :=
  Gaussian.hermiteMulti (multIdx I) x

/-- `H^{(0)}(x) = 1`. -/
@[simp] lemma hermiteTensorEntry_zero (x : Fin n → ℝ) (I : Fin 0 → Fin n) :
    hermiteTensorEntry x I = 1 := by
  have : multIdx I = (0 : Fin n → ℕ) := by
    funext i
    simp [multIdx]
  simp [hermiteTensorEntry, this, Gaussian.hermiteMulti_zero]

/-- `H^{(1)}(x) = x`, i.e. `H^{(1)}(x)_i = xᵢ` — the paper's first example. -/
@[simp] lemma hermiteTensorEntry_one (x : Fin n → ℝ) (I : Fin 1 → Fin n) :
    hermiteTensorEntry x I = x (I 0) := by
  have : multIdx I = Gaussian.unitMultiIndex (n := n) (I 0) := by
    funext i
    simp only [multIdx, Gaussian.unitMultiIndex, Fin.sum_univ_one]
  rw [hermiteTensorEntry, this, Gaussian.hermiteMulti_unitMultiIndex]

/-- `He₂(t) = t² − 1`. -/
lemma aeval_hermite_two (t : ℝ) : Polynomial.aeval t (Polynomial.hermite 2) = t ^ 2 - 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one]
  simp
  ring

/-- `H^{(2)}(x) = x^{⊗2} − Iₙ` — the paper's second example. -/
lemma hermiteTensorEntry_two (x : Fin n → ℝ) (I : Fin 2 → Fin n) :
    hermiteTensorEntry x I = x (I 0) * x (I 1) - (if I 0 = I 1 then 1 else 0) := by
  classical
  by_cases h : I 0 = I 1
  · -- `multIdx I = 2 • e_{I 0}`, and `He₂(t) = t² − 1`
    have hm : multIdx I = fun i => if I 0 = i then 2 else 0 := by
      funext i
      simp only [multIdx, Fin.sum_univ_two, ← h]
      by_cases hi : I 0 = i <;> simp [hi]
    have hprod : Gaussian.hermiteMulti (n := n) (fun i => if I 0 = i then 2 else 0) x
        = Polynomial.aeval (x (I 0)) (Polynomial.hermite 2) := by
      rw [Gaussian.hermiteMulti, Finset.prod_eq_single (I 0)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hcontra
        exact absurd (Finset.mem_univ (I 0)) hcontra
    rw [hermiteTensorEntry, hm, hprod, aeval_hermite_two, ite_eq_left h, ← h]
    ring
  · -- distinct indices: `multIdx I = e_{I 0} + e_{I 1}` and the product is `x_{I 0} x_{I 1}`
    have hm : multIdx I = fun i => (if I 0 = i then 1 else 0) + (if I 1 = i then 1 else 0) := by
      funext i
      simp only [multIdx, Fin.sum_univ_two]
    have hprod : Gaussian.hermiteMulti (n := n)
        (fun i => (if I 0 = i then 1 else 0) + (if I 1 = i then 1 else 0)) x
        = x (I 0) * x (I 1) := by
      rw [Gaussian.hermiteMulti]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (I 0))]
      rw [← Finset.prod_erase_mul (Finset.univ.erase (I 0)) _
        (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ (I 1)⟩)]
      have hone : ∀ j ∈ (Finset.univ.erase (I 0)).erase (I 1),
          Polynomial.aeval (x j)
            (Polynomial.hermite ((if I 0 = j then 1 else 0) + (if I 1 = j then 1 else 0)))
            = 1 := by
        intro j hj
        have hj1 : j ≠ I 1 := (Finset.mem_erase.1 hj).1
        have hj0 : j ≠ I 0 := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hj)).1
        simp [Ne.symm hj0, Ne.symm hj1]
      rw [Finset.prod_congr rfl hone]
      simp [h, Ne.symm h]
      ring
    rw [hermiteTensorEntry, hm, ite_eq_right h, hprod]
    ring

/-- The multilinear form attached to `H^{(k)}(x)`:
`H^{(k)}(x)[y₁,…,y_k] = ∑_I H^{(k)}(x)_I ∏ⱼ (yⱼ)_{Iⱼ}`.  This is the form in which the paper
writes `P T[x₁,…,x_k] = T[P x₁,…,P x_k]`. Allowing arbitrary vectors supports the
projection identity `P_{θ^⊥} b_k(f) = b_k(f_θ)`, proved as
`projPerp_barycenter_eq_barycenter_marginal` in `UniqueGames.EldanMoshkovitz.Marginal`. -/
def hermiteTensorForm (x : Fin n → ℝ) (y : Fin k → (Fin n → ℝ)) : ℝ :=
  ∑ I : Fin k → Fin n, hermiteTensorEntry x I * ∏ j : Fin k, y j (I j)

/-- Evaluating the multilinear form on standard basis vectors returns the entry. -/
lemma hermiteTensorForm_basis (x : Fin n → ℝ) (I₀ : Fin k → Fin n) :
    hermiteTensorForm x (fun j => fun i => if i = I₀ j then (1 : ℝ) else 0)
      = hermiteTensorEntry x I₀ := by
  classical
  rw [hermiteTensorForm, Finset.sum_eq_single I₀]
  · simp
  · intro I _ hI
    have : ∏ j : Fin k, (if I j = I₀ j then (1 : ℝ) else 0) = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, I j ≠ I₀ j := by
        by_contra hcon
        exact hI (funext fun j => not_not.1 (fun h => hcon ⟨j, h⟩))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ I₀) h

/-! ## The `k`-barycenter `b_k(f)` and its Hilbert–Schmidt norm -/

/-- The paper's `k`-barycenter `b_k(f) = ∫ H^{(k)}(x) f(x) dγ(x)`, entrywise. -/
def barycenter (k : ℕ) (f : (Fin n → ℝ) → ℝ) (I : Fin k → Fin n) : ℝ :=
  ∫ x, f x * hermiteTensorEntry x I ∂(gaussianPi n)

/-- The squared Hilbert–Schmidt norm `‖b_k(f)‖²_HS = ∑_I b_k(f)_I²`, the paper's `α_k(f)²`. -/
def hsNormSqBarycenter (k : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ I : Fin k → Fin n, (barycenter k f I) ^ 2

/-- The barycenter entry is the (unnormalized) Hermite coefficient at the multiplicity index. -/
lemma barycenter_eq_hermiteCoeff_mul (k : ℕ) (f : (Fin n → ℝ) → ℝ) (I : Fin k → Fin n) :
    barycenter k f I
      = Gaussian.hermiteCoeff (n := n) f (multIdx I) * ∏ i : Fin n, Real.sqrt (((multIdx I i).factorial : ℝ)) := by
  have hpos : (0 : ℝ) < ∏ i : Fin n, Real.sqrt (((multIdx I i).factorial : ℝ)) :=
    Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
  simp only [barycenter, Gaussian.hermiteCoeff, hermiteTensorEntry]
  field_simp

/-- Squaring the normalizing product returns the product of the factorials. -/
lemma sq_prod_sqrt_factorial (α : Fin n → ℕ) :
    (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) ^ 2 = ∏ i : Fin n, ((α i).factorial : ℝ) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (Nat.cast_nonneg _))

/-- Entrywise: `b_k(f)_I² = f̂(multIdx I)² · ∏ᵢ (multIdx I i)!`. -/
lemma sq_barycenter (k : ℕ) (f : (Fin n → ℝ) → ℝ) (I : Fin k → Fin n) :
    (barycenter k f I) ^ 2
      = (Gaussian.hermiteCoeff (n := n) f (multIdx I)) ^ 2 * ∏ i : Fin n, ((multIdx I i).factorial : ℝ) := by
  rw [barycenter_eq_hermiteCoeff_mul, mul_pow, sq_prod_sqrt_factorial]

/-- **The Hilbert–Schmidt Parseval identity.**  `‖b_k(f)‖²_HS = k! · ∑_{|α| = k} f̂(α)²`.
The constant `k!` is exact and does not depend on the dimension `n`. -/
theorem hsNormSqBarycenter_eq (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    hsNormSqBarycenter k f
      = (Nat.factorial k : ℝ)
        * ∑ α ∈ levelMultiIndexFinset n k, (Gaussian.hermiteCoeff (n := n) f α) ^ 2 := by
  classical
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)), multIdx I ∈ levelMultiIndexFinset n k :=
    fun I _ => multIdx_mem_levelMultiIndexFinset I
  rw [hsNormSqBarycenter, ← Finset.sum_fiberwise_of_maps_to hmaps
    (fun I => (barycenter k f I) ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  have hdeg : Gaussian.multiDegree (n := n) α = k := mem_levelMultiIndexFinset_iff.1 hα
  -- On the fibre over `α` the summand is constant.
  have hconst : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)).filter (fun I => multIdx I = α),
      (barycenter k f I) ^ 2
        = (Gaussian.hermiteCoeff (n := n) f α) ^ 2 * ∏ i : Fin n, ((α i).factorial : ℝ) := by
    intro I hI
    have hI' : multIdx I = α := (Finset.mem_filter.1 hI).2
    rw [sq_barycenter, hI']
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_multIdx_eq k n α hdeg,
    nsmul_eq_mul]
  -- `multinomial(α) · ∏ αᵢ! = k!`
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) α
  have hnat : Nat.multinomial Finset.univ α * ∏ i : Fin n, (α i).factorial = Nat.factorial k := by
    rw [mul_comm, hspec]
    exact congrArg Nat.factorial hdeg
  have hcast : (Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin n, ((α i).factorial : ℝ)
      = (Nat.factorial k : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, hnat]
  calc (Nat.multinomial Finset.univ α : ℝ)
        * ((Gaussian.hermiteCoeff (n := n) f α) ^ 2 * ∏ i : Fin n, ((α i).factorial : ℝ))
      = ((Nat.multinomial Finset.univ α : ℝ) * ∏ i : Fin n, ((α i).factorial : ℝ))
          * (Gaussian.hermiteCoeff (n := n) f α) ^ 2 := by ring
    _ = (Nat.factorial k : ℝ) * (Gaussian.hermiteCoeff (n := n) f α) ^ 2 := by rw [hcast]

/-- **`‖b_k(f)‖²_HS = k! · ‖f^{=k}‖²_{L²(γⁿ)}`** for `f ∈ L²(γⁿ)`. This identity makes the paper's
Theorem 6.1 (a statement about Hermite tensors) and the level-defect statement of
`UniqueGames.EldanMoshkovitz.LevelDecomposition` (a statement about `L²` norms) the same
assertion, up to the `k`-dependent constant `k!`. -/
theorem hsNormSqBarycenter_eq_factorial_mul_levelProj (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n)) :
    hsNormSqBarycenter k f
      = (Nat.factorial k : ℝ) * ‖levelProjL2 (n := n) k (hf.toLp f)‖ ^ 2 := by
  rw [hsNormSqBarycenter_eq, norm_sq_levelProjL2]
  congr 1
  exact Finset.sum_congr rfl
    (fun α _ => by rw [hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf α])

/-! ## Reconstruction: `f^{=k}` from `b_k(f)`

The paper's displayed identity `f^{=k}(x) = (1/k!)⟨H^{(k)}(x), b_k(f)⟩_HS`.  Together with
`hsNormSqBarycenter_eq_factorial_mul_levelProj` this says that `b_k(f)` carries exactly the
information of the level-`k` part of `f`, with the dictionary `k!`. -/

/-- Pointwise formula for the level-`k` truncation (mirror of `mvEval_lowDegreeTruncMv`). -/
lemma mvEval_levelTruncMv (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    mvEval (levelTruncMv (n := n) k f)
      = fun x => ∑ α ∈ levelMultiIndexFinset n k,
          Gaussian.hermiteCoeff (n := n) f α * Gaussian.hermiteNormalizedMulti (n := n) α x := by
  funext x
  show MvPolynomial.eval x (levelTruncMv (n := n) k f) = _
  rw [levelTruncMv, map_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [MvPolynomial.smul_eval]
  congr 1
  exact congrFun (mvEval_hermiteNormalizedMv (n := n) α) x

/-- **The paper's reconstruction identity**, `f^{=k}(x) = (1/k!)·⟨H^{(k)}(x), b_k(f)⟩_HS`, in the
cleared form `⟨H^{(k)}(x), b_k(f)⟩_HS = k!·f^{=k}(x)`. -/
theorem hsInner_hermiteTensor_barycenter (k : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ∑ I : Fin k → Fin n, hermiteTensorEntry x I * barycenter k f I
      = (Nat.factorial k : ℝ) * mvEval (levelTruncMv (n := n) k f) x := by
  classical
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)),
      multIdx I ∈ levelMultiIndexFinset n k := fun I _ => multIdx_mem_levelMultiIndexFinset I
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun I => hermiteTensorEntry x I * barycenter k f I),
    mvEval_levelTruncMv, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α hα => ?_)
  have hdeg : Gaussian.multiDegree (n := n) α = k := mem_levelMultiIndexFinset_iff.1 hα
  have hPpos : (0 : ℝ) < ∏ i : Fin n, Real.sqrt (((α i).factorial : ℝ)) :=
    Finset.prod_pos (fun i _ => Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
  -- On the fibre over `α` the summand is constant.
  have hconst : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)).filter (fun I => multIdx I = α),
      hermiteTensorEntry x I * barycenter k f I
        = Gaussian.hermiteMulti (n := n) α x
          * (Gaussian.hermiteCoeff (n := n) f α * ∏ i : Fin n, Real.sqrt (((α i).factorial : ℝ))) := by
    intro I hI
    have hI' : multIdx I = α := (Finset.mem_filter.1 hI).2
    rw [hermiteTensorEntry, barycenter_eq_hermiteCoeff_mul, hI']
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_multIdx_eq k n α hdeg,
    nsmul_eq_mul]
  -- `multinomial(α) · ∏ᵢ √(αᵢ!)² = k!`
  have hnat : Nat.multinomial Finset.univ α * ∏ i : Fin n, (α i).factorial = Nat.factorial k := by
    rw [mul_comm, Nat.multinomial_spec]
    exact congrArg Nat.factorial hdeg
  have hcast : (Nat.multinomial Finset.univ α : ℝ)
      * (∏ i : Fin n, Real.sqrt (((α i).factorial : ℝ))) ^ 2 = (Nat.factorial k : ℝ) := by
    rw [sq_prod_sqrt_factorial, ← Nat.cast_prod, ← Nat.cast_mul, hnat]
  rw [Gaussian.hermiteNormalizedMulti]
  field_simp
  linear_combination (Gaussian.hermiteMulti (n := n) α x * Gaussian.hermiteCoeff (n := n) f α) * hcast

end

end UniqueGames.EldanMoshkovitz
