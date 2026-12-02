import UniqueGames.EldanMoshkovitz.HermiteTensor.Basic
import Gaussian.Hermite.Multi.CoordMul
import Gaussian.Hermite.IntegralZero

/-!
# The three-term recursion for the Hermite tensor, and orthogonal equivariance

`UniqueGames.EldanMoshkovitz.HermiteTensor.Basic` *defines* the Hermite tensor entrywise, by
the coordinate factorisation `H^{(k)}(x)_I = ∏ᵢ He_{αᵢ}(xᵢ)` with `α = multIdx I`.  That definition
is algebraic, but it hides the two structural facts used in §6.1 of Eldan–Moshkovitz
(*Reduction From Non-Unique Games To Boolean Unique Games*):

* `H^{(k)}(x)[y₁,…,y_k]` depends on `x` only through the inner products `⟨x, yⱼ⟩`;
* the tensor is *equivariant* for the orthogonal group.

Both come from the **three-term recursion**

`H^{(k+1)}(x)[y₀,…,y_k] = ⟨x,y₀⟩·H^{(k)}(x)[y₁,…,y_k]
                            − ∑ⱼ ⟨y₀,yⱼ₊₁⟩·H^{(k-1)}(x)[y₁,…,ŷⱼ₊₁,…,y_k]`

(`hermiteTensorForm_succ_succ`), which is the multilinear shadow of the univariate recursion
`He_{m+1}(t) = t·He_m(t) − m·He_{m-1}(t)` (in multivariate form,
`Gaussian.coord_mul_hermiteMulti`).  This file proves it, by splitting the index sum over
`Fin (k+1) → Fin n` at one slot (`Fin.insertNth`) and using the multinomial bookkeeping
`multIdx (p.insertNth b J) = addUnit (multIdx J) b`.

The consequence used later is

`hermiteTensorForm (Q *ᵥ x) (fun j => Q *ᵥ y j) = hermiteTensorForm x y`  for `Q Qᵀ = 1`

(`hermiteTensorForm_mulVec`): the Hermite tensor is `O(n)`-equivariant.
`UniqueGames.EldanMoshkovitz.Marginal` uses it to move an arbitrary unit vector `θ` to a standard
basis vector, where both halves of the paper's equation (15) are coordinate computations; the
last section of this file does those two computations.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators
open BigOperators Finset Matrix
open Gaussian.Hermite

noncomputable section

variable {k n : ℕ}

/-! ## Splitting a sum over tensor indices at one slot -/

/-- Splitting the sum over index tuples `Fin (k+1) → Fin n` at the first slot. -/
lemma sum_cons_index {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → Fin n) → M) :
    ∑ I : Fin (k + 1) → Fin n, F I
      = ∑ a : Fin n, ∑ J : Fin k → Fin n, F (Fin.cons a J) := by
  classical
  have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n))
    (fun q : Fin n × (Fin k → Fin n) => F (Fin.cons q.1 q.2)) F (fun q => rfl)
  rw [← h, Fintype.sum_prod_type]

/-- Splitting the sum over index tuples `Fin (k+1) → Fin n` at an arbitrary slot `p`. -/
lemma sum_insertNth_index {M : Type*} [AddCommMonoid M] (p : Fin (k + 1))
    (F : (Fin (k + 1) → Fin n) → M) :
    ∑ I : Fin (k + 1) → Fin n, F I
      = ∑ b : Fin n, ∑ J : Fin k → Fin n, F (p.insertNth b J) := by
  classical
  have h := Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (k + 1) => Fin n) p)
    (fun q : Fin n × (Fin k → Fin n) => F (p.insertNth q.1 q.2)) F (fun q => rfl)
  rw [← h, Fintype.sum_prod_type]

/-! ## Multiplicity bookkeeping -/

lemma addUnit_eq_add_ite (α : Fin n → ℕ) (b : Fin n) :
    addUnit (n := n) α b = fun i => (if b = i then 1 else 0) + α i := by
  funext i
  by_cases h : b = i <;> simp [addUnit, h, Nat.add_comm]

/-- Inserting a coordinate `b` at the slot `p` bumps the multiplicity at `b` by one. -/
lemma multIdx_insertNth (p : Fin (k + 1)) (b : Fin n) (J : Fin k → Fin n) :
    multIdx (p.insertNth b J) = addUnit (n := n) (multIdx J) b := by
  classical
  funext i
  rw [addUnit_eq_add_ite]
  simp only [multIdx]
  conv_lhs => rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Removing the coordinate that was just inserted. -/
lemma subUnit_addUnit (α : Fin n → ℕ) (b : Fin n) :
    subUnit (n := n) (addUnit (n := n) α b) b = α := by
  funext i
  by_cases h : b = i <;> simp [subUnit, addUnit, h]

/-- `multIdx J` weights a sum over coordinates exactly as the tuple `J` does. -/
lemma sum_multIdx_mul (J : Fin k → Fin n) (G : Fin n → ℝ) :
    ∑ a : Fin n, (multIdx J a : ℝ) * G a = ∑ j : Fin k, G (J j) := by
  classical
  have hc : ∀ a : Fin n, (multIdx J a : ℝ) = ∑ j : Fin k, (if J j = a then (1 : ℝ) else 0) := by
    intro a
    rw [multIdx_apply]
    push_cast
    simp
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

/-! ## The entry recursion -/

/-- The Hermite tensor entry after prepending a coordinate: the multilinear shadow of
`He_{m+1}(t) = t·He_m(t) − m·He_{m-1}(t)`. -/
lemma hermiteTensorEntry_cons (x : Fin n → ℝ) (a : Fin n) (J : Fin k → Fin n) :
    hermiteTensorEntry x (Fin.cons a J : Fin (k + 1) → Fin n)
      = x a * hermiteTensorEntry x J
        - (multIdx J a : ℝ) * hermiteMulti (n := n) (subUnit (n := n) (multIdx J) a) x := by
  have hm : multIdx (Fin.cons a J : Fin (k + 1) → Fin n) = addUnit (n := n) (multIdx J) a := by
    rw [multIdx_cons, addUnit_eq_add_ite]
  have h := coord_mul_hermiteMulti (n := n) (multIdx J) a x
  simp only [hermiteTensorEntry, hm]
  linarith [h]

/-! ## The tensor form: base cases and the three-term recursion -/

@[simp] lemma hermiteTensorForm_zero_slots (x : Fin n → ℝ) (y : Fin 0 → (Fin n → ℝ)) :
    hermiteTensorForm x y = 1 := by
  classical
  simp only [hermiteTensorForm, hermiteTensorEntry_zero]
  simp

lemma hermiteTensorForm_one_slot (x : Fin n → ℝ) (y : Fin 1 → (Fin n → ℝ)) :
    hermiteTensorForm x y = x ⬝ᵥ y 0 := by
  classical
  rw [hermiteTensorForm, dotProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
      (fun I : Fin 1 → Fin n => hermiteTensorEntry x I * ∏ j : Fin 1, y j (I j))
      (fun a : Fin n => x a * y 0 a) (fun I => ?_)
  simp [hermiteTensorEntry_one, Equiv.funUnique]

/-- **The three-term recursion for the Hermite tensor.**
`H(x)[y₀, y₁, …] = ⟨x, y₀⟩ H(x)[y₁, …] − ∑_j ⟨y₀, y_{j+1}⟩ H(x)[y₁, …, ŷ_{j+1}, …]`.
By induction it shows that `H^{(k)}(x)[y₁,…,y_k]` depends on `x` only through the inner products
`⟨x, yⱼ⟩` (and on the `⟨yᵢ, yⱼ⟩`). -/
theorem hermiteTensorForm_succ_succ (x : Fin n → ℝ) (y : Fin (k + 2) → (Fin n → ℝ)) :
    hermiteTensorForm x y
      = (x ⬝ᵥ y 0) * hermiteTensorForm x (Fin.tail y)
        - ∑ j : Fin (k + 1), (y 0 ⬝ᵥ y j.succ)
            * hermiteTensorForm x (Fin.removeNth j (Fin.tail y)) := by
  classical
  rw [hermiteTensorForm, sum_cons_index]
  -- expand the entry recursion and the product at the first slot
  have hstep : ∀ (a : Fin n) (J : Fin (k + 1) → Fin n),
      hermiteTensorEntry x (Fin.cons a J)
          * ∏ j : Fin (k + 2), y j ((Fin.cons a J : Fin (k + 2) → Fin n) j)
        = (x a * y 0 a) * (hermiteTensorEntry x J * ∏ j : Fin (k + 1), (Fin.tail y) j (J j))
          - (multIdx J a : ℝ)
              * ((hermiteMulti (n := n) (subUnit (n := n) (multIdx J) a) x * y 0 a)
                  * ∏ j : Fin (k + 1), (Fin.tail y) j (J j)) := by
    intro a J
    rw [hermiteTensorEntry_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring
  simp only [hstep, Finset.sum_sub_distrib]
  congr 1
  · -- the `⟨x, y₀⟩` term
    rw [hermiteTensorForm, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  · -- the correction terms
    rw [Finset.sum_comm]
    have hinner : ∀ J : Fin (k + 1) → Fin n,
        ∑ a : Fin n, (multIdx J a : ℝ)
            * ((hermiteMulti (n := n) (subUnit (n := n) (multIdx J) a) x * y 0 a)
                * ∏ j : Fin (k + 1), (Fin.tail y) j (J j))
          = ∑ j : Fin (k + 1),
              (hermiteMulti (n := n) (subUnit (n := n) (multIdx J) (J j)) x * y 0 (J j))
                * ∏ j' : Fin (k + 1), (Fin.tail y) j' (J j') :=
      fun J => sum_multIdx_mul J _
    simp only [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    -- split `J` at the slot `j`
    rw [sum_insertNth_index j]
    rw [hermiteTensorForm, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    have hJj : (j.insertNth b K : Fin (k + 1) → Fin n) j = b :=
      Fin.insertNth_apply_same (α := fun _ => Fin n) j b K
    have hmul : subUnit (n := n) (multIdx (j.insertNth b K))
          ((j.insertNth b K : Fin (k + 1) → Fin n) j) = multIdx K := by
      rw [hJj, multIdx_insertNth, subUnit_addUnit]
    have hprod : ∏ j' : Fin (k + 1),
          (Fin.tail y) j' ((j.insertNth b K : Fin (k + 1) → Fin n) j')
        = (Fin.tail y) j b * ∏ m : Fin k, (Fin.removeNth j (Fin.tail y)) m (K m) := by
      rw [Fin.prod_univ_succAbove
        (fun j' => (Fin.tail y) j' ((j.insertNth b K : Fin (k + 1) → Fin n) j')) j]
      congr 1
      · rw [hJj]
      · exact Finset.prod_congr rfl (fun m _ => by
          rw [Fin.insertNth_apply_succAbove]
          rfl)
    rw [hmul, hJj, hprod]
    simp only [hermiteTensorEntry, Fin.tail]
    ring

/-! ## Orthogonal equivariance -/

lemma dotProduct_mulVec_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (u v : Fin n → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have hQ' : IsCoIsometry Q.transpose := by
    have : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
      rw [Matrix.transpose_transpose]
    rw [IsCoIsometry, this]
    exact mul_eq_one_comm.1 hQ
  have h := dotProduct_embed hQ' u v
  simpa [embed, Matrix.transpose_transpose] using h

/-- **The Hermite tensor is `O(n)`-equivariant.**  Proved from the three-term recursion: every
ingredient of the recursion is an inner product, and `Q` preserves inner products. -/
theorem hermiteTensorForm_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) : ∀ (k : ℕ) (y : Fin k → (Fin n → ℝ)),
      hermiteTensorForm (Q *ᵥ x) (fun j => Q *ᵥ y j) = hermiteTensorForm x y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => intro y; simp
    | 1 =>
        intro y
        rw [hermiteTensorForm_one_slot, hermiteTensorForm_one_slot]
        exact dotProduct_mulVec_mulVec hQ x (y 0)
    | (m + 2) =>
        intro y
        rw [hermiteTensorForm_succ_succ, hermiteTensorForm_succ_succ]
        have htail : Fin.tail (fun j => Q *ᵥ y j) = fun j => Q *ᵥ (Fin.tail y) j := rfl
        rw [htail]
        have h1 := ih (m + 1) (by omega) (Fin.tail y)
        rw [dotProduct_mulVec_mulVec hQ, h1]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hrem : Fin.removeNth j (fun j' => Q *ᵥ (Fin.tail y) j')
            = fun m' => Q *ᵥ (Fin.removeNth j (Fin.tail y)) m' := rfl
        rw [hrem, dotProduct_mulVec_mulVec hQ, ih m (by omega) (Fin.removeNth j (Fin.tail y))]

/-! ## The tensor along a coordinate axis

Both halves of the paper's equation (15) are, for `θ` a *standard basis vector* `e_l`, plain
coordinate computations: the projection `P_{e_l^⊥}` zeroes the `l`-th coordinate. This section
does those two computations. `UniqueGames.EldanMoshkovitz.Marginal` transports them to an
arbitrary unit vector using `hermiteTensorForm_mulVec`. -/

open MeasureTheory ProbabilityTheory in
/-- `hermiteMulti α` only sees the coordinates at which `α` is nonzero. -/
lemma hermiteMulti_congr {α : Fin n → ℕ} {x x' : Fin n → ℝ}
    (h : ∀ i, α i ≠ 0 → x i = x' i) :
    hermiteMulti (n := n) α x = hermiteMulti (n := n) α x' := by
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : α i = 0
  · simp [hi]
  · rw [h i hi]

/-- A coordinate does not occur in a tensor index tuple exactly when its multiplicity is `0`. -/
lemma multIdx_eq_zero_iff (I : Fin k → Fin n) (l : Fin n) :
    multIdx I l = 0 ↔ ∀ j, I j ≠ l := by
  classical
  rw [multIdx_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro h j hj
    have := h j (Finset.mem_univ j)
    rw [ite_eq_left hj] at this
    exact one_ne_zero this
  · intro h j _
    rw [ite_eq_right (h j)]

/-- **The algebraic half of (15) along an axis.**  If every test vector has vanishing `l`-th
coordinate, the Hermite tensor form does not see the `l`-th coordinate of `x` either. -/
theorem hermiteTensorForm_congr_of_coord (l : Fin n) {x x' : Fin n → ℝ}
    (hxx : ∀ i, i ≠ l → x i = x' i) (y : Fin k → (Fin n → ℝ)) (hy : ∀ j, y j l = 0) :
    hermiteTensorForm x y = hermiteTensorForm x' y := by
  classical
  refine Finset.sum_congr rfl (fun I _ => ?_)
  by_cases hI : ∀ j, I j ≠ l
  · have hzero : multIdx I l = 0 := (multIdx_eq_zero_iff I l).2 hI
    have : hermiteTensorEntry x I = hermiteTensorEntry x' I := by
      refine hermiteMulti_congr (fun i hi => hxx i ?_)
      intro hil
      exact hi (hil ▸ hzero)
    rw [this]
  · push Not at hI
    obtain ⟨j, hj⟩ := hI
    have hp : ∏ j' : Fin k, y j' (I j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; exact hy j)
    rw [hp, mul_zero, mul_zero]

/-- Factoring `hermiteMulti` at a single coordinate. -/
lemma hermiteMulti_update_eq (l : Fin n) (v : Fin n → ℝ) (α : Fin n → ℕ) (t : ℝ) :
    hermiteMulti (n := n) α (Function.update v l t)
      = Polynomial.aeval t (Polynomial.hermite (α l))
        * ∏ i ∈ Finset.univ.erase l, Polynomial.aeval (v i) (Polynomial.hermite (α i)) := by
  classical
  rw [hermiteMulti, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hil : i ≠ l := (Finset.mem_erase.1 hi).1
    rw [Function.update_of_ne hil]

open MeasureTheory ProbabilityTheory in
lemma integrable_hermiteMulti_update (l : Fin n) (v : Fin n → ℝ) (α : Fin n → ℕ) :
    Integrable (fun t => hermiteMulti (n := n) α (Function.update v l t)) (gaussianReal 0 1) := by
  simp only [hermiteMulti_update_eq l v α]
  exact (hermite_integrable_gaussianReal (α l)).mul_const _

open MeasureTheory ProbabilityTheory in
/-- Averaging `hermiteMulti` over one coordinate: the average is the value at `0` when that
coordinate does not occur in `α`, and `0` otherwise, since `∫ He_m dγ = 0` for `m ≥ 1`. -/
lemma integral_hermiteMulti_update (l : Fin n) (v : Fin n → ℝ) (α : Fin n → ℕ) :
    ∫ t, hermiteMulti (n := n) α (Function.update v l t) ∂(gaussianReal 0 1)
      = if α l = 0 then hermiteMulti (n := n) α v else 0 := by
  classical
  simp only [hermiteMulti_update_eq l v α]
  rw [integral_mul_const]
  by_cases hα : α l = 0
  · rw [ite_eq_left hα, hα]
    have h1 : ∫ t : ℝ, Polynomial.aeval t (Polynomial.hermite 0) ∂(gaussianReal 0 1) = 1 :=
      integral_hermite_zero
    rw [h1, one_mul]
    have hv := hermiteMulti_update_eq l v α (v l)
    rw [Function.update_eq_self] at hv
    rw [hv, hα]
    simp
  · rw [ite_eq_right hα, integral_hermite_pos_zero (α l) (Nat.one_le_iff_ne_zero.2 hα), zero_mul]

open MeasureTheory ProbabilityTheory in
/-- **The analytic half of (15) along an axis.**  Averaging the Hermite tensor over the `l`-th
coordinate is the same as zeroing the `l`-th coordinate of every test vector — i.e. as applying
`P_{e_l^⊥}` to the tensor. -/
theorem integral_hermiteTensorForm_update (l : Fin n) (v : Fin n → ℝ)
    (z : Fin k → (Fin n → ℝ)) :
    ∫ t, hermiteTensorForm (Function.update v l t) z ∂(gaussianReal 0 1)
      = hermiteTensorForm v (fun j => Function.update (z j) l 0) := by
  classical
  have hsum : ∀ t : ℝ, hermiteTensorForm (Function.update v l t) z
      = ∑ I : Fin k → Fin n,
          hermiteMulti (n := n) (multIdx I) (Function.update v l t) * ∏ j, z j (I j) :=
    fun t => rfl
  simp only [hsum]
  rw [integral_finsetSum _ (fun I _ => (integrable_hermiteMulti_update l v (multIdx I)).mul_const _)]
  rw [hermiteTensorForm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [integral_mul_const, integral_hermiteMulti_update]
  by_cases hI : multIdx I l = 0
  · rw [ite_eq_left hI]
    show hermiteMulti (n := n) (multIdx I) v * _ = hermiteTensorEntry v I * _
    rw [hermiteTensorEntry]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Function.update_of_ne ((multIdx_eq_zero_iff I l).1 hI j)]
  · rw [ite_eq_right hI, zero_mul]
    obtain ⟨j, hj⟩ : ∃ j, I j = l := by
      by_contra hcon
      push Not at hcon
      exact hI ((multIdx_eq_zero_iff I l).2 hcon)
    have hp : ∏ j' : Fin k, Function.update (z j') l (0 : ℝ) (I j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; simp)
    rw [hp, mul_zero]

end

end UniqueGames.EldanMoshkovitz
