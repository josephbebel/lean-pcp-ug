import UniqueGames.EldanMoshkovitz.Marginal

/-!
# The Hermite tensor under a rectangular co-isometry

`UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion` proves `O(n)`-equivariance of the Hermite
tensor, `H^{(k)}(Qx)[Qy₁,…,Qy_k] = H^{(k)}(x)[y₁,…,y_k]` for a **square** co-isometry `Q`.  The
comparison between random frames and the sphere in §6 of Eldan–Moshkovitz (*Reduction From
Non-Unique Games To Boolean Unique Games*) needs the **rectangular** version: for
`A : Matrix (Fin m) (Fin n) ℝ` with `A Aᵀ = 1` — a co-isometry, i.e. an orthonormal `m`-frame in
`ℝⁿ` — the `m`-dimensional Hermite tensor at `A x` is the `A`-contraction of the `n`-dimensional
one at `x`:

`H^{(m,k)}(A x)[u₁,…,u_k] = H^{(n,k)}(x)[Aᵀ u₁,…,Aᵀ u_k]`   (`hermiteTensorForm_mulVec_coisometry`)

and, entrywise,

`H^{(m,k)}(A x)_J = ∑_{I} H^{(n,k)}(x)_I ∏_j A (J j) (I j)`  (`hermiteTensorEntry_mulVec`).

## Proof and use

The square case is a special case (`Aᵀ u = Qᵀ u`, and `Q Qᵀ = 1` makes `Qᵀ` an isometry), but the
rectangular case is *not* a corollary of it: the two sides live in different dimensions.  The
proof is nevertheless the same induction on the three-term recursion
`hermiteTensorForm_succ_succ`, because every ingredient of that recursion is an inner product and
both inner products in sight are preserved:

* `⟨A x, u⟩_{ℝᵐ} = ⟨x, Aᵀ u⟩_{ℝⁿ}` — the adjoint identity, true for *any* `A`;
* `⟨Aᵀ u, Aᵀ v⟩_{ℝⁿ} = ⟨u, v⟩_{ℝᵐ}` — this is exactly `A Aᵀ = 1`, i.e. `Aᵀ` is an isometry.

The entrywise form is what identifies the level-`k` Hermite content of a restricted function:
since `hermiteTensorEntry x I = He_{multIdx I}(x)` and `multIdx I` has total degree exactly `k`,
it says that `He_β(A x)`, for `|β| = k`, is a **linear combination of the `He_α` with `|α| = k`**
(`hermiteMulti_multIdx_mulVec`, below).  In other words: pulling back along
an orthonormal frame preserves the Hermite grading, which is the algebraic half of the comparison
between `levelDefect k f A` and `P_{θ^⊥}(b_k(f;θ) − b_k(f))`.

The file also proves that contracting a tensor on `ℝⁿ` with the rows of `A` (`applyRectTensor`)
preserves its squared norm after the orthogonal projection `Aᵀ A` is applied in every slot
(`norm_sq_applyRectTensor_eq_norm_sq_applyTensor`).

Nothing here needs `m + 1 = n`; any `m ≤ n` frame works, and `m = n` recovers the square case.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators
open BigOperators Finset Matrix
open Gaussian.Hermite

noncomputable section

variable {k m n : ℕ}

/-! ## The two inner-product identities -/

/-- The adjoint identity `⟨A x, u⟩ = ⟨x, Aᵀ u⟩`.  No hypothesis on `A`. -/
lemma dotProduct_mulVec_left (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ u = x ⬝ᵥ (A.transpose *ᵥ u) := by
  calc (A *ᵥ x) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
    _ = (u ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = (A.transpose *ᵥ u) ⬝ᵥ x := by
        rw [← Matrix.vecMul_transpose A.transpose u, Matrix.transpose_transpose]
    _ = x ⬝ᵥ (A.transpose *ᵥ u) := dotProduct_comm _ _

/-- **`Aᵀ` is an isometry** when `A` is a co-isometry: this is `A Aᵀ = 1` read as a statement
about inner products. -/
lemma dotProduct_transpose_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (u v : Fin m → ℝ) :
    (A.transpose *ᵥ u) ⬝ᵥ (A.transpose *ᵥ v) = u ⬝ᵥ v :=
  dotProduct_embed hA u v

/-! ## Equivariance -/

/-- **The Hermite tensor under a rectangular co-isometry.**  For `A Aᵀ = 1`,

`H^{(m,k)}(A x)[u₁,…,u_k] = H^{(n,k)}(x)[Aᵀ u₁,…,Aᵀ u_k]`.

The proof is the induction on the three-term recursion `hermiteTensorForm_succ_succ`; every
ingredient of that recursion is one of the two inner products above. -/
theorem hermiteTensorForm_mulVec_coisometry {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (x : Fin n → ℝ) : ∀ (k : ℕ) (u : Fin k → (Fin m → ℝ)),
      hermiteTensorForm (A *ᵥ x) u = hermiteTensorForm x (fun j => A.transpose *ᵥ u j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => intro u; simp
    | 1 =>
        intro u
        rw [hermiteTensorForm_one_slot, hermiteTensorForm_one_slot]
        exact dotProduct_mulVec_left A x (u 0)
    | (l + 2) =>
        intro u
        rw [hermiteTensorForm_succ_succ, hermiteTensorForm_succ_succ]
        have htail : Fin.tail (fun j => A.transpose *ᵥ u j)
            = fun j => A.transpose *ᵥ (Fin.tail u) j := rfl
        rw [htail]
        have h1 := ih (l + 1) (by omega) (Fin.tail u)
        rw [dotProduct_mulVec_left A x (u 0), h1]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hrem : Fin.removeNth j (fun j' => A.transpose *ᵥ (Fin.tail u) j')
            = fun l' => A.transpose *ᵥ (Fin.removeNth j (Fin.tail u)) l' := rfl
        rw [hrem, dotProduct_transpose_mulVec hA,
          ih l (by omega) (Fin.removeNth j (Fin.tail u))]

/-! ## The entrywise form -/

/-- `Aᵀ e_i` is the `i`-th **row** of `A`. -/
lemma transpose_mulVec_single (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m) (i : Fin n) :
    (A.transpose *ᵥ Pi.single a (1 : ℝ)) i = A a i := by
  classical
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
    Finset.sum_ite_eq' Finset.univ a (fun b => A b i)]

/-- **The Hermite tensor entries under a rectangular co-isometry.**

`H^{(m,k)}(A x)_J = ∑_I H^{(n,k)}(x)_I ∏_j A (J j) (I j)`.

Since `hermiteTensorEntry x I = He_{multIdx I}(x)` and `multIdx I` has total degree exactly `k`
(`multiDegree_multIdx`), this exhibits `He_β(A x)` — for any `β` of total degree `k` — as a
**linear combination of the `He_α` with `|α| = k`**: pulling back along an orthonormal frame
preserves the Hermite grading. -/
theorem hermiteTensorEntry_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (x : Fin n → ℝ) (J : Fin k → Fin m) :
    hermiteTensorEntry (A *ᵥ x) J
      = ∑ I : Fin k → Fin n, hermiteTensorEntry x I * ∏ j : Fin k, A (J j) (I j) := by
  classical
  rw [hermiteTensorEntry_eq_hermiteTensorForm_single (A *ᵥ x) J,
    hermiteTensorForm_mulVec_coisometry hA x k (fun j => Pi.single (J j) (1 : ℝ)),
    hermiteTensorForm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  congr 1
  exact Finset.prod_congr rfl (fun j _ => transpose_mulVec_single A (J j) (I j))

/-! ## Rectangular tensor contraction

If a tensor on `ℝⁿ` is contracted with the rows of a co-isometry `A`, the resulting tensor on
`ℝᵐ` has the same squared norm as the original tensor after applying the orthogonal projection
`Aᵀ A` in every slot. This is the algebraic part of the paper's comparison of frames with
barycenters in `L²`; the analytic identification of the tensor itself is in
`UniqueGames.EldanMoshkovitz.HermiteTensor.TopComponent`.
-/

/-- The contraction of a tensor `T` on `ℝⁿ` with the rows of `A`:
`(A·T)_J = ∑_I T_I ∏_j A (J j) (I j)`, a tensor on `ℝᵐ`. -/
def applyRectTensor (A : Matrix (Fin m) (Fin n) ℝ) (T : (Fin k → Fin n) → ℝ) :
    (Fin k → Fin m) → ℝ :=
  fun J => ∑ I, T I * ∏ j, A (J j) (I j)

lemma sum_prod_over_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (g : ι → κ → ℝ) :
    (∑ f : ι → κ, ∏ i, g i (f i)) = ∏ i, ∑ x, g i x := by
  conv_rhs => rw [Finset.prod_univ_sum]
  simp

lemma sum_applyRectTensor_kernel (A : Matrix (Fin m) (Fin n) ℝ)
    (I I' : Fin k → Fin n) :
    ∑ J : Fin k → Fin m,
        (∏ j, A (J j) (I j)) * (∏ j, A (J j) (I' j))
      = ∏ j, (A.transpose * A) (I j) (I' j) := by
  calc
    ∑ J : Fin k → Fin m,
        (∏ j, A (J j) (I j)) * (∏ j, A (J j) (I' j))
        = ∑ J : Fin k → Fin m, ∏ j, A (J j) (I j) * A (J j) (I' j) := by
          apply Finset.sum_congr rfl
          intro J hJ
          rw [Finset.prod_mul_distrib]
    _ = ∏ j, ∑ a, A a (I j) * A a (I' j) :=
      sum_prod_over_pi (fun j a => A a (I j) * A a (I' j))
    _ = ∏ j, (A.transpose * A) (I j) (I' j) := by
      apply congrArg (fun h : Fin k → ℝ => ∏ j, h j) ?_
      funext j
      simp [Matrix.mul_apply, Matrix.transpose_apply]

lemma norm_sq_applyRectTensor (A : Matrix (Fin m) (Fin n) ℝ)
    (T : (Fin k → Fin n) → ℝ) :
    ∑ J : Fin k → Fin m, (applyRectTensor A T J) ^ 2 =
      ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
        T I * T I' * ∏ j, (A.transpose * A) (I j) (I' j) := by
  classical
  simp only [applyRectTensor, pow_two]
  calc
    ∑ J : Fin k → Fin m,
        (∑ I, T I * ∏ j, A (J j) (I j)) *
          (∑ I', T I' * ∏ j, A (J j) (I' j))
        = ∑ J : Fin k → Fin m, ∑ I, ∑ I',
            (T I * ∏ j, A (J j) (I j)) *
              (T I' * ∏ j, A (J j) (I' j)) := by
          apply Finset.sum_congr rfl
          intro J hJ
          rw [Finset.sum_mul_sum]
    _ = ∑ I, ∑ I', ∑ J : Fin k → Fin m,
          (T I * ∏ j, A (J j) (I j)) *
            (T I' * ∏ j, A (J j) (I' j)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I hI
          rw [Finset.sum_comm]
    _ = ∑ I, ∑ I', T I * T I' *
          ∏ j, (A.transpose * A) (I j) (I' j) := by
          apply Finset.sum_congr rfl
          intro I hI
          apply Finset.sum_congr rfl
          intro I' hI'
          calc
            ∑ J : Fin k → Fin m,
                (T I * ∏ j, A (J j) (I j)) *
                  (T I' * ∏ j, A (J j) (I' j))
                = ∑ J : Fin k → Fin m, (T I * T I') *
                    ((∏ j, A (J j) (I j)) * (∏ j, A (J j) (I' j))) := by
                    apply Finset.sum_congr rfl
                    intro J hJ
                    ring
            _ = T I * T I' *
                ∑ J : Fin k → Fin m,
                  (∏ j, A (J j) (I j)) * (∏ j, A (J j) (I' j)) := by
                    rw [Finset.mul_sum]
            _ = T I * T I' * ∏ j, (A.transpose * A) (I j) (I' j) := by
                    rw [sum_applyRectTensor_kernel]

lemma norm_sq_applyTensor_of_symmetric_idempotent
    (Pm : Matrix (Fin n) (Fin n) ℝ) (hPsym : Pm.transpose = Pm)
    (hPid : Pm * Pm = Pm) (T : (Fin k → Fin n) → ℝ) :
    ∑ K : Fin k → Fin n, (applyTensor Pm T K) ^ 2 =
      ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
        T I * T I' * ∏ j, Pm (I j) (I' j) := by
  classical
  have hsym (a b : Fin n) : Pm a b = Pm b a := by
    calc
      Pm a b = Pm.transpose b a := rfl
      _ = Pm b a := by rw [hPsym]
  have hkernel (I I' : Fin k → Fin n) :
      ∑ K : Fin k → Fin n,
          (∏ j, Pm (I j) (K j)) * (∏ j, Pm (I' j) (K j))
        = ∏ j, Pm (I j) (I' j) := by
    calc
      ∑ K : Fin k → Fin n,
          (∏ j, Pm (I j) (K j)) * (∏ j, Pm (I' j) (K j))
          = ∑ K : Fin k → Fin n, ∏ j, Pm (I j) (K j) * Pm (I' j) (K j) := by
            apply Finset.sum_congr rfl
            intro K hK
            rw [Finset.prod_mul_distrib]
      _ = ∏ j, ∑ a, Pm (I j) a * Pm (I' j) a :=
        sum_prod_over_pi (fun j a => Pm (I j) a * Pm (I' j) a)
      _ = ∏ j, ∑ a, Pm (I j) a * Pm a (I' j) := by
        apply congrArg (fun h : Fin k → ℝ => ∏ j, h j) ?_
        funext j
        apply Finset.sum_congr rfl
        intro a ha
        rw [hsym (I' j) a]
      _ = ∏ j, (Pm * Pm) (I j) (I' j) := by
        apply congrArg (fun h : Fin k → ℝ => ∏ j, h j) ?_
        funext j
        simp [Matrix.mul_apply]
      _ = ∏ j, Pm (I j) (I' j) := by rw [hPid]
  simp only [applyTensor, pow_two]
  calc
    ∑ K : Fin k → Fin n,
        (∑ I, T I * ∏ j, Pm (I j) (K j)) *
          (∑ I', T I' * ∏ j, Pm (I' j) (K j))
        = ∑ K : Fin k → Fin n, ∑ I, ∑ I',
            (T I * ∏ j, Pm (I j) (K j)) *
              (T I' * ∏ j, Pm (I' j) (K j)) := by
          apply Finset.sum_congr rfl
          intro K hK
          rw [Finset.sum_mul_sum]
    _ = ∑ I, ∑ I', ∑ K : Fin k → Fin n,
          (T I * ∏ j, Pm (I j) (K j)) *
            (T I' * ∏ j, Pm (I' j) (K j)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I hI
          rw [Finset.sum_comm]
    _ = ∑ I, ∑ I', T I * T I' *
          ∏ j, Pm (I j) (I' j) := by
          apply Finset.sum_congr rfl
          intro I hI
          apply Finset.sum_congr rfl
          intro I' hI'
          calc
            ∑ K : Fin k → Fin n,
                (T I * ∏ j, Pm (I j) (K j)) *
                  (T I' * ∏ j, Pm (I' j) (K j))
                = ∑ K : Fin k → Fin n, (T I * T I') *
                    ((∏ j, Pm (I j) (K j)) * (∏ j, Pm (I' j) (K j))) := by
                    apply Finset.sum_congr rfl
                    intro K hK
                    ring
            _ = T I * T I' *
                ∑ K : Fin k → Fin n,
                  (∏ j, Pm (I j) (K j)) * (∏ j, Pm (I' j) (K j)) := by
                    rw [Finset.mul_sum]
            _ = T I * T I' * ∏ j, Pm (I j) (I' j) := by
                    rw [hkernel I I']

/-- For a co-isometry `A`, `∑_J ((A·T)_J)² = ∑_I ((Aᵀ A)·T)_I²`: contracting with the rows of
`A` preserves the squared norm of the tensor projected by `Aᵀ A` in every slot. -/
theorem norm_sq_applyRectTensor_eq_norm_sq_applyTensor
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (T : (Fin k → Fin n) → ℝ) :
    ∑ J : Fin k → Fin m, (applyRectTensor A T J) ^ 2 =
      ∑ I : Fin k → Fin n, (applyTensor (A.transpose * A) T I) ^ 2 := by
  have hPid : (A.transpose * A) * (A.transpose * A) = A.transpose * A := by
    calc
      (A.transpose * A) * (A.transpose * A) =
          A.transpose * ((A * A.transpose) * A) := by
            simp only [Matrix.mul_assoc]
      _ = A.transpose * A := by rw [hA, Matrix.one_mul]
  have hPsym : (A.transpose * A).transpose = A.transpose * A := by
    rw [Matrix.transpose_mul]
    simp
  calc
    ∑ J : Fin k → Fin m, (applyRectTensor A T J) ^ 2 =
        ∑ I : Fin k → Fin n, ∑ I' : Fin k → Fin n,
          T I * T I' * ∏ j, (A.transpose * A) (I j) (I' j) :=
      norm_sq_applyRectTensor A T
    _ = ∑ I : Fin k → Fin n, (applyTensor (A.transpose * A) T I) ^ 2 :=
      (norm_sq_applyTensor_of_symmetric_idempotent
        (A.transpose * A) hPsym hPid T).symm

/-- `hermiteTensorEntry_mulVec` in terms of `hermiteMulti`: for every index tuple `J` of length
`k`, the multivariate Hermite polynomial `He_{multIdx J}` evaluated at `A x` is a linear
combination of the `He_α` at `x` with `|α| = k`. (`multiDegree_multIdx` gives `|multIdx I| = k`
for every `I`, so every term on the right is at level exactly `k`.) -/
theorem hermiteMulti_multIdx_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (x : Fin n → ℝ) (J : Fin k → Fin m) :
    hermiteMulti (multIdx J) (A *ᵥ x)
      = ∑ I : Fin k → Fin n, hermiteMulti (multIdx I) x * ∏ j : Fin k, A (J j) (I j) :=
  hermiteTensorEntry_mulVec hA x J

/-! ## Pulling back along a frame preserves the Hermite grading

The previous theorems are stated for the multiplicity multi-index `multIdx J` of a tuple.  Every
multi-index of total degree `k` arises that way (`exists_multIdx_eq`), so they cover **all** of
level `k`. -/

/-- Every multi-index of total degree `k` is the multiplicity vector of some `k`-tuple.  This is
the nonemptiness half of the multinomial fibre count `card_multIdxFiber`. -/
theorem exists_multIdx_eq {β : Fin n → ℕ} (hβ : multiDegree (n := n) β = k) :
    ∃ J : Fin k → Fin n, multIdx J = β := by
  classical
  have hcard : (multIdxFiber k n β).card = Nat.multinomial Finset.univ β :=
    card_multIdxFiber k n β hβ
  have hpos : 0 < (multIdxFiber k n β).card := by
    rw [hcard]
    exact Nat.multinomial_pos _ _
  obtain ⟨J, hJ⟩ := Finset.card_pos.1 hpos
  exact ⟨J, mem_multIdxFiber.1 hJ⟩

/-- **Pulling back along an orthonormal frame preserves the Hermite grading.**  For a co-isometry
`A` and a multi-index `β` on `ℝᵐ` of total degree `k`, the function `x ↦ He_β(A x)` on `ℝⁿ` is a
*fixed* linear combination of the `He_α` with `|α| = k` — the coefficients depend on `A` and `β`
only, **not** on `x`, which is why the `∃ c` is bound before the `∀ x`.

This is the algebraic content of "restriction to the row space of `A` does not move Hermite
levels", and hence of the identification of `levelDefect k f A` with the paper's
`P_{θ^⊥}(b_k(f;θ) − b_k(f))`. -/
theorem exists_coeff_hermiteMulti_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    {β : Fin m → ℕ} (hβ : multiDegree (n := m) β = k) :
    ∃ c : (Fin n → ℕ) → ℝ, ∀ x : Fin n → ℝ,
      hermiteMulti β (A *ᵥ x)
        = ∑ α ∈ levelMultiIndexFinset n k, c α * hermiteMulti α x := by
  classical
  obtain ⟨J, hJ⟩ := exists_multIdx_eq hβ
  refine ⟨fun α => ∑ I ∈ Finset.univ.filter (fun I : Fin k → Fin n => multIdx I = α),
    ∏ j : Fin k, A (J j) (I j), fun x => ?_⟩
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Fin k → Fin n)),
      multIdx I ∈ levelMultiIndexFinset n k := fun I _ => multIdx_mem_levelMultiIndexFinset I
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun I : Fin k → Fin n => hermiteMulti (multIdx I) x * ∏ j : Fin k, A (J j) (I j))
  rw [← hJ, hermiteMulti_multIdx_mulVec hA x J, ← hfib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun I hI => ?_)
  have hIα : multIdx I = α := (Finset.mem_filter.1 hI).2
  rw [hIα, mul_comm]

end

end UniqueGames.EldanMoshkovitz
