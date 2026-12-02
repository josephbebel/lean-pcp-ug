import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailHonest
import UniqueGames.LongCode.Fourier

/-!
# The Fourier spectrum of a folded mixed-coordinate proof

Start with evaluation at one diagonal tuple. In one answer coordinate,
add the difference between two diagonal queries in another coordinate.
The common folding shift cancels in this difference. The Fourier
pullback acquires a second query row.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

/-- Add a difference of query coordinates to one coordinate of an honest answer. -/
def filteredDiagMixedProof
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ) :
    FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ :=
  fun X j => X (filteredDiagDiagTuple u) j +
    if j = j₀ then X (filteredDiagDiagTuple v) j₁ - X (filteredDiagDiagTuple u) j₁ else 0

/-- The full query frequency pulled back from an arbitrary answer frequency. -/
def filteredDiagMixedFullFrequency
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ)
    (α : FilteredDiagAnswer q ℓ) : FilteredDiagQueryFrequency q m r ℓ := by
  classical
  exact fun p => filteredDiagQueryCharCoeff α (filteredDiagBasisVector u) p +
    (Pi.single (filteredDiagDiagTuple (r := r) v, j₁) (α j₀) :
      FilteredDiagQueryFrequency q m r ℓ) p -
    (Pi.single (filteredDiagDiagTuple (r := r) u, j₁) (α j₀) :
      FilteredDiagQueryFrequency q m r ℓ) p

theorem filteredDiagMixedProof_folded
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ) :
    filteredDiagFoldedProof (filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁) := by
  intro X a
  funext j
  have hdiag (i : Fin m) :
      filteredDiagShift (q := q) (r := r) a (filteredDiagDiagTuple i) = a := by
    simp [filteredDiagShift, filteredDiagIsDiagTuple_diagTuple]
  simp only [filteredDiagMixedProof, Pi.add_apply, hdiag]
  split_ifs <;> ring

/-- Summing the pulled-back frequency over diagonal tuples recovers the
original answer frequency, since the two correction terms cancel. -/
theorem filteredDiagFullDiagAnswerSum_mixedFullFrequency
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ)
    (α : FilteredDiagAnswer q ℓ) :
    filteredDiagFullDiagAnswerSum
      (filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α) = α := by
  classical
  have hd (i k : Fin m) :
      filteredDiagDiagTuple (r := r) i = filteredDiagDiagTuple k ↔ i = k :=
    ⟨fun h => congrFun h 0, fun h => congrArg filteredDiagDiagTuple h⟩
  funext j
  simp only [filteredDiagFullDiagAnswerSum, filteredDiagMixedFullFrequency,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, filteredDiagQueryCharCoeff,
    filteredDiagBasisVector_eq_indicator_diagTuple, Pi.single_apply, Prod.mk.injEq,
    hd, ite_mul, zero_mul, one_mul]
  by_cases hj : j = j₁ <;> simp [hj]

theorem filteredDiagAnswerChar_mixedProof
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ)
    (α : FilteredDiagAnswer q ℓ) (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagAnswerChar α (filteredDiagMixedProof u v j₀ j₁ X) =
      filteredDiagFullQueryChar (filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α) X := by
  classical
  simp only [filteredDiagAnswerChar, filteredDiagFullQueryChar, stdLinearAddCharPi_apply,
    ← stdAddChar_sum_eq_prod]
  apply congrArg (ZMod.stdAddChar (N := q))
  have hbase :
      (∑ p : FilteredDiagTuple m r × Fin ℓ,
        filteredDiagQueryCharCoeff α (filteredDiagBasisVector u) p * filteredDiagFlattenQuery X p) =
      ∑ j, α j * X (filteredDiagDiagTuple u) j := by
    rw [Fintype.sum_prod_type]
    simp only [filteredDiagQueryCharCoeff, filteredDiagFlattenQuery,
      filteredDiagBasisVector_eq_indicator_diagTuple, ite_mul, zero_mul, one_mul]
    simp
  have hsingle (p : FilteredDiagTuple m r × Fin ℓ) :
      (∑ z, (Pi.single p (α j₀) : FilteredDiagQueryFrequency q m r ℓ) z *
        filteredDiagFlattenQuery X z) = α j₀ * filteredDiagFlattenQuery X p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  simp only [filteredDiagMixedFullFrequency, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, filteredDiagMixedProof, mul_add, mul_ite, mul_zero]
  rw [hbase, hsingle, hsingle]
  simp [filteredDiagFlattenQuery, mul_sub]
  ring

/-- Every answer character of the mixed proof has a single full query frequency. -/
theorem filteredDiagFullProofCoeff_mixedProof
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ)
    (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagFullProofCoeff (filteredDiagMixedProof u v j₀ j₁) α β =
      if filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α = β then 1 else 0 :=
  filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq _ _ _
    (filteredDiagAnswerChar_mixedProof u v j₀ j₁ α) β

/-- A mode that ignores the modified coordinate pulls back exactly as it
does for an honest answer at the first tuple. -/
theorem filteredDiagMixedFullFrequency_of_zero_coord
    {q m r ℓ : ℕ} [NeZero q] {u v : Fin m} {j₀ j₁ : Fin ℓ}
    {α : FilteredDiagAnswer q ℓ} (ha : α j₀ = 0) :
    filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α =
      filteredDiagQueryCharCoeff α (filteredDiagBasisVector u) := by
  funext p
  simp [filteredDiagMixedFullFrequency, ha]

/-- The mixed frequency is answer-aligned rank one exactly when the added row
is a scalar multiple of the answer frequency. The two diagonal rows of a
witness can then be chosen with scalars `1 - c` and `c`. -/
theorem filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul
    {q m r ℓ : ℕ} [NeZero q]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) (α : FilteredDiagAnswer q ℓ) :
    filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α ∈
      Set.range (filteredDiagQueryCharCoeff (r := r) α) ↔
    ∃ c : ZMod q, ∀ j, c * α j = if j = j₁ then α j₀ else 0 := by
  classical
  have hv : filteredDiagDiagTuple (r := r) v ≠ filteredDiagDiagTuple u :=
    fun h => huv (congrFun h 0)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y (filteredDiagDiagTuple v), fun j => ?_⟩
    simpa [filteredDiagMixedFullFrequency, filteredDiagQueryCharCoeff,
      filteredDiagBasisVector_eq_indicator_diagTuple, Pi.single_apply, hv] using
      congrFun hy (filteredDiagDiagTuple (r := r) v, j)
  · rintro ⟨c, hc⟩
    refine ⟨fun z => if z = filteredDiagDiagTuple u then 1 - c
      else if z = filteredDiagDiagTuple v then c else 0, ?_⟩
    funext p
    obtain ⟨z, j⟩ := p
    by_cases hu : z = filteredDiagDiagTuple u
    · subst z
      simp [filteredDiagMixedFullFrequency, filteredDiagQueryCharCoeff,
        filteredDiagBasisVector_eq_indicator_diagTuple, Pi.single_apply, hv.symm, sub_mul, hc]
    · by_cases hz : z = filteredDiagDiagTuple v
      · subst z
        simpa [filteredDiagMixedFullFrequency, filteredDiagQueryCharCoeff,
          filteredDiagBasisVector_eq_indicator_diagTuple, Pi.single_apply, hv] using hc j
      · simp [filteredDiagMixedFullFrequency, filteredDiagQueryCharCoeff,
          filteredDiagBasisVector_eq_indicator_diagTuple, hu, hz]

/-- Over a reduced residue ring, the modes with a nonzero coefficient on the
modified answer coordinate are all omitted from the rank-one profile. -/
theorem filteredDiagMixedFullFrequency_mem_rankOne_iff
    {q m r ℓ : ℕ} [NeZero q] [IsReduced (ZMod q)]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) (hj : j₁ ≠ j₀)
    (α : FilteredDiagAnswer q ℓ) :
    filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α ∈
      Set.range (filteredDiagQueryCharCoeff (r := r) α) ↔ α j₀ = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul huv α).mp h
    have hzero : c * α j₀ = 0 := by simpa [Ne.symm hj] using hc j₀
    have hcoeff : c * α j₁ = α j₀ := by simpa using hc j₁
    apply isNilpotent_iff_eq_zero.mp
    refine ⟨2, ?_⟩
    calc
      α j₀ ^ 2 = (c * α j₁) * α j₀ := by rw [hcoeff, pow_two]
      _ = α j₁ * (c * α j₀) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · intro hα
    exact ⟨filteredDiagBasisVector u, (filteredDiagMixedFullFrequency_of_zero_coord hα).symm⟩

/-- The modified coordinate survives over `ZMod 4` at answer frequency
`(2, 1)`, since twice that vector is the added row `(0, 2)`. -/
theorem filteredDiagMixedFullFrequency_mem_rankOne_zmod_four
    {m r : ℕ} {u v : Fin m} (huv : v ≠ u) :
    filteredDiagMixedFullFrequency (q := 4) (r := r) u v (0 : Fin 2) 1 ![2, 1] ∈
      Set.range (filteredDiagQueryCharCoeff (r := r) ![(2 : ZMod 4), 1]) := by
  refine (filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul huv _).mpr ⟨2, ?_⟩
  decide

end

end UniqueGames.ConstantRegime
