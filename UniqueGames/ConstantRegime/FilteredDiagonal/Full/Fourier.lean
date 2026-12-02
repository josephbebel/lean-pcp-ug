import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceExpansion

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.Fourier

Full query-space Fourier coefficients for folded proofs.

The current `filteredDiagProofCoeff` only sees the rank-one query frequencies coming from a pair
`(α, y)`. This file introduces the full query-frequency object `β : (tuple × coord) → ZMod q`
and proves the corresponding folded-support restriction:

* a folded proof coefficient at answer frequency `α` and full query frequency `β` can be nonzero
  only when the diagonal answer-sum of `β` equals `α`.

This is the correct full-space analogue of the earlier rank-one folded-support theorem, and it is
closer to the final filtered-diagonal Fourier expansion.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instDecidableFilteredDiagIsDiagTupleFullFourier
    {m r : ℕ} (z : FilteredDiagTuple m r) : Decidable (filteredDiagIsDiagTuple z) := by
  classical
  infer_instance

/-- Full query-space Fourier frequencies. -/
abbrev FilteredDiagQueryFrequency (q m r ℓ : ℕ) [NeZero q] :=
  (FilteredDiagTuple m r × Fin ℓ) → ZMod q

/-- Query character for a full query-space frequency `β`. -/
def filteredDiagFullQueryChar
    {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    FilteredDiagQuerySpace q m r ℓ → ℂ :=
  fun X =>
    stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ)
      β (filteredDiagFlattenQuery X)

/-- Diagonal answer-sum of a full query frequency. This is the coefficient that appears under the
folding shift `a ⊗ u_0`. -/
def filteredDiagFullDiagAnswerSum
    {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    FilteredDiagAnswer q ℓ :=
  fun j => ∑ i : Fin m, β (filteredDiagDiagTuple (r := r) i, j)

/-- Fourier coefficient of a folded proof at answer frequency `α` and full query frequency `β`. -/
def filteredDiagFullProofCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) : ℂ :=
  filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
    filteredDiagAnswerChar (q := q) α (F X)
      * Complex.conj (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X))

theorem filteredDiagFullQueryChar_shift
    {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ)
      (filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
      *
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X := by
  unfold filteredDiagFullQueryChar filteredDiagFlattenQuery filteredDiagFullDiagAnswerSum
  rw [show
      (fun p : FilteredDiagTuple m r × Fin ℓ =>
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a) p.1 p.2)
      =
      (fun p : FilteredDiagTuple m r × Fin ℓ => X p.1 p.2)
        + (fun p : FilteredDiagTuple m r × Fin ℓ =>
            filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a p.1 p.2) by
        funext p
        simp]
  rw [AddChar.map_add_eq_mul]
  have hshiftChar :
      stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β
          (fun p : FilteredDiagTuple m r × Fin ℓ =>
            filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a p.1 p.2)
        =
      stdLinearAddCharPi (q := q) (ι := Fin ℓ)
        (fun j => ∑ i : Fin m, β (filteredDiagDiagTuple (r := r) i, j)) a := by
    simp only [stdLinearAddCharPi_apply]
    calc
      (∏ p : FilteredDiagTuple m r × Fin ℓ,
          ZMod.stdAddChar (N := q)
            (β p * filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a p.1 p.2))
        =
      ∏ z : FilteredDiagTuple m r,
        ∏ j : Fin ℓ,
          ZMod.stdAddChar (N := q)
            (β (z, j) * filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a z j) := by
            simp [Fintype.prod_prod_type]
      _ =
      ∏ z : FilteredDiagTuple m r,
        ∏ j : Fin ℓ,
          ZMod.stdAddChar (N := q)
            ((if filteredDiagIsDiagTuple z then β (z, j) else 0) * a j) := by
            refine Finset.prod_congr rfl ?_
            intro z hz
            refine Finset.prod_congr rfl ?_
            intro j hj
            by_cases hdiag : filteredDiagIsDiagTuple z
            · simp [filteredDiagShift, hdiag, mul_comm]
            · simp [filteredDiagShift, hdiag]
      _ =
      ∏ i : Fin m,
        ∏ j : Fin ℓ,
          ZMod.stdAddChar (N := q) (β (filteredDiagDiagTuple (r := r) i, j) * a j) := by
            classical
            let f : FilteredDiagTuple m r → ℂ := fun z =>
              ∏ j : Fin ℓ,
                ZMod.stdAddChar (N := q)
                  ((if filteredDiagIsDiagTuple z then β (z, j) else 0) * a j)
            have hdiag :
                ∀ z : FilteredDiagTuple m r,
                  f z =
                  if filteredDiagIsDiagTuple z then
                    ∏ j : Fin ℓ, ZMod.stdAddChar (N := q) (β (z, j) * a j)
                  else 1 := by
              intro z
              by_cases hz : filteredDiagIsDiagTuple z
              · simp [f, hz]
              · simp [f, hz]
            have hprod :
                (∏ z : FilteredDiagTuple m r, f z)
                  =
                ∏ i : Fin m, f (filteredDiagDiagTuple (r := r) i) := by
              have hoff :
                  ∀ z : FilteredDiagTuple m r, ¬ filteredDiagIsDiagTuple z → f z = 1 := by
                intro z hz
                simp [hdiag z, hz]
              let S : Finset (FilteredDiagTuple m r) :=
                Finset.univ.image (filteredDiagDiagTuple (r := r))
              have hS :
                  S = Finset.univ.filter filteredDiagIsDiagTuple := by
                ext z
                constructor
                · intro hz
                  rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩
                  simp [filteredDiagIsDiagTuple_diagTuple]
                · intro hz
                  have hdiagz : filteredDiagIsDiagTuple z := by simpa using (Finset.mem_filter.mp hz).2
                  refine Finset.mem_image.mpr ?_
                  exact ⟨z 0, by simp, filteredDiagDiagTuple_eq_of_isDiag (r := r) hdiagz⟩
              have hnot :
                  ∏ z ∈ Finset.univ.filter
                      (fun z : FilteredDiagTuple m r => ¬ filteredDiagIsDiagTuple z), f z = 1 := by
                refine Finset.prod_eq_one ?_
                intro z hz
                exact hoff z ((Finset.mem_filter.mp hz).2)
              have hinj :
                  Function.Injective
                    (filteredDiagDiagTuple (r := r) : Fin m → FilteredDiagTuple m r) := by
                intro i j hij
                exact congrArg (fun z => z 0) hij
              calc
                (∏ z : FilteredDiagTuple m r, f z)
                    =
                  (∏ z ∈ Finset.univ.filter filteredDiagIsDiagTuple, f z)
                    * ∏ z ∈ Finset.univ.filter
                        (fun z : FilteredDiagTuple m r => ¬ filteredDiagIsDiagTuple z), f z := by
                    exact (Finset.prod_filter_mul_prod_filter_not
                      (Finset.univ : Finset (FilteredDiagTuple m r)) filteredDiagIsDiagTuple f).symm
                _ = ∏ z ∈ Finset.univ.filter filteredDiagIsDiagTuple, f z := by
                    rw [hnot, mul_one]
                _ = ∏ z ∈ S, f z := by
                    rw [hS]
                _ = ∏ i : Fin m, f (filteredDiagDiagTuple (r := r) i) := by
                    rw [Finset.prod_image]
                    intro i _ j _ hij
                    exact hinj hij
            rw [hprod]
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp [hdiag, filteredDiagIsDiagTuple_diagTuple]
      _ =
      ∏ j : Fin ℓ,
        ZMod.stdAddChar (N := q) ((∑ i : Fin m, β (filteredDiagDiagTuple (r := r) i, j)) * a j) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl ?_
            intro j hj
            have hcharSum (s : Finset (Fin m)) :
                ZMod.stdAddChar (N := q)
                    (∑ i ∈ s, β (filteredDiagDiagTuple (r := r) i, j) * a j)
                  =
                ∏ i ∈ s,
                  ZMod.stdAddChar (N := q)
                    (β (filteredDiagDiagTuple (r := r) i, j) * a j) := by
              classical
              induction s using Finset.induction_on with
              | empty =>
                  simp
              | insert i s his ih =>
                  rw [Finset.sum_insert his, Finset.prod_insert his]
                  rw [AddChar.map_add_eq_mul]
                  rw [ih]
            simpa [Finset.sum_mul] using (hcharSum Finset.univ).symm
      _ = _ := by
            rfl
  rw [hshiftChar]
  ring

theorem filteredDiagFullProofCoeff_eq_shiftFactor_mul
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
      =
    filteredDiagAnswerChar (q := q)
      (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
      *
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β := by
  let shift := filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a
  let g : FilteredDiagQuerySpace q m r ℓ → ℂ := fun X =>
    filteredDiagAnswerChar (q := q) α (F X)
      * Complex.conj
          (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
  have hshift : filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ => g (X + shift)) = filteredDiagCavg g := by
    change filteredDiagAvgC (fun X : FilteredDiagQuerySpace q m r ℓ => g (X + shift))
      = filteredDiagAvgC g
    exact filteredDiagAvg_addRight_complex (q := q) (m := m) (r := r) (ℓ := ℓ) shift g
  have hpoint :
      ∀ X : FilteredDiagQuerySpace q m r ℓ,
        g (X + shift)
          =
        filteredDiagAnswerChar (q := q)
            (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
          * g X := by
    intro X
    unfold g shift
    rw [hF X a]
    rw [filteredDiagFullQueryChar_shift (q := q) (m := m) (r := r) (ℓ := ℓ) β X a]
    have hanswer :
        filteredDiagAnswerChar (q := q) α (F X + a)
          =
        filteredDiagAnswerChar (q := q) α (F X)
          * filteredDiagAnswerChar (q := q) α a := by
      unfold filteredDiagAnswerChar
      exact AddChar.map_add_eq_mul
        (ψ := stdLinearAddCharPi (q := q) (ι := Fin ℓ) α) (F X) a
    calc
      filteredDiagAnswerChar (q := q) α (F X + a)
          * Complex.conj
            ((stdLinearAddCharPi (q := q) (ι := Fin ℓ)
                (filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β)) a
              * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
        =
      filteredDiagAnswerChar (q := q) α (F X)
          * filteredDiagAnswerChar (q := q) α a
          * (Complex.conj (filteredDiagAnswerChar (q := q)
              (filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a)
            * Complex.conj
                (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)) := by
        rw [hanswer, Complex.conj_mul]
        rfl
      _ =
      filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
        * (filteredDiagAnswerChar (q := q) α (F X)
          * Complex.conj
              (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)) := by
        rw [← filteredDiagAnswerChar_mul_conj_eq_subChar
          (q := q) α
          (filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a]
        ring
  calc
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β = filteredDiagCavg g := by
      rfl
    _ = filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ => g (X + shift)) := by
      simpa using hshift.symm
    _ =
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagAnswerChar (q := q)
            (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
          * g X) := by
      refine congrArg filteredDiagCavg ?_
      funext X
      exact hpoint X
    _ =
      filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
        * filteredDiagCavg g := by
      change filteredDiagAvgC (fun X =>
          filteredDiagAnswerChar (q := q)
              (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a *
            g X) =
        filteredDiagAnswerChar (q := q)
            (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a *
          filteredDiagAvgC g
      exact filteredDiagAvg_const_mul_complex
        (z := filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a)
        (f := g)
    _ = _ := by rfl

theorem filteredDiagFullProofCoeff_eq_zero_of_diagAnswerSum_ne
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (hβ : filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β ≠ α) :
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β = 0 := by
  have hdiff : α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β ≠ 0 := by
    intro hzero
    exact hβ (sub_eq_zero.mp hzero).symm
  have hchar_ne_one :
      stdLinearAddCharPi (q := q) (ι := Fin ℓ)
        (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) ≠ 1 :=
    stdLinearAddCharPi_ne_one_of_ne_zero (q := q) (ι := Fin ℓ) hdiff
  have hexists :
      ∃ a : FilteredDiagAnswer q ℓ,
        filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a ≠ 1 := by
    by_contra hno
    apply hchar_ne_one
    ext a
    have haone :
        filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a = 1 :=
      not_not.mp (not_exists.mp hno a)
    simpa [filteredDiagAnswerChar] using haone
  rcases hexists with ⟨a, ha⟩
  have hshift :=
    filteredDiagFullProofCoeff_eq_shiftFactor_mul
      (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α β a
  have hmul :
      (1 - filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a)
        * filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β = 0 := by
    calc
      (1 - filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a)
          * filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
        =
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
        - filteredDiagAnswerChar (q := q)
            (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a
            * filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β := by
          ring
      _ = 0 := sub_eq_zero.mpr hshift
  have hone :
      (1 - filteredDiagAnswerChar (q := q)
          (α - filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β) a) ≠ 0 :=
    sub_ne_zero.mpr ha.symm
  exact (mul_eq_zero.mp hmul).resolve_left hone

theorem filteredDiagFullProofCoeff_rankOne_eq
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) :
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y)
      =
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y := by
  unfold filteredDiagFullProofCoeff filteredDiagProofCoeff filteredDiagCavg filteredDiagFullQueryChar filteredDiagQueryChar
    filteredDiagFlattenQuery filteredDiagQueryCharCoeff
  rw [div_eq_mul_inv]
  ring

end

end UniqueGames.ConstantRegime
