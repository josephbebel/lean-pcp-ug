import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.FourierProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Characters
import Mathlib.Algebra.Group.AddChar

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Profiles

Actual folded-proof Fourier support restrictions for the general filtered-diagonal gadget.

This file proves the first genuine theorem about Fourier coefficients of arbitrary folded proofs:

* on any ambient frequency `y`, a nonzero answer-frequency coefficient can survive only when the
  diagonal sum `filteredDiagDiagSum y` is `1`;
* on a codebook frequency `c`, a nonzero answer-frequency coefficient can survive only when the
  folded affine condition `∑ c_i = 1` holds;
* equivalently, the proof-mass on a codebook frequency with coefficient sum different from `1`
  is zero.

This is the first direct bridge from the concrete folded-proof object to the profile/certificate
interfaces used elsewhere.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- The finite average of a complex-valued function. -/
def filteredDiagAvgC {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (∑ x : α, f x) / (Fintype.card α : ℂ)

lemma filteredDiagAvg_addRight_complex
    {q m r ℓ : ℕ} [NeZero q]
    (b : FilteredDiagQuerySpace q m r ℓ)
    (f : FilteredDiagQuerySpace q m r ℓ → ℂ) :
    filteredDiagAvgC (fun X : FilteredDiagQuerySpace q m r ℓ => f (X + b))
      = filteredDiagAvgC f := by
  classical
  unfold filteredDiagAvgC
  have hsum :
      (∑ x : FilteredDiagQuerySpace q m r ℓ, f (x + b))
        =
      ∑ x : FilteredDiagQuerySpace q m r ℓ, f x := by
    simpa using (Equiv.sum_comp (Equiv.addRight b) (g := f))
  simp [hsum]

lemma filteredDiagAvg_const_mul_complex
    {α : Type*} [Fintype α]
    (z : ℂ) (f : α → ℂ) :
    filteredDiagAvgC (fun x : α => z * f x) = z * filteredDiagAvgC f := by
  classical
  unfold filteredDiagAvgC
  rw [← Finset.mul_sum]
  ring

lemma stdLinearAddCharPi_sub_apply'
    {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (α β x : ι → ZMod q) :
    stdLinearAddCharPi (q := q) (ι := ι) (α - β) x
      =
    stdLinearAddCharPi (q := q) (ι := ι) α x
      / stdLinearAddCharPi (q := q) (ι := ι) β x := by
  change
    (∏ i : ι, ZMod.stdAddChar (N := q) ((α i - β i) * x i))
      =
    (∏ i : ι, ZMod.stdAddChar (N := q) (α i * x i))
      / ∏ i : ι, ZMod.stdAddChar (N := q) (β i * x i)
  calc
    (∏ i : ι, ZMod.stdAddChar (N := q) ((α i - β i) * x i))
      =
    ∏ i : ι, ZMod.stdAddChar (N := q) (α i * x i - β i * x i) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      congr 1
      ring
    _ =
    ∏ i : ι,
      (ZMod.stdAddChar (N := q) (α i * x i) / ZMod.stdAddChar (N := q) (β i * x i)) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      exact AddChar.map_sub_eq_div (ψ := ZMod.stdAddChar (N := q)) _ _
    _ =
    (∏ i : ι, ZMod.stdAddChar (N := q) (α i * x i))
      / ∏ i : ι, ZMod.stdAddChar (N := q) (β i * x i) := by
      simp [div_eq_mul_inv, Finset.prod_mul_distrib]

lemma filteredDiagAnswerChar_mul_conj_eq_subChar
    {q ℓ : ℕ} [NeZero q]
    (α β a : FilteredDiagAnswer q ℓ) :
    filteredDiagAnswerChar (q := q) α a
      * Complex.conj (filteredDiagAnswerChar (q := q) β a)
      =
    filteredDiagAnswerChar (q := q) (α - β) a := by
  unfold filteredDiagAnswerChar
  rw [show Complex.conj (stdLinearAddCharPi (q := q) (ι := Fin ℓ) β a)
        = ((stdLinearAddCharPi (q := q) (ι := Fin ℓ) β) a)⁻¹ by
        rw [(AddChar.inv_apply_eq_conj
          (ψ := stdLinearAddCharPi (q := q) (ι := Fin ℓ) β) a).symm]]
  rw [← div_eq_mul_inv]
  exact (stdLinearAddCharPi_sub_apply' (q := q) (ι := Fin ℓ) α β a).symm

theorem filteredDiagProofCoeff_eq_shiftFactor_mul
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
      =
    filteredDiagAnswerChar (q := q)
      (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
      *
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y := by
  let shift :=
    filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a
  let g : FilteredDiagQuerySpace q m r ℓ → ℂ := fun X =>
    filteredDiagAnswerChar (q := q) α (F X)
      * Complex.conj
          (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)
  have hshift :
      filteredDiagAvgC (fun X : FilteredDiagQuerySpace q m r ℓ => g (X + shift))
        = filteredDiagAvgC g :=
    filteredDiagAvg_addRight_complex (q := q) (m := m) (r := r) (ℓ := ℓ) shift g
  have hpoint :
      ∀ X : FilteredDiagQuerySpace q m r ℓ,
        g (X + shift)
          =
        filteredDiagAnswerChar (q := q)
            (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
          * g X := by
    intro X
    unfold g shift
    rw [hF X a]
    rw [filteredDiagQueryChar_shift (q := q) (m := m) (r := r) (ℓ := ℓ) α y X a]
    let β : FilteredDiagAnswer q ℓ :=
      fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j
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
            ((stdLinearAddCharPi (q := q) (ι := Fin ℓ) β) a
              * filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)
        =
      filteredDiagAnswerChar (q := q) α (F X)
          * filteredDiagAnswerChar (q := q) α a
          * (Complex.conj (filteredDiagAnswerChar (q := q) β a)
              * Complex.conj
                (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)) := by
        rw [hanswer, Complex.conj_mul]
        rfl
      _ =
      filteredDiagAnswerChar (q := q) (α - β) a
          * (filteredDiagAnswerChar (q := q) α (F X)
              * Complex.conj
                (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)) := by
        rw [← filteredDiagAnswerChar_mul_conj_eq_subChar (q := q) α β a]
        ring
      _ =
      filteredDiagAnswerChar (q := q)
          (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
        * (filteredDiagAnswerChar (q := q) α (F X)
            * Complex.conj
              (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)) := by
        rfl
  have hcoeff :
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
        = filteredDiagAvgC g := by
    unfold filteredDiagProofCoeff filteredDiagAvgC g
    rw [div_eq_mul_inv]
    ring
  calc
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
        = filteredDiagAvgC g := hcoeff
    _ = filteredDiagAvgC (fun X : FilteredDiagQuerySpace q m r ℓ => g (X + shift)) := by
      simpa using hshift.symm
    _ =
      filteredDiagAvgC (fun X : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagAnswerChar (q := q)
            (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
          * g X) := by
      refine congrArg filteredDiagAvgC ?_
      funext X
      exact hpoint X
    _ =
      filteredDiagAnswerChar (q := q)
          (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a
        * filteredDiagAvgC g := by
      simpa using filteredDiagAvg_const_mul_complex
        (z := filteredDiagAnswerChar (q := q)
          (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j) a)
        (f := g)
    _ = _ := by rw [hcoeff]

theorem filteredDiagProofCoeff_eq_zero_of_diagSum_ne_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (hα : α ≠ 0)
    (y : FilteredDiagAmbient q m r)
    (hy : filteredDiagDiagSum (q := q) (m := m) (r := r) y ≠ 1) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y = 0 := by
  let r' : FilteredDiagAnswer q ℓ :=
    fun j => (1 - filteredDiagDiagSum (q := q) (m := m) (r := r) y) * α j
  have hr'_ne_zero : r' ≠ 0 := by
    intro hr0
    apply hα
    funext j
    have hj := congrArg (fun f => f j) hr0
    have hone :
        (1 - filteredDiagDiagSum (q := q) (m := m) (r := r) y : ZMod q) ≠ 0 :=
      sub_ne_zero.mpr hy.symm
    exact (mul_eq_zero.mp hj).resolve_left hone
  have hchar_ne_one :
      stdLinearAddCharPi (q := q) (ι := Fin ℓ) r' ≠ 1 :=
    stdLinearAddCharPi_ne_one_of_ne_zero (q := q) (ι := Fin ℓ) hr'_ne_zero
  have hexists :
      ∃ a : FilteredDiagAnswer q ℓ, filteredDiagAnswerChar (q := q) r' a ≠ 1 := by
    by_contra hno
    apply hchar_ne_one
    ext a
    by_contra ha
    exact (not_exists.mp hno a) ha
  rcases hexists with ⟨a, ha⟩
  have hshift :=
    filteredDiagProofCoeff_eq_shiftFactor_mul
      (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α y a
  have hshift' :
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
        =
      filteredDiagAnswerChar (q := q) r' a
        * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y := by
    have hfreq :
        (α - fun j => filteredDiagDiagSum (q := q) (m := m) (r := r) y * α j)
          = r' := by
      funext j
      simp [r']
      ring
    simpa [hfreq] using hshift
  have hmul :
      (1 - filteredDiagAnswerChar (q := q) r' a)
        * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y = 0 := by
    calc
      (1 - filteredDiagAnswerChar (q := q) r' a)
          * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
        =
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
        - filteredDiagAnswerChar (q := q) r' a
            * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y := by
          ring
      _ = 0 := by rw [← hshift', sub_self]
  have hone : (1 - filteredDiagAnswerChar (q := q) r' a) ≠ 0 := sub_ne_zero.mpr ha.symm
  exact (mul_eq_zero.mp hmul).resolve_left hone

theorem filteredDiagProofMass_eq_zero_of_diagSum_ne_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (y : FilteredDiagAmbient q m r)
    (hy : filteredDiagDiagSum (q := q) (m := m) (r := r) y ≠ 1) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y = 0 := by
  refine filteredDiagProofMass_eq_zero_of_allCoeff_zero
    (q := q) (m := m) (r := r) (ℓ := ℓ) F y ?_
  intro α hα
  exact filteredDiagProofCoeff_eq_zero_of_diagSum_ne_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α hα y hy

theorem filteredDiagProofCoeff_codebookFreq_eq_shiftFactor_mul
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (c : Fin m → ZMod q)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      =
    filteredDiagAnswerChar (q := q) (α - fun j => (∑ i : Fin m, c i) * α j) a
      *
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) := by
  simpa [filteredDiagCodebookFreq_diagSum_eq_coeffSum]
    using filteredDiagProofCoeff_eq_shiftFactor_mul
      (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) a

theorem filteredDiagProofCoeff_codebookFreq_eq_zero_of_coeffSum_ne_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (hα : α ≠ 0)
    (c : Fin m → ZMod q)
    (hc : (∑ i : Fin m, c i) ≠ 1) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      = 0 := by
  let r' : FilteredDiagAnswer q ℓ := fun j => (1 - ∑ i : Fin m, c i) * α j
  have hr'_ne_zero : r' ≠ 0 := by
    intro hr0
    apply hα
    funext j
    have hj := congrArg (fun f => f j) hr0
    have hone : (1 - ∑ i : Fin m, c i : ZMod q) ≠ 0 := sub_ne_zero.mpr hc.symm
    exact (mul_eq_zero.mp hj).resolve_left hone
  have hchar_ne_one :
      stdLinearAddCharPi (q := q) (ι := Fin ℓ) r' ≠ 1 :=
    stdLinearAddCharPi_ne_one_of_ne_zero (q := q) (ι := Fin ℓ) hr'_ne_zero
  have hexists :
      ∃ a : FilteredDiagAnswer q ℓ,
        filteredDiagAnswerChar (q := q) r' a ≠ 1 := by
    by_contra hno
    apply hchar_ne_one
    ext a
    by_contra ha
    exact (not_exists.mp hno a) ha
  rcases hexists with ⟨a, ha⟩
  have hshift :=
    filteredDiagProofCoeff_codebookFreq_eq_shiftFactor_mul
      (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α c a
  have hshift' :
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        =
      filteredDiagAnswerChar (q := q) r' a
        * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) := by
    have hfreq :
        (α - fun j => (∑ i : Fin m, c i) * α j)
          = r' := by
      funext j
      simp [r']
      ring
    simpa [hfreq] using hshift
  have hmul :
      (1 - filteredDiagAnswerChar (q := q) r' a)
        * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        = 0 := by
    calc
      (1 - filteredDiagAnswerChar (q := q) r' a)
          * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
              (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        =
      filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        -
      filteredDiagAnswerChar (q := q) r' a
        * filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) := by
          ring
      _ = 0 := by rw [← hshift', sub_self]
  have hone : (1 - filteredDiagAnswerChar (q := q) r' a) ≠ 0 := sub_ne_zero.mpr ha.symm
  exact (mul_eq_zero.mp hmul).resolve_left hone

theorem filteredDiagProofMass_codebookFreq_eq_zero_of_coeffSum_ne_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (c : Fin m → ZMod q)
    (hc : (∑ i : Fin m, c i) ≠ 1) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      = 0 := by
  refine filteredDiagProofMass_eq_zero_of_allCoeff_zero
    (q := q) (m := m) (r := r) (ℓ := ℓ) F
    (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) ?_
  intro α hα
  exact filteredDiagProofCoeff_codebookFreq_eq_zero_of_coeffSum_ne_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α hα c hc

end

end UniqueGames.ConstantRegime
