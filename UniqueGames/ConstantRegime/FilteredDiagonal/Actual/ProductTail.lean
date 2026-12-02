import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AcceptanceDecoding
import Probability.FDist.UniformProduct
import UniqueGames.LongCode.Fourier

/-!
# A tail distribution that realizes the codebook coefficients

Each diagonal tail coordinate is the product of an independent uniform tuple. The remaining
coordinates are independent uniform field elements. The pure-step character calculation gives
the exact codebook zero probabilities for this distribution.
-/

namespace UniqueGames.ConstantRegime

open Boolean Probability

noncomputable section

/-- Products on the diagonal and uniform field entries off it. -/
def filteredDiagProductTail {q m r : ℕ} [NeZero q]
    (X : Fin m → Fin (r + 1) → ZMod q) (U : FilteredDiagAmbient q m r) :
    FilteredDiagAmbient q m r := by
  classical
  exact fun z => if filteredDiagIsDiagTuple z then filteredDiagCoordProduct (X (z 0)) else U z

@[simp] theorem filteredDiagProductTail_diag
    {q m r : ℕ} [NeZero q] (X : Fin m → Fin (r + 1) → ZMod q)
    (U : FilteredDiagAmbient q m r) (i : Fin m) :
    filteredDiagProductTail X U (filteredDiagDiagTuple i) = filteredDiagCoordProduct (X i) := by
  simp [filteredDiagProductTail, filteredDiagIsDiagTuple_diagTuple, filteredDiagDiagTuple]

/-- The pure-step tail law, as the pushforward of two independent finite uniform samples. -/
def filteredDiagProductTailLaw (q m r : ℕ) [NeZero q] :
    FDist (FilteredDiagAmbient q m r) :=
  ((FDist.uniform (Fin m → Fin (r + 1) → ZMod q)).prod
    (FDist.uniform (FilteredDiagAmbient q m r))).map
      (fun X => filteredDiagProductTail X.1 X.2)

theorem filteredDiagProductTailLaw_sum
    {q m r : ℕ} [NeZero q] : ∑ b, ((filteredDiagProductTailLaw q m r).p b : ℝ) = 1 := by
  rw [← NNReal.coe_sum, (filteredDiagProductTailLaw q m r).mass_one]
  rfl

theorem filteredDiagCodebookPureCoeff_eq_uniform_char
    {q m r : ℕ} [NeZero q] [Fact q.Prime] (c : Fin m → ZMod q) :
    filteredDiagCodebookPureCoeff (n := r) c =
      (∑ X : Fin m → Fin (r + 1) → ZMod q,
        ZMod.stdAddChar (N := q) (∑ i, c i * filteredDiagCoordProduct (X i))) /
          (Fintype.card (Fin m → Fin (r + 1) → ZMod q) : ℂ) := by
  unfold filteredDiagCodebookPureCoeff
  simp_rw [stdAddChar_sum_eq_prod]
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_fun]
  simp

theorem filteredDiagCodebookZeroProb_productTailLaw
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (c : Fin m → ZMod q) :
    filteredDiagCodebookZeroProb (filteredDiagProductTailLaw q m r).p c =
      filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card := by
  classical
  let E (X : Fin m → Fin (r + 1) → ZMod q) := ∑ i, c i * filteredDiagCoordProduct (X i)
  let N := Fintype.card (Fin m → Fin (r + 1) → ZMod q)
  let C : ℝ := filteredDiagRawCoeff q (r + 2) (filteredDiagCoeffSupport c).card
  have hprob :
      filteredDiagCodebookZeroProb (filteredDiagProductTailLaw q m r).p c =
        (∑ X : Fin m → Fin (r + 1) → ZMod q, if E X = 0 then (1 : ℝ) else 0) / N := by
    let P (b : FilteredDiagAmbient q m r) :=
      (∑ i, c i * b (filteredDiagDiagTuple (r := r) i)) = 0
    have hP : filteredDiagCodebookZeroProb (filteredDiagProductTailLaw q m r).p c =
        (filteredDiagProductTailLaw q m r).prob P := by
      unfold filteredDiagCodebookZeroProb wavg FDist.prob FDist.probNNReal
      rw [NNReal.coe_sum]
      exact Finset.sum_congr rfl (fun b _ => by by_cases hb : P b <;> simp [P] at hb ⊢ <;> simp [hb])
    rw [hP, filteredDiagProductTailLaw, FDist.prob_map_preimage]
    have hmap (X : (Fin m → Fin (r + 1) → ZMod q) × FilteredDiagAmbient q m r) :
        P (filteredDiagProductTail X.1 X.2) = (E X.1 = 0) := by
      simp [P, E]
    simp_rw [hmap]
    exact (FDist.prob_prod_fst_event (FDist.uniform _) (FDist.uniform _) (fun X => E X = 0)).trans
      (FDist.uniform_prob_eq_average_indicator _ (fun X => E X = 0))
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hchar (t : ZMod q) :
      (if t = 0 then (1 : ℂ) else 0) =
        (∑ a : ZMod q, ZMod.stdAddChar (N := q) (a * t)) / q := by
    simp_rw [mul_comm _ t]
    rw [sum_stdAddChar_mul_eq_ite]
    split <;> simp [hqC]
  have hcoeff (a : ZMod q) :
      (∑ X : Fin m → Fin (r + 1) → ZMod q, ZMod.stdAddChar (N := q) (a * E X)) / N =
        if a = 0 then (1 : ℂ) else (C : ℂ) := by
    have heq (X : Fin m → Fin (r + 1) → ZMod q) :
        a * E X = ∑ i, (a * c i) * filteredDiagCoordProduct (X i) := by
      simp [E, Finset.mul_sum, mul_assoc]
    simp_rw [heq]
    rw [← filteredDiagCodebookPureCoeff_eq_uniform_char (fun i => a * c i)]
    by_cases ha : a = 0
    · rw [ite_eq_left ha]
      exact filteredDiagCodebookPureCoeff_empty hq (by simp [ha, filteredDiagCoeffSupport])
    · rw [ite_eq_right ha, filteredDiagCodebookPureCoeff_eq_rawCoeff hq]
      have hs : filteredDiagCoeffSupport (fun i => a * c i) = filteredDiagCoeffSupport c := by
        ext i
        simp [filteredDiagCoeffSupport, mul_eq_zero, ha]
      rw [hs]
  have hsum : (∑ a : ZMod q, if a = 0 then (1 : ℂ) else (C : ℂ)) =
      1 + ((q : ℂ) - 1) * C := by
    let f (a : ZMod q) := if a = 0 then (1 : ℂ) else (C : ℂ)
    change (∑ a, f a) = _
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ 0)]
    have hs : (∑ a ∈ Finset.univ.erase (0 : ZMod q), f a) = (q - 1 : ℕ) * (C : ℂ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (C : ℂ))
          (fun a ha => ite_eq_right (Finset.mem_erase.mp ha).1)]
      simp
    rw [hs, Nat.cast_sub (by omega : 1 ≤ q)]
    simp [f, add_comm]
  rw [hprob]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, apply_ite,
    Complex.ofReal_one, Complex.ofReal_zero]
  calc
    (∑ X, if E X = 0 then (1 : ℂ) else 0) / N =
        ((∑ X, ∑ a : ZMod q, ZMod.stdAddChar (N := q) (a * E X)) / q) / N := by
      simp_rw [hchar]
      simp only [Finset.sum_div]
    _ = (∑ a : ZMod q, (∑ X, ZMod.stdAddChar (N := q) (a * E X)) / N) / q := by
      rw [div_right_comm, Finset.sum_comm, Finset.sum_div]
    _ = _ := by
      simp_rw [hcoeff]
      rw [hsum]
      unfold filteredDiagAcceptCoeff C
      push_cast
      rfl

end

end UniqueGames.ConstantRegime
