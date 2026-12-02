import Probability.FDist.Partition
import Probability.FDist.Pi.Update
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailDecoding

/-!
# Independent marginals of the product-tail distribution

Diagonal coordinates are independent products of uniform field elements.
All off-diagonal coordinates are uniform and independent of the diagonal coordinates.
-/

namespace UniqueGames.ConstantRegime

open Boolean Probability

noncomputable section

def filteredDiagCoordProductLaw (q r : ℕ) [NeZero q] : FDist (ZMod q) :=
  (FDist.uniform (Fin (r + 1) → ZMod q)).map filteredDiagCoordProduct

def filteredDiagProductTailCoordinateLaw (q : ℕ) [NeZero q] {m r : ℕ}
    (z : FilteredDiagTuple m r) : FDist (ZMod q) := by
  classical
  exact if filteredDiagIsDiagTuple z then filteredDiagCoordProductLaw q r else FDist.uniform _

theorem filteredDiagProductTailLaw_eq_pi
    {q m r : ℕ} [NeZero q] :
    filteredDiagProductTailLaw q m r = FDist.pi (filteredDiagProductTailCoordinateLaw q) := by
  classical
  apply FDist.ext
  intro b
  let M := Fin m → Fin (r + 1) → ZMod q
  let W := FilteredDiagAmbient q m r
  let P (X : M) := ∀ i, filteredDiagCoordProduct (X i) = b (filteredDiagDiagTuple i)
  let R (U : W) := ∀ z, if filteredDiagIsDiagTuple z then True else U z = b z
  have hpre (s : M × W) :
      filteredDiagProductTail s.1 s.2 = b ↔ P s.1 ∧ R s.2 := by
    constructor
    · intro h
      constructor
      · intro i
        simpa using congrFun h (filteredDiagDiagTuple (r := r) i)
      · intro z
        by_cases hz : filteredDiagIsDiagTuple z
        · simp [hz]
        · simpa [hz, filteredDiagProductTail] using congrFun h z
    · rintro ⟨hP, hR⟩
      funext z
      by_cases hz : filteredDiagIsDiagTuple z
      · have he : filteredDiagDiagTuple (z 0) = z := by
          funext j
          exact (hz j).symm
        simpa [filteredDiagProductTail, hz, he] using hP (z 0)
      · simpa [filteredDiagProductTail, hz] using hR z
  have hP : (FDist.uniform M).probNNReal P =
      ∏ i : Fin m, (filteredDiagCoordProductLaw q r).p (b (filteredDiagDiagTuple i)) := by
    have hu : FDist.uniform M =
        FDist.pi (fun _ : Fin m => FDist.uniform (Fin (r + 1) → ZMod q)) := FDist.pi_uniform.symm
    rw [hu]
    change (FDist.pi _).probNNReal (fun X => ∀ i, filteredDiagCoordProduct (X i) = _) = _
    let κ (_ : Fin m) := FDist.uniform (Fin (r + 1) → ZMod q)
    have hprod := FDist.pi_probNNReal_forall κ (fun i Xi =>
      filteredDiagCoordProduct Xi = b (filteredDiagDiagTuple i))
    calc
      _ = ∏ i : Fin m, (FDist.uniform (Fin (r + 1) → ZMod q)).probNNReal
          (fun Xi => filteredDiagCoordProduct Xi = b (filteredDiagDiagTuple i)) := by
        refine Eq.trans ?_ hprod
        unfold FDist.probNNReal
        refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hX : ∀ i, filteredDiagCoordProduct (X i) = b (filteredDiagDiagTuple i) <;>
          simp [hX, κ]
      _ = _ := Finset.prod_congr rfl fun i _ =>
        (FDist.map_apply (FDist.uniform (Fin (r + 1) → ZMod q)) filteredDiagCoordProduct
          (b (filteredDiagDiagTuple i))).symm
  have hR : (FDist.uniform W).probNNReal R =
      ∏ z : FilteredDiagTuple m r, if filteredDiagIsDiagTuple z then 1
        else (FDist.uniform (ZMod q)).p (b z) := by
    have hu : FDist.uniform W =
        FDist.pi (fun _ : FilteredDiagTuple m r => FDist.uniform (ZMod q)) := FDist.pi_uniform.symm
    rw [hu]
    change (FDist.pi _).probNNReal (fun U =>
      ∀ z, if filteredDiagIsDiagTuple z then True else U z = b z) = _
    rw [FDist.pi_probNNReal_forall _ (fun z u =>
      if filteredDiagIsDiagTuple z then True else u = b z)]
    exact Finset.prod_congr rfl fun z _ => by
      by_cases hz : filteredDiagIsDiagTuple z <;>
        simp [hz, FDist.probNNReal_true, FDist.probNNReal_singleton]
  unfold filteredDiagProductTailLaw
  rw [FDist.map_apply, FDist.probNNReal_congr _ hpre, FDist.probNNReal_prod_event, hP, hR,
    FDist.pi_apply]
  let φ (z : FilteredDiagTuple m r) := (filteredDiagCoordProductLaw q r).p (b z)
  have hS : Finset.univ.filter (filteredDiagIsDiagTuple (m := m) (r := r)) =
      Finset.univ.image (filteredDiagDiagTuple (m := m) (r := r)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨z 0, funext fun j => (h j).symm⟩
    · rintro ⟨i, rfl⟩
      exact filteredDiagIsDiagTuple_diagTuple i
  have hd : (∏ i : Fin m, φ (filteredDiagDiagTuple i)) =
      ∏ z ∈ Finset.univ.filter filteredDiagIsDiagTuple, φ z := by
    rw [hS, Finset.prod_image]
    intro i _ j _ hij
    exact congrFun hij 0
  change (∏ i, φ (filteredDiagDiagTuple i)) * _ = _
  rw [hd]
  rw [← Finset.prod_filter_mul_prod_filter_not
    (s := Finset.univ) (p := filteredDiagIsDiagTuple (m := m) (r := r))
    (f := fun z => (filteredDiagProductTailCoordinateLaw q z).p (b z))]
  congr 1
  · exact Finset.prod_congr rfl fun z hz => by
      simp [filteredDiagProductTailCoordinateLaw, (Finset.mem_filter.mp hz).2, φ]
  · rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun z _ => by
      by_cases hz : filteredDiagIsDiagTuple z <;> simp [filteredDiagProductTailCoordinateLaw, hz]

theorem filteredDiagCoordProductLaw_p_le_zero
    {q r : ℕ} [NeZero q] [Fact q.Prime] (t : ZMod q) :
    (filteredDiagCoordProductLaw q r).p t ≤ (filteredDiagCoordProductLaw q r).p 0 := by
  classical
  let α := ZMod q
  let β := Fin r → ZMod q
  let e : α × β ≃ (Fin (r + 1) → ZMod q) := Fin.consEquiv (fun _ => ZMod q)
  let P (z : β) := filteredDiagCoordProduct z
  have hmap : ((FDist.uniform α).prod (FDist.uniform β)).map e = FDist.uniform _ := by
    rw [FDist.uniform_prod, FDist.uniform_map_equiv e]
  have he (a : α) :
      (filteredDiagCoordProductLaw q r).p a =
        ∑ z : β, (FDist.uniform β).p z *
          (FDist.uniform α).probNNReal (fun x => x * P z = a) := by
    unfold filteredDiagCoordProductLaw
    rw [← hmap, FDist.map_map, FDist.map_apply, FDist.probNNReal_prod_fiberwise_snd]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    exact FDist.probNNReal_congr _ (fun x => by
      change filteredDiagCoordProduct (Fin.cons x z) = a ↔ _
      rw [filteredDiagCoordProduct_cons])
  rw [he, he]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hz : P z = 0
  · simp [hz, FDist.probNNReal_true]
    exact FDist.probNNReal_le_one _ _
  · have hp (a : α) :
        (FDist.uniform α).probNNReal (fun x => x * P z = a) = (Fintype.card α : NNReal)⁻¹ := by
      calc
        _ = (FDist.uniform α).probNNReal (fun x => x = a / P z) :=
          FDist.probNNReal_congr _ (fun x => (eq_div_iff hz).symm)
        _ = _ := by rw [FDist.probNNReal_singleton, FDist.uniform_apply]
    rw [hp t, hp 0]

theorem filteredDiagCoordProductLaw_zero_eq_honest
    {q r : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q) :
    ((filteredDiagCoordProductLaw q r).p 0 : ℝ) = filteredDiagHonestCoeff q (r + 2) := by
  classical
  let : Fact (1 < q) := ⟨by omega⟩
  let i : Fin 1 := 0
  let z : FilteredDiagTuple 1 r := filteredDiagDiagTuple i
  let μ := filteredDiagProductTailLaw q 1 r
  have hp : μ.probNNReal (fun b => b z = 0) = (filteredDiagCoordProductLaw q r).p 0 := by
    rw [← FDist.map_apply μ (fun b => b z) 0]
    unfold μ
    rw [filteredDiagProductTailLaw_eq_pi, FDist.pi_map_coord]
    simp [filteredDiagProductTailCoordinateLaw, z, filteredDiagIsDiagTuple_diagTuple]
  have he : ((filteredDiagCoordProductLaw q r).p 0 : ℝ) = filteredDiagSingletonZeroProb μ.p i := by
    rw [← hp]
    unfold FDist.probNNReal filteredDiagSingletonZeroProb wavg
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun b _ => by
      by_cases hb : b z = 0 <;> simp [z] at hb ⊢ <;> simp [hb]
  rw [he, ← filteredDiagCodebookZeroProb_singletonCoeff]
  unfold μ
  rw [filteredDiagCodebookZeroProb_productTailLaw hq, filteredDiagCoeffSupport_singleton]
  rfl

theorem filteredDiagProductTailCoordinateLaw_p_le_honest
    {q m r : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (z : FilteredDiagTuple m r) (t : ZMod q) :
    ((filteredDiagProductTailCoordinateLaw q z).p t : ℝ) ≤ filteredDiagHonestCoeff q (r + 2) := by
  unfold filteredDiagProductTailCoordinateLaw
  split
  · rw [← filteredDiagCoordProductLaw_zero_eq_honest hq]
    exact_mod_cast filteredDiagCoordProductLaw_p_le_zero (r := r) t
  · rw [FDist.uniform_apply]
    simp only [ZMod.card, ← one_div]
    apply (filteredDiagUniformCoeff_le_badCoeff hq).trans
    exact filteredDiagAcceptCoeff_le_of_support_ge hq
      (show 1 ≤ filteredDiagFoldedMinSupport q by unfold filteredDiagFoldedMinSupport; split <;> omega)

end

end UniqueGames.ConstantRegime
