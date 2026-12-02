import Games.Unique.OverlapRounding
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailEdge

/-!
# Filtered-diagonal verifier soundness on a weighted unique game

The Fourier singleton masses are subprobabilities at each vertex. Independent label rounding
turns their weighted edge overlap into a bound in terms of the deterministic game value.
The verifier's remaining term is the average geometric mean of the two omitted masses.
-/

namespace UniqueGames.ConstantRegime

open Games

noncomputable section

theorem sum_filteredDiagNormalizedProofMass_singletons_le_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    (∑ i : Fin m, filteredDiagNormalizedProofMass F (filteredDiagBasisVector i)) ≤ 1 := by
  classical
  let : Fact (1 < q) := ⟨(Fact.out : Nat.Prime q).one_lt⟩
  have hi : Function.Injective (filteredDiagBasisVector (q := q) (m := m) (r := r)) :=
    filteredDiagCodebookFreq_injective.comp filteredDiagSingletonCoeff_injective
  let ν := filteredDiagNormalizedProofMass F
  calc
    (∑ i : Fin m, ν (filteredDiagBasisVector i)) =
        ∑ y ∈ Finset.univ.image (filteredDiagBasisVector (q := q) (m := m) (r := r)), ν y :=
      (Finset.sum_image (fun a _ b _ hab => hi hab)).symm
    _ ≤ ∑ y, ν y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        filteredDiagNormalizedProofMass_nonneg F y
    _ ≤ 1 - 1 / filteredDiagAnswerSize q ℓ := sum_filteredDiagNormalizedProofMass_le_one_sub_uniform F
    _ ≤ 1 := sub_le_self _ (by positivity)

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- Average acceptance of the product-tail test on the edge distribution.
The permutation in a unique game maps right answers to left answers. -/
def filteredDiagProductTailGameAcceptance
    {q m r ℓ : ℕ} [NeZero q] (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : ℝ :=
  ∑ e, (G.q.p e : ℝ) * filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p
    (Fu (G.left e)) (Fv (G.right e)) (G.perm e).symm

/-- Edge average of the geometric mean of the two omitted Fourier masses. -/
def filteredDiagGameOmittedCrossBound
    {q m r ℓ : ℕ} [NeZero q] (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : ℝ :=
  ∑ e, (G.q.p e : ℝ) * Real.sqrt
    (filteredDiagOmittedRankOneMass (Fu (G.left e)) *
      filteredDiagOmittedRankOneMass (Fv (G.right e)))

theorem filteredDiagGameOmittedCrossBound_le_sqrt_mean_masses
    {q m r ℓ : ℕ} [NeZero q] (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagGameOmittedCrossBound G Fu Fv ≤
      Real.sqrt ((∑ e, (G.q.p e : ℝ) * filteredDiagOmittedRankOneMass (Fu (G.left e))) *
        (∑ e, (G.q.p e : ℝ) * filteredDiagOmittedRankOneMass (Fv (G.right e)))) := by
  let w (e : E) : ℝ := G.q.p e
  let u (e : E) := filteredDiagOmittedRankOneMass (Fu (G.left e))
  let v (e : E) := filteredDiagOmittedRankOneMass (Fv (G.right e))
  have hw (e) : 0 ≤ w e := NNReal.coe_nonneg _
  have hleft : filteredDiagGameOmittedCrossBound G Fu Fv =
      ∑ e, Real.sqrt ((w e * u e) * (w e * v e)) := by
    apply Finset.sum_congr rfl
    intro e _
    change w e * Real.sqrt (u e * v e) = Real.sqrt ((w e * u e) * (w e * v e))
    rw [show (w e * u e) * (w e * v e) = (w e * w e) * (u e * v e) by ring,
      Real.sqrt_mul (mul_nonneg (hw e) (hw e)), Real.sqrt_mul_self (hw e)]
  rw [hleft]
  exact ForMathlib.sum_sqrt_product_le _ _ _
    (fun e => mul_nonneg (hw e) (filteredDiagOmittedRankOneMass_nonneg _))
    (fun e => mul_nonneg (hw e) (filteredDiagOmittedRankOneMass_nonneg _))

/-- Rounding bounds the weighted overlap of the two families of singleton masses. -/
theorem filteredDiagGameSingletonOverlap_le_sqrt_value
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m]
    (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    (∑ e, (G.q.p e : ℝ) * ∑ i : Fin m, Real.sqrt
      (filteredDiagNormalizedProofMass (Fu (G.left e)) (filteredDiagBasisVector i) *
        filteredDiagNormalizedProofMass (Fv (G.right e))
          (filteredDiagBasisVector ((G.perm e).symm i)))) ≤ Real.sqrt (m * G.value) := by
  classical
  let U (x : X) (i : Fin m) := filteredDiagNormalizedProofMass (Fu x) (filteredDiagBasisVector i)
  let V (y : Y) (i : Fin m) := filteredDiagNormalizedProofMass (Fv y) (filteredDiagBasisVector i)
  let u (x : X) (i : Fin m) := (U x i).toNNReal
  let v (y : Y) (i : Fin m) := (V y i).toNNReal
  have hU (x : X) (i : Fin m) : (u x i : ℝ) = U x i :=
    Real.coe_toNNReal _ (filteredDiagNormalizedProofMass_nonneg (Fu x) _)
  have hV (y : Y) (i : Fin m) : (v y i : ℝ) = V y i :=
    Real.coe_toNNReal _ (filteredDiagNormalizedProofMass_nonneg (Fv y) _)
  have hu (x : X) : ∑ i, u x i ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum, NNReal.coe_one, hU] using
      (sum_filteredDiagNormalizedProofMass_singletons_le_one (Fu x))
  have hv (y : Y) : ∑ i, v y i ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum, NNReal.coe_one, hV] using
      (sum_filteredDiagNormalizedProofMass_singletons_le_one (Fv y))
  simpa only [hU, hV, Fintype.card_fin] using G.sqrt_overlap_le_sqrt_card_mul_value u v hu hv

/-- Soundness with the mass-budget correction and the deterministic unique-game value. -/
theorem filteredDiagProductTailGameAcceptance_le_value
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m] (hq : 2 ≤ q)
    (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : ∀ y, filteredDiagFoldedProof (Fv y)) :
    filteredDiagProductTailGameAcceptance G Fu Fv ≤
      filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
      (1 - filteredDiagBadCoeff q (r + 2)) * filteredDiagGameOmittedCrossBound G Fu Fv +
      (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) *
        Real.sqrt (m * G.value) := by
  classical
  let w (e : E) : ℝ := G.q.p e
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)
  let b := filteredDiagBadCoeff q (r + 2)
  let B := filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ)
  let O (e : E) := Real.sqrt (filteredDiagOmittedRankOneMass (Fu (G.left e)) *
    filteredDiagOmittedRankOneMass (Fv (G.right e)))
  let L (e : E) := ∑ i : Fin m, Real.sqrt
    (filteredDiagNormalizedProofMass (Fu (G.left e)) (filteredDiagBasisVector i) *
      filteredDiagNormalizedProofMass (Fv (G.right e))
        (filteredDiagBasisVector ((G.perm e).symm i)))
  have hL : (∑ e, w e * L e) ≤ Real.sqrt (m * G.value) :=
    filteredDiagGameSingletonOverlap_le_sqrt_value G Fu Fv
  have hg : 0 ≤ g := by
    apply sub_nonneg.mpr
    apply filteredDiagAcceptCoeff_le_of_support_ge hq
    unfold filteredDiagFoldedMinSupport
    split <;> omega
  have hw : ∑ e, w e = 1 := by
    change (∑ e, (G.q.p e : ℝ)) = 1
    exact_mod_cast G.q.mass_one
  have hexpand (e : E) : w e * (B + (1 - b) * O e + g * L e) =
      w e * B + (1 - b) * (w e * O e) + g * (w e * L e) := by ring
  calc
    filteredDiagProductTailGameAcceptance G Fu Fv ≤
        ∑ e, w e * (B + (1 - b) * O e + g * L e) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass hq
          (Fu (G.left e)) (Fv (G.right e)) (hFv (G.right e)) (G.perm e).symm)
        (NNReal.coe_nonneg _)
    _ = B + (1 - b) * (∑ e, w e * O e) + g * (∑ e, w e * L e) := by
      simp only [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hL hg) _

/-- A nonnegative margin above the corrected verifier baseline implies a game value of at
least the squared normalized margin divided by the alphabet size. -/
theorem filteredDiagGameValue_ge_of_productTailAcceptance
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m]
    (hq : 2 ≤ q) (hr : 1 ≤ r) (G : EdgeUniqueGame X Y (Fin m) E)
    (Fu : X → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (Fv : Y → FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : ∀ y, filteredDiagFoldedProof (Fv y))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
        (1 - filteredDiagBadCoeff q (r + 2)) * filteredDiagGameOmittedCrossBound G Fu Fv + ε ≤
      filteredDiagProductTailGameAcceptance G Fu Fv) :
    (ε / (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))) ^ 2 / m ≤ G.value := by
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)
  have hg : 0 < g := filteredDiagGap_pos_of_arity hq (by omega)
  have h := filteredDiagProductTailGameAcceptance_le_value hq G Fu Fv hFv
  have hc : ε / g ≤ Real.sqrt (m * G.value) := by
    apply (div_le_iff₀ hg).mpr
    rw [mul_comm]
    linarith only [h, hacc]
  have hv : 0 ≤ G.value := G.toEdgeProjectionGame.value_nonneg
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs := (Real.le_sqrt (div_nonneg hε hg.le) (mul_nonneg hm.le hv)).mp hc
  apply (div_le_iff₀ hm).mpr
  rwa [mul_comm]

end

end UniqueGames.ConstantRegime
