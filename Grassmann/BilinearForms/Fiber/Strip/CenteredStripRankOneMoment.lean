import Boolean.FiniteGroup.Cayley
import Grassmann.HGraph.Basic
import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.Walk.DotPairingNondegenerate
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripColumnWeighted
import Grassmann.BilinearForms.Fiber.Fourier.RankOneDensitySensitive
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAnchor
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripQRReadout

/-! CSF scalar baseline moment under actual proper-cut anchor densities. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- A complete column tensor projection is the actual flattened row-fiber mean. -/
theorem tensorSubmoduleProjection_column_eq_conditionalRowAverage {p q r : ℕ}
    (b : NonzeroVector q) (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorSubmoduleProjection (tensorStrip 0 b.val) f x =
      conditionalRowAverage b.val (fun M => f ((tensorFlattenV p q r).symm M))
        (rowReadout b.val (tensorFlattenV p q r x)) := by
  let lift (w : Fin (p*r) → F2) : tensorStrip (p := p) (r := r) 0 b.val :=
    ⟨(tensorFlattenV p q r).symm (outerProduct b.val w),
      (mem_tensorStrip_column_iff _ _).mpr ⟨(fun i k => w (finProdFinEquiv (i,k))), rfl⟩⟩
  have hexp : tensorSubmoduleProjection (tensorStrip 0 b.val) f x =
      ∑ w : Fin (p*r) → F2, tensorFourierCoeff f (lift w).val * tensorCharacter (lift w).val x := by
    unfold tensorSubmoduleProjection
    symm
    apply Finset.sum_bij (fun w _ => lift w)
    · intro w _
      exact Finset.mem_univ _
    · intro w _ v _ he
      obtain ⟨j, hj⟩ := exists_apply_eq_one_of_ne_zero b.property
      funext k
      have ht := congrArg (fun A : tensorStrip (p := p) (r := r) 0 b.val =>
        tensorFlattenV p q r A.val j k) he
      change (tensorFlattenV p q r ((tensorFlattenV p q r).symm (outerProduct b.val w))) j k =
        (tensorFlattenV p q r ((tensorFlattenV p q r).symm (outerProduct b.val v))) j k at ht
      simp only [Equiv.apply_symm_apply, outerProduct, hj, one_mul] at ht
      exact ht
    · intro A _
      obtain ⟨D, hD⟩ := (mem_tensorStrip_column_iff _ _).mp A.property
      refine ⟨fun k => D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
        Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      rw [hD]
      ext i j k
      change b.val j * D (finProdFinEquiv.symm (finProdFinEquiv (i,k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i,k))).2 = b.val j * D i k
      simp
    · intro w _
      rfl
  rw [hexp]
  have hinv := Boolean.fourierInversion
    (B := UniqueGames.dotPairing (ι := Fin (p*r)))
    UniqueGames.dotPairing_flip_nondegenerate
    (conditionalRowAverage b.val (fun M => f ((tensorFlattenV p q r).symm M)))
    (rowReadout b.val (tensorFlattenV p q r x))
  change conditionalRowAverage b.val (fun M => f ((tensorFlattenV p q r).symm M)) _ =
    ∑ w : Fin (p*r) → F2,
      vectorFourierCoeff (conditionalRowAverage b.val (fun M => f ((tensorFlattenV p q r).symm M))) w *
        Grassmann.f2Sign (dotProduct w (rowReadout b.val (tensorFlattenV p q r x))) at hinv
  rw [hinv]
  apply Finset.sum_congr rfl
  intro w _
  rw [vectorFourierCoeff_conditionalRowAverage b]
  simp only [lift, tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenV,
    tensorCharacter_eq_matrixCharacter_tensorFlattenV, Equiv.apply_symm_apply,
    matrixCharacter_outerProduct]

/-- Exact signed transport of the full Q-rank-one baseline, including zero. -/
theorem tensorColumnRankOneProjection_eq_matrix {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorColumnRankOneProjection f x =
      rankAtMostOneProjection (fun M => f ((tensorFlattenV p q r).symm M))
        (tensorFlattenV p q r x) := by
  rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal,
    avg_comp_tensorFlattenV_symm]
  unfold tensorColumnRankOneProjection
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [rowRulingMarginal_eq_conditionalRowAverage_sub_avg,
    avg_comp_tensorFlattenV_symm, tensorSubmoduleProjection_column_eq_conditionalRowAverage]

/-- Adding the actual zero mode to the indicator rank-one projection costs
only the stated constant464, retaining the density exponent two. -/
theorem rankAtMostOneProjection_indicator_fourth_moment_le {p q : ℕ}
    (S : MatrixSpace p q → Bool) (Delta : ℝ)
    (hmean : Probability.avg (Probability.boolIndicator S) ≤ Delta)
    (hrow : ∀ (a : NonzeroVector p) z,
      conditionalRowAverage a.val (Probability.boolIndicator S) z ≤ Delta)
    (hcol : ∀ (b : NonzeroVector q) z,
      conditionalRowAverage b.val (fun T : MatrixSpace q p => Probability.boolIndicator S T.transpose) z ≤ Delta) :
    Probability.avg (fun x => rankAtMostOneProjection (Probability.boolIndicator S) x ^ 4) ≤
      464 * Delta ^ 2 * Probability.avg (Probability.boolIndicator S) := by
  let f := Probability.boolIndicator S
  let mu := Probability.avg f
  have hmu : 0 ≤ mu := Probability.avg_nonneg (fun x => by simp [f, Probability.boolIndicator]; split <;> norm_num)
  have hmuOne : mu ≤ 1 := by
    calc
      mu ≤ Probability.avg (fun _ : MatrixSpace p q => (1 : ℝ)) := by
        apply Probability.avg_le_avg
        intro x
        simp [f, Probability.boolIndicator]
        split <;> norm_num
      _ = 1 := Probability.avg_const 1
  have hmuSq : mu ^ 2 ≤ mu := by nlinarith only [hmu, hmuOne]
  have hDeltaSq : mu ^ 2 ≤ Delta ^ 2 := pow_le_pow_left₀ hmu hmean 2
  have hmuFour : mu ^ 4 ≤ Delta ^ 2 * mu := by
    nlinarith only [mul_le_mul_of_nonneg_right hDeltaSq (sq_nonneg mu),
      mul_le_mul_of_nonneg_left hmuSq (sq_nonneg Delta)]
  have hsplit (x : MatrixSpace p q) : rankAtMostOneProjection f x =
      mu + projection (rankOneFrequencies p q) f x := by
    rw [rankAtMostOneProjection, matrixFourierCoeff_zero]
    congr 1
    symm
    exact Finset.sum_subtype _ (fun A => by simp [rankOneFrequencies])
      (fun A => matrixFourierCoeff f A * matrixCharacter A x)
  have h57 := rankOneProjection_indicator_fourth_moment_densitySensitive_le S Delta hmean hrow hcol
  change Probability.avg (fun x => rankAtMostOneProjection f x ^ 4) ≤ 464 * Delta ^ 2 * mu
  calc
    _ ≤ Probability.avg (fun x => 8 * (mu ^ 4 + projection (rankOneFrequencies p q) f x ^ 4)) := by
      apply Probability.avg_le_avg
      intro x
      rw [hsplit]
      set v := projection (rankOneFrequencies p q) f x
      nlinarith only [sq_nonneg (mu ^ 2 - v ^ 2), sq_nonneg ((mu - v) * (mu + v)),
        sq_nonneg ((mu - v) ^ 2)]
    _ = 8 * (mu ^ 4 + Probability.avg (fun x => projection (rankOneFrequencies p q) f x ^ 4)) := by
      rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_const]
    _ ≤ _ := by nlinarith only [hmuFour, h57]

/-- The actual one-dimensional PR anchor for a flattened column readout. -/
def bilinearPRReadoutAnchor {n : ℕ} (B : MatrixSpace n n) : ProperCutAnchor n where
  singletonP := ⊥
  singletonQ := ⊥
  singletonR := ⊥
  bilinearPQ := ⊥
  bilinearPR := Submodule.span F2 {B}
  bilinearQR := ⊥

theorem complexity_bilinearPRReadoutAnchor_le {n : ℕ} (B : MatrixSpace n n) :
    (bilinearPRReadoutAnchor B).complexity ≤ 1 := by
  unfold ProperCutAnchor.complexity bilinearPRReadoutAnchor
  dsimp only
  rw [finrank_bot, finrank_bot]
  by_cases hB : B = 0
  · rw [hB, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    norm_num
  · rw [finrank_span_singleton (K := F2) hB]

/-- Every frequency in the actual transposed V-flattening ruling belongs to
its original PR anchor. -/
theorem transposeFlattenV_ruling_mem_anchor {n : ℕ} (w : Fin (n*n) → F2)
    (z : Fin n → F2) :
    (tensorFlattenV n n n).symm (outerProduct w z).transpose ∈
      (bilinearPRReadoutAnchor (fun i k => w (finProdFinEquiv (i,k)))).frequencySpace := by
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_right
  refine ⟨fun j => ⟨z j • (fun i k => w (finProdFinEquiv (i,k))),
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩, ?_⟩
  ext i j k
  change z j * w (finProdFinEquiv (i,k)) = w (finProdFinEquiv (i,k)) * z j
  ring

/-- The proper-cut anchor cap controls the genuine transposed V-readout
fiber; equality follows from its retained Fourier ruling. -/
theorem conditionalTransposeFlattenV_le_anchor {n : ℕ}
    (f : TensorSpace n n n → ℝ) (Delta : ℝ)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace f x ≤ Delta)
    (w : NonzeroVector (n*n)) (z : Fin n → F2) :
    conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => f ((tensorFlattenV n n n).symm M.transpose)) z ≤ Delta := by
  let D := bilinearPRReadoutAnchor (fun i k => w.val (finProdFinEquiv (i,k)))
  let g := tensorSubmoduleProjection D.frequencySpace f
  have hD : D.complexity ≤ 2 := (complexity_bilinearPRReadoutAnchor_le _).trans (by norm_num)
  have hg (x) : g x ≤ Delta := by
    dsimp [g]
    rw [tensorSubmoduleProjection_eq_fiberDensity]
    exact hAnchor D hD x
  have hcoeff (u : Fin n → F2) :
      matrixFourierCoeff (fun M : MatrixSpace (n*n) n => f ((tensorFlattenV n n n).symm M.transpose))
        (outerProduct w.val u) =
      matrixFourierCoeff (fun M : MatrixSpace (n*n) n => g ((tensorFlattenV n n n).symm M.transpose))
        (outerProduct w.val u) := by
    have he (h : TensorSpace n n n → ℝ) :
        matrixFourierCoeff (fun M : MatrixSpace (n*n) n => h ((tensorFlattenV n n n).symm M.transpose))
          (outerProduct w.val u) =
        tensorFourierCoeff h ((tensorFlattenV n n n).symm (outerProduct w.val u).transpose) := by
      rw [tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenV, Equiv.apply_symm_apply]
      have hc := matrixFourierCoeff_transpose (fun M => h ((tensorFlattenV n n n).symm M))
        (outerProduct w.val u).transpose
      simp only [Matrix.transpose_transpose] at hc
      exact hc
    rw [he, he]
    dsimp [g]
    rw [tensorFourierCoeff_tensorSubmoduleProjection,
      ite_eq_left (transposeFlattenV_ruling_mem_anchor w.val u)]
  have heq : conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => f ((tensorFlattenV n n n).symm M.transpose)) z =
      conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => g ((tensorFlattenV n n n).symm M.transpose)) z := by
    have hi (h : MatrixSpace (n*n) n → ℝ) := Boolean.fourierInversion
      (B := UniqueGames.dotPairing (ι := Fin n)) UniqueGames.dotPairing_flip_nondegenerate
      (conditionalRowAverage w.val h) z
    rw [hi, hi]
    change (∑ u : Fin n → F2, vectorFourierCoeff (conditionalRowAverage w.val _) u *
      Grassmann.f2Sign (dotProduct u z)) =
      ∑ u : Fin n → F2, vectorFourierCoeff (conditionalRowAverage w.val _) u *
        Grassmann.f2Sign (dotProduct u z)
    simp only [vectorFourierCoeff_conditionalRowAverage w, hcoeff]
  rw [heq]
  obtain ⟨M, hM⟩ := rowReadoutLinear_surjective (q := n) w.property z
  let : Nonempty {M : MatrixSpace (n*n) n // rowReadout w.val M = z} := ⟨⟨M, hM⟩⟩
  unfold conditionalRowAverage
  calc
    _ ≤ Probability.avg (fun _ : {M : MatrixSpace (n*n) n // rowReadout w.val M = z} => Delta) :=
      Probability.avg_le_avg (fun M => hg _)
    _ = Delta := Probability.avg_const Delta

/-- CSF equation (C) for the actual complete Q-flattened rank-one baseline,
under the original complexity-two proper-cut anchor density cap. -/
theorem tensorColumnRankOneProjection_indicator_fourth_moment_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x => tensorColumnRankOneProjection (Probability.boolIndicator S) x ^ 4) ≤
      464 * Delta ^ 2 * Probability.avg (Probability.boolIndicator S) := by
  have hmean := hAnchor (mixedStripAnchor 0 0) (mixedStripAnchor_complexity_le_two 0 0) 0
  rw [mixedStripAnchor_zero_fiberDensity] at hmean
  have hmeanM : Probability.avg (Probability.boolIndicator (fun M => S ((tensorFlattenV n n n).symm M))) ≤ Delta := by
    change Probability.avg (fun M => Probability.boolIndicator S ((tensorFlattenV n n n).symm M)) ≤ Delta
    rw [avg_comp_tensorFlattenV_symm]
    exact hmean
  have hrow (b : NonzeroVector n) (z : Fin (n*n) → F2) :
      conditionalRowAverage b.val (Probability.boolIndicator (fun M => S ((tensorFlattenV n n n).symm M))) z ≤ Delta := by
    obtain ⟨M, hM⟩ := rowReadoutLinear_surjective (q := n*n) b.property z
    have hp := hAnchor (mixedStripAnchor 0 b.val) (mixedStripAnchor_complexity_le_two 0 b.val)
      ((tensorFlattenV n n n).symm M)
    rw [mixedStripAnchor_frequencySpace, ← tensorSubmoduleProjection_eq_fiberDensity,
      tensorSubmoduleProjection_column_eq_conditionalRowAverage] at hp
    simp only [Equiv.apply_symm_apply] at hp
    change rowReadout b.val M = z at hM
    rw [hM] at hp
    exact hp
  have hcol (w : NonzeroVector (n*n)) (z : Fin n → F2) :
      conditionalRowAverage w.val (fun M : MatrixSpace (n*n) n =>
        Probability.boolIndicator (fun N => S ((tensorFlattenV n n n).symm N)) M.transpose) z ≤ Delta :=
    conditionalTransposeFlattenV_le_anchor (Probability.boolIndicator S) Delta hAnchor w z
  have h := rankAtMostOneProjection_indicator_fourth_moment_le
    (fun M => S ((tensorFlattenV n n n).symm M)) Delta hmeanM hrow hcol
  change Probability.avg (fun M => rankAtMostOneProjection
      (fun N => Probability.boolIndicator S ((tensorFlattenV n n n).symm N)) M ^ 4) ≤
    464 * Delta ^ 2 * Probability.avg (fun M => Probability.boolIndicator S ((tensorFlattenV n n n).symm M)) at h
  rw [avg_comp_tensorFlattenV_symm] at h
  calc
    _ = Probability.avg (fun M => rankAtMostOneProjection
        (fun N => Probability.boolIndicator S ((tensorFlattenV n n n).symm N)) M ^ 4) := by
      simp_rw [tensorColumnRankOneProjection_eq_matrix]
      exact Probability.avg_equiv (tensorFlattenV n n n) (fun M => rankAtMostOneProjection
        (fun N => Probability.boolIndicator S ((tensorFlattenV n n n).symm N)) M ^ 4)
    _ ≤ _ := h

/-- A complete row tensor projection is the actual U-flattened row-fiber mean. -/
theorem tensorSubmoduleProjection_row_eq_conditionalRowAverage {p q r : ℕ}
    (a : NonzeroVector p) (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorSubmoduleProjection (tensorStrip a.val 0) f x =
      conditionalRowAverage a.val (fun M => f ((tensorFlattenU p q r).symm M))
        (rowReadout a.val (tensorFlattenU p q r x)) := by
  let lift (w : Fin (q*r) → F2) : tensorStrip (q := q) (r := r) a.val 0 :=
    ⟨(tensorFlattenU p q r).symm (outerProduct a.val w),
      (mem_tensorStrip_row_iff _ _).mpr ⟨(fun j k => w (finProdFinEquiv (j,k))), rfl⟩⟩
  have hexp : tensorSubmoduleProjection (tensorStrip a.val 0) f x =
      ∑ w : Fin (q*r) → F2, tensorFourierCoeff f (lift w).val * tensorCharacter (lift w).val x := by
    unfold tensorSubmoduleProjection
    symm
    apply Finset.sum_bij (fun w _ => lift w)
    · intro w _
      exact Finset.mem_univ _
    · intro w _ v _ he
      obtain ⟨i, hi⟩ := exists_apply_eq_one_of_ne_zero a.property
      funext k
      have ht := congrArg (fun A : tensorStrip (q := q) (r := r) a.val 0 =>
        tensorFlattenU p q r A.val i k) he
      change (tensorFlattenU p q r ((tensorFlattenU p q r).symm (outerProduct a.val w))) i k =
        (tensorFlattenU p q r ((tensorFlattenU p q r).symm (outerProduct a.val v))) i k at ht
      simp only [Equiv.apply_symm_apply, outerProduct, hi, one_mul] at ht
      exact ht
    · intro A _
      obtain ⟨D, hD⟩ := (mem_tensorStrip_row_iff _ _).mp A.property
      refine ⟨fun k => D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
        Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      rw [hD]
      ext i j k
      change a.val i * D (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = a.val i * D j k
      simp
    · intro w _
      rfl
  rw [hexp]
  have hinv := Boolean.fourierInversion
    (B := UniqueGames.dotPairing (ι := Fin (q*r)))
    UniqueGames.dotPairing_flip_nondegenerate
    (conditionalRowAverage a.val (fun M => f ((tensorFlattenU p q r).symm M)))
    (rowReadout a.val (tensorFlattenU p q r x))
  change conditionalRowAverage a.val (fun M => f ((tensorFlattenU p q r).symm M)) _ =
    ∑ w : Fin (q*r) → F2,
      vectorFourierCoeff (conditionalRowAverage a.val (fun M => f ((tensorFlattenU p q r).symm M))) w *
        Grassmann.f2Sign (dotProduct w (rowReadout a.val (tensorFlattenU p q r x))) at hinv
  rw [hinv]
  apply Finset.sum_congr rfl
  intro w _
  rw [vectorFourierCoeff_conditionalRowAverage a]
  simp only [lift, tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenU,
    tensorCharacter_eq_matrixCharacter_tensorFlattenU, Equiv.apply_symm_apply,
    matrixCharacter_outerProduct]

/-- Exact signed transport of the full P-rank-one baseline, including zero. -/
theorem tensorRowRankOneProjection_eq_matrix {p q r : ℕ}
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) :
    tensorRowRankOneProjection f x =
      rankAtMostOneProjection (fun M => f ((tensorFlattenU p q r).symm M))
        (tensorFlattenU p q r x) := by
  rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal,
    avg_comp_tensorFlattenU_symm]
  unfold tensorRowRankOneProjection
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [rowRulingMarginal_eq_conditionalRowAverage_sub_avg,
    avg_comp_tensorFlattenU_symm, tensorSubmoduleProjection_row_eq_conditionalRowAverage]

/-- CSF equation (C) for the actual complete P-flattened rank-one baseline,
under the original complexity-two proper-cut anchor density cap. -/
theorem tensorRowRankOneProjection_indicator_fourth_moment_le {n : ℕ}
    (S : TensorSpace n n n → Bool) (Delta : ℝ)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace (Probability.boolIndicator S) x ≤ Delta) :
    Probability.avg (fun x => tensorRowRankOneProjection (Probability.boolIndicator S) x ^ 4) ≤
      464 * Delta ^ 2 * Probability.avg (Probability.boolIndicator S) := by
  have hmean := hAnchor (mixedStripAnchor 0 0) (mixedStripAnchor_complexity_le_two 0 0) 0
  rw [mixedStripAnchor_zero_fiberDensity] at hmean
  have hmeanM : Probability.avg (Probability.boolIndicator (fun M => S ((tensorFlattenU n n n).symm M))) ≤ Delta := by
    change Probability.avg (fun M => Probability.boolIndicator S ((tensorFlattenU n n n).symm M)) ≤ Delta
    rw [avg_comp_tensorFlattenU_symm]
    exact hmean
  have hrow (b : NonzeroVector n) (z : Fin (n*n) → F2) :
      conditionalRowAverage b.val (Probability.boolIndicator (fun M => S ((tensorFlattenU n n n).symm M))) z ≤ Delta := by
    obtain ⟨M, hM⟩ := rowReadoutLinear_surjective (q := n*n) b.property z
    have hp := hAnchor (mixedStripAnchor b.val 0) (mixedStripAnchor_complexity_le_two b.val 0)
      ((tensorFlattenU n n n).symm M)
    rw [mixedStripAnchor_frequencySpace, ← tensorSubmoduleProjection_eq_fiberDensity,
      tensorSubmoduleProjection_row_eq_conditionalRowAverage] at hp
    simp only [Equiv.apply_symm_apply] at hp
    change rowReadout b.val M = z at hM
    rw [hM] at hp
    exact hp
  have hcol (w : NonzeroVector (n*n)) (z : Fin n → F2) :
      conditionalRowAverage w.val (fun M : MatrixSpace (n*n) n =>
        Probability.boolIndicator (fun N => S ((tensorFlattenU n n n).symm N)) M.transpose) z ≤ Delta :=
    conditionalTransposeFlattenU_le_anchor (Probability.boolIndicator S) Delta hAnchor w z
  have h := rankAtMostOneProjection_indicator_fourth_moment_le
    (fun M => S ((tensorFlattenU n n n).symm M)) Delta hmeanM hrow hcol
  change Probability.avg (fun M => rankAtMostOneProjection
      (fun N => Probability.boolIndicator S ((tensorFlattenU n n n).symm N)) M ^ 4) ≤
    464 * Delta ^ 2 * Probability.avg (fun M => Probability.boolIndicator S ((tensorFlattenU n n n).symm M)) at h
  rw [avg_comp_tensorFlattenU_symm] at h
  calc
    _ = Probability.avg (fun M => rankAtMostOneProjection
        (fun N => Probability.boolIndicator S ((tensorFlattenU n n n).symm N)) M ^ 4) := by
      simp_rw [tensorRowRankOneProjection_eq_matrix]
      exact Probability.avg_equiv (tensorFlattenU n n n) (fun M => rankAtMostOneProjection
        (fun N => Probability.boolIndicator S ((tensorFlattenU n n n).symm N)) M ^ 4)
    _ ≤ _ := h

end Grassmann.BilinearForms
