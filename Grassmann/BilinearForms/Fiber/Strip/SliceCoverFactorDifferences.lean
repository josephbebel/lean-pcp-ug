import Grassmann.BilinearForms.Fiber.Family.NoncommonFactorSupport

/-! Theorem 4.1: factor differences in an actual output slice cover. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- Literal membership in the sum of the three singleton slice spaces. -/
def tensorSliceCover {p q r : ℕ}
    (U : Submodule F2 (Fin p → F2)) (V : Submodule F2 (Fin q → F2))
    (W : Submodule F2 (Fin r → F2)) (X : TensorSpace p q r) : Prop :=
  ∃ Y Z T : TensorSpace p q r, X = Y + Z + T ∧
    tensorPModeSpace Y ≤ U ∧ tensorQModeSpace Z ≤ V ∧
    Submodule.span F2 (Set.range (tensorFlattenUV p q r T).row) ≤ W

/-- Contracting a genuine cover by a functional annihilating its P space
leaves an actual V-supported matrix and an actual W-supported matrix. -/
theorem tensorSliceCover_contractP {p q r : ℕ}
    (U : Submodule F2 (Fin p → F2)) (V : Submodule F2 (Fin q → F2))
    (W : Submodule F2 (Fin r → F2)) (X : TensorSpace p q r)
    (hX : tensorSliceCover U V W X)
    (phi : (Fin p → F2) →ₗ[F2] F2) (hphi : ∀ u ∈ U, phi u = 0) :
    ∃ D E : MatrixSpace q r,
      (fun j k => phi (fun i => X i j k)) = D + E ∧
      Submodule.span F2 (Set.range D.col) ≤ V ∧
      Submodule.span F2 (Set.range E.row) ≤ W := by
  obtain ⟨Y,Z,T,hX,hY,hZ,hT⟩ := hX
  let D : MatrixSpace q r := fun j k => phi (fun i => Z i j k)
  let E : MatrixSpace q r := fun j k => phi (fun i => T i j k)
  have hsum (v : Fin p → F2) : phi v = ∑ i, phi (Pi.single i 1) * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    simp only [map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨D,E,?_,?_,?_⟩
  · ext j k
    have hy : phi (fun i => Y i j k) = 0 := by
      apply hphi
      apply hY
      apply Submodule.subset_span
      refine ⟨finProdFinEquiv (j,k), ?_⟩
      ext i
      change Y i (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2 = Y i j k
      rw [Equiv.symm_apply_apply]
    rw [hX]
    change phi ((fun i => Y i j k) + (fun i => Z i j k) + (fun i => T i j k)) = _
    rw [map_add, map_add, hy, zero_add]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have he : D.col k = ∑ i, phi (Pi.single i 1) • (fun j => Z i j k) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsum _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply V.smul_mem
    apply hZ
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i,k), ?_⟩
    ext j
    change Z (finProdFinEquiv.symm (finProdFinEquiv (i,k))).1 j
      (finProdFinEquiv.symm (finProdFinEquiv (i,k))).2 = Z i j k
    rw [Equiv.symm_apply_apply]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have he : E.row j = ∑ i, phi (Pi.single i 1) • T i j := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsum _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply W.smul_mem
    apply hT
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    ext k
    simp [tensorFlattenUV_apply]

/-- The oriented rank contradiction in Theorem 4.1. The actual functional
annihilates the cover space and selects precisely the first input factor. -/
theorem tensorSliceCover_rankQ_le_of_separating {p q r : ℕ}
    (U : Submodule F2 (Fin p → F2)) (V : Submodule F2 (Fin q → F2))
    (W : Submodule F2 (Fin r → F2)) (a a' : Fin p → F2) (b b' : Fin q → F2)
    (A A' : TensorSpace p q r) (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b')
    (hcover : tensorSliceCover U V W (A+A'))
    (phi : (Fin p → F2) →ₗ[F2] F2) (hphi : ∀ u ∈ U, phi u = 0)
    (ha : phi a = 1) (ha' : phi a' = 0) :
    (tensorFlattenV p q r A).rank ≤ Module.finrank F2 V + Module.finrank F2 W + 2 := by
  obtain ⟨D,E,hcontract,hD,hE⟩ := tensorSliceCover_contractP U V W (A+A') hcover phi hphi
  obtain ⟨B,C,hA⟩ := hA
  obtain ⟨B',C',hA'⟩ := hA'
  let v : Fin r → F2 := fun k => phi (fun i => C i k)
  let v' : Fin r → F2 := fun k => phi (fun i => C' i k)
  have htwo : (2 : F2) = 0 := by
    convert f2_add_self (1 : F2) using 1
    ring
  have hB (j : Fin q) (k : Fin r) :
      B j k = D j k + E j k + b j * v k + b' j * v' k := by
    have hh := congrFun (congrFun hcontract j) k
    have he : (fun i => (A+A') i j k) =
        (B j k • a + b j • (fun i => C i k)) +
        (B' j k • a' + b' j • (fun i => C' i k)) := by
      rw [hA,hA']
      ext i
      change (a i * B j k + b j * C i k) + (a' i * B' j k + b' j * C' i k) =
        (B j k * a i + b j * C i k) + (B' j k * a' i + b' j * C' i k)
      ring
    change phi (fun i => (A+A') i j k) = D j k + E j k at hh
    rw [he, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ha, ha'] at hh
    change (B j k * 1 + b j * v k) + (B' j k * 0 + b' j * v' k) = D j k + E j k at hh
    linear_combination (norm := (ring_nf; simp [htwo])) hh
  let K := Submodule.span F2 (Set.range E.col)
  let J := Submodule.span F2 ({b,b'} : Set (Fin q → F2))
  have hle : tensorQModeSpace A ≤ (V ⊔ K) ⊔ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ik,rfl⟩
    let i := (finProdFinEquiv.symm ik).1
    let k := (finProdFinEquiv.symm ik).2
    have he : (tensorFlattenV p q r A).col ik =
        (a i • D.col k + a i • E.col k) +
        ((a i * v k + C i k) • b + (a i * v' k) • b') := by
      rw [hA]
      ext j
      change a i * B j k + b j * C i k =
        (a i * D j k + a i * E j k) +
        ((a i * v k + C i k) * b j + (a i * v' k) * b' j)
      rw [hB]
      ring
    rw [he]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_left
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left (V.smul_mem _ (hD (Submodule.subset_span ⟨k,rfl⟩)))
      · exact Submodule.mem_sup_right (K.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩))
    · apply Submodule.mem_sup_right
      apply J.add_mem
      · exact J.smul_mem _ (Submodule.subset_span (by simp))
      · exact J.smul_mem _ (Submodule.subset_span (by simp))
  have hK : Module.finrank F2 K ≤ Module.finrank F2 W := by
    rw [show Module.finrank F2 K = E.rank from E.rank_eq_finrank_span_cols.symm,
      Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono hE
  have hJ : Module.finrank F2 J ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := F2) ({b,b'} : Finset (Fin q → F2))
    simp only [Finset.coe_insert, Finset.coe_singleton] at hh
    exact hh.trans Finset.card_le_two
  have hdim := Submodule.finrank_mono hle
  have hsum1 := Submodule.finrank_add_le_finrank_add_finrank V K
  have hsum2 := Submodule.finrank_add_le_finrank_add_finrank (V ⊔ K) J
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank F2 (tensorQModeSpace A) ≤ _
  omega

/-- Theorem 4.1: a factor difference outside the actual P slice cover
forces one of the original two Q ranks to be small. -/
theorem tensorSliceCover_factorDifference_rankQ_min_le {p q r : ℕ}
    (U : Submodule F2 (Fin p → F2)) (V : Submodule F2 (Fin q → F2))
    (W : Submodule F2 (Fin r → F2)) (a a' : Fin p → F2) (b b' : Fin q → F2)
    (A A' : TensorSpace p q r) (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b')
    (hcover : tensorSliceCover U V W (A+A')) (hdiff : a+a' ∉ U) :
    min (tensorFlattenV p q r A).rank (tensorFlattenV p q r A').rank ≤
      Module.finrank F2 V + Module.finrank F2 W + 2 := by
  obtain ⟨phi,hne,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hdiff inferInstance
  have hphi (u) (hu : u ∈ U) : phi u = 0 := by
    have hm : phi u ∈ U.map phi := ⟨u,hu,rfl⟩
    rw [hzero] at hm
    exact hm
  rw [map_add] at hne
  rcases f2_eq_zero_or_one (phi a) with ha | ha
  · have ha' : phi a' = 1 := by
      rcases f2_eq_zero_or_one (phi a') with hh | hh
      · simp [ha,hh] at hne
      · exact hh
    have hc : tensorSliceCover U V W (A'+A) := by rw [add_comm]; exact hcover
    exact (min_le_right _ _).trans
      (tensorSliceCover_rankQ_le_of_separating U V W a' a b' b A' A hA' hA hc phi hphi ha' ha)
  · have ha' : phi a' = 0 := by
      rcases f2_eq_zero_or_one (phi a') with hh | hh
      · exact hh
      · rw [ha,hh,f2_add_self] at hne
        exact False.elim (hne rfl)
    exact (min_le_left _ _).trans
      (tensorSliceCover_rankQ_le_of_separating U V W a a' b b' A A' hA hA' hcover phi hphi ha ha')

/-- The symmetric factor-difference inequality, exchanging the literal P
and Q coordinates while retaining exactly the same R cover. -/
theorem tensorSliceCover_factorDifference_rankP_min_le {p q r : ℕ}
    (U : Submodule F2 (Fin p → F2)) (V : Submodule F2 (Fin q → F2))
    (W : Submodule F2 (Fin r → F2)) (a a' : Fin p → F2) (b b' : Fin q → F2)
    (A A' : TensorSpace p q r) (hA : A ∈ tensorStrip a b) (hA' : A' ∈ tensorStrip a' b')
    (hcover : tensorSliceCover U V W (A+A')) (hdiff : b+b' ∉ V) :
    min (tensorFlattenU p q r A).rank (tensorFlattenU p q r A').rank ≤
      Module.finrank F2 U + Module.finrank F2 W + 2 := by
  let swap (T : TensorSpace p q r) : TensorSpace q p r := fun j i k => T i j k
  have hs (u : Fin p → F2) (v : Fin q → F2) (T : TensorSpace p q r)
      (hT : T ∈ tensorStrip u v) : swap T ∈ tensorStrip v u := by
    obtain ⟨B,C,rfl⟩ := hT
    refine ⟨C,B,?_⟩
    ext j i k
    change u i * B j k + v j * C i k = v j * C i k + u i * B j k
    ring
  have hc : tensorSliceCover V U W (swap A + swap A') := by
    obtain ⟨Y,Z,T,hX,hY,hZ,hT⟩ := hcover
    refine ⟨swap Z,swap Y,swap T,?_,hZ,hY,?_⟩
    · ext j i k
      have hh := congrFun (congrFun (congrFun hX i) j) k
      change A i j k + A' i j k = Z i j k + Y i j k + T i j k
      change A i j k + A' i j k = Y i j k + Z i j k + T i j k at hh
      rw [hh,add_comm (Y i j k) (Z i j k)]
    · apply Submodule.span_le.mpr
      rintro _ ⟨ji,rfl⟩
      apply hT
      apply Submodule.subset_span
      refine ⟨finProdFinEquiv ((finProdFinEquiv.symm ji).2,
        (finProdFinEquiv.symm ji).1),?_⟩
      ext k
      simp [tensorFlattenUV_apply,swap]
  exact tensorSliceCover_factorDifference_rankQ_min_le V U W b b' a a'
    (swap A) (swap A') (hs _ _ _ hA) (hs _ _ _ hA') hc hdiff

end Grassmann.BilinearForms
