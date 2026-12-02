import Grassmann.MZ.PrefixNormalization
import Grassmann.MZ.NormalFormFiber
import Grassmann.MZ.RowConditioning

/-!
# Lemma A.18 of Minzer–Zheng: the restriction bound

The core estimate of Lemma A.18 of Minzer–Zheng (MZ), *Near optimal alphabet-soundness tradeoff
PCPs*: for an MZ `(r, ε)`-pseudorandom family `L` of `(a + b)`-dimensional subspaces and a zoom
restriction with independent source columns and `a + j ≤ r < a + b`, the average of `colIndicator²`
(which equals `colIndicator`, a `{0,1}`-valued function) over the restriction is at most `2ε`
(`independent_source_restriction_bound`).
-/

noncomputable section

namespace Grassmann.MZ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- If `ker X ≤ H`, then `Q ⊔ H` has codimension at most the number `j` of rows of `X`. -/
theorem codim_sup_le_rows {n j : ℕ}
    (X : Matrix (Fin j) (Fin n) K)
    (Q H : Submodule K (Fin n → K))
    (hker : LinearMap.ker X.mulVecLin ≤ H) :
    n - Module.finrank K (Q ⊔ H : Submodule K (Fin n → K)) ≤ j := by
  let W : Submodule K (Fin n → K) := Q ⊔ H
  have hkerW : Module.finrank K X.mulVecLin.ker ≤ Module.finrank K W := by
    apply Submodule.finrank_mono
    exact le_trans hker le_sup_right
  have hdim := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hrank : Module.finrank K X.mulVecLin.range ≤ j := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (Submodule.finrank_le X.mulVecLin.range)
  have hdimW : Module.finrank K W ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (Submodule.finrank_le W)
  have hdimN : Module.finrank K (Fin n → K) = n := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hdim' : Module.finrank K X.mulVecLin.range +
      Module.finrank K X.mulVecLin.ker = n := by
    simpa [Module.finrank_fintype_fun_eq_card] using hdim
  change n - Module.finrank K W ≤ j
  omega

/-- Lemma A.18 for a zoom restriction with linearly independent source columns: if `L` is
`(r, ε)`-pseudorandom, `a + j ≤ r < a + b` and `zoomSet U V X Y` is nonempty, the average of
`colIndicator ^ 2` over `zoomSet U V X Y` is at most `2 * eps`. -/
theorem independent_source_restriction_bound {n a b j r : ℕ} {eps : ℝ}
    (L : Set (Submodule K (Fin n → K)))
    (hL : IsPseudorandomFamily n (a + b) r eps L)
    (hab : r < a + b) (hbudget : a + j ≤ r)
    (U : Matrix (Fin (a + b)) (Fin a) K) (V : Matrix (Fin n) (Fin a) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin (a + b)) K)
    (hU : LinearIndependent K U.col)
    (hne : (EKL.zoomSet U V X Y).Nonempty) :
    EKL.avgOn (EKL.zoomSet U V X Y)
        (fun M => colIndicator (a + b) L M ^ 2) ≤ 2 * eps := by
  classical
  by_cases hV : LinearIndependent K V.col
  · obtain ⟨Z, hnorm, htail⟩ :=
      avgOn_independent_source_eq_tail L U V X Y hU hne
    have hsq (P : EKL.Bil K n (a + b)) : colIndicator (a + b) L P ^ 2 =
        colIndicator (a + b) L P := by
      rcases colIndicator_mem_zero_one (a + b) L P with h | h <;> simp [h]
    rw [hnorm]
    simp_rw [hsq]
    have hjb : j < b := by omega
    let H : Submodule K (Fin n → K) :=
      (LinearMap.range Z.mulVecLin).comap X.mulVecLin
    have hrow := rowConditioning_bound L V X Z hjb htail
    dsimp only at hrow
    letI : Fintype H := Fintype.ofFinite H
    have hfixed := avg_fixedPrefix_colIndicator_le (b := b) V hV H L
    have hQdim : Module.finrank K (LinearMap.range V.mulVecLin) = a := by
      have h := linearIndependent_iff_card_eq_finrank_span.mp hV
      simp only [Fintype.card_fin] at h
      change a = Module.finrank K (Submodule.span K (Set.range V.col)) at h
      rw [← Matrix.range_mulVecLin] at h
      exact h.symm
    let Q : Submodule K (Fin n → K) := LinearMap.range V.mulVecLin
    let W : Submodule K (Fin n → K) := Q ⊔ H
    have hcodim : n - Module.finrank K W ≤ j := by
      apply codim_sup_le_rows X Q H
      intro z hz
      change X.mulVecLin z ∈ LinearMap.range Z.mulVecLin
      refine ⟨0, ?_⟩
      rw [LinearMap.mem_ker.mp hz]
      simp
    have hQW : Q ≤ W := le_sup_left
    have hWdim : Module.finrank K W + (n - Module.finrank K W) = n := by
      have hw : Module.finrank K W ≤ n := by
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
          (Submodule.finrank_le W)
      omega
    have hfamily := hL Q W a (n - Module.finrank K W)
      (by omega) (by simpa [Q] using hQdim) hWdim hQW
    calc
      EKL.avgOn (Finset.univ.filter
          (fun N : Matrix (Fin n) (Fin b) K => X * N = Z))
          (fun N => colIndicator (a + b) L (fixedPrefixConcat V N)) ≤
          2 * EKL.avgOn (Finset.univ : Finset (Fin b → H))
            (fun t : Fin b → H => colIndicator (a + b) L
              (fixedPrefixConcat V (fun x k => (t k : Fin n → K) x))) := hrow
      _ ≤ 2 * zoomMeasure (a + b) Q W L := by
        exact mul_le_mul_of_nonneg_left hfixed (by norm_num)
      _ ≤ 2 * eps := by
        have hzm : zoomMeasure (a + b) Q W L ≤ eps := by
          simpa [Q, W] using hfamily
        linarith
  · unfold EKL.avgOn
    have hnum : (∑ x ∈ EKL.zoomSet U V X Y,
        colIndicator (a + b) L x ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro M hM
      have hMU := (Finset.mem_filter.mp hM).2.1
      have hz := colIndicator_eq_zero_of_dependent_image L M U V hU hV hMU
      simp [hz]
    rw [hnum]
    have hε : 0 ≤ eps := by
      have hbound := hL (⊥ : Submodule K (Fin n → K)) ⊤ 0 0
        (by omega) (by simp) (by simp) (by simp)
      have hnonneg : 0 ≤ zoomMeasure (a + b)
          (⊥ : Submodule K (Fin n → K)) ⊤ L := by
        unfold zoomMeasure EKL.avgOn
        apply div_nonneg
        · apply Finset.sum_nonneg
          intro z hz
          split <;> norm_num
        · exact_mod_cast (Nat.zero_le (Finset.card
            (grInterval (a + b) (⊥ : Submodule K (Fin n → K)) ⊤)))
      linarith
    norm_num
    linarith

end Grassmann.MZ
