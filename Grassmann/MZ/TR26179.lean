import Hardness.FourToOne.AppendixD.TwoSidedBudget
import Grassmann.MZ.Transfer

/-!
# Lemma D.3 of TR26-179

Lemma D.3 of Fei–Minzer–Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC
TR26-179), transfers the two-sided Grassmann density bound of Definition D.1
(`IsPseudorandomFamilyTR`) to the matrix pseudorandomness condition of Definition D.2
(`EKL.IsPseudorandomFun`), over `𝔽₂`, with loss factor `4` (`lemmaD3`). The proof keeps the two
dimension bounds separate: after conditioning on the row constraints, the fixed-prefix Grassmann
interval has `dim Q ≤ q` and `codim W ≤ q`, and flag refinement
(`Hardness.FourToOne.zoomMeasure_le_of_TR`) transfers Definition D.1 to exactly that interval. The
row-conditioning step loses a factor `4` rather than `2` because the number `q` of row constraints
need not be smaller than the number of free columns, which the factor-`2` bound
`rowConditioning_bound` requires; the proof uses `rowConditioning_bound_four`.
-/

noncomputable section

namespace Grassmann.MZ

open EKL
open scoped Classical

/-- Let `𝓛` satisfy TR26-179's two-sided `(q, ε)`-condition, with `r ≤ q ≤ l`, `l + q ≤ n` and
`0 ≤ ε`. For a nonempty restriction `zoomSet U V X Y` whose source columns `U` are linearly
independent, the average of `colIndicator²` over the restriction is at most `4ε`. -/
theorem independent_source_restriction_bound_TR {n l q r : ℕ} {ε : ℝ}
    (𝓛 : Set (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (hTR : IsPseudorandomFamilyTR n l q ε 𝓛)
    (hrq : r ≤ q)
    (hql : q ≤ l)
    (U : Matrix (Fin l) (Fin r) (ZMod 2)) (V : Matrix (Fin n) (Fin r) (ZMod 2))
    (X : Matrix (Fin q) (Fin n) (ZMod 2)) (Y : Matrix (Fin q) (Fin l) (ZMod 2))
    (hU : LinearIndependent (ZMod 2) U.col)
    (hne : (EKL.zoomSet U V X Y).Nonempty)
    (hε : 0 ≤ ε) (hn : l + q ≤ n) :
    EKL.avgOn (EKL.zoomSet U V X Y)
        (fun M => colIndicator l 𝓛 M ^ 2) ≤ 4 * ε := by
  classical
  have hrl : r ≤ l := hrq.trans hql
  obtain ⟨b, hform⟩ := Nat.exists_eq_add_of_le hrl
  subst l
  by_cases hV : LinearIndependent (ZMod 2) V.col
  · obtain ⟨Z, hnorm, htail⟩ :=
      avgOn_independent_source_eq_tail 𝓛 U V X Y hU hne
    have hsq (P : EKL.Bil (ZMod 2) n (r + b)) :
        colIndicator (r + b) 𝓛 P ^ 2 = colIndicator (r + b) 𝓛 P := by
      rcases colIndicator_mem_zero_one (r + b) 𝓛 P with h | h <;> simp [h]
    rw [hnorm]
    simp_rw [hsq]
    have hrow := rowConditioning_bound_four 𝓛 V X Z htail
    dsimp only at hrow
    let H : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      (LinearMap.range Z.mulVecLin).comap X.mulVecLin
    let : Fintype H := Fintype.ofFinite H
    have hfixed := avg_fixedPrefix_colIndicator_le (b := b) V hV H 𝓛
    have hQdim : Module.finrank (ZMod 2) (LinearMap.range V.mulVecLin) = r := by
      have h := linearIndependent_iff_card_eq_finrank_span.mp hV
      simp only [Fintype.card_fin] at h
      change r = Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range V.col)) at h
      rw [← Matrix.range_mulVecLin] at h
      exact h.symm
    let Q : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range V.mulVecLin
    let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Q ⊔ H
    have hcodim : n - Module.finrank (ZMod 2) W ≤ q := by
      apply codim_sup_le_rows X Q H
      intro z hz
      change X.mulVecLin z ∈ LinearMap.range Z.mulVecLin
      refine ⟨0, ?_⟩
      rw [LinearMap.mem_ker.mp hz]
      simp
    have hwindow := Hardness.FourToOne.zoomMeasure_le_of_TR hε (by omega) hn 𝓛 hTR Q W
      (by rw [hQdim]; exact hrq) hcodim
    calc
      EKL.avgOn (Finset.univ.filter
          (fun N : Matrix (Fin n) (Fin b) (ZMod 2) => X * N = Z))
          (fun N => colIndicator (r + b) 𝓛 (fixedPrefixConcat V N)) ≤
          4 * EKL.avgOn (Finset.univ : Finset (Fin b → H))
            (fun t : Fin b → H => colIndicator (r + b) 𝓛
              (fixedPrefixConcat V
                (fun x k => (t k : Fin n → ZMod 2) x))) := hrow
      _ ≤ 4 * zoomMeasure (r + b) Q W 𝓛 := by
        exact mul_le_mul_of_nonneg_left hfixed (by norm_num)
      _ ≤ 4 * ε := by nlinarith [hwindow]
  · have hnum :
      (∑ M ∈ EKL.zoomSet U V X Y, colIndicator (r + b) 𝓛 M ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro M hM
      have hMU := (Finset.mem_filter.mp hM).2.1
      have hz := colIndicator_eq_zero_of_dependent_image 𝓛 M U V hU hV hMU
      simp [hz]
    unfold EKL.avgOn
    rw [hnum]
    simp only [zero_div]
    nlinarith

/-- If `q + 1 ≤ l` and `l + q ≤ n`, TR26-179's two-sided `(q, ε)`-condition forces `0 ≤ ε`: it
applies to a pair of coordinate subspaces `Q ≤ W` with `dim Q = codim W = q`, on which the
density is nonnegative. -/
theorem epsilon_nonneg_of_TR {n l q : ℕ} {ε : ℝ}
    (hq : q + 1 ≤ l) (hn : l + q ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (hTR : IsPseudorandomFamilyTR n l q ε 𝓛) : 0 ≤ ε := by
  classical
  have hqnm : q ≤ n - q := by omega
  let e := Pi.basisFun (ZMod 2) (Fin n)
  have hnq : n - q ≤ n := by omega
  let wvec : Fin (n - q) → (Fin n → ZMod 2) := fun i => e (Fin.castLE hnq i)
  let qvec : Fin q → (Fin n → ZMod 2) := fun i => wvec (Fin.castLE hqnm i)
  have hw : LinearIndependent (ZMod 2) wvec := by
    exact e.linearIndependent.comp _ (Fin.castLE_injective hnq)
  have hqvec : LinearIndependent (ZMod 2) qvec := by
    exact hw.comp _ (Fin.castLE_injective hqnm)
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range wvec)
  let Q : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range qvec)
  have hQdim : Module.finrank (ZMod 2) Q = q := by
    dsimp only [Q]
    rw [finrank_span_eq_card hqvec, Fintype.card_fin]
  have hWdim : Module.finrank (ZMod 2) W = n - q := by
    dsimp only [W]
    rw [finrank_span_eq_card hw, Fintype.card_fin]
  have hrange : Set.range qvec ⊆ Set.range wvec := by
    rintro x ⟨i, rfl⟩
    exact ⟨Fin.castLE hqnm i, rfl⟩
  have hQW : Q ≤ W := Submodule.span_mono hrange
  have hbound := hTR Q W hQdim (by rw [hWdim]; omega) hQW
  have hnonneg : 0 ≤ zoomMeasure l Q W 𝓛 := by
    unfold zoomMeasure EKL.avgOn
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro L hL
      split <;> norm_num
    · exact_mod_cast (Nat.zero_le (Finset.card (grInterval l Q W)))
  linarith

/-- **TR26-179, Lemma D.3.** Over `𝔽₂`, with `q + 1 ≤ l` and `l + q ≤ n`, a two-sided
`(q, ε)`-pseudorandom family of `l`-dimensional subspaces induces a `(q, 4ε)`-pseudorandom
function `colIndicator l 𝓛` in the sense of Definition D.2. -/
theorem lemmaD3 {n l q : ℕ} {ε : ℝ} (hq : q + 1 ≤ l) (hn : l + q ≤ n)
    (𝓛 : Set (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (h𝓛 : ∀ L ∈ 𝓛, Module.finrank (ZMod 2) L = l)
    (hTR : IsPseudorandomFamilyTR n l q ε 𝓛) :
    EKL.IsPseudorandomFun q (4 * ε) (colIndicator l 𝓛) := by
  classical
  have hε := epsilon_nonneg_of_TR hq hn 𝓛 hTR
  intro U V X Y hne
  obtain ⟨M₀, hM₀⟩ := hne
  have hsource := (Finset.mem_filter.mp hM₀).2.1
  obtain ⟨r, B, hrq, hB, _, hzoom⟩ :=
    exists_independent_source_replacement U V X Y M₀ hsource
  have hne' : (EKL.zoomSet B (M₀ * B) X Y).Nonempty := by
    rw [← hzoom]
    exact ⟨M₀, hM₀⟩
  rw [hzoom]
  have hsq (M : EKL.Bil (ZMod 2) n l) :
      colIndicator l 𝓛 M ^ 2 = colIndicator l 𝓛 M := by
    rcases colIndicator_mem_zero_one l 𝓛 M with h | h <;> simp [h]
  have havg : EKL.avgOn (EKL.zoomSet B (M₀ * B) X Y)
      (fun M => colIndicator l 𝓛 M) =
      EKL.avgOn (EKL.zoomSet B (M₀ * B) X Y)
        (fun M => colIndicator l 𝓛 M ^ 2) := by
    unfold EKL.avgOn
    congr 1
    apply Finset.sum_congr rfl
    intro M hM
    exact (hsq M).symm
  rw [havg]
  exact independent_source_restriction_bound_TR 𝓛 hTR hrq (by omega)
    B (M₀ * B) X Y hB hne' hε hn

end Grassmann.MZ

end
