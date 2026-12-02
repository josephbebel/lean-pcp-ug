import Grassmann.MZ.RestrictionReduction

/-!
# Lemma A.17 of Minzer–Zheng: coordinate normalization of the source injection

When the source injection of a zoom restriction is the standard embedding of the first `a`
coordinates, the zoom average of `colIndicator` reduces to an average over the remaining `b` tail
columns (`avgOn_zoomSet_eq_of_prefix_coordinate`). This is the coordinate normalization step in
Lemma A.17 of Minzer–Zheng, *Near optimal alphabet-soundness tradeoff PCPs*. A change of basis
reduces any restriction with linearly independent source columns to this case
(`avgOn_independent_source_eq_tail`).
-/

noncomputable section

namespace Grassmann.MZ

open EKL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The standard injection of `K^a` into the first `a` coordinates of `K^(a + b)`. -/
def standardPrefixInjection (a b : ℕ) : Matrix (Fin (a + b)) (Fin a) K :=
  fun k i => if k = Fin.castAdd b i then 1 else 0

/-- When the source injection is the standard embedding of the first `a` coordinates and the
target has the form `Y = [X * V | Z]`, the zoom average of `colIndicator` equals its average
over the tail matrices `N` with `X * N = Z`, evaluated at `[V | N]`. -/
theorem avgOn_zoomSet_eq_of_prefix_coordinate {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (V : Matrix (Fin n) (Fin a) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin (a + b)) K)
    (Z : Matrix (Fin j) (Fin b) K)
    (htail : Y = fixedPrefixConcat (X * V) Z) :
    EKL.avgOn (EKL.zoomSet (standardPrefixInjection (K := K) a b) V X Y)
        (fun M => colIndicator (a + b) 𝓛 M) =
      EKL.avgOn (Finset.univ.filter
        (fun N : Matrix (Fin n) (Fin b) K => X * N = Z))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat V N)) := by
  classical
  let U := standardPrefixInjection (K := K) a b
  let tail : Matrix (Fin n) (Fin (a + b)) K → Matrix (Fin n) (Fin b) K :=
    fun M x k => M x (Fin.natAdd a k)
  have hprod (M : Matrix (Fin n) (Fin (a+b)) K) (x : Fin n) (i : Fin a) :
      (M * U) x i = M x (Fin.castAdd b i) := by
    simp [Matrix.mul_apply, U, standardPrefixInjection]
  have hcoord (M : Matrix (Fin n) (Fin (a+b)) K) :
      M * U = V ↔ M = fixedPrefixConcat V (tail M) := by
    constructor
    · intro h
      ext x k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [fixedPrefixConcat_left, ← hprod M x i, h]
      · exact (fixedPrefixConcat_right V (tail M) x i).symm
    · intro h
      ext x i
      rw [hprod]
      conv_lhs => rw [h]
      exact fixedPrefixConcat_left V (tail M) x i
  have hmul (N : Matrix (Fin n) (Fin b) K) :
      X * fixedPrefixConcat V N = fixedPrefixConcat (X*V) (X*N) := by
    ext x k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Matrix.mul_apply, fixedPrefixConcat_left]
    · simp only [Matrix.mul_apply, fixedPrefixConcat_right]
  let e : {M : Matrix (Fin n) (Fin (a+b)) K // M ∈ EKL.zoomSet U V X Y} ≃
      {N : Matrix (Fin n) (Fin b) K // X*N=Z} := by
    refine Equiv.mk (fun M => ⟨tail M.1, ?_⟩)
      (fun N => ⟨fixedPrefixConcat V N.1, ?_⟩) ?_ ?_
    · have hm := (Finset.mem_filter.mp M.2).2
      have heq : fixedPrefixConcat (X*V) (X*tail M.1) =
          fixedPrefixConcat (X*V) Z := by
        rw [← hmul, ← (hcoord M.1).mp hm.1, hm.2, htail]
      ext x k
      have hk := congrArg (fun Q => Q x (Fin.natAdd a k)) heq
      simpa only [fixedPrefixConcat_right] using hk
    · simp only [EKL.zoomSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · apply (hcoord _).mpr
        congr 1
        ext x k
        exact (fixedPrefixConcat_right V N.1 x k).symm
      · rw [hmul, N.2, ← htail]
    · intro M
      apply Subtype.ext
      exact ((hcoord M.1).mp (Finset.mem_filter.mp M.2).2.1).symm
    · intro N
      apply Subtype.ext
      ext x k
      exact fixedPrefixConcat_right V N.1 x k
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_subtype] at hc
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hc
  have hs := Fintype.sum_equiv e
    (fun M => colIndicator (a+b) 𝓛 M.1)
    (fun N => colIndicator (a+b) 𝓛 (fixedPrefixConcat V N.1)) (by
      intro M
      change colIndicator (a+b) 𝓛 M.1 =
        colIndicator (a+b) 𝓛 (fixedPrefixConcat V (tail M.1))
      rw [← (hcoord M.1).mp (Finset.mem_filter.mp M.2).2.1])
  rw [← Finset.sum_subtype (EKL.zoomSet U V X Y) (fun _ => Iff.rfl)] at hs
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun N : Matrix (Fin n) (Fin b) K => X*N=Z))
    (fun _ => by simp) (fun N => colIndicator (a+b) 𝓛 (fixedPrefixConcat V N))] at hs
  unfold EKL.avgOn
  change _ / ((EKL.zoomSet U V X Y).card : ℝ) = _
  rw [hs, hc]

/-- For a nonempty zoom restriction with linearly independent source columns `U`, there is a
tail target `Z` such that the average of `colIndicator²` over `zoomSet U V X Y` equals its
average over the nonempty fiber `{N : X * N = Z}`, evaluated at `[V | N]`. -/
theorem avgOn_independent_source_eq_tail {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (U : Matrix (Fin (a + b)) (Fin a) K) (V : Matrix (Fin n) (Fin a) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin (a + b)) K)
    (hU : LinearIndependent K U.col)
    (hne : (EKL.zoomSet U V X Y).Nonempty) :
    ∃ Z : Matrix (Fin j) (Fin b) K,
      EKL.avgOn (EKL.zoomSet U V X Y)
          (fun M => colIndicator (a + b) 𝓛 M ^ 2) =
        EKL.avgOn (Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Z))
          (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat V N) ^ 2) ∧
      (Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Z)).Nonempty := by
  classical
  obtain ⟨A, hA, hAU⟩ := source_matrix_normalizer U (by omega) hU
  have hAUeq : A * U = standardPrefixInjection (K := K) a b := by
    ext x i
    have hi := congrFun (hAU i) x
    have he : Fin.castLE (show a ≤ a+b by omega) i = Fin.castAdd b i := Fin.ext rfl
    simpa only [Matrix.col_apply, Pi.single_apply, he, standardPrefixInjection] using hi
  let Y' := Y * A⁻¹
  obtain ⟨M, hM⟩ := hne
  have hM' : M * A⁻¹ ∈ EKL.zoomSet (A * U) V X Y' :=
    (mem_zoomSet_source_basisChange_iff U V X Y A hA M).mpr hM
  let N₀ : Matrix (Fin n) (Fin b) K := fun x k => (M * A⁻¹) x (Fin.natAdd a k)
  let Z : Matrix (Fin j) (Fin b) K := X * N₀
  have hprefix := (Finset.mem_filter.mp hM').2.1
  rw [hAUeq] at hprefix
  have hp (x : Fin n) (i : Fin a) : (M*A⁻¹) x (Fin.castAdd b i) = V x i := by
    have hx := congrArg (fun P => P x i) hprefix
    simpa [Matrix.mul_apply, standardPrefixInjection] using hx
  have hPform : M*A⁻¹ = fixedPrefixConcat V N₀ := by
    ext x k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [fixedPrefixConcat_left]
      exact hp x i
    · exact (fixedPrefixConcat_right V N₀ x i).symm
  have hY' : Y' = fixedPrefixConcat (X*V) Z := by
    rw [← (Finset.mem_filter.mp hM').2.2, hPform]
    ext x k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Matrix.mul_apply, fixedPrefixConcat_left]
    · simp only [Z, Matrix.mul_apply, fixedPrefixConcat_right]
  refine ⟨Z, ?_, ⟨N₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl⟩⟩
  have hsq (P : Bil K n (a+b)) : colIndicator (a+b) 𝓛 P ^ 2 = colIndicator (a+b) 𝓛 P := by
    rcases colIndicator_mem_zero_one (a+b) 𝓛 P with h | h <;> simp [h]
  have hsource := avgOn_colIndicator_source_basisChange 𝓛 U V X Y A hA
  rw [hAUeq] at hsource
  simp_rw [hsq] at hsource ⊢
  rw [← hsource]
  exact avgOn_zoomSet_eq_of_prefix_coordinate 𝓛 V X Y' Z hY'

end Grassmann.MZ


