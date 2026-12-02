import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Harmonic.Extension.Filtration
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality

/-!
# Spectrum of the disjointness kernels `D_j(A,B) = C(k - |A ∩ B|, j)` on the slice

`D_j(A,B)` counts the `j`-subsets of `A` disjoint from `B`.  We prove that `D_j` acts on the
degree-`e` component (`degreeProj e`) as the scalar

  `disjEigen n k j e = (-1)^e · [e ≤ j] · C(k-e, j-e) · C(n-e-j, k-e)`

(`op_disjKernel_eq_sum`).  Method:

* `D_j` applied to the indicator monomial `1[Y ⊆ ·]` (`|Y| = e`) is explicitly
  `C(n-j-e, k-e) · ∑_{Z ⊆ Y} (-1)^{|Z|} [|Z| ≤ j] C(k-|Z|, j-|Z|) · 1[Z ⊆ ·]`
  (`op_disjKernel_indicatorMonomial`), so modulo the span of indicator monomials of degree `< e`,
  `D_j` acts on `polyFilt e` as the scalar `disjEigen n k j e`;
* `Edeg e ⊆ polyFilt e`, `D_j` is `S_n`-equivariant hence acts on `Edeg e` by some scalar
  (`exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant`), and `Edeg e ∩ polyFilt (e-1) = 0`;
  so the two scalars agree.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications

namespace WilsonDisj
open Slice

open scoped BigOperators
open Slice.Fourier SliceKernel

noncomputable section

/-- The disjointness kernel `x ↦ C(k - x, j)`. -/
def disjKernel (k j : ℕ) : ℕ → ℝ := fun x => (Nat.choose (k - x) j : ℝ)

/-- Coefficient of `1[Z ⊆ ·]` (with `|Z| = z`) in `D_j 1[Y ⊆ ·]`, up to the global factor. -/
def disjCoeff (k j z : ℕ) : ℝ :=
  (-1 : ℝ) ^ z * (if z ≤ j then (Nat.choose (k - z) (j - z) : ℝ) else 0)

/-- Eigenvalue of `D_j` on the degree-`e` component. -/
def disjEigen (n k j e : ℕ) : ℝ :=
  (Nat.choose (n - j - e) (k - e) : ℝ) * disjCoeff k j e

/-! ### Counting -/

/-- Number of `k`-sets containing `Y` and avoiding `X` (`X`, `Y` disjoint). -/
lemma card_filter_superset_disjoint {n k : ℕ} (X Y : Finset (Fin n)) (hXY : Disjoint X Y)
    (hY : Y.card ≤ k) :
    ((univ : Finset (Slice n k)).filter (fun B => Y ⊆ B.1 ∧ Disjoint X B.1)).card =
      Nat.choose (n - X.card - Y.card) (k - Y.card) := by
  classical
  have hmap : ((univ : Finset (Slice n k)).filter (fun B => Y ⊆ B.1 ∧ Disjoint X B.1)).map
      (Function.Embedding.subtype _) =
      ((univ \ X).powersetCard k).filter (Y ⊆ ·) := by
    ext B
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      mem_powersetCard, subset_sdiff, subset_univ]
    constructor
    · rintro ⟨B', ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h2.symm, B'.2⟩, h1⟩
    · rintro ⟨⟨h2, hc⟩, h1⟩
      exact ⟨⟨B, hc⟩, ⟨h1, h2.symm⟩, rfl⟩
  rw [← card_map, hmap, card_filter_powersetCard_subset _ _ _ ?_ hY]
  · congr 1
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  · intro y hy
    simp only [mem_sdiff, mem_univ, true_and]
    exact fun hx => (disjoint_left.mp hXY hx) hy

/-- `C(k - |A ∩ B|, j)` counts `j`-subsets of `A` disjoint from `B`. -/
lemma choose_card_sdiff_eq {n k : ℕ} (j : ℕ) (A B : Slice n k) :
    Nat.choose (k - (A.1 ∩ B.1).card) j =
      ((A.1.powersetCard j).filter (fun X => Disjoint X B.1)).card := by
  classical
  have h1 : (A.1.powersetCard j).filter (fun X => Disjoint X B.1) = (A.1 \ B.1).powersetCard j := by
    ext X
    simp [mem_powersetCard, subset_sdiff, and_comm, and_left_comm]
  rw [h1, card_powersetCard]
  congr 1
  have := card_sdiff_add_card_inter A.1 B.1
  rw [A.2] at this
  omega

/-- Inclusion–exclusion count of `j`-subsets of `A` disjoint from `Y`. -/
lemma card_filter_disjoint_eq_sum {n k : ℕ} (j : ℕ) (A : Slice n k) (Y : Finset (Fin n)) :
    (((A.1.powersetCard j).filter (fun X => Disjoint X Y)).card : ℝ) =
      ∑ Z ∈ (A.1 ∩ Y).powerset, disjCoeff k j Z.card := by
  classical
  have hind : ∀ X : Finset (Fin n), (if Disjoint X Y then (1 : ℝ) else 0) =
      ∑ Z ∈ (X ∩ Y).powerset, (-1 : ℝ) ^ Z.card := by
    intro X
    have h := Finset.sum_powerset_neg_one_pow_card (x := X ∩ Y)
    have h' : ((∑ m ∈ (X ∩ Y).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
        ((if X ∩ Y = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    rw [h']
    by_cases hd : Disjoint X Y
    · simp [hd, disjoint_iff_inter_eq_empty.mp hd]
    · have hne : ¬ X ∩ Y = ∅ := fun h => hd (disjoint_iff_inter_eq_empty.mpr h)
      simp [hd, hne]
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hind]
  rw [Finset.sum_comm' (t' := (A.1 ∩ Y).powerset)
    (s' := fun Z => (A.1.powersetCard j).filter (fun X => Z ⊆ X))]
  · refine sum_congr rfl fun Z hZ => ?_
    rw [sum_const, nsmul_eq_mul, disjCoeff]
    have hZA : Z ⊆ A.1 := (mem_powerset.mp hZ).trans inter_subset_left
    split_ifs with hZj
    · rw [card_filter_powersetCard_subset _ _ _ hZA hZj, A.2]
      ring
    · have : (A.1.powersetCard j).filter (fun X => Z ⊆ X) = ∅ := by
        refine filter_eq_empty_iff.mpr fun X hX hZX => hZj ?_
        rw [← (mem_powersetCard.mp hX).2]
        exact card_le_card hZX
      rw [this]
      simp
  · intro X Z
    simp only [mem_powerset, mem_filter, mem_powersetCard, subset_inter_iff]
    constructor
    · rintro ⟨⟨hXA, hX⟩, hZX, hZY⟩
      exact ⟨⟨⟨hXA, hX⟩, hZX⟩, hZX.trans hXA, hZY⟩
    · rintro ⟨⟨⟨hXA, hX⟩, hZX⟩, -, hZY⟩
      exact ⟨⟨hXA, hX⟩, hZX, hZY⟩

/-- **`D_j` on an indicator monomial**: for `|Y| ≤ k`,
`D_j 1[Y ⊆ ·] = C(n-j-|Y|, k-|Y|) · ∑_{Z ⊆ Y} disjCoeff k j |Z| · 1[Z ⊆ ·]`. -/
lemma op_disjKernel_indicatorMonomial {n k : ℕ} (j : ℕ) (Y : Finset (Fin n))
    (hY : Y.card ≤ k) (A : Slice n k) :
    op (n := n) (r := k) (disjKernel k j) (indicatorMonomial Y) A =
      (Nat.choose (n - j - Y.card) (k - Y.card) : ℝ) *
        ∑ Z ∈ Y.powerset, disjCoeff k j Z.card * indicatorMonomial (k := k) Z A := by
  classical
  rw [op_apply]
  -- double count the pairs `(X, B)` with `X ⊆ A`, `|X| = j`, `Y ⊆ B`, `X ∩ B = ∅`
  have hstep : ∑ B : Slice n k, disjKernel k j (A.1 ∩ B.1).card * indicatorMonomial Y B =
      ∑ X ∈ A.1.powersetCard j,
        (((univ : Finset (Slice n k)).filter (fun B => Y ⊆ B.1 ∧ Disjoint X B.1)).card : ℝ) := by
    simp_rw [disjKernel, choose_card_sdiff_eq, card_filter, Nat.cast_sum, sum_mul,
      indicatorMonomial]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun X _ => sum_congr rfl fun B _ => ?_
    by_cases h1 : Y ⊆ B.1 <;> by_cases h2 : Disjoint X B.1 <;> simp [h1, h2]
  rw [hstep]
  have hstep2 : ∀ X ∈ A.1.powersetCard j,
      (((univ : Finset (Slice n k)).filter (fun B => Y ⊆ B.1 ∧ Disjoint X B.1)).card : ℝ) =
        (Nat.choose (n - j - Y.card) (k - Y.card) : ℝ) * (if Disjoint X Y then 1 else 0) := by
    intro X hX
    have hXc : X.card = j := (mem_powersetCard.mp hX).2
    split_ifs with hXY
    · rw [card_filter_superset_disjoint X Y hXY hY, hXc, mul_one]
    · have : (univ : Finset (Slice n k)).filter (fun B => Y ⊆ B.1 ∧ Disjoint X B.1) = ∅ := by
        refine filter_eq_empty_iff.mpr fun B _ hB => hXY ?_
        exact disjoint_of_subset_right hB.1 hB.2
      rw [this]
      simp
  rw [sum_congr rfl hstep2, ← mul_sum]
  congr 1
  rw [← sum_filter, sum_const, nsmul_one, card_filter_disjoint_eq_sum]
  have hpow : (A.1 ∩ Y).powerset = Y.powerset.filter (fun Z => Z ⊆ A.1) := by
    ext Z
    rw [mem_powerset, mem_filter, mem_powerset, subset_inter_iff, and_comm]
  rw [hpow, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  simp [indicatorMonomial]

/-! ### Scalar action modulo lower degree -/

/-- Span of the indicator monomials of degree `< e`. -/
def lowerSpan (n k e : ℕ) : Submodule ℝ (Slice n k → ℝ) :=
  Submodule.span ℝ {g | ∃ Z : Finset (Fin n), Z.card < e ∧ g = indicatorMonomial (k := k) Z}

lemma indicatorMonomial_mem_lowerSpan {n k e : ℕ} {Z : Finset (Fin n)} (h : Z.card < e) :
    indicatorMonomial (k := k) Z ∈ lowerSpan n k e :=
  Submodule.subset_span ⟨Z, h, rfl⟩

lemma lowerSpan_zero (n k : ℕ) : lowerSpan n k 0 = ⊥ := by
  unfold lowerSpan
  rw [Submodule.span_eq_bot]
  rintro _ ⟨Z, hZ, -⟩
  exact absurd hZ (Nat.not_lt_zero _)

lemma lowerSpan_le_polyFilt (n k e : ℕ) (he : 1 ≤ e) :
    lowerSpan n k e ≤ polyFilt n k (e - 1) := by
  classical
  unfold lowerSpan
  rw [Submodule.span_le]
  rintro _ ⟨Z, hZ, rfl⟩
  exact polyFilt_le_of_le n k (by omega : Z.card ≤ e - 1)
    (indicatorMonomial_mem_polyFilt (n := n) (m := k) Z)

lemma op_disjKernel_indicatorMonomial_eq {n k : ℕ} (j : ℕ) (Y : Finset (Fin n))
    (hY : Y.card ≤ k) :
    op (n := n) (r := k) (disjKernel k j) (indicatorMonomial Y) =
      (Nat.choose (n - j - Y.card) (k - Y.card) : ℝ) •
        ∑ Z ∈ Y.powerset, disjCoeff k j Z.card • indicatorMonomial (k := k) Z := by
  funext A
  rw [op_disjKernel_indicatorMonomial j Y hY A]
  simp [Finset.sum_apply]

lemma sum_powerset_mem_lowerSpan {n k e : ℕ} (c : Finset (Fin n) → ℝ)
    (s : Finset (Finset (Fin n))) (hs : ∀ Z ∈ s, Z.card < e) :
    ∑ Z ∈ s, c Z • indicatorMonomial (k := k) Z ∈ lowerSpan n k e :=
  Submodule.sum_mem _ fun Z hZ => Submodule.smul_mem _ _ (indicatorMonomial_mem_lowerSpan (hs Z hZ))

lemma op_disjKernel_indicatorMonomial_sub_mem {n k e : ℕ} (j : ℕ) (Y : Finset (Fin n))
    (hY : Y.card ≤ e) (he : e ≤ k) :
    op (n := n) (r := k) (disjKernel k j) (indicatorMonomial Y) -
        disjEigen n k j e • indicatorMonomial (k := k) Y ∈ lowerSpan n k e := by
  classical
  rw [op_disjKernel_indicatorMonomial_eq j Y (hY.trans he)]
  rcases lt_or_eq_of_le hY with hlt | heq
  · refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _
      (indicatorMonomial_mem_lowerSpan hlt))
    exact sum_powerset_mem_lowerSpan _ _ fun Z hZ =>
      lt_of_le_of_lt (card_le_card (mem_powerset.mp hZ)) hlt
  · subst heq
    rw [← add_sum_erase _ _ (mem_powerset_self Y), smul_add, disjEigen, mul_smul,
      add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (sum_powerset_mem_lowerSpan _ _ fun Z hZ => ?_)
    have hZ' := mem_erase.mp hZ
    exact card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hZ'.2) hZ'.1)

lemma op_disjKernel_sub_mem_of_mem_polyFilt {n k e : ℕ} (j : ℕ) (he : e ≤ k)
    (g : Slice n k → ℝ) (hg : g ∈ polyFilt n k e) :
    op (n := n) (r := k) (disjKernel k j) g - disjEigen n k j e • g ∈ lowerSpan n k e := by
  classical
  rw [polyFilt_eq_indicatorSpanLe] at hg
  let T : (Slice n k → ℝ) →ₗ[ℝ] (Slice n k → ℝ) :=
    op (n := n) (r := k) (disjKernel k j) - disjEigen n k j e • LinearMap.id
  have : indicatorSpanLe n k e ≤ (lowerSpan n k e).comap T := by
    unfold indicatorSpanLe
    rw [Submodule.span_le]
    rintro _ ⟨Y, hY, rfl⟩
    exact op_disjKernel_indicatorMonomial_sub_mem j Y hY he
  exact this hg

/-! ### The eigenvalue -/

/-- `D_j` acts on `Edeg e` as the scalar `disjEigen n k j e`. -/
lemma op_disjKernel_apply_of_mem_Edeg {n k e : ℕ} (j : ℕ) (hk : 0 < k) (hkn : k < n)
    (he : e ≤ maxDeg n k) (f : Slice n k → ℝ) (hf : f ∈ Edeg n k e) :
    op (n := n) (r := k) (disjKernel k j) f = disjEigen n k j e • f := by
  have hek : e ≤ k := he.trans (Nat.min_le_left _ _)
  obtain ⟨c, hc⟩ := SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant hk hkn
    (op (n := n) (r := k) (disjKernel k j)) (SnCommutant.snEquivariant_op (disjKernel k j))
  have h1 : op (n := n) (r := k) (disjKernel k j) f = c ⟨e, Nat.lt_succ_of_le he⟩ • f := by
    rw [hc, LinearMap.sum_apply, Finset.sum_eq_single ⟨e, Nat.lt_succ_of_le he⟩]
    · rw [LinearMap.smul_apply,
        SnCommutant.degreeProjOp_apply_of_mem_Edeg hk hkn e e he he f hf]
      simp
    · intro s _ hs
      have hs' : s.1 ≠ e := fun h => hs (Fin.ext h)
      rw [LinearMap.smul_apply, SnCommutant.degreeProjOp_apply_of_mem_Edeg hk hkn s.1 e
        (Nat.le_of_lt_succ s.2) he f hf]
      simp [hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfP : f ∈ polyFilt n k e := by
    have hL : f ∈ polyLayer n k e := by
      rw [← Edeg_eq_polyLayer n k e hk hkn he]; exact hf
    exact polyLayer_le_polyFilt n k e hL
  have hu := op_disjKernel_sub_mem_of_mem_polyFilt j hek f hfP
  have huE : op (n := n) (r := k) (disjKernel k j) f - disjEigen n k j e • f ∈ Edeg n k e := by
    rw [h1, ← sub_smul]
    exact Submodule.smul_mem _ _ hf
  have hu0 : op (n := n) (r := k) (disjKernel k j) f - disjEigen n k j e • f = 0 := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · subst he0
      rw [lowerSpan_zero] at hu
      exact (Submodule.mem_bot ℝ).mp hu
    · have hP := (degreeProj_as_projection hk hkn he f).2 _ huE
      rw [← hP]
      exact degreeProj_eq_zero_of_mem_polyFilt_of_gt (d := e - 1) hk hkn _
        (lowerSpan_le_polyFilt n k e he0 hu) (by omega)
  exact sub_eq_zero.mp hu0

/-- **Spectral decomposition of `D_j`**: for `0 < k` and `2k ≤ n`,
`D_j f = ∑_{e ≤ k} disjEigen n k j e · f^{=e}`. -/
theorem op_disjKernel_eq_sum {n k : ℕ} (j : ℕ) (hk : 0 < k) (hkn : 2 * k ≤ n)
    (f : Slice n k → ℝ) :
    op (n := n) (r := k) (disjKernel k j) f =
      fun S => ∑ e ∈ Finset.range (k + 1), disjEigen n k j e * degreeProj e f S := by
  have hkn' : k < n := by omega
  have hmax : maxDeg n k = k := by
    unfold maxDeg; exact Nat.min_eq_left (by omega)
  have : Nonempty (Slice n k) := ⟨⟨_root_.Slice.baseSet n k, _root_.Slice.Fourier.baseSet_card n k hk hkn'⟩⟩
  have hf : f = ∑ e ∈ Finset.range (k + 1), degreeProj e f := by
    have h := degreeProj_sum_eq (n := n) (r := k) hk hkn' f
    rw [hmax] at h
    conv_lhs => rw [← h]
    funext S
    rw [Finset.sum_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  funext S
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : e ≤ maxDeg n k := by rw [hmax]; exact Nat.le_of_lt_succ (Finset.mem_range.mp he)
  rw [op_disjKernel_apply_of_mem_Edeg j hk hkn' he' _ (degreeProj_mem_Edeg hk hkn' e he' f)]
  rfl

end

end WilsonDisj

end Applications

end

end Invariance.FKMW
