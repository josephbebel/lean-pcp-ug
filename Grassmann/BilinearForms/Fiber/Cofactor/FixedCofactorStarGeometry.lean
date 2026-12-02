import Grassmann.BilinearForms.Fiber.Family.NoncommonFactorSupport
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAnchor

/-! Part I, Lemma 2.1: literal fixed-cofactor star intersections. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical

/-- The complete frequency space `P tensor span(B)` for a fixed QR cofactor. -/
def fixedCofactorSpace {p q r : ℕ} (B : MatrixSpace q r) :
    Submodule F2 (TensorSpace p q r) where
  carrier := {X | ∃ a, X = tensorOfU a B}
  zero_mem' := ⟨0, by ext i j k; simp [tensorOfU]⟩
  add_mem' := by
    rintro X Y ⟨a, rfl⟩ ⟨a', rfl⟩
    refine ⟨a + a', ?_⟩
    ext i j k
    simp [tensorOfU, add_mul]
  smul_mem' := by
    rintro c X ⟨a, rfl⟩
    refine ⟨c • a, ?_⟩
    ext i j k
    simp [tensorOfU, mul_assoc]

/-- A nonzero fixed cofactor of rank greater than two cannot lie in two columns. -/
theorem fixedCofactorSpace_inf_two_columns {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b b' : Fin q → F2) :
    fixedCofactorSpace (p := p) B ⊓
      (tensorStrip (r := r) 0 b ⊔ tensorStrip 0 b') = ⊥ := by
  apply le_antisymm _ bot_le
  intro X hX
  obtain ⟨a, rfl⟩ := hX.1
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hX.2
  obtain ⟨C, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hY
  obtain ⟨C', rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
  by_cases ha : a = 0
  · rw [ha]
    change tensorOfU (0 : Fin p → F2) B = 0
    ext i j k
    simp [tensorOfU]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      apply ha
      funext i
      exact not_ne_iff.mp (not_exists.mp h i)
    have hai : a i = 1 := (f2_eq_zero_or_one (a i)).resolve_left hi
    have hrow (k : Fin r) : B.transpose k = C i k • b + C' i k • b' := by
      funext j
      have he := congrFun (congrFun (congrFun hYZ i) j) k
      change b j * C i k + b' j * C' i k = a i * B j k at he
      change B j k = C i k * b j + C' i k * b' j
      rw [hai, one_mul] at he
      rw [← he]
      ring
    have hr := matrix_rank_le_two_of_row_expansion B.transpose b b' (C i) (C' i) hrow
    rw [Matrix.rank_transpose] at hr
    omega

/-- The one-column intersection is zero as well, without a nonzero-column premise. -/
theorem fixedCofactorSpace_inf_column {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank) (b : Fin q → F2) :
    fixedCofactorSpace (p := p) B ⊓ tensorStrip (r := r) 0 b = ⊥ := by
  have h := fixedCofactorSpace_inf_two_columns (p := p) B hB b b
  rw [sup_idem] at h
  exact h

/-- Two stars about the same high-rank cofactor meet precisely in their common center. -/
theorem fixedCofactorStar_inf {p q r : ℕ}
    (B : MatrixSpace q r) (hB : 2 < B.rank)
    (b b' : NonzeroVector q) (hbb' : b ≠ b') :
    (fixedCofactorSpace (p := p) B ⊔ tensorStrip (r := r) 0 b.val) ⊓
      (fixedCofactorSpace B ⊔ tensorStrip 0 b'.val) = fixedCofactorSpace B := by
  apply le_antisymm _ (le_inf le_sup_left le_sup_left)
  intro X hX
  obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp hX.1
  obtain ⟨u', hu', c', hc', huc'⟩ := Submodule.mem_sup.mp hX.2
  have he : u - u' = c' - c := by rw [← add_sub_cancel_right u c, huc, ← huc']; abel
  have hz : u - u' = 0 := by
    change u - u' ∈ (⊥ : Submodule F2 (TensorSpace p q r))
    rw [← fixedCofactorSpace_inf_two_columns (p := p) B hB b.val b'.val]
    refine ⟨Submodule.sub_mem _ hu hu', ?_⟩
    rw [he]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hc') (Submodule.mem_sup_left hc)
  have huu : u = u' := sub_eq_zero.mp hz
  have hcc : c = c' := by rw [huu] at huc; exact add_left_cancel (huc.trans huc'.symm)
  have hc0 : c = 0 := by
    change c ∈ (⊥ : Submodule F2 (TensorSpace p q r))
    rw [← tensorStrip_column_inf_column (p := p) (r := r) b b' hbb']
    exact ⟨hc, hcc.symm ▸ hc'⟩
  rw [hc0, add_zero] at huc
  exact huc ▸ hu

/-- Extending the singleton QR span gives exactly the fixed-cofactor space. -/
theorem range_bilinearExtensionQR_span {n : ℕ} (B : MatrixSpace n n) :
    LinearMap.range (bilinearExtensionQR (Submodule.span F2 {B})) =
      fixedCofactorSpace (p := n) B := by
  ext X
  constructor
  · rintro ⟨v, rfl⟩
    have h (i : Fin n) : ∃ c : F2, c • B = (v i).val :=
      Submodule.mem_span_singleton.mp (v i).property
    choose a ha using h
    refine ⟨a, ?_⟩
    ext i j k
    change (v i).val j k = a i * B j k
    rw [← ha i]
    rfl
  · rintro ⟨a, rfl⟩
    refine ⟨fun i => ⟨a i • B,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton B))⟩, ?_⟩
    rfl

/-- The actual QR-cofactor and Q-singleton proper-cut anchor. -/
def fixedCofactorStarAnchor {n : ℕ} (B : MatrixSpace n n) (b : Fin n → F2) :
    ProperCutAnchor n where
  singletonP := ⊥
  singletonQ := Submodule.span F2 {b}
  singletonR := ⊥
  bilinearPQ := ⊥
  bilinearPR := ⊥
  bilinearQR := Submodule.span F2 {B}

theorem fixedCofactorStarAnchor_complexity_le_two {n : ℕ}
    (B : MatrixSpace n n) (b : Fin n → F2) :
    (fixedCofactorStarAnchor B b).complexity ≤ 2 := by
  have hB : Module.finrank F2 (Submodule.span F2 {B}) ≤ 1 := by
    by_cases h : B = 0
    · rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [finrank_span_singleton (K := F2) h]
  have hb : Module.finrank F2 (Submodule.span F2 {b}) ≤ 1 := by
    by_cases h : b = 0
    · rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [finrank_span_singleton (K := F2) h]
  unfold ProperCutAnchor.complexity fixedCofactorStarAnchor
  dsimp only
  simp only [finrank_bot, zero_add, add_zero]
  exact Nat.add_le_add hb hB

/-- Its six-range frequency space is the literal complete star. -/
theorem fixedCofactorStarAnchor_frequencySpace {n : ℕ}
    (B : MatrixSpace n n) (b : Fin n → F2) :
    (fixedCofactorStarAnchor B b).frequencySpace =
      fixedCofactorSpace B ⊔ tensorStrip (r := n) 0 b := by
  have hP : LinearMap.range (singletonExtensionP (⊥ : Submodule F2 (Fin n → F2))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hR : LinearMap.range (singletonExtensionR (⊥ : Submodule F2 (Fin n → F2))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hPQ : LinearMap.range (bilinearExtensionPQ (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hPR : LinearMap.range (bilinearExtensionPR (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  unfold ProperCutAnchor.frequencySpace fixedCofactorStarAnchor
  dsimp only
  rw [hP, hR, hPQ, hPR, range_singletonExtensionQ_span, range_bilinearExtensionQR_span]
  simp only [sup_bot_eq, sup_comm]

end Grassmann.BilinearForms
