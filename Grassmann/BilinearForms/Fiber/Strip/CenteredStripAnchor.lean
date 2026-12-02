import Probability.Average.Basic
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripBudgets
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorObstruction

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- A singleton span extended in the first cut is the actual tensor row. -/
theorem range_singletonExtensionP_span {n : ℕ} (a : Fin n → F2) :
    LinearMap.range (singletonExtensionP (Submodule.span F2 {a})) =
      tensorStrip (q := n) (r := n) a 0 := by
  ext A
  constructor
  · rintro ⟨f, rfl⟩
    have h (j k : Fin n) : ∃ c : F2, c • a = (f j k).val :=
      Submodule.mem_span_singleton.mp (f j k).property
    choose c hc using h
    apply (mem_tensorStrip_row_iff _ _).mpr
    refine ⟨Matrix.of c, ?_⟩
    ext i j k
    change (f j k).val i = a i * c j k
    rw [← hc j k]
    change c j k * a i = a i * c j k
    ring
  · intro hA
    obtain ⟨B, rfl⟩ := (mem_tensorStrip_row_iff _ _).mp hA
    refine ⟨fun j k => ⟨B j k • a,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))⟩, ?_⟩
    ext i j k
    change B j k * a i = a i * B j k
    ring

/-- A singleton span extended in the second cut is the actual tensor column. -/
theorem range_singletonExtensionQ_span {n : ℕ} (b : Fin n → F2) :
    LinearMap.range (singletonExtensionQ (Submodule.span F2 {b})) =
      tensorStrip (p := n) (r := n) 0 b := by
  ext A
  constructor
  · rintro ⟨f, rfl⟩
    have h (i k : Fin n) : ∃ c : F2, c • b = (f i k).val :=
      Submodule.mem_span_singleton.mp (f i k).property
    choose c hc using h
    apply (mem_tensorStrip_column_iff _ _).mpr
    refine ⟨Matrix.of c, ?_⟩
    ext i j k
    change (f i k).val j = b j * c i k
    rw [← hc i k]
    change c i k * b j = b j * c i k
    ring
  · intro hA
    obtain ⟨B, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hA
    refine ⟨fun i k => ⟨B i k • b,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b))⟩, ?_⟩
    ext i j k
    change B i k * b j = b j * B i k
    ring

/-- The actual two-singleton proper-cut anchor, allowing zero factors. -/
def mixedStripAnchor {n : ℕ} (a b : Fin n → F2) : ProperCutAnchor n where
  singletonP := Submodule.span F2 {a}
  singletonQ := Submodule.span F2 {b}
  singletonR := ⊥
  bilinearPQ := ⊥
  bilinearPR := ⊥
  bilinearQR := ⊥

theorem mixedStripAnchor_complexity_le_two {n : ℕ} (a b : Fin n → F2) :
    (mixedStripAnchor a b).complexity ≤ 2 := by
  have hd (v : Fin n → F2) : Module.finrank F2 (Submodule.span F2 {v}) ≤ 1 := by
    by_cases hv : v = 0
    · subst v
      rw [Submodule.span_singleton_eq_bot.mpr rfl]
      simp
    · rw [finrank_span_singleton (K := F2) hv]
  have ha := hd a
  have hb := hd b
  unfold ProperCutAnchor.complexity mixedStripAnchor
  dsimp only
  simp only [finrank_bot, add_zero]
  exact Nat.add_le_add ha hb

/-- The literal six-range anchor frequency space is exactly the mixed strip. -/
theorem mixedStripAnchor_frequencySpace {n : ℕ} (a b : Fin n → F2) :
    (mixedStripAnchor a b).frequencySpace = tensorStrip (r := n) a b := by
  have hR : LinearMap.range (singletonExtensionR (⊥ : Submodule F2 (Fin n → F2))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hPQ : LinearMap.range (bilinearExtensionPQ (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hPR : LinearMap.range (bilinearExtensionPR (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  have hQR : LinearMap.range (bilinearExtensionQR (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  unfold ProperCutAnchor.frequencySpace mixedStripAnchor
  dsimp only
  rw [hR, hPQ, hPR, hQR, range_singletonExtensionP_span,
    range_singletonExtensionQ_span]
  simp only [sup_bot_eq]
  exact tensorStrip_sup_axes a b

/-- The zero instance of the same concrete construction conditions only on
the zero frequency, so its physical density is the original mean. -/
theorem mixedStripAnchor_zero_fiberDensity {n : ℕ}
    (f : TensorSpace n n n → ℝ) (x : TensorSpace n n n) :
    tensorFiberDensity (mixedStripAnchor (0 : Fin n → F2) 0).frequencySpace f x =
      Probability.avg f := by
  rw [mixedStripAnchor_frequencySpace]
  have hz : tensorStrip (p := n) (q := n) (r := n) 0 0 = ⊥ := by
    ext A
    rw [mem_tensorStrip_row_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨B, rfl⟩
      ext i j k
      simp [tensorOfU]
    · rintro rfl
      exact ⟨0, by ext i j k; simp [tensorOfU]⟩
  rw [hz, ← tensorSubmoduleProjection_eq_fiberDensity]
  have hd : ((default : ↥(⊥ : Submodule F2 (TensorSpace n n n))) : TensorSpace n n n) = 0 :=
    (default : ↥(⊥ : Submodule F2 (TensorSpace n n n))).property
  simp only [tensorSubmoduleProjection, Fintype.sum_unique, hd, tensorFourierCoeff_zero]
  simp [tensorCharacter]

end Grassmann.BilinearForms
