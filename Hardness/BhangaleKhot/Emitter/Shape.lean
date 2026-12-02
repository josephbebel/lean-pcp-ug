import Hardness.BhangaleKhot.Emitter.Defs
import Hardness.BhangaleKhot.SplitMult.Correct

/-!
# The emitted games are xor-shaped, and the two fallback games

Every constraint `foldedMult` emits is an affine map `σ ↦ M σ + ρ` of coordinate vectors with `M`
onto (`accM_surjective`), so `affine_fibre` makes it `2`-to-`1` with xor fibres: `XorPairShape`
holds for every instance, degenerate or not (`foldedMult_shape`).

The finitely many degenerate instances are patched with two fixed games of the same shape:
`fbYes` (one edge, fully satisfiable) and `fbNo` (the `2^e` translates `σ ↦ M₀ σ + v` of one
projection, value exactly `2^{-e}` under every assignment).
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.ConstantRegime

open scoped BigOperators
open Boolean

/-- **A game whose constraints are affine with onto linear part is xor-shaped.** -/
theorem xorPairShape_of_affine {e : ℕ} (Q : MultWeightedGame) (hA : Q.sA = 2 ^ (e + 1))
    (hB : Q.sB = 2 ^ e)
    (M : Fin Q.nE → (Fin (e + 1) → F2) →ₗ[F2] (Fin e → F2)) (hM : ∀ q, Function.Surjective (M q))
    (ρ : Fin Q.nE → Fin e → F2)
    (hacc : ∀ q (σ : Fin Q.sA) (j : Fin Q.sB),
      Q.acc q σ j = decide (M q (lv (Fin.cast hA σ)) + ρ q = lv (Fin.cast hB j))) :
    XorPairShape Q (e + 1) := by
  refine ⟨by omega, hA, hB, fun q => ?_⟩
  obtain ⟨τ, hτ0, hτ, hfib⟩ := affine_fibre (M q) (hM q) (ρ q)
  refine ⟨fun σ => Fin.cast hB.symm (lvInv (M q (lv (Fin.cast hA σ)) + ρ q)), ?_, τ, hτ0,
    by rw [hA]; exact hτ, ?_⟩
  · intro σ j
    rw [hacc]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      simp only [Fin.val_cast]
      rw [h, lvInv_lv]
      rfl
    · intro h
      rw [← h]
      simp
  · intro σ σ'
    have := hfib (Fin.cast hA σ) (Fin.cast hA σ')
    simp only [Fin.val_cast] at this
    rw [← this]
    constructor
    · intro h
      have h' := congrArg (fun x : Fin Q.sB => lv (Fin.cast hB x)) h
      simpa using h'
    · intro h
      simp [h]

variable (Pa : Params)

theorem foldedCore_shape (I : BundledThreeLin) (h : 0 < ∑ q : Fin (nE Pa I), multE Pa I q) :
    XorPairShape (foldedCore Pa I h) (Pa.e + 1) :=
  xorPairShape_of_affine (e := Pa.e) _ rfl rfl
    (fun q => accM Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q)))
    (fun q => accM_surjective Pa _ _ _)
    (fun q => accρ Pa (accPat Pa I q) (aC Pa (ancA Pa I q)) (bC Pa (ancB Pa I q))
      (rhsVec I Pa.k (aT Pa (ancA Pa I q))) (rhsVec I Pa.k (bT Pa (qB Pa q))))
    (fun _ _ _ => rfl)

theorem fallbackCore_shape : XorPairShape (fallbackCore Pa) (Pa.e + 1) :=
  xorPairShape_of_affine (e := Pa.e) _ rfl rfl (fun _ => accMdef Pa)
    (fun _ => accMdef_surjective Pa) (fun _ => 0) (fun _ _ _ => by
      show decide _ = decide _
      rw [add_zero]
      rfl)

/-- **Every output of the emitter is xor-shaped.** -/
theorem foldedMult_shape (I : BundledThreeLin) : XorPairShape (foldedMult Pa I) (Pa.e + 1) := by
  unfold foldedMult
  split_ifs with h
  · exact foldedCore_shape Pa I h
  · exact fallbackCore_shape Pa

/-! ## The fallback games -/

/-- The fully satisfiable fallback: `fallbackCore`, one edge. -/
abbrev fbYes : MultWeightedGame := fallbackCore Pa

theorem fbYes_strong (δ : ℝ) (hδ : 0 ≤ δ) : StrongYesA (fbYes Pa) δ := by
  refine ⟨fun _ => (⟨0, by positivity⟩ : Fin (2 ^ (Pa.e + 1))),
    fun _ => (lvInv (accMdef Pa (lv (⟨0, by positivity⟩ : Fin (2 ^ (Pa.e + 1))))) :
      Fin (2 ^ Pa.e)), ∅, ?_, ?_⟩
  · simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true_of_mem,
      Finset.sum_const_zero, Finset.filter_false]
    simp
    positivity
  · intro q _ _
    show decide (accMdef Pa (lv _) = lv (lvInv _)) = true
    rw [lv_lvInv, decide_eq_true_eq]

/-- The low-value fallback: all `2^e` shifts `σ ↦ M₀ σ + v` of the default projection. -/
def fbNo : MultWeightedGame where
  nA := 1
  nB := 1
  sA := 2 ^ (Pa.e + 1)
  sB := 2 ^ Pa.e
  nE := 2 ^ Pa.e
  leftIdx _ := 0
  rightIdx _ := 0
  mult _ := 1
  acc q σ j := decide (accMdef Pa (lv σ) + lv q = lv j)
  leftIdx_lt _ := Nat.zero_lt_one
  rightIdx_lt _ := Nat.zero_lt_one
  total_pos := by simp

theorem fbNo_shape : XorPairShape (fbNo Pa) (Pa.e + 1) :=
  xorPairShape_of_affine (e := Pa.e) _ rfl rfl (fun _ => accMdef Pa)
    (fun _ => accMdef_surjective Pa) (fun q => lv q) (fun _ _ _ => rfl)

/-- **Every assignment of `fbNo` has value `2^{-e}`.** -/
theorem fbNo_value (c : (fbNo Pa).toWeighted.game.Assignment) :
    (fbNo Pa).toWeighted.game.value c = ((2 : ℝ) ^ Pa.e)⁻¹ := by
  classical
  set σ : Fin (2 ^ (Pa.e + 1)) := c.labelA ⟨0, Nat.zero_lt_one⟩
  set j : Fin (2 ^ Pa.e) := c.labelB ⟨0, Nat.zero_lt_one⟩
  set q₀ : Fin (2 ^ Pa.e) := lvInv (lv j - accMdef Pa (lv σ))
  have hsat : ∀ q : Fin (2 ^ Pa.e), (fbNo Pa).toWeighted.game.Satisfies c q ↔ q = q₀ := by
    intro q
    show decide (accMdef Pa (lv σ) + lv q = lv j) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have : lv q = lv j - accMdef Pa (lv σ) := by rw [← h]; abel
      rw [show q = lvInv (lv q) from (lvInv_lv q).symm, this]
    · rintro rfl
      simp [q₀, σ, j]
  rw [WeightedGame.value, wexp]
  have htot : ((∑ e', (fbNo Pa).mult e' : ℕ) : ℝ) = 2 ^ Pa.e := by
    show ((∑ _e' : Fin (2 ^ Pa.e), (1 : ℕ) : ℕ) : ℝ) = _
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  change ∑ q ∈ (Finset.univ : Finset (Fin (2 ^ Pa.e))),
      ((1 : ℕ) : ℝ) / ((∑ e', (fbNo Pa).mult e' : ℕ) : ℝ) *
        (if (fbNo Pa).toWeighted.game.Satisfies c q then 1 else 0) = _
  rw [htot, Finset.sum_eq_single q₀]
  · rw [if_pos ((hsat q₀).2 rfl)]
    simp
  · intro q _ hq
    rw [if_neg (fun h => hq ((hsat q).1 h))]
    simp
  · simp

end Hardness.BhangaleKhot.Poly.FE
