import Grassmann.Pseudorandom.Lemma72.Disintegration.RawFrequencyFiber
import Grassmann.Pseudorandom.Eq30.StaticBatch.DeltaCharacter

/-!
# Lemma 7.2: the shear on pairs of frequencies with a fixed live part

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), two frequencies in
the same fiber `SemanticStaticFrequencyFiber` over a fixed live frequency are replaced by the first
one (the anchor) and the sum of their static components.  Over `F₂` this shear is self-inverse.
Under it the equality conditions on the private-`P`, `GammaBar` and private-`Q` components of the
two frequencies become the vanishing of the corresponding component of the static sum.

A frequency has a *live* part (on the `K` variables, which are Fourier-expanded) and a *static*
part (on the coordinates held fixed).  `Delta_P` and `Delta_Q` are the `P` and `Q` copies of the
private `Δ_{[2:m]}` batch, and `GammaBar` is the batch of `u_{Γ̄}` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- The bijection `(f, g) ↦ (f, static f + static g)` from pairs of frequencies in the fiber
over a fixed live frequency `live` to an anchor in that fiber together with a static frequency,
where `static` is the inverse of `semanticStaticFrequencyFiberEquiv`.  Its inverse is
`(f, d) ↦ (f, static⁻¹ (static f + d))`. -/
noncomputable def MainTheorem.Eq30.semanticFrequencyPairShearEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V) :
    (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live) ≃
      (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) := by
  let fiberEquiv :=
    MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal live
  let forward :
      (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live) →
        (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
          (data.source.simultaneousStaticIndex A → V)) :=
    fun pair =>
      (pair.1, fiberEquiv.symm pair.1 + fiberEquiv.symm pair.2)
  let inverse :
      (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) →
        (MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
          MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live) :=
    fun pair => (pair.1, fiberEquiv (fiberEquiv.symm pair.1 + pair.2))
  exact
    { toFun := forward
      invFun := inverse
      left_inv := by
        intro pair
        apply Prod.ext
        · rfl
        · change fiberEquiv
              (fiberEquiv.symm pair.1 +
                (fiberEquiv.symm pair.1 + fiberEquiv.symm pair.2)) =
            pair.2
          apply fiberEquiv.symm.injective
          rw [fiberEquiv.symm_apply_apply]
          funext coordinate
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      right_inv := by
        intro pair
        apply Prod.ext
        · rfl
        · change fiberEquiv.symm pair.1 +
              fiberEquiv.symm
                (fiberEquiv (fiberEquiv.symm pair.1 + pair.2)) =
            pair.2
          rw [fiberEquiv.symm_apply_apply]
          funext coordinate
          rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }

/-- The second component of the pair shear is the sum of the static components of the two
frequencies. -/
@[simp] theorem MainTheorem.Eq30.semanticFrequencyPairShearEquiv_apply_second
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live) :
    (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal live pair).2 =
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm pair.1).1 +
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm pair.2).1 := by
  rfl

/-- The second frequency recovered by the inverse shear has static component equal to the
anchor's static component plus the given static difference. -/
@[simp] theorem MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_second
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) :
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal live).symm
        ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
          data hnormal live).symm pair).2 =
      (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal live).symm pair.1 + pair.2 := by
  unfold MainTheorem.Eq30.semanticFrequencyPairShearEquiv
  change
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal live).symm
        ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal live)
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm pair.1 + pair.2)) =
      (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal live).symm pair.1 + pair.2
  simp

@[simp] theorem MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) :
    ((MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal live).symm pair).1 = pair.1 := by
  rfl

@[simp] theorem MainTheorem.Eq30.staticPDeltaFrequency_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first second : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.staticPDeltaFrequency data (first + second) =
      MainTheorem.Eq30.staticPDeltaFrequency data first +
        MainTheorem.Eq30.staticPDeltaFrequency data second := by
  rfl

@[simp] theorem MainTheorem.Eq30.staticGammaBarFrequency_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first second : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.staticGammaBarFrequency data (first + second) =
      MainTheorem.Eq30.staticGammaBarFrequency data first +
        MainTheorem.Eq30.staticGammaBarFrequency data second := by
  rfl

@[simp] theorem MainTheorem.Eq30.staticQDeltaFrequency_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (first second : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.staticQDeltaFrequency data (first + second) =
      MainTheorem.Eq30.staticQDeltaFrequency data first +
        MainTheorem.Eq30.staticQDeltaFrequency data second := by
  rfl

/-- Over `F₂`, two vectors are equal iff their sum vanishes.  This turns the equality
conditions on frequency pairs into vanishing conditions on the static difference produced by
`semanticFrequencyPairShearEquiv`. -/
theorem MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2
    {W : Type*} [AddCommGroup W] [Module F2 W] (first second : W) :
    first = second ↔ first + second = 0 := by
  constructor
  · intro h
    rw [h, add_self_eq_zero_of_f2]
  · intro h
    calc
      first = first + 0 := by rw [add_zero]
      _ = first + (first + second) := by rw [h]
      _ = second := by rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- Under the inverse pair shear, the two frequencies have equal private-`P` (`Delta_P`)
components iff the static difference has zero private-`P` component. -/
theorem MainTheorem.Eq30.semanticFrequencyPairShear_pDelta_guard
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) :
    let unsheared :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm pair
    MainTheorem.Eq30.staticPDeltaFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.1) =
        MainTheorem.Eq30.staticPDeltaFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.2) ↔
      MainTheorem.Eq30.staticPDeltaFrequency data pair.2 = 0 := by
  dsimp only
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_second]
  rw [MainTheorem.Eq30.staticPDeltaFrequency_add]
  rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
  simp [← add_assoc, add_self_eq_zero_of_f2]

/-- Under the inverse pair shear, the two frequencies have equal `GammaBar` components iff
the static difference has zero `GammaBar` component. -/
theorem MainTheorem.Eq30.semanticFrequencyPairShear_gammaBar_guard
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) :
    let unsheared :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm pair
    MainTheorem.Eq30.staticGammaBarFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.1) =
        MainTheorem.Eq30.staticGammaBarFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.2) ↔
      MainTheorem.Eq30.staticGammaBarFrequency data pair.2 = 0 := by
  dsimp only
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_second]
  rw [MainTheorem.Eq30.staticGammaBarFrequency_add]
  rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
  simp [← add_assoc, add_self_eq_zero_of_f2]

/-- Under the inverse pair shear, the two frequencies have equal private-`Q` (`Delta_Q`)
components iff the static difference has zero private-`Q` component. -/
theorem MainTheorem.Eq30.semanticFrequencyPairShear_qDelta_guard
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (pair :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ×
        (data.source.simultaneousStaticIndex A → V)) :
    let unsheared :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm pair
    MainTheorem.Eq30.staticQDeltaFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.1) =
        MainTheorem.Eq30.staticQDeltaFrequency data
          ((MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
            data hnormal live).symm unsheared.2) ↔
      MainTheorem.Eq30.staticQDeltaFrequency data pair.2 = 0 := by
  dsimp only
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_first]
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_symm_second]
  rw [MainTheorem.Eq30.staticQDeltaFrequency_add]
  rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
  simp [← add_assoc, add_self_eq_zero_of_f2]

end Grassmann.Pseudorandom
