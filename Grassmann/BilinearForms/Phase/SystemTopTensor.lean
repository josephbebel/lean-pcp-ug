import Mathlib.LinearAlgebra.Multilinear.Curry
import Grassmann.BilinearForms.Phase.TopDerivative

/-!
# Top tensors of phase cocycles

For a phase cocycle `Ψ t` of degree at most `k` (one phase for each translation direction `t`),
the top derivative of `Ψ t` is a `k`-linear form that depends linearly on `t`. This file packs
`t` and the `k` derivative directions into one `(k+1)`-linear tensor `phaseCocycleTopTensor`,
shows that the cocycle law makes the top derivative symmetric between the translation
direction and the first derivative direction, and relates pure-power identities for it to
the degree drop of the individual phases. These are the tensors glued in Phase H of the robust
generalized-cross theorem (see `Grassmann.BilinearForms.MainTheorem`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Every phase family satisfying the translated cocycle law is the multiplicative derivative
of its value-at-zero base phase. -/
theorem phaseCocycle_eq_multiplicativeDerivative_base
    {V : Type*} [AddCommGroup V] (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z) (t : V) :
    Ψ t = multiplicativeDerivative t (fun z ↦ Ψ z 0) := by
  funext z
  unfold multiplicativeDerivative
  change Ψ t z = Ψ (z + t) 0 * (Ψ z 0)⁻¹
  rw [add_comm z t, hcocycle t z 0]
  simp

/-- The top derivative of an exact bounded-degree phase cocycle is additive in its
translation direction. -/
theorem topDerivativeMultilinear_phaseCocycle_add
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t)) (s t : V) :
    topDerivativeMultilinear hk (Ψ (s + t)) (hdegree (s + t)) =
      topDerivativeMultilinear hk (Ψ s) (hdegree s) +
        topDerivativeMultilinear hk (Ψ t) (hdegree t) := by
  have hproduct : Ψ (s + t) =
      fun z ↦ translatePhase t (Ψ s) z * Ψ t z := by
    funext z
    exact hcocycle s t z
  ext directions
  change topDerivativeF2 k (Ψ (s + t)) directions =
    topDerivativeF2 k (Ψ s) directions + topDerivativeF2 k (Ψ t) directions
  rw [hproduct]
  have hmul := MultilinearMap.congr_fun
    (topDerivativeMultilinear_mul hk (translatePhase t (Ψ s)) (Ψ t)
      ((hdegree s).translate t) (hdegree t)) directions
  change topDerivativeF2 k (fun z ↦ translatePhase t (Ψ s) z * Ψ t z) directions =
    topDerivativeF2 k (translatePhase t (Ψ s)) directions +
      topDerivativeF2 k (Ψ t) directions at hmul
  have htranslate := MultilinearMap.congr_fun
    (topDerivativeMultilinear_translate hk (Ψ s) (hdegree s) t) directions
  change topDerivativeF2 k (translatePhase t (Ψ s)) directions =
    topDerivativeF2 k (Ψ s) directions at htranslate
  rw [htranslate] at hmul
  exact hmul

/-- The top tensor at the zero translation direction of a phase cocycle vanishes. -/
theorem topDerivativeMultilinear_phaseCocycle_zero
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t)) :
    topDerivativeMultilinear hk (Ψ 0) (hdegree 0) = 0 := by
  let T := topDerivativeMultilinear hk (Ψ 0) (hdegree 0)
  have hadd := topDerivativeMultilinear_phaseCocycle_add hk Ψ hcocycle hdegree 0 0
  have hadd' : T = T + T := by
    simpa only [zero_add] using hadd
  calc
    T = T + T := hadd'
    _ = (2 : F2) • T := (two_smul F2 T).symm
    _ = (0 : F2) • T := by rw [show (2 : F2) = 0 by decide]
    _ = 0 := zero_smul F2 T

/-- The top tensors of a bounded-degree phase cocycle form a linear map in the translation
direction. -/
def phaseCocycleTopTensorLinearMap
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t)) :
    V →ₗ[F2] ((Fin k → V) →ₘₗ[F2] F2) where
  toFun t := topDerivativeMultilinear hk (Ψ t) (hdegree t)
  map_add' := topDerivativeMultilinear_phaseCocycle_add hk Ψ hcocycle hdegree
  map_smul' := by
    intro c t
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp [topDerivativeMultilinear_phaseCocycle_zero hk Ψ hcocycle hdegree]
    · simp

/-- The `(k+1)`-linear tensor of a degree-`k` phase cocycle: its first argument is the
translation direction `t` and the remaining `k` are the directions of the top derivative of
`Ψ t` (the uncurrying of `phaseCocycleTopTensorLinearMap`). -/
def phaseCocycleTopTensor
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t)) :
    ((Fin (k + 1) → V) →ₘₗ[F2] F2) :=
  (phaseCocycleTopTensorLinearMap hk Ψ hcocycle hdegree).uncurryLeft

/-- Evaluating `phaseCocycleTopTensor` at `directions` gives the top derivative of
`Ψ (directions 0)` at the remaining directions. -/
@[simp] theorem phaseCocycleTopTensor_apply
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t))
    (directions : Fin (k + 1) → V) :
    phaseCocycleTopTensor hk Ψ hcocycle hdegree directions =
      topDerivativeMultilinear hk (Ψ (directions 0)) (hdegree (directions 0))
        (Fin.tail directions) := by
  rfl

/-- If `phaseCocycleTopTensor = c • linearPurePower (k + 1) v`, then the top derivative of each
`Ψ t` is `(c * v t) • linearPurePower k v`. -/
theorem topDerivativeMultilinear_eq_smul_of_phaseCocycleTopTensor_eq_smul
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t))
    (v : V →ₗ[F2] F2) (c : F2)
    (hbundle : phaseCocycleTopTensor hk Ψ hcocycle hdegree =
      c • linearPurePower (k + 1) v) (t : V) :
    topDerivativeMultilinear hk (Ψ t) (hdegree t) =
      (c * v t) • linearPurePower k v := by
  ext directions
  have h := MultilinearMap.congr_fun hbundle (Fin.cons t directions)
  rw [phaseCocycleTopTensor_apply] at h
  simpa [linearPurePower_apply, Fin.prod_univ_succ, mul_assoc] using h

/-- `phaseCocycleTopTensor` vanishes exactly when every phase `Ψ t` has degree at most
`k - 1`. -/
theorem phaseCocycleTopTensor_eq_zero_iff_degree_pred
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t)) :
    phaseCocycleTopTensor hk Ψ hcocycle hdegree = 0 ↔
      ∀ t, PhaseDegreeAtMost (k - 1) (Ψ t) := by
  constructor
  · intro hbundle t
    apply (topDerivativeMultilinear_eq_zero_iff_degree_pred hk (Ψ t) (hdegree t)).mp
    have hfixed := topDerivativeMultilinear_eq_smul_of_phaseCocycleTopTensor_eq_smul
      hk Ψ hcocycle hdegree 0 0 (by simpa using hbundle) t
    simpa using hfixed
  · intro hall
    ext directions
    rw [phaseCocycleTopTensor_apply]
    have hzero := (topDerivativeMultilinear_eq_zero_iff_degree_pred
      hk (Ψ (directions 0)) (hdegree (directions 0))).mpr (hall (directions 0))
    rw [hzero]
    rfl

/-- If `phaseCocycleTopTensor = c • linearPurePower (k + 1) v` with `c ≠ 0` and `v ≠ 0`, then
`Ψ t` has degree at most `k - 1` exactly when `v t = 0`. -/
theorem phaseDegreeAtMost_pred_iff_root_eq_zero_of_phaseCocycleTopTensor_eq_smul
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t))
    (v : V →ₗ[F2] F2) (hv : v ≠ 0) (c : F2) (hc : c ≠ 0)
    (hbundle : phaseCocycleTopTensor hk Ψ hcocycle hdegree =
      c • linearPurePower (k + 1) v) (t : V) :
    PhaseDegreeAtMost (k - 1) (Ψ t) ↔ v t = 0 := by
  rw [← topDerivativeMultilinear_eq_zero_iff_degree_pred hk (Ψ t) (hdegree t)]
  rw [topDerivativeMultilinear_eq_smul_of_phaseCocycleTopTensor_eq_smul
    hk Ψ hcocycle hdegree v c hbundle t]
  constructor
  · intro hzero
    by_contra hvt
    have hscalar : c * v t ≠ 0 := mul_ne_zero hc hvt
    exact hscalar (smul_eq_zero.mp hzero |>.resolve_right
      ((linearPurePower_ne_zero hk v).2 hv))
  · intro hvt
    rw [hvt, mul_zero, zero_smul]

/-- From Phase H to Phase I: if the top tensors of a family of cocycles `Ψ r` are either all
zero or all multiples `c r • linearPurePower (k + 1) v` of one pure power with some `c r ≠ 0`,
then either every phase has degree at most `k - 1`, or for each `r` with `c r ≠ 0` the phase
`Ψ r t` drops degree exactly on the hyperplane `v t = 0`. -/
theorem phaseCocycleHighestLayerKernel_of_purePowerGluing
    {J V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : J → V → V → Circle)
    (hcocycle : ∀ r s t z, Ψ r (s + t) z = Ψ r s (z + t) * Ψ r t z)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Ψ r t))
    (hglue :
      (∀ r, phaseCocycleTopTensor hk (Ψ r) (hcocycle r) (hdegree r) = 0) ∨
        ∃ v : V →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
          (∀ r, phaseCocycleTopTensor hk (Ψ r) (hcocycle r) (hdegree r) =
            c r • linearPurePower (k + 1) v) ∧ ∃ r, c r ≠ 0) :
    (∀ r t, PhaseDegreeAtMost (k - 1) (Ψ r t)) ∨
      ∃ v : V →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : J → F2,
        (∀ r, phaseCocycleTopTensor hk (Ψ r) (hcocycle r) (hdegree r) =
          c r • linearPurePower (k + 1) v) ∧
        (∀ r, c r ≠ 0 → ∀ t, PhaseDegreeAtMost (k - 1) (Ψ r t) ↔ v t = 0) ∧
        ∃ r, c r ≠ 0 := by
  rcases hglue with hallZero | ⟨v, hv, c, hbundle, hactive⟩
  · left
    intro r
    exact (phaseCocycleTopTensor_eq_zero_iff_degree_pred
      hk (Ψ r) (hcocycle r) (hdegree r)).mp (hallZero r)
  · right
    refine ⟨v, hv, c, hbundle, ?_, hactive⟩
    intro r hc t
    exact phaseDegreeAtMost_pred_iff_root_eq_zero_of_phaseCocycleTopTensor_eq_smul
      hk (Ψ r) (hcocycle r) (hdegree r) v hv (c r) hc (hbundle r) t

/-- The cocycle law makes the top derivative symmetric between the translation direction and
the first derivative direction: the derivative of `Ψ t` along `h :: hs` equals that of `Ψ h`
along `t :: hs`, at `0`. -/
theorem topDerivativeAt_phaseCocycle_swap
    {V : Type*} [AddCommGroup V] (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (t h : V) (hs : List V) :
    topDerivativeAt (h :: hs) (Ψ t) 0 = topDerivativeAt (t :: hs) (Ψ h) 0 := by
  rw [phaseCocycle_eq_multiplicativeDerivative_base Ψ hcocycle t]
  rw [phaseCocycle_eq_multiplicativeDerivative_base Ψ hcocycle h]
  unfold topDerivativeAt
  simp only [iteratedMultiplicativeDerivative]
  rw [multiplicativeDerivative_comm h t]

/-- Encoded form of `topDerivativeAt_phaseCocycle_swap`. -/
theorem topDerivativeF2_phaseCocycle_cons_swap
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (t h : V) (directions : Fin k → V) :
    topDerivativeF2 (k + 1) (Ψ t) (Fin.cons h directions) =
      topDerivativeF2 (k + 1) (Ψ h) (Fin.cons t directions) := by
  unfold topDerivativeF2 topDerivativeTensor
  apply congrArg binaryCircleBit
  simpa using topDerivativeAt_phaseCocycle_swap Ψ hcocycle t h (List.ofFn directions)

/-- If the top derivative of every `Ψ t` is zero or `linearPurePower k v`, then
`phaseCocycleTopTensor` is zero or `linearPurePower (k + 1) v`. -/
theorem phaseCocycleTopTensor_eq_zero_or_purePower
    {V : Type*} [AddCommGroup V] [Module F2 V] {k : ℕ} (hk : 0 < k)
    (Ψ : V → V → Circle)
    (hcocycle : ∀ s t z, Ψ (s + t) z = Ψ s (z + t) * Ψ t z)
    (hdegree : ∀ t, PhaseDegreeAtMost k (Ψ t))
    (v : V →ₗ[F2] F2)
    (hclass : ∀ t,
      topDerivativeMultilinear hk (Ψ t) (hdegree t) = 0 ∨
        topDerivativeMultilinear hk (Ψ t) (hdegree t) = linearPurePower k v) :
    phaseCocycleTopTensor hk Ψ hcocycle hdegree = 0 ∨
      phaseCocycleTopTensor hk Ψ hcocycle hdegree = linearPurePower (k + 1) v := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let E := phaseCocycleTopTensorLinearMap hk Ψ hcocycle hdegree
  let P := linearPurePower (n + 1) v
  by_cases hv : v = 0
  · subst v
    left
    have hE : E = 0 := by
      ext t directions
      change topDerivativeMultilinear hk (Ψ t) (hdegree t) directions = 0
      rcases hclass t with hzero | hpure
      · exact MultilinearMap.congr_fun hzero directions
      · rw [hpure]
        simp
    ext directions
    rw [phaseCocycleTopTensor_apply]
    change E (directions 0) (Fin.tail directions) = 0
    rw [hE]
    rfl
  · by_cases hnonzero : ∃ s, E s = P
    · right
      obtain ⟨s, hs⟩ := hnonzero
      have hex : ∃ x : V, v x ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext x
        exact h x
      obtain ⟨x, hxne⟩ := hex
      have hx : v x = 1 := (f2_eq_zero_or_one (v x)).resolve_left hxne
      have hEx : E x = P := by
        rcases hclass x with hxzero | hxpure
        · exfalso
          have hswap := topDerivativeF2_phaseCocycle_cons_swap
            Ψ hcocycle s x (fun _ : Fin n ↦ x)
          change E s (Fin.cons x (fun _ : Fin n ↦ x)) =
            E x (Fin.cons s (fun _ : Fin n ↦ x)) at hswap
          have hxzeroE : E x = 0 := hxzero
          rw [hs, hxzeroE] at hswap
          simp [P, linearPurePower_apply, Fin.prod_univ_succ, hx] at hswap
        · exact hxpure
      have heval (t : V) :
          E t (fun _ ↦ x) = v t := by
        have hswap := topDerivativeF2_phaseCocycle_cons_swap
          Ψ hcocycle t x (fun _ : Fin n ↦ x)
        change E t (Fin.cons x (fun _ : Fin n ↦ x)) =
          E x (Fin.cons t (fun _ : Fin n ↦ x)) at hswap
        have hallX : Fin.cons x (fun _ : Fin n ↦ x) = fun _ ↦ x := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · rfl
          · simp
        rw [hallX, hEx] at hswap
        simpa [P, linearPurePower_apply, Fin.prod_univ_succ, hx] using hswap
      have hE (t : V) : E t = v t • P := by
        rcases f2_eq_zero_or_one (v t) with hvt | hvt
        · rw [hvt, zero_smul]
          rcases hclass t with hzero | hpure
          · exact hzero
          · exfalso
            have ht := heval t
            change topDerivativeMultilinear hk (Ψ t) (hdegree t) (fun _ ↦ x) = v t at ht
            rw [hpure] at ht
            simp [linearPurePower_apply, hx, hvt] at ht
        · rw [hvt, one_smul]
          rcases hclass t with hzero | hpure
          · exfalso
            have ht := heval t
            change topDerivativeMultilinear hk (Ψ t) (hdegree t) (fun _ ↦ x) = v t at ht
            rw [hzero] at ht
            simp [hvt] at ht
          · exact hpure
      ext directions
      rw [phaseCocycleTopTensor_apply]
      change E (directions 0) (Fin.tail directions) = _
      rw [hE]
      rw [smul_apply, linearPurePower_apply, linearPurePower_apply]
      calc
        v (directions 0) * (∏ i : Fin (n + 1), v (Fin.tail directions i)) =
            v (directions 0) * (∏ i : Fin (n + 1), v (directions i.succ)) := by
          rfl
        _ = ∏ i : Fin (n + 2), v (directions i) :=
          (Fin.prod_univ_succ (fun i : Fin (n + 2) ↦ v (directions i))).symm
    · left
      have hE : E = 0 := by
        ext t directions
        change topDerivativeMultilinear hk (Ψ t) (hdegree t) directions = 0
        rcases hclass t with hzero | hpure
        · exact MultilinearMap.congr_fun hzero directions
        · exact False.elim (hnonzero ⟨t, hpure⟩)
      ext directions
      rw [phaseCocycleTopTensor_apply]
      change E (directions 0) (Fin.tail directions) = 0
      rw [hE]
      rfl

end
end Grassmann.BilinearForms
