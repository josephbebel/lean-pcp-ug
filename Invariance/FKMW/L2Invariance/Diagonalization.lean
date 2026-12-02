import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Harmonic.Polynomial.Uniqueness
open Finset

/-!
# Diagonalization of ℓ-slice quadratic forms (used for Lemma 5.2)

Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*) avoid bounding off-diagonal
Gram matrix terms for cube characters on slices by a representation-theoretic argument: any
`S_n`-invariant quadratic form on functions on the slice diagonalizes in the `degreeProj`
decomposition.

This file applies that to the quadratic form `harmonicExtensionL2OnSliceSize n r ℓ`, the average
over the slice `Slice n ℓ` of the square of the harmonic extension of `f : Slice n r → ℝ`. The form
is `S_n`-invariant, hence there are coefficients `c` with

  `Q(f) = ∑_{s ≤ maxDeg} c s * ‖degreeProj s f‖²`

for every `f` (`exists_harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul`). This is
used in the comparison of norms on similar slices.
-/

namespace Invariance.FKMW
open Probability Slice

open scoped BigOperators
open BigOperators Real SliceKernel

variable {n r ℓ : ℕ}

noncomputable section

/-! ### ℓ-slice quadratic form -/

/-- The indicator vector `1_S ∈ {0,1}ⁿ ⊆ ℝⁿ` of a finset `S ⊆ Fin n`. -/
def indicatorVecFinset {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- `permOnSlice σ` as an equivalence of `Slice n k` with itself. -/
noncomputable def permOnSliceEquiv {n k : ℕ} (σ : Equiv.Perm (Fin n)) : Slice n k ≃ Slice n k where
  toFun := _root_.Slice.permOnSlice (n := n) (r := k) σ
  invFun := _root_.Slice.permOnSlice (n := n) (r := k) σ⁻¹
  left_inv S := by
    simpa using (_root_.Slice.permOnSlice_inv (m := n) (k := k) σ S)
  right_inv S := by
    simpa using (_root_.Slice.permOnSlice_inv (m := n) (k := k) σ⁻¹ S)

/-- The quadratic form `Q_{ℓ}` on functions on `Slice n r`:

`Q_{ℓ}(f) = E_{T ∼ ν_ℓ}[(harmonicExtension f)(1_T)^2]`. -/
noncomputable def harmonicExtensionL2OnSliceSize (n r ℓ : ℕ) (f : Slice n r → ℝ) : ℝ :=
  avg (fun T : Slice n ℓ => (harmonicExtension f (indicatorVecFinset T.1)) ^ 2)

lemma harmonicExtensionL2OnSliceSize_eq (f : Slice n r → ℝ) :
    harmonicExtensionL2OnSliceSize n r ℓ f =
      avg (fun T : Slice n ℓ => (harmonicExtension f (indicatorVecFinset T.1)) ^ 2) := rfl

/-! ### `S_n`-invariance -/

/-- Permuting a slice element by `σ` permutes its indicator vector by `σ⁻¹`. -/
lemma indicatorVecFinset_permOnSlice {n k : ℕ} [DecidableEq (Fin n)]
    (σ : Equiv.Perm (Fin n)) (T : Slice n k) :
    indicatorVecFinset (_root_.Slice.permOnSlice (n := n) (r := k) σ T).1 =
      fun i => indicatorVecFinset T.1 (σ⁻¹ i) := by
  have h := indicatorVec_permOnSlice (n := n) (r := k) (σ := σ) T
  funext i
  simp [indicatorVecFinset]

/-- The quadratic form `harmonicExtensionL2OnSliceSize n r ℓ` is invariant under the action of
`S_n` on functions on `Slice n r`. -/
lemma harmonicExtensionL2OnSliceSize_permAct {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (σ : Equiv.Perm (Fin n)) (f : Slice n r → ℝ) :
    harmonicExtensionL2OnSliceSize n r ℓ (_root_.Slice.permAct (m := n) (k := r) σ f) =
      harmonicExtensionL2OnSliceSize n r ℓ f := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst

  -- Use equivariance of `harmonicExtension` and change variables `T ↦ σ⁻¹ • T` in the slice average.
  unfold harmonicExtensionL2OnSliceSize Probability.avg
  have hhe :
      harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) =
        fun x => harmonicExtension f (fun i => x (σ i)) :=
    harmonicExtension_permAct (n := n) (r := r) (hrn := hrn) (σ := σ) f

  -- Change variables in the `Fintype` sum over `Slice n ℓ` via `permOnSliceEquiv σ⁻¹`.
  have hsum :
      (∑ T : Slice n ℓ,
          (harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) (indicatorVecFinset T.1)) ^ 2)
        =
      ∑ T : Slice n ℓ,
        (harmonicExtension f (indicatorVecFinset T.1)) ^ 2 := by
    refine (Fintype.sum_equiv (permOnSliceEquiv (n := n) (k := ℓ) σ⁻¹)
      (fun T : Slice n ℓ =>
        (harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ f) (indicatorVecFinset T.1)) ^ 2)
      (fun T : Slice n ℓ =>
        (harmonicExtension f (indicatorVecFinset T.1)) ^ 2) ?_)
    intro T
    -- Evaluate at `σ⁻¹ • T` and rewrite the indicator-vector transport.
    have hind :
        indicatorVecFinset ((_root_.Slice.permOnSlice (n := n) (r := ℓ) σ⁻¹ T).1) =
          fun i => indicatorVecFinset T.1 (σ i) := by
      have h := indicatorVec_permOnSlice (n := n) (r := ℓ) (σ := σ⁻¹) T
      funext i
      simp [indicatorVecFinset]
    simp [permOnSliceEquiv, hhe, hind]

  simp [hsum]

/-! ### Diagonalization (degreeProj decomposition) -/

set_option maxHeartbeats 1000000 in
/-- The ℓ-slice quadratic form diagonalizes in the `degreeProj` decomposition:

`Q_ℓ(f) = ∑_s c(s) * ‖degreeProj s f‖²`. -/
lemma exists_harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
    {n r ℓ : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) :
    ∃ c : ℕ → ℝ, ∀ f : Slice n r → ℝ,
      harmonicExtensionL2OnSliceSize n r ℓ f =
        ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
  classical
  have hrn_le : r ≤ n := le_of_lt hrn

  -- Define the bilinear form by averaging products over the ℓ-slice.
  let Bfun : (Slice n r → ℝ) → (Slice n r → ℝ) → ℝ :=
    fun g h =>
      avg (fun T : Slice n ℓ =>
        harmonicExtension g (indicatorVecFinset T.1) *
          harmonicExtension h (indicatorVecFinset T.1))

  have hBfun_add_left (g₁ g₂ h : Slice n r → ℝ) :
      Bfun (g₁ + g₂) h = Bfun g₁ h + Bfun g₂ h := by
    unfold Bfun Probability.avg
    -- `Slice n ℓ` is nonempty since `ℓ ≤ n`.
    have hcard_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓn
    have hcard_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
    have hhe : harmonicExtension (g₁ + g₂) = harmonicExtension g₁ + harmonicExtension g₂ := by
      simpa using harmonicExtension_add (n := n) (r := r) hrn_le g₁ g₂
    simp [hhe, add_mul, Finset.sum_add_distrib, add_div]

  have hBfun_smul_left (a : ℝ) (g h : Slice n r → ℝ) :
      Bfun (a • g) h = a * Bfun g h := by
    unfold Bfun Probability.avg
    have hcard_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓn
    have hcard_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
    have hhe : harmonicExtension (a • g) = a • harmonicExtension g := by
      simpa using harmonicExtension_smul (n := n) (r := r) hrn_le a g
    have hden : ((Nat.choose n ℓ : ℕ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hℓn))
    field_simp [hden]
    simp [hhe, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

  have hBfun_add_right (g h₁ h₂ : Slice n r → ℝ) :
      Bfun g (h₁ + h₂) = Bfun g h₁ + Bfun g h₂ := by
    unfold Bfun Probability.avg
    have hcard_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓn
    have hcard_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
    have hhe : harmonicExtension (h₁ + h₂) = harmonicExtension h₁ + harmonicExtension h₂ := by
      simpa using harmonicExtension_add (n := n) (r := r) hrn_le h₁ h₂
    simp [hhe, mul_add, Finset.sum_add_distrib, add_div]

  have hBfun_smul_right (a : ℝ) (g h : Slice n r → ℝ) :
      Bfun g (a • h) = a * Bfun g h := by
    unfold Bfun Probability.avg
    have hcard_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓn
    have hcard_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
    have hhe : harmonicExtension (a • h) = a • harmonicExtension h := by
      simpa using harmonicExtension_smul (n := n) (r := r) hrn_le a h
    have hden : ((Nat.choose n ℓ : ℕ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hℓn))
    field_simp [hden]
    simp [hhe, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

  let B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun g h => Bfun g h)
      (by intro g₁ g₂ h; simpa [Bfun] using hBfun_add_left g₁ g₂ h)
      (by intro a g h; simpa [Bfun, smul_eq_mul] using hBfun_smul_left a g h)
      (by intro g h₁ h₂; simpa [Bfun] using hBfun_add_right g h₁ h₂)
      (by intro a g h; simpa [Bfun, smul_eq_mul] using hBfun_smul_right a g h)

  -- Turn `B` into an `S_n`-equivariant operator `A` normalized for `l2Inner`.
  let A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) :=
    (Fintype.card (Slice n r) : ℝ) • SliceKernel.bilinOp (n := n) (r := r) B

  have hBA (g h : Slice n r → ℝ) : B g h = l2Inner (n := n) (m := r) g (A h) := by
    classical
    -- Expand `g` in the delta basis and use bilinearity in the first slot.
    have hg : (∑ T : Slice n r, g T • SliceKernel.delta (n := n) (r := r) T) = g :=
      SliceKernel.sum_smul_delta_eq (n := n) (r := r) g
    have hBh :
        B g h = ∑ T : Slice n r, g T * (B (SliceKernel.delta (n := n) (r := r) T) h) := by
      let Bh : (Slice n r → ℝ) →ₗ[ℝ] ℝ := (B.flip h)
      have hg' : g = ∑ T : Slice n r, g T • SliceKernel.delta (n := n) (r := r) T := by
        simpa using hg.symm
      have h0 : B g h = Bh g := by rfl
      rw [h0, hg']
      have hsum :
          Bh (∑ T : Slice n r, g T • SliceKernel.delta (n := n) (r := r) T) =
            ∑ T : Slice n r, Bh (g T • SliceKernel.delta (n := n) (r := r) T) := by
        classical
        simp
      simp [Bh, smul_eq_mul]

    have hcard : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := Slice n r))
    have hl2 :
        l2Inner (n := n) (m := r) g (A h) =
          ∑ T : Slice n r, g T * (B (SliceKernel.delta (n := n) (r := r) T) h) := by
      unfold l2Inner Probability.avg
      have hA_apply (T : Slice n r) :
          (A h) T =
            (Fintype.card (Slice n r) : ℝ) * (B (SliceKernel.delta (n := n) (r := r) T) h) := by
        simp [A, SliceKernel.bilinOp, smul_eq_mul]
      calc
        (∑ T : Slice n r, g T * (A h) T) / (Fintype.card (Slice n r) : ℝ)
            =
            (∑ T : Slice n r,
                g T *
                  ((Fintype.card (Slice n r) : ℝ) *
                    (B (SliceKernel.delta (n := n) (r := r) T) h))) /
                (Fintype.card (Slice n r) : ℝ) := by
              refine congrArg (fun x => x / (Fintype.card (Slice n r) : ℝ)) ?_
              refine Finset.sum_congr rfl ?_
              intro T _
              simp [hA_apply T]
        _ =
            ((Fintype.card (Slice n r) : ℝ) *
                (∑ T : Slice n r, g T * (B (SliceKernel.delta (n := n) (r := r) T) h))) /
              (Fintype.card (Slice n r) : ℝ) := by
              congr 1
              have hfactor :
                  (∑ T : Slice n r,
                      g T *
                        ((Fintype.card (Slice n r) : ℝ) *
                          (B (SliceKernel.delta (n := n) (r := r) T) h))) =
                    ∑ T : Slice n r,
                      (Fintype.card (Slice n r) : ℝ) *
                        (g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
                refine Finset.sum_congr rfl ?_
                intro T _
                ac_rfl
              have hmul :
                  (∑ T : Slice n r,
                      (Fintype.card (Slice n r) : ℝ) *
                        (g T * (B (SliceKernel.delta (n := n) (r := r) T) h))) =
                    (Fintype.card (Slice n r) : ℝ) *
                      (∑ T : Slice n r,
                        g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Slice n r)))
                    (f := fun T : Slice n r =>
                      g T * (B (SliceKernel.delta (n := n) (r := r) T) h))
                    (a := (Fintype.card (Slice n r) : ℝ))).symm
              exact hfactor.trans hmul
        _ =
            (∑ T : Slice n r, g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
              exact (mul_div_cancel_left₀
                (b := (∑ T : Slice n r,
                  g T * (B (SliceKernel.delta (n := n) (r := r) T) h)))
                (a := (Fintype.card (Slice n r) : ℝ)) hcard)
    rw [hl2]
    exact hBh

  -- `B` is `S_n`-invariant: permuting both inputs does not change the average.
  have hBsn : SliceKernel.IsSnInvariantBilin (n := n) (r := r) B := by
    intro σ g h
    -- Equivariance of `harmonicExtension` and the change of variables `T ↦ σ⁻¹ • T` on the
    -- ℓ-slice.
    have hrn_le' : r ≤ n := hrn_le
    have hperm_g :
        harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) =
          fun x => harmonicExtension g (fun i => x (σ i)) :=
      harmonicExtension_permAct (n := n) (r := r) (hrn := hrn_le') σ g
    have hperm_h :
        harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ h) =
          fun x => harmonicExtension h (fun i => x (σ i)) :=
      harmonicExtension_permAct (n := n) (r := r) (hrn := hrn_le') σ h
    -- Change variables `T ↦ σ⁻¹ • T` in the average over `Slice n ℓ`.
    have havg :
        avg (fun T : Slice n ℓ =>
            harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) (indicatorVecFinset T.1) *
              harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ h) (indicatorVecFinset T.1)) =
          avg (fun T : Slice n ℓ =>
            harmonicExtension g (indicatorVecFinset T.1) *
              harmonicExtension h (indicatorVecFinset T.1)) := by
      unfold Probability.avg
      -- Apply the equivariant change of variables on the `Fintype` sum.
      have hsum :
          (∑ T : Slice n ℓ,
              harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) (indicatorVecFinset T.1) *
                harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ h) (indicatorVecFinset T.1)) =
            ∑ T : Slice n ℓ,
              harmonicExtension g (indicatorVecFinset T.1) *
                harmonicExtension h (indicatorVecFinset T.1) := by
        -- Reindex by the permutation `T ↦ σ⁻¹ • T` of `Slice n ℓ`.
        refine
          (Fintype.sum_equiv (permOnSliceEquiv (n := n) (k := ℓ) σ⁻¹)
            (f := fun T : Slice n ℓ =>
              harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ g) (indicatorVecFinset T.1) *
                harmonicExtension (_root_.Slice.permAct (m := n) (k := r) σ h) (indicatorVecFinset T.1))
            (g := fun T : Slice n ℓ =>
              harmonicExtension g (indicatorVecFinset T.1) *
                harmonicExtension h (indicatorVecFinset T.1)) ?_)
        intro T
        -- Evaluate at `σ⁻¹ • T` and rewrite the indicator-vector transport.
        have hind :
            indicatorVecFinset (_root_.Slice.permOnSlice (n := n) (r := ℓ) σ⁻¹ T).1 =
              fun i => indicatorVecFinset T.1 (σ i) := by
          simpa using (indicatorVecFinset_permOnSlice (n := n) (k := ℓ) (σ := σ⁻¹) T)
        simp [permOnSliceEquiv, hperm_g, hperm_h, hind]
      simp [hsum]
    simpa [B, LinearMap.mk₂_apply, Bfun, havg, SliceKernel.permActLinear_apply]

  have hA_sn : SliceKernel.IsSnEquivariant (n := n) (r := r) A := by
    have h0 := SliceKernel.bilinOp_isSnEquivariant (n := n) (r := r) B hBsn
    simpa [A] using
      (SnCommutant.snEquivariant_smul (n := n) (r := r) (a := (Fintype.card (Slice n r) : ℝ)) h0)

  -- Diagonalize `A` as a degree-projection sum.
  rcases SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant (n := n) (r := r)
      (hr := hr) (hrn := hrn) A hA_sn with ⟨cFin, hA⟩

  -- Convert coefficients to a function on ℕ.
  let c : ℕ → ℝ := fun s => if hs : s < maxDeg n r + 1 then cFin ⟨s, hs⟩ else 0

  refine ⟨c, ?_⟩
  intro f
  -- Compute `Q_ℓ(f) = B f f = ⟪f, A f⟫` and then expand `A` using `hA`.
  have hBff : B f f = harmonicExtensionL2OnSliceSize n r ℓ f := by
    simp [B, LinearMap.mk₂_apply, Bfun, harmonicExtensionL2OnSliceSize, pow_two]
  have hBff' : harmonicExtensionL2OnSliceSize n r ℓ f = B f f := by
    simp [hBff]
  have hAform : B f f = l2Inner (n := n) (m := r) f (A f) := by
    simpa using (hBA (g := f) (h := f))
  have hA_apply :
      A f =
        fun S =>
          ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * degreeProj (m := n) (k := r) s f S := by
    ext S
    have hA' :
        A =
          ∑ s : Fin (maxDeg n r + 1), (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1 := by
      simpa using hA
    have : (A f) S =
        (∑ s : Fin (maxDeg n r + 1), (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1) f S := by
      simp [hA']
    classical
    have hFin :
        (A f) S =
          ∑ x : Fin (maxDeg n r + 1),
            cFin x * degreeProj (m := n) (k := r) x.1 f S := by
      simpa [Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using this
    have hRange :
        (∑ s ∈ Finset.range (maxDeg n r + 1),
            (c s) * degreeProj (m := n) (k := r) s f S) =
          ∑ x : Fin (maxDeg n r + 1),
            cFin x * degreeProj (m := n) (k := r) x.1 f S := by
      have h :=
        (Fin.sum_univ_eq_sum_range
          (f := fun s : ℕ => (c s) * degreeProj (m := n) (k := r) s f S)
          (n := maxDeg n r + 1))
      have h' :
          (∑ x : Fin (maxDeg n r + 1),
              cFin x * degreeProj (m := n) (k := r) x.1 f S) =
            ∑ x : Fin (maxDeg n r + 1),
              (c x.1) * degreeProj (m := n) (k := r) x.1 f S := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hx' : (x : ℕ) < maxDeg n r + 1 := x.is_lt
        have hxle : (x : ℕ) ≤ maxDeg n r := (Nat.lt_succ_iff.mp hx')
        have hx'' : (⟨x.1, hx'⟩ : Fin (maxDeg n r + 1)) = x := by
          ext; rfl
        have hx''' : c x.1 = cFin x := by
          simp [c, hxle, hx'']
        simp [hx''']
      calc
        (∑ s ∈ Finset.range (maxDeg n r + 1),
            (c s) * degreeProj (m := n) (k := r) s f S)
            = ∑ x : Fin (maxDeg n r + 1),
                (c x.1) * degreeProj (m := n) (k := r) x.1 f S := by
                simpa using h.symm
        _ = ∑ x : Fin (maxDeg n r + 1),
              cFin x * degreeProj (m := n) (k := r) x.1 f S := by
              simpa using h'.symm
    exact hFin.trans hRange.symm

  have hinner :
      l2Inner (n := n) (m := r) f (A f) =
        ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
    simpa [hA_apply] using
      (SnCommutant.l2Inner_degreeProjOp_sum_smul_eq (n := n) (r := r) (hr := hr) (hrn := hrn) f c)

  calc
    harmonicExtensionL2OnSliceSize n r ℓ f
        = B f f := by simp [hBff]
    _ = l2Inner (n := n) (m := r) f (A f) := hAform
    _ = _ := hinner

end

end Invariance.FKMW
