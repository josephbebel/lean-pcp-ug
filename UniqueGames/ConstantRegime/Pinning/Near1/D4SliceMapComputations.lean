import UniqueGames.ConstantRegime.Pinning.Near1.D4SliceCover

/-!
# ConstantRegime: concrete `d = 4` slice-map computations on separated generators

For a separated tensor `q ⊗ t`, this file proves that the slice map contracts only the head factor:

`sliceMap p (q ⊗ t) = <q,p> • t`.

Over `F2`, this means that once the candidate core generators are written in separated form,
for `t ≠ 0`, membership in the slice kernel is equivalent to vanishing of the head pairing.
Every surviving image is the corresponding tail template.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

lemma prefixContract_tensorConcat_eq_smul_d4_aux
    {n2 n3 n4 : ℕ} (p q : Tensor [n2]) (t : Tensor [n3, n4]) :
    prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) p
      (tensorConcat [n2] [n3, n4] q t)
      =
    (tensorPairingDims [n2] q p) • t := by
  ext idx
  calc
    prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) p
        (tensorConcat [n2] [n3, n4] q t) idx
        =
      ∑ idx₁ : Idx [n2], (p idx₁ * q idx₁) * t idx := by
          simp [prefixContract, tensorConcat_appendIdx, mul_assoc]
    _ = (∑ idx₁ : Idx [n2], p idx₁ * q idx₁) * t idx := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset (Idx [n2])))
              (f := fun idx₁ : Idx [n2] => p idx₁ * q idx₁) (a := t idx)).symm
    _ = ((tensorPairingDims [n2] q p) • t) idx := by
          simp [tensorPairingDims_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp] theorem sliceMap_tensorConcat_eq_smul
    {n2 n3 n4 : ℕ} (p q : Tensor [n2]) (t : Tensor [n3, n4]) :
    sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      =
    (tensorPairingDims [n2] q p) • t := by
  change
    prefixContract [n2] [n3, n4] p
        (tensorConcat [n2] [n3, n4] q t)
      =
    (tensorPairingDims [n2] q p) • t
  exact prefixContract_tensorConcat_eq_smul_d4_aux
    (n2 := n2) (n3 := n3) (n4 := n4) p q t

@[simp] theorem sliceMap_tensorConcat_eq_zero_of_pairing_zero
    {n2 n3 n4 : ℕ} (p q : Tensor [n2]) (t : Tensor [n3, n4])
    (hpair : tensorPairingDims [n2] q p = 0) :
    sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      = 0 := by
  rw [sliceMap_tensorConcat_eq_smul, hpair, zero_smul]

@[simp] theorem sliceMap_tensorConcat_eq_tail_of_pairing_one
    {n2 n3 n4 : ℕ} (p q : Tensor [n2]) (t : Tensor [n3, n4])
    (hpair : tensorPairingDims [n2] q p = 1) :
    sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      = t := by
  rw [sliceMap_tensorConcat_eq_smul, hpair, one_smul]

theorem mem_sliceKer_tensorConcat_iff_pairing_zero_of_ne_zero
    {n2 n3 n4 : ℕ} (p q : Tensor [n2]) (t : Tensor [n3, n4])
    (ht : t ≠ 0) :
    tensorConcat [n2] [n3, n4] q t ∈ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      ↔
    tensorPairingDims [n2] q p = 0 := by
  change sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t) = 0 ↔ tensorPairingDims [n2] q p = 0
  rw [sliceMap_tensorConcat_eq_smul]
  constructor
  · intro h
    rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] q p) with h0 | h1
    · exact h0
    · exfalso
      apply ht
      simpa [h1] using h
  · intro h0
    simp [h0]

end

end UniqueGames.ConstantRegime
