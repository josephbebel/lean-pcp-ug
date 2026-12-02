import PCP.BGHSV05.CSP.FixedAffine
import PCP.BenSassonSudan.Routing.Benes

/-!
# The concrete word frame for the extended de Bruijn graph

The extended graph flips coordinate `i % k` at layer `i`, whereas the wrapped
de Bruijn graph flips its first coordinate after a cyclic shift.  The frame
used here is the reversal followed by the layer-dependent cyclic shift; with `l = k ^ 2` layers it
satisfies both `FrameLaws` (`concreteFrameLaws`), so it converts the edges of one graph into the
edges of the other.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace FixedAffineEmbedding

open PCP.BenSassonSudan
open PCP.BGHSV05.ExtendedAffineEmbedding

variable {k : ℕ} [NeZero k]

/-- The coordinate preceding a coordinate `j` other than the first, `j - 1`. -/
def predBit (j : Fin k) (hj : j ≠ firstBit) : Fin k :=
  ⟨j.val - 1, by
    have hj0 : j.val ≠ 0 := by
      intro h
      apply hj
      apply Fin.ext
      simpa [firstBit] using h
    omega⟩

/-- `F_i(w)(j) = w(i + k - 1 - j)`, with all indices reduced modulo `k`. -/
def frameCoord (i : ℕ) (j : Fin k) : Fin k :=
  ⟨(i + (k - 1 - j.val)) % k, by
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩

/-- The frame at layer `i`: the word `w` read through `frameCoord i`, that is, reversed and then
cyclically shifted by `i`. -/
def concreteFrame (l : ℕ) (i : Fin l) (w : Fin k → Bool) : Fin k → Bool :=
  fun j => w (frameCoord i.val j)

private theorem sq_sub_one_decomp :
    k ^ 2 - 1 = (k - 1) + k * (k - 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  apply (Nat.sub_eq_iff_eq_add
    (Nat.one_le_pow 2 k (Nat.pos_of_ne_zero (NeZero.ne k)))).2
  rw [pow_two]
  calc
    k * k = k * (k - 1) + k := by
      rw [Nat.mul_sub_left_distrib]
      simpa using (Nat.sub_add_cancel (Nat.le_mul_of_pos_right k
        (Nat.pos_of_ne_zero (NeZero.ne k)))).symm
    _ = k + k * (k - 1) := by omega
    _ = (k - 1) + k * (k - 1) + 1 := by omega

private theorem frameCoord_first (i : ℕ) :
    frameCoord (k := k) i (firstBit : Fin k) =
      ⟨(i + (k - 1)) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ := by
  apply Fin.ext
  simp [frameCoord, firstBit]

private theorem frameCoord_last (i : ℕ) :
    frameCoord (k := k) i (lastBit : Fin k) =
      ⟨i % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩ := by
  apply Fin.ext
  simp [frameCoord, lastBit]

private theorem frameCoord_succ (i : ℕ) {j : Fin k} (hj : j ≠ firstBit) :
    frameCoord (k := k) (i + 1) j = frameCoord (k := k) i (predBit j hj) := by
  apply Fin.ext
  simp only [frameCoord, predBit, Fin.val_mk]
  have hj0 : j.val ≠ 0 := by
    intro h
    apply hj
    apply Fin.ext
    simpa [firstBit] using h
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hinner : i + 1 + (k - 1 - j.val) =
      i + (k - 1 - (j.val - 1)) := by omega
  rw [hinner]

private theorem frameCoord_succ_first (i : ℕ) :
    frameCoord (k := k) (i + 1) (firstBit : Fin k) =
      frameCoord (k := k) i (lastBit : Fin k) := by
  rw [frameCoord_first, frameCoord_last]
  apply Fin.ext
  simp only
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hinner : i + 1 + (k - 1) = i + k := by omega
  rw [hinner, Nat.add_mod_right]

private theorem frameCoord_wrap_first {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) (hi : i.val + 1 = l) :
    frameCoord (k := k) 0 (firstBit : Fin k) =
      frameCoord (k := k) i (lastBit : Fin k) := by
  have hi' : i.val = k ^ 2 - 1 := by
    have hi' := hi.trans hl
    omega
  rw [frameCoord_first, frameCoord_last]
  apply Fin.ext
  simp only
  rw [hi']
  have hsq : k ^ 2 % k = 0 := by
    rw [pow_two, Nat.mul_mod_right]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hkm : (k - 1) < k := by omega
  rw [sq_sub_one_decomp, Nat.add_mul_mod_self_left (k - 1) k (k - 1)]
  simp [Nat.mod_eq_of_lt hkm]

private theorem frameCoord_wrap_nonfirst {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) (hi : i.val + 1 = l)
    (j : Fin k) (hj : j ≠ firstBit) :
    frameCoord (k := k) 0 j = frameCoord (k := k) i (predBit j hj) := by
  have hi' : i.val = k ^ 2 - 1 := by
    have hi' := hi.trans hl
    omega
  have hj0 : j.val ≠ 0 := by
    intro h
    apply hj
    apply Fin.ext
    simpa [firstBit] using h
  apply Fin.ext
  simp only [frameCoord, predBit, Fin.val_mk]
  rw [hi']
  have hinner : (k ^ 2 - 1) + (k - 1 - (j.val - 1)) =
      k ^ 2 + (k - 1 - j.val) := by omega
  rw [hinner]
  have hsq : k ^ 2 % k = 0 := by
    rw [pow_two, Nat.mul_mod_right]
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hx : k - 1 - j.val < k := by omega
  rw [pow_two, Nat.mul_add_mod]
  simp [Nat.mod_eq_of_lt hx]

private theorem frameCoord_next_first {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) :
    frameCoord (k := k) (nextLayer i).val (firstBit : Fin k) =
      frameCoord (k := k) i (lastBit : Fin k) := by
  by_cases hwrap : i.val + 1 = l
  · have hnext : (nextLayer i).val = 0 := by simp [nextLayer, hwrap]
    rw [hnext]
    exact frameCoord_wrap_first hl i hwrap
  · have hnext : (nextLayer i).val = i.val + 1 := by
      simp [nextLayer, Nat.mod_eq_of_lt (by omega : i.val + 1 < l)]
    rw [hnext]
    exact frameCoord_succ_first i.val

private theorem frameCoord_next_nonfirst {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) (j : Fin k) (hj : j ≠ firstBit) :
    frameCoord (k := k) (nextLayer i).val j =
      frameCoord (k := k) i (predBit j hj) := by
  by_cases hwrap : i.val + 1 = l
  · have hnext : (nextLayer i).val = 0 := by simp [nextLayer, hwrap]
    rw [hnext]
    exact frameCoord_wrap_nonfirst hl i hwrap j hj
  · have hnext : (nextLayer i).val = i.val + 1 := by
      simp [nextLayer, Nat.mod_eq_of_lt (by omega : i.val + 1 < l)]
    rw [hnext]
    exact frameCoord_succ i.val hj

private theorem frameCoord_next_first_eq_flip {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) :
    frameCoord (k := k) (nextLayer i).val (firstBit : Fin k) =
      deBruijnFlipIndex (k := k) i := by
  rw [frameCoord_next_first hl i, frameCoord_last]
  apply Fin.ext
  rfl

private theorem frameCoord_ne_at_nonfirst {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) (j : Fin k) (hj : j ≠ firstBit) :
    frameCoord (k := k) (nextLayer i).val j ≠
      deBruijnFlipIndex (k := k) i := by
  rw [frameCoord_next_nonfirst hl i j hj]
  intro h
  have hj0 : j.val ≠ 0 := by
    intro h
    apply hj
    apply Fin.ext
    simpa [firstBit] using h
  -- If the two reduced residues were equal, the positive increment
  -- `k - j` would be divisible by `k`, which is impossible.
  have h' := congrArg Fin.val h
  simp only [frameCoord, predBit, deBruijnFlipIndex, Fin.val_mk] at h'
  have hinner : k - 1 - (j.val - 1) = k - j.val := by omega
  rw [hinner] at h'
  have hmod : i.val % k = (i.val + (k - j.val)) % k := h'.symm
  have hdvd' : k ∣ (i.val + (k - j.val)) - i.val :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hmod
  have hdvd : k ∣ k - j.val := by simpa using hdvd'
  have hpos : 0 < k - j.val := by omega
  have hlt : k - j.val < k := by omega
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hdvd

private theorem concreteFrame_straight {l : ℕ} [NeZero l]
    (hl : l = k ^ 2) (i : Fin l) :
    ∀ w : Fin k → Bool,
      concreteFrame (k := k) l (nextLayer i) w =
        cyclicShift (k := k) (concreteFrame (k := k) l i w) := by
  intro w
  funext j
  by_cases hj : j = firstBit
  · subst j
    unfold concreteFrame
    rw [cyclicShift_eq_lastBit]
    exact congrArg w (frameCoord_next_first hl i)
  · rw [cyclicShift_eq_previous _ hj]
    unfold concreteFrame
    exact congrArg w (frameCoord_next_nonfirst hl i j hj)

/-- With `l = k ^ 2` layers, the frame turns a flipped edge of the extended graph into a cyclic
shift followed by toggling the first bit. -/
theorem concreteFrame_flipped {l : ℕ} [NeZero l] (hl : l = k ^ 2)
    (i : Fin l) (w : Fin k → Bool) :
    concreteFrame (k := k) l (nextLayer i)
        (flipBit w (deBruijnFlipIndex (k := k) i)) =
      toggleFirst (cyclicShift (k := k) (concreteFrame (k := k) l i w)) := by
  funext j
  by_cases hj : j = firstBit
  · subst j
    rw [toggleFirst_eq_not, cyclicShift_eq_lastBit]
    unfold concreteFrame
    rw [frameCoord_next_first_eq_flip hl i]
    have hlast : frameCoord (k := k) i (lastBit : Fin k) =
        deBruijnFlipIndex (k := k) i := by
      apply Fin.ext
      rw [frameCoord_last]
      rfl
    rw [hlast]
    simp [flipBit]
  · rw [toggleFirst_eq_self_of_ne _ hj, cyclicShift_eq_previous _ hj]
    unfold concreteFrame
    rw [frameCoord_next_nonfirst hl i j hj]
    have hne := frameCoord_ne_at_nonfirst hl i j hj
    rw [frameCoord_next_nonfirst hl i j hj] at hne
    have hpred : predBit j hj = ⟨j.val - 1, by
        have hj0 : j.val ≠ 0 := by
          intro h
          apply hj
          apply Fin.ext
          simpa [firstBit] using h
        omega⟩ := by apply Fin.ext; rfl
    rw [hpred] at hne ⊢
    simp [flipBit, Function.update_of_ne hne]

private instance concreteFrame_neZeroSq {k : ℕ} [NeZero k] : NeZero (k ^ 2) :=
  ⟨pow_ne_zero 2 (NeZero.ne k)⟩

/-- With `l = k ^ 2` layers, the concrete frame satisfies the two `FrameLaws` (straight and
flipped edges) required by the fixed sixteen-map affine family. -/
theorem concreteFrameLaws {k : ℕ} [NeZero k] :
    FrameLaws (k := k) (l := k ^ 2)
      (concreteFrame (k := k) (k ^ 2)) := by
  constructor
  · intro i w
    exact concreteFrame_straight rfl i w
  · intro i w
    exact concreteFrame_flipped rfl i w

end FixedAffineEmbedding

end
end
end PCP.BGHSV05
