import PCP.BGHSV04.Routing.DeBruijn.Wrapped

/-!
# Wrapped de Bruijn graph as a layered de Bruijn network (§6.1)

Section 6.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (BGHSV04) presents the wrapped de Bruijn
graph by toggling the bit selected by the current layer, while the standard packet-routing proof
for de Bruijn networks uses the shift-and-append presentation. At layer `i`, reindex a bit string
by `q ↦ q + i` in the cyclic index group `ZMod N`. This file proves that the reindexing carries
the two wrapped neighbors to the two ordinary binary de Bruijn neighbors
(`deBruijnLayerCoordinate_wrappedNeighbor`).

The file contains only this graph isomorphism; the permutation-routing theorem is not stated
here.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The canonical representative `q.val : Fin N` of a residue `q : ZMod N`, for `0 < N`. -/
def deBruijnIndexFin {N : ℕ} (hN : 0 < N) (q : ZMod N) : Fin N :=
  ⟨q.val, by
    let : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact ZMod.val_lt q⟩

/-- The index `i % N : Fin N` of a natural number `i`. -/
def deBruijnFinIndex {N : ℕ} (hN : 0 < N) (i : ℕ) : Fin N :=
  ⟨i % N, Nat.mod_lt _ hN⟩

theorem deBruijnIndexFin_natCast {N : ℕ} (hN : 0 < N) (i : ℕ) :
    deBruijnIndexFin hN (i : ZMod N) = deBruijnFinIndex hN i := by
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply Fin.ext
  simp [deBruijnIndexFin, deBruijnFinIndex, ZMod.val_natCast]

/-- A bit string indexed by `Fin N`, viewed as a bit string indexed by `ZMod N`. -/
def finToDeBruijnBits {N : ℕ} (hN : 0 < N)
    (v : Fin N → ZMod 2) : ZMod N → ZMod 2 :=
  fun q => v (deBruijnIndexFin hN q)

/-- A bit string indexed by `ZMod N`, viewed as a bit string indexed by `Fin N`; inverse to
`finToDeBruijnBits`. -/
def deBruijnBitsToFin {N : ℕ}
    (v : ZMod N → ZMod 2) : Fin N → ZMod 2 :=
  fun q => v (q.1 : ZMod N)

theorem deBruijnBitsToFin_finToDeBruijnBits {N : ℕ} (hN : 0 < N)
    (v : Fin N → ZMod 2) :
    deBruijnBitsToFin (finToDeBruijnBits hN v) = v := by
  funext q
  simp only [deBruijnBitsToFin, finToDeBruijnBits]
  rw [deBruijnIndexFin_natCast]
  apply Fin.ext
  simp [deBruijnFinIndex, Nat.mod_eq_of_lt q.isLt]

theorem finToDeBruijnBits_deBruijnBitsToFin {N : ℕ} (hN : 0 < N)
    (v : ZMod N → ZMod 2) :
    finToDeBruijnBits hN (deBruijnBitsToFin v) = v := by
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  funext q
  simp only [finToDeBruijnBits, deBruijnBitsToFin]
  have hq : ((deBruijnIndexFin hN q).1 : ZMod N) = q := by
    apply ZMod.val_injective N
    simp [deBruijnIndexFin]
  rw [hq]

/-- The layer-`i` de Bruijn coordinates of a wrapped node `v`: the bit string
`q ↦ v (q + i)`, indexed by `ZMod N`. -/
def deBruijnLayerCoordinate {N : ℕ} (hN : 0 < N) (i : ℕ)
    (v : Fin N → ZMod 2) : ZMod N → ZMod 2 :=
  fun q => finToDeBruijnBits hN v (q + (i : ZMod N))

/-- The ordinary de Bruijn `0`-neighbor of `v : ZMod N → ZMod 2`: the cyclic shift `q ↦ v (q + 1)`.
-/
def ordinaryDeBruijnNeighborZero {N : ℕ}
    (v : ZMod N → ZMod 2) : ZMod N → ZMod 2 :=
  fun q => v (q + 1)

/-- The ordinary de Bruijn `1`-neighbor of `v`: the cyclic shift `q ↦ v (q + 1)` with its last bit
(at index `-1`) flipped. -/
def ordinaryDeBruijnNeighborOne {N : ℕ}
    (v : ZMod N → ZMod 2) : ZMod N → ZMod 2 :=
  Function.update (ordinaryDeBruijnNeighborZero v) (-1)
    (ordinaryDeBruijnNeighborZero v (-1) + 1)

/-- The ordinary de Bruijn neighbor of `v` along the edge labelled `branch`
(`ordinaryDeBruijnNeighborOne` for `true`, `ordinaryDeBruijnNeighborZero` for `false`). -/
def ordinaryDeBruijnNeighbor {N : ℕ} (branch : Bool)
    (v : ZMod N → ZMod 2) : ZMod N → ZMod 2 :=
  if branch then ordinaryDeBruijnNeighborOne v
  else ordinaryDeBruijnNeighborZero v

theorem deBruijnLayerCoordinate_wrappedNeighborZero {N : ℕ} (hN : 0 < N)
    (i : ℕ) (v : Fin N → ZMod 2) (q : ZMod N) :
    deBruijnLayerCoordinate hN (i + 1)
        (wrappedDeBruijnNeighborZero v) q =
      ordinaryDeBruijnNeighborZero (deBruijnLayerCoordinate hN i v) q := by
  simp only [deBruijnLayerCoordinate, finToDeBruijnBits,
    ordinaryDeBruijnNeighborZero, wrappedDeBruijnNeighborZero]
  have hcoord :
      q + ((i + 1 : ℕ) : ZMod N) = (q + 1) + (i : ZMod N) := by
    norm_num
    ring
  rw [hcoord]

theorem deBruijnLayerCoordinate_wrappedNeighborOne {N : ℕ} (hN : 0 < N)
    (i : ℕ) (v : Fin N → ZMod 2) (q : ZMod N) :
    deBruijnLayerCoordinate hN (i + 1)
        (wrappedDeBruijnNeighborOne hN i v) q =
      ordinaryDeBruijnNeighborOne (deBruijnLayerCoordinate hN i v) q := by
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  by_cases hq : q = -1
  · subst q
    simp only [deBruijnLayerCoordinate, finToDeBruijnBits,
      ordinaryDeBruijnNeighborOne, ordinaryDeBruijnNeighborZero,
      Function.update_self, Nat.cast_add, Nat.cast_one]
    have hcoord : (-1 : ZMod N) + ((i : ZMod N) + 1) = (i : ZMod N) := by
      ring
    have hcoordR : (-1 : ZMod N) + 1 + (i : ZMod N) = (i : ZMod N) := by
      ring
    rw [hcoord, hcoordR]
    rw [deBruijnIndexFin_natCast hN i]
    simp only [wrappedDeBruijnNeighborOne]
    have hidx :
        (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N) = deBruijnFinIndex hN i := by
      rfl
    rw [hidx]
    simp only [Function.update_self]
  · simp only [deBruijnLayerCoordinate, finToDeBruijnBits,
      ordinaryDeBruijnNeighborOne, ordinaryDeBruijnNeighborZero,
      Function.update_of_ne hq, Nat.cast_add, Nat.cast_one]
    have hne :
        q + ((i : ZMod N) + 1) ≠ (i : ZMod N) := by
      intro heq
      apply hq
      have hcancel :
          q + ((i : ZMod N) + 1) = -1 + ((i : ZMod N) + 1) := by
        rw [heq]
        ring
      exact add_right_cancel hcancel
    have hneFin :
        deBruijnIndexFin hN (q + ((i : ZMod N) + 1)) ≠
          deBruijnFinIndex hN i := by
      intro heq
      apply hne
      have hv := congrArg Fin.val heq
      apply ZMod.val_injective N
      simpa [deBruijnIndexFin, deBruijnFinIndex] using hv
    simp only [wrappedDeBruijnNeighborOne]
    have hneFin' :
        deBruijnIndexFin hN (q + ((i : ZMod N) + 1)) ≠
          (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N) := by
      simpa [deBruijnFinIndex] using hneFin
    rw [Function.update_of_ne hneFin']
    have hcoord :
        q + ((i : ZMod N) + 1) = (q + 1) + (i : ZMod N) := by
      ring
    rw [hcoord]

/-- The layer coordinates intertwine the wrapped and the ordinary de Bruijn neighbors: the
layer-`(i + 1)` coordinates of the wrapped neighbor of `v` along `branch` are the ordinary
de Bruijn neighbor along `branch` of the layer-`i` coordinates of `v`. -/
theorem deBruijnLayerCoordinate_wrappedNeighbor {N : ℕ} (hN : 0 < N)
    (i : ℕ) (branch : Bool) (v : Fin N → ZMod 2) (q : ZMod N) :
    deBruijnLayerCoordinate hN (i + 1)
        (if branch then wrappedDeBruijnNeighborOne hN i v
        else wrappedDeBruijnNeighborZero v) q =
      ordinaryDeBruijnNeighbor branch
        (deBruijnLayerCoordinate hN i v) q := by
  cases branch
  · exact deBruijnLayerCoordinate_wrappedNeighborZero hN i v q
  · exact deBruijnLayerCoordinate_wrappedNeighborOne hN i v q

end

end
end PCP.BGHSV04
