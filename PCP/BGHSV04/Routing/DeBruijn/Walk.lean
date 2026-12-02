import PCP.BGHSV04.Routing.DeBruijn.Bridge
import PCP.BGHSV04.Routing.PacketPath

/-!
# Transport of wrapped de Bruijn walks (§6.1)

The routing proof is most naturally written in the shift-and-append coordinates of an ordinary
binary de Bruijn network, while the wrapped graph used by Structured-CktSAT toggles the bit
selected by the current layer. This file extends the single-edge identity
`deBruijnLayerCoordinate_wrappedNeighbor` to walks by induction on the length: a walk of length
`s ≤ 5N` in the wrapped graph with `5N` layers, started in layer `0`, maps in layer-`s` coordinates
to the ordinary de Bruijn walk with the same edge labels (`deBruijnLayerCoordinate_wrappedWalk`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The walk in the ordinary de Bruijn network from `start` that takes the edge labelled
`branch s` at step `s`; its value at `s` is the node reached after `s` steps. -/
def ordinaryDeBruijnWalk {N : ℕ} (hN : 0 < N)
    (start : ZMod N → ZMod 2) (branch : ℕ → Bool) : ℕ → (ZMod N → ZMod 2)
  | 0 => start
  | s + 1 =>
      ordinaryDeBruijnNeighbor (branch s)
        (ordinaryDeBruijnWalk hN start branch s)

/-- For `s ≤ 5N`, the layer-`s` coordinates of the node reached after `s` steps of the wrapped
de Bruijn walk from `(0, source)` equal the node reached after `s` steps of the ordinary
de Bruijn walk from `finToDeBruijnBits source` with the same labels. -/
theorem deBruijnLayerCoordinate_wrappedWalk {N : ℕ} (hN : 0 < N)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool) (s : ℕ)
    (hs : s ≤ 5 * N) :
    deBruijnLayerCoordinate hN s
        (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
          (⟨0, by omega⟩, source) branch s).2 =
      ordinaryDeBruijnWalk hN (finToDeBruijnBits hN source) branch s := by
  induction s with
  | zero =>
      funext q
      simp [wrappedDeBruijnWalk, deBruijnLayerCoordinate,
        ordinaryDeBruijnWalk, finToDeBruijnBits]
  | succ s ih =>
      have hslt : s < 5 * N := by omega
      simp only [wrappedDeBruijnWalk, ordinaryDeBruijnWalk]
      cases hbranch : branch s with
      | false =>
          simp only [wrappedDeBruijnNeighbor, Bool.false_eq_true,
            ↓reduceIte, ordinaryDeBruijnNeighbor]
          calc
            deBruijnLayerCoordinate hN (s + 1)
                (wrappedDeBruijnNeighborZero
                  (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                    (⟨0, by omega⟩, source) branch s).2) =
                ordinaryDeBruijnNeighborZero
                  (deBruijnLayerCoordinate hN s
                    (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                      (⟨0, by omega⟩, source) branch s).2) := by
                funext q
                exact deBruijnLayerCoordinate_wrappedNeighborZero hN s
                  (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                    (⟨0, by omega⟩, source) branch s).2 q
            _ = ordinaryDeBruijnNeighborZero
                (ordinaryDeBruijnWalk hN (finToDeBruijnBits hN source)
                  branch s) := by rw [ih hslt.le]
      | true =>
          simp only [wrappedDeBruijnNeighbor, ↓reduceIte,
            ordinaryDeBruijnNeighbor]
          have hlayer :
              (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                (⟨0, by omega⟩, source) branch s).1 =
                ⟨s, by omega⟩ := by
            rw [wrappedDeBruijnWalk_layer]
            apply Fin.ext
            simp only [Nat.zero_add]
            exact Nat.mod_eq_of_lt hslt
          rw [hlayer]
          calc
            deBruijnLayerCoordinate hN (s + 1)
                (wrappedDeBruijnNeighborOne hN s
                  (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                    (⟨0, by omega⟩, source) branch s).2) =
                ordinaryDeBruijnNeighborOne
                (deBruijnLayerCoordinate hN s
                    (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                      (⟨0, by omega⟩, source) branch s).2) := by
                funext q
                exact deBruijnLayerCoordinate_wrappedNeighborOne hN s
                  (wrappedDeBruijnWalk (N := N) (l := 5 * N) hN (by omega)
                    (⟨0, by omega⟩, source) branch s).2 q
            _ = ordinaryDeBruijnNeighborOne
                (ordinaryDeBruijnWalk hN (finToDeBruijnBits hN source)
                  branch s) := by rw [ih hslt.le]

end

end
end PCP.BGHSV04
