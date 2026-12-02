import PCP.ABSSW.Section7.GraphEncoding

/-!
# Embedding the input graph into the Section 7 grid

When `n ≤ |H|^m`, the vertices of an `n`-vertex input graph embed into the grid `H^m` of
Section 7. With this embedding, the soundness theorem for the corrected Algorithm 8 applies to
any non-three-colourable graph on `Fin n`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- An enumeration of the grid `H^m` by `Fin (|H|^m)`. -/
noncomputable def section7GridEquivFin {m : ℕ} [DecidableEq F]
    (H : Finset F) :
    (Fin m → H) ≃ Fin (H.card ^ m) := by
  let e : (Fin m → H) ≃ Fin (Fintype.card (Fin m → H)) := Fintype.equivFin _
  exact e.trans (Fin.castOrderIso (by simp)).toEquiv

/-- The embedding of `Fin n` into the grid `H^m` given by `n ≤ |H|^m`: the first `n` points of
the enumeration `section7GridEquivFin`. -/
noncomputable def section7VertexEmbedding {m n : ℕ} [DecidableEq F]
    (H : Finset F) (hn : n ≤ H.card ^ m) : Fin n ↪ (Fin m → H) :=
  (Fin.castLEEmb hn).trans (section7GridEquivFin H).symm.toEmbedding

/-- Section 7 soundness: if `G` on `Fin n` is not three-colourable, `n ≤ |H|^m`, the field-size
and degree conditions hold, and the oracle's edge indicator encodes `G` through
`section7VertexEmbedding`, then there is `gamma > 0` below the global rejection rate
`D.finiteGlobalRate` of the corrected Algorithm 8. -/
theorem exists_pos_algorithm8Corrected_globalRate_lt_of_not_graphColorable_of_card
    {m m1 c d t n : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n ≤ H.card ^ m)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hindicator : D.edgeIndicator = section7EdgeIndicator H G (section7VertexEmbedding H hn))
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (2 * H.card * m + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F)
    (hnotColorable : ¬ G.Colorable 3) :
    ∃ gamma : ℝ, 0 < gamma ∧ gamma < D.finiteGlobalRate H basis zeta := by
  exact exists_pos_algorithm8Corrected_globalRate_lt_of_not_graphColorable
    hcEven hzeta homega hone hroom hfield H hH basis G
    (section7VertexEmbedding H hn) D hindicator hc hcm hd htabfield hcard hnotColorable

end

end
end PCP.ABSSW
