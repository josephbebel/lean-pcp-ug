import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.BinaryField.OuterModulusSearch
import Mathlib.Tactic

/-!
# Capacity bounds for the Harsha–Sudan parameters

Under the numerical side conditions of the parameter schedule, the grid and the node set fit the
field: the grid of `L³` points embeds in the outer field of size `2^{e·u}`
(`selectedHSGridCapacity`), and the number of `GapPCS` queries is at most `(L³)^scale`, the number
of nodes of the product grid (`selectedHSQueryCapacity`). `sourceHSControlProgram_capacity`
states both bounds for the grid size and query count stored in the control word
`sourceHSControlProgram`.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- If `L ≥ 2`, `scale ≥ 2`, `scale · ⌈log₂ L⌉ ≤ e` and `scale + 9 + c₁ ≤ scale · u`, then
`L³ < 2^{e·u}`. -/
theorem selectedHSGridCapacity (L scale c₁ e u : ℕ)
    (hL : 2 ≤ L) (hscale : 2 ≤ scale)
    (heScale : scale * Nat.clog 2 L ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u) :
    L ^ 3 < 2 ^ (e * u) := by
  have hbase : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by norm_num) L
  have hexponent : Nat.clog 2 L * (scale + 9 + c₁) ≤ e * u := by
    calc
      Nat.clog 2 L * (scale + 9 + c₁) ≤
          Nat.clog 2 L * (scale * u) :=
        Nat.mul_le_mul_left _ houterTarget
      _ = (scale * Nat.clog 2 L) * u := by ring
      _ ≤ e * u := Nat.mul_le_mul_right u heScale
  have houter : L ^ (scale + 9 + c₁) ≤ 2 ^ (e * u) := by
    calc
      L ^ (scale + 9 + c₁) ≤
          (2 ^ Nat.clog 2 L) ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_left hbase _
      _ = 2 ^ (Nat.clog 2 L * (scale + 9 + c₁)) := by rw [pow_mul]
      _ ≤ 2 ^ (e * u) :=
        Nat.pow_le_pow_right (by norm_num) hexponent
  have hexp : 3 < scale + 9 + c₁ := by omega
  exact (Nat.pow_lt_pow_right hL hexp).trans_le houter

/-- If `L` is large compared with `2^{scale+1}` (`hlarge`), `mm ≤ L` and
`2^e ≤ 2^{scale+1} L^scale`, then `gapPCSQueryCount (mm + 2) (2^e) ≤ (L³)^scale`. -/
theorem selectedHSQueryCapacity (L scale cpsi mm e : ℕ)
    (hL : 2 ≤ L) (hscale : 2 ≤ scale)
    (hlarge : max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤ L)
    (hmm : mm ≤ L)
    (hinnerPower : 2 ^ e ≤ 2 ^ (scale + 1) * L ^ scale) :
    gapPCSQueryCount (mm + 2) (2 ^ e) ≤ (L ^ 3) ^ scale := by
  have hcoef : 2 * 2 ^ (scale + 1) + 2 ≤ L := by
    have hc0 : 2 ≤ 2 * (cpsi + 1) := by omega
    have hc : 2 * 2 ^ (scale + 1) + 2 ≤
        2 * (cpsi + 1) * 2 ^ (scale + 1) + 2 := by
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right (2 ^ (scale + 1)) hc0) 2
    exact hc.trans ((Nat.le_max_right _ _).trans hlarge)
  have hmm2 : mm + 2 ≤ 2 * L := by omega
  have hmm11 : mm + 11 ≤ 2 * L := by omega
  have hmain : (mm + 2) * 2 ^ e ≤
      (2 * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
    calc
      (mm + 2) * 2 ^ e ≤ (2 * L) * (2 ^ (scale + 1) * L ^ scale) :=
        Nat.mul_le_mul hmm2 hinnerPower
      _ = (2 * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
        rw [pow_succ']
        ring
  have htail : mm + 11 ≤ 2 * L ^ (scale + 1) := by
    calc
      mm + 11 ≤ 2 * L := hmm11
      _ ≤ 2 * L ^ (scale + 1) := Nat.mul_le_mul_left 2 (by
        calc
          L = L ^ 1 := by simp
          _ ≤ L ^ (scale + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have hbudget : gapPCSQueryCount (mm + 2) (2 ^ e) ≤
      L ^ (scale + 3) := by
    calc
      gapPCSQueryCount (mm + 2) (2 ^ e) =
          (mm + 2) * 2 ^ e + (mm + 11) := by
        simp [gapPCSQueryCount]
        ring
      _ ≤ (2 * 2 ^ (scale + 1) + 2) * L ^ (scale + 1) := by nlinarith
      _ ≤ L * L ^ (scale + 1) := Nat.mul_le_mul_right _ hcoef
      _ = L ^ (scale + 2) := by rw [pow_succ']; ring
      _ ≤ L ^ (scale + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    gapPCSQueryCount (mm + 2) (2 ^ e) ≤ L ^ (scale + 3) := hbudget
    _ ≤ L ^ (3 * scale) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (L ^ 3) ^ scale := by rw [pow_mul]

/-- For the control word of a source satisfying the side conditions, the grid size `N` satisfies
`0 < N < 2^{e·u}`, and the query count is at most `N ^ scale`. -/
theorem sourceHSControlProgram_capacity
    (C scale cpsi c₁ u : ℕ) (source : List Bool)
    (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hlarge : max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmm : (sourceMMProgram C scale (sourceSizeRuler source)).length ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hinnerPower :
      2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
        2 ^ (scale + 1) *
          (Nat.clog 2
            (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (heScale : scale * Nat.clog 2
      (Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ≤
        (sourceEProgram C scale (sourceSizeRuler source)).length)
    (houterTarget : scale + 9 + c₁ ≤ scale * u) :
    let ctrl := sourceHSControlProgram C scale source
    0 < (wirePairPrefix (wirePairSuffix ctrl)).length ∧
      (wirePairPrefix (wirePairSuffix ctrl)).length <
        2 ^ ((sourceEProgram C scale (sourceSizeRuler source)).length * u) ∧
      (wirePairSuffix (wirePairSuffix ctrl)).length ≤
        (wirePairPrefix (wirePairSuffix ctrl)).length ^ scale := by
  dsimp only
  let L := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
  let mm := (sourceMMProgram C scale (sourceSizeRuler source)).length
  let e := (sourceEProgram C scale (sourceSizeRuler source)).length
  have hcard := sourceHSInnerCardRuler_replicate C scale source hinnerPower
  have hN : (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
      L ^ 3 := by
    simp [sourceHSControlProgram, sourceHSGridRuler, L]
  have hk : (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length =
      gapPCSQueryCount (mm + 2) (2 ^ e) := by
    simp [sourceHSControlProgram, sourceHSQueryRuler, hcard, mm, e]
  rw [hN, hk]
  constructor
  · positivity
  constructor
  · exact selectedHSGridCapacity L scale c₁ e u hL hscale heScale houterTarget
  · exact selectedHSQueryCapacity L scale cpsi mm e hL hscale
      hlarge hmm hinnerPower

/-- The selected grid is nonempty and embeds in the Frontier outer field. -/
theorem frontierHSControl_grid_bounds (C scale c₁ u : ℕ) (source : List Bool)
    (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ≤
        (sourceEProgram C scale (sourceSizeRuler source)).length)
    (houterTarget : scale + 9 + c₁ ≤ scale * u) :
    0 < (frontierHSControl C scale source).2.1 ∧
      (frontierHSControl C scale source).2.1 <
        2 ^ (frontierSourceModuli C scale u source).1.length := by
  let L := Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
  have hgrid : (frontierHSControl C scale source).2.1 = L ^ 3 := by
    simp only [frontierHSControl, frontierTotalSourceSize_eq_decode, L]
  rw [hgrid, frontierSourceModuli_outer_length, Nat.mul_comm u]
  exact ⟨pow_pos (by omega) _, selectedHSGridCapacity L scale c₁ _ u hL hscale heScale houterTarget⟩

end
end PCP.HarshaSudan
