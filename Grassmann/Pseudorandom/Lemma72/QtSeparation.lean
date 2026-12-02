import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.QuotientRows

/-!
# TR18-006 Lemma 7.2: separating the private `Qt` rows

This file identifies the `Qt` rows of the equation-(26) basis with the contiguous
static Fourier-tail source block used in the signed disintegration of the D1 part of Term1,
and shows that the M1 `Qt` readout on the static-tail source embedding is the contiguous
`Qt` tuple (`Basis26.NormalForm.m1PhysicalQtSourceMap_staticTailSourceMap`).
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The reindexing of the first-row `Qt` index type of basis (26) as the contiguous
static-tail index `Fin (r13 + ⋯)`. It is `firstInputQtEquiv` followed by the cast along the
count identity `r13 = n2`. -/
noncomputable def Basis26.NormalForm.termOneD1QtTailEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar ≃
      Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) :=
  firstInputQtEquiv.trans (finCongr (by rw [data.HN.carriers.r13_eq_n2]))

/-- The map sending a first-row `Qt` slot to its position in the static-tail index
(the equivalence `termOneD1QtTailEquiv`); its value is `firstInputQtOffset`. -/
abbrev Basis26.NormalForm.termOneD1QtTailIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  data.termOneD1QtTailEquiv

@[simp] theorem Basis26.NormalForm.termOneD1QtTailIndex_val
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    (data.termOneD1QtTailIndex q : ℕ) = firstInputQtOffset q := by
  simp [Basis26.NormalForm.termOneD1QtTailEquiv]

/-- On the paper's static-tail source embedding, the physical M1 `Qt`
readout is exactly the contiguous `Qt` tuple, reindexed from the six private
blocks into paper order. -/
theorem Basis26.NormalForm.m1PhysicalQtSourceMap_staticTailSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (tail : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → F2) :
    data.m1PhysicalQtSourceMap (termOneD1StaticTailSourceMap data tail) =
      fun q => tail (data.termOneD1QtTailIndex q) := by
  rw [data.m1PhysicalQtSourceMap_eq_funLeft]
  funext q
  rw [LinearMap.funLeft_apply]
  change finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
      (Fin.append (Fin.append 0 tail) 0)
        (data.m1FirstRowPhysicalQtSourceRow q) =
    tail (data.termOneD1QtTailIndex q)
  rw [finTupleCast_apply]
  have hidx :
      Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm
          (data.m1FirstRowPhysicalQtSourceRow q) =
        Fin.castAdd
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6))
          (Fin.natAdd (termOneD1PrefixLength data)
            (data.termOneD1QtTailIndex q)) := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.natAdd]
    rw [data.m1FirstRowPhysicalQtSourceRow_val]
    rw [data.termOneD1QtTailIndex_val]
    dsimp only [termOneD1PrefixLength]
    rw [data.HN.carriers.r13_eq_n2]
    omega
  rw [hidx]
  simp [Fin.append]

end

end Grassmann.Pseudorandom
