import Grassmann.Pseudorandom.Basis26.FirstRow.Display
import Grassmann.Pseudorandom.Eq30.StaticPQ.Shear

/-!
# Static P/Q coefficient identities

Two coefficient identities for §7 of Khot–Minzer–Safra (ECCC TR18-006), stated for the coefficient
map `reprCoeffMapFun` of the basis-(26) normal form: the first row (`M1`, index `0`) has zero
coefficient at every static `Q` copy, and the third row (`M3`, index `2`) has equal coefficients
at the `P` and `Q` copies of each static private slot.
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- The first row's coefficient map vanishes at every static private `Q` copy. -/
theorem Basis26.NormalForm.reprCoeffMapFun_zero_staticPrivateQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (T : Fin i → F2)
    (slot : CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2) :
    data.reprCoeffMapFun 0 T
        (data.blockSplitEquiv.symm (Sum.inl
          (cleanKStaticPrivateQIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b slot))) = 0 := by
  exact data.m1StaticPrivateQCopiesZero T slot

/-- The third row's coefficient map takes equal values at the `P` and `Q` copies of each static
private slot. -/
theorem Basis26.NormalForm.reprCoeffMapFun_two_staticPrivatePQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (T : Fin i → F2)
    (slot : CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2) :
    data.reprCoeffMapFun 2 T
        (data.blockSplitEquiv.symm (Sum.inl
          (cleanKStaticPrivatePIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b slot))) =
      data.reprCoeffMapFun 2 T
        (data.blockSplitEquiv.symm (Sum.inl
          (cleanKStaticPrivateQIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b slot))) := by
  exact data.m3MatchedStaticPQCopies T slot

end


end Grassmann.Pseudorandom
