import Grassmann.Pseudorandom.Eq30.Diagonal.CleanRowPullbacks
import Grassmann.Pseudorandom.Theorem215.Reindexing.K3StaticPairFubiniDisintegration

/-!
# The `K1` source map on the first-row role blocks

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. The `K1` source rows of basis (26) are the seven role blocks
`W,Y,D,Q,N,P,T` of the first term of equation (30) (`termOneD1FirstRoleIndexEquiv`). The `K1`
source map puts role values into the last rows of the first row's layout and is zero on the
prefix and static-tail rows (`m1K1SourceAction_roleIndex`); consequently the first restricted
factor, reindexed by the role coordinates, is the zoom-level table with the prefix and static
tail fixed by the static assignment (`firstRestrictedFactor_roleIndex`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The index type of the role blocks `W,Y,D` (sizes `sigma1, sigma2, d0Right`) followed by
`Q,N,P,T` (sizes `psi7a, delta1, phi5, phi6`) of the first row. -/
abbrev TermOneD1FirstRoleIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
      data.HN.carriers.d0Right) +
    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
      data.HN.carriers.phi5 + data.HN.carriers.phi6))

/-- The identification of the `K1` source indices `FirstLiveSource` with the role blocks
`TermOneD1FirstRoleIndex`, in the order `W,Y,D,Q,N,P,T`. -/
noncomputable def termOneD1FirstRoleIndexEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    MainTheorem.Eq30.FirstLiveSource data ≃
      TermOneD1FirstRoleIndex data := by
  let e := termOneFirstRowK1TailEquiv
    (sigma1 := data.HN.carriers.sigma1)
    (sigma2 := data.HN.carriers.sigma2)
    (phi5 := data.HN.carriers.phi5)
    (phi6 := data.HN.carriers.phi6)
    (psi7a := data.HN.carriers.psi7a)
    (d0Right := data.HN.carriers.d0Right)
    (delta1 := data.HN.carriers.delta1)
  exact e.trans (finCongr (by omega))

/-- Applying the `K1` source map to role values gives the tuple that is zero on the prefix and
static-tail rows and equals the role values on the remaining rows. -/
theorem m1K1SourceAction_roleIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (roleValues : TermOneD1FirstRoleIndex data → V) :
    tupleLinearMapAction data.m1K1SourceMap
        (fun source => roleValues (termOneD1FirstRoleIndexEquiv data source)) =
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append 0 (Fin.append 0 roleValues)) := by
  classical
  rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow]
  let e := termOneD1FirstRoleIndexEquiv data
  have hrho : data.m1FirstRowK1SourceRow =
      fun source => Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.natAdd (termOneD1PrefixStaticTailLength data) (e source)) := by
    funext source
    apply Fin.ext
    rw [Basis26.NormalForm.m1FirstRowK1SourceRow_apply]
    have heval : (e source).val = termOneFirstRowK1TailOffset source := by
      simp [e, termOneD1FirstRoleIndexEquiv]
    change idx.1 -
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right + data.HN.carriers.psi7a +
            data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6) + termOneFirstRowK1TailOffset source =
        termOneD1PrefixStaticTailLength data + (e source).val
    rw [heval]
    have hlayout := termOneD1PrefixStaticTail_add_liveRoleLength data
    omega
  have hraw := tupleLinearMapAction_funLeft_cast_natAdd_equiv
    (termOneD1PrefixStaticTailLength data)
    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
        data.HN.carriers.d0Right) +
      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
        data.HN.carriers.phi5 + data.HN.carriers.phi6))
    idx.1 (termOneD1PrefixStaticTail_add_liveRoleLength data) e
    (fun source => roleValues (e source))
  rw [hrho]
  calc
    tupleLinearMapAction
        (LinearMap.funLeft F2 F2
          (fun source =>
            Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
              (Fin.natAdd (termOneD1PrefixStaticTailLength data) (e source))))
        (fun source => roleValues (e source)) =
      finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.append 0 roleValues) := by
          simpa [e] using hraw
    _ = finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append 0 (Fin.append 0 roleValues)) := by
          apply (finTupleCastEquiv
            (termOneD1PrefixStaticTail_add_liveRoleLength data)).symm.injective
          ext j
          simp only [finTupleCastEquiv]
          have hassoc := congr_fun
            (Fin.append_assoc
              (0 : Fin (termOneD1PrefixLength data) → V)
              (0 : Fin (data.HN.carriers.r13 +
                data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.v +
                data.HN.carriers.gammaBar) → V)
              roleValues) j
          have hzero : Fin.append
              (0 : Fin (termOneD1PrefixLength data) → V)
              (0 : Fin (data.HN.carriers.r13 +
                data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.v +
                data.HN.carriers.gammaBar) → V) = 0 := by
            funext k
            exact Fin.addCases (fun i => by simp [Fin.append])
              (fun i => by simp [Fin.append]) k
          rw [hzero] at hassoc
          simpa [termOneD1PrefixStaticTailLength, finTupleCast, Fin.append]
            using hassoc

/-- The first restricted factor at a static assignment `static`, evaluated on role values, is the
zoom-level table at the tuple whose prefix and static-tail rows are read from `static` and whose
remaining rows are the role values. -/
theorem firstRestrictedFactor_roleIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (roleValues : TermOneD1FirstRoleIndex data → V) :
    MainTheorem.Eq30.firstRestrictedFactor data F static
        (fun source =>
          roleValues (termOneD1FirstRoleIndexEquiv data source)) =
      theorem213ZoomLevelTable F idx
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append (termOneD1StaticSourceLayout data static).1.1
            (Fin.append (termOneD1StaticSourceLayout data static).1.2
              roleValues))) := by
  classical
  unfold MainTheorem.Eq30.firstRestrictedFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  change tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static +
      tupleLinearMapAction data.m1K1SourceMap
        (fun source =>
          roleValues (termOneD1FirstRoleIndexEquiv data source)) = _
  rw [m1K1SourceAction_roleIndex data roleValues]
  rw [← termOneD1LayoutFrequency_staticSourceLayout data static]
  obtain ⟨hshared, hleft⟩ :=
    termOneD1StaticSourceLayout_role_eq_zero data static
  unfold termOneD1LayoutFrequency
  rw [hshared, hleft]
  have hzeroShared :
      termOneSharedTail (termOneD1ZeroShared (V := V) data) = 0 := by
    funext j
    refine Fin.addCases ?_ (fun i => by
      simp [termOneSharedTail, termOneD1ZeroShared, Fin.append]) j
    intro j'
    exact Fin.addCases
      (fun i => by simp [termOneSharedTail, termOneD1ZeroShared, Fin.append])
      (fun i => by simp [termOneSharedTail, termOneD1ZeroShared, Fin.append]) j'
  have hzeroLeft :
      termOneLeftTail (termOneD1ZeroLeft (V := V) data) = 0 := by
    funext j
    refine Fin.addCases ?_ (fun i => by
      simp [termOneLeftTail, termOneD1ZeroLeft, Fin.append]) j
    intro j'
    refine Fin.addCases ?_ (fun i => by
      simp [termOneLeftTail, termOneD1ZeroLeft, Fin.append]) j'
    intro j''
    exact Fin.addCases
      (fun i => by simp [termOneLeftTail, termOneD1ZeroLeft, Fin.append])
      (fun i => by simp [termOneLeftTail, termOneD1ZeroLeft, Fin.append]) j''
  funext k
  unfold termOneRankLayoutFrequency
  rw [hzeroShared, hzeroLeft]
  have hzeroRole : Fin.append
      (0 : Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
        data.HN.carriers.d0Right) → V)
      (0 : Fin (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
        data.HN.carriers.phi5 + data.HN.carriers.phi6) → V) = 0 := by
    funext j
    exact Fin.addCases (fun i => by simp [Fin.append])
      (fun i => by simp [Fin.append]) j
  rw [hzeroRole]
  simp only [finTupleCast]
  let k' := Fin.cast (termOnePrefixRankLayout_data data).symm k
  change
    Fin.append (termOneD1StaticSourceLayout data static).1.1
          (Fin.append (termOneD1StaticSourceLayout data static).1.2 0) k' +
        Fin.append 0 (Fin.append 0 roleValues) k' =
      Fin.append (termOneD1StaticSourceLayout data static).1.1
        (Fin.append (termOneD1StaticSourceLayout data static).1.2 roleValues) k'
  refine Fin.addCases ?_ ?_ k'
  · intro pref
    simp [Fin.append]
  · intro rest
    refine Fin.addCases ?_ ?_ rest
    · intro tail
      simp [Fin.append]
    · intro role
      simp [Fin.append]

end Grassmann.Pseudorandom
