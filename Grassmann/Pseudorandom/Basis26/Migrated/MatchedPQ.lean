import Grassmann.Pseudorandom.Basis26.AmbientIndexTransport
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PrivateStaticSupport
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PrivateLiveSupport
import Grassmann.Pseudorandom.Basis26.Slot.M1Containment
import Grassmann.Pseudorandom.Basis26.FirstRow.SelectedIndices
import Grassmann.Pseudorandom.Eq29.FirstRow.Layout

/-!
# The basis-(26) matched `P/Q` read-offs

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5 (which use Lemmas
A.2 and A.3 of Appendix A).

A *private block* is one of the index sets on which both a `p` and a `q` coordinate occur:
the live blocks `Δ₀'`, `Δ₀''`, `Δ₁` (in the `K` variables of the §7 split) and the static blocks
`Δ_[2:m]`, `Ω₁`, `Ω₂`; its `P` and `Q` copies are the coordinates `p_j` and `q_j`.

When `Basis26.NormalForm.form18Basis` is `migratedForm18Basis` (basis (26) reindexed by the
form-(18) variable names), the form-(18) facts

* `Basis26.thirdRow_repr_matchedPQ_of_routes`, and
* `Basis26.thirdRow_repr_matchedStaticPQ_of_routes`

need basis-(26) analogues: the basis-(26) representation of an `M₃` row takes equal values on
the `P` and `Q` copies of a private block.

This file proves both halves. The index half: the index transports
`Basis26.NormalForm.staticIndexTransport` / `liveIndexTransport` send every
`blockSplitEquiv`-named `P`/`Q` copy to the corresponding basis-(26) `P`/`Q` copy, with the same
underlying slot. The geometric half (`thirdRow_privateP_eq_privateQ`, `thirdRow_livePQ_eq`) is
stated in basis-(26) coordinates, where the paper's `p+q` structure is visible. The last section
restates the `M₃` and `M₁` fields of `Basis26.NormalForm` for `migratedForm18Basis`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Relabelling the private `P`/`Q` static slots along count equalities -/

/-- The relabelling of a private static `P/Q` slot along count equalities. -/
def cleanKStaticPrivatePQIndexCongr
    {deltaTail omega1 omega2 deltaTail' omega1' omega2' : ℕ}
    (hdt : deltaTail = deltaTail') (ho1 : omega1 = omega1')
    (ho2 : omega2 = omega2') :
    CleanKStaticPrivatePQIndex deltaTail omega1 omega2 ≃
      CleanKStaticPrivatePQIndex deltaTail' omega1' omega2' :=
  Equiv.sumCongr (Equiv.sumCongr (finCongr hdt) (finCongr ho1)) (finCongr ho2)

/-- A count `Equiv.cast` of the static index type `CleanKAmbientStaticIndex` sends the `P`
copy of a private slot to the `P` copy of the relabelled slot. -/
theorem cleanKAmbientStaticIndex_cast_privateP
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ}
    {g' rRows' v' deltaTail' omega1' omega2' w' psi7b' : ℕ}
    (hg : g = g') (hr : rRows = rRows') (hv : v = v')
    (hdt : deltaTail = deltaTail') (ho1 : omega1 = omega1')
    (ho2 : omega2 = omega2') (hw : w = w') (hpb : psi7b = psi7b')
    (h :
      CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b =
        CleanKAmbientStaticIndex g' rRows' v' deltaTail' omega1' omega2' gamma
          gammaBar w' psi7b')
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Equiv.cast h
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      cleanKStaticPrivatePIndex g' rRows' v' deltaTail' omega1' omega2' gamma
        gammaBar w' psi7b' (cleanKStaticPrivatePQIndexCongr hdt ho1 ho2 slot) := by
  subst hg; subst hr; subst hv; subst hdt; subst ho1; subst ho2; subst hw
  subst hpb
  rcases slot with (j | j) | j <;> rfl

/-- The `Q` counterpart of `cleanKAmbientStaticIndex_cast_privateP`. -/
theorem cleanKAmbientStaticIndex_cast_privateQ
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ}
    {g' rRows' v' deltaTail' omega1' omega2' w' psi7b' : ℕ}
    (hg : g = g') (hr : rRows = rRows') (hv : v = v')
    (hdt : deltaTail = deltaTail') (ho1 : omega1 = omega1')
    (ho2 : omega2 = omega2') (hw : w = w') (hpb : psi7b = psi7b')
    (h :
      CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b =
        CleanKAmbientStaticIndex g' rRows' v' deltaTail' omega1' omega2' gamma
          gammaBar w' psi7b')
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Equiv.cast h
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      cleanKStaticPrivateQIndex g' rRows' v' deltaTail' omega1' omega2' gamma
        gammaBar w' psi7b' (cleanKStaticPrivatePQIndexCongr hdt ho1 ho2 slot) := by
  subst hg; subst hr; subst hv; subst hdt; subst ho1; subst ho2; subst hw
  subst hpb
  rcases slot with (j | j) | j <;> rfl

/-- The pure-left rebalancing (the relabelling that changes the `Γ`/`Γ̄` split of the `u`
coordinates) does not touch the private static blocks (`P`). -/
theorem cleanKAmbientStaticIndexPureLeftCongr_privateP
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w
      psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKAmbientStaticIndexPureLeftCongr g rRows v deltaTail omega1 omega2
        gamma gammaBar gamma' gammaBar' w psi7b e
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma'
        gammaBar' w psi7b slot := by
  rcases slot with (j | j) | j <;> rfl

/-- The pure-left rebalancing does not touch the private static blocks (`Q`). -/
theorem cleanKAmbientStaticIndexPureLeftCongr_privateQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w
      psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKAmbientStaticIndexPureLeftCongr g rRows v deltaTail omega1 omega2
        gamma gammaBar gamma' gammaBar' w psi7b e
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma'
        gammaBar' w psi7b slot := by
  rcases slot with (j | j) | j <;> rfl

/-! ### The static index transport of a `Basis26.NormalForm` -/

/-- The relabelling of private static `P/Q` slots determined by a `Basis26.NormalForm`: from the
counts in `data.HN.carriers` to the counts of `data.source`. -/
def Basis26.NormalForm.privateStaticSlotTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 ≃
      CleanKStaticPrivatePQIndex data.source.deltaTailCount
        data.source.omega1Count data.source.omega2Count :=
  cleanKStaticPrivatePQIndexCongr data.countsMatch.deltaTail_eq
    data.countsMatch.omega1_eq data.countsMatch.omega2_eq

/-- The ambient index transport sends a `blockSplitEquiv`-named private static
`P` copy to the basis-(26) private static `P` copy of the same slot. -/
theorem Basis26.NormalForm.staticIndexTransport_privateP
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (slot : CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2) :
    data.staticIndexTransport
        (cleanKStaticPrivatePIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b
          slot) =
      data.source.privatePStaticIndex A (data.privateStaticSlotTransport slot) := by
  rw [Basis26.NormalForm.staticIndexTransport, Equiv.trans_apply,
    cleanKAmbientStaticIndexPureLeftCongr_privateP,
    cleanKAmbientStaticIndex_cast_privateP data.countsMatch.g_eq
      data.countsMatch.rRows_eq data.countsMatch.v_eq
      data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
      data.countsMatch.omega2_eq data.countsMatch.w_eq data.countsMatch.psi7b_eq]
  rfl

/-- The `Q` counterpart of `staticIndexTransport_privateP`. -/
theorem Basis26.NormalForm.staticIndexTransport_privateQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (slot : CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2) :
    data.staticIndexTransport
        (cleanKStaticPrivateQIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b
          slot) =
      data.source.privateQStaticIndex A (data.privateStaticSlotTransport slot) := by
  rw [Basis26.NormalForm.staticIndexTransport, Equiv.trans_apply,
    cleanKAmbientStaticIndexPureLeftCongr_privateQ,
    cleanKAmbientStaticIndex_cast_privateQ data.countsMatch.g_eq
      data.countsMatch.rRows_eq data.countsMatch.v_eq
      data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
      data.countsMatch.omega2_eq data.countsMatch.w_eq data.countsMatch.psi7b_eq]
  rfl

/-! ### Relabelling the live `P`/`Q` copies along count equalities -/

/-- The relabelling of a live `P/Q` index along count equalities. -/
def cleanKPQIndexCongr {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1') :
    CleanKPQIndex psi7a d0Right delta1 ≃ CleanKPQIndex psi7a' d0Right' delta1' :=
  Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr (Equiv.sumCongr (finCongr hp) (finCongr hp)) (finCongr hp))
      (Equiv.sumCongr (finCongr hd) (finCongr hd)))
    (Equiv.sumCongr (finCongr h1) (finCongr h1))

/-- A count `Equiv.cast` of the live index type `CleanKVariableIndex` commutes with the six
matched `P`/`Q` copy constructors. -/
theorem cleanKVariableIndex_cast_pq
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    {sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a' d0Right' delta1' : ℕ}
    (hs1 : sigma1 = sigma1') (hs2 : sigma2 = sigma2') (hs3 : sigma3 = sigma3')
    (hs4 : sigma4 = sigma4') (hp5 : phi5 = phi5') (hp6 : phi6 = phi6')
    (hpa : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (h :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1 =
        CleanKVariableIndex sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1')
    (c : CleanKPQIndex psi7a d0Right delta1) :
    Equiv.cast h (Sum.inr c) =
      Sum.inr (cleanKPQIndexCongr hpa hd h1 c) := by
  subst hs1; subst hs2; subst hs3; subst hs4; subst hp5; subst hp6
  subst hpa; subst hd; subst h1
  rcases c with ((((j | j) | j) | (j | j)) | (j | j)) <;> rfl

@[simp] theorem cleanKPQIndexCongr_P0
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin psi7a) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_P0Index j) =
      cleanKPQ_P0Index (finCongr hp j) := rfl

@[simp] theorem cleanKPQIndexCongr_Q0
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin psi7a) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_Q0Index j) =
      cleanKPQ_Q0Index (finCongr hp j) := rfl

@[simp] theorem cleanKPQIndexCongr_P0pp
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin d0Right) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_P0ppIndex j) =
      cleanKPQ_P0ppIndex (finCongr hd j) := rfl

@[simp] theorem cleanKPQIndexCongr_Q0pp
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin d0Right) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_Q0ppIndex j) =
      cleanKPQ_Q0ppIndex (finCongr hd j) := rfl

@[simp] theorem cleanKPQIndexCongr_P1
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin delta1) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_P1Index j) =
      cleanKPQ_P1Index (finCongr h1 j) := rfl

@[simp] theorem cleanKPQIndexCongr_Q1
    {psi7a d0Right delta1 psi7a' d0Right' delta1' : ℕ}
    (hp : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (j : Fin delta1) :
    cleanKPQIndexCongr hp hd h1 (cleanKPQ_Q1Index j) =
      cleanKPQ_Q1Index (finCongr h1 j) := rfl

/-- The relabelling of live `P/Q` slots determined by a `Basis26.NormalForm`, from the
`data.HN.carriers` counts to the counts of `data.source`. -/
def Basis26.NormalForm.livePQIndexTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKPQIndex data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 ≃
      CleanKPQIndex data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count :=
  cleanKPQIndexCongr data.countsMatch.psi7a_eq data.countsMatch.d0Right_eq
    data.countsMatch.delta1_eq

/-- The live half of the ambient index transport commutes with the `P`/`Q`
copy constructors. -/
theorem Basis26.NormalForm.liveIndexTransport_pq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (c : CleanKPQIndex data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    data.liveIndexTransport (Sum.inr c) =
      Sum.inr (data.livePQIndexTransport c) := by
  rw [Basis26.NormalForm.liveIndexTransport,
    cleanKVariableIndex_cast_pq data.countsMatch.sigma1_eq
      data.countsMatch.sigma2_eq data.countsMatch.sigma3_eq
      data.countsMatch.sigma4_eq data.countsMatch.phi5_eq
      data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
      data.countsMatch.d0Right_eq data.countsMatch.delta1_eq]
  rfl

/-! ### Transport of the cleared-`K₁` targets and the private `Qt` coordinates -/

/-- A count `Equiv.cast` of the live index type commutes with the seven cleared-`K₁` target
slots, along the count relabelling `Basis26.firstSelectedK1IndexEquiv`. -/
theorem cleanKVariableIndex_cast_clearedK1Target
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    {sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a' d0Right' delta1' : ℕ}
    (hs1 : sigma1 = sigma1') (hs2 : sigma2 = sigma2') (hs3 : sigma3 = sigma3')
    (hs4 : sigma4 = sigma4') (hp5 : phi5 = phi5') (hp6 : phi6 = phi6')
    (hpa : psi7a = psi7a') (hd : d0Right = d0Right') (h1 : delta1 = delta1')
    (h :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
          delta1 =
        CleanKVariableIndex sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1')
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    Equiv.cast h
        (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k) =
      eq29ClearedK1Target (sigma3 := sigma3') (sigma4 := sigma4')
        (Basis26.firstSelectedK1IndexEquiv hs1 hs2 hp5 hp6 hpa hd h1 k) := by
  subst hs1; subst hs2; subst hs3; subst hs4; subst hp5; subst hp6
  subst hpa; subst hd; subst h1
  rcases k with ((((j | j) | j) | j) | ((j | j) | j)) <;> rfl

/-- The live half of the ambient index transport sends each cleared-`K₁` target to the
cleared-`K₁` target of the relabelled slot. -/
theorem Basis26.NormalForm.liveIndexTransport_clearedK1Target
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    data.liveIndexTransport
        (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) k) =
      eq29ClearedK1Target (sigma3 := data.source.sharedA2.n3)
        (sigma4 := data.source.sharedA2.n4)
        (Basis26.firstSelectedK1IndexEquiv data.countsMatch.sigma1_eq
          data.countsMatch.sigma2_eq data.countsMatch.phi5_eq
          data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
          data.countsMatch.d0Right_eq data.countsMatch.delta1_eq k) := by
  rw [Basis26.NormalForm.liveIndexTransport,
    cleanKVariableIndex_cast_clearedK1Target data.countsMatch.sigma1_eq
      data.countsMatch.sigma2_eq data.countsMatch.sigma3_eq
      data.countsMatch.sigma4_eq data.countsMatch.phi5_eq
      data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
      data.countsMatch.d0Right_eq data.countsMatch.delta1_eq]

/-- The pure-left rebalancing does not touch the private `Qt` static targets. -/
theorem cleanKAmbientStaticIndexPureLeftCongr_firstInputQt
    (g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w
      psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (q : ((((Fin n2 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v)) :
    cleanKAmbientStaticIndexPureLeftCongr g (n0 + n1 + n2 + n3) v deltaTail
        omega1 omega2 gamma gammaBar gamma' gammaBar' w psi7b e
        (firstInputQtCleanKStaticTarget g n0 n1 n2 n3 v deltaTail omega1 omega2
          gamma gammaBar w psi7b (Sum.inl q)) =
      firstInputQtCleanKStaticTarget g n0 n1 n2 n3 v deltaTail omega1 omega2
        gamma' gammaBar' w psi7b (Sum.inl q) := by
  rcases q with (((j | j) | j) | j) | j <;> rfl

/-- A count `Equiv.cast` of the static index type sends a private `Qt` static target to the
corresponding basis-(26) selected static atom. -/
theorem cleanKAmbientStaticIndex_cast_firstInputQt
    {g n0 n1 n2 n3 v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ}
    {g' rRows' v' deltaTail' omega1' omega2' w' psi7b' : ℕ}
    (hg : g = g') (hr : n0 + n1 + n2 + n3 = rRows') (hv : v = v')
    (hdt : deltaTail = deltaTail') (ho1 : omega1 = omega1')
    (ho2 : omega2 = omega2') (hw : w = w') (hpb : psi7b = psi7b')
    (h :
      CleanKAmbientStaticIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
          gamma gammaBar w psi7b =
        CleanKAmbientStaticIndex g' rRows' v' deltaTail' omega1' omega2' gamma
          gammaBar w' psi7b')
    (q : ((((Fin n2 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2) ⊕ Fin v)) :
    Equiv.cast h
        (firstInputQtCleanKStaticTarget g n0 n1 n2 n3 v deltaTail omega1 omega2
          gamma gammaBar w psi7b (Sum.inl q)) =
      Basis26.firstSelectedPrivateStaticIndex (targetG := g')
        (targetGamma := gamma) (targetGammaBar := gammaBar) (targetW := w')
        (targetPsi7b := psi7b') hr hv hdt ho1 ho2 q := by
  subst hg; subst hr; subst hv; subst hdt; subst ho1; subst ho2; subst hw
  subst hpb
  rcases q with (((j | j) | j) | j) | j <;> rfl

/-- `migratedForm18Basis` at a form-(18) index is basis (26) at the transported index. -/
theorem Basis26.NormalForm.migratedForm18Basis_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (j : data.form18BasisIndex) :
    data.migratedForm18Basis j = data.basis26 (data.form18ToBasis26Index j) := by
  simp [Basis26.NormalForm.migratedForm18Basis]

/-- The ambient index transport sends the private `Qt` source coordinate `m1QtSourceCoord` to
the basis-(26) selected static atom. -/
theorem Basis26.NormalForm.form18ToBasis26Index_m1QtSourceCoord
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (q : ((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
        Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
      Fin data.HN.carriers.v)) :
    data.form18ToBasis26Index
        (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q)) =
      Sum.inl
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq q) := by
  -- `m1QtSourceCoord` is a plain `def`, and unfolding it in place produces a goal that is
  -- type-correct only at default transparency (the abbreviations `Eq29.AmbientSourceIndex` and
  -- `form18BasisIndex` agree only after `NormalForm.BlockCounts.firstThreeIntersectionCount`
  -- unfolds), which blocks `rw`. So the `Qt` case is resolved in a separate, type-ascribed
  -- `have`.
  have hQt :
      (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q) :
          data.form18BasisIndex) =
        data.blockSplitEquiv.symm (Sum.inl
          (firstInputQtCleanKStaticTarget data.HN.carriers.g data.HN.carriers.n0
            data.HN.carriers.n1 data.HN.carriers.n2 data.HN.carriers.n3
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b (Sum.inl q))) := by
    rcases q with (((j | j) | j) | j) | j <;> rfl
  rw [hQt,
    data.form18ToBasis26Index_symm_inl, Basis26.NormalForm.staticIndexTransport,
    Equiv.trans_apply, cleanKAmbientStaticIndexPureLeftCongr_firstInputQt,
    cleanKAmbientStaticIndex_cast_firstInputQt data.countsMatch.g_eq
      data.countsMatch.rRows_eq data.countsMatch.v_eq
      data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
      data.countsMatch.omega2_eq data.countsMatch.w_eq data.countsMatch.psi7b_eq]

/-! ### The paper's `p+q` law in basis (26) -/

/-- Eq. (26), `M₃` static half, in basis (26): every `M₃` row vector has equal basis-(26)
coefficients on the `P` and `Q` copies of each private static coordinate (`Δ_[2:m]`, `Ω₁`,
`Ω₂`).

This is `Basis26.Source.thirdRow_privateP_eq_privateQ_physical` restated for a vector `x` with a
membership proof `hx`. That lemma is proved at a general private static slot from the readout
lemmas of `Grassmann.Pseudorandom.Basis26.Private.StaticPQAtoms` and the geometric inputs
`mixedDiagonal_privateStatic_eq` and `fullBasis26_aAxis_static_eq_zero`; its `Δ_[2:m]` case is
`Basis26.Source.thirdRow_pDelta_eq_qDelta`. -/
theorem Basis26.Source.thirdRow_privateP_eq_privateQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
        (Sum.inl (source.privatePStaticIndex A slot)) =
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
        (Sum.inl (source.privateQStaticIndex A slot)) := by
  exact source.thirdRow_privateP_eq_privateQ_physical A hnormal hUsup ⟨x, hx⟩ slot

/-- Eq. (26), `M₃` live half, in basis (26): every `M₃` row vector has equal basis-(26)
coefficients on the matched live `P`/`Q` copies of the three blocks `Δ₀'`, `Δ₀''`, `Δ₁`.

This is the live counterpart of `thirdRow_privateP_eq_privateQ`. Its form-(18) counterpart is
`Basis26.thirdRow_repr_matchedPQ_of_routes`, which reduces to
`NormalForm.rowTwo_ambient_repr_mixed_eq`; the basis-(26) statement is the same `p+q` diagonal
read after the Lemma A.2, Lemma A.3 and `A₇` coefficient change, with geometric input
`Basis26.Source.mixedDiagonal_privateLive_eq` at the live `P/Q` slots. The three conjuncts are
the three `Basis26.Source.LivePQSlot` cases of
`Basis26.Source.thirdRow_privateLiveP_eq_privateLiveQ_physical`. -/
theorem Basis26.Source.thirdRow_livePQ_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace) :
    (∀ j : Fin source.a7Rank,
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_P0Index
            (d0Right := source.a7ComplementCount)
            (delta1 := source.delta1Count) j))) =
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_Q0Index
            (d0Right := source.a7ComplementCount)
            (delta1 := source.delta1Count) j)))) ∧
    (∀ j : Fin source.a7ComplementCount,
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex
            (psi7a := source.a7Rank) (delta1 := source.delta1Count) j))) =
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex
            (psi7a := source.a7Rank) (delta1 := source.delta1Count) j)))) ∧
    (∀ j : Fin source.delta1Count,
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_P1Index
            (psi7a := source.a7Rank)
            (d0Right := source.a7ComplementCount) j))) =
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x
          (Sum.inr (Sum.inr (cleanKPQ_Q1Index
            (psi7a := source.a7Rank)
            (d0Right := source.a7ComplementCount) j)))) := by
  -- The third-row generators are `A`, matched mixed `p+q` diagonals, pure-left and pure-right
  -- vectors, and each of the four classes has equal live `P`/`Q` basis-(26) coefficients
  -- (span induction in `Basis26.Source.thirdQuotient_privateLiveP_eq_privateLiveQ`).
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · exact source.thirdRow_privateLiveP_eq_privateLiveQ_physical A hnormal hUsup
      ⟨x, hx⟩ (Sum.inl (Sum.inl j))
  · exact source.thirdRow_privateLiveP_eq_privateLiveQ_physical A hnormal hUsup
      ⟨x, hx⟩ (Sum.inl (Sum.inr j))
  · exact source.thirdRow_privateLiveP_eq_privateLiveQ_physical A hnormal hUsup
      ⟨x, hx⟩ (Sum.inr j)

/-! ### The `NormalForm` field statements for `migratedForm18Basis` -/

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The field `m3MatchedStaticPQCopies` for `migratedForm18Basis`: the coefficients of an `M₃`
row on the matched static `P`/`Q` copies are equal. -/
theorem Basis26.NormalForm.migrated_repr_matchedStaticPQ
    (data : Basis26.NormalForm A)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace)
    (slot : CleanKStaticPrivatePQIndex data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2) :
    data.migratedForm18Basis.repr x
        (data.blockSplitEquiv.symm (Sum.inl
          (cleanKStaticPrivatePIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b slot))) =
      data.migratedForm18Basis.repr x
        (data.blockSplitEquiv.symm (Sum.inl
          (cleanKStaticPrivateQIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2
            data.HN.carriers.gamma data.HN.carriers.gammaBar data.HN.carriers.w
            data.HN.carriers.psi7b slot))) := by
  rw [data.migratedForm18Basis_repr_apply, data.migratedForm18Basis_repr_apply,
    data.form18ToBasis26Index_symm_inl, data.form18ToBasis26Index_symm_inl,
    data.staticIndexTransport_privateP, data.staticIndexTransport_privateQ]
  exact data.source.thirdRow_privateP_eq_privateQ A data.hnormal data.hUsup x hx
    (data.privateStaticSlotTransport slot)

/-- The field `m3MatchedPQCopies` for `migratedForm18Basis`: the coefficients of an `M₃` row on
the matched live `P`/`Q` copies are equal. -/
theorem Basis26.NormalForm.migrated_repr_matchedPQ
    (data : Basis26.NormalForm A)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace) :
    (∀ j : Fin data.HN.carriers.psi7a,
      data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P0Index
            (d0Right := data.HN.carriers.d0Right)
            (delta1 := data.HN.carriers.delta1) j)))) =
        data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q0Index
            (d0Right := data.HN.carriers.d0Right)
            (delta1 := data.HN.carriers.delta1) j))))) ∧
    (∀ j : Fin data.HN.carriers.d0Right,
      data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex
            (psi7a := data.HN.carriers.psi7a)
            (delta1 := data.HN.carriers.delta1) j)))) =
        data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex
            (psi7a := data.HN.carriers.psi7a)
            (delta1 := data.HN.carriers.delta1) j))))) ∧
    (∀ j : Fin data.HN.carriers.delta1,
      data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P1Index
            (psi7a := data.HN.carriers.psi7a)
            (d0Right := data.HN.carriers.d0Right) j)))) =
        data.migratedForm18Basis.repr x
          (data.blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q1Index
            (psi7a := data.HN.carriers.psi7a)
            (d0Right := data.HN.carriers.d0Right) j))))) := by
  obtain ⟨h0, h0pp, h1⟩ :=
    data.source.thirdRow_livePQ_eq A data.hnormal data.hUsup x hx
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    rw [data.migratedForm18Basis_repr_apply, data.migratedForm18Basis_repr_apply,
      data.form18ToBasis26Index_symm_inr, data.form18ToBasis26Index_symm_inr,
      data.liveIndexTransport_pq, data.liveIndexTransport_pq]
  · rw [Basis26.NormalForm.livePQIndexTransport, cleanKPQIndexCongr_P0,
      cleanKPQIndexCongr_Q0]
    exact h0 _
  · rw [Basis26.NormalForm.livePQIndexTransport, cleanKPQIndexCongr_P0pp,
      cleanKPQIndexCongr_Q0pp]
    exact h0pp _
  · rw [Basis26.NormalForm.livePQIndexTransport, cleanKPQIndexCongr_P1,
      cleanKPQIndexCongr_Q1]
    exact h1 _

/-- The field `m1StaticPrivateQCopiesZero` for `migratedForm18Basis`, pointwise form: the
coefficient of an `M₁` row at any mixed-`q` form-(18) variable is zero. This is the basis-(26)
counterpart of `Basis26.firstRow_repr_mixedQ_eq_zero`, and follows from the `M₁` support theorem
`Basis26.NormalForm.migratedForm18Basis_repr_support_subset_M1'`. -/
theorem Basis26.NormalForm.migrated_repr_mixedQ_eq_zero
    (data : Basis26.NormalForm A)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (hx : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace)
    (mi : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    data.migratedForm18Basis.repr x
        (Sum.inl (Sum.inl
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable
            A data.U mi))) = 0 := by
  have hy :
      ↑((NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
        x).support ⊆ data.M1Block := by
    rw [← Module.Basis.mem_span_image, Basis26.NormalForm.M1Block]
    exact Basis26.firstRowSpace_le_span_firstRowBlock A data.hnormal
      data.hPairDis data.hUsup hx
  have hsupp := data.migratedForm18Basis_repr_support_subset_M1' x hy
  apply Finsupp.notMem_support_iff.mp
  intro hmem
  have h := hsupp hmem
  change
    Basis26.isFirstRowVariable
      (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable
        A data.U mi) at h
  change False at h
  exact h

end Grassmann.Pseudorandom
