import Games.FeigeKilian.FixedSet.MapRecovery

/-!
# Feige--Kilian: decomposing an assembled fixed-set pairing

Decomposing the pairing assembled from `FixedSetPairingData` returns the original data
(`recoveredFixedSetPairingData_eq`).  The fields of the data are dependent on the internal and cross
sets, so the proof first shows that these two sets are recovered and then compares the internal
pairing, the cross bijection and the residual pairing after transport along those equalities.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

lemma fixedSetPairingSubtypeCastApply {α : Type*} {s t : Finset α} (h : s = t)
    (p : FinitePairingOn s) (x : t) :
    (h.symm ▸ (h ▸ p).val x) = p.val (h.symm ▸ x) := by
  cases h
  rfl

lemma fixedSetPairingSubtypeCastVal {α : Type*} {s t : Finset α} (h : s = t) (x : t) :
    (h.symm ▸ x).1 = x.1 := by
  cases h
  rfl

lemma fixedSetPairingTransportEq {α : Type*} {s t : Finset α} (h : s = t)
    (p : FinitePairingOn s) (q : FinitePairingOn t)
    (hfun : ∀ x : t, (p.val (h.symm ▸ x)).1 = (q.val x).1) :
    h ▸ p = q := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  calc
    ((h ▸ p).val x).1 = (h.symm ▸ (h ▸ p).val x).1 :=
      (fixedSetPairingSubtypeCastVal h ((h ▸ p).val x)).symm
    _ = (p.val (h.symm ▸ x)).1 :=
      congrArg Subtype.val (fixedSetPairingSubtypeCastApply h p x)
    _ = (q.val x).1 := hfun x

lemma fixedSetEquivTransportApplyVal
    {α β : Type*} {s t : Finset α} {u v : Finset β}
    (h : s = t) (k : u = v) (e : (↥s) ≃ u) (x : t) :
    ((h ▸ k ▸ e) x).1 = (e (h.symm ▸ x)).1 := by
  calc
    ((h ▸ k ▸ e) x).1 = (k.symm ▸ ((h ▸ k ▸ e) x)).1 :=
      (fixedSetPairingSubtypeCastVal k ((h ▸ k ▸ e) x)).symm
    _ = (e (h.symm ▸ x)).1 := by
      have hcast :
          k.symm ▸ ((h ▸ k ▸ e) x) = e (h.symm ▸ x) := by
        cases h
        cases k
        rfl
      exact congrArg Subtype.val hcast

lemma fixedSetEquivTransportEq
    {α β : Type*} {s t : Finset α} {u v : Finset β}
    (h : s = t) (k : u = v) (e : (↥s) ≃ u) (f : (↥t) ≃ v)
    (hfun : ∀ x : t, ((h ▸ k ▸ e) x).1 = (f x).1) :
    h ▸ k ▸ e = f := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact hfun x

/-- The fixed-set data obtained by assembling `d` into a pairing and decomposing it again. -/
noncomputable def recoveredFixedSetPairingData {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    FixedSetPairingData a j b :=
  let hcard : (internalLeftSet (assembledPairing d)).card = 2 * j := by
    rw [internalLeftSet_assembled d]
    exact d.internal_card
  decomposeFixedSetPairing (assembledPairing d) hcard

lemma recoveredFixedSetPairingData_internalSet {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    (recoveredFixedSetPairingData d).internalSet = d.internalSet := by
  change internalLeftSet (assembledPairing d) = d.internalSet
  exact internalLeftSet_assembled d

lemma recoveredFixedSetPairingData_crossSet {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    (recoveredFixedSetPairingData d).crossSet = d.crossSet := by
  change crossRightSet (assembledPairing d) = d.crossSet
  exact crossRightSet_assembled d

lemma recoveredFixedSetPairingData_internalPairing {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    (recoveredFixedSetPairingData_internalSet d) ▸
        (recoveredFixedSetPairingData d).internalPairing = d.internalPairing := by
  let hJ := recoveredFixedSetPairingData_internalSet d
  apply fixedSetPairingTransportEq hJ
  intro x
  have hxrec : x.1 ∈ (recoveredFixedSetPairingData d).internalSet := by
    rw [recoveredFixedSetPairingData_internalSet d]
    exact x.2
  let x' : (recoveredFixedSetPairingData d).internalSet := ⟨x.1, hxrec⟩
  have hxsub : (recoveredFixedSetPairingData_internalSet d).symm ▸ x = x' := by
    apply Subtype.ext
    exact fixedSetPairingSubtypeCastVal
      (recoveredFixedSetPairingData_internalSet d) x
  rw [hxsub]
  change (internalLeftMate (assembledPairing d) x').1 =
    (d.internalPairing.val x).1
  simpa [recoveredFixedSetPairingData, decomposeFixedSetPairing, x'] using
    internalLeftMate_assembled_apply d x.1 x.2

lemma recoveredFixedSetPairingData_crossEquiv {a j b : ℕ}
    (d : FixedSetPairingData a j b)
    (hJ :
      ((Finset.univ : Finset (Fin a)) \ (recoveredFixedSetPairingData d).internalSet) =
        ((Finset.univ : Finset (Fin a)) \ d.internalSet))
    (hK : (recoveredFixedSetPairingData d).crossSet = d.crossSet) :
    hJ ▸ hK ▸ (recoveredFixedSetPairingData d).crossEquiv = d.crossEquiv := by
  apply fixedSetEquivTransportEq hJ hK
  intro x
  have hx0 : x.1 ∈
      ((Finset.univ : Finset (Fin a)) \ (recoveredFixedSetPairingData d).internalSet) := by
    simpa only [recoveredFixedSetPairingData_internalSet d] using x.2
  let x0 :
      ↥((Finset.univ : Finset (Fin a)) \ (recoveredFixedSetPairingData d).internalSet) :=
    ⟨x.1, hx0⟩
  have hxcast : hJ.symm ▸ x = x0 := by
    apply Subtype.ext
    exact fixedSetPairingSubtypeCastVal hJ x
  have hxcan : x.1 ∈ crossLeftSet (assembledPairing d) := by
    apply (mem_crossLeftSet_iff (assembledPairing d) x.1).mpr
    intro hi
    have hi' : x.1 ∈ d.internalSet := by
      simpa only [internalLeftSet_assembled d] using
        (mem_internalLeftSet_iff (assembledPairing d) x.1).mpr hi
    exact (Finset.mem_sdiff.mp x.2).2 hi'
  let xcan : crossLeftSet (assembledPairing d) := ⟨x.1, hxcan⟩
  calc
    ((hJ ▸ hK ▸ (recoveredFixedSetPairingData d).crossEquiv) x).1 =
        ((recoveredFixedSetPairingData d).crossEquiv (hJ.symm ▸ x)).1 :=
      fixedSetEquivTransportApplyVal hJ hK
        (recoveredFixedSetPairingData d).crossEquiv x
    _ = ((recoveredFixedSetPairingData d).crossEquiv x0).1 := by rw [hxcast]
    _ = (crossPairingEquiv (assembledPairing d) xcan).1 := by
      change (crossRightMate (assembledPairing d) x0).1 =
        (crossRightMate (assembledPairing d) xcan).1
      congr 1
    _ = (d.crossEquiv x).1 := by
      have hmap := crossPairingEquiv_assembled_apply d x.1
        ((Finset.mem_sdiff.mp x.2).2)
      simpa [xcan] using hmap

lemma recoveredFixedSetPairingData_residualPairing {a j b : ℕ}
    (d : FixedSetPairingData a j b)
    (hL :
      ((Finset.univ : Finset (Fin b)) \ (recoveredFixedSetPairingData d).crossSet) =
        ((Finset.univ : Finset (Fin b)) \ d.crossSet)) :
    hL ▸ (recoveredFixedSetPairingData d).residualPairing = d.residualPairing := by
  apply fixedSetPairingTransportEq hL
  intro x
  have hx0 : x.1 ∈
      ((Finset.univ : Finset (Fin b)) \ (recoveredFixedSetPairingData d).crossSet) := by
    simpa only [recoveredFixedSetPairingData_crossSet d] using x.2
  let x0 :
      ↥((Finset.univ : Finset (Fin b)) \ (recoveredFixedSetPairingData d).crossSet) :=
    ⟨x.1, hx0⟩
  have hxcast : hL.symm ▸ x = x0 := by
    apply Subtype.ext
    exact fixedSetPairingSubtypeCastVal hL x
  rw [hxcast]
  change (residualRightMate (assembledPairing d) x0).1 =
    (d.residualPairing.val x).1
  have hmap := residualPairing_assembled_apply d x.1
    (Finset.mem_sdiff.mp x.2).2
  convert hmap using 1
  congr 1

lemma fixedSetPairingDataExt {a j b : ℕ}
    {d e : FixedSetPairingData a j b}
    (hJ : d.internalSet = e.internalSet)
    (hI : hJ ▸ d.internalPairing = e.internalPairing)
    (hK : d.crossSet = e.crossSet)
    (hCdom :
      ((Finset.univ : Finset (Fin a)) \ d.internalSet) =
        ((Finset.univ : Finset (Fin a)) \ e.internalSet))
    (hC : hCdom ▸ hK ▸ d.crossEquiv = e.crossEquiv)
    (hRdom :
      ((Finset.univ : Finset (Fin b)) \ d.crossSet) =
        ((Finset.univ : Finset (Fin b)) \ e.crossSet))
    (hR : hRdom ▸ d.residualPairing = e.residualPairing) :
    d = e := by
  cases d
  cases e
  cases hJ
  cases hI
  cases hK
  cases hCdom
  cases hC
  cases hRdom
  cases hR
  rfl

/-- Assembling fixed-set data into a pairing and decomposing it again returns the original data. -/
theorem recoveredFixedSetPairingData_eq {a j b : ℕ}
    (d : FixedSetPairingData a j b) :
    recoveredFixedSetPairingData d = d := by
  let hJ := recoveredFixedSetPairingData_internalSet d
  let hK := recoveredFixedSetPairingData_crossSet d
  have hI := recoveredFixedSetPairingData_internalPairing d
  let hCdom :
      ((Finset.univ : Finset (Fin a)) \ (recoveredFixedSetPairingData d).internalSet) =
        ((Finset.univ : Finset (Fin a)) \ d.internalSet) := by
    rw [hJ]
  have hC := recoveredFixedSetPairingData_crossEquiv d hCdom hK
  let hRdom :
      ((Finset.univ : Finset (Fin b)) \ (recoveredFixedSetPairingData d).crossSet) =
        ((Finset.univ : Finset (Fin b)) \ d.crossSet) := by
    rw [hK]
  exact fixedSetPairingDataExt hJ hI hK hCdom hC hRdom
    (recoveredFixedSetPairingData_residualPairing d hRdom)

end
end
end Games.FeigeKilian
