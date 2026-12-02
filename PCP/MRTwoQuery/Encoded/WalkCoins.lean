import PCP.MRTwoQuery.Encoded.WalkBound

/-!
# Fair-bit tapes for Frontier walks

Split a fair tape into a start vertex and independent step labels. Subsampling the walk gives the corresponding walk on the powered rotation map.
-/

namespace PCP.MRTwoQuery
/-- Splits `n·b` bits into `n` consecutive `b`-bit blocks, each read as a little-endian number in
`Fin (2^b)`. Being an equivalence, it maps the uniform distribution to the uniform one. -/
def coinBlockEquiv (b n : ℕ) : (Fin (n*b) → Bool) ≃ (Fin n → Fin (2^b)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin n) (Fin b) Bool)).trans
      (Equiv.piCongrRight (fun _ => Cslib.BitString.equivFin b))
/-- The `j`-th `b`-bit block after the first `r` bits of the serialized tape lists exactly the
bits `R (r + j·b + i)`, `i < b`. -/
theorem walkTape_block (r b n : ℕ) (R : Fin (r+n*b) → Bool) (j : Fin n) :
    ((List.ofFn R).drop (r+j.val*b)).take b =
      List.ofFn (fun i : Fin b => R ⟨r+j.val*b+i.val,by
        have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at h
        have := i.isLt
        omega⟩) := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro i hi hj
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
open Turing.MultiTapeTM in
/-- The bit tape samples a start vertex and one independent padded label per step. -/
noncomputable def frontierWalkCoinsEquiv (r steps : ℕ) :
    (Fin (r + steps * arithmeticCoinWidth) → Bool) ≃
      Fin (2 ^ r) × (Fin steps → FrontierDyadicLabel) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin (steps * arithmeticCoinWidth)) Bool)).trans
    ((Cslib.BitString.equivFin r).prodCongr ((coinBlockEquiv arithmeticCoinWidth steps).trans
      (Equiv.piCongrRight fun _ => frontierDyadicLabelEquiv.symm)))

open Turing.MultiTapeTM in
theorem frontierWalkCoinsEquiv_start (r steps : ℕ)
    (R : Fin (r + steps * arithmeticCoinWidth) → Bool) :
    ((frontierWalkCoinsEquiv r steps) R).1.val = ofBits ((List.ofFn R).take r) := by
  change (Cslib.BitString.equivFin r (fun i : Fin r => R (Fin.castAdd _ i))).val = _
  rw [← ofBits_ofFn]
  apply congrArg ofBits
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_take]
    rfl

open Turing.MultiTapeTM in
theorem frontierWalkCoinsEquiv_label (r steps : ℕ)
    (R : Fin (r + steps * arithmeticCoinWidth) → Bool) (i : Fin steps) :
    ((frontierWalkCoinsEquiv r steps) R).2 i =
      frontierDyadicDecode
        ((((List.ofFn R).drop r).drop (i.val * arithmeticCoinWidth)).take arithmeticCoinWidth) := by
  let b := arithmeticCoinWidth
  change frontierDyadicLabelEquiv.symm ((coinBlockEquiv b steps
    (fun j => R (Fin.natAdd r j))) i) = _
  rw [List.drop_drop, walkTape_block]
  unfold frontierDyadicDecode
  apply congrArg frontierDyadicLabelEquiv.symm
  apply Fin.ext
  simp only [Fin.val_mk]
  rw [Nat.mod_eq_of_lt]
  swap
  · simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn _)
  change (Cslib.BitString.equivFin b _).val = _
  rw [← ofBits_ofFn]
  apply congrArg ofBits
  apply congrArg List.ofFn
  funext j
  apply congrArg R
  apply Fin.ext
  change r + (j.val + b * i.val) = r + i.val * b + j.val
  ring

/-- Uniform bit tapes and uniform Frontier walks give the same visit events. -/
theorem frontierSeedWalkVisit_eventProb (r : ℕ → ℕ) (source : List Bool) (u k : ℕ)
    (E : List Bool → Prop) :
    let width := r source.length
    let G := frontierDyadicExpander (2 ^ width)
    Probability.eventProb (fun R : Fin (width + (k * u) * arithmeticCoinWidth) → Bool =>
      ∀ j : Fin (k + 1), E (frontierSeedWalkVisit r (j.val * u) (source, List.ofFn R))) =
    Probability.eventProb (fun p : Fin (2 ^ width) × (Fin (k * u) → FrontierDyadicLabel) =>
      ∀ j : Fin (k + 1), E (Cslib.BitString.lowBits width (G.walkAt p (j.val * u)).val)) := by
  intro width G
  apply Probability.eventProb_equiv (frontierWalkCoinsEquiv width (k*u))
  intro R
  let p := frontierWalkCoinsEquiv width (k*u) R
  apply forall_congr'
  intro j
  have hj : j.val * u ≤ k * u := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)
  have hv := frontierSeedWalkVisit_eq r source (List.ofFn R) (k*u) (j.val*u) hj
  have hb : Turing.MultiTapeTM.ofBits ((List.ofFn R).take width) < 2 ^ width :=
    (Turing.MultiTapeTM.ofBits_lt_two_pow _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  have hs : p.1 = ⟨Turing.MultiTapeTM.ofBits ((List.ofFn R).take width), hb⟩ :=
    Fin.ext (frontierWalkCoinsEquiv_start width (k*u) R)
  have hc : p.2 = fun i => frontierDyadicDecode
      ((((List.ofFn R).drop width).drop (i.val * arithmeticCoinWidth)).take arithmeticCoinWidth) :=
    funext (frontierWalkCoinsEquiv_label width (k*u) R)
  change E _ ↔ E (Cslib.BitString.lowBits width (G.walkAt (p.1,p.2) (j.val*u)).val)
  rw [hs, hc, hv]

open Cslib.RotationMap in
/-- Sampling every `u` steps gives the walk in the `u`-th power graph. -/
theorem frontierWalkAt_power {V D : Type} (G : Cslib.RotationMap V D) (u k : ℕ)
    (p : V × (Fin (k*u) → D)) (j : ℕ) (hj : j ≤ k) :
    let labels := fun (i : Fin k) (l : Fin u) => p.2 (finProdFinEquiv (i,l))
    (G.pow u).walkAt (p.1,labels) j = G.walkAt p (j*u) := by
  intro labels
  induction j with
  | zero => rw [Nat.zero_mul, walkAt_zero, walkAt_zero]
  | succ j ih =>
    have hlt : j < k := by omega
    have hle : u ≤ k*u-j*u := by
      have hh := Nat.mul_le_mul_right u hj
      rw [Nat.succ_mul] at hh
      omega
    rw [walkAt_succ_of_lt _ _ hlt, ih (by omega), Nat.succ_mul, ← G.walkAt_walkDrop,
      G.walkAt_eq_neighbor_pow _ hle]
    congr 1
    funext l
    apply congrArg p.2
    apply Fin.ext
    change l.val + u*j = j*u+l.val
    ring

theorem frontierSeedWalkVisit_power_eventProb (r : ℕ → ℕ) (source : List Bool)
    (u k : ℕ) (E : List Bool → Prop) :
    let width := r source.length
    let G := (frontierDyadicExpander (2 ^ width)).pow u
    Probability.eventProb (fun R : Fin (width + (k * u) * arithmeticCoinWidth) → Bool =>
      ∀ j : Fin (k + 1), E (frontierSeedWalkVisit r (j.val * u) (source, List.ofFn R))) =
    Probability.eventProb (fun p : Fin (2 ^ width) × (Fin k → Fin u → FrontierDyadicLabel) =>
      ∀ j : Fin (k + 1), E (Cslib.BitString.lowBits width (G.walkAt p j.val).val)) := by
  intro width G
  rw [frontierSeedWalkVisit_eventProb]
  let e := (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl FrontierDyadicLabel)).trans
    (Equiv.curry (Fin k) (Fin u) FrontierDyadicLabel)
  apply Probability.eventProb_equiv ((Equiv.refl (Fin (2^width))).prodCongr e)
  intro p
  apply forall_congr'
  intro j
  have h := frontierWalkAt_power (frontierDyadicExpander (2^width)) u k p j.val
    (Nat.le_of_lt_succ j.isLt)
  exact iff_of_eq (congrArg (fun v : Fin (2^width) => E (Cslib.BitString.lowBits width v.val)) h.symm)

end PCP.MRTwoQuery
