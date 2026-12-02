import Probability.Average.Fubini
import Probability.Average.Sigma
import Slice.FKN.Basic

/-!
# Peeling a colour from a multislice

A multislice point can be decomposed into the positions of its last colour
and an assignment of the remaining colours on the complement. The indexing
equivalences give exact sums and averages under this decomposition.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Slice.FKN

/-! ## Peeling the last colour in the colour induction

The induction proof in the paper, §3.2.2, conditions on a fixed colour and then conditions on
the random set `S` of coordinates carrying the last colour.  `sum_fiberFun_peel` gives the
abstract bijection; the following equivalences identify its source and target with the
multislice types used by the theorem, so that a multislice sum splits as a sum over `S` of a sum
over the assignments of the remaining colours to the complement of `S`. -/

/-- A multislice is the same as a function with prescribed fibre sizes for all colours. -/
def multisliceFiberFunEquiv {m c : ℕ} (κ : Fin c → ℕ) :
    Multislice m c κ ≃ FiberFun (Fin m) (Fin c) (Finset.univ : Finset (Fin c)) κ :=
  Equiv.subtypeEquivRight (fun _ =>
    ⟨fun h i _ => h i, fun h i => h i (Finset.mem_univ i)⟩)

/-- The fibre-function type for the colour set `insert (last c) (univ.erase (last c))` is the
same as the one for `univ`. -/
def multislicePeelInsertEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hset : insert (Fin.last c) (Finset.univ.erase (Fin.last c)) =
      (Finset.univ : Finset (Fin (c + 1)))) :
    FiberFun (Fin m) (Fin (c + 1))
        (insert (Fin.last c) (Finset.univ.erase (Fin.last c))) κ ≃
      FiberFun (Fin m) (Fin (c + 1)) (Finset.univ : Finset (Fin (c + 1))) κ := by
  let toFun : FiberFun (Fin m) (Fin (c + 1))
        (insert (Fin.last c) (Finset.univ.erase (Fin.last c))) κ →
      FiberFun (Fin m) (Fin (c + 1)) (Finset.univ : Finset (Fin (c + 1))) κ :=
    fun u => ⟨u.1, by
      intro i hi
      exact u.2 i (hset.symm ▸ hi)⟩
  let invFun : FiberFun (Fin m) (Fin (c + 1))
        (Finset.univ : Finset (Fin (c + 1))) κ →
      FiberFun (Fin m) (Fin (c + 1))
        (insert (Fin.last c) (Finset.univ.erase (Fin.last c))) κ :=
    fun u => ⟨u.1, by
      intro i hi
      exact u.2 i (hset ▸ hi)⟩
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · intro u
    rfl
  · intro u
    rfl

lemma multislicePeel_weight_sum {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    κ (Fin.last c) +
        ∑ i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c), κ i =
      Fintype.card (Fin m) := by
  have hsplit := (Finset.univ : Finset (Fin (c + 1))).sum_erase_add
    (fun i => κ i) (Finset.mem_univ (Fin.last c))
  calc
    κ (Fin.last c) +
          ∑ i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c), κ i =
        ∑ i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c), κ i + κ (Fin.last c) :=
      add_comm _ _
    _ = ∑ i : Fin (c + 1), κ i := hsplit
    _ = Fintype.card (Fin m) := by simpa [Fintype.card_fin] using hsum

/-- Reassemble a multislice point from the set `A` of coordinates with the last colour and an
assignment of the remaining colours to the complement of `A`. -/
def multislicePeelMap {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ) : Multislice m (c + 1) κ := by
  let hset : insert (Fin.last c) (Finset.univ.erase (Fin.last c)) =
      (Finset.univ : Finset (Fin (c + 1))) := by simp
  let eIns := multislicePeelInsertEquiv (m := m) (κ := κ) hset
  let eAll := multisliceFiberFunEquiv (m := m) κ
  exact eAll.symm (eIns (peelMap (Finset.notMem_erase (Fin.last c) Finset.univ)
    (multislicePeel_weight_sum hsum) ⟨A, v⟩))

/-- Reconstruct a multislice point from its last-colour fibre and the remaining assignment. -/
def multislicePeelSigmaEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    (Σ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
      FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
        (Finset.univ.erase (Fin.last c)) κ) ≃ Multislice m (c + 1) κ :=
  (Equiv.ofBijective
    (peelMap (Finset.notMem_erase (Fin.last c) Finset.univ) (multislicePeel_weight_sum hsum))
    (peelMap_bijective (Finset.notMem_erase (Fin.last c) Finset.univ)
      (multislicePeel_weight_sum hsum))).trans
    ((multislicePeelInsertEquiv (by simp)).trans (multisliceFiberFunEquiv κ).symm)

/-- The reassembly equivalence uses the same function as `multislicePeelMap`. -/
theorem multislicePeelSigmaEquiv_apply {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ) :
    multislicePeelSigmaEquiv hsum ⟨A, v⟩ = multislicePeelMap hsum A v := rfl

/-- Sum by first choosing the last-colour positions. -/
theorem sum_multislice_peel_last {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    {β : Type*} [AddCommMonoid β]
    (hsum : ∑ i : Fin (c + 1), κ i = m) (F : Multislice m (c + 1) κ → β) :
    (∑ u : Multislice m (c + 1) κ, F u) =
      ∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ,
          F (multislicePeelMap hsum A v) := by
  rw [← (multislicePeelSigmaEquiv hsum).sum_comp F, Fintype.sum_sigma]
  rfl

/-- The uniform average is preserved by reassembly. -/
theorem avg_multislice_peel_last {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) :
    Probability.avg F =
      Probability.avg (fun p : (Σ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
          FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
            (Finset.univ.erase (Fin.last c)) κ) =>
        F (multislicePeelMap hsum p.1 p.2)) := by
  exact (Probability.avg_equiv (multislicePeelSigmaEquiv hsum) F).symm

/-- The weights of the first `c` colours of a `(c + 1)`-colour weight vector. -/
def lowerColorWeights {c : ℕ} (κ : Fin (c + 1) → ℕ) : Fin c → ℕ :=
  fun i => κ i.castSucc

lemma lowerColorWeights_sum {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    ∑ i : Fin c, lowerColorWeights κ i = m - κ (Fin.last c) := by
  have hsplit : (∑ i : Fin c, κ i.castSucc) + κ (Fin.last c) = m := by
    rw [← hsum]
    rw [Fin.sum_univ_castSucc]
  dsimp [lowerColorWeights]
  omega


/-! ### Lower-colour realization of a peeled fibre

The restriction to a random set `S` in §3.2.2 is initially indexed by a complementary assignment
whose domain is a subtype and whose colours are `Fin (c+1)` with the last colour erased.  The
induction hypothesis, however, is stated on a `c`-colour multislice.  The following equivalences
transport between those two types; they preserve the peeled set and every fibre count.
-/

/-- The colours `Fin c` are the colours of `Fin (c + 1)` other than the last one. -/
def lowerColorEquiv (c : ℕ) : Fin c ≃
    {i : Fin (c + 1) // i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c)} := by
  let toFun : Fin c → {i : Fin (c + 1) // i ∈
      (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c)} :=
    fun i => ⟨i.castSucc, by simp⟩
  let invFun : {i : Fin (c + 1) // i ∈
      (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c)} → Fin c :=
    fun i => ⟨i.1.val, by
      have hi := (Finset.mem_erase.mp i.2).1
      have hle : i.1.val ≤ c := Nat.le_of_lt_succ i.1.isLt
      have hne : i.1.val ≠ c := by
        intro h
        apply hi
        apply Fin.ext
        simpa [Fin.last] using h
      omega⟩
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · intro i
    rfl
  · intro i
    apply Subtype.ext
    simp [toFun, invFun]

/-- The complement of a set `A` of `κ (last c)` coordinates, renumbered as
`Fin (m - κ (last c))`. -/
def peelDomainEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :
    {x : Fin m // x ∉ A.1} ≃ Fin (m - κ (Fin.last c)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter (fun x : Fin m => x ∉ A.1)) = A.1ᶜ := by
      ext x
      simp [Finset.mem_compl]
    rw [hfilter, Finset.card_compl]
    have hA := (Finset.mem_powersetCard.mp A.2).2
    simp only [Fintype.card_fin]
    omega)

lemma peelFiber_value_mem {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ) :
    ∀ x : {x : Fin m // x ∉ A.1}, v.1 x ∈
      (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c) := by
  have hsplit : κ (Fin.last c) +
      ∑ i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c), κ i = m := by
    rw [← hsum, add_comm]
    exact (Finset.univ : Finset (Fin (c + 1))).sum_erase_add
      (fun i => κ i) (Finset.mem_univ (Fin.last c))
  have hdom : Fintype.card {x : Fin m // x ∉ A.1} = m - κ (Fin.last c) := by
    simpa using Fintype.card_congr (peelDomainEquiv A)
  have hsumErase :
      ∑ i ∈ (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c), κ i =
        Fintype.card {x : Fin m // x ∉ A.1} := by
    rw [hdom]
    omega
  exact fiberFun_mem (ι := {x : Fin m // x ∉ A.1}) (α := Fin (c + 1))
    hsumErase v.1 v.2

/-- An assignment of the first `c` colours to the complement of `A` (with the prescribed fibre
sizes), viewed as a point of the `c`-colour multislice on `m - κ (last c)` points. -/
def peelFiberToMultislice {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ) :
    Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) := by
  let eDom := peelDomainEquiv A
  let eCol := lowerColorEquiv c
  have hvMem := peelFiber_value_mem hsum A v
  let w : Fin (m - κ (Fin.last c)) → Fin c := fun x =>
    eCol.symm ⟨v.1 (eDom.symm x), hvMem (eDom.symm x)⟩
  refine ⟨w, ?_⟩
  intro i
  have hfilter :
      (Finset.univ.filter (fun x : Fin (m - κ (Fin.last c)) => w x = i)).card =
        (Finset.univ.filter (fun y : {x : Fin m // x ∉ A.1} =>
          v.1 y = (eCol i))).card := by
    let eFilter :
        {x : Fin (m - κ (Fin.last c)) // w x = i} ≃
        {y : {x : Fin m // x ∉ A.1} // v.1 y = eCol i} :=
      Equiv.subtypeEquiv eDom.symm (by
        intro x
        change eCol.symm ⟨v.1 (eDom.symm x), hvMem (eDom.symm x)⟩ = i ↔
          v.1 (eDom.symm x) = eCol i
        constructor
        · intro h
          have h' := eCol.symm_apply_eq.mp h
          exact congrArg Subtype.val h'
        · intro h
          apply eCol.symm_apply_eq.mpr
          apply Subtype.ext
          exact h)
    have hc := Fintype.card_congr eFilter
    simpa [Fintype.card_subtype] using hc
  rw [hfilter]
  have heCol : (eCol i).1 = i.castSucc := by rfl
  have hmem : (eCol i).1 ∈
      (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c) := by
    rw [heCol]
    simp
  rw [heCol]
  have hvcard := v.2 (eCol i).1 hmem
  convert hvcard using 1 <;> simp [heCol, lowerColorWeights]

/-- The inverse of `peelFiberToMultislice`: a point of the reduced `c`-colour multislice, read
as an assignment of the first `c` colours to the complement of `A`. -/
def multisliceToPeelFiber {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
    FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ := by
  let eDom := peelDomainEquiv A
  let eCol := lowerColorEquiv c
  let v : {x : Fin m // x ∉ A.1} → Fin (c + 1) := fun y =>
    (eCol (w.val (eDom y))).1
  refine ⟨v, ?_⟩
  intro j hj
  obtain ⟨i, hi⟩ := (lowerColorEquiv c).surjective ⟨j, hj⟩
  have hij : (eCol i).1 = j := congrArg Subtype.val hi
  rw [← hij]
  let eFilter :
      {y : {x : Fin m // x ∉ A.1} // v y = (eCol i).1} ≃
        {x : Fin (m - κ (Fin.last c)) // w.val x = i} :=
    Equiv.subtypeEquiv eDom (by
      intro y
      constructor
      · intro h
        dsimp [v] at h
        apply eCol.injective
        apply Subtype.ext
        exact h
      · intro h
        dsimp [v]
        have h' : eCol (w.val (eDom y)) = eCol i := congrArg eCol h
        exact congrArg Subtype.val h')
  have hc := Fintype.card_congr eFilter
  calc
    (Finset.univ.filter (fun y : {x : Fin m // x ∉ A.1} =>
      v y = (eCol i).1)).card =
        (Finset.univ.filter (fun x : Fin (m - κ (Fin.last c)) =>
          w.val x = i)).card := by
            simpa [Fintype.card_subtype] using hc
    _ = lowerColorWeights κ i := w.property i
    _ = κ (eCol i).1 := by
      have heCol : (eCol i).1 = i.castSucc := by rfl
      rw [heCol]
      rfl

/-- The complementary assignments for a fixed set `A` of last-colour coordinates are in
bijection with the reduced `c`-colour multislice on `m - κ (last c)` points. -/
def peelFiberEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :
    FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ ≃
      Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) := by
  let toFun := fun v => peelFiberToMultislice hsum A v
  let invFun := fun w => multisliceToPeelFiber A w
  refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
  · intro v
    apply Subtype.ext
    funext y
    dsimp [toFun, invFun, peelFiberToMultislice, multisliceToPeelFiber]
    have hdom : (peelDomainEquiv A).symm ((peelDomainEquiv A) y) = y :=
      (peelDomainEquiv A).symm_apply_apply y
    have hval : v.1 ((peelDomainEquiv A).symm ((peelDomainEquiv A) y)) = v.1 y :=
      congrArg v.1 hdom
    let q' : {i : Fin (c + 1) // i ∈
        (Finset.univ : Finset (Fin (c + 1))).erase (Fin.last c)} :=
      ⟨v.1 ((peelDomainEquiv A).symm ((peelDomainEquiv A) y)),
        peelFiber_value_mem hsum A v
          ((peelDomainEquiv A).symm ((peelDomainEquiv A) y))⟩
    have hcol := (lowerColorEquiv c).apply_symm_apply q'
    calc
      (lowerColorEquiv c ((lowerColorEquiv c).symm q')).1 = q'.1 :=
        congrArg Subtype.val hcol
      _ = v.1 y := hval
  · intro w
    apply Subtype.ext
    funext x
    dsimp [toFun, invFun, peelFiberToMultislice, multisliceToPeelFiber]
    have hdom := (peelDomainEquiv A).apply_symm_apply x
    change (lowerColorEquiv c).symm
      (lowerColorEquiv c (w.val ((peelDomainEquiv A)
        ((peelDomainEquiv A).symm x)))) = w.val x
    rw [hdom]
    exact (lowerColorEquiv c).symm_apply_apply _

set_option maxHeartbeats 1000000 in
theorem avg_multislice_peel_nested {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) :
    Probability.avg F =
      Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        Probability.avg (fun v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ =>
            F (multislicePeelMap hsum A v))) := by
  let : Nonempty (Multislice m (c + 1) κ) := Multislice.nonempty hsum
  let u0 : Multislice m (c + 1) κ := Classical.choice (Multislice.nonempty hsum)
  let A0 : Finset (Fin m) := Finset.univ.filter (fun j => u0.val j = Fin.last c)
  have hAcard : A0.card = κ (Fin.last c) := by
    simpa [A0] using u0.property (Fin.last c)
  have hA0 : A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard (κ (Fin.last c)) := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
  let : Nonempty (peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :=
    ⟨⟨A0, hA0⟩⟩
  have hredsum : ∑ i : Fin c, lowerColorWeights κ i = m - κ (Fin.last c) :=
    lowerColorWeights_sum hsum
  let fiberCard : ℕ := Fintype.card (Multislice (m - κ (Fin.last c)) c
    (lowerColorWeights κ))
  have hcardA (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :
      Fintype.card (FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
        (Finset.univ.erase (Fin.last c)) κ) = fiberCard := by
    exact Fintype.card_congr (peelFiberEquiv hsum A)
  have hcardPos : 0 < fiberCard := by
    dsimp [fiberCard]
    exact Fintype.card_pos_iff.mpr (Multislice.nonempty hredsum)
  calc
    Probability.avg F =
        Probability.avg (fun p : (Σ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
          FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
            (Finset.univ.erase (Fin.last c)) κ) =>
          F (multislicePeelMap hsum p.1 p.2)) := avg_multislice_peel_last hsum F
    _ = Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        Probability.avg (fun v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ =>
            F (multislicePeelMap hsum A v))) := by
      exact Probability.avg_sigma_eq_avg_avg_of_card_eq fiberCard hcardA hcardPos
        (fun A v => F (multislicePeelMap hsum A v))

theorem avg_peelFiber_equiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (G : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) → ℝ) :
    Probability.avg (fun v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ =>
        G (peelFiberToMultislice hsum A v)) = Probability.avg G := by
  change Probability.avg (fun v => G ((peelFiberEquiv hsum A) v)) = Probability.avg G
  exact Probability.avg_equiv (peelFiberEquiv hsum A) G

/-! ### Restriction to a fixed last-colour fibre -/

/-- The restriction of `f` to the points whose last-colour set is `A`, as a function on the
reduced `c`-colour multislice on `m - κ (last c)` points. -/
def peeledRestriction {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) :
    Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) → ℝ :=
  fun w => f (multislicePeelMap hsum A (multisliceToPeelFiber A w))

/-- An original multislice point is equivalent to a set of last-colour positions
together with a point of the smaller multislice. -/
def multislicePeelEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ ×
        Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) ≃
      Multislice m (c + 1) κ :=
  (Equiv.sigmaEquivProdOfEquiv (peelFiberEquiv hsum)).symm.trans (multislicePeelSigmaEquiv hsum)

/-- Reassembly evaluates the existing peeling map on the renumbered fibre. -/
theorem multislicePeelEquiv_apply {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
    multislicePeelEquiv hsum (A, w) = multislicePeelMap hsum A (multisliceToPeelFiber A w) :=
  rfl

/-- Choose the positions occupied by the last colour. -/
def multisliceLastColorSet {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (u : Multislice m (c + 1) κ) :
    peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ :=
  ⟨Finset.univ.filter (fun i => u.val i = Fin.last c),
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, u.property (Fin.last c)⟩⟩

/-- A valid multislice has at least one possible last-colour fibre. -/
theorem multislicePeelSet_nonempty {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    Nonempty (peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ) :=
  (Multislice.nonempty hsum).map multisliceLastColorSet

@[simp]
theorem multisliceLastColorSet_peelEquiv {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (p : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ ×
      Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
    multisliceLastColorSet (multislicePeelEquiv hsum p) = p.1 := by
  obtain ⟨A, w⟩ := p
  rw [multislicePeelEquiv_apply]
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    change i ∈ Finset.univ.filter (fun j =>
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j = Fin.last c)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    exact ForMathlib.extendFun_of_mem _ _ hi
  · rw [show (multisliceLastColorSet (multislicePeelMap hsum A
        (multisliceToPeelFiber A w))).val.card = κ (Fin.last c) from
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)).property (Fin.last c),
        (Finset.mem_powersetCard.mp A.property).2]

/-- A uniform expectation is the iterated uniform expectation over the last-colour
positions and the remaining multislice. -/
theorem avg_peel_restriction {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) :
    Probability.avg F =
      Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        Probability.avg (peeledRestriction hsum A F)) := by
  let _ := multislicePeelSet_nonempty hsum
  let _ := Multislice.nonempty (lowerColorWeights_sum hsum)
  rw [← Probability.avg_equiv (multislicePeelEquiv hsum) F]
  exact Probability.avg_prod_eq_avg_avg (fun A w => F (multislicePeelEquiv hsum (A, w)))

end Slice.FKN
