import Slice.FKN.MainTheorems

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

def fiberUnivEquiv2 {m c : ℕ} (κ : Fin c → ℕ) :
    Multislice m c κ ≃ FiberFun (Fin m) (Fin c) (Finset.univ : Finset (Fin c)) κ :=
  Equiv.subtypeEquivRight (fun u =>
    ⟨fun h i _ => h i, fun h i => h i (Finset.mem_univ i)⟩)

def fiberInsertUnivEquiv2 {m c : ℕ} {κ : Fin (c + 1) → ℕ}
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

lemma peel_sum_last2 {m c : ℕ} {κ : Fin (c + 1) → ℕ}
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

def peelMapMultislice2 {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ) : Multislice m (c + 1) κ := by
  let hset : insert (Fin.last c) (Finset.univ.erase (Fin.last c)) =
      (Finset.univ : Finset (Fin (c + 1))) := by simp
  let eIns := fiberInsertUnivEquiv2 (m := m) (κ := κ) hset
  let eAll := fiberUnivEquiv2 (m := m) κ
  exact eAll.symm (eIns (peelMap (Finset.notMem_erase (Fin.last c) Finset.univ)
    (peel_sum_last2 hsum) ⟨A, v⟩))

set_option maxHeartbeats 1000000 in
theorem sum_multislice_peel_test2 {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) :
    (∑ u : Multislice m (c + 1) κ, F u) =
      ∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ,
          F (peelMapMultislice2 hsum A v) := by
  let hset : insert (Fin.last c) (Finset.univ.erase (Fin.last c)) =
      (Finset.univ : Finset (Fin (c + 1))) := by simp
  let eIns := fiberInsertUnivEquiv2 (m := m) (κ := κ) hset
  let eAll := fiberUnivEquiv2 (m := m) κ
  have h := sum_fiberFun_peel (Finset.notMem_erase (Fin.last c) Finset.univ)
    (peel_sum_last2 hsum)
    (fun u => F (eAll.symm (eIns u)))
  have hIns :
      (∑ u : FiberFun (Fin m) (Fin (c + 1))
        (insert (Fin.last c) (Finset.univ.erase (Fin.last c))) κ,
        F (eAll.symm (eIns u))) =
        ∑ w : FiberFun (Fin m) (Fin (c + 1))
          (Finset.univ : Finset (Fin (c + 1))) κ, F (eAll.symm w) := by
    exact eIns.sum_comp (fun w => F (eAll.symm w))
  have hAll :
      (∑ u : Multislice m (c + 1) κ, F u) =
        ∑ w : FiberFun (Fin m) (Fin (c + 1))
          (Finset.univ : Finset (Fin (c + 1))) κ, F (eAll.symm w) := by
    exact eAll.sum_comp (fun w => F (eAll.symm w))
  calc
    (∑ u : Multislice m (c + 1) κ, F u) =
        ∑ u : FiberFun (Fin m) (Fin (c + 1))
          (insert (Fin.last c) (Finset.univ.erase (Fin.last c))) κ,
          F (eAll.symm (eIns u)) := by
      rw [hIns, ← hAll]
    _ = ∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ,
          F (eAll.symm (eIns (peelMap (Finset.notMem_erase (Fin.last c) Finset.univ)
            (peel_sum_last2 hsum) ⟨A, v⟩))) := h
    _ = ∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ,
          F (peelMapMultislice2 hsum A v) := by
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro v hv
      rfl

end Slice.FKN
