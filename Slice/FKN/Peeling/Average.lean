import Probability.Average.Basic
import Slice.FKN.MainTheorems

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

set_option maxHeartbeats 1000000 in
theorem avg_multislice_peel_test {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) :
    Probability.avg F =
      Probability.avg (fun p : (Σ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
          FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
            (Finset.univ.erase (Fin.last c)) κ) =>
        F (multislicePeelMap hsum p.1 p.2)) := by
  let Sigma := (Σ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
    FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
      (Finset.univ.erase (Fin.last c)) κ)
  let G : Sigma → ℝ := fun p => F (multislicePeelMap hsum p.1 p.2)
  have hsumF := sum_multislice_peel_last hsum F
  have hsumOne := sum_multislice_peel_last hsum
    (fun _ : Multislice m (c + 1) κ => (1 : ℝ))
  have hSigmaOne :
      (∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ, (1 : ℝ)) =
        ∑ p : Sigma, (1 : ℝ) := by
    exact (Fintype.sum_sigma' (fun (A : peelSetType (α := Fin (c + 1))
      (a := Fin.last c) κ)
      (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
        (Finset.univ.erase (Fin.last c)) κ) => (1 : ℝ))).symm
  have hcard : (Fintype.card (Multislice m (c + 1) κ) : ℝ) =
      Fintype.card Sigma := by
    calc
      (Fintype.card (Multislice m (c + 1) κ) : ℝ) =
          ∑ u : Multislice m (c + 1) κ, (1 : ℝ) := by
            simp
      _ = ∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
          ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
            (Finset.univ.erase (Fin.last c)) κ, (1 : ℝ) := hsumOne
      _ = ∑ p : Sigma, (1 : ℝ) := hSigmaOne
      _ = Fintype.card Sigma := by simp
  unfold Probability.avg
  change (∑ u : Multislice m (c + 1) κ, F u) /
      (Fintype.card (Multislice m (c + 1) κ) : ℝ) =
    (∑ p : Sigma, F (multislicePeelMap hsum p.1 p.2)) /
      (Fintype.card Sigma : ℝ)
  have hSigmaF :
      (∑ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        ∑ v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
          (Finset.univ.erase (Fin.last c)) κ,
          F (multislicePeelMap hsum A v)) =
        ∑ p : Sigma, F (multislicePeelMap hsum p.1 p.2) := by
    exact (Fintype.sum_sigma' (fun (A : peelSetType (α := Fin (c + 1))
      (a := Fin.last c) κ)
      (v : FiberFun {x : Fin m // x ∉ A.1} (Fin (c + 1))
        (Finset.univ.erase (Fin.last c)) κ) =>
        F (multislicePeelMap hsum A v))).symm
  rw [hsumF]
  rw [hSigmaF]
  rw [hcard]

end Slice.FKN
