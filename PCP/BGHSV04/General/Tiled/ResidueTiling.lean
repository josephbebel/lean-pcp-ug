import PCP.RobustLTC.Basic

/-!
# Tiling a finite type by a fixed number of positions

`PCP.BGHSV04.General.Window.FixedInputWidth` uses, in place of the input-side repetition
`Fin rep × S` of `proximityInputSlotRep` (whose cardinality `rep · |S|` depends on the sampled
canonical line), a fixed number `w` of positions that tile `S`. This file proves the part of that
construction that does not depend on the carrier: the residue tiling `Fin w → S`, its
surjectivity when `|S| ≤ w`, its fibre-count lower bound, and the resulting comparison of relative
Hamming distances.

The tiling is not exactly balanced (fibres have size `⌊w/|S|⌋` or `⌈w/|S|⌉`), so relative
distances are preserved only up to `|S|/w` (`relativeDistance_finResidueTile_ge`). The width
`w = ⌈6C/γ⌉` of §8.3 is chosen to make this error at most `γ/6`.
-/

namespace PCP.BGHSV04
section

open Finset

noncomputable section

variable {S : Type*} [Fintype S] [Nonempty S]

/-- The **residue tiling** of a nonempty finite type `S` by `w` positions: position `i` addresses
the element of `S` with index `i % |S|`.  Its fibres are the residue classes, so they all have size
`⌊w/|S|⌋` or `⌈w/|S|⌉`. -/
def finResidueTile (S : Type*) [Fintype S] [Nonempty S] (w : ℕ) (i : Fin w) : S :=
  (Fintype.equivFin S).symm ⟨(i : ℕ) % Fintype.card S, Nat.mod_lt _ Fintype.card_pos⟩

/-- As soon as there are at least as many positions as elements, every element is addressed. -/
theorem finResidueTile_surjective {w : ℕ} (hw : Fintype.card S ≤ w) :
    Function.Surjective (finResidueTile S w) := by
  intro s
  refine ⟨⟨(Fintype.equivFin S s : ℕ), lt_of_lt_of_le (Fintype.equivFin S s).isLt hw⟩, ?_⟩
  have hidx : (⟨(Fintype.equivFin S s : ℕ) % Fintype.card S,
      Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card S)) = Fintype.equivFin S s := by
    apply Fin.ext
    simpa using Nat.mod_eq_of_lt (Fintype.equivFin S s).isLt
  simp [finResidueTile, hidx]

omit [Nonempty S] in
/-- The index bound behind the tiling's fibre count: the `a`-th repetition of the `s`-th residue
class sits below `w` whenever `a < w / |S|`. -/
theorem finResidueTile_index_lt {w : ℕ} (s : S) (a : Fin (w / Fintype.card S)) :
    (Fintype.equivFin S s : ℕ) + (a : ℕ) * Fintype.card S < w := by
  have h2 : ((a : ℕ) + 1) * Fintype.card S ≤ (w / Fintype.card S) * Fintype.card S :=
    Nat.mul_le_mul_right _ a.isLt
  calc (Fintype.equivFin S s : ℕ) + (a : ℕ) * Fintype.card S
      < Fintype.card S + (a : ℕ) * Fintype.card S :=
        Nat.add_lt_add_right (Fintype.equivFin S s).isLt _
    _ = ((a : ℕ) + 1) * Fintype.card S := by ring
    _ ≤ (w / Fintype.card S) * Fintype.card S := h2
    _ ≤ w := Nat.div_mul_le_self _ _

/-- **The tiling's fibre count.**  A predicate on `S` pulls back along the tiling to at least
`⌊w/|S|⌋` times as many positions as its own support: every residue class is addressed at least
that often. -/
theorem card_filter_finResidueTile_ge {w : ℕ} (p : S → Prop) [DecidablePred p] :
    (univ.filter p).card * (w / Fintype.card S) ≤
      (univ.filter fun i : Fin w => p (finResidueTile S w i)).card := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  obtain ⟨g, hval⟩ : ∃ g : S × Fin (w / Fintype.card S) → Fin w,
      ∀ q, (g q : ℕ) = (Fintype.equivFin S q.1 : ℕ) + (q.2 : ℕ) * Fintype.card S :=
    ⟨fun q => ⟨((Fintype.equivFin S q.1 : ℕ) + (q.2 : ℕ) * Fintype.card S) % w, Nat.mod_lt _ hw⟩,
      fun q => Nat.mod_eq_of_lt (finResidueTile_index_lt q.1 q.2)⟩
  have htile : ∀ q, finResidueTile S w (g q) = q.1 := by
    intro q
    have hmod : (g q : ℕ) % Fintype.card S = (Fintype.equivFin S q.1 : ℕ) := by
      rw [hval, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (Fintype.equivFin S q.1).isLt
    show (Fintype.equivFin S).symm ⟨(g q : ℕ) % Fintype.card S, _⟩ = q.1
    rw [show (⟨(g q : ℕ) % Fintype.card S, Nat.mod_lt _ Fintype.card_pos⟩ :
      Fin (Fintype.card S)) = Fintype.equivFin S q.1 from Fin.val_injective hmod,
      Equiv.symm_apply_apply]
  have hmaps : ∀ q ∈ (univ.filter p) ×ˢ (univ : Finset (Fin (w / Fintype.card S))),
      g q ∈ univ.filter fun i : Fin w => p (finResidueTile S w i) := by
    intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [htile]
    exact hq.1
  have hinj : Set.InjOn g
      (((univ.filter p) ×ˢ (univ : Finset (Fin (w / Fintype.card S))) : Finset _) : Set _) := by
    intro q _ q' _ hqq
    have h1 : q.1 = q'.1 := by
      have := congrArg (finResidueTile S w) hqq
      rwa [htile, htile] at this
    have hv : (Fintype.equivFin S q.1 : ℕ) + (q.2 : ℕ) * Fintype.card S =
        (Fintype.equivFin S q'.1 : ℕ) + (q'.2 : ℕ) * Fintype.card S := by
      rw [← hval, ← hval, hqq]
    rw [h1] at hv
    have h2 : (q.2 : ℕ) * Fintype.card S = (q'.2 : ℕ) * Fintype.card S := by omega
    exact Prod.ext h1 (Fin.val_injective
      (Nat.eq_of_mul_eq_mul_right Fintype.card_pos h2))
  simpa [Finset.card_product] using Finset.card_le_card_of_injOn g hmaps hinj

/-- The arithmetic core of `relativeDistance_finResidueTile_ge`: an unbalanced tiling loses at most
one whole residue class, i.e. a relative `|S|/w`. -/
theorem tiling_distance_arith {H K d w : ℝ} (hK : 0 < K) (hw : 0 < w) (hH0 : 0 ≤ H)
    (hHK : H ≤ K) (hd : w ≤ d * K + K) :
    H / K - K / w ≤ H * d / w := by
  have hsum : H * d / w + K / w = (H * d + K) / w := by ring
  have hmain : H / K ≤ (H * d + K) / w := by
    rw [div_le_div_iff₀ hK hw]
    nlinarith [mul_le_mul_of_nonneg_left hd hH0]
  linarith

/-- **The tiling preserves relative Hamming distance up to `|S|/w`.** The exactly balanced
repetition `Fin rep × S` preserves it exactly (`relativeDistance_repeat_eq`); the loss here comes
from the imbalance of the tiling. -/
theorem relativeDistance_finResidueTile_ge {A : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
    {w : ℕ} (hw : Fintype.card S ≤ w) (x y : S → A) :
    PCP.RobustLTC.relativeDistance x y - (Fintype.card S : ℝ) / (w : ℝ) ≤
      PCP.RobustLTC.relativeDistance (fun i : Fin w => x (finResidueTile S w i))
        (fun i : Fin w => y (finResidueTile S w i)) := by
  have hK0 : 0 < Fintype.card S := Fintype.card_pos
  have hw0 : 0 < w := lt_of_lt_of_le hK0 hw
  have hcount := card_filter_finResidueTile_ge (S := S) (w := w) (fun s => x s ≠ y s)
  have hHK : (univ.filter fun s : S => x s ≠ y s).card ≤ Fintype.card S :=
    le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_univ))
  have hdK : w ≤ (w / Fintype.card S) * Fintype.card S + Fintype.card S := by
    calc w = Fintype.card S * (w / Fintype.card S) + w % Fintype.card S :=
          (Nat.div_add_mod w (Fintype.card S)).symm
      _ ≤ Fintype.card S * (w / Fintype.card S) + Fintype.card S :=
          Nat.add_le_add_left (Nat.mod_lt _ hK0).le _
      _ = (w / Fintype.card S) * Fintype.card S + Fintype.card S := by ring
  have harith := tiling_distance_arith
    (H := ((univ.filter fun s : S => x s ≠ y s).card : ℝ))
    (K := (Fintype.card S : ℝ)) (d := ((w / Fintype.card S : ℕ) : ℝ)) (w := (w : ℝ))
    (by exact_mod_cast hK0) (by exact_mod_cast hw0) (Nat.cast_nonneg _)
    (by exact_mod_cast hHK) (by exact_mod_cast hdK)
  have hstep : ((univ.filter fun s : S => x s ≠ y s).card : ℝ) *
      ((w / Fintype.card S : ℕ) : ℝ) / (w : ℝ) ≤
      ((univ.filter fun i : Fin w => x (finResidueTile S w i) ≠ y (finResidueTile S w i)).card : ℝ)
        / (w : ℝ) := by
    have hnum : ((univ.filter fun s : S => x s ≠ y s).card : ℝ) *
        ((w / Fintype.card S : ℕ) : ℝ) ≤
        ((univ.filter fun i : Fin w =>
          x (finResidueTile S w i) ≠ y (finResidueTile S w i)).card : ℝ) := by
      exact_mod_cast hcount
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  simpa [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance] using
    le_trans harith hstep

end

end
end PCP.BGHSV04
