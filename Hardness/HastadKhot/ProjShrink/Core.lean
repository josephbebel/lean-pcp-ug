import Hardness.HastadKhot.ProjShrink.Split

/-!
# Håstad's Lemma 6.9 at `ε = 1`

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Lemma 6.9 and
Appendix A.

The paper's `S^U_ε(β) = ε ∑_x min(s_x, ε⁻¹)` is, at `ε = 1`, exactly `|π_U(β)|`, and Lemma 6.9
reads

`E_U[|π_U(β)|⁻¹] ≤ |β|^{-c}`,  `c = 1/35`,

the expectation over a uniform choice of one position per block.  That is
`sum_inv_projCard_le` below, in the unnormalised form `∑_k ≤ 3^u · |β|^{-c}`.

## The proof

Appendix A reads the positions one block at a time.  After `j` blocks the elements of `β` are
partitioned into groups by what has been read, and the paper follows

`X^j = ∑_{groups} d^c`,  `F^j = (X^j)⁻¹`,

showing `E[F^{j+1} | F^j] ≤ F^j`; since `F^0 = |β|^{-c}` and `F^u = |π_U(β)|⁻¹`, the lemma
follows.  `key` is that supermartingale, unrolled into an induction on the number of *remaining*
blocks: a family of groups is a `Multiset (Finset _)` (multiplicities are harmless, and a
`Finset (Finset _)` would wrongly identify two groups with equal children), `wsum` is `X^j` and
`pcsum` is the number of readings.

One induction step is the paper's coupling: `exists_split` gives every group a fixed part `w`, a
bonus `b` and a separating position `p₀`; `Y p` is the paper's `Y^{j+1}` and lies in `[W, W+B]`
with `∑_p Y p = 3W + B`, so `chord3` bounds `∑_p (Y p)⁻¹` by `3(W + B/5)⁻¹`, and `W + B/5` already
dominates `X^j`.
-/

namespace Hardness.HastadKhot

open scoped BigOperators

namespace ProjShrink

variable {u : ℕ}

/-- The number of distinct readings of a family of groups: the paper's `|π_U(β)|`, split up along
the groups. -/
noncomputable def pcsum (k : Fin u → Fin 3) (M : Multiset (Finset (Fin u → Fin 3 → Bool))) : ℝ :=
  (M.map fun S => (projCard k S : ℝ)).sum

/-- The paper's `X^j = ∑_{groups} d^c`. -/
noncomputable def wsum (M : Multiset (Finset (Fin u → Fin 3 → Bool))) : ℝ :=
  (M.map fun S => ((S.card : ℝ)) ^ ((1 : ℝ) / 35)).sum

/-- The two children of every group of `M`, as one family. -/
noncomputable def children (p : Fin 3) (M : Multiset (Finset (Fin (u + 1) → Fin 3 → Bool))) :
    Multiset (Finset (Fin u → Fin 3 → Bool)) :=
  M.map (side p true) + M.map (side p false)

theorem pcsum_nonneg (k : Fin u → Fin 3) (M : Multiset (Finset (Fin u → Fin 3 → Bool))) :
    0 ≤ pcsum k M := by
  refine Multiset.sum_nonneg ?_
  intro x hx
  obtain ⟨S, -, rfl⟩ := Multiset.mem_map.1 hx
  positivity

theorem wsum_nonneg (M : Multiset (Finset (Fin u → Fin 3 → Bool))) : 0 ≤ wsum M := by
  refine Multiset.sum_nonneg ?_
  intro x hx
  obtain ⟨S, -, rfl⟩ := Multiset.mem_map.1 hx
  exact rpow_card_nonneg S

/-- A family containing a nonempty group has positive weight. -/
theorem wsum_pos {M : Multiset (Finset (Fin u → Fin 3 → Bool))} (hM : ∃ S ∈ M, S.Nonempty) :
    0 < wsum M := by
  obtain ⟨S, hSM, hS⟩ := hM
  have hmem : ((S.card : ℝ)) ^ ((1 : ℝ) / 35)
      ∈ M.map fun S => ((S.card : ℝ)) ^ ((1 : ℝ) / 35) := Multiset.mem_map_of_mem _ hSM
  have hle : ((S.card : ℝ)) ^ ((1 : ℝ) / 35) ≤ wsum M := by
    refine Multiset.single_le_sum ?_ _ hmem
    intro x hx
    obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 hx
    exact rpow_card_nonneg T
  have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have : (1 : ℝ) ≤ ((S.card : ℝ)) ^ ((1 : ℝ) / 35) := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 35) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hcard (by norm_num)
  linarith

/-- Reading a position in the first block turns the family into the family of children. -/
theorem pcsum_cons (p : Fin 3) (k : Fin u → Fin 3)
    (M : Multiset (Finset (Fin (u + 1) → Fin 3 → Bool))) :
    pcsum (Fin.cons p k) M = pcsum k (children p M) := by
  simp only [pcsum, children, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun S _ => ?_)
  rw [projCard_cons p k S]
  push_cast
  ring

/-- The weight of the family of children, group by group. -/
theorem wsum_children (p : Fin 3) (M : Multiset (Finset (Fin (u + 1) → Fin 3 → Bool))) :
    wsum (children p M) = (M.map fun S => sideSum p S).sum := by
  simp only [wsum, children, sideSum, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, ← Multiset.sum_map_add]

/-- A nonempty group has a nonempty child. -/
theorem children_nonempty {M : Multiset (Finset (Fin (u + 1) → Fin 3 → Bool))}
    (hM : ∃ S ∈ M, S.Nonempty) (p : Fin 3) : ∃ T ∈ children p M, T.Nonempty := by
  obtain ⟨S, hSM, b, hb⟩ := hM
  cases hbp : b 0 p
  · refine ⟨side p false S, ?_, ?_⟩
    · exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem _ hSM))
    · exact ⟨Fin.tail b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbp⟩, rfl⟩⟩
  · refine ⟨side p true S, ?_, ?_⟩
    · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hSM))
    · exact ⟨Fin.tail b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbp⟩, rfl⟩⟩

/-- With no blocks left, every group is empty or a single point, and the weight is the number of
readings. -/
theorem projCard_zero (k : Fin 0 → Fin 3) (S : Finset (Fin 0 → Fin 3 → Bool)) :
    ((projCard k S : ℕ) : ℝ) = ((S.card : ℝ)) ^ ((1 : ℝ) / 35) := by
  have hinj : Set.InjOn (restrictAt k) S := fun a _ b _ _ => Subsingleton.elim a b
  have h1 : projCard k S = S.card := Finset.card_image_of_injOn hinj
  have h2 : S.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b
  rw [h1]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h | h <;> rw [h]
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
  · rw [Nat.cast_one, Real.one_rpow]

/-- **Håstad's Appendix A, at `ε = 1`.**  The supermartingale `E[F^{j+1} | F^j] ≤ F^j`, unrolled
over the remaining blocks: the average over the readings of the inverse number of readings is at
most the inverse weight of the family of groups. -/
theorem key : ∀ (u : ℕ) (M : Multiset (Finset (Fin u → Fin 3 → Bool))),
    (∃ S ∈ M, S.Nonempty) →
    (∑ k : Fin u → Fin 3, (pcsum k M)⁻¹) ≤ (3 : ℝ) ^ u * (wsum M)⁻¹ := by
  intro u
  induction u with
  | zero =>
      intro M hM
      have hpc : ∀ k : Fin 0 → Fin 3, pcsum k M = wsum M := by
        intro k
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun S _ => ?_)
        exact projCard_zero k S
      rw [Fintype.sum_unique (f := fun k : Fin 0 → Fin 3 => (pcsum k M)⁻¹), hpc]
      simp
  | succ u ih =>
      intro M hM
      classical
      choose w b p₀ hb0 hbw hw1 hpay hall hsep using
        fun S : Finset (Fin (u + 1) → Fin 3 → Bool) => exists_split S
      have hw0 : ∀ S, 0 ≤ w S := fun S => le_trans (hb0 S) (hbw S)
      set W : ℝ := (M.map w).sum with hWdef
      set B : ℝ := (M.map b).sum with hBdef
      set Y : Fin 3 → ℝ := fun p => (M.map fun S => w S + if p = p₀ S then b S else 0).sum
        with hYdef
      -- positivity of the fixed part
      have hW : 0 < W := by
        obtain ⟨S, hSM, hS⟩ := hM
        have hmem : w S ∈ M.map w := Multiset.mem_map_of_mem _ hSM
        have hle : w S ≤ W := by
          refine Multiset.single_le_sum ?_ _ hmem
          intro x hx
          obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 hx
          exact hw0 T
        have := hw1 S hS
        linarith
      have hB0 : 0 ≤ B := by
        refine Multiset.sum_nonneg ?_
        intro x hx
        obtain ⟨T, -, rfl⟩ := Multiset.mem_map.1 hx
        exact hb0 T
      have hBW : B ≤ W := Multiset.sum_map_le_sum_map _ _ fun S _ => hbw S
      -- the three values of the coupled variable
      have hlb : ∀ p, W ≤ Y p := by
        intro p
        refine Multiset.sum_map_le_sum_map _ _ fun S _ => ?_
        by_cases h : p = p₀ S <;> simp [h, hb0 S]
      have hWB : W + B = (M.map fun S => w S + b S).sum := by
        rw [hWdef, hBdef, Multiset.sum_map_add]
      have hub : ∀ p, Y p ≤ W + B := by
        intro p
        rw [hWB]
        refine Multiset.sum_map_le_sum_map _ _ fun S _ => ?_
        by_cases h : p = p₀ S <;> simp [h, hb0 S]
      have hsum : 3 * W + B ≤ ∑ p, Y p := by
        have h3 : (3 : ℝ) * W + B = (M.map fun S => 3 * w S + b S).sum := by
          rw [hWdef, hBdef, Multiset.sum_map_add, Multiset.sum_map_mul_left]
        rw [h3, Fin.sum_univ_three, hYdef]
        simp only
        rw [← Multiset.sum_map_add, ← Multiset.sum_map_add]
        refine le_of_eq (congrArg Multiset.sum (Multiset.map_congr rfl fun S _ => ?_))
        rcases (by decide : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2) (p₀ S) with h | h | h <;>
          simp [h] <;> ring
      -- the coupled variable is dominated by the weight of the children
      have hYZ : ∀ p, Y p ≤ wsum (children p M) := by
        intro p
        rw [wsum_children]
        refine Multiset.sum_map_le_sum_map _ _ fun S _ => ?_
        by_cases h : p = p₀ S
        · subst h
          simpa using hsep S
        · simpa [h] using hall S p
      -- the family's own weight is paid for
      have hpayM : wsum M ≤ W + B / 5 := by
        have h5 : W + B / 5 = (M.map fun S => w S + b S / 5).sum := by
          rw [hWdef, hBdef, Multiset.sum_map_add]
          congr 1
          rw [div_eq_mul_inv, ← Multiset.sum_map_mul_right]
          exact congrArg Multiset.sum (Multiset.map_congr rfl fun S _ => by ring)
        rw [h5]
        exact Multiset.sum_map_le_sum_map _ _ fun S _ => hpay S
      have hre : (∑ k : Fin (u + 1) → Fin 3, (pcsum k M)⁻¹)
          = ∑ p : Fin 3, ∑ k : Fin u → Fin 3, (pcsum (Fin.cons p k) M)⁻¹ := by
        rw [← Fintype.sum_prod_type'
          (f := fun (p : Fin 3) (k : Fin u → Fin 3) => (pcsum (Fin.cons p k) M)⁻¹)]
        exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (u + 1) => Fin 3)) _ _
          fun _ => rfl).symm
      have hstep : ∀ p : Fin 3, (∑ k : Fin u → Fin 3, (pcsum (Fin.cons p k) M)⁻¹)
          ≤ (3 : ℝ) ^ u * (Y p)⁻¹ := by
        intro p
        have h1 : (∑ k : Fin u → Fin 3, (pcsum (Fin.cons p k) M)⁻¹)
            ≤ (3 : ℝ) ^ u * (wsum (children p M))⁻¹ := by
          simp only [pcsum_cons]
          exact ih _ (children_nonempty hM p)
        have hYpos : 0 < Y p := lt_of_lt_of_le hW (hlb p)
        have h2 : (wsum (children p M))⁻¹ ≤ (Y p)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le hYpos (hYZ p)
        have h3 : (3 : ℝ) ^ u * (wsum (children p M))⁻¹ ≤ (3 : ℝ) ^ u * (Y p)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hchord : ∑ p : Fin 3, (Y p)⁻¹ ≤ 3 * (W + B / 5)⁻¹ :=
        chord3 hW hB0 hBW hlb hub hsum
      have hfinal : (3 : ℝ) ^ u * (3 * (W + B / 5)⁻¹) ≤ (3 : ℝ) ^ (u + 1) * (wsum M)⁻¹ := by
        have hden : 0 < W + B / 5 := by linarith
        have h1 : (W + B / 5)⁻¹ ≤ (wsum M)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (wsum_pos hM) hpayM
        have h2 : (3 : ℝ) ^ (u + 1) = (3 : ℝ) ^ u * 3 := by ring
        rw [h2, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (by positivity)
      calc (∑ k : Fin (u + 1) → Fin 3, (pcsum k M)⁻¹)
          = ∑ p : Fin 3, ∑ k : Fin u → Fin 3, (pcsum (Fin.cons p k) M)⁻¹ := hre
        _ ≤ ∑ p : Fin 3, (3 : ℝ) ^ u * (Y p)⁻¹ := Finset.sum_le_sum fun p _ => hstep p
        _ = (3 : ℝ) ^ u * ∑ p : Fin 3, (Y p)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (3 : ℝ) ^ u * (3 * (W + B / 5)⁻¹) :=
            mul_le_mul_of_nonneg_left hchord (by positivity)
        _ ≤ (3 : ℝ) ^ (u + 1) * (wsum M)⁻¹ := hfinal

/-- **Håstad's Lemma 6.9 at `ε = 1`**, for a single set of answers:

`∑_k |π_k(β)|⁻¹ ≤ 3^u |β|^{-1/35}`,

the sum over the `3^u` ways of reading one position per block. -/
theorem sum_inv_projCard_le (β : Finset (Fin u → Fin 3 → Bool)) (hne : β.Nonempty) :
    (∑ k : Fin u → Fin 3, ((projCard k β : ℝ))⁻¹)
      ≤ (3 : ℝ) ^ u * (β.card : ℝ) ^ (-(1 : ℝ) / 35) := by
  have h := key u {β} ⟨β, Multiset.mem_singleton_self β, hne⟩
  simp only [pcsum, wsum, Multiset.map_singleton, Multiset.sum_singleton] at h
  rw [show (-(1 : ℝ) / 35) = -((1 : ℝ) / 35) by ring,
    Real.rpow_neg (Nat.cast_nonneg _)]
  exact h

end ProjShrink

end Hardness.HastadKhot
