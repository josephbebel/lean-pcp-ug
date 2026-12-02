import Hardness.BhangaleKhot.GMR.Local

/-!
# GMR08 Definition 4.1 and Lemmas 4.3, 6.3, 7.3: coarsening, decoding sets, and the
per-vertex soundness bound

References are to Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08).

For an ordering `O` of the vertices `B × [m]^L` of the reduction, the **`t`-coarsening** at a left
vertex `u` (GMR08 Definition 4.1) cuts the order into `t` consecutive blocks of (almost) equal mass
under the distribution of `(v, z)` (`v` the right endpoint of a random edge at `u`, `z` uniform).
We use the cumulative mass `cum v` and put `v` into block `⌊t · cum v⌋` (`blk`); every block has
mass `≤ 1/t + m^{-L}` (`blk_mass_le`).

**Decoding sets** (GMR08 Definition 4.2 / Lemma 4.3).  On a single long code `b` the blocks of any
coarsening are *rank intervals* `{z : r₁ ≤ rank_b z < r₂}` of `b`'s own order (`blk_iff_rank`).
`Sdec O a τ N b` is the set of coordinates that are `τ/8`-influential for `T_a` of one of the
`(N+1)²` *net* rank intervals; it has size `≤ (N+1)² · 8 / (τ (1 - a²))` (`card_Sdec_le`, from
GMR08 Lemma 3.5), and every rank interval whose `T_a`-influence at `j` is `≥ τ/2` has `j ∈ Sdec`
(`influence_lt_of_not_mem_Sdec`).

`local_bound` is GMR08 Theorem 7.5 at one left vertex: if no coordinate `k` has
`Pr_e[π_e⁻¹ k ∈ Sdec(v_e)] ≥ τ/4`, then the local value is `≤ ½ + η + ½((2/t)^c + t ε'')`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset UniqueGames UniqueGames UniqueGames.RichGames UniqueGames Hardness.BhangaleKhot.MaxAcyclic UniqueGames

variable {n L : ℕ} {B : Type*} [DecidableEq B] {E : Type*} [Fintype E] (wE : E → ℝ) (rb : E → B)
  {α : Type*} [LinearOrder α] (O : B × (Fin L → Fin (n + 1)) → α)

/-- The number of long-code points, `M = m^L`. -/
abbrev Mn (n L : ℕ) : ℕ := (n + 1) ^ L

theorem card_pt : Fintype.card (Fin L → Fin (n + 1)) = Mn n L := by
  simp [Mn]

theorem Mn_pos : 0 < Mn n L := by positivity

theorem sum_pt_one : ∑ _z : Fin L → Fin (n + 1), (1 : ℝ) = (Mn n L : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, card_pt, nsmul_eq_mul, mul_one]

/-! ## The long-code toolkit on `Fin`-valued points

The long codes of `UniqueGames.LongCode` live on `Fin L → ZMod (n+1)`, the reduction on
`Fin L → Fin (n+1)`; the two types are definitionally equal but not reducibly so, so `rw` does not
move terms between them.  `nz` and `infl` are the noise operator and the influence for
`Fin`-valued points, and the lemmas below restate the toolkit of
`Hardness.BhangaleKhot.GMR.Noise` for them. -/

/-- Reading a point through a permutation: `(x ∘ π)_i = x_{π i}`. -/
def pp (π : Equiv.Perm (Fin L)) (x : Fin L → Fin (n + 1)) : Fin L → Fin (n + 1) := fun i => x (π i)

/-- The noise operator `T_a` on functions of `Fin`-valued points. -/
def nz (a : ℝ) (f : (Fin L → Fin (n + 1)) → ℝ) : (Fin L → Fin (n + 1)) → ℝ :=
  longCodeNoise (q := n + 1) a f

/-- The influence of a coordinate, for functions of `Fin`-valued points. -/
def infl (f : (Fin L → Fin (n + 1)) → ℝ) (j : Fin L) : ℝ := longCodeInfluence (q := n + 1) f j

theorem card_lcp : (Fintype.card (LongCodePoint (n + 1) L) : ℝ) = (Mn n L : ℝ) := by
  simp [Mn, ZMod.card]

theorem noise_add_fn {q : ℕ} [NeZero q] (a : ℝ) (f g : LongCodeRealFunc q L) :
    longCodeNoise (q := q) a (fun x => f x + g x)
      = fun x => longCodeNoise (q := q) a f x + longCodeNoise (q := q) a g x := by
  funext x
  unfold longCodeNoise
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem nz_add (a : ℝ) (f g : (Fin L → Fin (n + 1)) → ℝ) :
    nz a (fun x => f x + g x) = fun x => nz a f x + nz a g x :=
  noise_add_fn (q := n + 1) a f g

theorem noise_wsum_perm {q : ℕ} [NeZero q] (a : ℝ) (w : E → ℝ) (π : E → Equiv.Perm (Fin L))
    (H : E → LongCodeRealFunc q L) :
    longCodeNoise (q := q) a (fun x => ∑ e, w e * H e (permPt (π e) x))
      = fun x => ∑ e, w e * longCodeNoise (q := q) a (H e) (permPt (π e) x) := by
  have h := noise_sum (q := q) (L := L) univ a w (fun e x => H e (permPt (π e) x))
  rw [h]
  funext x
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [noise_comp_permPt]

theorem nz_wsum_pp (a : ℝ) (w : E → ℝ) (π : E → Equiv.Perm (Fin L))
    (H : E → (Fin L → Fin (n + 1)) → ℝ) :
    nz a (fun x => ∑ e, w e * H e (pp (π e) x)) = fun x => ∑ e, w e * nz a (H e) (pp (π e) x) :=
  noise_wsum_perm (q := n + 1) a w π H

theorem infl_nonneg (f : (Fin L → Fin (n + 1)) → ℝ) (j : Fin L) : 0 ≤ infl f j :=
  longCodeInfluence_nonneg (q := n + 1) f j

theorem infl_add_le (f g : (Fin L → Fin (n + 1)) → ℝ) (j : Fin L) :
    infl (fun x => f x + g x) j ≤ 2 * infl f j + 2 * infl g j :=
  influence_add_le (q := n + 1) f g j

theorem infl_wsum_le (w : E → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (H : E → (Fin L → Fin (n + 1)) → ℝ) (i : Fin L) :
    infl (fun x => ∑ e, w e * H e x) i ≤ ∑ e, w e * infl (H e) i :=
  influence_wsum_le (q := n + 1) univ w (fun e _ => hw0 e) hw1 H i

theorem infl_comp_pp (π : Equiv.Perm (Fin L)) (h : (Fin L → Fin (n + 1)) → ℝ) (k : Fin L) :
    infl (fun x => h (pp π x)) k = infl h (π.symm k) :=
  influence_comp_permPt (q := n + 1) π h k

theorem influence_le_two_sum (h : LongCodeRealFunc (n + 1) L) (j : Fin L) :
    longCodeInfluence h j ≤ 2 * ((∑ x : LongCodePoint (n + 1) L, h x ^ 2) / (Mn n L : ℝ)) := by
  have := influence_le_two_avg_sq h j
  unfold Probability.avg at this
  rwa [card_lcp] at this

theorem infl_le_two (h : (Fin L → Fin (n + 1)) → ℝ) (j : Fin L) :
    infl h j ≤ 2 * ((∑ z : Fin L → Fin (n + 1), h z ^ 2) / (Mn n L : ℝ)) :=
  influence_le_two_sum (n := n) h j

theorem sum_sq_nz_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : (Fin L → Fin (n + 1)) → ℝ) :
    ∑ z : Fin L → Fin (n + 1), nz a h z ^ 2 ≤ ∑ z : Fin L → Fin (n + 1), h z ^ 2 :=
  sum_sq_noise_le (q := n + 1) ha0 ha1 h

theorem nz_mem_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {h : (Fin L → Fin (n + 1)) → ℝ}
    (hh : ∀ z, h z ∈ Set.Icc (0 : ℝ) 1) (z : Fin L → Fin (n + 1)) : nz a h z ∈ Set.Icc (0 : ℝ) 1 :=
  noise_mem_Icc (q := n + 1) ha0 ha1 hh z

theorem sum_influence_noise_le' {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (h : LongCodeRealFunc (n + 1) L) :
    ∑ k : Fin L, longCodeInfluence (longCodeNoise (q := n + 1) a h) k
      ≤ ((∑ x : LongCodePoint (n + 1) L, h x ^ 2) / (Mn n L : ℝ)) / (1 - a ^ 2) := by
  have := sum_influence_noise_le ha0 ha1 h
  unfold Probability.avg at this
  rwa [card_lcp] at this

theorem sum_infl_nz_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (h : (Fin L → Fin (n + 1)) → ℝ) :
    ∑ k : Fin L, infl (nz a h) k
      ≤ ((∑ z : Fin L → Fin (n + 1), h z ^ 2) / (Mn n L : ℝ)) / (1 - a ^ 2) :=
  sum_influence_noise_le' (n := n) ha0 ha1 h

theorem sum_pp (π : Equiv.Perm (Fin L)) (f : (Fin L → Fin (n + 1)) → ℝ) :
    ∑ x : Fin L → Fin (n + 1), f (pp π x) = ∑ z : Fin L → Fin (n + 1), f z :=
  Fintype.sum_equiv (permEquiv (q := n + 1) π) _ _ fun _ => rfl

/-! ## The cumulative mass and the coarsening -/

/-- The cumulative mass `Pr_{e, z}[O(v_e, z) < O v]`. -/
def cum (v : B × (Fin L → Fin (n + 1))) : ℝ :=
  ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if O (rb e, z) < O v then 1 else 0)

theorem cum_mono (hw0 : ∀ e, 0 ≤ wE e) {v w : B × (Fin L → Fin (n + 1))} (h : O v ≤ O w) :
    cum wE rb O v ≤ cum wE rb O w := by
  unfold cum
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z _ => ?_
  have : 0 ≤ wE e / (Mn n L : ℝ) := div_nonneg (hw0 e) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ this
  split_ifs with h1 h2 <;> norm_num
  exact h2 (lt_of_lt_of_le h1 h)

theorem cum_nonneg (hw0 : ∀ e, 0 ≤ wE e) (v : B × (Fin L → Fin (n + 1))) :
    0 ≤ cum wE rb O v :=
  Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (div_nonneg (hw0 e) (Nat.cast_nonneg _)) (by split_ifs <;> norm_num)

/-- **The `t`-coarsening** (GMR08 Definition 4.1): block `min(⌊t · cum v⌋, t - 1)`. -/
def blk {t : ℕ} (ht : 0 < t) (v : B × (Fin L → Fin (n + 1))) : Fin t :=
  ⟨min ⌊(t : ℝ) * cum wE rb O v⌋₊ (t - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

theorem blk_mono (hw0 : ∀ e, 0 ≤ wE e) {t : ℕ} (ht : 0 < t) {v w : B × (Fin L → Fin (n + 1))}
    (h : O v ≤ O w) : blk wE rb O ht v ≤ blk wE rb O ht w := by
  rw [Fin.le_def]
  simp only [blk]
  exact min_le_min_right _ (Nat.floor_le_floor
    (mul_le_mul_of_nonneg_left (cum_mono wE rb O hw0 h) (Nat.cast_nonneg _)))

/-- The mass of the pairs at a vertex is at most `m^{-L}`. -/
theorem atom_le (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) (v : B × (Fin L → Fin (n + 1))) :
    ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if (rb e, z) = v then 1 else 0)
      ≤ 1 / (Mn n L : ℝ) := by
  calc ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if (rb e, z) = v then 1 else 0)
      ≤ ∑ e, wE e / (Mn n L : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h0 : 0 ≤ wE e / (Mn n L : ℝ) := div_nonneg (hw0 e) (Nat.cast_nonneg _)
        calc ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if (rb e, z) = v then 1 else 0)
            ≤ ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if z = v.2 then 1 else 0) := by
              refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ h0
              split_ifs with h1 h2 <;> norm_num
              exact h2 (by rw [← h1])
          _ = wE e / (Mn n L : ℝ) := by simp
    _ = 1 / (Mn n L : ℝ) := by rw [← Finset.sum_div, hw1]

/-- The total mass of the pairs is `1`. -/
theorem sum_pair_mass (hw1 : ∑ e, wE e = 1) :
    ∑ e, ∑ _z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) = 1 := by
  have hM : (0 : ℝ) < Mn n L := by exact_mod_cast Mn_pos
  simp only [Finset.sum_const, Finset.card_univ, card_pt, nsmul_eq_mul]
  have h : ∀ x, (Mn n L : ℝ) * (wE x / (Mn n L : ℝ)) = wE x := fun x => by field_simp
  simp only [h, hw1]

/-- **Block masses** (GMR08 Definition 4.1): every block of the coarsening has mass
`≤ 1/t + m^{-L}`, provided `O` is injective on the vertices in play. -/
theorem blk_mass_le (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1)
    (hinj : ∀ e e' z z', O (rb e, z) = O (rb e', z') → (rb e, z) = (rb e', z'))
    {t : ℕ} (ht : 0 < t) (i : Fin t) :
    ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) *
        (if blk wE rb O ht (rb e, z) = i then 1 else 0)
      ≤ 1 / t + 1 / (Mn n L : ℝ) := by
  have hM : (0 : ℝ) < Mn n L := by exact_mod_cast Mn_pos
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set ν : E → (Fin L → Fin (n + 1)) → ℝ := fun e _ => wE e / (Mn n L : ℝ) with hν
  have hν0 : ∀ e z, 0 ≤ ν e z := fun e z => div_nonneg (hw0 e) hM.le
  set D := (univ : Finset (E × (Fin L → Fin (n + 1)))).filter
    fun d => blk wE rb O ht (rb d.1, d.2) = i
  by_cases hD : D.Nonempty
  swap
  · have : ∀ e z, blk wE rb O ht (rb e, z) ≠ i := by
      intro e z h
      exact hD ⟨(e, z), by simp [D, h]⟩
    simp only [this, if_false, mul_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨dM, hdM, hmax⟩ := D.exists_max_image (fun d => O (rb d.1, d.2)) hD
  obtain ⟨d0, hd0, hmin⟩ := D.exists_min_image (fun d => O (rb d.1, d.2)) hD
  set vM : B × (Fin L → Fin (n + 1)) := (rb dM.1, dM.2)
  set v0 : B × (Fin L → Fin (n + 1)) := (rb d0.1, d0.2)
  have hv0M : O v0 ≤ O vM := hmax d0 hd0
  have hiM : blk wE rb O ht vM = i := (Finset.mem_filter.1 hdM).2
  have hi0 : blk wE rb O ht v0 = i := (Finset.mem_filter.1 hd0).2
  -- pointwise domination
  have hpt : ∀ e z, (if blk wE rb O ht (rb e, z) = i then (1 : ℝ) else 0)
      ≤ (if (rb e, z) = vM then 1 else 0) +
        ((if O (rb e, z) < O vM then 1 else 0) - (if O (rb e, z) < O v0 then 1 else 0)) := by
    intro e z
    by_cases hb : blk wE rb O ht (rb e, z) = i
    · have hmem : (e, z) ∈ D := by simp [D, hb]
      have h1 : O (rb e, z) ≤ O vM := hmax (e, z) hmem
      have h2 : O v0 ≤ O (rb e, z) := hmin (e, z) hmem
      rw [if_pos hb, if_neg (not_lt.2 h2)]
      rcases h1.lt_or_eq with h1 | h1
      · rw [if_pos h1]; split_ifs <;> norm_num
      · have := hinj e dM.1 z dM.2 h1
        rw [if_pos this, if_neg (by rw [h1]; exact lt_irrefl _)]
        norm_num
    · rw [if_neg hb]
      have : (if O (rb e, z) < O v0 then (1 : ℝ) else 0) ≤ (if O (rb e, z) < O vM then 1 else 0) := by
        split_ifs with h1 h2 <;> norm_num
        exact h2 (lt_of_lt_of_le h1 hv0M)
      have : (0 : ℝ) ≤ if (rb e, z) = vM then 1 else 0 := by split_ifs <;> norm_num
      linarith
  have hsum : ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) *
        (if blk wE rb O ht (rb e, z) = i then 1 else 0)
      ≤ (∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) * (if (rb e, z) = vM then 1 else 0))
        + (cum wE rb O vM - cum wE rb O v0) := by
    unfold cum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt e z) (hν0 e z)
    simp only [hν] at this
    rw [mul_add, mul_sub] at this
    simpa using this
  have hatom := atom_le wE rb hw0 hw1 vM
  -- lower end of the block
  have hlo : (i : ℝ) / t ≤ cum wE rb O v0 := by
    have h1 : (i : ℕ) ≤ ⌊(t : ℝ) * cum wE rb O v0⌋₊ := by
      rw [← hi0]; exact min_le_left _ _
    have h2 : ((⌊(t : ℝ) * cum wE rb O v0⌋₊ : ℕ) : ℝ) ≤ (t : ℝ) * cum wE rb O v0 :=
      Nat.floor_le (mul_nonneg htR.le (cum_nonneg wE rb O hw0 v0))
    rw [div_le_iff₀ htR]
    have : ((i : ℕ) : ℝ) ≤ (t : ℝ) * cum wE rb O v0 := le_trans (by exact_mod_cast h1) h2
    linarith
  by_cases hlast : (i : ℕ) + 1 < t
  · -- an inner block: the upper end is below `(i+1)/t`
    have hfl : ⌊(t : ℝ) * cum wE rb O vM⌋₊ = i := by
      have h := congrArg Fin.val hiM
      simp only [blk] at h
      rcases le_total ⌊(t : ℝ) * cum wE rb O vM⌋₊ (t - 1) with hle | hle
      · rw [min_eq_left hle] at h; exact h
      · rw [min_eq_right hle] at h; omega
    have hhi : cum wE rb O vM < ((i : ℝ) + 1) / t := by
      have := Nat.lt_floor_add_one ((t : ℝ) * cum wE rb O vM)
      rw [hfl] at this
      rw [lt_div_iff₀ htR]
      linarith
    have : ((i : ℝ) + 1) / t - (i : ℝ) / t = 1 / t := by ring
    linarith
  · -- the last block: everything up to and including `vM` has mass `≤ 1`
    have hi : (i : ℕ) + 1 = t := by have := i.2; omega
    have htop : cum wE rb O vM + ∑ e, ∑ z : Fin L → Fin (n + 1),
        wE e / (Mn n L : ℝ) * (if (rb e, z) = vM then 1 else 0) ≤ 1 := by
      calc cum wE rb O vM + ∑ e, ∑ z : Fin L → Fin (n + 1),
            wE e / (Mn n L : ℝ) * (if (rb e, z) = vM then 1 else 0)
          = ∑ e, ∑ z : Fin L → Fin (n + 1), (wE e / (Mn n L : ℝ) *
              (if O (rb e, z) < O vM then 1 else 0) +
              wE e / (Mn n L : ℝ) * (if (rb e, z) = vM then 1 else 0)) := by
            unfold cum
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_add_distrib]
        _ ≤ ∑ e, ∑ _z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) := by
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z _ => ?_
            rw [← mul_add]
            refine mul_le_of_le_one_right (hν0 e z) ?_
            by_cases h : (rb e, z) = vM
            · rw [if_pos h, h, if_neg (lt_irrefl _)]; norm_num
            · rw [if_neg h]; split_ifs <;> norm_num
        _ = 1 := sum_pair_mass wE hw1
    have hit : ((i : ℕ) : ℝ) + 1 = t := by exact_mod_cast hi
    have : (1 : ℝ) - (i : ℝ) / t = 1 / t := by
      rw [← hit]; field_simp; ring
    have : (0 : ℝ) ≤ 1 / (Mn n L : ℝ) := by positivity
    linarith

/-! ## Ranks on one long code -/

/-- The rank of `z` in the order `O(b, ·)` of the long code of `b`. -/
def rank (b : B) (z : Fin L → Fin (n + 1)) : ℕ :=
  (univ.filter fun z' : Fin L → Fin (n + 1) => O (b, z') < O (b, z)).card

theorem rank_lt_Mn (b : B) (z : Fin L → Fin (n + 1)) : rank O b z < Mn n L := by
  unfold rank
  calc (univ.filter fun z' : Fin L → Fin (n + 1) => O (b, z') < O (b, z)).card
      < (univ : Finset (Fin L → Fin (n + 1))).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
          ⟨z, Finset.mem_univ _, by simp⟩)
    _ = Mn n L := by rw [Finset.card_univ, card_pt]

theorem rank_lt_rank {b : B} {z z' : Fin L → Fin (n + 1)} (h : O (b, z) < O (b, z')) :
    rank O b z < rank O b z' := by
  unfold rank
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨z, by simp [h], by simp⟩)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.trans h

theorem rank_inj {b : B} (hfib : ∀ z z', O (b, z) = O (b, z') → z = z')
    {z z' : Fin L → Fin (n + 1)} (h : rank O b z = rank O b z') : z = z' := by
  rcases lt_trichotomy (O (b, z)) (O (b, z')) with h1 | h1 | h1
  · exact absurd h (rank_lt_rank O h1).ne
  · exact hfib z z' h1
  · exact absurd h (rank_lt_rank O h1).ne'

/-- At most `hi - lo` points have rank in `[lo, hi)`. -/
theorem card_rank_window {b : B} (hfib : ∀ z z', O (b, z) = O (b, z') → z = z') (lo hi : ℕ) :
    (univ.filter fun z : Fin L → Fin (n + 1) => lo ≤ rank O b z ∧ rank O b z < hi).card
      ≤ hi - lo := by
  have h := Finset.card_le_card_of_injOn (rank O b)
    (s := univ.filter fun z : Fin L → Fin (n + 1) => lo ≤ rank O b z ∧ rank O b z < hi)
    (t := Finset.Ico lo hi)
    (fun z hz => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
      simp only [coe_Ico, Set.mem_Ico]; exact hz)
    (fun z _ z' _ h => rank_inj O hfib h)
  simpa using h

/-- The indicator of a rank interval `[r₁, r₂)` of the long code of `b`. -/
def rInd (b : B) (r₁ r₂ : ℕ) (z : Fin L → Fin (n + 1)) : ℝ :=
  if r₁ ≤ rank O b z ∧ rank O b z < r₂ then 1 else 0

/-- **The blocks of a coarsening are rank intervals** on every long code. -/
theorem blk_iff_rank (hw0 : ∀ e, 0 ≤ wE e) {b : B} (hfib : ∀ z z', O (b, z) = O (b, z') → z = z')
    {t : ℕ} (ht : 0 < t) (i : Fin t) :
    ∃ r₁ r₂ : ℕ, r₁ ≤ Mn n L ∧ r₂ ≤ Mn n L ∧
      ∀ z, blk wE rb O ht (b, z) = i ↔ r₁ ≤ rank O b z ∧ rank O b z < r₂ := by
  set Bk : (Fin L → Fin (n + 1)) → Fin t := fun z => blk wE rb O ht (b, z)
  have hmono : ∀ z z', O (b, z) ≤ O (b, z') → Bk z ≤ Bk z' := fun z z' h =>
    blk_mono wE rb O hw0 ht h
  have ha : ∀ z, (univ.filter fun z' => Bk z' < Bk z).card ≤ rank O b z := by
    intro z
    refine Finset.card_le_card fun z' hz' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
    by_contra h
    exact absurd (hmono z z' (not_lt.1 h)) (not_le.2 hz')
  have hb : ∀ z, rank O b z < (univ.filter fun z' => Bk z' ≤ Bk z).card := by
    intro z
    unfold rank
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨z, by simp, by simp⟩)
    intro z' hz'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
    exact hmono z' z hz'.le
  have hcard : ∀ P : (Fin L → Fin (n + 1)) → Prop, [DecidablePred P] →
      (univ.filter P).card ≤ Mn n L := fun P _ =>
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, card_pt])
  refine ⟨(univ.filter fun z' => Bk z' < i).card, (univ.filter fun z' => Bk z' ≤ i).card,
    hcard _, hcard _, fun z => ?_⟩
  rcases lt_trichotomy (Bk z) i with h | h | h
  · have : rank O b z < (univ.filter fun z' => Bk z' < i).card :=
      (hb z).trans_le (Finset.card_le_card fun z' hz' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
        exact lt_of_le_of_lt hz' h)
    constructor
    · intro h'; exact absurd h' h.ne
    · intro h'; omega
  · constructor
    · intro _
      refine ⟨?_, ?_⟩
      · rw [← h]; exact ha z
      · rw [← h]; exact hb z
    · intro _; exact h
  · have : (univ.filter fun z' => Bk z' ≤ i).card ≤ rank O b z :=
      (Finset.card_le_card fun z' hz' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
        exact lt_of_le_of_lt hz' h).trans (ha z)
    constructor
    · intro h'; exact absurd h' h.ne'
    · intro h'; omega

/-! ## Decoding sets (GMR08 Definition 4.2, Lemma 4.3) -/

/-- The net step `d = ⌊M / N⌋ + 1`. -/
def dstep (n L N : ℕ) : ℕ := Mn n L / N + 1

open Classical in
/-- **The decoding set** of the long code of `b`: the coordinates `j` at which `T_a` of one of
the `(N+1)²` net rank intervals `[s₁ d, s₂ d)` has influence `≥ τ/8`. -/
def Sdec (a τ : ℝ) (N : ℕ) (b : B) : Finset (Fin L) :=
  univ.filter fun j => ∃ s₁ s₂ : Fin (N + 1), τ / 8 ≤
    infl (nz a (rInd O b (s₁ * dstep n L N) (s₂ * dstep n L N))) j

theorem card_filter_ge_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {c : ℝ}
    (hc : 0 < c) [DecidablePred fun i => c ≤ x i] :
    ((univ.filter fun i => c ≤ x i).card : ℝ) ≤ (∑ i, x i) / c := by
  rw [le_div_iff₀ hc]
  calc ((univ.filter fun i => c ≤ x i).card : ℝ) * c = ∑ i ∈ univ.filter fun i => c ≤ x i, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ univ.filter fun i => c ≤ x i, x i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
    _ ≤ ∑ i, x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => hx i

theorem mean_sq_le_one {h : (Fin L → Fin (n + 1)) → ℝ} (hf : ∀ x, h x ^ 2 ≤ 1) :
    (∑ z : Fin L → Fin (n + 1), h z ^ 2) / (Mn n L : ℝ) ≤ 1 := by
  have hM : (0 : ℝ) < Mn n L := by exact_mod_cast Mn_pos
  rw [div_le_one hM, ← sum_pt_one]
  exact Finset.sum_le_sum fun z _ => hf z

/-- **GMR08 Lemma 4.3** (few influential coordinates): `|Sdec| ≤ (N+1)² · 8/(τ (1 - a²))`. -/
theorem card_Sdec_le {a τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hτ : 0 < τ) (N : ℕ) (b : B) :
    ((Sdec O a τ N b).card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2))) := by
  classical
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  set S := (univ : Finset (Fin (N + 1) × Fin (N + 1))).biUnion fun s =>
    univ.filter fun j : Fin L => τ / 8 ≤
      infl (nz a (rInd O b (s.1 * dstep n L N) (s.2 * dstep n L N))) j
  have hsub : Sdec O a τ N b ⊆ S := by
    intro j hj
    simp only [Sdec, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨s₁, s₂, h⟩ := hj
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨(s₁, s₂), h⟩
  have hone : ∀ s : Fin (N + 1) × Fin (N + 1),
      ((univ.filter fun j : Fin L => τ / 8 ≤
        infl (nz a (rInd O b (s.1 * dstep n L N) (s.2 * dstep n L N))) j).card
          : ℝ) ≤ 8 / (τ * (1 - a ^ 2)) := by
    intro s
    set h := rInd O b (s.1 * dstep n L N) (s.2 * dstep n L N)
    refine (card_filter_ge_le _ (fun j => infl_nonneg _ j) (by positivity)).trans ?_
    have htot := sum_infl_nz_le ha0 ha1 h
    have hsq : (∑ z : Fin L → Fin (n + 1), h z ^ 2) / (Mn n L : ℝ) ≤ 1 :=
      mean_sq_le_one fun x => by simp only [h, rInd]; split_ifs <;> norm_num
    calc (∑ j, infl (nz a h) j) / (τ / 8)
        ≤ (1 / (1 - a ^ 2)) / (τ / 8) := by
          gcongr
          exact htot.trans (div_le_div_of_nonneg_right hsq ha2.le)
      _ = 8 / (τ * (1 - a ^ 2)) := by field_simp
  calc ((Sdec O a τ N b).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ s : Fin (N + 1) × Fin (N + 1), ((univ.filter fun j : Fin L => τ / 8 ≤
          infl (nz a (rInd O b (s.1 * dstep n L N) (s.2 * dstep n L N))) j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin (N + 1) × Fin (N + 1), 8 / (τ * (1 - a ^ 2)) :=
        Finset.sum_le_sum fun s _ => hone s
    _ = ((N : ℝ) + 1) ^ 2 * (8 / (τ * (1 - a ^ 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-- **Net approximation** (GMR08 Lemma 4.3): a rank interval whose `T_a`-influence at `j` is
`≥ τ/2` puts `j` into the decoding set. -/
theorem influence_lt_of_not_mem_Sdec {a τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hτ : 0 < τ) {N : ℕ}
    (hN0 : 0 < N) (hN : 64 / τ ≤ N) (hNM : N ≤ Mn n L) {b : B}
    (hfib : ∀ z z', O (b, z) = O (b, z') → z = z') {r₁ r₂ : ℕ} (h₁ : r₁ ≤ Mn n L)
    (h₂ : r₂ ≤ Mn n L) {j : Fin L} (hj : j ∉ Sdec O a τ N b) :
    infl (nz a (rInd O b r₁ r₂)) j < τ / 2 := by
  set d := dstep n L N with hd_def
  have hd : 0 < d := Nat.succ_pos _
  have hMd : Mn n L < (N + 1) * d :=
    lt_of_lt_of_le (Nat.lt_mul_div_succ (Mn n L) hN0) (Nat.mul_le_mul_right _ (Nat.le_succ N))
  have hs : ∀ r ≤ Mn n L, r / d < N + 1 := fun r hr =>
    (Nat.div_lt_iff_lt_mul hd).2 (lt_of_le_of_lt hr hMd)
  set n₁ := r₁ / d * d
  set n₂ := r₂ / d * d
  have hnet : infl (nz a (rInd O b n₁ n₂)) j < τ / 8 := by
    by_contra hc
    push_neg at hc
    apply hj
    simp only [Sdec, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨r₁ / d, hs r₁ h₁⟩, ⟨r₂ / d, hs r₂ h₂⟩, hc⟩
  have hn₁ : n₁ ≤ r₁ := Nat.div_mul_le_self _ _
  have hn₂ : n₂ ≤ r₂ := Nat.div_mul_le_self _ _
  have hr₁ : r₁ < n₁ + d := Nat.lt_div_mul_add hd
  have hr₂ : r₂ < n₂ + d := Nat.lt_div_mul_add hd
  set hh : (Fin L → Fin (n + 1)) → ℝ := fun z => rInd O b r₁ r₂ z - rInd O b n₁ n₂ z
  have hsplit : nz a (rInd O b r₁ r₂) = fun x => nz a (rInd O b n₁ n₂) x + nz a hh x := by
    rw [← nz_add]
    congr 1
    funext z
    simp only [hh]
    ring
  have hpt : ∀ z, hh z ^ 2 ≤ (if n₁ ≤ rank O b z ∧ rank O b z < r₁ then 1 else 0)
      + (if n₂ ≤ rank O b z ∧ rank O b z < r₂ then 1 else 0) := by
    intro z
    simp only [hh, rInd]
    split_ifs <;> norm_num <;> omega
  have hM : (0 : ℝ) < Mn n L := by exact_mod_cast Mn_pos
  have hwin : ∀ lo hi : ℕ, lo ≤ hi → hi < lo + d →
      ∑ z : Fin L → Fin (n + 1), (if lo ≤ rank O b z ∧ rank O b z < hi then (1 : ℝ) else 0)
        ≤ d := by
    intro lo hi hlo hhi
    rw [Finset.sum_boole]
    have := card_rank_window O hfib lo hi
    have : ((univ.filter fun z : Fin L → Fin (n + 1) => lo ≤ rank O b z ∧ rank O b z < hi).card
        : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast this
    have h2 : ((hi - lo : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : hi - lo ≤ d)
    linarith
  have hsq : ∑ z : Fin L → Fin (n + 1), hh z ^ 2 ≤ 2 * d := by
    calc ∑ z : Fin L → Fin (n + 1), hh z ^ 2
        ≤ ∑ z : Fin L → Fin (n + 1), ((if n₁ ≤ rank O b z ∧ rank O b z < r₁ then (1 : ℝ) else 0)
          + (if n₂ ≤ rank O b z ∧ rank O b z < r₂ then 1 else 0)) :=
          Finset.sum_le_sum fun z _ => hpt z
      _ ≤ d + d := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hwin n₁ r₁ hn₁ hr₁) (hwin n₂ r₂ hn₂ hr₂)
      _ = 2 * d := by ring
  have hinfh : infl (nz a hh) j ≤ 4 * d / (Mn n L : ℝ) := by
    have h1 := infl_le_two (nz a hh) j
    have h2 := sum_sq_nz_le ha0 ha1 hh
    have h3 : (∑ z : Fin L → Fin (n + 1), nz a hh z ^ 2) / (Mn n L : ℝ) ≤ 2 * d / (Mn n L : ℝ) :=
      div_le_div_of_nonneg_right (h2.trans hsq) hM.le
    have : 2 * (2 * (d : ℝ) / (Mn n L : ℝ)) = 4 * d / (Mn n L : ℝ) := by ring
    linarith
  -- `d ≤ 2 M / N`
  have hdM : (d : ℝ) ≤ 2 * (Mn n L : ℝ) / N := by
    have h1 : 1 ≤ Mn n L / N := (Nat.one_le_div_iff hN0).2 hNM
    have h2 : ((Mn n L / N : ℕ) : ℝ) ≤ (Mn n L : ℝ) / N := Nat.cast_div_le
    have h3 : (1 : ℝ) ≤ ((Mn n L / N : ℕ) : ℝ) := by exact_mod_cast h1
    have : (d : ℝ) = ((Mn n L / N : ℕ) : ℝ) + 1 := by simp [hd_def, dstep]
    rw [this, mul_div_assoc]
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hfin : 4 * (d : ℝ) / (Mn n L : ℝ) ≤ τ / 8 := by
    rw [div_le_iff₀ hM]
    have : 8 / (N : ℝ) ≤ τ / 8 := by
      rw [div_le_iff₀ hNpos]
      rw [div_le_iff₀ hτ] at hN
      nlinarith
    calc 4 * (d : ℝ) ≤ 4 * (2 * (Mn n L : ℝ) / N) := by linarith
      _ = 8 / N * Mn n L := by ring
      _ ≤ τ / 8 * Mn n L := mul_le_mul_of_nonneg_right this hM.le
  rw [hsplit]
  have := infl_add_le (nz a (rInd O b n₁ n₂)) (nz a hh) j
  linarith

/-! ## Per-vertex soundness (GMR08 Theorem 7.5) -/

variable {η : ℝ} {t : ℕ} (g : GMRGadget (n + 1) η t)

/-- **The local value** of an ordering `O` at a left vertex: the probability that `O` orients
the test edge `(v₁, x̃ ∘ π₁) → (v₂, ỹ ∘ π₂)` forwards. -/
def Vloc (πe : E → Equiv.Perm (Fin L)) (ε : ℝ) : ℝ :=
  testE g wE ε (fun e₁ e₂ x y =>
    if O (rb e₁, pp (πe e₁) x) < O (rb e₂, pp (πe e₂) y) then 1 else 0)

/-- The coarsening loss: the probability that the test's two endpoints fall into the same block of
`β` is at most `Σ_i E_z[(T_{1-ε} F^i)(z)²]`, where `F^i(x) = Σ_e w(e) · [β_e x = i]`. -/
theorem testE_collision_nz (ε : ℝ) (β : E → (Fin L → Fin (n + 1)) → Fin t) :
    testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0)
      ≤ ∑ i : Fin t, (∑ z : Fin L → Fin (n + 1),
          nz (1 - ε) (fun x => ∑ e, wE e * if β e x = i then 1 else 0) z ^ 2)
          / ((n + 1 : ℕ) : ℝ) ^ L :=
  testE_collision_le g wE ε β

/-- **GMR08 Theorem 7.5 at one left vertex.**  Suppose `O` is injective on the vertices in play,
and for every coordinate `k` the `wE`-probability that `π_e⁻¹ k ∈ Sdec(v_e)` (with noise rate
`√(1-ε)`) is below `τ/4`. Then the local value is at most `½ + η + ½ ((2/t)^c + t ε'')`.
The hypothesis `hmist` is GMR08 Lemma 3.4 (`noisy_stab_bound`), stated for `Fin`-valued points.
The proof combines the pointwise coarsening inequality (Lemma 6.3), rounding (Lemma 6.4,
`testE_rounding_le`) and the coarsening loss bounded by `hmist`. -/
theorem local_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {c τ ε'' : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hmist : ∀ F : (Fin L → Fin (n + 1)) → ℝ, (∀ z, F z ∈ Set.Icc (0 : ℝ) 1) →
      (∑ z, F z) / (Mn n L : ℝ) ≤ 1 / 2 →
      (∀ j, infl (nz (Real.sqrt (1 - ε)) F) j ≤ τ) →
      (∑ z, nz (1 - ε) F z ^ 2) / (Mn n L : ℝ) ≤ ((∑ z, F z) / (Mn n L : ℝ)) ^ (1 + c) + ε'')
    (ht : 4 ≤ t) {N : ℕ} (hN0 : 0 < N) (hN : 64 / τ ≤ N) (hNM : N ≤ Mn n L) (htM : t ≤ Mn n L)
    (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) (πe : E → Equiv.Perm (Fin L))
    (hinj : ∀ e e' z z', O (rb e, z) = O (rb e', z') → (rb e, z) = (rb e', z'))
    (hfib : ∀ b z z', O (b, z) = O (b, z') → z = z')
    (hnd : ∀ k : Fin L, ∑ e, wE e *
      (if (πe e).symm k ∈ Sdec O (Real.sqrt (1 - ε)) τ N (rb e) then 1 else 0) < τ / 4) :
    Vloc wE rb O g πe ε ≤ 1 / 2 + η + ((2 / t) ^ c + t * ε'') / 2 := by
  have ht0 : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast ht0
  have hM : (0 : ℝ) < Mn n L := by exact_mod_cast Mn_pos
  set a := Real.sqrt (1 - ε) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by rw [ha_def, Real.sqrt_le_one]; linarith
  set β : E → (Fin L → Fin (n + 1)) → Fin t := fun e x => blk wE rb O ht0 (rb e, pp (πe e) x)
  -- Step 1: the pointwise coarsening inequality (GMR08 Lemma 6.3)
  have hpw : ∀ e₁ e₂ (x y : Fin L → Fin (n + 1)),
      (if O (rb e₁, pp (πe e₁) x) < O (rb e₂, pp (πe e₂) y) then (1 : ℝ) else 0)
        ≤ pay (β e₁ x) (β e₂ y) + 1 / 2 * (if β e₁ x = β e₂ y then 1 else 0) := by
    intro e₁ e₂ x y
    by_cases h1 : O (rb e₁, pp (πe e₁) x) < O (rb e₂, pp (πe e₂) y)
    · rw [if_pos h1]
      by_cases h2 : β e₁ x = β e₂ y
      · rw [if_pos h2, h2]; unfold pay; simp; norm_num
      · have hle : β e₁ x ≤ β e₂ y := blk_mono wE rb O hw0 ht0 h1.le
        have hlt : β e₁ x < β e₂ y := lt_of_le_of_ne hle h2
        rw [if_neg h2]; unfold pay; simp [hlt, h2]
    · rw [if_neg h1]
      have := pay_nonneg (β e₁ x) (β e₂ y)
      have : (0 : ℝ) ≤ 1 / 2 * (if β e₁ x = β e₂ y then 1 else 0) := by
        split_ifs <;> norm_num
      linarith
  have hε0' : 0 ≤ ε := hε0.le
  have hstep1 : Vloc wE rb O g πe ε ≤ testE g wE ε (fun e₁ e₂ x y => pay (β e₁ x) (β e₂ y))
      + 1 / 2 * testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0) := by
    rw [← testE_add_smul]
    exact testE_mono g wE hw0 hε0' hε1 hpw
  -- Step 2: rounding (GMR08 Lemma 6.4)
  have hstep2 : testE g wE ε (fun e₁ e₂ x y => pay (β e₁ x) (β e₂ y)) ≤ 1 / 2 + η :=
    (testE_rounding_le g wE hw0 hw1 hε0' hε1 β).trans g.valT_le
  -- Step 3: the coarsening loss
  set F : Fin t → (Fin L → Fin (n + 1)) → ℝ := fun i x => ∑ e, wE e * if β e x = i then 1 else 0
  have hF01 : ∀ i z, F i z ∈ Set.Icc (0 : ℝ) 1 := by
    intro i z
    constructor
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (by split_ifs <;> norm_num)
    · calc F i z ≤ ∑ e, wE e := Finset.sum_le_sum fun e _ =>
            mul_le_of_le_one_right (hw0 e) (by split_ifs <;> norm_num)
        _ = 1 := hw1
  set μ : Fin t → ℝ := fun i => (∑ z, F i z) / (Mn n L : ℝ)
  have hFavg : ∀ i, μ i ≤ 2 / t := by
    intro i
    have hmass := blk_mass_le wE rb O hw0 hw1 hinj ht0 i
    have heq : μ i = ∑ e, ∑ z : Fin L → Fin (n + 1), wE e / (Mn n L : ℝ) *
            (if blk wE rb O ht0 (rb e, z) = i then 1 else 0) := by
      simp only [μ, F, β]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum,
        sum_pp (πe e) (fun z => if blk wE rb O ht0 (rb e, z) = i then (1 : ℝ) else 0),
        Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [heq]
    have : 1 / (Mn n L : ℝ) ≤ 1 / t := one_div_le_one_div_of_le htR (by exact_mod_cast htM)
    have h2 : (2 : ℝ) / t = 1 / t + 1 / t := by ring
    linarith
  have hFsum : ∑ i, μ i = 1 := by
    simp only [μ]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ z : Fin L → Fin (n + 1), ∑ i, F i z = 1 := by
      intro z
      simp only [F]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, mul_one, hw1]
    simp only [this, sum_pt_one]
    exact div_self hM.ne'
  have hFinf : ∀ i k, infl (nz a (F i)) k ≤ τ := by
    intro i k
    set H : E → (Fin L → Fin (n + 1)) → ℝ := fun e z =>
      if blk wE rb O ht0 (rb e, z) = i then 1 else 0
    have hTF : nz a (F i) = fun x => ∑ e, wE e * nz a (H e) (pp (πe e) x) :=
      nz_wsum_pp a wE πe H
    rw [hTF]
    refine (infl_wsum_le wE hw0 hw1 _ k).trans ?_
    simp only [infl_comp_pp]
    have hterm : ∀ e, infl (nz a (H e)) ((πe e).symm k)
        ≤ τ / 2 + 2 * (if (πe e).symm k ∈ Sdec O a τ N (rb e) then 1 else 0) := by
      intro e
      obtain ⟨r₁, r₂, h₁, h₂, hiff⟩ := blk_iff_rank wE rb O hw0 (hfib (rb e)) ht0 i
      have hH : H e = rInd O (rb e) r₁ r₂ := by
        funext z; simp only [H, rInd]; by_cases h : blk wE rb O ht0 (rb e, z) = i
        · rw [if_pos h, if_pos ((hiff z).1 h)]
        · rw [if_neg h, if_neg (fun h' => h ((hiff z).2 h'))]
      by_cases hm : (πe e).symm k ∈ Sdec O a τ N (rb e)
      · rw [if_pos hm]
        have h01 : ∀ z, nz a (H e) z ^ 2 ≤ 1 := by
          intro z
          have := nz_mem_Icc ha0 ha1 (h := H e) (fun z => by simp only [H]; split_ifs <;> norm_num) z
          nlinarith [this.1, this.2]
        have := infl_le_two (nz a (H e)) ((πe e).symm k)
        have h1 := mean_sq_le_one (n := n) (L := L) h01
        linarith
      · rw [if_neg hm, hH]
        have := influence_lt_of_not_mem_Sdec O ha0 ha1 hτ hN0 hN hNM (hfib (rb e)) h₁ h₂ hm
        linarith
    calc ∑ e, wE e * infl (nz a (H e)) ((πe e).symm k)
        ≤ ∑ e, wE e * (τ / 2 + 2 * (if (πe e).symm k ∈ Sdec O a τ N (rb e) then 1 else 0)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hterm e) (hw0 e)
      _ = τ / 2 * ∑ e, wE e + 2 * ∑ e, wE e * (if (πe e).symm k ∈ Sdec O a τ N (rb e) then 1 else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ τ := by rw [hw1]; have := hnd k; linarith
  have hcoll : testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0)
      ≤ (2 / t) ^ c + t * ε'' := by
    refine (testE_collision_nz wE g ε β).trans ?_
    have hMn : ((n + 1 : ℕ) : ℝ) ^ L = (Mn n L : ℝ) := by simp [Mn]
    rw [hMn]
    have hterm : ∀ i : Fin t, (∑ z : Fin L → Fin (n + 1), nz (1 - ε) (F i) z ^ 2) / (Mn n L : ℝ)
          ≤ μ i * (2 / t) ^ c + ε'' := by
      intro i
      have h2t : 2 / (t : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ htR (by norm_num)]
        have : (4 : ℝ) ≤ t := by exact_mod_cast ht
        linarith
      refine (hmist (F i) (hF01 i) ((hFavg i).trans h2t) (hFinf i)).trans ?_
      have hμ0 : 0 ≤ μ i := div_nonneg (Finset.sum_nonneg fun z _ => (hF01 i z).1) hM.le
      have e1 : ((∑ z, F i z) / (Mn n L : ℝ)) ^ (1 + c) = μ i * μ i ^ c := by
        rw [Real.rpow_add' hμ0 (by linarith), Real.rpow_one]
      rw [e1]
      have : μ i ^ c ≤ (2 / t) ^ c := Real.rpow_le_rpow hμ0 (hFavg i) hc.le
      have := mul_le_mul_of_nonneg_left this hμ0
      linarith
    calc ∑ i : Fin t, (∑ z : Fin L → Fin (n + 1), nz (1 - ε) (F i) z ^ 2) / (Mn n L : ℝ)
        ≤ ∑ i : Fin t, (μ i * (2 / t) ^ c + ε'') := Finset.sum_le_sum fun i _ => hterm i
      _ = (2 / t) ^ c + t * ε'' := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hFsum, one_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Hardness.BhangaleKhot.GMR
