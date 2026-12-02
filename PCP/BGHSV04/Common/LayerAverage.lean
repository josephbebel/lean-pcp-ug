import PCP.BGHSV04.Common.UniformCarrier

/-!
# Averages through the layer projection `Fin L → Fin l`

The common two-index verifier reduces a layer coordinate in `Fin L` to `Fin l` by
`commonLayerMod` (reduction mod `l`). Without `l ∣ L` this map is not uniform, but every fiber has
at least `⌊L/l⌋` points. For nonnegative `f`, this file proves
`⌊L/l⌋ · ∑ f ≤ ∑ f ∘ commonLayerMod` and the corresponding averaged bound with factor
`⌊L/l⌋ · l / L`, including versions with an extra uniform coordinate and for the zero-propagation
randomness `zeroPropagationRandom`.
-/

namespace PCP.BGHSV04
section

open scoped BigOperators

/-- For nonnegative `f : Fin l → ℝ`, `⌊L/l⌋ · ∑ᵢ f i ≤ ∑_{j : Fin L} f (j mod l)`. -/
theorem commonLayerMod_sum_ge_floor_mul
    {l L : ℕ} (hl : 0 < l)
    (f : Fin l → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((L / l : ℕ) : ℝ) * (∑ i : Fin l, f i) ≤
      ∑ j : Fin L, f (commonLayerMod hl j) := by
  let embed : Fin (L / l) × Fin l → Fin L :=
    fun p =>
      ⟨p.1.1 * l + p.2.1, by
        calc
          p.1.1 * l + p.2.1 < p.1.1 * l + l :=
            Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.1 + 1) * l := by ring
          _ ≤ (L / l) * l :=
            Nat.mul_le_mul_right l (Nat.succ_le_of_lt p.1.isLt)
          _ ≤ L := Nat.div_mul_le_self L l⟩
  have hembed : Function.Injective embed := by
    intro p q hpq
    have hval : p.1.1 * l + p.2.1 = q.1.1 * l + q.2.1 :=
      congrArg Fin.val hpq
    have hrem : p.2.1 = q.2.1 := by
      have hmod := congrArg (fun z => z % l) hval
      simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt p.2.isLt,
        Nat.mod_eq_of_lt q.2.isLt] using hmod
    have hmul : p.1.1 * l = q.1.1 * l := by omega
    have hfirst : p.1.1 = q.1.1 := Nat.mul_right_cancel hl hmul
    apply Prod.ext
    · exact Fin.ext hfirst
    · exact Fin.ext hrem
  have hrewrite :
      (∑ j ∈ (Finset.univ.image embed), f (commonLayerMod hl j)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (L / l) × Fin l)), f p.2 := by
    rw [Finset.sum_image hembed.injOn]
    apply Finset.sum_congr rfl
    intro p hp
    apply congrArg f
    apply Fin.ext
    simp [commonLayerMod, embed, Nat.add_mod, Nat.mul_mod_left,
      Nat.mod_eq_of_lt p.2.isLt]
  have hsub :
      Finset.univ.image embed ⊆ (Finset.univ : Finset (Fin L)) := by
    intro j hj
    simp
  have hsum_le :
      (∑ j ∈ (Finset.univ.image embed), f (commonLayerMod hl j)) ≤
        ∑ j : Fin L, f (commonLayerMod hl j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj hnot
    exact hf (commonLayerMod hl j)
  have hsum_all :
      (∑ p ∈ (Finset.univ : Finset (Fin (L / l) × Fin l)), f p.2) =
        ((L / l : ℕ) : ℝ) * (∑ i : Fin l, f i) := by
    rw [Fintype.sum_prod_type]
    simp [nsmul_eq_mul, Fintype.card_fin, Finset.card_univ]
  calc
    ((L / l : ℕ) : ℝ) * (∑ i : Fin l, f i) =
        ∑ p ∈ (Finset.univ : Finset (Fin (L / l) × Fin l)), f p.2 := hsum_all.symm
    _ = ∑ j ∈ (Finset.univ.image embed), f (commonLayerMod hl j) := hrewrite.symm
    _ ≤ _ := hsum_le

/-- For nonnegative `f` and `0 < l ≤ L`, `(⌊L/l⌋ · l / L) · E[f] ≤ E_{j : Fin L}[f (j mod l)]`. -/
theorem commonLayerMod_avg_ge_floor_ratio
    {l L : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (f : Fin l → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) * Probability.avg f ≤
      Probability.avg (fun j : Fin L => f (commonLayerMod hl j)) := by
  have hLpos : 0 < L := lt_of_lt_of_le hl hle
  rw [Probability.avg_fin_eq_sum_div, Probability.avg_fin_eq_sum_div]
  calc
    ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) *
        ((∑ i : Fin l, f i) / (l : ℝ)) =
        (((L / l : ℕ) : ℝ) * (∑ i : Fin l, f i)) / (L : ℝ) := by
      field_simp [ne_of_gt (show (0 : ℝ) < l by exact_mod_cast hl),
        ne_of_gt (show (0 : ℝ) < L by exact_mod_cast hLpos)]
    _ ≤ (∑ j : Fin L, f (commonLayerMod hl j)) / (L : ℝ) :=
      div_le_div_of_nonneg_right (commonLayerMod_sum_ge_floor_mul hl f hf)
        (Nat.cast_nonneg _)

/-- `commonLayerMod_avg_ge_floor_ratio` with an extra uniformly distributed coordinate `β`. -/
theorem commonLayerMod_avg_prod_ge
    {l L : ℕ} {β : Type*} [Fintype β] [Nonempty β]
    (hl : 0 < l) (hle : l ≤ L)
    (f : Fin l × β → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) * Probability.avg f ≤
      Probability.avg (fun p : Fin L × β => f (commonLayerMod hl p.1, p.2)) := by
  have hLpos : 0 < L := lt_of_lt_of_le hl hle
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  let c : ℝ := (((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)
  calc
    c * Probability.avg f =
        c * Probability.avg (fun i : Fin l => Probability.avg (fun b : β => f (i, b))) := by
      congr 1
      simpa using (Probability.avg_prod_eq_avg_avg (fun i b => f (i, b)))
    _ = Probability.avg (fun b : β => c * Probability.avg (fun i : Fin l => f (i, b))) := by
      rw [Probability.avg_mul_left]
      rw [Probability.avg_avg_comm]
    _ ≤ Probability.avg (fun b : β =>
        Probability.avg (fun j : Fin L => f (commonLayerMod hl j, b))) := by
      apply Probability.avg_le_avg
      intro b
      apply commonLayerMod_avg_ge_floor_ratio hl hle
      intro i
      exact hf (i, b)
    _ = Probability.avg (fun p : Fin L × β => f (commonLayerMod hl p.1, p.2)) := by
      rw [Probability.avg_avg_comm]
      simpa using (Probability.avg_prod_eq_avg_avg (fun j b =>
        f (commonLayerMod hl j, b))).symm

/-- `commonLayerMod_avg_ge_floor_ratio` for the zero-propagation randomness: reducing the layer of
`r : zeroPropagationRandom F L 1` mod `l` loses at most the factor `⌊L/l⌋ · l / L` in the
average of a nonnegative function. -/
theorem zeroPropagationRandom_avg_comp_commonLayerMod_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l L : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (f : zeroPropagationRandom F l 1 → ℝ)
    (hf : ∀ r, 0 ≤ f r) :
    ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) * Probability.avg f ≤
      Probability.avg (fun r : zeroPropagationRandom F L 1 =>
        f ⟨r.1, (commonLayerMod hl r.2.1, r.2.2.1, r.2.2.2)⟩) := by
  let β := Fin 2 × axisLineBase F 1 (0 : Fin 1)
  let base0 : axisLineBase F 1 (0 : Fin 1) := ⟨fun _ => 0, by simp⟩
  let : Nonempty β := ⟨(0, base0)⟩
  let eSmall : Fin l × β ≃ zeroPropagationRandom F l 1 :=
    { toFun := fun p => ⟨0, ⟨p.1, ⟨p.2.1, p.2.2⟩⟩⟩
      invFun := fun r => (r.2.1, (r.2.2.1,
        Eq.mp (congrArg (axisLineBase F 1) (Fin.eq_zero r.1)) r.2.2.2))
      left_inv := by
        intro p
        rfl
      right_inv := by
        intro r
        rcases r with ⟨j, ⟨i, ⟨b, base⟩⟩⟩
        have hj : j = (0 : Fin 1) := Fin.eq_zero j
        subst j
        rfl }
  let eBig : Fin L × β ≃ zeroPropagationRandom F L 1 :=
    { toFun := fun p => ⟨0, ⟨p.1, ⟨p.2.1, p.2.2⟩⟩⟩
      invFun := fun r => (r.2.1, (r.2.2.1,
        Eq.mp (congrArg (axisLineBase F 1) (Fin.eq_zero r.1)) r.2.2.2))
      left_inv := by
        intro p
        rfl
      right_inv := by
        intro r
        rcases r with ⟨j, ⟨i, ⟨b, base⟩⟩⟩
        have hj : j = (0 : Fin 1) := Fin.eq_zero j
        subst j
        rfl }
  let g : Fin l × β → ℝ := fun p => f (eSmall p)
  have hg : ∀ p, 0 ≤ g p := by
    intro p
    exact hf (eSmall p)
  have hmod := commonLayerMod_avg_prod_ge hl hle g hg
  calc
    _ = ((((L / l : ℕ) : ℝ) * (l : ℝ)) / (L : ℝ)) * Probability.avg g := by
      congr 1
      symm
      simpa [g] using (Probability.avg_equiv eSmall f)
    _ ≤ Probability.avg (fun p : Fin L × β => g (commonLayerMod hl p.1, p.2)) := hmod
    _ = Probability.avg (fun r : zeroPropagationRandom F L 1 =>
        f ⟨r.1, (commonLayerMod hl r.2.1, r.2.2.1, r.2.2.2)⟩) := by
      let target : zeroPropagationRandom F L 1 → ℝ := fun r =>
        f ⟨r.1, (commonLayerMod hl r.2.1, r.2.2.1, r.2.2.2)⟩
      have heq : (fun p : Fin L × β => g (commonLayerMod hl p.1, p.2)) =
          target ∘ eBig := by
        funext p
        rfl
      rw [heq]
      simpa [target, Function.comp_def] using (Probability.avg_equiv eBig target)

end
end PCP.BGHSV04
