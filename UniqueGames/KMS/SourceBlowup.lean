import UniqueGames.KMS.Soundness.Final

/-!
# Khot–Minzer–Safra (KMS): enlarging the source instance by disjoint copies

The soundness argument of the KMS reduction needs the regular 3Lin source instance to have many
equations. Taking `r` disjoint copies of the instance (`disjointCopy`) enlarges it without changing
its value. This file proves that the copy instance is regular when the original is
(`disjointCopy_isRegular`), that the best satisfied fraction is unchanged
(`disjointCopy_satFrac_copyAssignment`, `disjointCopy_satFrac_le`), and that `k ≤ r` copies give a
legitimate `k`-tuple of equations. `exists_large_disjointCopy` combines these: for every `m₀` some
copy instance has at least `m₀` equations and all these properties. Adding fresh equations instead
would change the gap.
-/

noncomputable section

namespace UniqueGames.KMS
namespace SourceBlowup

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι]
  [DecidableEq E] [Fintype E]

/-! ## The value-preserving copy instance -/

/-- `r` disjoint copies of a `3`-Lin instance. -/
def disjointCopy (r : ℕ) (inst : ThreeLin ι E) :
    ThreeLin (Fin r × ι) (Fin r × E) where
  vars e := (inst.vars e.2).image (fun i => (e.1, i))
  card_vars e := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      exact congrArg Prod.snd hij)]
    exact inst.card_vars e.2
  rhs e := inst.rhs e.2

omit [Fintype ι] [DecidableEq E] [Fintype E] in
@[simp] theorem disjointCopy_vars (r : ℕ) (inst : ThreeLin ι E) (e : Fin r × E) :
    (disjointCopy r inst).vars e = (inst.vars e.2).image (fun i => (e.1, i)) :=
  rfl

omit [Fintype ι] [DecidableEq E] [Fintype E] in
/-- A copied variable `(a, i)` occurs in the copied equation `e` exactly when `e` lies in copy `a`
and `i` occurs in the original equation `e.2`. -/
theorem mem_disjointCopy_vars_iff {r : ℕ} {inst : ThreeLin ι E}
    {a : Fin r} {i : ι} {e : Fin r × E} :
    (a, i) ∈ (disjointCopy r inst).vars e ↔ e.1 = a ∧ i ∈ inst.vars e.2 := by
  constructor
  · intro h
    rw [disjointCopy_vars] at h
    rcases Finset.mem_image.mp h with ⟨j, hj, hji⟩
    have hfirst : e.1 = a := congrArg Prod.fst hji
    have hsecond : j = i := congrArg Prod.snd hji
    have hi : i ∈ inst.vars e.2 := by simpa [hsecond] using hj
    exact ⟨hfirst, hi⟩
  · rintro ⟨hea, hi⟩
    rw [disjointCopy_vars]
    exact Finset.mem_image.mpr ⟨i, hi, by simp [hea]⟩

omit [DecidableEq E] [Fintype E] in
/-- On a copied assignment, a copied equation is satisfied exactly when the original one is. -/
theorem disjointCopy_satisfies_iff {r : ℕ} (inst : ThreeLin ι E)
    (x : Space ι) (a : Fin r) (e : E) :
    (disjointCopy r inst).Satisfies (fun p => x p.2) (a, e) ↔ inst.Satisfies x e := by
  rw [satisfies_iff, satisfies_iff]
  simp [disjointCopy]

/-! ## Regularity -/

omit [Fintype ι] [DecidableEq E] [Fintype E] in
/-- Disjoint copies of a pairwise-thin instance are pairwise thin. -/
theorem disjointCopy_pairwiseThin {r : ℕ} {inst : ThreeLin ι E}
    (hthin : inst.PairwiseThin) : (disjointCopy r inst).PairwiseThin := by
  classical
  intro e e' hne
  by_cases hcopy : e.1 = e'.1
  · have htail : e.2 ≠ e'.2 := by
      intro heq
      apply hne
      exact Prod.ext hcopy heq
    have hmap :
        ((disjointCopy r inst).vars e ∩ (disjointCopy r inst).vars e').card ≤
          (inst.vars e.2 ∩ inst.vars e'.2).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro x hx
        have hx' := Finset.mem_inter.mp hx
        have hxe := mem_disjointCopy_vars_iff.mp hx'.1
        have hxe' := mem_disjointCopy_vars_iff.mp hx'.2
        exact Finset.mem_inter.mpr ⟨hxe.2, hxe'.2⟩
      · intro x hx y hy hxy
        have hx' := Finset.mem_inter.mp hx
        have hy' := Finset.mem_inter.mp hy
        have hxe := mem_disjointCopy_vars_iff.mp hx'.1
        have hye := mem_disjointCopy_vars_iff.mp hy'.1
        exact Prod.ext (hxe.1.symm.trans hye.1) hxy
    exact hmap.trans (hthin e.2 e'.2 htail)
  · rw [Finset.card_le_one]
    intro x hx y hy
    have hx' := Finset.mem_inter.mp hx
    have hxe := mem_disjointCopy_vars_iff.mp hx'.1
    have hxe' := mem_disjointCopy_vars_iff.mp hx'.2
    exact False.elim (hcopy (hxe.1.trans hxe'.1.symm))

omit [Fintype ι] in
/-- Disjoint copies of a regular instance are regular. -/
theorem disjointCopy_isRegular {r : ℕ} {inst : ThreeLin ι E}
    (hreg : inst.IsRegular) : (disjointCopy r inst).IsRegular := by
  classical
  refine ⟨disjointCopy_pairwiseThin hreg.thin, ?_⟩
  intro z
  have hfilter :
      (Finset.univ.filter fun e : Fin r × E =>
        z ∈ (disjointCopy r inst).vars e) =
        (Finset.univ.filter fun e : E => z.2 ∈ inst.vars e).image
          (fun e => (z.1, e)) := by
    ext e
    constructor
    · intro he
      have he' := Finset.mem_filter.mp he
      have hmem := mem_disjointCopy_vars_iff.mp he'.2
      have hcopy : e.1 = z.1 := hmem.1
      have heq : (z.1, e.2) = e := Prod.ext hcopy.symm rfl
      exact Finset.mem_image.mpr
        ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2⟩, heq⟩
    · intro he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      exact mem_disjointCopy_vars_iff.mpr ⟨rfl, (Finset.mem_filter.mp he').2⟩
  rw [hfilter, Finset.card_image_of_injective _ (fun e e' he => by
    exact congrArg Prod.snd he)]
  exact hreg.degree z.2

/-! ## Exact value preservation -/

/-- Restrict a duplicated assignment to one copy. -/
def copyRestriction {r : ℕ} (y : Space (Fin r × ι)) (a : Fin r) : Space ι :=
  fun i => y (a, i)

/-- Duplicate a source assignment on every disjoint copy. -/
def copyAssignment {r : ℕ} (x : Space ι) : Space (Fin r × ι) :=
  fun z => x z.2

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem copyRestriction_copyAssignment {r : ℕ} (x : Space ι) (a : Fin r) :
    copyRestriction (copyAssignment x) a = x := by
  funext i
  rfl

omit [DecidableEq E] [Fintype E] in
theorem disjointCopy_satisfies_copyRestriction {r : ℕ} (inst : ThreeLin ι E)
    (y : Space (Fin r × ι)) (a : Fin r) (e : E) :
    (disjointCopy r inst).Satisfies y (a, e) ↔
      inst.Satisfies (copyRestriction y a) e := by
  rw [satisfies_iff, satisfies_iff]
  simp [disjointCopy, copyRestriction]

omit [DecidableEq E] in
/-- The number of equations of the copy instance satisfied by `y` is the sum, over the copies, of
the number of original equations satisfied by the restriction of `y` to that copy. -/
theorem disjointCopy_satisfied_card_eq_sum {r : ℕ} (inst : ThreeLin ι E)
    (y : Space (Fin r × ι)) :
    (Finset.univ.filter fun e : Fin r × E =>
      (disjointCopy r inst).Satisfies y e).card =
      ∑ a : Fin r, (Finset.univ.filter fun e : E =>
        inst.Satisfies (copyRestriction y a) e).card := by
  calc
    (Finset.univ.filter fun e : Fin r × E =>
        (disjointCopy r inst).Satisfies y e).card =
        ∑ e : Fin r × E, if (disjointCopy r inst).Satisfies y e then 1 else 0 := by
      rw [← Finset.card_filter]
    _ = ∑ a : Fin r, ∑ e : E,
        if (disjointCopy r inst).Satisfies y (a, e) then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Fin r, ∑ e : E,
        if inst.Satisfies (copyRestriction y a) e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro e he
      simp only [disjointCopy_satisfies_copyRestriction]
    _ = ∑ a : Fin r, (Finset.univ.filter fun e : E =>
        inst.Satisfies (copyRestriction y a) e).card := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (Finset.card_filter _ _).symm

/-! ## The satisfied fraction is preserved -/

omit [DecidableEq E] in
/-- Copying an assignment to every copy preserves its satisfied fraction. -/
theorem disjointCopy_satFrac_copyAssignment {r : ℕ} (hr : 0 < r)
    (hE : Nonempty E) (inst : ThreeLin ι E) (x : Space ι) :
    (disjointCopy r inst).satFrac (copyAssignment x) = inst.satFrac x := by
  have hcardE : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hE
  have hcardER : (0 : ℝ) < (r : ℝ) * (Fintype.card E : ℝ) := by
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    exact mul_pos hrr (by exact_mod_cast hcardE)
  unfold satFrac
  rw [disjointCopy_satisfied_card_eq_sum]
  simp only [copyRestriction_copyAssignment]
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

omit [DecidableEq E] in
/-- If every assignment satisfies at most an `s` fraction of the original equations, the same holds
for the copy instance. -/
theorem disjointCopy_satFrac_le {r : ℕ} (hr : 0 < r)
    {inst : ThreeLin ι E} {s : ℝ}
    (hE : 0 < Fintype.card E)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (y : Space (Fin r × ι)) :
    (disjointCopy r inst).satFrac y ≤ s := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hER : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have hden : (0 : ℝ) < (r : ℝ) * (Fintype.card E : ℝ) := mul_pos hrR hER
  have hsum :
      ∑ a : Fin r, ((Finset.univ.filter fun e : E =>
        inst.Satisfies (copyRestriction y a) e).card : ℝ) ≤
        ∑ a : Fin r, s * (Fintype.card E : ℝ) := by
    apply Finset.sum_le_sum
    intro a ha
    have h := hsat (copyRestriction y a)
    rw [satFrac, div_le_iff₀ hER] at h
    exact h
  unfold satFrac
  rw [disjointCopy_satisfied_card_eq_sum]
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_sum]
  calc
    (∑ a : Fin r, ((Finset.univ.filter fun e : E =>
        inst.Satisfies (copyRestriction y a) e).card : ℝ)) /
        ((r : ℝ) * (Fintype.card E : ℝ)) ≤
        (∑ a : Fin r, s * (Fintype.card E : ℝ)) /
          ((r : ℝ) * (Fintype.card E : ℝ)) :=
      div_le_div_of_nonneg_right hsum hden.le
    _ = s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-! ## A legitimate tuple from distinct copies -/

omit [Fintype ι] [DecidableEq E] in
/-- If `E` is nonempty and `k ≤ r`, the copy instance has a legitimate `k`-tuple: one equation from
each of `k` distinct copies. -/
theorem disjointCopy_legitTuples_nonempty {r k : ℕ} {inst : ThreeLin ι E}
    (hE : Nonempty E) (hrk : k ≤ r) :
    (legitTuples (disjointCopy r inst) k).Nonempty := by
  classical
  obtain ⟨e₀⟩ := hE
  let emb : Fin k ↪ Fin r × E :=
    { toFun := fun a => (⟨a.1, lt_of_lt_of_le a.2 hrk⟩, e₀)
      inj' := by
        intro a b hab
        apply Fin.ext
        exact congrArg (fun z : Fin r × E => z.1.1) hab }
  let U : Finset (Fin r × E) :=
    (Finset.univ : Finset (Fin k)).map emb
  have hUcard : U.card = k := by
    simp [U]
  have hlegit : (disjointCopy r inst).Legit U := by
    intro e he e' he' hne
    have heU : e ∈ (Finset.univ : Finset (Fin k)).map emb := by simpa [U] using he
    have he'U : e' ∈ (Finset.univ : Finset (Fin k)).map emb := by simpa [U] using he'
    rcases Finset.mem_map.mp heU with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp he'U with ⟨b, hb, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxa := mem_disjointCopy_vars_iff.mp hx
    have hxb := mem_disjointCopy_vars_iff.mp hx'
    have hcopy : (emb a).1 ≠ (emb b).1 := by
      intro hcopy
      apply hne
      exact Prod.ext hcopy (by change e₀ = e₀; rfl)
    exact hcopy (hxa.1.trans hxb.1.symm)
  have hlegitB : (disjointCopy r inst).LegitB U := by
    intro e he e' he' hne x hx y hy f hxf hyf
    have heU : e ∈ (Finset.univ : Finset (Fin k)).map emb := by simpa [U] using he
    have he'U : e' ∈ (Finset.univ : Finset (Fin k)).map emb := by simpa [U] using he'
    rcases Finset.mem_map.mp heU with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp he'U with ⟨b, hb, rfl⟩
    have hxe := mem_disjointCopy_vars_iff.mp hx
    have hye := mem_disjointCopy_vars_iff.mp hy
    have hxf' := mem_disjointCopy_vars_iff.mp hxf
    have hyf' := mem_disjointCopy_vars_iff.mp hyf
    apply hne
    apply Prod.ext
    · exact hxe.1.trans (hxf'.1.symm.trans (hyf'.1.trans hye.1.symm))
    · change e₀ = e₀
      rfl
  exact ⟨U, mem_legitTuples.mpr ⟨hUcard, hlegit, hlegitB⟩⟩

/-! ## Enough equations -/

omit [Fintype ι] in
/-- For a nonempty regular instance and `1 ≤ k`, the copy count `r = max k m₀` is positive and at
least `k`, and the copy instance has at least `m₀` equations, is regular, and has a legitimate
`k`-tuple of equations. -/
theorem disjointCopy_max_properties {m₀ k : ℕ} {inst : ThreeLin ι E}
    (hk : 1 ≤ k) (hE : Nonempty E) (hreg : inst.IsRegular) :
    0 < max k m₀ ∧ k ≤ max k m₀ ∧
      m₀ ≤ Fintype.card (Fin (max k m₀) × E) ∧
      (disjointCopy (max k m₀) inst).IsRegular ∧
      (legitTuples (disjointCopy (max k m₀) inst) k).Nonempty := by
  let _ : Nonempty E := hE
  have hcardEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hE
  have hcardE1 : 1 ≤ Fintype.card E := by omega
  have hrk : k ≤ max k m₀ := le_max_left _ _
  have hrm : m₀ ≤ max k m₀ := le_max_right _ _
  have hrpos : 0 < max k m₀ := lt_of_lt_of_le hk hrk
  have hsizeNat : m₀ ≤ max k m₀ * Fintype.card E := by
    calc
      m₀ = m₀ * 1 := by simp
      _ ≤ max k m₀ * Fintype.card E := Nat.mul_le_mul hrm hcardE1
  have hsize : m₀ ≤ Fintype.card (Fin (max k m₀) × E) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hsizeNat
  exact ⟨hrpos, hrk, hsize, disjointCopy_isRegular hreg,
    disjointCopy_legitTuples_nonempty hE hrk⟩

/-- For a nonempty regular instance with at most an `s` fraction of satisfiable equations and
`1 ≤ k`, some number `r ≥ k` of disjoint copies gives a regular instance with at least `m₀`
equations, a legitimate `k`-tuple, and at most an `s` fraction of satisfiable equations. -/
theorem exists_large_disjointCopy {m₀ k : ℕ} {inst : ThreeLin ι E} {s : ℝ}
    (hk : 1 ≤ k) (hE : Nonempty E) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s) :
    ∃ r : ℕ, 0 < r ∧ k ≤ r ∧
      m₀ ≤ Fintype.card (Fin r × E) ∧
      (disjointCopy r inst).IsRegular ∧
      (legitTuples (disjointCopy r inst) k).Nonempty ∧
      ∀ y : Space (Fin r × ι), (disjointCopy r inst).satFrac y ≤ s := by
  let _ : Nonempty E := hE
  have hcardE : 0 < Fintype.card E := Fintype.card_pos
  obtain ⟨hrpos, hrk, hsize, hcopyreg, hcopylegit⟩ :=
    disjointCopy_max_properties hk hE hreg
  refine ⟨max k m₀, hrpos, hrk, hsize, hcopyreg, hcopylegit, ?_⟩
  intro y
  exact disjointCopy_satFrac_le hrpos hcardE hsat y

end SourceBlowup
end UniqueGames.KMS
