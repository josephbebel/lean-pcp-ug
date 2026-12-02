import Slice.BKM.Exact.Triangle

/-!
# BKM balanced multislice: independence number and supersaturation

This file proves §3 of the BKM exact-theorem notes (see `Slice.BKM.Exact.Basic`): Theorem 3.1,
that the largest independent sets of the BKM graph have density `1/3`, and Theorem 3.2
(supersaturation), a lower bound on the edge density of any set of density above `1/3`. It also
defines the dictator color classes used throughout the exact classification.
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators

noncomputable section

/-- The density `μ(A) = |A| / |V_n|`. -/
def measure (n : ℕ) (A : Finset (LongCodePoint 3 (wordLen n))) : ℝ :=
  (A.card : ℝ) / (multislice n).card

/-- The edge density `e(A) = Pr_{x ∼ V_n, y ∼ T_n x}[x, y ∈ A]`. -/
def edgeDensity (n : ℕ) (A : Finset (LongCodePoint 3 (wordLen n))) : ℝ := by
  classical
  exact Probability.avgOn (multislice n) fun x =>
    Probability.avgOn (neighbors n x) fun y => if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0

/-- `A` is an independent set of the BKM graph. -/
def IsIndependent (n : ℕ) (A : Finset (LongCodePoint 3 (wordLen n))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ IsBkmAdj x y

/-- The dictator color class `{x ∈ V_n : x_i = a}`. -/
def dictatorClass (n : ℕ) (i : Fin (wordLen n)) (a : ZMod 3) :
    Finset (LongCodePoint 3 (wordLen n)) :=
  (multislice n).filter fun x => x i = a

/-! The color-translation bijections used to count a fixed-coordinate dictator class. -/

/-- The color translation `x ↦ x + k`, adding `k ∈ ZMod 3` to every coordinate. -/
def colorShift {n : ℕ} (k : ZMod 3) (x : LongCodePoint 3 (wordLen n)) :
    LongCodePoint 3 (wordLen n) := fun i => x i + k

lemma colorShift_mem_multislice {n : ℕ} {k : ZMod 3}
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n) :
    colorShift k x ∈ multislice n := by
  rw [mem_multislice] at hx ⊢
  intro s
  have hpoint : ∀ i : Fin (wordLen n), colorShift k x i = s ↔ x i = s - k := by
    intro i
    dsimp [colorShift]
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      rw [h]
      ring
  calc
    symbolCount (colorShift k x) s =
        ((Finset.univ : Finset (Fin (wordLen n))).filter
          (fun i => x i = s - k)).card := by
      unfold symbolCount
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpoint i
    _ = symbolCount x (s - k) := by rfl
    _ = 2 * n := hx (s - k)

lemma colorShift_shift_neg {n : ℕ} (k : ZMod 3)
    (x : LongCodePoint 3 (wordLen n)) : colorShift (-k) (colorShift k x) = x := by
  funext i
  simp only [colorShift]
  ring

lemma colorShift_shift_pos {n : ℕ} (k : ZMod 3)
    (x : LongCodePoint 3 (wordLen n)) : colorShift k (colorShift (-k) x) = x := by
  funext i
  simp only [colorShift]
  ring

lemma card_dictatorClass_eq {n : ℕ} (i : Fin (wordLen n)) (a b : ZMod 3) :
    (dictatorClass n i a).card = (dictatorClass n i b).card := by
  let k : ZMod 3 := b - a
  refine Finset.card_bij' (fun x hx => colorShift k x) (fun y hy => colorShift (-k) y)
    ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨colorShift_mem_multislice hx'.1, ?_⟩
    dsimp [k]
    rw [← hx'.2]
    simp only [colorShift]
    ring
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨colorShift_mem_multislice hy'.1, ?_⟩
    dsimp [k]
    rw [← hy'.2]
    simp only [colorShift]
    ring
  · intro x hx
    exact colorShift_shift_neg k x
  · intro y hy
    exact colorShift_shift_pos k y

lemma card_inter_triangle_le_one {n : ℕ}
    (A : Finset (LongCodePoint 3 (wordLen n)))
    (hInd : IsIndependent n A)
    {C : Finset (LongCodePoint 3 (wordLen n))}
    (hC : C ∈ triangleSet n) : (A ∩ C).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp hy
  by_contra hxy
  have hadj : IsBkmAdj x y :=
    (mem_triangleSet.mp hC).2.2 x hx'.2 y hy'.2 hxy
  exact (hInd x hx'.1 y hy'.1 hxy) hadj

lemma triangle_intersection_incidence_card {n : ℕ}
    (A : Finset (LongCodePoint 3 (wordLen n)))
    (hA : A ⊆ multislice n) :
    ∑ C ∈ triangleSet n, (A ∩ C).card =
      A.card * (degree n / 2) := by
  let s : Finset (Σ C : Finset (LongCodePoint 3 (wordLen n)),
      LongCodePoint 3 (wordLen n)) :=
    (triangleSet n).sigma (fun C => A ∩ C)
  let t : Finset (Σ x : LongCodePoint 3 (wordLen n),
      Finset (LongCodePoint 3 (wordLen n))) :=
    A.sigma (fun x => trianglesThrough x)
  have hbij : s.card = t.card := by
    refine Finset.card_bij' (s := s) (t := t)
      (fun p _ => (⟨p.2, p.1⟩ :
        Σ x : LongCodePoint 3 (wordLen n), Finset (LongCodePoint 3 (wordLen n))))
      (fun q _ => (⟨q.2, q.1⟩ :
        Σ C : Finset (LongCodePoint 3 (wordLen n)),
          LongCodePoint 3 (wordLen n))) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨C, x⟩
      have hp' := Finset.mem_sigma.mp hp
      have hx' := Finset.mem_inter.mp hp'.2
      exact Finset.mem_sigma.mpr ⟨hx'.1, Finset.mem_filter.mpr ⟨hp'.1, hx'.2⟩⟩
    · intro q hq
      rcases q with ⟨x, C⟩
      have hq' := Finset.mem_sigma.mp hq
      have hC' := Finset.mem_filter.mp hq'.2
      exact Finset.mem_sigma.mpr ⟨hC'.1, Finset.mem_inter.mpr ⟨hq'.1, hC'.2⟩⟩
    · intro p hp
      rfl
    · intro q hq
      rfl
  rw [Finset.card_sigma] at hbij
  calc
    ∑ C ∈ triangleSet n, (A ∩ C).card =
        ∑ x ∈ A, (trianglesThrough x).card := by
      simpa [s, t] using hbij
    _ = ∑ x ∈ A, degree n / 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact card_triangles_containing_eq (hA hx)
    _ = A.card * (degree n / 2) := by simp [Nat.mul_comm]

lemma multislice_card_pos (n : ℕ) : 0 < (multislice n).card := by
  have hsum : ∑ s : ZMod 3, (2 * n) = wordLen n := by
    simp [wordLen, ZMod.card]
    ring
  have hcount := card_symbolClass_mul_prod_factorial (m := 3) (N := wordLen n)
    (A := fun _ : ZMod 3 => 2 * n) hsum
  have hEq : (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) =
      Nat.factorial (wordLen n) := by
    simpa [multislice] using hcount
  have hprod : 0 < (multislice n).card * ∏ s : ZMod 3, Nat.factorial (2 * n) := by
    rw [hEq]
    exact Nat.factorial_pos _
  exact pos_of_mul_pos_left hprod (Nat.zero_le _)

lemma triangle_normalization (n : ℕ) :
    (3 : ℝ) * (triangleSet n).card =
      ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
  have hsum := triangle_diag_sum_eq_vertex_sum
    (n := n) (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ))
  have hleft :
      (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
        (3 : ℝ) * (triangleSet n).card := by
    calc
      (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
          ∑ C ∈ triangleSet n, (3 : ℝ) := by
        apply Finset.sum_congr rfl
        intro C hC
        have htri := mem_triangleSet.mp hC
        simp [Finset.sum_const, htri.1]
      _ = (3 : ℝ) * (triangleSet n).card := by
        simp [Finset.sum_const, mul_comm]
  have hright :
      ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (1 : ℝ) ^ 2 =
        ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
    simp [Finset.sum_const, mul_comm]
  rw [← hleft, ← hright]
  exact hsum

lemma triangle_card_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (triangleSet n).card := by
  have hVpos : 0 < ((multislice n).card : ℝ) := by
    exact_mod_cast multislice_card_pos n
  have hdegree_pos_nat : 0 < degree n := by
    unfold degree
    exact pow_pos (Nat.choose_pos (by omega)) _
  have hVmem : (multislice n).Nonempty := Finset.card_pos.mp (multislice_card_pos n)
  obtain ⟨x, hx⟩ := hVmem
  have hwordLen_pos : 0 < wordLen n := by
    unfold wordLen
    omega
  let i : Fin (wordLen n) := ⟨0, hwordLen_pos⟩
  have hhalf_nat := (card_neighbors_coord_colors_eq_half hx i).2.2
  have hhalf_pos_nat : 0 < degree n / 2 := by omega
  have hhalf_pos : 0 < ((degree n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hhalf_pos_nat
  have hnorm := triangle_normalization n
  have hTnonneg : 0 ≤ ((triangleSet n).card : ℝ) := by
    exact_mod_cast Nat.zero_le (triangleSet n).card
  have hTpos_real : 0 < ((triangleSet n).card : ℝ) := by
    nlinarith [mul_pos hhalf_pos hVpos]
  exact_mod_cast hTpos_real

/-- **Theorem 3.1** (independence number): for every `n ≥ 1`, every independent set of the BKM
graph has density at most `1/3`, and some dictator color class is an independent set of density
exactly `1/3`. -/
theorem alpha_eq_third (n : ℕ) (hn : 1 ≤ n) :
    (∀ A : Finset (LongCodePoint 3 (wordLen n)),
        A ⊆ multislice n → IsIndependent n A → measure n A ≤ 1 / 3) ∧
      ∃ i : Fin (wordLen n), ∃ a : ZMod 3,
        IsIndependent n (dictatorClass n i a) ∧ measure n (dictatorClass n i a) = 1 / 3 := by
  classical
  constructor
  · intro A hA hInd
    have hsum_le_nat :
        ∑ C ∈ triangleSet n, (A ∩ C).card ≤ (triangleSet n).card := by
      calc
        ∑ C ∈ triangleSet n, (A ∩ C).card ≤ ∑ C ∈ triangleSet n, 1 := by
          apply Finset.sum_le_sum
          intro C hC
          exact card_inter_triangle_le_one A hInd hC
        _ = (triangleSet n).card := by simp
    have hsum_le :
        ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) ≤ (triangleSet n).card := by
      exact_mod_cast hsum_le_nat
    have hinc_nat := triangle_intersection_incidence_card A hA
    have hinc :
        ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) =
          (A.card : ℝ) * ((degree n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hinc_nat
    have hVpos : 0 < ((multislice n).card : ℝ) := by
      exact_mod_cast multislice_card_pos n
    have hdegree_pos_nat : 0 < degree n := by
      unfold degree
      exact pow_pos (Nat.choose_pos (by omega)) _
    have hVmem : (multislice n).Nonempty := Finset.card_pos.mp (multislice_card_pos n)
    obtain ⟨x, hx⟩ := hVmem
    have hwordLen_pos : 0 < wordLen n := by
      unfold wordLen
      omega
    let i : Fin (wordLen n) := ⟨0, hwordLen_pos⟩
    have hhalf_nat := (card_neighbors_coord_colors_eq_half hx i).2.2
    have hhalf_pos_nat : 0 < degree n / 2 := by omega
    have hhalf_pos : 0 < ((degree n / 2 : ℕ) : ℝ) := by
      exact_mod_cast hhalf_pos_nat
    have hnorm :
        (3 : ℝ) * (triangleSet n).card =
          ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
      have hsum := triangle_diag_sum_eq_vertex_sum
        (n := n) (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ))
      have hleft :
          (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
            (3 : ℝ) * (triangleSet n).card := by
        calc
          (∑ C ∈ triangleSet n, ∑ x ∈ C, (1 : ℝ) ^ 2) =
              ∑ C ∈ triangleSet n, (3 : ℝ) := by
            apply Finset.sum_congr rfl
            intro C hC
            have htri := mem_triangleSet.mp hC
            simp [Finset.sum_const, htri.1]
          _ = (3 : ℝ) * (triangleSet n).card := by
            simp [Finset.sum_const, mul_comm]
      have hright :
          ((degree n / 2 : ℕ) : ℝ) * ∑ x ∈ multislice n, (1 : ℝ) ^ 2 =
            ((degree n / 2 : ℕ) : ℝ) * (multislice n).card := by
        simp [Finset.sum_const, mul_comm]
      rw [← hleft, ← hright]
      exact hsum
    unfold measure
    apply (div_le_iff₀ hVpos).2
    nlinarith [hsum_le, hinc, hnorm]
  · have hwordLen_pos : 0 < wordLen n := by
      unfold wordLen
      omega
    let i : Fin (wordLen n) := ⟨0, hwordLen_pos⟩
    refine ⟨i, 0, ?_, ?_⟩
    · exact fun x hx y hy hxy => by
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        intro hadj
        exact (isBkmAdj_ne_coord hadj i) (hx'.2.trans hy'.2.symm)
    · let s : Finset (Σ a : ZMod 3, LongCodePoint 3 (wordLen n)) :=
        (Finset.univ : Finset (ZMod 3)).sigma (fun a => dictatorClass n i a)
      let t : Finset (LongCodePoint 3 (wordLen n)) := multislice n
      have hbij : s.card = t.card := by
        refine Finset.card_bij' (s := s) (t := t)
          (fun p _ => p.2)
          (fun x _ => (⟨x i, x⟩ :
            Σ a : ZMod 3, LongCodePoint 3 (wordLen n))) ?_ ?_ ?_ ?_
        · intro p hp
          rcases p with ⟨a, x⟩
          have hp' := Finset.mem_sigma.mp hp
          exact (Finset.mem_filter.mp hp'.2).1
        · intro x hx
          apply Finset.mem_sigma.mpr
          exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        · intro p hp
          rcases p with ⟨a, x⟩
          have hp' := Finset.mem_sigma.mp hp
          have hxi := (Finset.mem_filter.mp hp'.2).2
          apply Sigma.ext
          · exact hxi
          · rfl
        · intro x hx
          rfl
      have hcard : 3 * (dictatorClass n i 0).card = (multislice n).card := by
        have hbij' :
            (∑ a : ZMod 3, (dictatorClass n i a).card) = (multislice n).card := by
          simpa [s, t] using hbij
        calc
          3 * (dictatorClass n i 0).card =
              ∑ a : ZMod 3, (dictatorClass n i 0).card := by
                simp [Finset.sum_const]
          _ = ∑ a : ZMod 3, (dictatorClass n i a).card := by
            apply Finset.sum_congr rfl
            intro a ha
            exact (card_dictatorClass_eq i a 0).symm
          _ = (multislice n).card := hbij'
      have hVpos : 0 < ((multislice n).card : ℝ) := by
        exact_mod_cast multislice_card_pos n
      have hcard_real :
          (3 : ℝ) * (dictatorClass n i 0).card = (multislice n).card := by
        exact_mod_cast hcard
      unfold measure
      apply (div_eq_iff (ne_of_gt hVpos)).2
      nlinarith [hcard_real]

lemma indicator_sum_on_finset {α : Type*} [DecidableEq α]
    (A C : Finset α) :
    (∑ x ∈ C, if x ∈ A then (1 : ℝ) else 0) = (A ∩ C).card := by
  have hfilter : C.filter (fun x => x ∈ A) = A ∩ C := by
    ext x
    simp [and_comm]
  rw [Finset.sum_boole, hfilter]

lemma indicator_triangle_offdiag {n : ℕ}
    (A C : Finset (LongCodePoint 3 (wordLen n))) :
    (∑ x ∈ C, ∑ y ∈ C.erase x,
      (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) =
        ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1) := by
  have hsum :
      (∑ x ∈ C, if x ∈ A then (1 : ℝ) else 0) = ((A ∩ C).card : ℝ) :=
    indicator_sum_on_finset A C
  have hsquare :
      (∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0)) ^ 2 =
        (∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0) ^ 2) +
          ∑ x ∈ C, ∑ y ∈ C.erase x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) := by
    rw [show (∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0)) ^ 2 =
        (∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0)) *
          (∑ y ∈ C, (if y ∈ A then (1 : ℝ) else 0)) by ring]
    rw [Finset.sum_mul_sum]
    calc
      (∑ x ∈ C, ∑ y ∈ C, (if x ∈ A then (1 : ℝ) else 0) *
          (if y ∈ A then (1 : ℝ) else 0)) =
          ∑ x ∈ C, ((if x ∈ A then (1 : ℝ) else 0) ^ 2 +
            ∑ y ∈ C.erase x,
              (if x ∈ A then (1 : ℝ) else 0) *
                (if y ∈ A then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_erase_add _ _ hx]
        ring
      _ = (∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0) ^ 2) +
          ∑ x ∈ C, ∑ y ∈ C.erase x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib]
  have hdiag :
      ∑ x ∈ C, (if x ∈ A then (1 : ℝ) else 0) ^ 2 =
        ∑ x ∈ C, if x ∈ A then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x ∈ A <;> simp [h]
  nlinarith [hsquare, hsum, hdiag]

lemma measure_triangle_avg {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (LongCodePoint 3 (wordLen n)))
    (hA : A ⊆ multislice n) :
    measure n A =
      (1 / 3) * Probability.avgOn (triangleSet n)
        (fun C => ((A ∩ C).card : ℝ)) := by
  have hVpos_nat := multislice_card_pos n
  have hVne : (multislice n).card ≠ 0 := Nat.ne_of_gt hVpos_nat
  have hVcast_ne : ((multislice n).card : ℝ) ≠ 0 := by
    exact_mod_cast hVne
  have hTpos := triangle_card_pos hn
  have hTne : (triangleSet n).card ≠ 0 := Nat.ne_of_gt hTpos
  have hinc_nat := triangle_intersection_incidence_card A hA
  have hinc :
      ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) =
        (A.card : ℝ) * ((degree n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc_nat
  have hnorm := triangle_normalization n
  unfold measure
  simp only [Probability.avgOn, dite_eq_right hTne]
  field_simp [hVcast_ne, hTne]
  nlinarith [hinc, hnorm]

lemma edge_density_triangle_avg {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (LongCodePoint 3 (wordLen n))) :
    edgeDensity n A =
      (1 / 6) * Probability.avgOn (triangleSet n)
        (fun C => ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1)) := by
  classical
  have hVpos_nat := multislice_card_pos n
  have hVne : (multislice n).card ≠ 0 := Nat.ne_of_gt hVpos_nat
  have hVpos : 0 < ((multislice n).card : ℝ) := by exact_mod_cast hVpos_nat
  have hVcast_ne : ((multislice n).card : ℝ) ≠ 0 := by
    exact_mod_cast hVne
  have hdegree_pos_nat : 0 < degree n := by
    unfold degree
    exact pow_pos (Nat.choose_pos (by omega)) _
  have hdegree_ne : (degree n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hdegree_pos_nat)
  have hVmem : (multislice n).Nonempty := Finset.card_pos.mp hVpos_nat
  obtain ⟨x, hx⟩ := hVmem
  have hinner :
      (∑ x ∈ multislice n,
        if h : (neighbors n x).card = 0 then 0
        else (∑ y ∈ neighbors n x, if x ∈ A ∧ y ∈ A then (1 : ℝ) else 0) /
          (neighbors n x).card) =
        ∑ x ∈ multislice n,
          (∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
            (degree n : ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : (neighbors n x).card ≠ 0 := by
      rw [card_neighbors_eq_degree hx]
      exact Nat.ne_of_gt hdegree_pos_nat
    rw [dite_eq_right hne, card_neighbors_eq_degree hx]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hxi : x ∈ A <;> by_cases hyi : y ∈ A <;> simp [hxi, hyi]
  have houter :
      (∑ x ∈ multislice n,
          (∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
            (degree n : ℝ)) / (multislice n).card =
        (∑ x ∈ multislice n, ∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
          ((degree n : ℝ) * (multislice n).card) := by
    calc
      (∑ x ∈ multislice n,
          (∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
            (degree n : ℝ)) / (multislice n).card =
          ((∑ x ∈ multislice n, ∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
            (degree n : ℝ)) / (multislice n).card := by
              congr 1
              rw [Finset.sum_div]
      _ = (∑ x ∈ multislice n, ∑ y ∈ neighbors n x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0)) /
          ((degree n : ℝ) * (multislice n).card) := by
            field_simp [hdegree_ne, hVcast_ne]
  have hoff := triangle_offdiag_sum_eq_neighbor_sum hn
    (fun z : LongCodePoint 3 (wordLen n) => if z ∈ A then (1 : ℝ) else 0)
  have htri_sum :
      ∑ C ∈ triangleSet n,
          ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1) =
        ∑ x ∈ multislice n, ∑ y ∈ neighbors n x,
          (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) := by
    calc
      ∑ C ∈ triangleSet n,
          ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1) =
          ∑ C ∈ triangleSet n, ∑ x ∈ C, ∑ y ∈ C.erase x,
            (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro C hC
        exact (indicator_triangle_offdiag A C).symm
      _ = _ := hoff
  have hTpos := triangle_card_pos hn
  have hTne : (triangleSet n).card ≠ 0 := Nat.ne_of_gt hTpos
  have hTcast_ne : ((triangleSet n).card : ℝ) ≠ 0 := by
    exact_mod_cast hTne
  have hhalf_nat := (card_neighbors_coord_colors_eq_half hx
    ⟨0, by unfold wordLen; omega⟩).2.2
  have hhalf : (degree n : ℝ) = 2 * ((degree n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hhalf_nat
  have hnorm := triangle_normalization n
  have hscale :
      (6 : ℝ) * (triangleSet n).card =
        (degree n : ℝ) * (multislice n).card := by
    calc
      (6 : ℝ) * (triangleSet n).card =
          2 * ((3 : ℝ) * (triangleSet n).card) := by ring
      _ = 2 * (((degree n / 2 : ℕ) : ℝ) * (multislice n).card) := by
        rw [hnorm]
      _ = (degree n : ℝ) * (multislice n).card := by
        rw [hhalf]
        ring
  unfold edgeDensity
  simp only [Probability.avgOn, dite_eq_right hVne]
  rw [hinner, houter, dite_eq_right hTne]
  rw [htri_sum, ← hscale]
  field_simp [hTcast_ne]

lemma pointwise_supersaturation {m : ℕ} (hm : m ≤ 3) :
    (1 / 6 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) ≥
      max 0 (max ((m : ℝ) / 3 - 1 / 3) (2 * (m : ℝ) / 3 - 1)) := by
  interval_cases m <;> norm_num

lemma avgOn_const_mul {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (c : ℝ) (f : α → ℝ) :
    c * Probability.avgOn s f = Probability.avgOn s (fun x => c * f x) := by
  have hsne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  unfold Probability.avgOn
  simp only [dite_eq_right hsne]
  field_simp [hsne]
  rw [Finset.mul_sum]

lemma avgOn_add_const {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (c d : ℝ) (f : α → ℝ) :
    c * Probability.avgOn s f + d =
      Probability.avgOn s (fun x => c * f x + d) := by
  have hsne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  unfold Probability.avgOn
  simp only [dite_eq_right hsne]
  field_simp
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp [Finset.sum_const]

lemma avgOn_mono {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    Probability.avgOn s f ≤ Probability.avgOn s g := by
  have hsne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  have hspos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  unfold Probability.avgOn
  simp only [dite_eq_right hsne]
  apply (div_le_div_iff_of_pos_right hspos).2
  exact Finset.sum_le_sum hfg

lemma pointwise_ne_one_le_quadratic_sub_mean {m : ℕ} (hm : m ≤ 3) :
    (if m ≠ 1 then (1 : ℝ) else 0) ≤
      (m : ℝ) * ((m : ℝ) - 1) - ((m : ℝ) - 1) := by
  interval_cases m <;> norm_num

/-- **Theorem 3.2** (supersaturation): for every `n ≥ 1` and every `A ⊆ V_n`,
`e(A) ≥ max(0, μ(A) - 1/3, 2μ(A) - 1)`. -/
theorem supersaturation (n : ℕ) (hn : 1 ≤ n)
    (A : Finset (LongCodePoint 3 (wordLen n))) (hA : A ⊆ multislice n) :
    edgeDensity n A ≥ max 0 (max (measure n A - 1 / 3) (2 * measure n A - 1)) := by
  classical
  have hTpos := triangle_card_pos hn
  have hTnonempty : (triangleSet n).Nonempty := Finset.card_pos.mp hTpos
  let q : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => (1 / 6 : ℝ) * ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1)
  let g : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => ((A ∩ C).card : ℝ) / 3 - 1 / 3
  let k : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => 2 * ((A ∩ C).card : ℝ) / 3 - 1
  have hpoint : ∀ C ∈ triangleSet n,
      0 ≤ q C ∧ g C ≤ q C ∧ k C ≤ q C := by
    intro C hC
    have hm : (A ∩ C).card ≤ 3 := by
      calc
        (A ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
        _ = 3 := (mem_triangleSet.mp hC).1
    have hp := pointwise_supersaturation hm
    refine ⟨?_, ?_, ?_⟩
    · calc
        0 ≤ max 0 (max (((A ∩ C).card : ℝ) / 3 - 1 / 3)
            (2 * ((A ∩ C).card : ℝ) / 3 - 1)) := le_max_left _ _
        _ ≤ q C := by simpa [q] using hp
    · calc
        g C ≤ max (((A ∩ C).card : ℝ) / 3 - 1 / 3)
            (2 * ((A ∩ C).card : ℝ) / 3 - 1) := by simp [g]
        _ ≤ max 0 (max (((A ∩ C).card : ℝ) / 3 - 1 / 3)
            (2 * ((A ∩ C).card : ℝ) / 3 - 1)) := le_max_right _ _
        _ ≤ q C := by simpa [q] using hp
    · calc
        k C ≤ max (((A ∩ C).card : ℝ) / 3 - 1 / 3)
            (2 * ((A ∩ C).card : ℝ) / 3 - 1) := by simp [k]
        _ ≤ max 0 (max (((A ∩ C).card : ℝ) / 3 - 1 / 3)
            (2 * ((A ∩ C).card : ℝ) / 3 - 1)) := le_max_right _ _
        _ ≤ q C := by simpa [q] using hp
  have hqg : Probability.avgOn (triangleSet n) g ≤ Probability.avgOn (triangleSet n) q :=
    avgOn_mono _ hTnonempty g q (fun C hC => (hpoint C hC).2.1)
  have hqk : Probability.avgOn (triangleSet n) k ≤ Probability.avgOn (triangleSet n) q :=
    avgOn_mono _ hTnonempty k q (fun C hC => (hpoint C hC).2.2)
  have hq0 : 0 ≤ Probability.avgOn (triangleSet n) q :=
    Probability.avgOn_nonneg_of_nonneg _ _ (fun C hC => (hpoint C hC).1)
  have hmeasure := measure_triangle_avg hn A hA
  have hedge := edge_density_triangle_avg hn A
  have hmeasure_g : measure n A - 1 / 3 = Probability.avgOn (triangleSet n) g := by
    rw [hmeasure]
    have hlin := avgOn_add_const (triangleSet n) hTnonempty
      (1 / 3 : ℝ) (-1 / 3) (fun C => ((A ∩ C).card : ℝ))
    convert hlin using 1 <;> simp [g] <;> ring_nf
  have hmeasure_k : 2 * measure n A - 1 = Probability.avgOn (triangleSet n) k := by
    rw [hmeasure]
    have hlin := avgOn_add_const (triangleSet n) hTnonempty
      (2 / 3 : ℝ) (-1) (fun C => ((A ∩ C).card : ℝ))
    convert hlin using 1 <;> simp [k] <;> ring_nf
  have hedge_q : edgeDensity n A = Probability.avgOn (triangleSet n) q := by
    rw [hedge]
    have hlin := avgOn_const_mul (triangleSet n) hTnonempty
      (1 / 6 : ℝ) (fun C => ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1))
    convert hlin using 1
    apply congrArg (Probability.avgOn (triangleSet n))
    funext C
    simp [q]
    ring
  rw [hedge_q, hmeasure_g, hmeasure_k]
  exact max_le hq0 (max_le hqg hqk)

/-- Corollary of Theorem 3.2: if `e(A) ≤ η` then `μ(A) ≤ 1/3 + η`. -/
theorem measure_le_of_edgeDensity_le {n : ℕ} {A : Finset (LongCodePoint 3 (wordLen n))} {η : ℝ}
    (hn : 1 ≤ n) (hA : A ⊆ multislice n) (h : edgeDensity n A ≤ η) :
    measure n A ≤ 1 / 3 + η := by
  have hs := supersaturation n hn A hA
  have hbound : measure n A - 1 / 3 ≤ edgeDensity n A := by
    calc
      measure n A - 1 / 3 ≤ max (measure n A - 1 / 3) (2 * measure n A - 1) :=
        le_max_left _ _
      _ ≤ max 0 (max (measure n A - 1 / 3) (2 * measure n A - 1)) :=
        le_max_right _ _
      _ ≤ edgeDensity n A := hs
  linarith

/-- Corollary: if `μ(A) = 1/3 + τ`, then the fraction of BKM triangles that do not meet `A` in
exactly one point is at most `6 e(A) + 3|τ|`. -/
theorem prob_triangle_ne_one_le {n : ℕ} {A : Finset (LongCodePoint 3 (wordLen n))} {τ : ℝ}
    (hn : 1 ≤ n) (hA : A ⊆ multislice n) (hτ : measure n A = 1 / 3 + τ) :
    Probability.avgOn (triangleSet n) (fun C => if (A ∩ C).card ≠ 1 then (1 : ℝ) else 0)
      ≤ 6 * edgeDensity n A + 3 * |τ| := by
  classical
  have hTpos := triangle_card_pos hn
  have hTnonempty : (triangleSet n).Nonempty := Finset.card_pos.mp hTpos
  let bad : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => if (A ∩ C).card ≠ 1 then (1 : ℝ) else 0
  let mfun : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => ((A ∩ C).card : ℝ)
  let q : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1)
  let r : Finset (LongCodePoint 3 (wordLen n)) → ℝ :=
    fun C => q C - (mfun C - 1)
  have hpoint : ∀ C ∈ triangleSet n, bad C ≤ r C := by
    intro C hC
    have hm : (A ∩ C).card ≤ 3 := by
      calc
        (A ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
        _ = 3 := (mem_triangleSet.mp hC).1
    simpa [bad, mfun, q, r] using
      (pointwise_ne_one_le_quadratic_sub_mean hm)
  have hbad : Probability.avgOn (triangleSet n) bad ≤ Probability.avgOn (triangleSet n) r :=
    avgOn_mono _ hTnonempty bad r hpoint
  have hmeasure := measure_triangle_avg hn A hA
  have hedge := edge_density_triangle_avg hn A
  have hmean : Probability.avgOn (triangleSet n) mfun = 1 + 3 * τ := by
    have hmeasure' : measure n A =
        (1 / 3 : ℝ) * Probability.avgOn (triangleSet n) mfun := by
      simpa [mfun] using hmeasure
    linarith [hmeasure', hτ]
  have hquad : Probability.avgOn (triangleSet n) q = 6 * edgeDensity n A := by
    rw [hedge]
    calc
      Probability.avgOn (triangleSet n) q =
          Probability.avgOn (triangleSet n) (fun C =>
            ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1)) := by
        apply congrArg (Probability.avgOn (triangleSet n))
        funext C
        simp [q]
      _ = 6 * (1 / 6 * Probability.avgOn (triangleSet n)
          (fun C => ((A ∩ C).card : ℝ) * (((A ∩ C).card : ℝ) - 1))) := by ring
  have hr : Probability.avgOn (triangleSet n) r = 6 * edgeDensity n A - 3 * τ := by
    unfold r
    have hsub : Probability.avgOn (triangleSet n) (fun C => q C - (mfun C - 1)) =
        Probability.avgOn (triangleSet n) q - Probability.avgOn (triangleSet n) mfun + 1 := by
      unfold Probability.avgOn
      have hTne : (triangleSet n).card ≠ 0 := Finset.card_ne_zero.mpr hTnonempty
      simp only [dite_eq_right hTne]
      field_simp [hTne]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_const]
      ring
    rw [hsub, hquad, hmean]
    ring
  have habs : -3 * τ ≤ 3 * |τ| := by
    have hneg := neg_le_abs τ
    nlinarith
  rw [show Probability.avgOn (triangleSet n) (fun C =>
      if (A ∩ C).card ≠ 1 then (1 : ℝ) else 0) =
      Probability.avgOn (triangleSet n) bad by rfl]
  calc
    Probability.avgOn (triangleSet n) bad ≤ Probability.avgOn (triangleSet n) r := hbad
    _ = 6 * edgeDensity n A - 3 * τ := hr
    _ ≤ 6 * edgeDensity n A + 3 * |τ| := by linarith

end

end Slice.BKM.Exact
