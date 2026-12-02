import Slice.FKN.MainTheorems
import Probability.Average.OnFinset

/-!
# Uniform multislice dictator families

Counts the volume of a family specified by the colours at one coordinate
and computes its expansion under a uniform transposition of distinct coordinates.
-/

noncomputable section

open scoped BigOperators
open Finset
open scoped Classical

namespace Slice.FKN
open Probability

variable {n c : ℕ} {κ : Fin c → ℕ}

/-! ## Basic multislice counting -/

/-- The colour classes of any multislice point partition the coordinates, so the weights sum to
`n`. Used in the dictator counting argument below and in the spectral statements. -/
theorem sum_multislice_weights_eq_n {u : Multislice n c κ} :
    ∑ i : Fin c, κ i = n := by
  classical
  let fibres : Fin c → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun j => u.val j = i)
  have hdis : ∀ i ∈ (Finset.univ : Finset (Fin c)),
      ∀ i' ∈ (Finset.univ : Finset (Fin c)), i ≠ i' →
        Disjoint (fibres i) (fibres i') := by
    intro i _ i' _ hii
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact hii ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
  have hunion : (Finset.univ : Finset (Fin c)).biUnion fibres = Finset.univ := by
    ext j
    simp [fibres]
  calc
    ∑ i : Fin c, κ i = ∑ i : Fin c, (fibres i).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact (u.property i).symm
    _ = ((Finset.univ : Finset (Fin c)).biUnion fibres).card := by
      rw [Finset.card_biUnion hdis]
    _ = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- The incidence count behind the volume of a dictator family:
`|{u : u_j ∈ S}| · n = (∑_{i ∈ S} κ_i) · |U_κ|`. We count pairs `(u,k)` for which the colour at
coordinate `k` lies in `S` in two ways: coordinate transpositions identify all `k`-fibres, while
the prescribed colour classes count the incidences at each fixed `u`. -/
theorem dictatorSet_card_mul_n (j : Fin n) (S : Finset (Fin c)) :
    (Finset.univ.filter (fun u : Multislice n c κ => u.val j ∈ S)).card * n =
      (∑ i ∈ S, κ i) * Fintype.card (Multislice n c κ) := by
  classical
  let A : Fin n → Finset (Multislice n c κ) := fun k =>
    Finset.univ.filter (fun u => u.val k ∈ S)
  have hcard (k : Fin n) : (A k).card = (A j).card := by
    let e := transposeCoordsEquiv (κ := κ) j k
    apply Finset.card_bij (fun u _ => e u)
    · intro u hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simpa [e, transposeCoordsEquiv, transposeCoords, permAction,
        Equiv.swap_apply_right] using hu
    · intro u hu v hv huv
      exact e.injective huv
    · intro v hv
      refine ⟨e v, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simpa [e, transposeCoordsEquiv, transposeCoords, permAction,
          Equiv.swap_apply_right] using hv
      · exact e.apply_symm_apply v
  have hpoint (x : Fin c) :
      (if x ∈ S then 1 else 0) = ∑ i ∈ S, if x = i then 1 else 0 := by
    symm
    simp
  have hsumA : (∑ k : Fin n, (A k).card) =
      (Fintype.card (Multislice n c κ)) * (∑ i ∈ S, κ i) := by
    calc
      ∑ k : Fin n, (A k).card =
          ∑ k : Fin n, ∑ u : Multislice n c κ,
            if u.val k ∈ S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        change (Finset.univ.filter (fun u : Multislice n c κ => u.val k ∈ S)).card =
          ∑ u : Multislice n c κ, if u.val k ∈ S then 1 else 0
        rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter]
      _ = ∑ u : Multislice n c κ, ∑ k : Fin n,
            if u.val k ∈ S then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ u : Multislice n c κ, ∑ k : Fin n, ∑ i ∈ S,
            if u.val k = i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro k hk
        exact hpoint (u.val k)
      _ = ∑ u : Multislice n c κ, ∑ i ∈ S, κ i := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← u.property i]
        rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter]
      _ = (Fintype.card (Multislice n c κ)) * (∑ i ∈ S, κ i) := by
        rw [Finset.sum_const, Finset.card_univ]
        rfl
  calc
    (Finset.univ.filter (fun u : Multislice n c κ => u.val j ∈ S)).card * n =
        (A j).card * n := by rfl
    _ = n * (A j).card := by ac_rfl
    _ = ∑ _k : Fin n, (A j).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [Nat.nsmul_eq_mul]
    _ = ∑ k : Fin n, (A k).card := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (hcard k).symm
    _ = (Fintype.card (Multislice n c κ)) * (∑ i ∈ S, κ i) := hsumA
    _ = (∑ i ∈ S, κ i) * Fintype.card (Multislice n c κ) := by ac_rfl

/-- The volume of the dictator family `{u : u_j ∈ S}` is `(∑_{i ∈ S} κ_i) / n`; this follows
from `dictatorSet_card_mul_n` and is used in the converse direction of Corollary 4.4. -/
theorem vol_dictatorSet (j : Fin n) (S : Finset (Fin c))
    (hsum : ∑ i : Fin c, κ i = n) :
    vol (Finset.univ.filter (fun u : Multislice n c κ => u.val j ∈ S)) =
      (∑ i ∈ S, (κ i : ℝ)) / (n : ℝ) := by
  classical
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hjn : j.val < n := j.isLt
  have hn : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Multislice n c κ) ≠ 0)
  have hcard := dictatorSet_card_mul_n (κ := κ) j S
  have hcardR :
      (Finset.univ.filter (fun u : Multislice n c κ => u.val j ∈ S)).card * (n : ℝ) =
        (∑ i ∈ S, (κ i : ℝ)) * Fintype.card (Multislice n c κ) := by
    exact_mod_cast hcard
  unfold vol
  field_simp [hM, hnR]
  simpa [mul_comm] using hcardR

/-! ## Expansion -/

/-- **The transposition average of `F` at a fixed point `u`**: `E_τ[F(u^τ)]`, averaging over the
`n(n-1)` ordered pairs of distinct coordinates (equivalently, the `\binom{n}{2}` transpositions,
each counted twice). -/
def transpositionAverage (F : Multislice n c κ → ℝ) (u : Multislice n c κ) : ℝ := by
  classical
  exact Probability.avgOn (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2))
    (fun p => F (transposeCoords p.1 p.2 u))

/-- **The expansion `Φ(A)`** (§1.1): the probability that a uniformly random point of `A`, moved
by a uniformly random transposition, lands outside `A`. -/
def expansion (A : Finset (Multislice n c κ)) : ℝ := by
  classical
  exact Probability.avgOn (A ×ˢ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2))
    (fun q => if transposeCoords q.2.1 q.2.2 q.1 ∈ A then 0 else 1)

/-- The first identity in the proof of Lemma 4.2: for nonempty `A`,
`Φ(A) = 1 - vol(A)⁻¹ · E[1_A · E_τ[1_A^τ]]`. The transposition average is taken over ordered
pairs of distinct coordinates, as in `transpositionAverage`. -/
theorem expansion_eq_one_sub_transposition_inner
    (n c : ℕ) (κ : Fin c → ℕ) (hn : 2 ≤ n)
    (hsum : ∑ i : Fin c, κ i = n)
    (A : Finset (Multislice n c κ)) (hA : A.Nonempty) :
    expansion A =
      1 - (1 / vol A) *
        Probability.avg (fun u =>
          (if u ∈ A then (1 : ℝ) else 0) *
            transpositionAverage (fun v => if v ∈ A then (1 : ℝ) else 0) u) := by
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let ind : Multislice n c κ → ℝ := fun u => if u ∈ A then 1 else 0
  have hPcard : pSet.card = n * (n - 1) := by
    have hp : pSet = (Finset.univ : Finset (Fin n)).offDiag := by
      ext p
      simp [pSet]
    rw [hp, Finset.offDiag_card]
    simp [Fintype.card_fin, Nat.mul_sub_left_distrib]
  have hPpos : 0 < pSet.card := by
    rw [hPcard]
    exact Nat.mul_pos (by omega) (by omega)
  have hPne : pSet.card ≠ 0 := Nat.ne_of_gt hPpos
  have hAne : A.card ≠ 0 := Finset.card_ne_zero.mpr hA
  have hprodne : (A ×ˢ pSet).card ≠ 0 := by
    simp [Finset.card_product, hAne, hPne]
  have hindA : ∀ u : Multislice n c κ, ind u = if u ∈ A then (1 : ℝ) else 0 := by
    intro u
    rfl
  have hcross :
      (∑ q ∈ A ×ˢ pSet,
        (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0)) =
        ∑ u : Multislice n c κ, ind u *
          (∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u)) := by
    rw [Finset.sum_product]
    calc
      (∑ u ∈ A, ∑ p ∈ pSet,
        (if transposeCoords p.1 p.2 u ∈ A then (1 : ℝ) else 0)) =
          ∑ u ∈ A, ind u *
            (∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u)) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hpoint :
            ind u * (∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u)) =
              ∑ p ∈ pSet,
                (if transposeCoords p.1 p.2 u ∈ A then (1 : ℝ) else 0) := by
          rw [hindA]
          simp [hu, ind]
        exact hpoint.symm
      _ = ∑ u : Multislice n c κ, ind u *
          (∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u)) := by
        apply Finset.sum_subset (s₂ := Finset.univ)
        · simp
        · intro u hu huA
          simp [ind, huA]
  have hboundary :
      (∑ q ∈ A ×ˢ pSet,
        (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (0 : ℝ) else 1)) =
        (A.card * pSet.card : ℝ) -
          ∑ q ∈ A ×ˢ pSet,
            (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0) := by
    calc
      _ = ∑ q ∈ A ×ˢ pSet,
          ((1 : ℝ) - (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases hqA : transposeCoords q.2.1 q.2.2 q.1 ∈ A <;> simp [hqA]
      _ = (A.card * pSet.card : ℝ) -
          ∑ q ∈ A ×ˢ pSet,
            (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0) := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, Finset.card_product, Nat.cast_mul,
          nsmul_eq_mul]
  have hinner :
      Probability.avg (fun u => ind u *
        transpositionAverage ind u) =
        (∑ q ∈ A ×ˢ pSet,
          (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0)) /
          ((Fintype.card (Multislice n c κ) : ℝ) * pSet.card) := by
    unfold transpositionAverage
    rw [show (fun u => ind u * Probability.avgOn pSet
        (fun p => ind (transposeCoords p.1 p.2 u))) =
      fun u => ind u * ((∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u)) /
        (pSet.card : ℝ)) by
      funext u
      rw [avgOn_eq_sum_div hPne]]
    unfold Probability.avg
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div]
    rw [show (∑ u : Multislice n c κ, ind u *
        (∑ p ∈ pSet, ind (transposeCoords p.1 p.2 u))) =
      ∑ q ∈ A ×ˢ pSet,
        (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0) by
      exact hcross.symm]
    ring
  have hexpand :
      expansion A =
        ((A.card * pSet.card : ℝ) -
          ∑ q ∈ A ×ˢ pSet,
            (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (1 : ℝ) else 0)) /
          ((A.card : ℝ) * pSet.card) := by
    unfold expansion
    rw [show Probability.avgOn (A ×ˢ pSet)
        (fun q => if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (0 : ℝ) else 1) =
      ((∑ q ∈ A ×ˢ pSet,
        (if transposeCoords q.2.1 q.2.2 q.1 ∈ A then (0 : ℝ) else 1)) /
        ((A ×ˢ pSet).card : ℝ)) by
      rw [avgOn_eq_sum_div hprodne]]
    rw [hboundary, Finset.card_product, Nat.cast_mul]
  rw [hexpand, hinner]
  unfold vol
  have hUcard : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Multislice n c κ) ≠ 0)
  have hAcardR : (A.card : ℝ) ≠ 0 := by exact_mod_cast hAne
  have hPcardR : (pSet.card : ℝ) ≠ 0 := by exact_mod_cast hPne
  field_simp [hUcard, hAcardR, hPcardR]

/-- **The dictator family `A_{j,S}`** of Corollary 4.4: membership depends only on whether
coordinate `j`'s colour lies in `S`. -/
def dictatorSet (j : Fin n) (S : Finset (Fin c)) : Finset (Multislice n c κ) := by
  classical
  exact Finset.univ.filter (fun u => u.val j ∈ S)

/-- The ordered distinct-coordinate carrier has cardinality `n (n - 1)`. -/
theorem orderedDistinctPairs_card (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = n * (n - 1) := by
  classical
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let dSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hdiag : dSet.card = n := by
    calc
      dSet.card = (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          exact Finset.mem_univ _
        · intro p hp q hq hpq
          have hp2 := (Finset.mem_filter.mp hp).2
          have hq2 := (Finset.mem_filter.mp hq).2
          apply Prod.ext hpq
          exact hp2.symm.trans (hpq.trans hq2)
        · intro a ha
          refine ⟨(a, a), ?_, ?_⟩
          · simp [dSet]
          · rfl
      _ = n := by simp
  have hcarduniv :
      (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp
  have hadd : pSet.card + dSet.card = n * n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun p : Fin n × Fin n => p.1 = p.2)
    calc
      pSet.card + dSet.card = dSet.card + pSet.card := Nat.add_comm _ _
      _ = (Finset.univ : Finset (Fin n × Fin n)).card := by
        simpa [pSet, dSet] using h
      _ = n * n := hcarduniv
  have hsub : pSet.card = n * n - dSet.card :=
    Nat.eq_sub_of_add_eq hadd
  calc
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = pSet.card := by rfl
    _ = n * n - n := by rw [hsub, hdiag]
    _ = n * (n - 1) := by
      rw [Nat.mul_sub_left_distrib]
      simp

/-- The number of ordered pairs of distinct coordinates whose transposition moves a point
`u ∈ A_{j,S}` out of `A_{j,S}` is `2(n - ∑_{i ∈ S} κ_i)`. A transposition can leave `A_{j,S}` only
when one of its two coordinates is `j`, and the other coordinate must carry a colour outside `S`;
both orientations are counted because `expansion` averages over ordered distinct pairs. -/
theorem dictator_exit_count (j : Fin n) (S : Finset (Fin c))
    (u : Multislice n c κ) (hu : u ∈ dictatorSet j S) :
    (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)),
      (if transposeCoords p.1 p.2 u ∈ dictatorSet j S then (0 : ℝ) else 1)) =
      2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ)) := by
  let bad : Fin n → Fin n → ℝ := fun a b =>
    if transposeCoords a b u ∈ dictatorSet j S then 0 else 1
  have hu' : u.val j ∈ S := by
    simpa [dictatorSet] using hu
  have hbad (a b : Fin n) (hab : a ≠ b) :
      bad a b =
        if a = j then (if u.val b ∉ S then 1 else 0)
        else if b = j then (if u.val a ∉ S then 1 else 0)
        else 0 := by
    dsimp [bad]
    by_cases haj : a = j
    · subst a
      by_cases hbj : b = j
      · exact (hab hbj.symm).elim
      · simp [dictatorSet, transposeCoords, permAction, Equiv.swap_apply_left]
    · by_cases hbj : b = j
      · subst b
        simp [dictatorSet, transposeCoords, permAction, Equiv.swap_apply_right, haj]
      · have hja : j ≠ a := Ne.symm haj
        have hjb : j ≠ b := Ne.symm hbj
        simp [dictatorSet, transposeCoords, permAction,
          Equiv.swap_apply_of_ne_of_ne hja hjb, haj, hbj, hu']
  have houtside :
      (∑ k : Fin n, (if u.val k ∉ S then (1 : ℝ) else 0)) =
        (n : ℝ) - (∑ i ∈ S, (κ i : ℝ)) := by
    have hins : (∑ k : Fin n, (if u.val k ∈ S then (1 : ℝ) else 0)) =
        (∑ i ∈ S, (κ i : ℝ)) := by
      calc
        (∑ k : Fin n, (if u.val k ∈ S then (1 : ℝ) else 0)) =
            ∑ k : Fin n, ∑ i ∈ S, (if u.val k = i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          symm
          simp [eq_comm]
        _ = ∑ i ∈ S, ∑ k : Fin n, (if u.val k = i then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
        _ = (∑ i ∈ S, (κ i : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          norm_cast
          rw [← u.property i]
          rw [Finset.card_eq_sum_ones]
          rw [Finset.sum_filter]
    calc
      (∑ k : Fin n, (if u.val k ∉ S then (1 : ℝ) else 0)) =
          (∑ k : Fin n, ((1 : ℝ) - (if u.val k ∈ S then (1 : ℝ) else 0))) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : u.val k ∈ S <;> simp [h]
      _ = (n : ℝ) - (∑ k : Fin n, (if u.val k ∈ S then (1 : ℝ) else 0)) := by
        rw [Finset.sum_sub_distrib]
        simp [Fintype.card_fin]
      _ = (n : ℝ) - (∑ i ∈ S, (κ i : ℝ)) := by
        rw [hins]
  have hrowj :
      (∑ b : Fin n, (if j ≠ b then bad j b else (0 : ℝ))) =
        ∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : j = b
    · subst b
      simp [hu']
    · have h' : b ≠ j := Ne.symm h
      rw [hbad j b h]
      simp [h]
  have hrowne (a : Fin n) (ha : a ≠ j) :
      (∑ b : Fin n, (if a ≠ b then bad a b else (0 : ℝ))) =
        if u.val a ∉ S then (1 : ℝ) else 0 := by
    calc
      (∑ b : Fin n, (if a ≠ b then bad a b else (0 : ℝ))) =
          (if a ≠ j then bad a j else (0 : ℝ)) := by
        refine Finset.sum_eq_single (s := (Finset.univ : Finset (Fin n)))
          (f := fun b => if a ≠ b then bad a b else (0 : ℝ)) j ?_ ?_
        · intro b hb hbj
          by_cases hab : a = b
          · subst b
            simp
          · rw [hbad a b hab]
            simp [ha, hbj]
        · intro hjnot
          exact (hjnot (Finset.mem_univ j)).elim
      _ = (if u.val a ∉ S then (1 : ℝ) else 0) := by
        rw [ite_eq_left ha]
        rw [hbad a j ha]
        simp [ha]
  have hsum :
      (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)),
        bad p.1 p.2) =
        2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hinner (a : Fin n) :
        (∑ b : Fin n, if a ≠ b then bad a b else (0 : ℝ)) =
          if a = j then (∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0))
          else (if u.val a ∉ S then (1 : ℝ) else 0) := by
      by_cases ha : a = j
      · subst a
        simpa using hrowj
      · simpa [ha] using hrowne a ha
    have hfiltered :
        (∑ a : Fin n, if a = j then (0 : ℝ)
          else (if u.val a ∉ S then (1 : ℝ) else 0)) =
          ∑ a : Fin n, (if u.val a ∉ S then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : a = j
      · subst a
        simp [hu']
      · simp [h]
    calc
      (∑ a : Fin n, ∑ b : Fin n, if a ≠ b then bad a b else (0 : ℝ)) =
          ∑ a : Fin n, (if a = j then
            (∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0))
            else (if u.val a ∉ S then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hinner a
      _ = (∑ a : Fin n, if a = j then
            (∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0))
            else (0 : ℝ)) +
          (∑ a : Fin n, if a = j then (0 : ℝ)
            else (if u.val a ∉ S then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : a = j <;> simp [h]
      _ = (∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0)) +
          (∑ a : Fin n, (if u.val a ∉ S then (1 : ℝ) else 0)) := by
        rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin n)) j
            (fun _ => (∑ b : Fin n, (if u.val b ∉ S then (1 : ℝ) else 0)))]
        simp only [Finset.mem_univ, ite_true]
        rw [hfiltered]
      _ = 2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ)) := by
        rw [houtside]
        ring
  simpa [bad] using hsum

/-- The dictator family `A_{j,S}` attains the bound of Lemma 4.3:
`Φ(A_{j,S}) = 2(1 - vol(A_{j,S}))/(n-1)`. This is the calculation in the first part of
Corollary 4.4, before substituting the volume formula. -/
theorem expansion_dictatorSet (j : Fin n) (S : Finset (Fin c))
    (hsum : ∑ i : Fin c, κ i = n)
    (hn : 2 ≤ n) (hA : (dictatorSet (κ := κ) j S).Nonempty) :
    expansion (dictatorSet (κ := κ) j S) =
      2 * (1 - vol (dictatorSet (κ := κ) j S)) / ((n : ℝ) - 1) := by
  let pSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hpCard : pSet.card = n * (n - 1) := by
    simpa [pSet] using orderedDistinctPairs_card n
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  have hpPos : 0 < pSet.card := by
    rw [hpCard]
    exact Nat.mul_pos hn0 hn1
  have hpNe : pSet.card ≠ 0 := Nat.ne_of_gt hpPos
  have hAc : (dictatorSet (κ := κ) j S).card ≠ 0 := by
    exact Finset.card_ne_zero.mpr hA
  have hprodNe : ((dictatorSet (κ := κ) j S) ×ˢ pSet).card ≠ 0 := by
    simp [Finset.card_product, hAc, hpNe]
  have hsumprod :
      (∑ q ∈ (dictatorSet (κ := κ) j S) ×ˢ pSet,
        (if transposeCoords q.2.1 q.2.2 q.1 ∈ dictatorSet (κ := κ) j S then
            (0 : ℝ) else 1)) =
        (dictatorSet (κ := κ) j S).card *
          (2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ))) := by
    rw [Finset.sum_product]
    calc
      (∑ u ∈ dictatorSet (κ := κ) j S, ∑ p ∈ pSet,
          (if transposeCoords p.1 p.2 u ∈ dictatorSet (κ := κ) j S then
              (0 : ℝ) else 1)) =
          ∑ u ∈ dictatorSet (κ := κ) j S,
            (2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ))) := by
        apply Finset.sum_congr rfl
        intro u hu
        simpa [pSet] using dictator_exit_count (κ := κ) j S u hu
      _ = (dictatorSet (κ := κ) j S).card *
          (2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ))) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
  have hexp :
      expansion (dictatorSet (κ := κ) j S) =
        (dictatorSet (κ := κ) j S).card *
          (2 * ((n : ℝ) - ∑ i ∈ S, (κ i : ℝ))) /
            ((dictatorSet (κ := κ) j S).card * pSet.card) := by
    unfold expansion
    change Probability.avgOn ((dictatorSet (κ := κ) j S) ×ˢ pSet) _ = _
    simp only [Probability.avgOn]
    split
    · rename_i hz
      exact (hprodNe hz).elim
    · rw [hsumprod, Finset.card_product, Nat.cast_mul]
  rw [hexp, hpCard]
  have hvol :
      vol (dictatorSet (κ := κ) j S) =
        (∑ i ∈ S, (κ i : ℝ)) / (n : ℝ) := by
    simpa [dictatorSet] using vol_dictatorSet (κ := κ) j S hsum
  rw [hvol]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hAc, hpNe, hnR, hn1R, Nat.cast_mul]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  ring

end Slice.FKN
