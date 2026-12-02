import Slice.SymmetricGroup.PBiased.MomentCore

open Finset
open scoped BigOperators

noncomputable section

/-!
# Degree-one case of the upper half of Claim 6.10

The degree-one case of the upper half of Claim 6.10 of Filmus–Kindler–Lifshitz–Minzer, used for
Theorem 2.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games*.  For a matrix `A` with zero row and
column sums, the fourth moment of `π ↦ ∑ᵢ A i (π i)` over uniform permutations is at most
`1 + 10⁶/n` times the sum over coordinate configurations with no singleton
(`degreeOne_coefficient_permFourthMoment_le_pairConfigNoSingleton_sum`).  The proof keeps the
paper's signed collision-pattern expansion through its normalization and carrier comparison.
-/

namespace Slice.SymmetricGroup
namespace DegreeOneEndpoint

lemma tripleErase_swap12 {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i,
      ∑ k ∈ (s.erase i).erase j, f i j k) =
      ∑ i ∈ s, ∑ j ∈ s.erase i,
        ∑ k ∈ (s.erase i).erase j, f j i k := by
  have herase : ∀ (i j : α), (s.erase i).erase j = (s.erase j).erase i := by
    intro i j
    ext x
    simp [and_left_comm]
  have hswap := doubleErase_swap (s := s)
    (f := fun i j => ∑ k ∈ (s.erase i).erase j, f i j k)
  calc
    (∑ i ∈ s, ∑ j ∈ s.erase i,
        ∑ k ∈ (s.erase i).erase j, f i j k) =
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (fun i j => ∑ k ∈ (s.erase i).erase j, f i j k) i j := by rfl
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i,
          (fun i j => ∑ k ∈ (s.erase i).erase j, f i j k) j i := hswap
    _ = ∑ i ∈ s, ∑ j ∈ s.erase i,
          ∑ k ∈ (s.erase i).erase j, f j i k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [herase]

lemma tripleErase_swap23 {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i,
      ∑ k ∈ (s.erase i).erase j, f i j k) =
      ∑ i ∈ s, ∑ j ∈ s.erase i,
        ∑ k ∈ (s.erase i).erase j, f i k j := by
  apply Finset.sum_congr rfl
  intro i hi
  exact doubleErase_swap (s := s.erase i) (f := fun j k => f i j k)

lemma degreeOne_row_partition_A {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) =
      let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
        ∑ π : Equiv.Perm (Fin n),
          A i0 (π i0) * A i1 (π i1) * A i2 (π i2) * A i3 (π i3)
      ∑ i : Fin n,
        (F i i i i +
          ∑ j ∈ (univ.erase i), F i i i j +
          ∑ j ∈ (univ.erase i),
            (F i i j i + F i i j j +
              ∑ k ∈ (univ.erase i).erase j, F i i j k) +
          ∑ j ∈ (univ.erase i),
            (F i j i i + F i j i j +
              ∑ k ∈ (univ.erase i).erase j, F i j i k +
              F i j j i + F i j j j +
              ∑ k ∈ (univ.erase i).erase j, F i j j k +
              ∑ k ∈ (univ.erase i).erase j,
                (F i j k i + F i j k j + F i j k k +
                  ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l))) := by
  let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
    ∑ π : Equiv.Perm (Fin n),
      A i0 (π i0) * A i1 (π i1) * A i2 (π i2) * A i3 (π i3)
  change (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) =
    ∑ i : Fin n,
      (F i i i i +
        ∑ j ∈ (univ.erase i), F i i i j +
        ∑ j ∈ (univ.erase i),
          (F i i j i + F i i j j +
            ∑ k ∈ (univ.erase i).erase j, F i i j k) +
        ∑ j ∈ (univ.erase i),
          (F i j i i + F i j i j +
            ∑ k ∈ (univ.erase i).erase j, F i j i k +
            F i j j i + F i j j j +
            ∑ k ∈ (univ.erase i).erase j, F i j j k +
            ∑ k ∈ (univ.erase i).erase j,
              (F i j k i + F i j k j + F i j k k +
                ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l)))
  calc
    (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) =
        ∑ π : Equiv.Perm (Fin n),
          ∑ c : Fin 4 → Fin n,
            ∏ r : Fin 4, A (c r) (π (c r)) := by
      apply Finset.sum_congr rfl
      intro π hπ
      simpa using (sum_pow_four_eq_sum_pi (z := fun i : Fin n => A i (π i)))
    _ = ∑ c : Fin 4 → Fin n,
          ∑ π : Equiv.Perm (Fin n),
            ∏ r : Fin 4, A (c r) (π (c r)) := by
      rw [Finset.sum_comm]
    _ = ∑ c : (Fin n × Fin n × Fin n × Fin n),
          F c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      rw [Fintype.sum_equiv DegreeOneRowPartition.fourFunctionEquiv]
      intro c
      simp only [DegreeOneRowPartition.fourFunctionEquiv]
      have hc : c = ![c 0, c 1, c 2, c 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hc]
      dsimp [F]
      apply Finset.sum_congr rfl
      intro π hπ
      simp [Fin.prod_univ_succ]
      ring
    _ = _ := by
      simpa only [Fintype.sum_prod_type, Prod.fst, Prod.snd] using
        (DegreeOneRowPartition.sum_four_slots_partition F)

lemma degreeOne_row_partition_group_A {n : ℕ} (A : Fin n → Fin n → ℝ) :
    let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
      ∑ π : Equiv.Perm (Fin n),
        A i0 (π i0) * A i1 (π i1) * A i2 (π i2) * A i3 (π i3)
    let U : ℝ := ∑ i : Fin n, F i i i i
    let T : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i i j
    let Q : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j j
    let M : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j, F i i j k
    let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l
    (∑ i : Fin n,
      (F i i i i +
        ∑ j ∈ (univ.erase i), F i i i j +
        ∑ j ∈ (univ.erase i),
          (F i i j i + F i i j j +
            ∑ k ∈ (univ.erase i).erase j, F i i j k) +
        ∑ j ∈ (univ.erase i),
          (F i j i i + F i j i j +
            ∑ k ∈ (univ.erase i).erase j, F i j i k +
            F i j j i + F i j j j +
            ∑ k ∈ (univ.erase i).erase j, F i j j k +
            ∑ k ∈ (univ.erase i).erase j,
              (F i j k i + F i j k j + F i j k k +
                ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l)))) =
      U + 4 * T + 3 * Q + 6 * M + D := by
  let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
    ∑ π : Equiv.Perm (Fin n),
      A i0 (π i0) * A i1 (π i1) * A i2 (π i2) * A i3 (π i3)
  let U : ℝ := ∑ i : Fin n, F i i i i
  let T : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i i j
  let Q : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j j
  let M : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j, F i i j k
  let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j,
      ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l
  have h31a :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j i) = T := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have h31b :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i j i i) = T := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have h31c :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i j j j) = T := by
    have hswap := doubleErase_swap (s := (univ : Finset (Fin n)))
      (f := fun i j => F i j j j)
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i j j j) =
          ∑ i ∈ (univ : Finset (Fin n)),
            ∑ j ∈ (univ.erase i), F i j j j := by rfl
      _ = ∑ i ∈ (univ : Finset (Fin n)),
            ∑ j ∈ (univ.erase i), F j i i i := hswap
      _ = T := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
  have h22a :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i j i j) = Q := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have h22b :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i j j i) = Q := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have hm1 :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i j i k) = M := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have hm2 :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i j j k) = M := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j, F i j j k) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j, F j i i k :=
        tripleErase_swap12 (s := (univ : Finset (Fin n)))
          (f := fun i j k => F i j j k)
      _ = M := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
  have hm3 :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i j k i) = M := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [F]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have hm4 :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i j k j) = M := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j, F i j k j) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j, F j i k i :=
        tripleErase_swap12 (s := (univ : Finset (Fin n)))
          (f := fun i j k => F i j k j)
      _ = M := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
  have hm5 :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i j k k) = M := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j, F i j k k) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j, F i k j j :=
        tripleErase_swap23 (s := (univ : Finset (Fin n)))
          (f := fun i j k => F i j k k)
      _ = ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j, F j k i i :=
        tripleErase_swap12 (s := (univ : Finset (Fin n)))
          (f := fun i j k => F i k j j)
      _ = M := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
  dsimp [U, T, Q, M, D]
  simp only [Finset.sum_add_distrib]
  rw [h31a, h31b, h31c, h22a, h22b, hm1, hm2, hm3, hm4, hm5]
  ring

/-- Injective `1`-tuples in `Fin n` are the elements of `Fin n`. -/
def injectiveOneEquiv {n : ℕ} : InjectiveTuple 1 n ≃ Fin n where
  toFun := fun J => J.1 0
  invFun := fun i => ⟨![i], by
    intro x y hxy
    fin_cases x ; fin_cases y ; rfl⟩
  left_inv := by
    intro J
    apply Subtype.ext
    funext x
    fin_cases x
    rfl
  right_inv := by
    intro i
    rfl

lemma sum_injective_one {n : ℕ} (f : Fin n → ℝ) :
    (∑ J : InjectiveTuple 1 n, f (J.1 0)) = ∑ i : Fin n, f i := by
  rw [Fintype.sum_equiv injectiveOneEquiv]
  intro J
  rfl

lemma card_compl_range_injective_one {n : ℕ} {i : Fin n} :
    Nat.card (Set.compl (Set.range (![i] : Fin 1 → Fin n))) = n - 1 := by
  let I : Fin 1 → Fin n := ![i]
  have hI : Function.Injective I := by
    intro x y hxy
    fin_cases x ; fin_cases y ; rfl
  have hcomp := Set.ncard_compl (Set.range I)
  have hsets : Set.compl (Set.range I) = (Set.range I)ᶜ := by
    rfl
  have hrange : (Set.range I).ncard = 1 := by
    rw [Set.ncard_range_of_injective hI]
    simp
  rw [hsets]
  rw [Nat.card_coe_set_eq]
  rw [hrange] at hcomp
  simpa only [Nat.card_fin] using hcomp

lemma sum_perm_single_four {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    (∑ π : Equiv.Perm (Fin n), A i (π i) ^ 4) =
      (Nat.factorial (n - 1) : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
  let I : Fin 1 → Fin n := ![i]
  let g : Fin 1 → Fin n → ℝ := ![fun x => A i x ^ 4]
  have hI : Function.Injective I := by
    intro x y hxy
    fin_cases x ; fin_cases y ; rfl
  have h := sum_perm_prod_of_injective_row I hI g
  rw [card_compl_range_injective_one] at h
  have hprod :
      (∑ J : InjectiveTuple 1 n, ∏ r : Fin 1, g r (J.1 r)) =
        ∑ J : InjectiveTuple 1 n, g 0 (J.1 0) := by
    apply Finset.sum_congr rfl
    intro J hJ
    simp
  have hsum :
      (∑ J : InjectiveTuple 1 n, ∏ r : Fin 1, g r (J.1 r)) =
        ∑ x : Fin n, A i x ^ 4 := by
    calc
      (∑ J : InjectiveTuple 1 n, ∏ r : Fin 1, g r (J.1 r)) =
          ∑ J : InjectiveTuple 1 n, g 0 (J.1 0) := hprod
      _ = ∑ x : Fin n, g 0 x := sum_injective_one (g 0)
      _ = ∑ x : Fin n, A i x ^ 4 := by simp [g]
  rw [hsum] at h
  simpa [I, g, Fin.prod_univ_succ] using h

lemma degreeOne_source_decomposition {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i : Fin n, ∑ x : Fin n, A i x = 0)
    (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    let R : ℝ := ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4
    let Q : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2
    let M : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ x : Fin n, A i x ^ 2 *
          ∑ y ∈ (univ.erase x), A j y *
            ∑ z ∈ (univ.erase x).erase y, A k z
    let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
      ∑ k ∈ (univ.erase i).erase j,
        ∑ l ∈ ((univ.erase i).erase j).erase k,
          ((∑ x : Fin n, A i x * A j x) *
              (∑ y : Fin n, A k y * A l y) +
            (∑ x : Fin n, A i x * A k x) *
              (∑ y : Fin n, A j y * A l y) +
            (∑ x : Fin n, A i x * A l x) *
              (∑ y : Fin n, A j y * A k y) -
            6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)
    (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) =
      (Nat.factorial (n - 1) : ℝ) * R +
        4 * (Nat.factorial (n - 2) : ℝ) * R +
        3 * (Nat.factorial (n - 2) : ℝ) * Q +
        6 * (Nat.factorial (n - 3) : ℝ) * M +
        (Nat.factorial (n - 4) : ℝ) * D := by
  let F : Fin n → Fin n → Fin n → Fin n → ℝ := fun i0 i1 i2 i3 =>
    ∑ π : Equiv.Perm (Fin n),
      A i0 (π i0) * A i1 (π i1) * A i2 (π i2) * A i3 (π i3)
  let R : ℝ := ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4
  let Q : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2
  let M : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j,
      ∑ x : Fin n, A i x ^ 2 *
        ∑ y ∈ (univ.erase x), A j y *
          ∑ z ∈ (univ.erase x).erase y, A k z
  let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j,
      ∑ l ∈ ((univ.erase i).erase j).erase k,
        ((∑ x : Fin n, A i x * A j x) *
            (∑ y : Fin n, A k y * A l y) +
          (∑ x : Fin n, A i x * A k x) *
            (∑ y : Fin n, A j y * A l y) +
          (∑ x : Fin n, A i x * A l x) *
            (∑ y : Fin n, A j y * A k y) -
          6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)
  have hU :
      (∑ i : Fin n, F i i i i) = (Nat.factorial (n - 1) : ℝ) * R := by
    calc
      (∑ i : Fin n, F i i i i) =
          ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), A i (π i) ^ 4 := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = ∑ i : Fin n, (Nat.factorial (n - 1) : ℝ) *
          ∑ x : Fin n, A i x ^ 4 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact sum_perm_single_four A i
      _ = (Nat.factorial (n - 1) : ℝ) * R := by
        dsimp [R]
        rw [← Finset.mul_sum]
  have hT :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i i j) =
        (Nat.factorial (n - 2) : ℝ) * R := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i i j) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ π : Equiv.Perm (Fin n),
              A i (π i) ^ 3 * A j (π j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = (Nat.factorial (n - 2) : ℝ) * R :=
        sum_perm_three_one_eq_factorial_mul_fourth A hrow hcol
  have hQ :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j j) =
        (Nat.factorial (n - 2) : ℝ) * Q := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j j) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ π : Equiv.Perm (Fin n),
              A i (π i) ^ 2 * A j (π j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = (Nat.factorial (n - 2) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, A i x ^ 2 *
              ∑ y ∈ (univ.erase x), A j y ^ 2 :=
        sum_perm_two_square_target A
      _ = (Nat.factorial (n - 2) : ℝ) * Q := by rfl
  have hM :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j, F i i j k) =
          (Nat.factorial (n - 3) : ℝ) * M := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j, F i i j k) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ π : Equiv.Perm (Fin n),
                A i (π i) ^ 2 * A j (π j) * A k (π k) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [F]
        apply Finset.sum_congr rfl
        intro π hπ
        ring
      _ = (Nat.factorial (n - 3) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z :=
        sum_perm_three_mixed_target A
      _ = (Nat.factorial (n - 3) : ℝ) * M := by
        dsimp [M]
  have hD :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l) =
        (Nat.factorial (n - 4) : ℝ) * D := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ k ∈ (univ.erase i).erase j,
            ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l) =
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                ∑ π : Equiv.Perm (Fin n),
                  A i (π i) * A j (π j) * A k (π k) * A l (π l) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro l hl
        dsimp [F]
      _ = (Nat.factorial (n - 4) : ℝ) * D :=
        sum_perm_four_distinct_pairings A hrow
  have hpart := degreeOne_row_partition_A A
  have hgroup := degreeOne_row_partition_group_A A
  dsimp [R, Q, M, D]
  calc
    (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) =
        ∑ i : Fin n,
          (F i i i i +
            ∑ j ∈ (univ.erase i), F i i i j +
            ∑ j ∈ (univ.erase i),
              (F i i j i + F i i j j +
                ∑ k ∈ (univ.erase i).erase j, F i i j k) +
            ∑ j ∈ (univ.erase i),
              (F i j i i + F i j i j +
                ∑ k ∈ (univ.erase i).erase j, F i j i k +
                F i j j i + F i j j j +
                ∑ k ∈ (univ.erase i).erase j, F i j j k +
                ∑ k ∈ (univ.erase i).erase j,
                  (F i j k i + F i j k j + F i j k k +
                    ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l))) :=
      hpart
    _ = (∑ i : Fin n, F i i i i) +
          4 * (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i i j) +
          3 * (∑ i : Fin n, ∑ j ∈ (univ.erase i), F i i j j) +
          6 * (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j, F i i j k) +
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k, F i j k l) := by
      exact hgroup
    _ = (Nat.factorial (n - 1) : ℝ) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4 +
        4 * ((Nat.factorial (n - 2) : ℝ) *
          ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
        3 * ((Nat.factorial (n - 2) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
        6 * ((Nat.factorial (n - 3) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z) +
        (Nat.factorial (n - 4) : ℝ) *
          ∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ l ∈ ((univ.erase i).erase j).erase k,
                ((∑ x : Fin n, A i x * A j x) *
                    (∑ y : Fin n, A k y * A l y) +
                  (∑ x : Fin n, A i x * A k x) *
                    (∑ y : Fin n, A j y * A l y) +
                  (∑ x : Fin n, A i x * A l x) *
                    (∑ y : Fin n, A j y * A k y) -
                  6 * ∑ x : Fin n, A i x * A j x * A k x * A l x) := by
      rw [hU, hT, hQ, hM, hD]
  ring

end DegreeOneEndpoint

namespace DegreeOneEndpointCarrier

/-- Pairs of matrix coordinates `((i, x), (j, y))` with distinct rows `i ≠ j` and distinct columns
`x ≠ y`. -/
abbrev qIndex (n : ℕ) :=
  {x : (Fin n × Fin n) × (Fin n × Fin n) //
    x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2}

/-- A pair of coordinates in distinct rows and columns, viewed as a pair of distinct matrix
coordinates. -/
def qIndexMap {n : ℕ} (x : qIndex n) : DegreeOneHCarrier.degreeOnePairDistinct n :=
  ⟨x.1, by
    intro h
    have hp : (x.val.1.1, x.val.1.2) = (x.val.2.1, x.val.2.2) :=
      (finProdFinEquiv (m := n) (n := n)).injective h
    exact x.property.1 (congrArg Prod.fst hp)
  ⟩

lemma qIndexMap_injective {n : ℕ} :
    Function.Injective (@qIndexMap n) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : DegreeOneHCarrier.degreeOnePairDistinct n => z.val) h

/-- The weight `A(i,x)² · A(j,y)²` of the coordinate pair `((i, x), (j, y))`. -/
def qIndexWeight {n : ℕ} (A : Fin n → Fin n → ℝ)
    (x : qIndex n) : ℝ :=
  A x.val.1.1 x.val.1.2 ^ 2 * A x.val.2.1 x.val.2.2 ^ 2

lemma qIndex_sum_eq {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ x : qIndex n, qIndexWeight A x) =
      ∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 := by
  classical
  change (∑ x : {x : (Fin n × Fin n) × (Fin n × Fin n) //
      x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2},
      A x.val.1.1 x.val.1.2 ^ 2 * A x.val.2.1 x.val.2.2 ^ 2) = _
  rw [← Finset.sum_subtype (s :=
    (univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter
      (fun z => z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2)) (by simp)
    (fun z : (Fin n × Fin n) × (Fin n × Fin n) =>
      A z.1.1 z.1.2 ^ 2 * A z.2.1 z.2.2 ^ 2)]
  rw [← Finset.univ_product_univ]
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  have hpoint : ∀ j x : Fin n,
      (∑ y : Fin n,
        if i ≠ j ∧ x ≠ y then A i x ^ 2 * A j y ^ 2 else 0) =
        if i ≠ j then A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 else 0 := by
    intro j x
    by_cases hij : i = j
    · subst j
      simp
    · have hfilter : (univ.filter (fun y : Fin n => x ≠ y)) = univ.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro h
          exact ⟨Ne.symm h, trivial⟩
        · intro h
          exact Ne.symm h.1
      calc
        (∑ y : Fin n,
            if i ≠ j ∧ x ≠ y then A i x ^ 2 * A j y ^ 2 else 0) =
            ∑ y : Fin n, if x ≠ y then A i x ^ 2 * A j y ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          simp [hij]
        _ = ∑ y ∈ univ.filter (fun y : Fin n => x ≠ y),
              A i x ^ 2 * A j y ^ 2 := by
          rw [Finset.sum_filter]
        _ = ∑ y ∈ (univ.erase x), A i x ^ 2 * A j y ^ 2 := by
          rw [hfilter]
        _ = if i ≠ j then A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 else 0 := by
          rw [ite_eq_left hij]
          rw [← Finset.mul_sum]
  calc
    (∑ x : Fin n, ∑ j : Fin n, ∑ y : Fin n,
        if i ≠ j ∧ x ≠ y then A i x ^ 2 * A j y ^ 2 else 0) =
        ∑ x : Fin n, ∑ j : Fin n,
          (if i ≠ j then A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j x
    _ = ∑ x : Fin n, ∑ j ∈ (univ.erase i),
          A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      have hfilter : (univ.filter (fun j : Fin n => i ≠ j)) = univ.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro h
          exact ⟨Ne.symm h, trivial⟩
        · intro h
          exact Ne.symm h.1
      rw [hfilter]
    _ = ∑ j ∈ (univ.erase i), ∑ x : Fin n,
          A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2 := by
      rw [Finset.sum_comm]

end DegreeOneEndpointCarrier

end Slice.SymmetricGroup

namespace Slice.SymmetricGroup
namespace DegreeOneHCarrier

/-! ### The degree-one carrier is the complete no-singleton carrier

The carrier lemmas above give the easy inclusion of the all-equal and `2+2`
patterns into `pairConfigNoSingleton`.  At degree one those are all the patterns: a
`PairConfig 1 n` is a quadruple of matrix coordinates, and a quadruple with no singleton
has either one value or two values occurring twice.  This reverse inclusion is the
direction needed to use the carrier formula as an upper bound for the complete `H` sum.
-/

lemma degreeOneHCarrier_onePair_eq {n : ℕ} (u v : OrderedTuple 1 n) :
    (u, v) = onePair (u.1 0, v.1 0) := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl
  · apply Subtype.ext
    funext i
    fin_cases i
    rfl

lemma degreeOneHCarrier_mult_eq {n : ℕ} (c : PairConfig 1 n)
    (q : Fin n × Fin n) :
    pairConfigMult c (pairCoordinate q.1 q.2) =
      #{r : Fin 4 | pairCoordinate ((c r).1.1 0) ((c r).2.1 0) =
        pairCoordinate q.1 q.2} := by
  let s : Finset (Fin 4 × Fin 1) :=
    univ.filter (fun rl => pairCoordinate ((c rl.1).1.1 0) ((c rl.1).2.1 0) =
      pairCoordinate q.1 q.2)
  let t : Finset (Fin 4) :=
    univ.filter (fun r => pairCoordinate ((c r).1.1 0) ((c r).2.1 0) =
      pairCoordinate q.1 q.2)
  change s.card = t.card
  apply Finset.card_bij (fun rl _ => rl.1)
  · intro rl hrl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hrl).2⟩
  · intro rl hrl rl' hrl' heq
    exact Prod.ext heq (by apply Subsingleton.elim)
  · intro r hr
    refine ⟨(r, 0), ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩

/-- The quadruple `(q, ·, ·, ·)` in which `q` occupies slot `0` and slot `t + 1`, and `q'` the other
two slots: the three `2+2` patterns with first entry `q`. -/
def degreeOneHCarrier_twoTwoValues {α : Type*} (t : Fin 3) (q q' : α) : Fin 4 → α :=
  ![q, if t = 0 then q else q', if t = 1 then q else q', if t = 2 then q else q']

lemma degreeOneHCarrier_noSingleton_cases {α : Type*} [DecidableEq α] (q : Fin 4 → α)
    (h : ∀ x : α, #{r : Fin 4 | q r = x} ≠ 1) :
    (q 0 = q 1 ∧ q 0 = q 2 ∧ q 0 = q 3) ∨
      ∃ (t : Fin 3) (q' : α), q 0 ≠ q' ∧
        q = degreeOneHCarrier_twoTwoValues t (q 0) q' := by
  have hsingle {x : α} {i : Fin 4} (hxi : q i = x)
      (hneq : ∀ j : Fin 4, j ≠ i → q j ≠ x) :
      #{r : Fin 4 | q r = x} = 1 := by
    have hset : (Finset.univ.filter (fun r : Fin 4 => q r = x)) = {i} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hri
        exact hneq r hri hr
      · intro hri
        subst r
        exact hxi
    rw [hset]
    simp
  by_cases h01 : q 0 = q 1
  · by_cases h02 : q 0 = q 2
    · by_cases h03 : q 0 = q 3
      · exact Or.inl ⟨h01, h02, h03⟩
      · exfalso
        apply h (q 3)
        refine hsingle (i := 3) rfl ?_
        intro j hj
        fin_cases j <;> simp_all [eq_comm]
    · by_cases h23 : q 2 = q 3
      · right
        refine ⟨0, q 2, ?_, ?_⟩
        · exact h02
        · funext r
          fin_cases r <;>
            simp [degreeOneHCarrier_twoTwoValues, h01, h23]
      · exfalso
        apply h (q 2)
        refine hsingle (i := 2) rfl ?_
        intro j hj
        fin_cases j <;> simp_all [eq_comm]
  · by_cases h02 : q 0 = q 2
    · by_cases h13 : q 1 = q 3
      · right
        refine ⟨1, q 1, ?_, ?_⟩
        · exact h01
        · funext r
          fin_cases r <;>
            simp [degreeOneHCarrier_twoTwoValues, h02, h13]
      · exfalso
        apply h (q 1)
        refine hsingle (i := 1) rfl ?_
        intro j hj
        fin_cases j <;> simp_all [eq_comm]
    · by_cases h12 : q 1 = q 2
      · by_cases h03 : q 0 = q 3
        · right
          refine ⟨2, q 1, ?_, ?_⟩
          · exact h01
          · funext r
            fin_cases r <;>
              simp [degreeOneHCarrier_twoTwoValues, h12, h03]
        · exfalso
          apply h (q 0)
          refine hsingle (i := 0) rfl ?_
          intro j hj
          fin_cases j <;> simp_all [eq_comm]
      · by_cases h03 : q 0 = q 3
        · exfalso
          apply h (q 1)
          refine hsingle (i := 1) rfl ?_
          intro j hj
          fin_cases j <;> simp_all [eq_comm]
        · exfalso
          apply h (q 0)
          refine hsingle (i := 0) rfl ?_
          intro j hj
          have h10 : q 1 ≠ q 0 := Ne.symm h01
          have h20 : q 2 ≠ q 0 := Ne.symm h02
          have h30 : q 3 ≠ q 0 := Ne.symm h03
          fin_cases j
          · exact (hj rfl).elim
          · exact h10
          · exact h20
          · exact h30

lemma degreeOneHCarrierMap_surjective {n : ℕ} :
    ∀ c : PairConfig 1 n, c ∈ pairConfigNoSingleton 1 n →
      ∃ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHCarrierMap x = c := by
  intro c hc
  let q : Fin 4 → (Fin n × Fin n) :=
    fun r => ((c r).1.1 0, (c r).2.1 0)
  have hcr : ∀ r : Fin 4, c r = onePair (q r) := by
    intro r
    exact degreeOneHCarrier_onePair_eq _ _
  have hq : ∀ x : Fin n × Fin n, #{r : Fin 4 | q r = x} ≠ 1 := by
    intro x hx
    have hcmult := (mem_pairConfigNoSingleton.mp hc) (pairCoordinate x.1 x.2)
    apply hcmult
    rw [degreeOneHCarrier_mult_eq c x]
    have hset :
        (Finset.univ.filter (fun r : Fin 4 =>
          pairCoordinate (q r).1 (q r).2 = pairCoordinate x.1 x.2)) =
          (Finset.univ.filter (fun r : Fin 4 => q r = x)) := by
      apply Finset.filter_congr
      intro r hr
      constructor
      · intro hcoord
        exact (finProdFinEquiv (m := n) (n := n)).injective hcoord
      · intro hq'
        rw [hq']
    rw [hset]
    exact hx
  obtain hqall | ⟨t, q', hneq, hqt⟩ := degreeOneHCarrier_noSingleton_cases q hq
  · refine ⟨Sum.inl (q 0), ?_⟩
    funext r
    change allEqualConfig (q 0) r = c r
    rw [hcr r]
    have hqr : q r = q 0 := by
      rcases hqall with ⟨h01, h02, h03⟩
      fin_cases r
      · rfl
      · exact h01.symm
      · exact h02.symm
      · exact h03.symm
    rw [hqr]
    rfl
  · have hcoordneq : pairCoordinate (q 0).1 (q 0).2 ≠ pairCoordinate q'.1 q'.2 := by
      intro heq
      apply hneq
      exact (finProdFinEquiv (m := n) (n := n)).injective heq
    let z : degreeOnePairDistinct n := ⟨(q 0, q'), hcoordneq⟩
    refine ⟨Sum.inr (t, z), ?_⟩
    funext r
    change twoTwoConfig t (q 0) q' r = c r
    rw [hcr r]
    have hqr := congrFun hqt r
    rw [hqr]
    fin_cases r
    · rfl
    · by_cases ht : t = 0 <;>
        simp [twoTwoConfig, degreeOneHCarrier_twoTwoValues, ht]
    · by_cases ht : t = 1 <;>
        simp [twoTwoConfig, degreeOneHCarrier_twoTwoValues, ht]
    · by_cases ht : t = 2 <;>
        simp [twoTwoConfig, degreeOneHCarrier_twoTwoValues, ht]

lemma degreeOneHCarrierMap_image_eq {n : ℕ} :
    (Finset.univ.image (@degreeOneHCarrierMap n) : Finset (PairConfig 1 n)) =
      pairConfigNoSingleton 1 n := by
  apply Finset.Subset.antisymm
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, -, rfl⟩
    exact degreeOneHCarrierMap_mem x
  · intro c hc
    rcases degreeOneHCarrierMap_surjective c hc with ⟨x, hx⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩

lemma degreeOneHCarrier_sum_eq {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHWeight A (degreeOneHCarrierMap x)) =
      ∑ c ∈ pairConfigNoSingleton 1 n, degreeOneHWeight A c := by
  let φ := @degreeOneHCarrierMap n
  have hφ : Function.Injective φ := degreeOneHCarrierMap_injective
  have himage :
      (∑ c ∈ (Finset.univ.image φ : Finset (PairConfig 1 n)), degreeOneHWeight A c) =
        ∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
          degreeOneHWeight A (φ x) := by
    rw [Finset.sum_image hφ.injOn]
  calc
    (∑ x : Sum (Fin n × Fin n) (Fin 3 × degreeOnePairDistinct n),
        degreeOneHWeight A (degreeOneHCarrierMap x)) =
        ∑ c ∈ (Finset.univ.image φ : Finset (PairConfig 1 n)), degreeOneHWeight A c := by
      simpa [φ] using himage.symm
    _ = ∑ c ∈ pairConfigNoSingleton 1 n, degreeOneHWeight A c := by
      rw [degreeOneHCarrierMap_image_eq]

lemma degreeOnePairDistinct_sq_sum_le {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ z : degreeOnePairDistinct n,
      A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) ≤
      (∑ q : Fin n × Fin n, A q.1 q.2 ^ 2) ^ 2 := by
  let Q := Fin n × Fin n
  let f : Q × Q → ℝ := fun z =>
    A z.1.1 z.1.2 ^ 2 * A z.2.1 z.2.2 ^ 2
  let s : Finset (Q × Q) :=
    (Finset.univ : Finset (Q × Q)).filter
      (fun z => pairCoordinate z.1.1 z.1.2 ≠ pairCoordinate z.2.1 z.2.2)
  have hs : ∀ z : Q × Q, z ∈ s ↔
      pairCoordinate z.1.1 z.1.2 ≠ pairCoordinate z.2.1 z.2.2 := by
    intro z
    simp [s]
  have hsub :
      (∑ z : degreeOnePairDistinct n,
        A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) =
        ∑ z ∈ s, f z := by
    rw [Finset.sum_subtype s hs f]
    rfl
  have hnonneg : ∀ z : Q × Q, 0 ≤ f z := by
    intro z
    dsimp [f]
    positivity
  have hle : (∑ z ∈ s, f z) ≤ ∑ z : Q × Q, f z := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro z hz; simp) (by
      intro z hz hnot
      exact hnonneg z)
  rw [hsub]
  calc
    (∑ z ∈ s, f z) ≤ ∑ z : Q × Q, f z := hle
    _ = ∑ x : Q, A x.1 x.2 ^ 2 * ∑ y : Q, A y.1 y.2 ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
    _ = (∑ x : Q, A x.1 x.2 ^ 2) * ∑ y : Q, A y.1 y.2 ^ 2 := by
      rw [Finset.sum_mul]
    _ = (∑ q : Fin n × Fin n, A q.1 q.2 ^ 2) ^ 2 := by ring

end DegreeOneHCarrier
end Slice.SymmetricGroup

namespace Slice.SymmetricGroup
namespace DegreeOneEndpointCarrier

lemma qIndex_sum_le_degreeOnePairDistinct {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ x : qIndex n, qIndexWeight A x) ≤
      ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
        A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
  classical
  let φ := @qIndexMap n
  let f : DegreeOneHCarrier.degreeOnePairDistinct n → ℝ := fun z =>
    A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2
  have hφ : Function.Injective φ := qIndexMap_injective
  have himage :
      (∑ z ∈ (Finset.univ.image φ : Finset (DegreeOneHCarrier.degreeOnePairDistinct n)),
        f z) = ∑ x : qIndex n, qIndexWeight A x := by
    rw [Finset.sum_image hφ.injOn]
    rfl
  have hsub :
      (Finset.univ.image φ : Finset (DegreeOneHCarrier.degreeOnePairDistinct n)) ⊆
        Finset.univ := by
    intro z hz
    simp
  have hnonneg : ∀ z : DegreeOneHCarrier.degreeOnePairDistinct n, 0 ≤ f z := by
    intro z
    dsimp [f]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    (∑ x : qIndex n, qIndexWeight A x) =
        ∑ z ∈ (Finset.univ.image φ : Finset (DegreeOneHCarrier.degreeOnePairDistinct n)), f z :=
      himage.symm
    _ ≤ ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n, f z := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro z hz hnot
        exact hnonneg z)
    _ = ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
        A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
      rfl

end DegreeOneEndpointCarrier
end Slice.SymmetricGroup

namespace Slice.SymmetricGroup
namespace DegreeOneEndpoint

lemma columnSquare_le_fourthMass {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n) :
    (∑ i : Fin n, A i x ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, A i x ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Fin n))) (f := fun i : Fin n => A i x ^ 2)
  calc
    (∑ i : Fin n, A i x ^ 2) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, (A i x ^ 2) ^ 2 := by
      simpa using h
    _ = (n : ℝ) * ∑ i : Fin n, A i x ^ 4 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

lemma mixed_target_abs_le_degreeOneHCarrier {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i : Fin n, ∑ x : Fin n, A i x = 0)
    (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    |∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ x : Fin n, A i x ^ 2 *
            ∑ y ∈ (univ.erase x), A j y *
              ∑ z ∈ (univ.erase x).erase y, A k z| ≤
      (1 + 2 * (n : ℝ)) * (∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) +
        ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
  let R : ℝ := ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4
  let Dcol : ℝ := ∑ i : Fin n, ∑ k ∈ (univ.erase i),
    ∑ x : Fin n, A i x ^ 2 * A k x ^ 2
  let Qdiag : ℝ := ∑ i : Fin n, ∑ x : Fin n,
    A i x ^ 2 * ∑ y ∈ (univ.erase x), A i y ^ 2
  let Q : ℝ := ∑ i : Fin n, ∑ k ∈ (univ.erase i),
    ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A k y ^ 2
  let QH : ℝ := ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
    A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2
  let M : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j,
      ∑ x : Fin n, A i x ^ 2 *
        ∑ y ∈ (univ.erase x), A j y *
          ∑ z ∈ (univ.erase x).erase y, A k z
  change |M| ≤ (1 + 2 * (n : ℝ)) * R + QH
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hD0 : 0 ≤ Dcol := by
    dsimp [Dcol]
    positivity
  have hQdiag0 : 0 ≤ Qdiag := by
    dsimp [Qdiag]
    positivity
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have hDsubset : Dcol ≤
      ∑ i : Fin n, ∑ k : Fin n, ∑ x : Fin n,
        A i x ^ 2 * A k x ^ 2 := by
    dsimp [Dcol]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by
      intro k hk hnot
      positivity)
  have hfactor : ∀ x : Fin n,
      (∑ i : Fin n, ∑ k : Fin n, A i x ^ 2 * A k x ^ 2) =
        (∑ i : Fin n, A i x ^ 2) ^ 2 := by
    intro x
    calc
      (∑ i : Fin n, ∑ k : Fin n, A i x ^ 2 * A k x ^ 2) =
          ∑ i : Fin n, A i x ^ 2 * ∑ k : Fin n, A k x ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.mul_sum (univ : Finset (Fin n))
          (fun k : Fin n => A k x ^ 2) (A i x ^ 2)).symm
      _ = (∑ i : Fin n, A i x ^ 2) * ∑ k : Fin n, A k x ^ 2 := by
        rw [Finset.sum_mul]
      _ = (∑ i : Fin n, A i x ^ 2) ^ 2 := by ring
  have hDfull :
      (∑ i : Fin n, ∑ k : Fin n, ∑ x : Fin n,
        A i x ^ 2 * A k x ^ 2) ≤ (n : ℝ) * R := by
    calc
      (∑ i : Fin n, ∑ k : Fin n, ∑ x : Fin n,
          A i x ^ 2 * A k x ^ 2) =
          ∑ i : Fin n, ∑ x : Fin n, ∑ k : Fin n,
            A i x ^ 2 * A k x ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ x : Fin n, ∑ i : Fin n, ∑ k : Fin n,
            A i x ^ 2 * A k x ^ 2 := by
        exact Finset.sum_comm
      _ = ∑ x : Fin n, (∑ i : Fin n, A i x ^ 2) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hfactor x
      _ ≤ ∑ x : Fin n, (n : ℝ) * ∑ i : Fin n, A i x ^ 4 := by
        apply Finset.sum_le_sum
        intro x hx
        exact columnSquare_le_fourthMass A x
      _ = (n : ℝ) * R := by
        dsimp [R]
        rw [← Finset.mul_sum]
        rw [Finset.sum_comm]
  have hD : Dcol ≤ (n : ℝ) * R := le_trans hDsubset hDfull
  have hQdiagSubset : Qdiag ≤
      ∑ i : Fin n, ∑ x : Fin n,
        A i x ^ 2 * ∑ y : Fin n, A i y ^ 2 := by
    dsimp [Qdiag]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by
        intro y hy hnot
        positivity)
    · positivity
  have hQdiagEq :
      (∑ i : Fin n, ∑ x : Fin n,
        A i x ^ 2 * ∑ y : Fin n, A i y ^ 2) =
      ∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (∑ x : Fin n, A i x ^ 2 * ∑ y : Fin n, A i y ^ 2) =
          (∑ x : Fin n, A i x ^ 2) * ∑ y : Fin n, A i y ^ 2 := by
        rw [Finset.sum_mul]
      _ = (∑ x : Fin n, A i x ^ 2) ^ 2 := by ring
  have hQdiagFull :
      (∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2) ≤ (n : ℝ) * R := by
    calc
      (∑ i : Fin n, (∑ x : Fin n, A i x ^ 2) ^ 2) ≤
          ∑ i : Fin n, (n : ℝ) * ∑ x : Fin n, A i x ^ 4 := by
        apply Finset.sum_le_sum
        intro i hi
        exact rowSquare_le_fourthMass A i
      _ = (n : ℝ) * R := by
        dsimp [R]
        rw [← Finset.mul_sum]
  have hQdiag : Qdiag ≤ (n : ℝ) * R :=
    le_trans hQdiagSubset (hQdiagEq ▸ hQdiagFull)
  have hQle : Q ≤ QH := by
    dsimp [Q, QH]
    calc
      (∑ i : Fin n, ∑ k ∈ (univ.erase i),
          ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A k y ^ 2) =
          ∑ x : DegreeOneEndpointCarrier.qIndex n, DegreeOneEndpointCarrier.qIndexWeight A x :=
        (DegreeOneEndpointCarrier.qIndex_sum_eq A).symm
      _ ≤ ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 :=
        DegreeOneEndpointCarrier.qIndex_sum_le_degreeOnePairDistinct A
  have hcancel := sum_mixed_target_cancel A hrow hcol
  have hMcancel : M = R - Dcol - Qdiag + Q := by
    dsimp [M, R, Dcol, Qdiag, Q]
    exact hcancel
  rw [hMcancel]
  have hsub1 : |R - Dcol - Qdiag| ≤ |R - Dcol| + |Qdiag| := by
    have h := abs_sub_le (R - Dcol) 0 Qdiag
    simpa [sub_zero, zero_sub, abs_neg] using h
  have hsub2 : |R - Dcol| ≤ |R| + |Dcol| := by
    have h := abs_sub_le R 0 Dcol
    simpa [sub_zero, zero_sub, abs_neg] using h
  have habs : |R - Dcol - Qdiag + Q| ≤ R + Dcol + Qdiag + Q := by
    calc
      |R - Dcol - Qdiag + Q| ≤ |R - Dcol - Qdiag| + |Q| :=
        abs_add_le (R - Dcol - Qdiag) Q
      _ ≤ (|R - Dcol| + |Qdiag|) + |Q| := by
        have h := add_le_add_right hsub1 (|Q|)
        linarith
      _ ≤ ((|R| + |Dcol|) + |Qdiag|) + |Q| := by
        have h := add_le_add_right hsub2 (|Qdiag| + |Q|)
        linarith
      _ = R + Dcol + Qdiag + Q := by
        rw [abs_of_nonneg hR0, abs_of_nonneg hD0, abs_of_nonneg hQdiag0,
          abs_of_nonneg hQ0]
  calc
    |R - Dcol - Qdiag + Q| ≤ R + Dcol + Qdiag + Q := habs
    _ ≤ R + (n : ℝ) * R + (n : ℝ) * R + QH := by
      linarith
    _ = (1 + 2 * (n : ℝ)) * R + QH := by ring

end DegreeOneEndpoint

namespace DegreeOneEndpoint

lemma degreeOne_scalar_bound {t R Q : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) :
    (1 + 32896 * t) *
        ((1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3) * (R * t) +
          (1 + 2 * t) * (3 * Q * t ^ 2)) ≤
      (1 + 1000000 * t) * (R * t + 3 * Q * t ^ 2) := by
  have ht2 : t ^ 2 ≤ t / 3 := by
    have h := mul_le_mul_of_nonneg_left ht3 ht0
    nlinarith
  have ht2' : t ^ 2 ≤ (1 : ℝ) / 9 := by
    nlinarith
  have ht3' : t ^ 3 ≤ t / 9 := by
    have h := mul_le_mul_of_nonneg_left ht2' ht0
    nlinarith
  have hpoly : 1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3 ≤ 1 + 41 * t := by
    nlinarith
  have hB : (1 + 32896 * t) * (1 + 41 * t) ≤ 1 + 1000000 * t := by
    nlinarith [ht2]
  have hB0 : 0 ≤ 1 + 32896 * t := by positivity
  have hcoefR :
      (1 + 32896 * t) * (1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3) ≤
        1 + 1000000 * t := by
    exact le_trans (mul_le_mul_of_nonneg_left hpoly hB0) hB
  have hcoefQ : (1 + 32896 * t) * (1 + 2 * t) ≤ 1 + 1000000 * t := by
    have hsmall : 1 + 2 * t ≤ 1 + 41 * t := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hsmall hB0) hB
  calc
    (1 + 32896 * t) *
        ((1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3) * (R * t) +
          (1 + 2 * t) * (3 * Q * t ^ 2)) =
        ((1 + 32896 * t) *
            (1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3)) * (R * t) +
          ((1 + 32896 * t) * (1 + 2 * t)) * (3 * Q * t ^ 2) := by ring
    _ ≤ (1 + 1000000 * t) * (R * t) +
          (1 + 1000000 * t) * (3 * Q * t ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hcoefR (mul_nonneg hR ht0))
        (mul_le_mul_of_nonneg_right hcoefQ (by positivity))
    _ = (1 + 1000000 * t) * (R * t + 3 * Q * t ^ 2) := by ring

end DegreeOneEndpoint
end Slice.SymmetricGroup

namespace Slice.SymmetricGroup
namespace DegreeOneEndpoint

set_option maxHeartbeats 1000000 in
/-- The degree-one fourth-moment bound for a matrix `A` with zero row and column sums:
`E_π[(∑ᵢ A i (π i))⁴] ≤ (1 + 10⁶/n) · ∑_{c ∈ H} w_A(c)`, where `H` is the set of coordinate
configurations with no singleton and `w_A` is `degreeOneHWeight`. -/
lemma degreeOne_permFourthMoment_le_H {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i : Fin n, ∑ x : Fin n, A i x = 0)
    (hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0) :
    (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (1 + 1000000 / (n : ℝ)) *
        ∑ c ∈ pairConfigNoSingleton 1 n,
          DegreeOneHCarrier.degreeOneHWeight A c := by
  let R : ℝ := ∑ i : Fin n, ∑ x : Fin n, A i x ^ 4
  let QH : ℝ := ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
    A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2
  let t : ℝ := (n : ℝ)⁻¹
  let B : ℝ := 1 + 32896 * t
  let C : ℝ := 9 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 36
  let MB : ℝ := (1 + 2 * (n : ℝ)) * R + QH
  let D : ℝ := ∑ i : Fin n, ∑ j ∈ (univ.erase i),
    ∑ k ∈ (univ.erase i).erase j,
      ∑ l ∈ ((univ.erase i).erase j).erase k,
        ((∑ x : Fin n, A i x * A j x) *
            (∑ y : Fin n, A k y * A l y) +
          (∑ x : Fin n, A i x * A k x) *
            (∑ y : Fin n, A j y * A l y) +
          (∑ x : Fin n, A i x * A l x) *
            (∑ y : Fin n, A j y * A k y) -
          6 * ∑ x : Fin n, A i x * A j x * A k x * A l x)
  let S : ℝ := ∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4
  let G : ℝ := ∑ c ∈ pairConfigNoSingleton 1 n,
    DegreeOneHCarrier.degreeOneHWeight A c
  change S / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
    (1 + 1000000 / (n : ℝ)) * G
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hn
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht3 : t ≤ 1 / 3 := by
    dsimp [t]
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hn3'
    simpa [one_div] using h
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hQH0 : 0 ≤ QH := by
    dsimp [QH]
    positivity
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hMB0 : 0 ≤ MB := by
    dsimp [MB]
    positivity
  have hfacpos : 0 < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (Nat.factorial n : ℝ) := by
    simp [Fintype.card_perm]
  have hratio1 :
      (Nat.factorial (n - 1) : ℝ) / (Nat.factorial n : ℝ) ≤ B * t := by
    have h := factorialRatio_le_one_add_div 1 n 1 hn3 (by omega)
    norm_num at h
    simpa [B, t, div_eq_mul_inv, inv_pow] using h
  have hratio2 :
      (Nat.factorial (n - 2) : ℝ) / (Nat.factorial n : ℝ) ≤ B * t ^ 2 := by
    have h := factorialRatio_le_one_add_div 1 n 2 hn3 (by omega)
    norm_num at h
    simpa [B, t, div_eq_mul_inv, inv_pow] using h
  have hratio3 :
      (Nat.factorial (n - 3) : ℝ) / (Nat.factorial n : ℝ) ≤ B * t ^ 3 := by
    have h := factorialRatio_le_one_add_div 1 n 3 hn3 (by omega)
    norm_num at h
    simpa [B, t, div_eq_mul_inv, inv_pow] using h
  have hratio4 :
      (Nat.factorial (n - 4) : ℝ) / (Nat.factorial n : ℝ) ≤ B * t ^ 4 := by
    have h := factorialRatio_le_one_add_div 1 n 4 hn3 (by omega)
    norm_num at h
    simpa [B, t, div_eq_mul_inv, inv_pow] using h
  have hsource_decomp :
      S = (Nat.factorial (n - 1) : ℝ) * R +
        4 * (Nat.factorial (n - 2) : ℝ) * R +
        3 * (Nat.factorial (n - 2) : ℝ) *
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
        6 * (Nat.factorial (n - 3) : ℝ) *
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ k ∈ (univ.erase i).erase j,
              ∑ x : Fin n, A i x ^ 2 *
                ∑ y ∈ (univ.erase x), A j y *
                  ∑ z ∈ (univ.erase x).erase y, A k z) +
        (Nat.factorial (n - 4) : ℝ) * D := by
    dsimp [S, R, D]
    simpa using degreeOne_source_decomposition A hrow hcol
  have hQ0 : 0 ≤
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) := by
    positivity
  have hM :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ k ∈ (univ.erase i).erase j,
          ∑ x : Fin n, A i x ^ 2 *
            ∑ y ∈ (univ.erase x), A j y *
              ∑ z ∈ (univ.erase x).erase y, A k z) ≤ MB := by
    have h := DegreeOneEndpoint.mixed_target_abs_le_degreeOneHCarrier A hrow hcol
    dsimp [MB, R, QH] at h ⊢
    exact le_trans (le_abs_self _) h
  have hD : D ≤ C * R := by
    have h := distinctPairings_abs_le_fourthMass A hcol
    dsimp [D, C, R] at h ⊢
    exact le_trans (le_abs_self _) h
  have hsource : S ≤
      (Nat.factorial (n - 1) : ℝ) * R +
        4 * (Nat.factorial (n - 2) : ℝ) * R +
        3 * (Nat.factorial (n - 2) : ℝ) *
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
        6 * (Nat.factorial (n - 3) : ℝ) * MB +
        (Nat.factorial (n - 4) : ℝ) * (C * R) := by
    rw [hsource_decomp]
    have hMmul := mul_le_mul_of_nonneg_left hM
      (by positivity : 0 ≤ 6 * (Nat.factorial (n - 3) : ℝ))
    have hDmul := mul_le_mul_of_nonneg_left hD
      (by positivity : 0 ≤ (Nat.factorial (n - 4) : ℝ))
    linarith
  have hnorm : S / (Nat.factorial n : ℝ) ≤
      (B * t) * R + 4 * (B * t ^ 2) * R +
        3 * (B * t ^ 2) *
          (∑ i : Fin n, ∑ j ∈ (univ.erase i),
            ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
        6 * (B * t ^ 3) * MB + (B * t ^ 4) * (C * R) := by
    have hdiv := div_le_div_of_nonneg_right hsource (le_of_lt hfacpos)
    calc
      S / (Nat.factorial n : ℝ) ≤
          ((Nat.factorial (n - 1) : ℝ) * R +
            4 * (Nat.factorial (n - 2) : ℝ) * R +
            3 * (Nat.factorial (n - 2) : ℝ) *
              (∑ i : Fin n, ∑ j ∈ (univ.erase i),
                ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
            6 * (Nat.factorial (n - 3) : ℝ) * MB +
            (Nat.factorial (n - 4) : ℝ) * (C * R)) /
              (Nat.factorial n : ℝ) := hdiv
      _ = ((Nat.factorial (n - 1) : ℝ) / (Nat.factorial n : ℝ)) * R +
          4 * ((Nat.factorial (n - 2) : ℝ) / (Nat.factorial n : ℝ)) * R +
          3 * ((Nat.factorial (n - 2) : ℝ) / (Nat.factorial n : ℝ)) *
            (∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
          6 * ((Nat.factorial (n - 3) : ℝ) / (Nat.factorial n : ℝ)) * MB +
          ((Nat.factorial (n - 4) : ℝ) / (Nat.factorial n : ℝ)) * (C * R) := by
        field_simp [ne_of_gt hfacpos]
      _ ≤ (B * t) * R + 4 * (B * t ^ 2) * R +
          3 * (B * t ^ 2) *
            (∑ i : Fin n, ∑ j ∈ (univ.erase i),
              ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
          6 * (B * t ^ 3) * MB + (B * t ^ 4) * (C * R) := by
        have h1 := mul_le_mul_of_nonneg_right hratio1 hR0
        have h2 := mul_le_mul_of_nonneg_right hratio2 hR0
        have h2q := mul_le_mul_of_nonneg_right hratio2 hQ0
        have h3 := mul_le_mul_of_nonneg_right hratio3 hMB0
        have h4 := mul_le_mul_of_nonneg_right hratio4 (mul_nonneg hC0 hR0)
        have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
        have h2q' := mul_le_mul_of_nonneg_left h2q (by norm_num : (0 : ℝ) ≤ 3)
        have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 6)
        linarith
  have hQupper :
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
        ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) ≤ QH := by
    calc
      (∑ i : Fin n, ∑ j ∈ (univ.erase i),
          ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) =
          ∑ x : DegreeOneEndpointCarrier.qIndex n, DegreeOneEndpointCarrier.qIndexWeight A x :=
        (DegreeOneEndpointCarrier.qIndex_sum_eq A).symm
      _ ≤ ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 :=
        DegreeOneEndpointCarrier.qIndex_sum_le_degreeOnePairDistinct A
      _ = QH := by rfl
  have hscalar :
      S / (Nat.factorial n : ℝ) ≤
        (1 + 1000000 * t) * (R * t + 3 * QH * t ^ 2) := by
    have hnorm' := hnorm
    dsimp [MB] at hnorm'
    have hnormQ :
        S / (Nat.factorial n : ℝ) ≤
          (B * t) * R + 4 * (B * t ^ 2) * R +
            3 * (B * t ^ 2) * QH +
            6 * (B * t ^ 3) * ((1 + 2 * (n : ℝ)) * R + QH) +
            (B * t ^ 4) * (C * R) := by
      calc
        S / (Nat.factorial n : ℝ) ≤
            (B * t) * R + 4 * (B * t ^ 2) * R +
              3 * (B * t ^ 2) *
                (∑ i : Fin n, ∑ j ∈ (univ.erase i),
                  ∑ x : Fin n, A i x ^ 2 * ∑ y ∈ (univ.erase x), A j y ^ 2) +
              6 * (B * t ^ 3) * ((1 + 2 * (n : ℝ)) * R + QH) +
              (B * t ^ 4) * (C * R) := hnorm'
        _ ≤ (B * t) * R + 4 * (B * t ^ 2) * R +
              3 * (B * t ^ 2) * QH +
              6 * (B * t ^ 3) * ((1 + 2 * (n : ℝ)) * R + QH) +
              (B * t ^ 4) * (C * R) := by
          have hqterm := mul_le_mul_of_nonneg_left hQupper
            (by positivity : 0 ≤ 3 * (B * t ^ 2))
          linarith
    have h := DegreeOneEndpoint.degreeOne_scalar_bound
      (t := t) (R := R) (Q := QH) ht0 ht3 hR0 hQH0
    -- The exact source coefficients collect to the two scalar coefficients.
    calc
      S / (Nat.factorial n : ℝ) ≤
          (B * t) * R + 4 * (B * t ^ 2) * R +
            3 * (B * t ^ 2) * QH +
            6 * (B * t ^ 3) * ((1 + 2 * (n : ℝ)) * R + QH) +
            (B * t ^ 4) * (C * R) := hnormQ
      _ = (1 + 32896 * t) *
          ((1 + 25 * t + 36 * t ^ 2 + 36 * t ^ 3) * (R * t) +
            (1 + 2 * t) * (3 * QH * t ^ 2)) := by
        dsimp [B, t]
        field_simp [ne_of_gt hn0]
        ring
      _ ≤ (1 + 1000000 * t) *
          (R * t + 3 * QH * t ^ 2) := h
  have hcarrier_eq :
      (∑ x : Sum (Fin n × Fin n) (Fin 3 × DegreeOneHCarrier.degreeOnePairDistinct n),
          DegreeOneHCarrier.degreeOneHWeight
            A (DegreeOneHCarrier.degreeOneHCarrierMap x)) =
        R * t + 3 * QH * t ^ 2 := by
    rw [DegreeOneHCarrier.degreeOneHCarrier_sum_formula]
    dsimp [R, QH, t]
    have habs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      calc
        |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    have hfirst :
        (∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4) =
          (∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) * (n : ℝ)⁻¹ := by
      calc
        (∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * |A q.1 q.2| ^ 4) =
            ∑ q : Fin n × Fin n, (n : ℝ)⁻¹ * A q.1 q.2 ^ 4 := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [habs]
        _ = (n : ℝ)⁻¹ * ∑ q : Fin n × Fin n, A q.1 q.2 ^ 4 := by
          rw [Finset.mul_sum]
        _ = (∑ i : Fin n, ∑ x : Fin n, A i x ^ 4) * (n : ℝ)⁻¹ := by
          rw [Fintype.sum_prod_type]
          ring
    have hsecond :
        (∑ t0 : Fin 3, ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          ((n : ℝ)⁻¹)^2 * |A z.1.1.1 z.1.1.2| ^ 2 *
            |A z.1.2.1 z.1.2.2| ^ 2) =
          3 * (∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) *
            (n : ℝ)⁻¹ ^ 2 := by
      simp only [sq_abs]
      rw [show (∑ t0 : Fin 3, ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
          ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
            A z.1.2.1 z.1.2.2 ^ 2) =
          3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
              A z.1.2.1 z.1.2.2 ^ 2 by
            simp]
      calc
        3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
            ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
              A z.1.2.1 z.1.2.2 ^ 2 =
        3 * ((n : ℝ)⁻¹)^2 *
              ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
          calc
            3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                ((n : ℝ)⁻¹)^2 * A z.1.1.1 z.1.1.2 ^ 2 *
                  A z.1.2.1 z.1.2.2 ^ 2 =
                3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                  ((n : ℝ)⁻¹)^2 *
                    (A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) := by
              apply congrArg (fun u => 3 * u)
              apply Finset.sum_congr rfl
              intro z hz
              ring
            _ = 3 * ((n : ℝ)⁻¹)^2 *
                ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                  A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by
              calc
                3 * ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                    ((n : ℝ)⁻¹)^2 *
                      (A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) =
                    3 * (((n : ℝ)⁻¹)^2 *
                      ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                        A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) := by
                  congr 1
                  exact (Finset.mul_sum (univ : Finset (DegreeOneHCarrier.degreeOnePairDistinct n))
                    (fun z : DegreeOneHCarrier.degreeOnePairDistinct n =>
                      A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2)
                    (((n : ℝ)⁻¹)^2)).symm
                _ = 3 * ((n : ℝ)⁻¹)^2 *
                    ∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
                      A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2 := by ring
        _ = 3 * (∑ z : DegreeOneHCarrier.degreeOnePairDistinct n,
              A z.1.1.1 z.1.1.2 ^ 2 * A z.1.2.1 z.1.2.2 ^ 2) *
              (n : ℝ)⁻¹ ^ 2 := by ring
    rw [hfirst, hsecond]
  have hG : R * t + 3 * QH * t ^ 2 ≤ G := by
    calc
      R * t + 3 * QH * t ^ 2 =
          ∑ x : Sum (Fin n × Fin n) (Fin 3 × DegreeOneHCarrier.degreeOnePairDistinct n),
            DegreeOneHCarrier.degreeOneHWeight
              A (DegreeOneHCarrier.degreeOneHCarrierMap x) :=
        hcarrier_eq.symm
      _ ≤ G := by
        dsimp [G]
        exact DegreeOneHCarrier.degreeOneHCarrier_sum_le A
  have hfinalfactor : 0 ≤ 1 + 1000000 * t := by positivity
  calc
    S / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        S / (Nat.factorial n : ℝ) := by rw [hcard]
    _ ≤ (1 + 1000000 * t) * (R * t + 3 * QH * t ^ 2) := hscalar
    _ ≤ (1 + 1000000 * t) * G :=
      mul_le_mul_of_nonneg_left hG hfinalfactor
    _ = (1 + 1000000 / (n : ℝ)) * G := by
      dsimp [t]
      rfl

end DegreeOneEndpoint

/-- The upper half of Claim 6.10 at degree one, for a normalized coefficient array `a`, with the
explicit constant `K = 10⁶`. -/
lemma degreeOne_coefficient_permFourthMoment_le_pairConfigNoSingleton_sum
    {n : ℕ} (hn : 3 ≤ n) (a : CoefficientArray 1 n)
    (ha : IsNormalizedArray 1 a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (1 + 1000000 / (n : ℝ)) *
        ∑ c ∈ pairConfigNoSingleton 1 n,
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ *
            ∏ r : Fin 4, |a (c r).1 (c r).2| := by
  let A : Fin n → Fin n → ℝ :=
    fun i j => a (orderedTupleSingleton i) (orderedTupleSingleton j)
  have haRep : IsNormalizedRepresentation a := ha
  have hrow : ∀ i : Fin n, ∑ x : Fin n, A i x = 0 := by
    intro i
    dsimp [A]
    exact target_sum_zero_degreeOne a haRep i
  have hcol : ∀ x : Fin n, ∑ i : Fin n, A i x = 0 := by
    intro x
    dsimp [A]
    exact source_sum_zero_degreeOne a haRep x
  have hmat := DegreeOneEndpoint.degreeOne_permFourthMoment_le_H hn A hrow hcol
  calc
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        (∑ π : Equiv.Perm (Fin n), (∑ i : Fin n, A i (π i)) ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro π hπ
      rw [coefficientRepresentation_degreeOne]
    _ ≤ (1 + 1000000 / (n : ℝ)) *
        ∑ c ∈ pairConfigNoSingleton 1 n,
          DegreeOneHCarrier.degreeOneHWeight A c := hmat
    _ = (1 + 1000000 / (n : ℝ)) *
        ∑ c ∈ pairConfigNoSingleton 1 n,
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ *
            ∏ r : Fin 4, |a (c r).1 (c r).2| := by
      apply congrArg (fun x : ℝ => (1 + 1000000 / (n : ℝ)) * x)
      apply Finset.sum_congr rfl
      intro c hc
      have hsingleton (S : OrderedTuple 1 n) :
          orderedTupleSingleton (S.1 0) = S := by
        exact degreeOneSingletonEquiv.apply_symm_apply S
      unfold DegreeOneHCarrier.degreeOneHWeight
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      dsimp [A]
      rw [hsingleton, hsingleton]

end Slice.SymmetricGroup
