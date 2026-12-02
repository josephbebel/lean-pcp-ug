import Mathlib

/-!
# Counting probability for the AKS sparsification

Elementary probability over a finite uniform sample space `Ω`, by counting:
`probU P = #{ω | P ω} / |Ω|`.  These are the probabilistic facts used by the sparsification step
of the post-processing theorem of [AKS11] (Austrin–Khot–Safra, Section 4):

* `probU_pi`: independent coordinates — on `ι → B`, `Pr[∀ i, P i (F i)] = ∏ Pr[P i]`;
* `probU_union_le`: union bound over a finset of events;
* `probU_count_ge_le`: the binomial tail `Pr[#{t | P (F t)} ≥ D] ≤ C(m, D) Pr[P]^D` (the
  "Chernoff" bound used for the degree step, in the form `(mp)^D / D!`);
* `probU_lt_count_le`: Markov's inequality for a count of events;
* `card_mod_eq_ge` / `card_mod_eq_le`, `probU_mod_mem_ge` / `probU_mod_mem_le`: reducing a
  uniform `k`-bit number modulo `n` hits a set of `a` residues between `a ⌊2^k / n⌋` and
  `a (⌊2^k / n⌋ + 1)` times.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Sparsify

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- `Pr_{ω ∈ Ω uniform} [P ω]`.  Stated with `Nat.card` so that no decidability instance is
baked in; `probU_eq` converts to a `Finset.filter` count with whatever instance is at hand. -/
def probU (P : Ω → Prop) : ℝ :=
  (Nat.card {ω // P ω} : ℝ) / (Fintype.card Ω : ℝ)

theorem probU_eq (P : Ω → Prop) [DecidablePred P] :
    probU P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold probU
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem probU_nonneg (P : Ω → Prop) : 0 ≤ probU P := by
  unfold probU; positivity

theorem probU_le_one (P : Ω → Prop) : probU P ≤ 1 := by
  classical
  rw [probU_eq]
  rcases (Nat.eq_zero_or_pos (Fintype.card Ω)) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (le_of_eq card_univ)

theorem probU_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : probU P ≤ probU Q := by
  classical
  rw [probU_eq, probU_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ fun ω _ hω => h ω hω)

theorem probU_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : probU P = probU Q :=
  le_antisymm (probU_mono fun ω => (h ω).1) (probU_mono fun ω => (h ω).2)

theorem probU_add_not [Nonempty Ω] (P : Ω → Prop) :
    probU P + probU (fun ω => ¬ P ω) = 1 := by
  classical
  rw [probU_eq, probU_eq, ← add_div, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero)]
  exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset Ω)) P

theorem probU_or_le (P Q : Ω → Prop) : probU (fun ω => P ω ∨ Q ω) ≤ probU P + probU Q := by
  classical
  rw [probU_eq, probU_eq, probU_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [filter_or]
  exact_mod_cast card_union_le _ _

/-- **Union bound**: `Pr[∃ i ∈ I, P i] ≤ Σ_{i ∈ I} Pr[P i]`. -/
theorem probU_union_le {ι : Type*} (I : Finset ι) (P : ι → Ω → Prop) :
    probU (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, probU (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [probU]
  | insert a I ha ih =>
    rw [sum_insert ha]
    calc probU (fun ω => ∃ i ∈ insert a I, P i ω)
        = probU (fun ω => P a ω ∨ ∃ i ∈ I, P i ω) := probU_congr fun ω => by simp
      _ ≤ probU (P a) + probU (fun ω => ∃ i ∈ I, P i ω) := probU_or_le _ _
      _ ≤ _ := by linarith

/-- `probU` is a normalized sum of indicators. -/
theorem probU_eq_sum (P : Ω → Prop) [DecidablePred P] :
    probU P = (∑ ω, if P ω then (1 : ℝ) else 0) / Fintype.card Ω := by
  rw [probU_eq, sum_boole]

/-! ## Independent coordinates -/

/-- **Independence of coordinates**: for a uniform `F : ι → B`,
`Pr[∀ i, P i (F i)] = ∏ i, Pr[P i]`. -/
theorem probU_pi {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] (P : ι → B → Prop) :
    probU (fun F : ι → B => ∀ i, P i (F i)) = ∏ i, probU (P i) := by
  classical
  rw [probU_eq]
  simp_rw [probU_eq]
  have hset : (univ.filter fun F : ι → B => ∀ i, P i (F i))
      = Fintype.piFinset fun i => univ.filter (P i) := by
    ext F; simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [prod_div_distrib]

/-- `Pr[∀ t ∈ T, P (F t)] = Pr[P]^|T|` for i.i.d. coordinates. -/
theorem probU_forall_mem {m : ℕ} {B : Type*} [Fintype B] [Nonempty B] (P : B → Prop)
    (T : Finset (Fin m)) :
    probU (fun F : Fin m → B => ∀ t ∈ T, P (F t)) = probU P ^ T.card := by
  classical
  have h := probU_pi (ι := Fin m) (B := B) (fun t b => t ∈ T → P b)
  rw [show (fun F : Fin m → B => ∀ t, t ∈ T → P (F t)) = (fun F => ∀ t ∈ T, P (F t)) from rfl]
    at h
  rw [h]
  have h1 : ∀ t, probU (fun b : B => t ∈ T → P b) = if t ∈ T then probU P else 1 := by
    intro t
    split_ifs with ht
    · exact probU_congr fun b => by simp [ht]
    · rw [probU_eq, filter_true_of_mem (fun b _ => fun h => absurd h ht), card_univ]
      exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  simp_rw [h1]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- `Pr[∀ t, P (F t)] = Pr[P]^m`. -/
theorem probU_forall {m : ℕ} {B : Type*} [Fintype B] [Nonempty B] (P : B → Prop) :
    probU (fun F : Fin m → B => ∀ t, P (F t)) = probU P ^ m := by
  have := probU_forall_mem (m := m) P univ
  rw [card_univ, Fintype.card_fin] at this
  rw [← this]
  exact probU_congr fun F => by simp

/-- **Binomial tail.**  `Pr[#{t | P (F t)} ≥ D] ≤ C(m, D) Pr[P]^D`. -/
theorem probU_count_ge_le {m : ℕ} {B : Type*} [Fintype B] [Nonempty B] (P : B → Prop)
    [DecidablePred P] (D : ℕ) :
    probU (fun F : Fin m → B => D ≤ (univ.filter fun t => P (F t)).card)
      ≤ (m.choose D : ℝ) * probU P ^ D := by
  classical
  calc probU (fun F : Fin m → B => D ≤ (univ.filter fun t => P (F t)).card)
      ≤ probU (fun F : Fin m → B =>
          ∃ T ∈ (univ : Finset (Fin m)).powersetCard D, ∀ t ∈ T, P (F t)) := by
        apply probU_mono
        intro F hF
        obtain ⟨T, hT, hcard⟩ := le_card_iff_exists_subset_card.mp hF
        refine ⟨T, mem_powersetCard.2 ⟨subset_univ _, hcard⟩, fun t ht => ?_⟩
        have := hT ht
        simpa using this
    _ ≤ ∑ T ∈ (univ : Finset (Fin m)).powersetCard D, probU (fun F : Fin m → B =>
          ∀ t ∈ T, P (F t)) := probU_union_le _ _
    _ = ∑ T ∈ (univ : Finset (Fin m)).powersetCard D, probU P ^ D := by
        refine sum_congr rfl fun T hT => ?_
        rw [probU_forall_mem, (mem_powersetCard.1 hT).2]
    _ = (m.choose D : ℝ) * probU P ^ D := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The binomial tail in the form `(m p)^D / D!`. -/
theorem probU_count_ge_le' {m : ℕ} {B : Type*} [Fintype B] [Nonempty B] (P : B → Prop)
    [DecidablePred P] (D : ℕ) :
    probU (fun F : Fin m → B => D ≤ (univ.filter fun t => P (F t)).card)
      ≤ ((m : ℝ) * probU P) ^ D / (D.factorial : ℝ) := by
  refine (probU_count_ge_le P D).trans ?_
  rw [mul_pow, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (probU_nonneg _) _)
  exact Nat.choose_le_pow_div D m

/-! ## Markov for counts -/

/-- **Expected count.**  `Σ_ω #{u ∈ U | Q u ω} = |Ω| Σ_u Pr[Q u]`. -/
theorem sum_card_filter {ι : Type*} (U : Finset ι) (Q : ι → Ω → Prop) [∀ u, DecidablePred (Q u)] :
    (∑ ω, ((U.filter fun u => Q u ω).card : ℝ)) = (Fintype.card Ω : ℝ) * ∑ u ∈ U, probU (Q u) := by
  classical
  have : ∀ ω, ((U.filter fun u => Q u ω).card : ℝ) = ∑ u ∈ U, if Q u ω then (1 : ℝ) else 0 := by
    intro ω; rw [sum_boole]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · have : IsEmpty Ω := Fintype.card_eq_zero_iff.1 h
    simp
  · rw [probU_eq_sum, mul_div_cancel₀]
    exact_mod_cast h.ne'

/-- **Markov's inequality** for a count of events: `Pr[#{u ∈ U | Q u} > a] ≤ Σ_u Pr[Q u] / a`. -/
theorem probU_lt_count_le {ι : Type*} (U : Finset ι) (Q : ι → Ω → Prop)
    [∀ u, DecidablePred (Q u)] {a : ℝ} (ha : 0 < a) :
    probU (fun ω => a < ((U.filter fun u => Q u ω).card : ℝ)) ≤ (∑ u ∈ U, probU (Q u)) / a := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · have h0 : ∀ P : Ω → Prop, probU P = 0 := fun P => by unfold probU; rw [h]; simp
    simp [h0]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast h
  rw [le_div_iff₀ ha]
  have hsum := sum_card_filter U Q
  have key : a * ((univ.filter fun ω => a < ((U.filter fun u => Q u ω).card : ℝ)).card : ℝ)
      ≤ ∑ ω, ((U.filter fun u => Q u ω).card : ℝ) := by
    rw [← sum_filter_add_sum_filter_not univ (fun ω => a < ((U.filter fun u => Q u ω).card : ℝ))]
    have h1 : a * ((univ.filter fun ω => a < ((U.filter fun u => Q u ω).card : ℝ)).card : ℝ)
        ≤ ∑ ω ∈ univ.filter (fun ω => a < ((U.filter fun u => Q u ω).card : ℝ)),
          ((U.filter fun u => Q u ω).card : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun ω hω => (mem_filter.1 hω).2.le
    have h2 : 0 ≤ ∑ ω ∈ univ.filter (fun ω => ¬ a < ((U.filter fun u => Q u ω).card : ℝ)),
        ((U.filter fun u => Q u ω).card : ℝ) := sum_nonneg fun _ _ => by positivity
    linarith
  rw [probU_eq, div_mul_eq_mul_div, div_le_iff₀ hΩ]
  rw [hsum] at key
  linarith

/-! ## Reducing a uniform number modulo `n` -/

/-- Each residue class modulo `n` has at least `⌊N/n⌋` members below `N`. -/
theorem card_mod_eq_ge (N n : ℕ) (r : ℕ) (hr : r < n) :
    N / n ≤ ((range N).filter fun x => x % n = r).card := by
  have hn : 0 < n := by omega
  have himg : ((range (N / n)).image fun q => q * n + r) ⊆ (range N).filter fun x => x % n = r := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hq
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
    · have h1 : (q + 1) * n ≤ N / n * n := Nat.mul_le_mul_right _ hq
      have h2 : N / n * n ≤ N := Nat.div_mul_le_self N n
      nlinarith
    · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  calc N / n = ((range (N / n)).image fun q => q * n + r).card := by
        rw [card_image_of_injective _ (fun a b h => by
          have : a * n = b * n := by simpa using h
          exact Nat.eq_of_mul_eq_mul_right hn this), card_range]
    _ ≤ _ := card_le_card himg

/-- Each residue class modulo `n` has at most `⌊N/n⌋ + 1` members below `N`. -/
theorem card_mod_eq_le (N n : ℕ) (r : ℕ) :
    ((range N).filter fun x => x % n = r).card ≤ N / n + 1 := by
  have hsub : ((range N).filter fun x => x % n = r) ⊆
      (range (N / n + 1)).image fun q => q * n + r := by
    intro x hx
    obtain ⟨hxN, hxr⟩ := mem_filter.1 hx
    rw [mem_range] at hxN
    refine mem_image.2 ⟨x / n, mem_range.2 ?_, ?_⟩
    · have := Nat.div_le_div_right (c := n) hxN.le
      omega
    · rw [← hxr]; exact (Nat.div_add_mod' x n)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (range (N / n + 1)).card := card_image_le
    _ = N / n + 1 := card_range _

/-- A uniform `x ∈ Fin N` reduced modulo `n` lands in a set `A` of residues with probability at
least `|A| ⌊N/n⌋ / N`. -/
theorem probU_mod_mem_ge {N n : ℕ} (A : Finset ℕ) (hA : ∀ r ∈ A, r < n) :
    ((A.card * (N / n) : ℕ) : ℝ) / N ≤ probU (fun x : Fin N => x.val % n ∈ A) := by
  classical
  rw [probU_eq, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (univ.filter fun x : Fin N => x.val % n ∈ A).card
      = ((range N).filter fun x => x % n ∈ A).card := by
    rw [← card_map (Fin.valEmbedding)]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hx, hA⟩; exact ⟨⟨x, hx⟩, hA, rfl⟩
  rw [hcard]
  have hdisj : ((range N).filter fun x => x % n ∈ A)
      = A.biUnion fun r => (range N).filter fun x => x % n = r := by
    ext x; simp [and_comm]
  rw [hdisj, card_biUnion (fun r _ s _ hrs => by
    rw [Function.onFun, disjoint_filter]; intro x _ h1 h2; exact hrs (h1.symm.trans h2))]
  have : A.card * (N / n) ≤ ∑ r ∈ A, ((range N).filter fun x => x % n = r).card := by
    calc A.card * (N / n) = ∑ _r ∈ A, N / n := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun r hr => card_mod_eq_ge N n r (hA r hr)
  exact_mod_cast this

/-- The upper bound matching `probU_mod_mem_ge`: a uniform `x ∈ Fin N` reduced modulo `n` lands
in `A` with probability at most `|A| (⌊N/n⌋ + 1) / N`. -/
theorem probU_mod_mem_le {N n : ℕ} (A : Finset ℕ) :
    probU (fun x : Fin N => x.val % n ∈ A) ≤ ((A.card * (N / n + 1) : ℕ) : ℝ) / N := by
  classical
  rw [probU_eq, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (univ.filter fun x : Fin N => x.val % n ∈ A).card
      = ((range N).filter fun x => x % n ∈ A).card := by
    rw [← card_map (Fin.valEmbedding)]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hx, hA⟩; exact ⟨⟨x, hx⟩, hA, rfl⟩
  rw [hcard]
  have hdisj : ((range N).filter fun x => x % n ∈ A)
      = A.biUnion fun r => (range N).filter fun x => x % n = r := by
    ext x; simp [and_comm]
  rw [hdisj]
  have : ((A.biUnion fun r => (range N).filter fun x => x % n = r)).card ≤ A.card * (N / n + 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ r ∈ A, ((range N).filter fun x => x % n = r).card ≤ ∑ _r ∈ A, (N / n + 1) :=
          sum_le_sum fun r _ => card_mod_eq_le N n r
      _ = A.card * (N / n + 1) := by rw [sum_const, smul_eq_mul]
  exact_mod_cast this

/-- Relative form: with `n ≤ N`, `Pr[x mod n ∈ A] ≥ (|A| / n) (1 - n / N)`. -/
theorem probU_mod_mem_ge' {N n : ℕ} (hn : 0 < n) (hN : 0 < N) (A : Finset ℕ)
    (hA : ∀ r ∈ A, r < n) :
    ((A.card : ℝ) / n) * (1 - n / N) ≤ probU (fun x : Fin N => x.val % n ∈ A) := by
  refine le_trans ?_ (probU_mod_mem_ge A hA)
  have hq : ((N / n : ℕ) : ℝ) ≥ (N : ℝ) / n - 1 := by
    have h := Nat.lt_div_mul_add (a := N) hn
    have h' : (N : ℝ) < (N / n : ℕ) * n + n := by exact_mod_cast h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ge_iff_le, div_sub_one hnR.ne', div_le_iff₀ hnR]
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [le_div_iff₀ hNR]
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc (A.card : ℝ) / n * (1 - n / N) * N = A.card * ((N : ℝ) / n - 1) := by
        field_simp
    _ ≤ A.card * ((N / n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hq hA0

/-- Relative form: `Pr[x mod n ∈ A] ≤ (|A| / n) (1 + n / N)`. -/
theorem probU_mod_mem_le' {N n : ℕ} (hn : 0 < n) (hN : 0 < N) (A : Finset ℕ) :
    probU (fun x : Fin N => x.val % n ∈ A) ≤ ((A.card : ℝ) / n) * (1 + n / N) := by
  refine (probU_mod_mem_le A).trans ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  push_cast
  rw [div_le_iff₀ hNR]
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc (A.card : ℝ) * ((N / n : ℕ) + 1) ≤ A.card * ((N : ℝ) / n + 1) := by
        apply mul_le_mul_of_nonneg_left _ hA0; linarith
    _ = (A.card : ℝ) / n * (1 + n / N) * N := by field_simp

end Hardness.BhangaleKhot.Sparsify
