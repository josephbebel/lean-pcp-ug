import Slice.Harmonic.Polynomial.OperatorSurjective
import Boolean.Polynomial.Basic
open Finset

/-!
# Dimension formulas for harmonic polynomials

This file computes the dimensions of the spaces of harmonic multilinear polynomials in `n`
variables, i.e. the kernel of `harmonicOp`:
- `finrank_harmonic_pureDegree`: for `1 ≤ d` and `2d ≤ n`, harmonic polynomials of pure degree
  `d` form a space of dimension `C(n,d) - C(n,d-1)`;
- `finrank_harmonic_degreeLeSubmodule'`: for `2d ≤ n`, harmonic polynomials of degree at most `d`
  form a space of dimension `C(n,d)`.

Along the way it proves that the degree-`≤ d+1` space is the direct sum of the degree-`≤ d` space
and the pure degree `d+1` space.
-/

noncomputable section

namespace Slice

namespace MultilinearPoly
open Boolean

open scoped BigOperators
open Boolean.MultilinearPoly

/-- For `1 ≤ d` and `2d ≤ n`, harmonic polynomials of pure degree `d` form a space of dimension
`C(n,d) - C(n,d-1)`.

`harmonicOp` maps pure degree `d` onto pure degree `d-1`
(`harmonicOp_restrict_pureDegree_surjective`), and the harmonic part is its kernel, so this is
rank-nullity. -/
lemma finrank_harmonic_pureDegree {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d ≤ n) :
    Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n d) =
      Nat.choose n d - Nat.choose n (d - 1) := by
  -- Write d = d' + 1 for cleaner indexing
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  -- The restricted map f : pureDegree (d'+1) → pureDegree d'
  let f := harmonicOp_restrict_pureDegree n d'
  -- ker f = (harmonicSubmodule n).comap (pureDegreeSubmodule n (d'+1)).subtype
  have hker : LinearMap.ker f = (harmonicSubmodule n).comap (pureDegreeSubmodule n (d' + 1)).subtype := by
    show LinearMap.ker ((harmonicOp (n := n)).restrict harmonicOp_image_pureDegree) =
      (harmonicSubmodule n).comap (pureDegreeSubmodule n (d' + 1)).subtype
    rw [LinearMap.ker_restrict]
    rfl
  -- The kernel maps to the intersection under subtype
  have hker_map : (LinearMap.ker f).map (pureDegreeSubmodule n (d' + 1)).subtype =
      pureDegreeSubmodule n (d' + 1) ⊓ harmonicSubmodule n := by
    rw [hker, Submodule.map_comap_subtype]
  -- Finrank of kernel equals finrank of intersection
  have hfinrank_ker : Module.finrank ℝ (LinearMap.ker f) =
      Module.finrank ℝ ↥(harmonicSubmodule n ⊓ pureDegreeSubmodule n (d' + 1)) := by
    rw [← Submodule.finrank_map_subtype_eq (pureDegreeSubmodule n (d' + 1)) (LinearMap.ker f)]
    rw [hker_map, inf_comm]
  -- Surjectivity of f
  have hsurj : Function.Surjective f := harmonicOp_restrict_pureDegree_surjective hdn
  -- Range of f is all of target
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfinrank_range : Module.finrank ℝ (LinearMap.range f) =
      Module.finrank ℝ (pureDegreeSubmodule n d') := by
    rw [hrange, finrank_top]
  -- Rank-nullity: dim(range) + dim(ker) = dim(source). Typeclass inference for the
  -- `pureDegreeSubmodule` carriers is unreliable, so the relevant instances are passed explicitly.
  let V : Type := ↥(pureDegreeSubmodule n (d' + 1))
  let V₂ : Type := ↥(pureDegreeSubmodule n d')
  let instDiv : DivisionRing ℝ := inferInstance
  let instAddV : AddCommGroup V := (pureDegreeSubmodule n (d' + 1)).addCommGroup
  let instModV : Module ℝ V := (pureDegreeSubmodule n (d' + 1)).module
  let instAddV₂ : AddCommGroup V₂ := (pureDegreeSubmodule n d').addCommGroup
  let instModV₂ : Module ℝ V₂ := (pureDegreeSubmodule n d').module
  let instAddW : AddCommGroup (MultilinearPoly n) := inferInstance
  let instModW : Module ℝ (MultilinearPoly n) := inferInstance
  let instFDW : FiniteDimensional ℝ (MultilinearPoly n) := inferInstance
  have fdV : @FiniteDimensional ℝ V instDiv instAddV instModV :=
    @FiniteDimensional.of_injective ℝ V instDiv instAddV instModV (MultilinearPoly n) instAddW instModW
      (pureDegreeSubmodule n (d' + 1)).subtype
      (Submodule.subtype_injective (pureDegreeSubmodule n (d' + 1))) instFDW
  have hrank_nullity :
      Module.finrank ℝ ↥(LinearMap.range f) + Module.finrank ℝ ↥(LinearMap.ker f) =
        Module.finrank ℝ V :=
    @LinearMap.finrank_range_add_finrank_ker ℝ V _ _ _ instAddV instModV V₂ instAddV₂ instModV₂ fdV f
  -- Rewrite rank-nullity into a purely `Nat.choose` statement and solve for `finrank ker`.
  have hrank_nullity' :
      Nat.choose n d' + Module.finrank ℝ ↥(LinearMap.ker f) = Nat.choose n (d' + 1) := by
    -- Replace `finrank range` and `finrank source`.
    have hsrc : Module.finrank ℝ V = Nat.choose n (d' + 1) := by
      simpa [V] using (finrank_pureDegreeSubmodule n (d' + 1))
    have hrng : Module.finrank ℝ ↥(LinearMap.range f) = Nat.choose n d' := by
      -- `range f = ⊤`, so `finrank range = finrank target = choose n d'`.
      have : Module.finrank ℝ ↥(LinearMap.range f) = Module.finrank ℝ (pureDegreeSubmodule n d') := by
        simpa using hfinrank_range
      simpa using this.trans (finrank_pureDegreeSubmodule n d')
    simpa [hrng, hsrc] using hrank_nullity
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) = Nat.choose n (d' + 1) - Nat.choose n d' := by
    have := congrArg (fun t => t - Nat.choose n d') hrank_nullity'
    simpa [Nat.add_sub_cancel_left] using this
  -- Transfer from `ker f` to `harmonic ⊓ pureDegree`.
  rw [← hfinrank_ker, hker_dim]
  simp

/-- Pure degree 0 equals degree ≤ 0. -/
lemma degreeLeSubmodule_zero (n : ℕ) :
    degreeLeSubmodule n 0 = pureDegreeSubmodule n 0 := by
  ext p
  constructor
  · intro hp S hS
    exact hp S (by omega : 0 < S.card)
  · intro hp S hS
    have : S.card ≠ 0 := by omega
    exact hp S this

/-- Pure degree submodules for different degrees are disjoint. -/
lemma disjoint_pureDegree {n k l : ℕ} (hkl : k ≠ l) :
    Disjoint (pureDegreeSubmodule n k) (pureDegreeSubmodule n l) := by
  rw [Submodule.disjoint_def]
  intro p hpk hpl
  ext S
  by_cases hS : S.card = k
  · exact hpl S (by omega : S.card ≠ l)
  · exact hpk S hS

/-- A polynomial in degree ≤ d+1 can be decomposed into degree ≤ d part and pure degree d+1 part. -/
lemma degreeLeSubmodule_succ (n d : ℕ) :
    degreeLeSubmodule n (d + 1) = degreeLeSubmodule n d ⊔ pureDegreeSubmodule n (d + 1) := by
  ext p
  simp only [Submodule.mem_sup]
  constructor
  · -- p has degree ≤ d+1, decompose into degree ≤ d and pure degree d+1
    intro hp
    -- Define q = projection onto degree ≤ d, r = projection onto degree d+1
    let q : MultilinearPoly n := ⟨fun S => if S.card ≤ d then p.coeff S else 0⟩
    let r : MultilinearPoly n := ⟨fun S => if S.card = d + 1 then p.coeff S else 0⟩
    refine ⟨q, ?_, r, ?_, ?_⟩
    · -- q has degree ≤ d
      intro S hS
      simp only [q]
      split_ifs with hSd
      · exact hp S (by omega : d + 1 < S.card)
      · rfl
    · -- r has pure degree d+1
      intro S hS
      simp only [r]
      split_ifs with hSd <;> [exact absurd hSd hS; rfl]
    · -- p = q + r
      ext S
      simp only [q, r, coeff_add]
      by_cases hS1 : S.card ≤ d
      · simp [hS1, show S.card ≠ d + 1 by omega]
      · by_cases hS2 : S.card = d + 1
        · simp [hS2]
        · -- S.card > d+1, so p.coeff S = 0 by degree bound
          have hp0 : p.coeff S = 0 := hp S (by omega : d + 1 < S.card)
          simp [hS1, hS2, hp0]
  · -- converse: sum of degree ≤ d and pure degree d+1 has degree ≤ d+1
    rintro ⟨q, hq, r, hr, rfl⟩
    intro S hS
    simp only [coeff_add]
    have hq0 : q.coeff S = 0 := hq S (by omega : d < S.card)
    have hr0 : r.coeff S = 0 := hr S (by omega : S.card ≠ d + 1)
    simp [hq0, hr0]

/-- The decomposition into degree ≤ d and pure degree d+1 is a direct sum (the submodules are
disjoint). -/
lemma disjoint_degreeLeSubmodule_pureDegree (n d : ℕ) :
    Disjoint (degreeLeSubmodule n d) (pureDegreeSubmodule n (d + 1)) := by
  rw [Submodule.disjoint_def]
  intro p hp hpure
  ext S
  by_cases hS : S.card = d + 1
  · -- S has degree d+1, but p has degree ≤ d
    have : p.coeff S = 0 := hp S (by omega : d < S.card)
    exact this
  · -- S doesn't have degree d+1, but p has pure degree d+1
    exact hpure S hS

/-- Constant polynomials (degree ≤ 0) are in the kernel of harmonicOp. -/
lemma harmonicOp_eq_zero_of_degreeLeSubmodule_zero {n : ℕ} {q : MultilinearPoly n}
    (hq : q ∈ degreeLeSubmodule n 0) : harmonicOp q = 0 := by
  ext S
  simp only [harmonicOp_coeff, coeff_zero]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · rfl
  · -- i ∉ S, so (insert i S).card ≥ 1 > 0, hence q.coeff (insert i S) = 0
    have hcard : (insert i S).card ≥ 1 := by
      simp [Finset.card_insert_of_notMem hi]
    have : 0 < (insert i S).card := by omega
    exact hq (insert i S) this

/-- If `p` has degree at most `d - 1`, `q` has pure degree `d` and `p + q = 0`, then `p = 0` and
`q = 0`. The hypothesis `1 ≤ d` makes the two degree ranges disjoint. -/
lemma eq_zero_of_add_eq_zero_of_disjoint_degrees {n d : ℕ} (hd : 1 ≤ d)
    {p q : MultilinearPoly n}
    (hp : hasDegreeAtMost p (d - 1)) (hq : hasPureDegree q d)
    (hsum : p + q = 0) : q = 0 := by
  ext S
  have hpq := congrArg (·.coeff S) hsum
  simp only [coeff_add, coeff_zero] at hpq
  by_cases hS : S.card = d
  · -- S has card d: p vanishes here since d - 1 < d
    have hp0 : p.coeff S = 0 := hp S (by omega : d - 1 < S.card)
    simp only [hp0, zero_add] at hpq
    exact hpq
  · exact hq S hS

/-- For `2d ≤ n`, harmonic multilinear polynomials of degree at most `d` form a space of
dimension `C(n,d)`.

The proof is by induction on `d`, splitting degree `≤ d+1` into degree `≤ d` and pure degree
`d+1` and telescoping:
```
dim(harmonic ∩ deg≤d) = dim(harmonic ∩ pure deg 0) + ∑_{k=1}^d (C(n,k) - C(n,k-1))
                      = 1 + (C(n,d) - C(n,0))
                      = C(n,d)
```

This dimension count is Lemma 2.1 of Filmus, *Orthogonal basis for functions over a slice of the
Boolean hypercube*.
-/
lemma finrank_harmonic_degreeLeSubmodule' (n d : ℕ) (hd : 2 * d ≤ n) :
    Module.finrank ℝ ↥(harmonicSubmodule n ⊓ degreeLeSubmodule n d) =
      Nat.choose n d := by
  induction d with
  | zero =>
    -- Base case: harmonic ∩ deg≤0 = harmonic ∩ pure deg 0 = pure deg 0
    rw [degreeLeSubmodule_zero, harmonic_pureDegree_zero, finrank_pureDegreeSubmodule]
  | succ d ih =>
    -- Inductive step: use decomposition deg≤(d+1) = deg≤d ⊕ pure deg (d+1)
    have hd' : 2 * d ≤ n := by omega
    -- The decomposition and intersection distribution
    have heq : harmonicSubmodule n ⊓ degreeLeSubmodule n (d + 1) =
               (harmonicSubmodule n ⊓ degreeLeSubmodule n d) ⊔
               (harmonicSubmodule n ⊓ pureDegreeSubmodule n (d + 1)) := by
      rw [degreeLeSubmodule_succ]
      apply le_antisymm
      · -- H ⊓ (A ⊔ B) ≤ (H ⊓ A) ⊔ (H ⊓ B)
        intro p hp
        rw [Submodule.mem_inf] at hp
        obtain ⟨hp_harm, hp_deg⟩ := hp
        -- p is harmonic and has degree ≤ d+1, decompose it
        rw [Submodule.mem_sup] at hp_deg
        obtain ⟨q, hq_deg, r, hr_pure, hqr⟩ := hp_deg
        -- `harmonicOp q` has degree ≤ d-1 and `harmonicOp r` has pure degree d; their sum is 0
        -- (since p is harmonic), so both are 0
        have hr_harm : r ∈ harmonicSubmodule n := by
          simp only [harmonicSubmodule, LinearMap.mem_ker] at hp_harm ⊢
          rw [← hqr, map_add] at hp_harm
          cases d with
          | zero =>
            -- d = 0: q has degree ≤ 0, so harmonicOp q = 0
            have hq_op_zero : harmonicOp q = 0 := harmonicOp_eq_zero_of_degreeLeSubmodule_zero hq_deg
            simp only [hq_op_zero, zero_add] at hp_harm
            exact hp_harm
          | succ d' =>
            -- d = d' + 1 ≥ 1: use the disjoint degrees lemma
            have hq_op_deg : hasDegreeAtMost (harmonicOp q) d' :=
              harmonicOp_hasDegreeAtMost q hq_deg
            have hr_pure' : hasPureDegree r (d' + 1 + 1) := hr_pure
            -- harmonicOp maps pure degree k+1 to pure degree k
            -- So harmonicOp r has pure degree (d' + 1 + 1) - 1 = d' + 1
            have hr_op_pure : hasPureDegree (harmonicOp r) (d' + 1) := by
              have h := harmonicOp_hasPureDegree (by omega : 0 < d' + 1 + 1) r hr_pure'
              simp only [Nat.add_sub_cancel] at h
              exact h
            have hq_op_deg' : hasDegreeAtMost (harmonicOp q) ((d' + 1) - 1) := by
              simp only [Nat.add_sub_cancel]; exact hq_op_deg
            have hsum : harmonicOp q + harmonicOp r = 0 := hp_harm
            exact eq_zero_of_add_eq_zero_of_disjoint_degrees (by omega : 1 ≤ d' + 1)
                    hq_op_deg' hr_op_pure hsum
        have hq_harm : q ∈ harmonicSubmodule n := by
          simp only [harmonicSubmodule, LinearMap.mem_ker] at hp_harm hr_harm ⊢
          rw [← hqr, map_add, hr_harm, add_zero] at hp_harm
          exact hp_harm
        rw [Submodule.mem_sup]
        refine ⟨q, ?_, r, ?_, hqr⟩
        · rw [Submodule.mem_inf]; exact ⟨hq_harm, hq_deg⟩
        · rw [Submodule.mem_inf]; exact ⟨hr_harm, hr_pure⟩
      · -- (H ⊓ A) ⊔ (H ⊓ B) ≤ H ⊓ (A ⊔ B)
        apply sup_le
        · exact inf_le_inf_left _ le_sup_left
        · exact inf_le_inf_left _ le_sup_right
    rw [heq]
    -- The two parts are disjoint
    have hdisj : Disjoint (harmonicSubmodule n ⊓ degreeLeSubmodule n d)
                         (harmonicSubmodule n ⊓ pureDegreeSubmodule n (d + 1)) := by
      apply Disjoint.mono inf_le_right inf_le_right
      exact disjoint_degreeLeSubmodule_pureDegree n d
    -- `finrank (s ⊔ t) + finrank (s ⊓ t) = finrank s + finrank t`, with `s ⊓ t = ⊥`
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
                   (harmonicSubmodule n ⊓ degreeLeSubmodule n d)
                   (harmonicSubmodule n ⊓ pureDegreeSubmodule n (d + 1))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    rw [hsum]
    -- Apply induction hypothesis and the pure degree formula
    rw [ih hd']
    have hpure := finrank_harmonic_pureDegree (by omega : 1 ≤ d + 1) hd
    simp only [Nat.add_sub_cancel] at hpure
    rw [hpure]
    -- Telescoping: C(n,d) + (C(n,d+1) - C(n,d)) = C(n,d+1)
    -- We need choose(n, d+1) ≥ choose(n, d), which holds when d < n/2
    have hd_half : d < n / 2 := by omega
    have hle : n.choose d ≤ n.choose (d + 1) := Nat.choose_le_succ_of_lt_half_left hd_half
    omega

end MultilinearPoly

end Slice
