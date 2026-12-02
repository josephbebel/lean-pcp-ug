import Slice.Harmonic.PairChoice.Core

import Boolean.Cube.Character

/-!
# Pair-difference moments under the product measure

Under the `p`-biased product measure on `{0,1}^n`,
`E[∏_{t<d} (x_{2t} - x_{2t+1})²] = (2p(1-p))^d` (`cubeMean_pairDiffSq_prod`), proved by
counting the patterns that pick exactly one coordinate from each pair.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice

open BigOperators Boolean.MultilinearPoly Real Boolean.MultilinearPoly MeasureTheory Boolean.MultilinearPoly Slice.Fourier Boolean.MultilinearPoly

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-! ### Pair-difference moments under the product measure `μ_p` -/

/-- The set of coordinates where `x : Fin n → Bool` is `true`. -/
def ones (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = true)

omit [DecidableEq (Fin n)] in
lemma mem_ones (x : Fin n → Bool) (i : Fin n) : i ∈ ones (n := n) x ↔ x i = true := by
  simp [ones]

lemma cubeMean_indicator_subset_disjoint (p : ℝ) (A B : Finset (Fin n))
    (hAB : Disjoint A B) :
    (∑ x : Fin n → Bool,
        (if A ⊆ ones (n := n) x ∧ Disjoint (ones (n := n) x) B then (1 : ℝ) else 0) *
            cubeWeight n p x)
      =
      p ^ A.card * (1 - p) ^ B.card := by
  classical
  -- Write the integrand as a product of coordinatewise factors and use `sum_prod_piFinset`.
  let h : Fin n → Bool → ℝ := fun i b =>
    if i ∈ A then (if b then p else 0)
    else if i ∈ B then (if b then 0 else (1 - p))
    else (if b then p else (1 - p))
  have hintegrand :
      (fun x : Fin n → Bool =>
          (if A ⊆ ones (n := n) x ∧ Disjoint (ones (n := n) x) B then (1 : ℝ) else 0) *
              cubeWeight n p x)
        =
        fun x : Fin n → Bool => ∏ i : Fin n, h i (x i) := by
    funext x
    by_cases hx : A ⊆ ones (n := n) x ∧ Disjoint (ones (n := n) x) B
    · have hA : ∀ i ∈ A, x i = true := by
        intro i hiA
        have : i ∈ ones (n := n) x := hx.1 hiA
        simpa [mem_ones] using this
      have hB : ∀ i ∈ B, x i = false := by
        intro i hiB
        have : i ∉ ones (n := n) x := by
          intro hiOnes
          exact (Finset.disjoint_left.mp hx.2 hiOnes hiB).elim
        have : x i ≠ true := by
          simpa [mem_ones] using this
        cases hxi : x i <;> simp [hxi] at this ⊢
      have hcoord : ∀ i : Fin n, h i (x i) = (if x i then p else (1 - p)) := by
        intro i
        by_cases hiA : i ∈ A
        · have : x i = true := hA i hiA
          simp [h, hiA, this]
        · by_cases hiB : i ∈ B
          · have : x i = false := hB i hiB
            simp [h, hiA, hiB, this]
          · simp [h, hiA, hiB]
      simp [hx, cubeWeight, hcoord]
    · -- if the constraint fails, some coordinate forces a `0` factor
      have hx' : ¬(A ⊆ ones (n := n) x ∧ Disjoint (ones (n := n) x) B) := hx
      have hzero : ∃ i : Fin n, h i (x i) = 0 := by
        classical
        by_cases hsub : A ⊆ ones (n := n) x
        · have hnotDisj : ¬Disjoint (ones (n := n) x) B := by
            intro hdisj
            exact hx' ⟨hsub, hdisj⟩
          rcases (Finset.not_disjoint_iff.mp hnotDisj) with ⟨i, hiOnes, hiB⟩
          have hxi : x i = true := by simpa [mem_ones] using hiOnes
          refine ⟨i, ?_⟩
          -- `i ∈ B` and `x i = true` forces a `0` in the `B`-branch.
          have hiA : i ∉ A := by
            exact fun hiA => (Finset.disjoint_left.mp hAB hiA hiB).elim
          simp [h, hiA, hiB, hxi]
        · -- not subset: pick `i ∈ A` with `x i = false`
          have : ∃ i, i ∈ A ∧ i ∉ ones (n := n) x := by
            simpa [Finset.subset_iff] using hsub
          rcases this with ⟨i, hiA, hiOnes⟩
          have hxi : x i = false := by
            have : x i ≠ true := by
              simpa [mem_ones] using hiOnes
            cases hxi : x i <;> simp [hxi] at this ⊢
          refine ⟨i, ?_⟩
          simp [h, hiA, hxi]
      have hprod0 : (∏ i : Fin n, h i (x i)) = 0 := by
        rcases hzero with ⟨i0, hi0⟩
        refine (Finset.prod_eq_zero_iff).2 ?_
        refine ⟨i0, by simp, ?_⟩
        simpa using hi0
      simp [hx', hprod0]
  have hsum :
      (∑ x : Fin n → Bool, ∏ i : Fin n, h i (x i)) = ∏ i : Fin n, ∑ b : Bool, h i b := by
    rw [← Fintype.piFinset_univ]
    simp_rw [Finset.sum_prod_piFinset]
  -- Evaluate each coordinate sum, then take the product.
  have hcoordsum :
      (∏ i : Fin n, ∑ b : Bool, h i b) = p ^ A.card * (1 - p) ^ B.card := by
    -- compute `∑ b, h i b` by membership in `A`/`B`
    have hsum_i : ∀ i : Fin n,
        (∑ b : Bool, h i b) =
          (if i ∈ A then p else 1) * (if i ∈ B then (1 - p) else 1) := by
      intro i
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := by
          exact fun hiB => (Finset.disjoint_left.mp hAB hiA hiB).elim
        -- `i ∈ A`: sum is `p`
        simp [h, hiA, hiB]
      · by_cases hiB : i ∈ B
        · -- `i ∈ B`: sum is `1-p`
          simp [h, hiA, hiB]
        · -- neither: sum is `1`
          simp [h, hiA, hiB]
    -- Turn the product of pointwise products into a product over `A` and `B`.
    classical
    change (Finset.univ.prod fun i : Fin n => (∑ b : Bool, h i b)) = p ^ A.card * (1 - p) ^ B.card
    simp_rw [hsum_i]
    have hsplit :
        (Finset.univ.prod fun i : Fin n =>
              (if i ∈ A then p else 1) * (if i ∈ B then (1 - p) else 1))
          =
          (Finset.univ.prod fun i : Fin n => (if i ∈ A then p else 1)) *
            (Finset.univ.prod fun i : Fin n => (if i ∈ B then (1 - p) else 1)) := by
      simpa using
        (Finset.prod_mul_distrib (s := (Finset.univ : Finset (Fin n)))
          (f := fun i : Fin n => (if i ∈ A then p else 1))
          (g := fun i : Fin n => (if i ∈ B then (1 - p) else 1)))
    -- `∏_{i} if i∈A then p else 1 = ∏_{i∈A} p = p^{|A|}`, and similarly for `B`.
    calc
      (Finset.univ.prod fun i : Fin n =>
            (if i ∈ A then p else 1) * (if i ∈ B then (1 - p) else 1))
          =
          (Finset.univ.prod fun i : Fin n => (if i ∈ A then p else 1)) *
            (Finset.univ.prod fun i : Fin n => (if i ∈ B then (1 - p) else 1)) := hsplit
      _ = (∏ i ∈ A, p) * (∏ i ∈ B, (1 - p)) := by
          simp [Finset.prod_ite_mem]
      _ = p ^ A.card * (1 - p) ^ B.card := by
          simp [Finset.prod_const]
  rw [hintegrand]
  rw [hsum]
  rw [hcoordsum]

lemma cubeMean_indicator_goodPairs (p : ℝ) (hd : 2 * d ≤ n) :
    (∑ x : Fin n → Bool,
        (if (∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight hd t)) then (1 : ℝ) else 0) *
            cubeWeight n p x)
      =
      (2 * p * (1 - p)) ^ d := by
  classical
  let ι := (Fin d → Bool)
  let pattern : ι → (Fin n → Bool) → Prop := fun b x =>
    chooseSet (n := n) (d := d) hd b ⊆ ones (n := n) x ∧
      Disjoint (ones (n := n) x) (avoidSet (n := n) (d := d) hd b)

  have hprob_one : ∀ b : ι,
      (∑ x : Fin n → Bool, (if pattern b x then (1 : ℝ) else 0) * cubeWeight n p x) =
        p ^ d * (1 - p) ^ d := by
    intro b
    have hA : (chooseSet (n := n) (d := d) hd b).card = d := chooseSet_card (n := n) (d := d) hd b
    have hB : (avoidSet (n := n) (d := d) hd b).card = d := avoidSet_card (n := n) (d := d) hd b
    have hAB : Disjoint (chooseSet (n := n) (d := d) hd b) (avoidSet (n := n) (d := d) hd b) :=
      chooseSet_disjoint_avoidSet (n := n) (d := d) hd b
    -- `pattern b` is exactly the inclusion+avoidance event for `chooseSet b` / `avoidSet b`.
    simpa [pattern, hA, hB] using
      (cubeMean_indicator_subset_disjoint (n := n) (p := p)
        (A := chooseSet (n := n) (d := d) hd b) (B := avoidSet (n := n) (d := d) hd b) hAB)

  -- `pattern b x` pins down `x` on `pairLeft`, hence determines `b` uniquely.
  have pattern_left_eq : ∀ {b : ι} {x : Fin n → Bool} (hbx : pattern b x) (t : Fin d),
      x (pairLeft (n := n) (d := d) hd t) = b t := by
    intro b x hbx t
    by_cases hb : b t = true
    · -- `pairLeft t ∈ chooseSet b ⊆ ones x`
      have : pairLeft (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
        refine Finset.mem_image.mpr ?_
        refine ⟨t, Finset.mem_univ t, by simp [hb]⟩
      have : pairLeft (n := n) (d := d) hd t ∈ ones (n := n) x := hbx.1 this
      have : x (pairLeft (n := n) (d := d) hd t) = true := by
        simpa [mem_ones] using this
      simpa [hb] using this
    · -- `pairLeft t ∈ avoidSet b`, hence not in `ones x`
      have hb' : b t = false := by
        cases hbt : b t <;> simp [hbt] at hb; simp
      have : pairLeft (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
        refine Finset.mem_image.mpr ?_
        refine ⟨t, Finset.mem_univ t, by simp [hb']⟩
      have : pairLeft (n := n) (d := d) hd t ∉ ones (n := n) x := by
        intro hOnes
        exact (Finset.disjoint_left.mp hbx.2 hOnes this).elim
      have : x (pairLeft (n := n) (d := d) hd t) ≠ true := by
        simpa [mem_ones] using this
      have hxL : x (pairLeft (n := n) (d := d) hd t) = false := Bool.eq_false_of_ne_true this
      simp [hb', hxL]

  have pattern_unique : ∀ {b₁ b₂ : ι} {x : Fin n → Bool}, pattern b₁ x → pattern b₂ x → b₁ = b₂ := by
    intro b₁ b₂ x hb₁ hb₂
    funext t
    calc
      b₁ t = x (pairLeft (n := n) (d := d) hd t) := (pattern_left_eq (b := b₁) (x := x) hb₁ t).symm
      _ = b₂ t := pattern_left_eq (b := b₂) (x := x) hb₂ t

  have hindicator :
      (fun x : Fin n → Bool =>
          if (∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight hd t)) then (1 : ℝ) else 0)
        =
        fun x : Fin n → Bool => ∑ b : ι, if pattern b x then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : ∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight hd t)
    · -- choose `b0 t = x(pairLeft t)`; then `pattern b0 x`, and it is unique.
      let b0 : ι := fun t => x (pairLeft (n := n) (d := d) hd t)
      have hb0 : pattern b0 x := by
        constructor
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, -, rfl⟩
          by_cases hb : b0 t = true
          · -- chose left
            have : x (pairLeft (n := n) (d := d) hd t) = true := by simpa [b0] using hb
            have : x (if b0 t = true then pairLeft (n := n) (d := d) hd t else pairRight (n := n) (d := d) hd t) = true := by
              simpa [hb] using this
            exact (mem_ones (n := n) x _).2 this
          · -- chose right
            have hb' : b0 t = false := by
              cases hbt : b0 t <;> simp [hbt] at hb; simp
            have hxL : x (pairLeft (n := n) (d := d) hd t) = false := by simpa [b0] using hb'
            have hxR : x (pairRight (n := n) (d := d) hd t) = true := by
              by_cases hR : x (pairRight (n := n) (d := d) hd t) = true
              · exact hR
              · have hxR' : x (pairRight (n := n) (d := d) hd t) = false := Bool.eq_false_of_ne_true hR
                have hne := hx t
                exfalso
                exact hne (by simp [hxL, hxR'])
            have : x (if b0 t = true then pairLeft (n := n) (d := d) hd t else pairRight (n := n) (d := d) hd t) = true := by
              simpa [hb'] using hxR
            exact (mem_ones (n := n) x _).2 this
        · refine Finset.disjoint_left.2 ?_
          intro y hyOnes hyAvoid
          rcases Finset.mem_image.mp hyAvoid with ⟨t, -, rfl⟩
          by_cases hb : b0 t = true
          · have hxL : x (pairLeft (n := n) (d := d) hd t) = true := by simpa [b0] using hb
            have hyOnes' : x (pairRight (n := n) (d := d) hd t) = true := by
              simpa [mem_ones, avoidSet, hb] using hyOnes
            have hne := hx t
            have hxRne : x (pairRight (n := n) (d := d) hd t) ≠ true := by
              intro hxR
              exact hne (by simp [hxL, hxR])
            have hxR : x (pairRight (n := n) (d := d) hd t) = false := Bool.eq_false_of_ne_true hxRne
            exact (by simp [hxR] at hyOnes')
          · have hb' : b0 t = false := by
              cases hbt : b0 t <;> simp [hbt] at hb; simp
            have hxL : x (pairLeft (n := n) (d := d) hd t) = false := by simpa [b0] using hb'
            have hyOnes' : x (pairLeft (n := n) (d := d) hd t) = true := by
              simpa [mem_ones, avoidSet, hb'] using hyOnes
            exact (by simp [hxL] at hyOnes')
      have huniq : ∀ b : ι, (if pattern b x then (1 : ℝ) else 0) = if b = b0 then 1 else 0 := by
        intro b
        by_cases hb : b = b0
        · subst hb
          simp [hb0]
        · have : ¬pattern b x := by
            intro hb'
            exact hb (pattern_unique hb' hb0)
          simp [hb, this]
      have hsum : (∑ b : ι, if pattern b x then (1 : ℝ) else 0) = 1 := by
        -- the summand is nonzero only at `b0`
        have h0 : ∀ b : ι, b ≠ b0 → (if pattern b x then (1 : ℝ) else 0) = 0 := by
          intro b hb
          have : ¬pattern b x := by
            intro hb'
            exact hb (pattern_unique hb' hb0)
          simp [this]
        calc
          (∑ b : ι, if pattern b x then (1 : ℝ) else 0)
              = (if pattern b0 x then (1 : ℝ) else 0) := by
                  simpa using (Fintype.sum_eq_single b0 h0)
          _ = 1 := by simp [hb0]
      simp [hx, hsum]
    · -- no `b` satisfies `pattern b x`, since any such `b` would force pairwise inequality
      have : ∀ b : ι, ¬pattern b x := by
        intro b hb
        apply hx
        intro t
        -- `pattern b x` forces `x(pairLeft)=b t` and `x(pairRight)=!b t`.
        by_cases hbt : b t = true
        · have hleft : x (pairLeft (n := n) (d := d) hd t) = true := by
            have : pairLeft (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
              refine Finset.mem_image.mpr ?_
              refine ⟨t, Finset.mem_univ t, by simp [hbt]⟩
            have : pairLeft (n := n) (d := d) hd t ∈ ones (n := n) x := hb.1 this
            simpa [mem_ones] using this
          have hright : x (pairRight (n := n) (d := d) hd t) = false := by
            have : pairRight (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
              refine Finset.mem_image.mpr ?_
              refine ⟨t, Finset.mem_univ t, by simp [hbt]⟩
            have : pairRight (n := n) (d := d) hd t ∉ ones (n := n) x := by
              intro hOnes
              exact (Finset.disjoint_left.mp hb.2 hOnes this).elim
            have : x (pairRight (n := n) (d := d) hd t) ≠ true := by
              simpa [mem_ones] using this
            exact Bool.eq_false_of_ne_true this
          simp [hleft, hright]
        · have hbt' : b t = false := by
            cases hbt0 : b t <;> simp [hbt0] at hbt; simp
          have hright : x (pairRight (n := n) (d := d) hd t) = true := by
            have : pairRight (n := n) (d := d) hd t ∈ chooseSet (n := n) (d := d) hd b := by
              refine Finset.mem_image.mpr ?_
              refine ⟨t, Finset.mem_univ t, by simp [hbt']⟩
            have : pairRight (n := n) (d := d) hd t ∈ ones (n := n) x := hb.1 this
            simpa [mem_ones] using this
          have hleft : x (pairLeft (n := n) (d := d) hd t) = false := by
            have : pairLeft (n := n) (d := d) hd t ∈ avoidSet (n := n) (d := d) hd b := by
              refine Finset.mem_image.mpr ?_
              refine ⟨t, Finset.mem_univ t, by simp [hbt']⟩
            have : pairLeft (n := n) (d := d) hd t ∉ ones (n := n) x := by
              intro hOnes
              exact (Finset.disjoint_left.mp hb.2 hOnes this).elim
            have : x (pairLeft (n := n) (d := d) hd t) ≠ true := by
              simpa [mem_ones] using this
            exact Bool.eq_false_of_ne_true this
          simp [hleft, hright]
      have hsum0 : (∑ b : ι, if pattern b x then (1 : ℝ) else 0) = 0 := by
        refine Fintype.sum_eq_zero _ ?_
        intro b
        simp [this b]
      simp [hx, hsum0]

  -- Rewrite the indicator as a sum over patterns and swap the sums.
  have hprob_one' : ∀ b : ι,
      (Finset.univ.sum (fun x : Fin n → Bool =>
            (if pattern b x then (1 : ℝ) else 0) * cubeWeight n p x))
        = p ^ d * (1 - p) ^ d := by
    intro b
    simpa using (hprob_one b)
  calc
    (∑ x : Fin n → Bool,
          (if (∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight hd t)) then (1 : ℝ) else 0) *
              cubeWeight n p x)
        =
        ∑ x : Fin n → Bool, (∑ b : ι, if pattern b x then (1 : ℝ) else 0) * cubeWeight n p x := by
          simpa using congrArg (fun h => ∑ x : Fin n → Bool, h x * cubeWeight n p x) hindicator
    _ =
        (Finset.univ.sum fun x : Fin n → Bool =>
          Finset.univ.sum fun b : ι => (if pattern b x then (1 : ℝ) else 0) * cubeWeight n p x) := by
          classical
          simp only [Finset.sum_mul]
    _ =
        (Finset.univ.sum fun b : ι =>
          Finset.univ.sum fun x : Fin n → Bool => (if pattern b x then (1 : ℝ) else 0) * cubeWeight n p x) := by
          classical
          simpa using (Finset.sum_comm)
    _ =
        Finset.univ.sum (fun b : ι => p ^ d * (1 - p) ^ d) := by
          classical
          refine Finset.sum_congr rfl ?_
          intro b hb
          simpa using (hprob_one' b)
    _ =
        (Fintype.card ι : ℝ) * (p ^ d * (1 - p) ^ d) := by
          classical
          simp [Finset.sum_const, mul_assoc, mul_comm]
    _ =
        (2 * p * (1 - p)) ^ d := by
          -- `card(ι) = 2^d` and expand `(2*p*(1-p))^d`
          simp [ι, mul_pow, mul_assoc, mul_comm, mul_left_comm]

omit [DecidableEq (Fin n)] in
lemma cube_pairDiffSq_eq_indicator (hd : 2 * d ≤ n) (x : Fin n → Bool) (t : Fin d) :
    (((if x (pairLeft (n := n) (d := d) hd t) = true then (1 : ℝ) else 0) -
            (if x (pairRight (n := n) (d := d) hd t) = true then (1 : ℝ) else 0)) ^ 2)
      =
      (if x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t) then (1 : ℝ) else 0) := by
  classical
  by_cases hL : x (pairLeft (n := n) (d := d) hd t) = true <;>
    by_cases hR : x (pairRight (n := n) (d := d) hd t) = true <;>
    simp [hL, hR, pow_two]

omit [DecidableEq (Fin n)] in
lemma cube_prod_pairDiffSq_eq_indicator (hd : 2 * d ≤ n) (x : Fin n → Bool) :
    (∏ t : Fin d,
          ((if x (pairLeft (n := n) (d := d) hd t) = true then (1 : ℝ) else 0) -
                (if x (pairRight (n := n) (d := d) hd t) = true then (1 : ℝ) else 0)) ^ 2)
      =
      (if (∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t))
        then (1 : ℝ) else 0) := by
  classical
  -- rewrite each factor to the mismatch-indicator
  have hrewrite :
      (∏ t : Fin d,
            ((if x (pairLeft (n := n) (d := d) hd t) = true then (1 : ℝ) else 0) -
                  (if x (pairRight (n := n) (d := d) hd t) = true then (1 : ℝ) else 0)) ^ 2)
        =
        (∏ t : Fin d,
          if x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t) then (1 : ℝ) else 0) := by
    refine Finset.prod_congr rfl ?_
    intro t ht
    simpa using cube_pairDiffSq_eq_indicator (n := n) (d := d) hd x t
  rw [hrewrite]
  by_cases hall : ∀ t : Fin d, x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t)
  · simp [hall]
  · have hex : ∃ t : Fin d, ¬x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t) := by
      simpa using not_forall.mp hall
    rcases hex with ⟨t0, ht0⟩
    have hprod0 :
        (∏ t : Fin d,
          if x (pairLeft (n := n) (d := d) hd t) ≠ x (pairRight (n := n) (d := d) hd t) then (1 : ℝ) else 0) = 0 := by
      have : ∃ a ∈ (Finset.univ : Finset (Fin d)),
          (if x (pairLeft (n := n) (d := d) hd a) ≠ x (pairRight (n := n) (d := d) hd a) then (1 : ℝ) else 0) = 0 := by
        refine ⟨t0, by simp, by simp [ht0]⟩
      exact (Finset.prod_eq_zero_iff).2 this
    rw [ite_eq_right hall]
    exact hprod0

/-- Under the `p`-biased product weight `cubeWeight n p`, the moment
`E[∏_{t<d} (x_{2t} - x_{2t+1})²]` equals `(2p(1-p))^d`. -/
lemma cubeMean_pairDiffSq_prod (p : ℝ) (hd : 2 * d ≤ n) :
    (∑ x : Fin n → Bool,
        (∏ t : Fin d,
          ((if x (pairLeft (n := n) (d := d) hd t) = true then (1 : ℝ) else 0) -
                (if x (pairRight (n := n) (d := d) hd t) = true then (1 : ℝ) else 0)) ^ 2)
          * cubeWeight n p x)
      =
      (2 * p * (1 - p)) ^ d := by
  classical
  simpa [cube_prod_pairDiffSq_eq_indicator (n := n) (d := d) hd] using
    (cubeMean_indicator_goodPairs (n := n) (d := d) (p := p) hd)

end Slice
