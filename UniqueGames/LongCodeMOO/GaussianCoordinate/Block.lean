import UniqueGames.LongCodeMOO.Gaussian.Witness
import UniqueGames.LongCodeMOO.Coordinates.Block.Basic
import UniqueGames.LongCodeMOO.Coordinates.LowDegreeWeightedInfluence

/-!
# Coordinate blocks of the canonical Gaussian polynomial

This is the Gaussian counterpart of `UniqueGames.LongCodeMOO.Coordinates.Block.Basic`. For a
fixed coordinate `i`, the canonical Gaussian polynomial `longCodeCanonicalGaussianPoly d h`
splits as the sum (`longCodeCanonicalGaussianCoordFreePart_add_block`) of

* an `i`-free part, collecting the constant term and the Fourier frequencies `β` with
  `β i = 0`;
* an `i`-block, collecting the frequencies with `β i ≠ 0`.

The `i`-block has Gaussian mean zero, and its Gaussian noise stability at `ρ ∈ [0, 1]` equals
the low-degree `ρ`-weighted influence of `h` at `i`; at `ρ = 1` this is the low-degree
influence. This decomposition is used in the one-coordinate swap argument of the invariance
proof.
-/

namespace UniqueGames
section

open scoped BigOperators
open Gaussian
-- The index filters below select on a `match` over `Option _`, which instance resolution cannot
-- see through, so they need classical decidability.  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`, it
-- does not escape this file.
open scoped Classical

noncomputable section

/-- The `i`-block of the canonical Gaussian polynomial: the sum of the Hermite terms of
`longCodeCanonicalGaussianPoly d h` coming from frequencies `β` with `β i ≠ 0`. -/
def longCodeCanonicalGaussianCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  fun z =>
    Finset.sum
      (Finset.univ.filter
        (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
          match u with
          | none => False
          | some v => ((v.1 : LongCodePoint q R) i) ≠ 0))
      (fun u =>
        longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
          hermiteNormalizedMulti
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z)

/-- The `i`-free part of the canonical Gaussian polynomial: the constant term plus the Hermite
terms of `longCodeCanonicalGaussianPoly d h` coming from frequencies `β` with `β i = 0`. -/
def longCodeCanonicalGaussianCoordFreePart
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  fun z =>
    Finset.sum
      (Finset.univ.filter
        (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
          match u with
          | none => True
          | some v => ((v.1 : LongCodePoint q R) i) = 0))
      (fun u =>
        longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
          hermiteNormalizedMulti
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z)

lemma longCodeCanonicalGaussianIndex_degree_le
    {q R : ℕ} [NeZero q] (d : ℕ)
    (u : longCodeCanonicalGaussianIndex (q := q) (R := R) d) :
    longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) ≤ d := by
  exact (Finset.mem_filter.mp u.1.1.2).2.2

lemma longCodeCanonicalGaussianIndex_coord_ne_zero_of_mem_filter
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    {u : longCodeCanonicalGaussianIndex (q := q) (R := R) d}
    (hu :
      u ∈ (Finset.univ : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d)).filter
        (fun v => ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)) :
    ((u.1.1.1 : LongCodePoint q R) i) ≠ 0 := by
  exact (Finset.mem_filter.mp hu).2

theorem longCodeCanonicalGaussianCoordFreePart_add_block
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) (z) :
    longCodeCanonicalGaussianCoordFreePart (q := q) (R := R) d i h z +
      longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z
      =
    longCodeCanonicalGaussianPoly (q := q) (R := R) d h z := by
  classical
  let p :
      Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) → Prop :=
    fun u =>
      match u with
      | none => True
      | some v => ((v.1 : LongCodePoint q R) i) = 0
  let g := fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
    longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
      hermiteNormalizedMulti
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z
  unfold longCodeCanonicalGaussianCoordFreePart
    longCodeCanonicalGaussianCoordBlock
    longCodeCanonicalGaussianPoly mooFiniteHermiteSum
  have hblock :
      Finset.univ.filter
          (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
            match u with
            | none => False
            | some v => ((v.1 : LongCodePoint q R) i) ≠ 0)
        =
      Finset.univ.filter (fun u => ¬ p u) := by
    ext u
    cases u with
    | none =>
        simp [p]
    | some v =>
        simp [p]
  rw [hblock, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := p) (f := g)]

theorem gaussianMean_longCodeCanonicalGaussianCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h) = 0 := by
  have hblock :
      longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h =
        mooFiniteHermiteSum
          (Finset.univ.filter
            (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
              match u with
              | none => False
              | some v => ((v.1 : LongCodePoint q R) i) ≠ 0))
          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h) := by
    funext z
    rfl
  rw [hblock]
  exact gaussianMean_mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (s := Finset.univ.filter
      (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
        match u with
        | none => False
        | some v => ((v.1 : LongCodePoint q R) i) ≠ 0))
    (α := longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
    (c := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)
    (by
      intro u hu
      cases u with
      | none =>
          simp at hu
      | some v =>
          exact longCodeCanonicalGaussianMultiIndex_ne_zero (q := q) (R := R) d v)

theorem longCodeCanonicalGaussianCoordBlock_eq_sum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h z
      =
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          ((v.1.1.1 : LongCodePoint q R) i) ≠ 0))
      (fun v =>
        longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
          hermiteNormalizedMulti
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (mooSingleCoordMultiIndex
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
              (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))) z) := by
  classical
  unfold longCodeCanonicalGaussianCoordBlock longCodeCanonicalGaussianMultiIndex
  have hmap :
      Finset.univ.filter
          (fun u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d) =>
            match u with
            | none => False
            | some v => ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)
        =
      (Finset.univ.filter
          (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
            ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)).map
        ⟨Option.some, by intro a b h; simpa using h⟩ := by
    ext u
    cases u with
    | none =>
        simp
    | some v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hv
          exact ⟨v, hv, rfl⟩
        · rintro ⟨a, ha, hav⟩
          cases Option.some.inj hav
          exact ha
  rw [hmap, Finset.sum_map]
  simp
  rfl

lemma mem_longCodeLowDegreeNonzeroFinset_iff
    {q R : ℕ} [NeZero q] (d : ℕ) (β : LongCodePoint q R) :
    β ∈ longCodeLowDegreeNonzeroFinset (q := q) (R := R) d ↔
      β ≠ 0 ∧ longCodeDegree (q := q) (R := R) β ≤ d := by
  simp [longCodeLowDegreeNonzeroFinset]

lemma sum_fin_two_weighted_re_im_sq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R) :
    Finset.sum (Finset.univ : Finset (Fin 2))
      (fun b =>
        ρ ^ longCodeDegree (q := q) (R := R) β *
          (if b = 0 then
            (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2
          else
            (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2))
      =
    ρ ^ longCodeDegree (q := q) (R := R) β *
      ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
        (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2) := by
  simp [Fin.sum_univ_two]
  ring

lemma filteredLowDegreeNonzero_map_eq
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    (Finset.univ.filter
      (fun β : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach =>
        ((β.1 : LongCodePoint q R) i) ≠ 0)).map
      ⟨fun β => (β.1 : LongCodePoint q R), by
        intro a b hEq
        cases a with
        | mk a ha =>
            cases b with
            | mk b hb =>
                simp at hEq
                subst hEq
                rfl⟩
      =
    Finset.univ.filter
      (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) (R := R) β ≤ d) := by
  classical
  ext β
  constructor
  · intro hβ
    rcases Finset.mem_map.mp hβ with ⟨β', hβ', rfl⟩
    have hcoord : ((β' : LongCodePoint q R) i) ≠ 0 := (Finset.mem_filter.mp hβ').2
    have hdeg : longCodeDegree (q := q) (R := R) (β' : LongCodePoint q R) ≤ d := by
      exact
        (mem_longCodeLowDegreeNonzeroFinset_iff
          (q := q) (R := R) d (β' : LongCodePoint q R)).mp β'.1.2 |>.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcoord, hdeg⟩⟩
  · intro hβ
    have hcoord : β i ≠ 0 := (Finset.mem_filter.mp hβ).2.1
    have hdeg : longCodeDegree (q := q) (R := R) β ≤ d := (Finset.mem_filter.mp hβ).2.2
    have hne : β ≠ 0 := by
      intro hzero
      have hcoord0 := congrArg (fun α : LongCodePoint q R => α i) hzero
      exact hcoord (by simpa using hcoord0)
    let β0 : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) :=
      ⟨β, (mem_longCodeLowDegreeNonzeroFinset_iff (q := q) (R := R) d β).2 ⟨hne, hdeg⟩⟩
    let β' : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach :=
      ⟨β0, by simp [β0]⟩
    refine Finset.mem_map.mpr ?_
    refine ⟨β', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simpa using hcoord

lemma sum_weighted_sq_longCodeCanonicalGaussianCoordBlockCoeff_eq_influence
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
      Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)
    Finset.sum s
      (fun v =>
        ρ ^ longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
  classical
  unfold longCodeLowDegreeWeightedInfluence
  let t : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) (R := R) β ≤ d)
  let u : Finset ((longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach) :=
    Finset.univ.filter
      (fun β : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach =>
        ((β.1 : LongCodePoint q R) i) ≠ 0)
  have hs :
      Finset.univ.filter
          (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
            ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)
        =
      u.product (Finset.univ : Finset (Fin 2)) := by
    ext v
    cases v with
    | mk β b =>
        constructor
        · intro hv
          exact Finset.mem_product.mpr ⟨by simpa [u] using (Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
        · intro hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [u] using (Finset.mem_product.mp hv).1⟩
  let F : LongCodePoint q R → ℝ :=
    fun β =>
      ρ ^ longCodeDegree (q := q) (R := R) β *
        ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
          (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2)
  let e : (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach ↪ LongCodePoint q R :=
    ⟨fun β => (β.1 : LongCodePoint q R), by
      intro a b hEq
      cases a with
      | mk a ha =>
          cases b with
          | mk b hb =>
              simp at hEq
              subst hEq
              rfl⟩
  have hmap : u.map e = t := by
    simpa [u] using filteredLowDegreeNonzero_map_eq (q := q) (R := R) d i
  calc
    Finset.sum
      (Finset.univ.filter
        (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
          ((v.1.1.1 : LongCodePoint q R) i) ≠ 0))
      (fun v =>
        ρ ^ longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2)
      =
    Finset.sum
      (u.product (Finset.univ : Finset (Fin 2)))
      (fun p =>
        ρ ^ longCodeDegree (q := q) (R := R) (p.1.1 : LongCodePoint q R) *
          (if p.2 = 0 then
            (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h p.1.1)) ^ 2
          else
            (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h p.1.1)) ^ 2)) := by
        rw [hs]
        refine Finset.sum_congr rfl ?_
        intro v hv
        simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianCoeff]
    _ = Finset.sum u
          (fun β =>
            Finset.sum (Finset.univ : Finset (Fin 2))
              (fun b =>
                if b = 0 then
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2
                else
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2)) := by
          simpa using
            (Finset.sum_product'
              u
              (Finset.univ : Finset (Fin 2))
              (fun β b =>
                if b = 0 then
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2
                else
                  ρ ^ longCodeDegree (q := q) (R := R) (β.1 : LongCodePoint q R) *
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β.1)) ^ 2))
    _ = Finset.sum u (fun β => F (β.1 : LongCodePoint q R)) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          simpa using sum_fin_two_weighted_re_im_sq (q := q) (R := R) ρ h (β.1 : LongCodePoint q R)
    _ = Finset.sum (u.map e) F := by
          symm
          exact u.sum_map e F
    _ = longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
          rw [hmap]
          simp [t, F, longCodeLowDegreeWeightedInfluence, Complex.normSq, pow_two]


/-- For `ρ ∈ [0, 1]`, the Gaussian noise stability of the `i`-block equals the low-degree
`ρ`-weighted influence `longCodeLowDegreeWeightedInfluence ρ d h i`. -/
theorem gaussianNoiseStability_longCodeCanonicalGaussianCoordBlock
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        ((v.1.1.1 : LongCodePoint q R) i) ≠ 0)
  let α :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
    fun v =>
      mooSingleCoordMultiIndex
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
        (longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))
  let c : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
    fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  have hrepr :
      longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h =
        mooFiniteHermiteSum
          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          s α c := by
    funext z
    simp [mooFiniteHermiteSum, s, α, c, longCodeCanonicalGaussianCoordBlock_eq_sum]
  rw [hrepr]
  have hinj : Set.InjOn α ↑s := by
    intro u hu v hv huv
    let eu := longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
    let ev := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v
    have hdeg_u : 0 < longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
      have hune : (u.1.1.1 : LongCodePoint q R) ≠ 0 := by
        intro huzero
        have hui : ((u.1.1.1 : LongCodePoint q R) i) ≠ 0 := (Finset.mem_filter.mp hu).2
        exact hui (by simp [huzero])
      exact longCodeDegree_pos_of_ne_zero' (q := q) (R := R) hune
    have hcoord : eu = ev := by
      by_contra hne
      have hleft : α u eu = α v eu := by
        simpa using congrArg (fun f => f eu) huv
      have hright_zero : α v eu = 0 := by
        simp [α, eu, ev, mooSingleCoordMultiIndex, hne]
      have hleft_val : α u eu = longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
        simp [α, eu, mooSingleCoordMultiIndex]
      rw [hleft_val, hright_zero] at hleft
      exact Nat.ne_of_gt hdeg_u hleft
    exact (longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hcoord
  have hstab :=
    gaussianNoiseStability_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (ι := longCodeCanonicalGaussianIndex (q := q) (R := R) d)
      ρ hρ s α c hinj
  have hcoeff :
      Finset.sum s
        (fun v =>
          ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) (α v) * c v ^ 2) =
        longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i := by
    simpa [s, α, c, multiDegree_mooSingleCoordMultiIndex] using
      (sum_weighted_sq_longCodeCanonicalGaussianCoordBlockCoeff_eq_influence
        (q := q) (R := R) ρ d i h)
  exact hstab.trans hcoeff

/-- The Gaussian `L²` mass (stability at `ρ = 1`) of the `i`-block equals the low-degree
influence `longCodeLowDegreeInfluence d h i`. -/
theorem gaussianNoiseStability_one_longCodeCanonicalGaussianCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        1
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
      =
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  simpa [longCodeLowDegreeWeightedInfluence, longCodeLowDegreeInfluence] using
    gaussianNoiseStability_longCodeCanonicalGaussianCoordBlock
      (q := q) (R := R) (ρ := 1) (by constructor <;> norm_num) d i h

end

end
end UniqueGames
