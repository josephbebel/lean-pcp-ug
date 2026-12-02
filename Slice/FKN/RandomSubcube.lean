import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Probability.Average.Fubini
import Slice.PermAction
import Slice.Basic

/-!
# Random subcubes of the slice

This file proves the two uniformity statements behind the random-subcube argument of Lemma 4.3 in
Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean cube*. A uniformly random permutation `σ` of `Fin n`
matches the first `k` coordinates with the next `k` (the `r`th pair is
`(σ (castAdd r), σ (natAdd k r))`), and a Boolean word `x : Fin k → Bool` chooses one endpoint of
every matched pair. Then:

* `avg_randomSubcubeSlice`: the resulting `k`-set is uniformly distributed on the slice
  `Slice n k` when `(σ, x)` is uniform;
* `avg_randomMatchedPair`: each oriented matched pair is uniform among ordered pairs of distinct
  coordinates.

`sum_randomSubcubeSlice_eq_affine` writes a coordinate sum `∑_{j ∈ S} d j` over the random
`k`-set `S` as an affine function of `x`, with coefficients the differences of `d` across the
matched pairs.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

/-- A map between nonempty finite types preserves uniform averages when all its fibers have the
same cardinality. -/
theorem avg_comp_of_equicard_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (g : X → Y)
    (hfiber : ∀ y z, Fintype.card {x : X // g x = y} = Fintype.card {x : X // g x = z})
    (H : Y → ℝ) :
    Probability.avg (fun x => H (g x)) = Probability.avg H := by
  classical
  let y0 : Y := Classical.choice inferInstance
  let C : ℕ := Fintype.card {x : X // g x = y0}
  have hfiberC (y : Y) : Fintype.card {x : X // g x = y} = C := hfiber y y0
  have hcard : Fintype.card X = Fintype.card Y * C := by
    have hsigma := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
    rw [Fintype.card_sigma] at hsigma
    calc
      Fintype.card X = ∑ y : Y, Fintype.card {x : X // g x = y} := hsigma.symm
      _ = ∑ _y : Y, C := by
        apply Finset.sum_congr rfl
        intro y _
        exact hfiberC y
      _ = Fintype.card Y * C := by simp
  have hCpos : 0 < C := by
    have hXpos : 0 < Fintype.card X := Fintype.card_pos
    have hprod : 0 < Fintype.card Y * C := by rw [← hcard]; exact hXpos
    exact Nat.pos_of_mul_pos_left hprod
  have hsum : (∑ x : X, H (g x)) = (C : ℝ) * ∑ y : Y, H y := by
    rw [← Fintype.sum_fiberwise g (fun x => H (g x))]
    calc
      (∑ y : Y, ∑ x : {x : X // g x = y}, H (g x)) =
          ∑ y : Y, (C : ℝ) * H y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [show (∑ x : {x : X // g x = y}, H (g x)) =
            ∑ _x : {x : X // g x = y}, H y by
          apply Finset.sum_congr rfl
          intro x _
          rw [x.property]]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hfiberC]
      _ = (C : ℝ) * ∑ y : Y, H y := by rw [Finset.mul_sum]
  unfold Probability.avg
  rw [hsum, hcard, Nat.cast_mul]
  have hYne : (Fintype.card Y : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0)
  have hCne : (C : ℝ) ≠ 0 := by exact_mod_cast hCpos.ne'
  field_simp [hYne, hCne]

/-- Postcomposition by a permutation is an equivalence of the permutation type. -/
def permPostcompose {alpha : Type*} (tau : Equiv.Perm alpha) :
    Equiv.Perm alpha ≃ Equiv.Perm alpha where
  toFun sigma := sigma.trans tau
  invFun sigma := sigma.trans tau.symm
  left_inv sigma := by
    ext x
    simp
  right_inv sigma := by
    ext x
    simp

/-- The first endpoint of the `r`th matched pair. -/
def randomSubcubeLeftIndex {n k : ℕ} (hkn : k + k ≤ n) (r : Fin k) : Fin n :=
  Fin.castLE hkn (Fin.castAdd k r)

/-- The second endpoint of the `r`th matched pair. -/
def randomSubcubeRightIndex {n k : ℕ} (hkn : k + k ≤ n) (r : Fin k) : Fin n :=
  Fin.castLE hkn (Fin.natAdd k r)

theorem randomSubcubeLeftIndex_ne_rightIndex {n k : ℕ} (hkn : k + k ≤ n)
    (r s : Fin k) :
    randomSubcubeLeftIndex hkn r ≠ randomSubcubeRightIndex hkn s := by
  intro h
  have hval := congrArg Fin.val h
  simp [randomSubcubeLeftIndex, randomSubcubeRightIndex] at hval
  omega

/-- The chosen endpoint in each matched pair. -/
def randomSubcubeChosenEmbedding {n k : ℕ} (hkn : k + k ≤ n) (x : Fin k → Bool) :
    Fin k ↪ Fin n where
  toFun r := if x r then randomSubcubeLeftIndex hkn r else randomSubcubeRightIndex hkn r
  inj' := by
    intro r s hrs
    by_cases hr : x r <;> by_cases hs : x s
    · simp only [hr, hs, ite_true] at hrs
      apply Fin.ext
      have hval := congrArg Fin.val hrs
      simpa [randomSubcubeLeftIndex] using hval
    · simp only [hr, ite_true, hs] at hrs
      exact (randomSubcubeLeftIndex_ne_rightIndex hkn r s hrs).elim
    · simp only [hr, hs, ite_true] at hrs
      exact (randomSubcubeLeftIndex_ne_rightIndex hkn s r hrs.symm).elim
    · simp only [hr, hs] at hrs
      apply Fin.ext
      have hval := congrArg Fin.val hrs
      simpa [randomSubcubeRightIndex] using hval

/-- The slice point obtained by choosing one endpoint of every matched pair and then applying the
ambient permutation. -/
def randomSubcubeSlice {n k : ℕ} (hkn : k + k ≤ n) (sigma : Equiv.Perm (Fin n))
    (x : Fin k → Bool) : Slice n k :=
  ⟨Finset.univ.map ((randomSubcubeChosenEmbedding hkn x).trans sigma.toEmbedding), by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

@[simp] theorem randomSubcubeSlice_val {n k : ℕ} (hkn : k + k ≤ n)
    (sigma : Equiv.Perm (Fin n)) (x : Fin k → Bool) :
    (randomSubcubeSlice hkn sigma x).val =
      Finset.univ.map ((randomSubcubeChosenEmbedding hkn x).trans sigma.toEmbedding) := rfl

/-- Ordered pairs of distinct coordinates of `Fin n`. -/
abbrev DistinctPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The `r`th oriented edge in the matching supplied by `sigma`. -/
def randomMatchedPair {n k : ℕ} (hkn : k + k ≤ n) (sigma : Equiv.Perm (Fin n))
    (r : Fin k) : DistinctPair n :=
  ⟨(sigma (randomSubcubeLeftIndex hkn r), sigma (randomSubcubeRightIndex hkn r)), by
    intro h
    exact randomSubcubeLeftIndex_ne_rightIndex hkn r r (sigma.injective h)⟩

/-- Applying a permutation to both entries is an equivalence of ordered distinct pairs. -/
def permuteDistinctPair {n : ℕ} (tau : Equiv.Perm (Fin n)) :
    DistinctPair n ≃ DistinctPair n where
  toFun p := ⟨(tau p.val.1, tau p.val.2), fun h => p.property (tau.injective h)⟩
  invFun p :=
    ⟨(tau.symm p.val.1, tau.symm p.val.2), fun h => p.property (tau.symm.injective h)⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem randomMatchedPair_postcompose {n k : ℕ} (hkn : k + k ≤ n)
    (sigma tau : Equiv.Perm (Fin n)) (r : Fin k) :
    randomMatchedPair hkn (sigma.trans tau) r =
      permuteDistinctPair tau (randomMatchedPair hkn sigma r) := by
  apply Subtype.ext
  rfl

/-- A fixed edge of the random matching is uniform among ordered distinct coordinate pairs. -/
theorem avg_randomMatchedPair {n k : ℕ} (hkn : k + k ≤ n) (r : Fin k)
    (H : DistinctPair n → ℝ) :
    Probability.avg (fun sigma : Equiv.Perm (Fin n) => H (randomMatchedPair hkn sigma r)) =
      Probability.avg H := by
  classical
  let : Nonempty (DistinctPair n) := ⟨randomMatchedPair hkn (Equiv.refl _) r⟩
  apply avg_comp_of_equicard_fibers (fun sigma : Equiv.Perm (Fin n) =>
    randomMatchedPair hkn sigma r)
  intro y z
  let fy : Bool → Fin n := fun b => if b then y.val.1 else y.val.2
  let fz : Bool → Fin n := fun b => if b then z.val.1 else z.val.2
  have hfy : Function.Injective fy := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · simp [fy] at hab
      exact (y.property hab.symm).elim
    · simp [fy] at hab
      exact (y.property hab).elim
    · rfl
  have hfz : Function.Injective fz := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · simp [fz] at hab
      exact (z.property hab.symm).elim
    · simp [fz] at hab
      exact (z.property hab).elim
    · rfl
  obtain ⟨tau, htau⟩ := Equiv.Perm.exists_extending_pair fy fz hfy hfz
  have hyz : permuteDistinctPair tau y = z := by
    apply Subtype.ext
    change (tau y.val.1, tau y.val.2) = z.val
    exact Prod.ext (by simpa [fy, fz] using htau true)
      (by simpa [fy, fz] using htau false)
  let e := permPostcompose tau
  let efiber :
      {sigma : Equiv.Perm (Fin n) // randomMatchedPair hkn sigma r = y} ≃
        {sigma : Equiv.Perm (Fin n) // randomMatchedPair hkn sigma r = z} :=
    Equiv.subtypeEquiv e (fun sigma => by
      rw [show randomMatchedPair hkn (e sigma) r =
          permuteDistinctPair tau (randomMatchedPair hkn sigma r) by
        exact randomMatchedPair_postcompose hkn sigma tau r]
      rw [← hyz]
      exact (permuteDistinctPair tau).injective.eq_iff.symm)
  exact Fintype.card_congr efiber

/-- Averaging the complete matching sum gives `k` times the uniform ordered-pair average. -/
theorem avg_sum_randomMatchedPair {n k : ℕ} (hkn : k + k ≤ n)
    (H : DistinctPair n → ℝ) :
    Probability.avg (fun sigma : Equiv.Perm (Fin n) =>
      ∑ r : Fin k, H (randomMatchedPair hkn sigma r)) =
        (k : ℝ) * Probability.avg H := by
  rw [Probability.avg_sum_comm]
  simp_rw [avg_randomMatchedPair hkn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Permuting the ambient coordinates after constructing a random subcube permutes its slice
point by the same permutation. -/
theorem randomSubcubeSlice_postcompose {n k : ℕ} (hkn : k + k ≤ n)
    (sigma tau : Equiv.Perm (Fin n)) (x : Fin k → Bool) :
    randomSubcubeSlice hkn (sigma.trans tau) x =
      Slice.permOnSlice tau (randomSubcubeSlice hkn sigma x) := by
  apply Subtype.ext
  ext j
  simp only [randomSubcubeSlice_val, Finset.mem_map, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Slice.permOnSlice, Finset.mem_image, Subtype.coe_mk]
  constructor
  · rintro ⟨i, hi, hij⟩
    refine ⟨sigma ((randomSubcubeChosenEmbedding hkn x) i), ?_, hij⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, ⟨r, hr, hir⟩, hij⟩
    subst i
    exact ⟨r, hr, hij⟩

/-- The random-subcube point is uniform on the slice: averaging `H` over a uniform permutation
`σ` and a uniform word `x` gives the uniform average of `H` over `Slice n k`. -/
theorem avg_randomSubcubeSlice {n k : ℕ} (hkn : k + k ≤ n)
    (H : Slice n k → ℝ) :
    Probability.avg (fun sample : Equiv.Perm (Fin n) × (Fin k → Bool) =>
      H (randomSubcubeSlice hkn sample.1 sample.2)) = Probability.avg H := by
  classical
  let : Nonempty (Slice n k) := ⟨randomSubcubeSlice hkn (Equiv.refl _) (fun _ => false)⟩
  apply avg_comp_of_equicard_fibers (fun sample :
    Equiv.Perm (Fin n) × (Fin k → Bool) => randomSubcubeSlice hkn sample.1 sample.2)
  intro S T
  obtain ⟨tau, htau⟩ := Equiv.Perm.exists_map_finset_eq S.val T.val (by
    rw [S.property, T.property])
  have hST : Slice.permOnSlice tau S = T := by
    apply Subtype.ext
    change S.val.image tau = T.val
    rw [← htau]
    ext j
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
  let eSigma := permPostcompose tau
  let e : (Equiv.Perm (Fin n) × (Fin k → Bool)) ≃
      (Equiv.Perm (Fin n) × (Fin k → Bool)) := eSigma.prodCongr (Equiv.refl _)
  let efiber :
      {sample : Equiv.Perm (Fin n) × (Fin k → Bool) //
        randomSubcubeSlice hkn sample.1 sample.2 = S} ≃
      {sample : Equiv.Perm (Fin n) × (Fin k → Bool) //
        randomSubcubeSlice hkn sample.1 sample.2 = T} :=
    Equiv.subtypeEquiv e (fun sample => by
      rw [show randomSubcubeSlice hkn (e sample).1 (e sample).2 =
          Slice.permOnSlice tau (randomSubcubeSlice hkn sample.1 sample.2) by
        exact randomSubcubeSlice_postcompose hkn sample.1 tau sample.2]
      rw [← hST]
      constructor
      · exact fun h => congrArg (Slice.permOnSlice tau) h
      · intro h
        have := congrArg (Slice.permOnSlice tau.symm) h
        calc
          randomSubcubeSlice hkn sample.1 sample.2 =
              Slice.permOnSlice tau.symm
                (Slice.permOnSlice tau (randomSubcubeSlice hkn sample.1 sample.2)) :=
            (Slice.permOnSlice_inv tau _).symm
          _ = Slice.permOnSlice tau.symm (Slice.permOnSlice tau S) := this
          _ = S := Slice.permOnSlice_inv tau S)
  exact Fintype.card_congr efiber

/-- Iterated averaging over the random matching and its cube point is the uniform slice average. -/
theorem avg_avg_randomSubcubeSlice {n k : ℕ} (hkn : k + k ≤ n)
    (H : Slice n k → ℝ) :
    Probability.avg (fun sigma : Equiv.Perm (Fin n) =>
      Probability.avg (fun x : Fin k → Bool => H (randomSubcubeSlice hkn sigma x))) =
        Probability.avg H := by
  rw [← Probability.avg_prod_eq_avg_avg]
  exact avg_randomSubcubeSlice hkn H

/-- Summing a function over the selected slice point is the sum over the chosen matching
endpoints. -/
theorem sum_randomSubcubeSlice {n k : ℕ} (hkn : k + k ≤ n)
    (sigma : Equiv.Perm (Fin n)) (x : Fin k → Bool) (d : Fin n → ℝ) :
    ∑ j ∈ (randomSubcubeSlice hkn sigma x).val, d j =
      ∑ r : Fin k, d (sigma (randomSubcubeChosenEmbedding hkn x r)) := by
  unfold randomSubcubeSlice
  rw [Finset.sum_map]
  rfl

/-- The restriction of a coordinate sum to the random subcube has affine coefficients equal to
the oriented matching differences. -/
theorem sum_randomSubcubeSlice_eq_affine {n k : ℕ} (hkn : k + k ≤ n)
    (sigma : Equiv.Perm (Fin n)) (x : Fin k → Bool) (d : Fin n → ℝ) :
    ∑ j ∈ (randomSubcubeSlice hkn sigma x).val, d j =
      (∑ r : Fin k, d (sigma (randomSubcubeRightIndex hkn r))) +
        ∑ r : Fin k,
          (d (sigma (randomSubcubeLeftIndex hkn r)) -
            d (sigma (randomSubcubeRightIndex hkn r))) *
              if x r then 1 else 0 := by
  rw [sum_randomSubcubeSlice]
  unfold randomSubcubeChosenEmbedding
  calc
    (∑ r : Fin k,
        d (sigma (if x r then randomSubcubeLeftIndex hkn r else
          randomSubcubeRightIndex hkn r))) =
        ∑ r : Fin k,
          (d (sigma (randomSubcubeRightIndex hkn r)) +
            (d (sigma (randomSubcubeLeftIndex hkn r)) -
              d (sigma (randomSubcubeRightIndex hkn r))) * if x r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      cases hx : x r <;> simp
    _ = _ := by rw [Finset.sum_add_distrib]

end Slice.FKN
