import Invariance.FKMW.SliceToCube.BinomialMixture
import Boolean.Cube.Parseval
open _root_.Finset

/-!
# Biased-cube expectations over blocks and groups of coordinates

`cubeMeanP n q g = ∑_x g x ∏ᵢ (q or 1-q)` is the expectation under the product measure `μ_q`.

* `cubeMeanP_prod_blocks`: on `Fin (m * b)` viewed as `m` blocks of `b` coordinates
  (`finProdFinEquiv`), a product of the same function of each block has expectation
  `(cubeMeanP b q h)^m`.
* `cubeMeanP_append`: `μ_q` on `Fin (a + b)` is the product of `μ_q` on `Fin a` and on `Fin b`.
* `cubeMeanP_hammingWeight`, `cubeMeanP_two_groups`: a function of the Hamming weights of one or two
  groups of coordinates has the binomial (double) sum as its expectation.
-/

namespace Invariance.FKMW

open scoped BigOperators

noncomputable section

section

section
open Boolean Slice Probability

/-- On `m` blocks of `b` coordinates, the `μ_q` expectation of the product of the same function `h`
of each block is `(cubeMeanP b q h)^m`. -/
theorem cubeMeanP_prod_blocks (m b : ℕ) (q : ℝ) (h : (Fin b → Bool) → ℝ) :
    cubeMeanP (m * b) q (fun x => ∏ j : Fin m, h (fun k => x (finProdFinEquiv (j, k)))) =
      cubeMeanP b q h ^ m := by
  classical
  unfold cubeMeanP
  let E : (Fin m → Fin b → Bool) ≃ (Fin (m * b) → Bool) :=
    (Equiv.curry (Fin m) (Fin b) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  have hE : ∀ (y : Fin m → Fin b → Bool) (j : Fin m) (k : Fin b),
      E y (finProdFinEquiv (j, k)) = y j k := by
    intro y j k
    simp [E, Equiv.arrowCongr_apply, Function.uncurry]
  have hEw : ∀ y : Fin m → Fin b → Bool,
      (∏ i : Fin (m * b), if E y i then q else 1 - q) =
        ∏ j : Fin m, ∏ k : Fin b, if y j k then q else 1 - q := by
    intro y
    rw [← Fintype.prod_prod_type' (fun j k => if y j k then q else 1 - q)]
    exact (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by rw [hE]).symm
  rw [← Fintype.sum_equiv E (fun y => ∏ j : Fin m, (h (y j) * ∏ k : Fin b, if y j k then q else 1 - q))
    _ (fun y => by
      simp only
      rw [hEw y, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      funext k
      rw [hE])]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (z : Fin b → Bool) =>
    h z * ∏ k : Fin b, if z k then q else 1 - q)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `μ_q` on `Fin (a + b)` is the product of `μ_q` on `Fin a` and `μ_q` on `Fin b`. -/
theorem cubeMeanP_append (a b : ℕ) (q : ℝ) (G : (Fin (a + b) → Bool) → ℝ) :
    cubeMeanP (a + b) q G =
      cubeMeanP a q (fun y => cubeMeanP b q (fun z => G (Fin.append y z))) := by
  classical
  unfold cubeMeanP
  rw [← Fintype.sum_equiv (Fin.appendEquiv a b)
    (fun yz => G (Fin.append yz.1 yz.2) * ∏ i, if Fin.append yz.1 yz.2 i then q else 1 - q) _
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- A function of the Hamming weight has the binomial sum as its `μ_q` expectation. -/
theorem cubeMeanP_hammingWeight (a : ℕ) (q : ℝ) (hq : 0 < q) (h : ℕ → ℝ) :
    cubeMeanP a q (fun y => h (hammingWeight y)) =
      ∑ k ∈ Finset.range (a + 1), binomWeight a q k * h k := by
  classical
  rw [cubeMeanP_eq_sum_binomWeight_sliceAvg a q hq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  unfold sliceAvgBool
  have hcard : Fintype.card (Slice a k) ≠ 0 := by
    rw [card_slice]; exact (Nat.choose_pos hka).ne'
  rw [dite_eq_left hka, dite_eq_right hcard]
  have hw : ∀ S : Slice a k, hammingWeight (fun i => decide (i ∈ S.1)) = k :=
    fun S => hammingWeight_sliceToBool S
  simp only [hw]
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Slice a k) : ℝ) ≠ 0 := by exact_mod_cast hcard
  field_simp

/-- A function of the Hamming weights of the first `a` and the last `b` coordinates has the
binomial double sum as its `μ_q` expectation. -/
theorem cubeMeanP_two_groups (a b : ℕ) (q : ℝ) (hq : 0 < q) (g : ℕ → ℕ → ℝ) :
    cubeMeanP (a + b) q (fun x =>
        g (hammingWeight (fun i : Fin a => x (Fin.castAdd b i)))
          (hammingWeight (fun i : Fin b => x (Fin.natAdd a i)))) =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        binomWeight a q i * binomWeight b q j * g i j := by
  classical
  rw [cubeMeanP_append]
  simp only [Fin.append_left, Fin.append_right]
  have hin : ∀ y : Fin a → Bool,
      cubeMeanP b q (fun z => g (hammingWeight y) (hammingWeight z)) =
        ∑ j ∈ Finset.range (b + 1), binomWeight b q j * g (hammingWeight y) j :=
    fun y => cubeMeanP_hammingWeight b q hq (g (hammingWeight y))
  simp only [hin]
  rw [cubeMeanP_hammingWeight a q hq
    (fun i => ∑ j ∈ Finset.range (b + 1), binomWeight b q j * g i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

end

end

end Invariance.FKMW
