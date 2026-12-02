import Gaussian.Linear.MultilinearParseval
import Slice.Harmonic.Polynomial.Dimension
import Boolean.Polynomial.Permute
import Slice.Fourier.ParsevalVariance
import Slice.Harmonic.Polynomial.Decomp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Finset

/-!
# Coefficients involving the last two coordinates

Combinatorics and coefficient identities for the last two coordinates of `Fin (n+2)`, used in the
Filmus–Mossel transposition induction for uniqueness of harmonic extensions
(`FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe`). The polynomial `bcLastTwo p`
records the difference between the coefficients of `p` at `S ∪ {last}` and `S ∪ {secondLast}`.
The file proves that it vanishes on `Slice n (r-1)` when `p` vanishes on `Slice (n+2) r`, that it
lowers the degree by one, and that it is harmonic when `p` is; and that `bcLastTwo p = 0` makes
`p` invariant under swapping the last two coordinates.
-/

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

namespace MultilinearPoly
open Boolean

open scoped BigOperators

/-! #### The `B - C` reduction on the last two coordinates

For `p : MultilinearPoly (n+2)` we define `bcLastTwo p : MultilinearPoly n` by

`(bcLastTwo p).coeff S = p.coeff (insert last (embed S)) - p.coeff (insert secondLast (embed S))`,

where `embed` maps `Fin n ↪ Fin (n+2)` into the first `n` coordinates, `secondLast` is `n`,
and `last` is `n+1`. It is the difference of the parts of `p` linear in each of the last two
coordinates.
-/

section BcLastTwo

open scoped BigOperators

/-- For `a ∉ s`, `p(1_{s ∪ {a}}) = p(1_s) + ∑_{U ⊆ s} c_{U ∪ {a}}`: the evaluation splits into the
terms not using `a` and those using `a`. -/
lemma eval_indicatorVec_insert_of_not_mem {N : ℕ} [DecidableEq (Fin N)]
    (p : MultilinearPoly N) (s : Finset (Fin N)) (a : Fin N) (ha : a ∉ s) :
    p.eval (indicatorVec (insert a s)) =
      p.eval (indicatorVec s) + ∑ U ∈ s.powerset, p.coeff (insert a U) := by
  classical
  -- Expand both evaluations via the subset-sum formula.
  have hIns : p.eval (indicatorVec (insert a s)) = ∑ U ∈ (insert a s).powerset, p.coeff U := by
    simpa using (MultilinearPoly.eval_indicatorVec (p := p) (S := insert a s))
  have hBase : p.eval (indicatorVec s) = ∑ U ∈ s.powerset, p.coeff U := by
    simpa using (MultilinearPoly.eval_indicatorVec (p := p) (S := s))
  -- Rewrite `(insert a s).powerset` as a disjoint union.
  have hpw : (insert a s).powerset = s.powerset ∪ Finset.image (insert a) s.powerset := by
    simpa using (Finset.powerset_insert (s := s) (a := a))
  have hdisj : Disjoint s.powerset (Finset.image (insert a) s.powerset) := by
    refine Finset.disjoint_left.2 ?_
    intro U hUs hUi
    -- `U ⊆ s` from `hUs`, so `a ∉ U`. But `U` is of the form `insert a V`, so `a ∈ U`.
    have hUsub : U ⊆ s := by
      simpa [Finset.mem_powerset] using hUs
    have haU : a ∉ U := fun haU => ha (hUsub haU)
    rcases Finset.mem_image.mp hUi with ⟨V, hV, rfl⟩
    exact haU (Finset.mem_insert_self a V)
  rw [hIns, hpw, Finset.sum_union hdisj]
  rw [hBase]
  -- Reindex the right summand (sum over an image) to a sum over `s.powerset`.
  have hinj :
      ∀ {U₁} (_hU₁ : U₁ ∈ s.powerset) {U₂} (_hU₂ : U₂ ∈ s.powerset),
        insert a U₁ = insert a U₂ → U₁ = U₂ := by
    intro U₁ hU₁ U₂ hU₂ hEq
    have haU₁ : a ∉ U₁ := by
      have : U₁ ⊆ s := by simpa [Finset.mem_powerset] using hU₁
      exact fun haU₁ => ha (this haU₁)
    have haU₂ : a ∉ U₂ := by
      have : U₂ ⊆ s := by simpa [Finset.mem_powerset] using hU₂
      exact fun haU₂ => ha (this haU₂)
    have : (insert a U₁).erase a = (insert a U₂).erase a := by simp [hEq]
    simpa [Finset.erase_insert haU₁, Finset.erase_insert haU₂] using this
  have hsum_image :
      (∑ U ∈ Finset.image (insert a) s.powerset, p.coeff U) =
        ∑ U ∈ s.powerset, p.coeff (insert a U) := by
    refine (Finset.sum_image (f := fun U : Finset (Fin N) => p.coeff U)
      (s := s.powerset) (g := fun U => insert a U) ?_) |>.trans ?_
    · intro U₁ hU₁ U₂ hU₂ hEq
      exact hinj hU₁ hU₂ hEq
    · simp
  simp [hsum_image]

/-- Embed `Fin n` into `Fin (n+2)` using two successive `castSucc`s. -/
def castSucc2Emb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  (Fin.castSuccEmb (n := n)).trans (Fin.castSuccEmb (n := n + 1))

@[simp] lemma castSucc2Emb_apply (n : ℕ) (i : Fin n) :
    castSucc2Emb n i = Fin.castSucc (Fin.castSucc i) := rfl

/-- The second-to-last coordinate in `Fin (n+2)` (value `n`). -/
def secondLast (n : ℕ) : Fin (n + 2) :=
  Fin.castSucc (Fin.last n)

/-- The last coordinate in `Fin (n+2)` (value `n+1`). -/
def last (n : ℕ) : Fin (n + 2) :=
  Fin.last (n + 1)

lemma castSucc2Emb_ne_secondLast (n : ℕ) (i : Fin n) :
    castSucc2Emb n i ≠ secondLast n := by
  -- `castSucc2Emb n i` is strictly less than `secondLast n`, hence not equal.
  refine ne_of_lt ?_
  have : (Fin.castSucc i : Fin (n + 1)) < Fin.last n := Fin.castSucc_lt_last i
  simp [castSucc2Emb_apply, secondLast]

lemma castSucc2Emb_ne_last (n : ℕ) (i : Fin n) :
    castSucc2Emb n i ≠ last n := by
  refine ne_of_lt ?_
  simp [castSucc2Emb_apply, last]

lemma secondLast_ne_last (n : ℕ) : secondLast n ≠ last n := by
  -- Values are `n` and `n+1`.
  intro h
  have : (secondLast n).1 = (last n).1 := by simp [h]
  simp [secondLast, last] at this

lemma exists_castSucc2Emb_eq_of_ne_last_two (n : ℕ) (x : Fin (n + 2))
    (hx₁ : x ≠ secondLast n) (hx₂ : x ≠ last n) :
    ∃ i : Fin n, castSucc2Emb n i = x := by
  classical
  have hxval_ne_n : x.1 ≠ n := by
    intro h
    apply hx₁
    ext
    simp [secondLast, h]
  have hxval_ne_np1 : x.1 ≠ n + 1 := by
    intro h
    apply hx₂
    ext
    simp [last, h]
  have hxlt : x.1 < n := by
    have : x.1 < n + 2 := x.2
    omega
  refine ⟨⟨x.1, hxlt⟩, ?_⟩
  ext
  simp [castSucc2Emb_apply]

/-- Map a finset of `Fin n` into `Fin (n+2)` using `castSucc2Emb`. -/
noncomputable def castSucc2Finset (n : ℕ) (S : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  S.map (castSucc2Emb n)

@[simp] lemma castSucc2Finset_insert (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    castSucc2Finset n (insert i S) = insert (castSucc2Emb n i) (castSucc2Finset n S) := by
  classical
  simp [castSucc2Finset]

/-- Membership in `castSucc2Finset n univ` means “not one of the last two coordinates”. -/
lemma mem_castSucc2Finset_univ_iff (n : ℕ) [DecidableEq (Fin (n + 2))] (x : Fin (n + 2)) :
    x ∈ castSucc2Finset n (Finset.univ : Finset (Fin n)) ↔
      x ≠ secondLast n ∧ x ≠ last n := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_map.1 hx with ⟨i, _hi, rfl⟩
    exact ⟨castSucc2Emb_ne_secondLast n i, castSucc2Emb_ne_last n i⟩
  · rintro ⟨hx₁, hx₂⟩
    rcases exists_castSucc2Emb_eq_of_ne_last_two n x hx₁ hx₂ with ⟨i, rfl⟩
    exact Finset.mem_map.2 ⟨i, by simp, rfl⟩

/-- Drop from `Fin (n+2)` to `Fin n` by taking the preimage of `castSucc2Emb`. -/
noncomputable def dropCastSucc2 (n : ℕ) (U : Finset (Fin (n + 2))) : Finset (Fin n) :=
  U.preimage (castSucc2Emb n)
    ((castSucc2Emb n).injective.injOn (s := (castSucc2Emb n ⁻¹' (↑U : Set (Fin (n + 2))))))

lemma mem_dropCastSucc2 {n : ℕ} (U : Finset (Fin (n + 2))) (i : Fin n) :
    i ∈ dropCastSucc2 n U ↔ (castSucc2Emb n i : Fin (n + 2)) ∈ U := by
  classical
  simp [dropCastSucc2]

lemma castSucc2Finset_dropCastSucc2_eq_of_subset {n : ℕ} (T : Finset (Fin n))
    (U : Finset (Fin (n + 2))) (hU : U ⊆ castSucc2Finset n T) :
    castSucc2Finset n (dropCastSucc2 n U) = U := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.1 hx with ⟨i, hi, rfl⟩
    -- `i ∈ dropCastSucc2` means its image is in `U`.
    exact (mem_dropCastSucc2 (n := n) (U := U) i).1 hi
  · intro hxU
    -- Since `U ⊆ castSucc2Finset n T`, `x` is in the range of `castSucc2Emb n`.
    have hxBase : x ∈ castSucc2Finset n T := hU hxU
    rcases Finset.mem_map.1 hxBase with ⟨i, _hiT, rfl⟩
    have hiU : (castSucc2Emb n i : Fin (n + 2)) ∈ U := by simpa using hxU
    have hidrop : i ∈ dropCastSucc2 n U := (mem_dropCastSucc2 (n := n) (U := U) i).2 hiU
    exact Finset.mem_map.2 ⟨i, hidrop, rfl⟩

lemma dropCastSucc2_subset_of_subset {n : ℕ} (T : Finset (Fin n))
    (U : Finset (Fin (n + 2))) (hU : U ⊆ castSucc2Finset n T) :
    dropCastSucc2 n U ⊆ T := by
  classical
  intro i hi
  have hiU : (castSucc2Emb n i : Fin (n + 2)) ∈ U :=
    (mem_dropCastSucc2 (n := n) (U := U) i).1 hi
  have hiBase : (castSucc2Emb n i : Fin (n + 2)) ∈ castSucc2Finset n T := hU hiU
  rcases Finset.mem_map.1 hiBase with ⟨j, hjT, hjEq⟩
  have : j = i := (castSucc2Emb n).injective (by simpa [castSucc2Finset] using hjEq)
  simpa [this] using hjT

lemma powerset_castSucc2Finset_eq_image {n : ℕ} (T : Finset (Fin n)) :
    (castSucc2Finset n T).powerset = Finset.image (castSucc2Finset n) T.powerset := by
  classical
  ext U
  constructor
  · intro hU
    have hUsub : U ⊆ castSucc2Finset n T := by
      simpa [Finset.mem_powerset] using hU
    refine Finset.mem_image.2 ?_
    refine ⟨dropCastSucc2 n U, ?_, ?_⟩
    · -- `dropCastSucc2 n U ⊆ T`.
      have : dropCastSucc2 n U ⊆ T := dropCastSucc2_subset_of_subset (n := n) T U hUsub
      simpa [Finset.mem_powerset] using this
    · exact castSucc2Finset_dropCastSucc2_eq_of_subset (n := n) (T := T) (U := U) hUsub
  · intro hU
    rcases Finset.mem_image.mp hU with ⟨U0, hU0, rfl⟩
    -- If `U0 ⊆ T`, then `castSucc2Finset n U0 ⊆ castSucc2Finset n T`.
    have hU0sub : U0 ⊆ T := by
      simpa [Finset.mem_powerset] using hU0
    have hmap : castSucc2Finset n U0 ⊆ castSucc2Finset n T := by
      intro x hx
      rcases Finset.mem_map.1 hx with ⟨i, hiU0, rfl⟩
      exact Finset.mem_map.2 ⟨i, hU0sub hiU0, rfl⟩
    simpa [Finset.mem_powerset] using hmap

lemma secondLast_not_mem_castSucc2Finset (n : ℕ) (S : Finset (Fin n)) :
    secondLast n ∉ castSucc2Finset n S := by
  classical
  intro hmem
  rcases Finset.mem_map.1 hmem with ⟨i, hi, hEq⟩
  exact castSucc2Emb_ne_secondLast n i (by simpa [castSucc2Finset] using hEq)

lemma last_not_mem_castSucc2Finset (n : ℕ) (S : Finset (Fin n)) :
    last n ∉ castSucc2Finset n S := by
  classical
  intro hmem
  rcases Finset.mem_map.1 hmem with ⟨i, hi, hEq⟩
  exact castSucc2Emb_ne_last n i (by simpa [castSucc2Finset] using hEq)

lemma card_castSucc2Finset (n : ℕ) (S : Finset (Fin n)) :
    (castSucc2Finset n S).card = S.card := by
  classical
  simp [castSucc2Finset]

/-- Split a sum over `Fin (n+2)` into the first `n` coordinates plus the last two. -/
lemma sum_univ_add_two {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (n + 2) → M) :
    (∑ a : Fin (n + 2), f a) =
      (∑ i : Fin n, f (castSucc2Emb n i)) + f (secondLast n) + f (last n) := by
  classical
  -- Peel off the last coordinate.
  have h1 := (Fin.sum_univ_castSucc (n := n + 1) (f := f))
  -- Peel off the second-to-last coordinate inside the castSucc-sum.
  have h2 :=
    (Fin.sum_univ_castSucc (n := n) (f := fun a : Fin (n + 1) => f a.castSucc))
  calc
    (∑ a : Fin (n + 2), f a)
        = (∑ a : Fin (n + 1), f a.castSucc) + f (Fin.last (n + 1)) := by
            simpa using h1
    _ = ((∑ i : Fin n, f (i.castSucc.castSucc)) + f ((Fin.last n).castSucc)) + f (Fin.last (n + 1)) := by
          simpa [add_assoc] using congrArg (fun t => t + f (Fin.last (n + 1))) h2
    _ = (∑ i : Fin n, f (castSucc2Emb n i)) + f (secondLast n) + f (last n) := by
          simp [castSucc2Emb_apply, secondLast, last, add_left_comm, add_comm]

/-- The “`B - C`” polynomial on `Fin n`: its coefficient at `S` is
`p.coeff (S ∪ {last}) - p.coeff (S ∪ {secondLast})`, with `S` embedded in the first `n`
coordinates. -/
noncomputable def bcLastTwo (n : ℕ) [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) : MultilinearPoly n :=
  ⟨fun S =>
      p.coeff (insert (last n) (castSucc2Finset n S)) -
        p.coeff (insert (secondLast n) (castSucc2Finset n S))⟩

@[simp] lemma bcLastTwo_coeff (n : ℕ) [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) (S : Finset (Fin n)) :
    (bcLastTwo n p).coeff S =
      p.coeff (insert (last n) (castSucc2Finset n S)) -
        p.coeff (insert (secondLast n) (castSucc2Finset n S)) := rfl

/-- If `bcLastTwo n p = 0`, the coefficients of `p` at `S ∪ {last}` and `S ∪ {secondLast}` agree. -/
lemma coeff_insert_last_eq_coeff_insert_secondLast_of_bcLastTwo_eq_zero
    (n : ℕ) [DecidableEq (Fin (n + 2))] (p : MultilinearPoly (n + 2))
    (hbc : bcLastTwo n p = 0) (S : Finset (Fin n)) :
    p.coeff (insert (last n) (castSucc2Finset n S)) =
      p.coeff (insert (secondLast n) (castSucc2Finset n S)) := by
  classical
  have h := congrArg (fun q : MultilinearPoly n => q.coeff S) hbc
  have hz : (0 : MultilinearPoly n).coeff S = 0 := by simp
  have : p.coeff (insert (last n) (castSucc2Finset n S)) -
        p.coeff (insert (secondLast n) (castSucc2Finset n S)) = 0 := by
    simpa [bcLastTwo_coeff, hz] using h
  linarith

/-- If `bcLastTwo n p = 0`, then `p` is invariant under the transposition of the last two
coordinates. -/
lemma permute_swap_last_two_of_bcLastTwo_eq_zero (n : ℕ) [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) (hbc : bcLastTwo n p = 0) :
    MultilinearPoly.permute (Equiv.swap (secondLast n) (last n)) p = p := by
  classical
  -- Align `DecidableEq` instances so `Finset.image` doesn't get stuck on instance mismatch.
  have hinst : (inferInstance : DecidableEq (Fin (n + 2))) = instDecidableEqFin (n + 2) := by
    exact Subsingleton.elim _ _
  cases hinst
  ext A
  simp only [MultilinearPoly.coeff_permute]
  -- Swapping is an involution.
  have hswap : (Equiv.swap (secondLast n) (last n)).symm = Equiv.swap (secondLast n) (last n) := by
    ext x
    simp
  -- Case analysis on whether `A` contains the last two coordinates.
  by_cases hL : last n ∈ A
  · by_cases hS : secondLast n ∈ A
    · -- If both are in `A`, then swapping fixes `A`.
      have himage : A.image (Equiv.swap (secondLast n) (last n)) = A := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
          -- If `y` is one of the swapped elements, the image is the other which is still in `A`;
          -- otherwise the swap fixes it.
          by_cases hy1 : y = secondLast n
          · subst hy1
            simpa using hL
          by_cases hy2 : y = last n
          · subst hy2
            simpa using hS
          · simpa [Equiv.swap_apply_of_ne_of_ne hy1 hy2] using hyA
        · intro hxA
          -- Every element of `A` is in the image since swap is bijective.
          refine Finset.mem_image.mpr ?_
          refine ⟨Equiv.swap (secondLast n) (last n) x, ?_, ?_⟩
          · -- Membership is preserved by swap because both swapped elements are in `A`.
            by_cases hx1 : x = secondLast n
            · subst hx1
              simpa using hL
            by_cases hx2 : x = last n
            · subst hx2
              simpa using hS
            · simpa [Equiv.swap_apply_of_ne_of_ne hx1 hx2] using hxA
          · simp
      simpa [hswap] using congrArg (fun s : Finset (Fin (n + 2)) => p.coeff s) himage
    · -- If `last ∈ A` and `secondLast ∉ A`, use the `bcLastTwo` coefficient equality.
      let base : Finset (Fin (n + 2)) := A.erase (last n)
      have hbaseS : secondLast n ∉ base := by
        intro hmem
        have : secondLast n ≠ last n ∧ secondLast n ∈ A := by
          simpa [base, Finset.mem_erase] using hmem
        exact hS this.2
      have hbaseL : last n ∉ base := by simp [base]
      have hAeq : insert (last n) base = A := by
        simpa [base] using (Finset.insert_erase hL)
      have hbase_sub : base ⊆ castSucc2Finset n (Finset.univ : Finset (Fin n)) := by
        intro x hx
        have hxA' : x ≠ last n ∧ x ∈ A := by
          simpa [base, Finset.mem_erase] using hx
        have hxA : x ∈ A := hxA'.2
        have hx_neL : x ≠ last n := by
          intro h
          subst h
          exact hbaseL hx
        have hx_neS : x ≠ secondLast n := by
          intro h
          subst h
          exact hbaseS (by simpa [base] using hx)
        exact (mem_castSucc2Finset_univ_iff (n := n) (x := x)).2 ⟨hx_neS, hx_neL⟩
      -- Express `base` as `castSucc2Finset` of a finset in `Fin n`.
      have hbase_repr :
          castSucc2Finset n (dropCastSucc2 n base) = base := by
        exact castSucc2Finset_dropCastSucc2_eq_of_subset (n := n)
          (T := (Finset.univ : Finset (Fin n))) (U := base) hbase_sub
      -- The swapped image of `A` is `insert secondLast base`.
      have himage :
          A.image (Equiv.swap (secondLast n) (last n)) =
            insert (secondLast n) base := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
          by_cases hy : y = last n
          · subst hy
            simp [base, hS]
          · have hy_neS : y ≠ secondLast n := by
              intro h
              subst h
              exact hS hyA
            have : y ∈ base := by
              simpa [base, Finset.mem_erase, hy] using hyA
            simp [Equiv.swap_apply_of_ne_of_ne hy_neS hy, this, base]
        · intro hx
          -- Backward direction: produce a preimage in `A`.
          rcases Finset.mem_insert.mp hx with hx | hx
          · -- x = secondLast: preimage is last.
            subst hx
            refine Finset.mem_image.mpr ?_
            refine ⟨last n, hL, ?_⟩
            simp
          · -- x ∈ base: preimage is itself (fixed by swap).
            refine Finset.mem_image.mpr ?_
            have hxA : x ∈ A := by
              have : x ≠ last n ∧ x ∈ A := by
                simpa [base, Finset.mem_erase] using hx
              exact this.2
            refine ⟨x, hxA, ?_⟩
            have hx_neL : x ≠ last n := by
              intro h
              subst h
              exact (by simp [base] at hx)
            have hx_neS : x ≠ secondLast n := by
              intro h
              subst h
              exact hbaseS (by simpa [base] using hx)
            simp [Equiv.swap_apply_of_ne_of_ne hx_neS hx_neL]
      -- The left coefficient is `p.coeff (insert secondLast base)`, the right one
      -- `p.coeff (insert last base)`; they agree since `bcLastTwo n p = 0`.
      have hcoeff :=
        coeff_insert_last_eq_coeff_insert_secondLast_of_bcLastTwo_eq_zero (n := n) p hbc
          (dropCastSucc2 n base)
      have hcoeff' :
          p.coeff (insert (last n) base) = p.coeff (insert (secondLast n) base) := by
        simpa [hbase_repr] using hcoeff
      simpa [hswap, himage, hAeq] using hcoeff'.symm
  · -- `last ∉ A`.
    by_cases hS : secondLast n ∈ A
    · -- If `secondLast ∈ A` and `last ∉ A`, the same argument applies by symmetry.
      let base : Finset (Fin (n + 2)) := A.erase (secondLast n)
      have hbaseL : last n ∉ base := by
        intro hmem
        have : last n ≠ secondLast n ∧ last n ∈ A := by
          simpa [base, Finset.mem_erase] using hmem
        exact hL this.2
      have hbaseS : secondLast n ∉ base := by simp [base]
      have hAeq : insert (secondLast n) base = A := by
        simpa [base] using (Finset.insert_erase hS)
      have hbase_sub : base ⊆ castSucc2Finset n (Finset.univ : Finset (Fin n)) := by
        intro x hx
        have hxA' : x ≠ secondLast n ∧ x ∈ A := by
          simpa [base, Finset.mem_erase] using hx
        have hxA : x ∈ A := hxA'.2
        have hx_neS : x ≠ secondLast n := by
          intro h
          subst h
          exact hbaseS hx
        have hx_neL : x ≠ last n := by
          intro h
          subst h
          exact hbaseL (by simpa [base] using hx)
        exact (mem_castSucc2Finset_univ_iff (n := n) (x := x)).2 ⟨hx_neS, hx_neL⟩
      have hbase_repr :
          castSucc2Finset n (dropCastSucc2 n base) = base := by
        exact castSucc2Finset_dropCastSucc2_eq_of_subset (n := n)
          (T := (Finset.univ : Finset (Fin n))) (U := base) hbase_sub
      have himage :
          A.image (Equiv.swap (secondLast n) (last n)) =
            insert (last n) base := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
          by_cases hy : y = secondLast n
          · subst hy
            simp [base, hL]
          · have hy_neL : y ≠ last n := by
              intro h
              subst h
              exact hL hyA
            have : y ∈ base := by
              simpa [base, Finset.mem_erase, hy] using hyA
            simp [Equiv.swap_apply_of_ne_of_ne hy hy_neL, this, base]
        · intro hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · subst hx
            refine Finset.mem_image.mpr ?_
            refine ⟨secondLast n, hS, ?_⟩
            simp
          · refine Finset.mem_image.mpr ?_
            have hxA : x ∈ A := by
              have : x ≠ secondLast n ∧ x ∈ A := by
                simpa [base, Finset.mem_erase] using hx
              exact this.2
            refine ⟨x, hxA, ?_⟩
            have hx_neS : x ≠ secondLast n := by
              intro h
              subst h
              exact (by simp [base] at hx)
            have hx_neL : x ≠ last n := by
              intro h
              subst h
              exact hbaseL (by simpa [base] using hx)
            simp [Equiv.swap_apply_of_ne_of_ne hx_neS hx_neL]
      have hcoeff :=
        coeff_insert_last_eq_coeff_insert_secondLast_of_bcLastTwo_eq_zero (n := n) p hbc
          (dropCastSucc2 n base)
      have hcoeff' :
          p.coeff (insert (last n) base) = p.coeff (insert (secondLast n) base) := by
        simpa [hbase_repr] using hcoeff
      simpa [hswap, himage, hAeq] using hcoeff'
    · -- If neither is in `A`, then swapping fixes `A`.
      have himage : A.image (Equiv.swap (secondLast n) (last n)) = A := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
          have hy1 : y ≠ secondLast n := by
            intro h; subst h; exact hS hyA
          have hy2 : y ≠ last n := by
            intro h; subst h; exact hL hyA
          simpa [Equiv.swap_apply_of_ne_of_ne hy1 hy2] using hyA
        · intro hxA
          refine Finset.mem_image.mpr ?_
          refine ⟨x, hxA, ?_⟩
          have hx1 : x ≠ secondLast n := by
            intro h; subst h; exact hS hxA
          have hx2 : x ≠ last n := by
            intro h; subst h; exact hL hxA
          simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      simpa [hswap] using congrArg (fun s : Finset (Fin (n + 2)) => p.coeff s) himage

/-- Membership in `castSucc2Finset` is equivalent to membership in the source finset. -/
lemma castSucc2Emb_mem_castSucc2Finset_iff (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    castSucc2Emb n i ∈ castSucc2Finset n S ↔ i ∈ S := by
  classical
  constructor
  · intro hmem
    rcases Finset.mem_map.1 hmem with ⟨j, hjS, hjEq⟩
    have hj : j = i := (castSucc2Emb n).injective (by simpa [castSucc2Finset] using hjEq)
    simpa [hj] using hjS
  · intro hi
    exact Finset.mem_map.2 ⟨i, hi, rfl⟩

/-- Reindex sums over subsets of `castSucc2Finset n T` back to subsets of `T`. -/
lemma sum_powerset_castSucc2Finset {n : ℕ} [DecidableEq (Fin (n + 2))]
    (T : Finset (Fin n)) (F : Finset (Fin (n + 2)) → ℝ) :
    (∑ U ∈ (castSucc2Finset n T).powerset, F U) =
      ∑ U ∈ T.powerset, F (castSucc2Finset n U) := by
  classical
  -- Align `DecidableEq` instances used by `Finset.image`.
  have hinst :
      (inferInstance : DecidableEq (Fin (n + 2))) = instDecidableEqFin (n + 2) := by
    exact Subsingleton.elim _ _
  cases hinst
  rw [powerset_castSucc2Finset_eq_image (n := n) (T := T)]
  -- `castSucc2Finset` is injective (already on all finsets, hence on `T.powerset`).
  have hinj : Set.InjOn (castSucc2Finset n) (↑(T.powerset) : Set (Finset (Fin n))) := by
    intro U₁ _ U₂ _ hEq
    ext i
    have hmem :
        castSucc2Emb n i ∈ castSucc2Finset n U₁ ↔ castSucc2Emb n i ∈ castSucc2Finset n U₂ := by
      simp [hEq]
    -- Transport membership back along `castSucc2Emb`.
    exact
      (castSucc2Emb_mem_castSucc2Finset_iff n U₁ i).symm.trans
        (hmem.trans (castSucc2Emb_mem_castSucc2Finset_iff n U₂ i))
  simpa using
    (Finset.sum_image (f := fun U : Finset (Fin (n + 2)) => F U)
      (s := T.powerset) (g := castSucc2Finset n) hinj)

/-- `bcLastTwo` evaluated at the indicator of `T` is `p(1_{T ∪ {last}}) - p(1_{T ∪ {secondLast}})`,
the difference of evaluating `p` where the last two coordinates are `(0,1)` and `(1,0)`. -/
lemma bcLastTwo_eval_indicatorVec {n : ℕ} [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) (T : Finset (Fin n)) :
    (bcLastTwo n p).eval (indicatorVec T) =
      p.eval (indicatorVec (insert (last n) (castSucc2Finset n T))) -
        p.eval (indicatorVec (insert (secondLast n) (castSucc2Finset n T))) := by
  classical
  set base : Finset (Fin (n + 2)) := castSucc2Finset n T
  have hlast : last n ∉ base := by
    simpa [base] using last_not_mem_castSucc2Finset n T
  have hsecond : secondLast n ∉ base := by
    simpa [base] using secondLast_not_mem_castSucc2Finset n T
  -- Expand `bcLastTwo` on `indicatorVec T` as a subset sum and split it into the two pieces.
  have hbc :
      (bcLastTwo n p).eval (indicatorVec T) =
        (∑ U ∈ T.powerset, p.coeff (insert (last n) (castSucc2Finset n U))) -
          ∑ U ∈ T.powerset, p.coeff (insert (secondLast n) (castSucc2Finset n U)) := by
    simp [MultilinearPoly.eval_indicatorVec, bcLastTwo_coeff, Finset.sum_sub_distrib]
  have hlast_eval :
      p.eval (indicatorVec (insert (last n) base)) =
        p.eval (indicatorVec base) + ∑ U ∈ base.powerset, p.coeff (insert (last n) U) := by
    simpa [base] using (eval_indicatorVec_insert_of_not_mem (p := p) (s := base) (a := last n) hlast)
  have hsecond_eval :
      p.eval (indicatorVec (insert (secondLast n) base)) =
        p.eval (indicatorVec base) + ∑ U ∈ base.powerset, p.coeff (insert (secondLast n) U) := by
    simpa [base] using
      (eval_indicatorVec_insert_of_not_mem (p := p) (s := base) (a := secondLast n) hsecond)
  -- Subtracting cancels the `p.eval (indicatorVec base)` term.
  have hdiff :
      p.eval (indicatorVec (insert (last n) base)) -
          p.eval (indicatorVec (insert (secondLast n) base)) =
        (∑ U ∈ base.powerset, p.coeff (insert (last n) U)) -
          (∑ U ∈ base.powerset, p.coeff (insert (secondLast n) U)) := by
    linarith [hlast_eval, hsecond_eval]
  -- Reindex the `base.powerset` sums back to `T.powerset`.
  have hsum_last :
      (∑ U ∈ base.powerset, p.coeff (insert (last n) U)) =
        ∑ U ∈ T.powerset, p.coeff (insert (last n) (castSucc2Finset n U)) := by
    simpa [base] using (sum_powerset_castSucc2Finset (n := n) (T := T)
      (F := fun U : Finset (Fin (n + 2)) => p.coeff (insert (last n) U)))
  have hsum_second :
      (∑ U ∈ base.powerset, p.coeff (insert (secondLast n) U)) =
        ∑ U ∈ T.powerset, p.coeff (insert (secondLast n) (castSucc2Finset n U)) := by
    simpa [base] using (sum_powerset_castSucc2Finset (n := n) (T := T)
      (F := fun U : Finset (Fin (n + 2)) => p.coeff (insert (secondLast n) U)))
  rw [hbc]
  have :
      p.eval (indicatorVec (insert (last n) base)) -
          p.eval (indicatorVec (insert (secondLast n) base)) =
        (∑ U ∈ T.powerset, p.coeff (insert (last n) (castSucc2Finset n U))) -
          ∑ U ∈ T.powerset, p.coeff (insert (secondLast n) (castSucc2Finset n U)) := by
    simpa [hsum_last, hsum_second] using hdiff
  simpa [base] using this.symm

/-- The point `T ∪ {last}` of `Slice (n+2) r`, for `T : Slice n (r-1)` embedded in the first `n`
coordinates. -/
noncomputable def liftSliceLast {n r : ℕ} [DecidableEq (Fin (n + 2))] (hr : 0 < r)
    (T : Slice n (r - 1)) : Slice (n + 2) r := by
  classical
  refine ⟨insert (last n) (castSucc2Finset n T.1), ?_⟩
  have hlast : last n ∉ castSucc2Finset n T.1 := last_not_mem_castSucc2Finset n T.1
  have hcard : (castSucc2Finset n T.1).card = r - 1 := by
    simpa [T.property] using (card_castSucc2Finset (n := n) T.1)
  -- Card(insert last base) = card(base)+1 = (r-1)+1 = r.
  calc
    (insert (last n) (castSucc2Finset n T.1)).card
        = (castSucc2Finset n T.1).card + 1 := Finset.card_insert_of_notMem hlast
    _ = (r - 1) + 1 := by simp [hcard]
    _ = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr)

/-- The point `T ∪ {secondLast}` of `Slice (n+2) r`, for `T : Slice n (r-1)` embedded in the first
`n` coordinates. -/
noncomputable def liftSliceSecondLast {n r : ℕ} [DecidableEq (Fin (n + 2))] (hr : 0 < r)
    (T : Slice n (r - 1)) : Slice (n + 2) r := by
  classical
  refine ⟨insert (secondLast n) (castSucc2Finset n T.1), ?_⟩
  have hsecond : secondLast n ∉ castSucc2Finset n T.1 := secondLast_not_mem_castSucc2Finset n T.1
  have hcard : (castSucc2Finset n T.1).card = r - 1 := by
    simpa [T.property] using (card_castSucc2Finset (n := n) T.1)
  calc
    (insert (secondLast n) (castSucc2Finset n T.1)).card
        = (castSucc2Finset n T.1).card + 1 := Finset.card_insert_of_notMem hsecond
    _ = (r - 1) + 1 := by simp [hcard]
    _ = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr)

/-- If `p` vanishes on `Slice (n+2) r`, then `bcLastTwo n p` vanishes on `Slice n (r-1)`. -/
lemma restrictSlice_bcLastTwo_eq_zero_of_restrictSlice_eq_zero {n r : ℕ}
    [DecidableEq (Fin (n + 2))] (hr : 0 < r) (p : MultilinearPoly (n + 2))
    (hp : restrictSlice (n := n + 2) (r := r) p = 0) :
    restrictSlice (n := n) (r := r - 1) (bcLastTwo n p) = 0 := by
  classical
  ext T
  -- Evaluate `p` on the two lifted slice points.
  have hlast0 :
      p.eval (indicatorVec (insert (last n) (castSucc2Finset n T.1))) = 0 := by
    have : restrictSlice (n := n + 2) (r := r) p (liftSliceLast (n := n) (r := r) hr T) = 0 := by
      simp [hp]
    simpa [restrictSlice, liftSliceLast] using this
  have hsecond0 :
      p.eval (indicatorVec (insert (secondLast n) (castSucc2Finset n T.1))) = 0 := by
    have : restrictSlice (n := n + 2) (r := r) p (liftSliceSecondLast (n := n) (r := r) hr T) = 0 := by
      simp [hp]
    simpa [restrictSlice, liftSliceSecondLast] using this
  have := bcLastTwo_eval_indicatorVec (n := n) (p := p) (T := T.1)
  simpa [restrictSlice, hlast0, hsecond0] using this

/-- If `p` has degree at most `d + 1`, then `bcLastTwo n p` has degree at most `d`. -/
lemma hasDegreeAtMost_bcLastTwo {n d : ℕ} [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) (hp : p.hasDegreeAtMost (d + 1)) :
    (bcLastTwo n p).hasDegreeAtMost d := by
  classical
  intro S hcard
  have hlast : last n ∉ castSucc2Finset n S := last_not_mem_castSucc2Finset n S
  have hsecond : secondLast n ∉ castSucc2Finset n S := secondLast_not_mem_castSucc2Finset n S
  have hcard_last :
      (insert (last n) (castSucc2Finset n S)).card = S.card + 1 := by
    have := Finset.card_insert_of_notMem hlast
    simpa [card_castSucc2Finset] using this
  have hcard_second :
      (insert (secondLast n) (castSucc2Finset n S)).card = S.card + 1 := by
    have := Finset.card_insert_of_notMem hsecond
    simpa [card_castSucc2Finset] using this
  have hlt : d + 1 < S.card + 1 := Nat.succ_lt_succ hcard
  have hcoeff_last :
      p.coeff (insert (last n) (castSucc2Finset n S)) = 0 := by
    apply hp _ (by simpa [hcard_last] using hlt)
  have hcoeff_second :
      p.coeff (insert (secondLast n) (castSucc2Finset n S)) = 0 := by
    apply hp _ (by simpa [hcard_second] using hlt)
  simp [bcLastTwo_coeff, hcoeff_last, hcoeff_second]

/-- If `p` is harmonic, so is `bcLastTwo n p`: harmonicity of `p` at `S ∪ {last}` and at
`S ∪ {secondLast}` gives two sums sharing the coefficient at `S ∪ {secondLast, last}`, whose
difference is the harmonicity sum of `bcLastTwo n p` at `S`. -/
lemma harmonicOp_bcLastTwo {n : ℕ} [DecidableEq (Fin (n + 2))]
    (p : MultilinearPoly (n + 2)) (hp_harm : MultilinearPoly.harmonicOp p = 0) :
    MultilinearPoly.harmonicOp (bcLastTwo n p) = 0 := by
  classical
  -- Align `DecidableEq` instances that can appear through `Finset.insert`.
  have hinst : instDecidableEqFin (n + 2) = (inferInstance : DecidableEq (Fin (n + 2))) := by
    exact Subsingleton.elim _ _
  cases hinst
  ext S
  simp only [MultilinearPoly.harmonicOp_coeff, bcLastTwo_coeff, castSucc2Finset_insert]
  -- Notation for the embedded base set and the two “added coordinate” sets.
  set Tbase : Finset (Fin (n + 2)) := castSucc2Finset n S
  set Tlast : Finset (Fin (n + 2)) := insert (last n) Tbase
  set Tsecond : Finset (Fin (n + 2)) := insert (secondLast n) Tbase
  -- Rewrite the summand so that it matches `insert (castSucc2Emb n i) Tlast/Tsecond`.
  have hsummand :
      (∑ i : Fin n,
          if i ∈ S then 0
          else
            p.coeff (insert (last n) (insert (castSucc2Emb n i) Tbase)) -
              p.coeff (insert (secondLast n) (insert (castSucc2Emb n i) Tbase))) =
        (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) -
          (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) := by
    classical
    -- Commute inserts so that the two coefficients become `insert (castSucc2Emb n i) Tlast/Tsecond`.
    have hcoeff_last :
        ∀ i : Fin n,
          p.coeff (insert (last n) (insert (castSucc2Emb n i) Tbase)) =
            p.coeff (insert (castSucc2Emb n i) Tlast) := by
      intro i
      simp [Tlast, Tbase, Finset.insert_comm]
    have hcoeff_second :
        ∀ i : Fin n,
          p.coeff (insert (secondLast n) (insert (castSucc2Emb n i) Tbase)) =
            p.coeff (insert (castSucc2Emb n i) Tsecond) := by
      intro i
      simp [Tsecond, Tbase, Finset.insert_comm]
    let f : Fin n → ℝ :=
      fun i => if i ∈ S then 0 else p.coeff (insert (last n) (insert (castSucc2Emb n i) Tbase))
    let g : Fin n → ℝ :=
      fun i => if i ∈ S then 0 else p.coeff (insert (secondLast n) (insert (castSucc2Emb n i) Tbase))
    have hsub : (∑ i : Fin n, (f i - g i)) = (∑ i : Fin n, f i) - ∑ i : Fin n, g i := by
      simp
    have hf :
        (∑ i : Fin n, f i) = ∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast) := by
      refine Fintype.sum_congr f (fun i => if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) ?_
      intro i
      by_cases hi : i ∈ S
      · simp [f, hi]
      ·
        -- `simp` may unfold `castSucc2Emb` to `castSucc ∘ castSucc`; use the stored equality.
        have h := hcoeff_last i
        simpa [f, hi, castSucc2Emb_apply] using h
    have hg :
        (∑ i : Fin n, g i) = ∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond) := by
      refine Fintype.sum_congr g (fun i => if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) ?_
      intro i
      by_cases hi : i ∈ S
      · simp [g, hi]
      · have h := hcoeff_second i
        simpa [g, hi, castSucc2Emb_apply] using h
    -- Expand each summand by cases on `i ∈ S`, then distribute the sum.
    have hmask :
        (∑ i : Fin n,
            if i ∈ S then 0
            else
              p.coeff (insert (last n) (insert (castSucc2Emb n i) Tbase)) -
                p.coeff (insert (secondLast n) (insert (castSucc2Emb n i) Tbase))) =
          ∑ i : Fin n, (f i - g i) := by
      refine Fintype.sum_congr _ _ (fun i => ?_)
      by_cases hi : i ∈ S <;> simp [f, g, hi]
    calc
      (∑ i : Fin n,
          if i ∈ S then 0
          else
            p.coeff (insert (last n) (insert (castSucc2Emb n i) Tbase)) -
              p.coeff (insert (secondLast n) (insert (castSucc2Emb n i) Tbase)))
          = ∑ i : Fin n, (f i - g i) := hmask
      _ = (∑ i : Fin n, f i) - ∑ i : Fin n, g i := hsub
      _ = (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) -
            (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) := by
              simp [hf, hg]
  -- Use harmonicity of `p` at `Tlast` and `Tsecond` to identify the two sums.
  have hTlast : (MultilinearPoly.harmonicOp p).coeff Tlast = 0 := by
    have := congrArg (fun q : MultilinearPoly (n + 2) => q.coeff Tlast) hp_harm
    simpa using this
  have hTsecond : (MultilinearPoly.harmonicOp p).coeff Tsecond = 0 := by
    have := congrArg (fun q : MultilinearPoly (n + 2) => q.coeff Tsecond) hp_harm
    simpa using this
  -- Split the harmonicity sum at `Tlast`.
  have hA :
      (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) +
          p.coeff (insert (secondLast n) Tlast) = 0 := by
    have h0 : (∑ a : Fin (n + 2), if a ∈ Tlast then 0 else p.coeff (insert a Tlast)) = 0 := by
      simpa [MultilinearPoly.harmonicOp_coeff] using hTlast
    have hsplit := sum_univ_add_two n (fun a : Fin (n + 2) =>
      if a ∈ Tlast then 0 else p.coeff (insert a Tlast))
    have hlast_mem : last n ∈ Tlast := by simp [Tlast]
    have hsecond_nmem : secondLast n ∉ Tlast := by
      simp [Tlast, Tbase, secondLast_ne_last, secondLast_not_mem_castSucc2Finset]
    have hemem :
        ∀ i : Fin n, (castSucc2Emb n i : Fin (n + 2)) ∈ Tlast ↔ i ∈ S := by
      intro i
      have hne : (castSucc2Emb n i : Fin (n + 2)) ≠ last n := castSucc2Emb_ne_last n i
      constructor
      · intro hiT
        have : (castSucc2Emb n i : Fin (n + 2)) ∈ Tbase := by
          rcases (Finset.mem_insert.mp hiT) with hEq | hMem
          · exact (hne hEq).elim
          · exact hMem
        have : i ∈ S := (castSucc2Emb_mem_castSucc2Finset_iff n S i).1 (by simpa [Tbase] using this)
        exact this
      · intro hiS
        have : (castSucc2Emb n i : Fin (n + 2)) ∈ Tbase :=
          by simpa [Tbase] using (castSucc2Emb_mem_castSucc2Finset_iff n S i).2 hiS
        exact Finset.mem_insert_of_mem this
    rw [hsplit] at h0
    have hemem2 :
        ∀ i : Fin n, ((Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ∈ Tlast) ↔ i ∈ S := by
      intro i
      simpa [castSucc2Emb_apply] using (hemem i)
    -- The `last` term is `0`; the `secondLast` term is the mixed coefficient.
    simpa [hemem2, hlast_mem, hsecond_nmem, add_assoc, add_left_comm, add_comm] using h0
  -- Split the harmonicity sum at `Tsecond`.
  have hB :
      (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) +
          p.coeff (insert (last n) Tsecond) = 0 := by
    have h0 : (∑ a : Fin (n + 2), if a ∈ Tsecond then 0 else p.coeff (insert a Tsecond)) = 0 := by
      simpa [MultilinearPoly.harmonicOp_coeff] using hTsecond
    have hsplit := sum_univ_add_two n (fun a : Fin (n + 2) =>
      if a ∈ Tsecond then 0 else p.coeff (insert a Tsecond))
    have hsecond_mem : secondLast n ∈ Tsecond := by simp [Tsecond]
    have hlast_nmem : last n ∉ Tsecond := by
      intro hmem
      rcases (Finset.mem_insert.mp hmem) with hEq | hMem
      · exact (secondLast_ne_last n) hEq.symm
      ·
        -- `last` cannot be in the embedded base set.
        have : last n ∉ Tbase := by simpa [Tbase] using last_not_mem_castSucc2Finset n S
        exact this hMem
    have hemem :
        ∀ i : Fin n, (castSucc2Emb n i : Fin (n + 2)) ∈ Tsecond ↔ i ∈ S := by
      intro i
      have hne : (castSucc2Emb n i : Fin (n + 2)) ≠ secondLast n :=
        castSucc2Emb_ne_secondLast n i
      constructor
      · intro hiT
        have : (castSucc2Emb n i : Fin (n + 2)) ∈ Tbase := by
          rcases (Finset.mem_insert.mp hiT) with hEq | hMem
          · exact (hne hEq).elim
          · exact hMem
        exact (castSucc2Emb_mem_castSucc2Finset_iff n S i).1 (by simpa [Tbase] using this)
      · intro hiS
        have : (castSucc2Emb n i : Fin (n + 2)) ∈ Tbase :=
          by simpa [Tbase] using (castSucc2Emb_mem_castSucc2Finset_iff n S i).2 hiS
        exact Finset.mem_insert_of_mem this
    rw [hsplit] at h0
    have hemem2 :
        ∀ i : Fin n, ((Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ∈ Tsecond) ↔ i ∈ S := by
      intro i
      simpa [castSucc2Emb_apply] using (hemem i)
    have hne_last_second : (last n : Fin (n + 2)) ≠ secondLast n := (secondLast_ne_last n).symm
    -- `secondLast` term is 0; `last` term is the mixed coefficient.
    simpa [hemem2, hsecond_mem, hlast_nmem, hne_last_second, add_assoc, add_left_comm, add_comm] using h0
  -- The mixed coefficient is the same on both sides.
  have hmixed : insert (secondLast n) Tlast = insert (last n) Tsecond := by
    simp [Tlast, Tsecond, Tbase, Finset.insert_comm]
  have hmixcoeff :
      p.coeff (insert (secondLast n) Tlast) = p.coeff (insert (last n) Tsecond) := by
    simp [hmixed]
  -- Deduce the two `Fin n` sums are equal.
  have hsumEq :
      (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) =
        (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) := by
    -- From `X + m = 0` and `Y + m = 0`, conclude `X = Y`.
    have hA' : (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tlast)) =
        -p.coeff (insert (secondLast n) Tlast) := by
      linarith [hA]
    have hB' : (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) =
        -p.coeff (insert (secondLast n) Tlast) := by
      have : (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (castSucc2Emb n i) Tsecond)) =
          -p.coeff (insert (last n) Tsecond) := by
        linarith [hB]
      simpa [hmixcoeff] using this
    exact hA'.trans hB'.symm
  -- `hsummand` identifies the coefficient with the difference of the two equal sums.
  have hsumEq2 :
      (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tlast)) =
        (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tsecond)) := by
    simpa [castSucc2Emb_apply] using hsumEq
  have hsummand2 :
      (∑ i : Fin n,
          if i ∈ S then 0
          else
            p.coeff (insert (last n) (insert (Fin.castSucc (Fin.castSucc i)) Tbase)) -
              p.coeff (insert (secondLast n) (insert (Fin.castSucc (Fin.castSucc i)) Tbase))) =
        (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tlast)) -
          (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tsecond)) := by
    simpa [castSucc2Emb_apply] using hsummand
  have : (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tlast)) -
        (∑ i : Fin n, if i ∈ S then 0 else p.coeff (insert (Fin.castSucc (Fin.castSucc i)) Tsecond)) = 0 := by
    simp [hsumEq2]
  simp [hsummand2, this]

end BcLastTwo

end MultilinearPoly

end Slice
