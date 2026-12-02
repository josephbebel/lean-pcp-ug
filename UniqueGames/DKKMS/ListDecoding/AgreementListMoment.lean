import UniqueGames.DKKMS.ListDecoding.VanishingCount
import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.AgreementTest.SmallIntersection

/-!
# DKKMS Section 3.4: the second moment behind the list size bound

`agreementListCard_le` bounds the number of global functions agreeing with `F` on a `β` fraction
of the `ℓ`-spaces by `β/(β² - 2^{-ℓ})`.  The bound comes from a second moment on

    S(L)  =  #{ g on the list : F[L] = g|_L },

whose first moment is `Σ_g agr(F,g) ≥ mβ` and whose second is `Σ_g agr(F,g) + (off-diagonal)`,
the off-diagonal terms each at most `2^{-ℓ}` (`avg_indicator_mul_le`).  This file proves both
moment computations and the final quadratic inequality `le_div_of_sq_le`.

Everything here is indexed by a **`Finset` of global functions** rather than by the subtype
`{g // β ≤ agr}`.  The subtype would drag a `Nat.card`/`Fintype` conversion through every step;
with a `Finset` the sums are literal and the diagonal splits with `Finset.sum_erase_add`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## Averaging a finite sum -/

theorem avg_finset_sum {α ι : Type*} [Fintype α] (T : Finset ι) (f : ι → α → ℝ) :
    Probability.avg (fun a => ∑ i ∈ T, f i a) = ∑ i ∈ T, Probability.avg (f i) := by
  unfold Probability.avg
  rw [Finset.sum_comm, Finset.sum_div]

/-! ## The counting function -/

open Boolean Grassmann
open Classical in
/-- `S(L)`: how many of the listed functions the table matches at `L`. -/
def listSumOn (F : Assignment ell V) (T : Finset (V →ₗ[F2] F2)) (L : GrVertex ell V) : ℝ :=
  ∑ g ∈ T, if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **The first moment.**  The average of `S(L)` over `L` is the total agreement
`Σ_{g ∈ T} agr(F, g)`. -/
theorem avg_listSumOn (F : Assignment ell V) (T : Finset (V →ₗ[F2] F2)) :
    Probability.avg (listSumOn F T) = ∑ g ∈ T, globalAgreement F g := by
  classical
  have h : listSumOn F T
      = fun L : GrVertex ell V => ∑ g ∈ T,
          (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) := rfl
  rw [h, avg_finset_sum]
  rfl

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The agreement indicator is idempotent. -/
theorem avg_indicator_sq (F : Assignment ell V) (g : V →ₗ[F2] F2) :
    Probability.avg (fun L : GrVertex ell V =>
        (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
          * (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0))
      = globalAgreement F g := by
  classical
  have h : ∀ L : GrVertex ell V,
      (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
        * (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
      = if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0 := by
    intro L
    split <;> norm_num
  rw [funext h]
  rfl

open Boolean Grassmann
open Classical in
/-- **The second moment.**  Diagonal terms give back the agreements; each off-diagonal term is at
most `2^{-ℓ}`, and there are fewer than `|T|²` of them. -/
theorem avg_listSumOn_sq_le (F : Assignment ell V) (T : Finset (V →ₗ[F2] F2)) :
    Probability.avg (fun L => listSumOn F T L ^ 2)
      ≤ (∑ g ∈ T, globalAgreement F g) + (T.card : ℝ) ^ 2 * 2 ^ (-(ell : ℤ)) := by
  classical
  -- expand the square into a double sum
  have hexp : ∀ L : GrVertex ell V, listSumOn F T L ^ 2
      = ∑ g ∈ T, ∑ h ∈ T,
          (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
            * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0) := by
    intro L
    rw [listSumOn, sq, Finset.sum_mul_sum]
  rw [funext hexp, avg_finset_sum]
  -- each inner sum: the diagonal plus the rest
  have hinner : ∀ g ∈ T,
      Probability.avg (fun L : GrVertex ell V => ∑ h ∈ T,
          (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
            * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0))
        ≤ globalAgreement F g + (T.card : ℝ) * 2 ^ (-(ell : ℤ)) := by
    intro g hg
    rw [avg_finset_sum, ← Finset.sum_erase_add _ _ hg, avg_indicator_sq]
    have hoff : ∀ h ∈ T.erase g,
        Probability.avg (fun L : GrVertex ell V =>
            (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
              * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0))
          ≤ 2 ^ (-(ell : ℤ)) := fun h hh =>
      avg_indicator_mul_le (Ne.symm (Finset.ne_of_mem_erase hh))
    have hcard : ((T.erase g).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hsum : ∑ h ∈ T.erase g,
        Probability.avg (fun L : GrVertex ell V =>
            (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
              * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0))
        ≤ ((T.erase g).card : ℝ) * 2 ^ (-(ell : ℤ)) := by
      calc _ ≤ ∑ _h ∈ T.erase g, (2 : ℝ) ^ (-(ell : ℤ)) := Finset.sum_le_sum hoff
        _ = ((T.erase g).card : ℝ) * 2 ^ (-(ell : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < 2 ^ (-(ell : ℤ)) := by positivity
    nlinarith [hsum, hcard, hpos]
  calc ∑ g ∈ T, Probability.avg (fun L : GrVertex ell V => ∑ h ∈ T,
        (if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0)
          * (if F L = globalRes h (L : Submodule F2 V) then (1 : ℝ) else 0))
      ≤ ∑ g ∈ T, (globalAgreement F g + (T.card : ℝ) * 2 ^ (-(ell : ℤ))) :=
        Finset.sum_le_sum hinner
    _ = (∑ g ∈ T, globalAgreement F g) + (T.card : ℝ) ^ 2 * 2 ^ (-(ell : ℤ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## Cauchy–Schwarz for `Probability.avg`

`sq_avgOn_le_avgOn_sq` is stated for `avgOn`; `globalAgreement` uses `avg`.  The two agree on
`univ`, including when the type is empty (`avg` is then `0/0 = 0` and `avgOn` takes its zero
branch), so no nonemptiness hypothesis is needed.
-/

theorem avg_eq_avgOn_univ {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    Probability.avg f = Probability.avgOn Finset.univ f := by
  classical
  unfold Probability.avg Probability.avgOn
  by_cases hc : (Finset.univ : Finset α).card = 0
  · rw [dite_eq_left hc]
    rw [Finset.card_univ] at hc
    rw [hc]
    simp
  · rw [dite_eq_right hc, Finset.card_univ]

/-- Cauchy–Schwarz for the uniform average: `(avg f)² ≤ avg (f²)`. -/
theorem sq_avg_le_avg_sq {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    (Probability.avg f) ^ 2 ≤ Probability.avg (fun a => f a ^ 2) := by
  classical
  rw [avg_eq_avgOn_univ, avg_eq_avgOn_univ]
  exact sq_avgOn_le_avgOn_sq _ _

/-! ## The quadratic inequality

From `T² ≤ T + m²ε` and `T ≥ mβ` to `m ≤ β/(β² - ε)`.

The step needs care.  `t ↦ t² - t` is increasing only above `1/2`, so feeding `T ≥ mβ` into
`T² - T ≤ m²ε` is legitimate only when `mβ ≥ 1/2`.  Below that the bound is free: `m < 1/(2β)`,
while `β/(β² - ε) ≥ 1/β`.

Using the cruder `T ≤ m` instead would avoid the split but yield only `1/(β² - ε)`, which is
weaker than the claim whenever `β < 1`; the split is what the `β` in the numerator costs.
-/

/-- If `0 ≤ m`, `0 < β`, `0 ≤ ε < β²`, `mβ ≤ T` and `T² ≤ T + m²ε`, then
`m ≤ β/(β² - ε)`. -/
theorem le_div_of_sq_le {m T β ε : ℝ} (hm : 0 ≤ m) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hβε : ε < β ^ 2) (hT : m * β ≤ T) (hsq : T ^ 2 ≤ T + m ^ 2 * ε) :
    m ≤ β / (β ^ 2 - ε) := by
  have hden : 0 < β ^ 2 - ε := by linarith
  rw [le_div_iff₀ hden]
  rcases le_or_gt (1 / 2) (m * β) with hbig | hsmall
  · -- `t ↦ t² - t` is increasing above `1/2`, so `T ≥ mβ ≥ 1/2` transfers
    have hstep : (m * β) ^ 2 - m * β ≤ T ^ 2 - T := by nlinarith [hT, hbig]
    have hkey : m ^ 2 * (β ^ 2 - ε) ≤ m * β := by nlinarith [hstep, hsq]
    rcases eq_or_lt_of_le hm with hm0 | hmpos
    · rw [← hm0, zero_mul]
      linarith
    · have := mul_le_mul_of_nonneg_left hkey (le_of_lt (inv_pos.2 hmpos))
      nlinarith [hkey, hmpos, hden]
  · -- below `1/2` the bound is free
    nlinarith [hsmall, hm, hβ, hε]

end UniqueGames.DKKMS
