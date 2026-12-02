import Grassmann.Pseudorandom.Fourier.FixedStaticRestriction
import Grassmann.Pseudorandom.FourWise.FourierExpansion

/-!
# Partial Fourier diagonals

Fourier identities for equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). For a function on `HVertex (S ⊕ L) V`, with static
coordinates `S` and live coordinates `L` (in Section 7, `L` holds the variables `K_s` in which
`λ_s` is Fourier-expanded and `S` the remaining coordinates, held fixed), finite Fubini identifies
the `S`-Fourier coefficient of the partial (`L`-) Fourier coefficient with the full Fourier
coefficient at the combined frequency (`partialFourierCoeff_fourierCoeff`). Applied to four
factors, averaging over the static coordinates leaves the sum over static frequencies with zero
sum, as in (30). Over `F₂` that four-frequency diagonal has three free frequencies
(`sum_four_static_zero_reindex`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/-- The static Fourier coefficient of the live Fourier coefficient of `G` (with the static
coordinates fixed) is the full Fourier coefficient of `G` at the combined frequency. -/
theorem partialFourierCoeff_fourierCoeff
    {S L : Type u} {V : Type v}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (S ⊕ L) V → ℝ)
    (staticFrequency : S → V) (liveFrequency : L → V) :
    fourierCoeff B
        (fun static : HVertex S V =>
          fourierCoeff B
            (fun live : HVertex L V => G (Sum.elim static live))
            liveFrequency)
        staticFrequency =
      fourierCoeff B G (Sum.elim staticFrequency liveFrequency) := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun static : HVertex S V =>
        Probability.avg (fun live : HVertex L V =>
          G (Sum.elim static live) * hCharacter B liveFrequency live) *
          hCharacter B staticFrequency static) =
      Probability.avg (fun static : HVertex S V =>
        Probability.avg (fun live : HVertex L V =>
          G (Sum.elim static live) *
            hCharacter B (Sum.elim staticFrequency liveFrequency)
              (Sum.elim static live))) := by
        apply Probability.avg_eq_of_const
        intro static
        rw [mul_comm, ← Probability.avg_mul_left]
        apply Probability.avg_eq_of_const
        intro live
        rw [hCharacter_sumElim]
        simp only [Sum.elim_inl, Sum.elim_inr]
        ring
    _ = Probability.avg (fun pair : HVertex S V × HVertex L V =>
        G (Sum.elim pair.1 pair.2) *
          hCharacter B (Sum.elim staticFrequency liveFrequency)
            (Sum.elim pair.1 pair.2)) := by
        exact (Probability.avg_prod_eq_avg_avg
          (fun static : HVertex S V => fun live : HVertex L V =>
            G (Sum.elim static live) *
              hCharacter B (Sum.elim staticFrequency liveFrequency)
                (Sum.elim static live))).symm
    _ = Probability.avg (fun assignment : HVertex (S ⊕ L) V =>
        G assignment *
          hCharacter B (Sum.elim staticFrequency liveFrequency)
            assignment) := by
        exact avg_comp_equiv
          (Equiv.sumArrowEquivProdArrow S L V).symm
          (fun assignment : HVertex (S ⊕ L) V =>
            G assignment *
              hCharacter B (Sum.elim staticFrequency liveFrequency)
                assignment)

/-- For an orthogonal pairing, the average over the static coordinates of a product of four
partial Fourier coefficients equals the sum, over static frequencies whose four-fold sum vanishes,
of the product of the corresponding full Fourier coefficients. -/
theorem avg_partialFourierCoeff_product_four
    {S L : Type u} {V : Type v}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G₁ G₂ G₃ G₄ : HVertex (S ⊕ L) V → ℝ)
    (live₁ live₂ live₃ live₄ : L → V) :
    Probability.avg (fun static : HVertex S V =>
      fourierCoeff B (fun live => G₁ (Sum.elim static live)) live₁ *
        fourierCoeff B (fun live => G₂ (Sum.elim static live)) live₂ *
        fourierCoeff B (fun live => G₃ (Sum.elim static live)) live₃ *
        fourierCoeff B (fun live => G₄ (Sum.elim static live)) live₄) =
      ∑ static₄ : S → V, ∑ static₃ : S → V,
        ∑ static₂ : S → V, ∑ static₁ : S → V,
          fourierCoeff B G₁ (Sum.elim static₁ live₁) *
            fourierCoeff B G₂ (Sum.elim static₂ live₂) *
            fourierCoeff B G₃ (Sum.elim static₃ live₃) *
            fourierCoeff B G₄ (Sum.elim static₄ live₄) *
            (if ∀ i, static₁ i + static₂ i + static₃ i + static₄ i = 0
              then 1 else 0) := by
  classical
  rw [avg_fourierExpansion_product_four B hB]
  simp_rw [partialFourierCoeff_fourierCoeff B]
  apply Finset.sum_congr rfl
  intro static₄ _
  apply Finset.sum_congr rfl
  intro static₃ _
  apply Finset.sum_congr rfl
  intro static₂ _
  apply Finset.sum_congr rfl
  intro static₁ _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]

/-- The version of `avg_partialFourierCoeff_product_four` in which the four functions have
different live index types `L₁, ..., L₄` and share only the static index type `S`. -/
theorem avg_mixedPartialFourierCoeff_product_four
    {S L₁ L₂ L₃ L₄ : Type u} {V : Type v}
    [Fintype S] [DecidableEq S]
    [Fintype L₁] [DecidableEq L₁]
    [Fintype L₂] [DecidableEq L₂]
    [Fintype L₃] [DecidableEq L₃]
    [Fintype L₄] [DecidableEq L₄]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G₁ : HVertex (S ⊕ L₁) V → ℝ)
    (G₂ : HVertex (S ⊕ L₂) V → ℝ)
    (G₃ : HVertex (S ⊕ L₃) V → ℝ)
    (G₄ : HVertex (S ⊕ L₄) V → ℝ)
    (live₁ : L₁ → V) (live₂ : L₂ → V)
    (live₃ : L₃ → V) (live₄ : L₄ → V) :
    Probability.avg (fun static : HVertex S V =>
      fourierCoeff B (fun live => G₁ (Sum.elim static live)) live₁ *
        fourierCoeff B (fun live => G₂ (Sum.elim static live)) live₂ *
        fourierCoeff B (fun live => G₃ (Sum.elim static live)) live₃ *
        fourierCoeff B (fun live => G₄ (Sum.elim static live)) live₄) =
      ∑ static₄ : S → V, ∑ static₃ : S → V,
        ∑ static₂ : S → V, ∑ static₁ : S → V,
          fourierCoeff B G₁ (Sum.elim static₁ live₁) *
            fourierCoeff B G₂ (Sum.elim static₂ live₂) *
            fourierCoeff B G₃ (Sum.elim static₃ live₃) *
            fourierCoeff B G₄ (Sum.elim static₄ live₄) *
            (if ∀ i, static₁ i + static₂ i + static₃ i + static₄ i = 0
              then 1 else 0) := by
  classical
  rw [avg_fourierExpansion_product_four B hB]
  simp_rw [partialFourierCoeff_fourierCoeff B]
  apply Finset.sum_congr rfl
  intro static₄ _
  apply Finset.sum_congr rfl
  intro static₃ _
  apply Finset.sum_congr rfl
  intro static₂ _
  apply Finset.sum_congr rfl
  intro static₁ _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]

/-- Over an `F₂`-module, a four-frequency zero-sum diagonal has exactly three
free frequencies: the fourth is the sum of the first three. -/
theorem sum_four_static_zero_reindex
    {S : Type u} {V : Type v}
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (weight : (S → V) → (S → V) → (S → V) → (S → V) → ℝ) :
    (∑ fourth : S → V, ∑ third : S → V,
      ∑ second : S → V, ∑ first : S → V,
        weight first second third fourth *
          (if ∀ i, first i + second i + third i + fourth i = 0
            then 1 else 0)) =
      ∑ third : S → V, ∑ second : S → V, ∑ first : S → V,
        weight first second third (first + second + third) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro third _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Finset.sum_eq_single (first + second + third)]
  · rw [ite_eq_left]
    · ring
    · intro i
      simp only [Pi.add_apply]
      rw [show first i + second i + third i +
          (first i + second i + third i) =
          (first i + first i) + (second i + second i) +
            (third i + third i) by abel]
      simp [add_self_eq_zero_of_f2]
  · intro fourth _ hne
    rw [ite_eq_right, mul_zero]
    intro hzero
    apply hne
    funext i
    calc
      fourth i =
          (first i + second i + third i + fourth i) +
            (first i + second i + third i) := by
          rw [show
            (first i + second i + third i + fourth i) +
                (first i + second i + third i) =
              (first i + first i) + (second i + second i) +
                (third i + third i) + fourth i by abel]
          simp [add_self_eq_zero_of_f2]
      _ = 0 + (first i + second i + third i) := by rw [hzero i]
      _ = first i + second i + third i := zero_add _
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

end Grassmann.Pseudorandom
