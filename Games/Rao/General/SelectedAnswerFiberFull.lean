import Games.Rao.General.SelectedAnswerFiber

/-!
# Fiber tensorization with Alice's answers, full event

`Games.Rao.General.SelectedAnswerFiber` states the tensorization theorem for a subevent, as
needed for the heavy-set argument for projection games. In the proof of Lemma 15 (arbitrary
games) of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, the heavy
set `H` is all of `supp(R) × supp(A)`. This file states that case: no mass is discarded, and the
average TV distance is at most `β`.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.Game

open scoped BigOperators

/-- The case `m' = m` of `mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers_subevent`: under
the same hypotheses for the single mass function `m`, the average over `i` of the TV distance
between the laws obtained from the posterior by `Kfull` and by `Lfull` is at most `β`. This is
Corollary 27 with `H` the whole support of `(R, A)`, as in Lemma 15. -/
theorem _root_.Games.Game.mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers
    {ι α ρ A : Type*} [Fintype ι] [Fintype α] [Fintype ρ] [Fintype A]
    {n : ℕ} (S : Finset (Fin n)) (η : FDist ρ)
    {m : ρ → SelectedAnswers A S → NNReal}
    (hE : FDist.publicFiberEventMassNNReal η m ≠ 0)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0} → ι → FDist α)
    (Kfull Lfull : ρ × SelectedAnswers A S → ι → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (Fintype.card ι : ℝ))
    (hfiber :
      ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
        (∑ i : ι, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) *
            log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)))
    (hK : ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
      ∀ i, Kfull x.1 i = K x i)
    (hL : ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
      ∀ i, Lfull x.1 i = L x i) :
    ((∑ i : ι,
      FDist.tv
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  have hmain :
      ((∑ i : ι,
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i).map fun a => (x, a))) /
          (Fintype.card ι : ℝ)) ≤
        β + 2 * (1 - FDist.publicFiberEventMass η m /
          FDist.publicFiberEventMass η m) := by
    exact
      mixed_publicFiber_kernel_tv_avg_le_of_selectedAnswers_subevent
        (ι := ι) (α := α) (ρ := ρ) (A := A) S η
        hE hE
        (by
          intro r a
          exact le_rfl)
        hm K L Kfull Lfull hA hι hβ hprob hbudget hfiber hK hL
  have hmass_pos : 0 < FDist.publicFiberEventMass η m := by
    rw [← FDist.publicFiberEventMassNNReal_coe]
    exact_mod_cast (pos_iff_ne_zero.mpr hE)
  have hratio :
      FDist.publicFiberEventMass η m / FDist.publicFiberEventMass η m = 1 :=
    div_self (ne_of_gt hmass_pos)
  calc
    ((∑ i : ι,
      FDist.tv
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Kfull x i).map fun a => (x, a))
        ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
          (Lfull x i).map fun a => (x, a))) /
        (Fintype.card ι : ℝ))
        ≤ β + 2 * (1 - FDist.publicFiberEventMass η m /
          FDist.publicFiberEventMass η m) := hmain
    _ = β := by
        rw [hratio]
        ring

/-- The case `m' = m` of `avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers_subevent`: the
average over `i ∉ S` of the TV distance is at most `β`. This is the form used in Lemma 15, where
`H = supp(R) × supp(A)`. -/
theorem _root_.Games.Game.avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers
    {α ρ A : Type*} [Fintype α] [Fintype ρ] [Fintype A]
    {n : ℕ} (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (η : FDist ρ)
    {m : ρ → SelectedAnswers A S → NNReal}
    (hE : FDist.publicFiberEventMassNNReal η m ≠ 0)
    (hm : ∀ r a, (m r a : ℝ) ≤ 1)
    (K L :
      {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull : ρ × SelectedAnswers A S → Fin n → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (hfiber :
      ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((outsideCard S : ℝ) *
            log2 (((m x.1.1 x.1.2 : ℝ))⁻¹)))
    (hK : ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Kfull x.1 i.1 = K x i)
    (hL : ∀ x : {x : ρ × SelectedAnswers A S // m x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Lfull x.1 i.1 = L x i) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i).map fun a => (x, a)))
      ≤ β := by
  have hmain :
      avgOutside S
        (fun i =>
          FDist.tv
            ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
              (Kfull x i).map fun a => (x, a))
            ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
              (Lfull x i).map fun a => (x, a)))
        ≤ β + 2 * (1 - FDist.publicFiberEventMass η m /
          FDist.publicFiberEventMass η m) := by
    exact
      avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers_subevent
        (α := α) (ρ := ρ) (A := A) S hout η
        hE hE
        (by
          intro r a
          exact le_rfl)
        hm K L Kfull Lfull hA hβ hprob hbudget hfiber hK hL
  have hmass_pos : 0 < FDist.publicFiberEventMass η m := by
    rw [← FDist.publicFiberEventMassNNReal_coe]
    exact_mod_cast (pos_iff_ne_zero.mpr hE)
  have hratio :
      FDist.publicFiberEventMass η m / FDist.publicFiberEventMass η m = 1 :=
    div_self (ne_of_gt hmass_pos)
  calc
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η m hE).bind fun x =>
            (Lfull x i).map fun a => (x, a)))
        ≤ β + 2 * (1 - FDist.publicFiberEventMass η m /
          FDist.publicFiberEventMass η m) := hmain
    _ = β := by
        rw [hratio]
        ring

end

end

end Games.Rao
