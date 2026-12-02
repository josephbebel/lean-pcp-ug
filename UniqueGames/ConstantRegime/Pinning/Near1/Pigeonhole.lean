import UniqueGames.Walk.Powering

/-!
# ConstantRegime: Near-1 pinning ⇒ energy concentrates in one dictator subspace

This file contains a small, checkable "pigeonhole" lemma used in the constant-regime blueprint:
if the near-`1` spectrum is covered by `K` dictator-frequency subspaces, then a constant fraction of
the Fourier mass on the near-`1` spectrum lies inside a single such subspace.

This file is intentionally axiom-free; it is a lightweight finite pigeonhole step for the near-`1`
pinning route.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section GeneralPigeonhole

variable {G S : Type*} [AddCommGroup G] [Fintype G] [Module F2 G]
variable [Fintype S] [DecidableEq S]

variable (B : Pairing G) (F : G → S)

/-- The total fiber Fourier mass supported on a predicate `P` on frequencies. -/
def fiberFourierMass (P : G → Prop) [DecidablePred P] : ℝ :=
  ∑ a : S, ∑ r ∈ (Finset.univ : Finset G) with P r,
    (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2

theorem fiberFourierMass_le_sum_of_cover
    {K : ℕ} (P : G → Prop) [DecidablePred P]
    (Λ : Fin K → G → Prop) [∀ t : Fin K, DecidablePred (Λ t)]
    (hcover : ∀ r : G, P r → ∃ t : Fin K, Λ t r) :
    fiberFourierMass (B := B) (F := F) P
      ≤
    ∑ t : Fin K, fiberFourierMass (B := B) (F := F) (Λ t) := by
  classical
  -- Notation.
  let m : S → G → ℝ := fun a r => (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2
  have hm_nonneg : ∀ a : S, ∀ r : G, 0 ≤ m a r := by
    intro a r
    exact sq_nonneg _

  -- Rewrite filtered sums as unconditional sums with `ite`.
  have hmassP :
      fiberFourierMass (B := B) (F := F) P
        =
      ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if P r then m a r else 0) := by
    unfold fiberFourierMass
    refine Finset.sum_congr rfl ?_
    intro a _ha
    -- Turn the filtered sum into an unconditional sum with `ite`.
    simpa [m] using
      (Finset.sum_filter (s := (Finset.univ : Finset G)) (p := P) (f := fun r : G => m a r))

  have hmassΛ : ∀ t : Fin K,
      fiberFourierMass (B := B) (F := F) (Λ t)
        =
      ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0) := by
    intro t
    unfold fiberFourierMass
    refine Finset.sum_congr rfl ?_
    intro a _ha
    simpa [m] using
      (Finset.sum_filter (s := (Finset.univ : Finset G)) (p := Λ t) (f := fun r : G => m a r))

  -- Pointwise indicator domination using the cover hypothesis.
  have hpoint : ∀ a : S, ∀ r : G,
      (if P r then m a r else 0)
        ≤
      ∑ t : Fin K, (if Λ t r then m a r else 0) := by
    intro a r
    by_cases hPr : P r
    · rcases hcover r hPr with ⟨t, ht⟩
      have hnonneg : ∀ u : Fin K, 0 ≤ (if Λ u r then m a r else 0) := by
        intro u
        by_cases hu : Λ u r <;> simp [hu, hm_nonneg a r]
      have hle :
          m a r ≤ ∑ u : Fin K, (if Λ u r then m a r else 0) := by
        -- Use `single_le_sum` on `Finset.univ : Finset (Fin K)`.
        have := Finset.single_le_sum (s := (Finset.univ : Finset (Fin K)))
          (f := fun u : Fin K => (if Λ u r then m a r else 0))
          (by
            intro u _hu
            exact hnonneg u)
          (Finset.mem_univ t)
        -- The singled-out term is `m a r` since `Λ t r` holds.
        simpa [ht] using this
      simpa [hPr] using hle
    · have hnonneg : 0 ≤ ∑ t : Fin K, (if Λ t r then m a r else 0) := by
        refine Finset.sum_nonneg ?_
        intro t _ht
        by_cases hr : Λ t r <;> simp [hr, hm_nonneg a r]
      simpa [hPr] using hnonneg

  -- Sum over `r`, then over `a`.
  have hsum_ar :
      (∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if P r then m a r else 0))
        ≤
      (∑ a : S, ∑ r ∈ (Finset.univ : Finset G), ∑ t : Fin K, (if Λ t r then m a r else 0)) := by
    -- Use `Finset.sum_le_sum` twice over `Finset.univ`.
    have hsum_r : ∀ a : S,
        (∑ r ∈ (Finset.univ : Finset G), (if P r then m a r else 0))
          ≤
        (∑ r ∈ (Finset.univ : Finset G), ∑ t : Fin K, (if Λ t r then m a r else 0)) := by
      intro a
      simpa using
        (Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun r _hr => hpoint a r))
    simpa using
      (Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun a _ha => hsum_r a))

  -- Swap sum order: `a,r,t` ↔ `t,a,r`.
  have hswap :
      (∑ a : S, ∑ r ∈ (Finset.univ : Finset G), ∑ t : Fin K, (if Λ t r then m a r else 0))
        =
      (∑ t : Fin K, ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0)) := by
    classical
    -- First swap `r` and `t` inside the `a`-sum.
    have hrt :
        (∑ a : S, ∑ r ∈ (Finset.univ : Finset G), ∑ t : Fin K, (if Λ t r then m a r else 0))
          =
        (∑ a : S, ∑ t : Fin K, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro a _ha
      -- `∑ r∈univ, ∑ t, ... = ∑ t, ∑ r∈univ, ...`
      simpa using
        (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset (Fin K)))
          (f := fun r (t : Fin K) => (if Λ t r then m a r else 0)))
    -- Then swap `a` and `t`.
    have hat :
        (∑ a : S, ∑ t : Fin K, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0))
          =
        (∑ t : Fin K, ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0)) := by
      -- This is a direct `sum_comm` between `a` and `t`, with the `r`-sum as part of the integrand.
      simpa using
        (Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Fin K)))
          (f := fun a (t : Fin K) =>
            ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0)))
    exact hrt.trans hat

  -- Combine the pieces.
  calc
    fiberFourierMass (B := B) (F := F) P
        =
      ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if P r then m a r else 0) := hmassP
    _ ≤
      ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), ∑ t : Fin K, (if Λ t r then m a r else 0) := hsum_ar
    _ =
      ∑ t : Fin K, ∑ a : S, ∑ r ∈ (Finset.univ : Finset G), (if Λ t r then m a r else 0) := hswap
    _ =
      ∑ t : Fin K, fiberFourierMass (B := B) (F := F) (Λ t) := by
      refine Finset.sum_congr rfl ?_
      intro t _ht
      -- Use the `hmassΛ` rewrite.
      symm
      simpa using (hmassΛ t)

theorem exists_fiberFourierMass_ge_div_of_cover
    {K : ℕ} (hK : 0 < K)
    (P : G → Prop) [DecidablePred P]
    (Λ : Fin K → G → Prop) [∀ t : Fin K, DecidablePred (Λ t)]
    (hcover : ∀ r : G, P r → ∃ t : Fin K, Λ t r) :
    ∃ t : Fin K,
      fiberFourierMass (B := B) (F := F) (Λ t)
        ≥
      fiberFourierMass (B := B) (F := F) P / (K : ℝ) := by
  classical
  -- Let `M` be the mass on `P`, and `Mt` be the mass on `Λ t`.
  let M : ℝ := fiberFourierMass (B := B) (F := F) P
  let Mt : Fin K → ℝ := fun t => fiberFourierMass (B := B) (F := F) (Λ t)
  have hsum_ge : M ≤ ∑ t : Fin K, Mt t := by
    -- Use the cover bound.
    have := fiberFourierMass_le_sum_of_cover (B := B) (F := F) (K := K) P Λ hcover
    simpa [M, Mt] using this

  -- Pigeonhole: if all `Mt t` were < `M / K`, the sum would be < `M`.
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have huniv_nonempty : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  by_contra hbad
  have hall_lt : ∀ t : Fin K, Mt t < M / (K : ℝ) := by
    intro t
    have : ¬ M / (K : ℝ) ≤ Mt t := by
      intro hle
      exact hbad ⟨t, hle⟩
    exact lt_of_not_ge this
  have hsum_lt_finset :
      (Finset.univ.sum Mt) < (Finset.univ.sum (fun _t : Fin K => (M / (K : ℝ)))) := by
    -- Turn the pointwise strict inequality into a strict inequality of sums.
    exact
      Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin K))) huniv_nonempty
        (by
          intro t _ht
          exact hall_lt t)
  have hsum_lt' :
      (∑ t : Fin K, Mt t) < ∑ t : Fin K, (M / (K : ℝ)) := by
    -- Unfold `Fintype` sums into `Finset.univ` sums.
    simpa using hsum_lt_finset
  have hsum_const : (∑ t : Fin K, (M / (K : ℝ))) = M := by
    have hK0 : (K : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hK)
    -- `∑ t, c = K * c` and `K * (M / K) = M`.
    calc
      (∑ t : Fin K, (M / (K : ℝ))) = (K : ℝ) * (M / (K : ℝ)) := by simp
      _ = M := by
        field_simp [hK0]
  have : M < M := by
    have hlt : (∑ t : Fin K, Mt t) < M := by
      exact lt_of_lt_of_eq hsum_lt' hsum_const
    exact lt_of_le_of_lt hsum_ge hlt
  exact lt_irrefl _ this

end GeneralPigeonhole

end

end UniqueGames.ConstantRegime
