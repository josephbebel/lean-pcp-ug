import Grassmann.Pseudorandom.Fourier.FixedStaticRestriction
import Grassmann.Pseudorandom.Theorem215.CommonAmbientFactor

/-!
# Fixed-static restriction of the M₁ factor (Lemma 7.2)

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006, §7), which bounds `Term₁` of equation (30), the pairing
of the factor `λ₁` of `M₁` with the factor `λ₃` of `M₃`. The Fourier coefficient of a factor
`λ_s` is taken over the *live* coordinates (the variables `K_s` of the §7 split in which `λ_s`
is Fourier-expanded), with the *static* coordinates (the remaining inputs `J_s`) fixed; the
static coordinates then appear as a character factor.

`fourierCoeff_restrict_fixedStatic_ofSplit` is `fourierCoeff_restrict_fixedStatic_sum`
conjugated by an arbitrary splitting `ι ≃ S ⊕ L` of the index type, so that it applies to the
splitting `blockSplitEquiv` of Section 5.5. The M₁ statement
`m1_commonAmbientFactor_fixedStatic_cleared` is proved for an arbitrary splitting; it does not
identify the live projection with the paper's `K₁` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v

/--
Fourier coefficient relabeling under an index equivalence: reindexing the tuple
domain by `e : ι ≃ κ` transports the frequency by `e` as well (a change of summation
variable).
-/
theorem fourierCoeff_comp_indexEquiv {ι κ : Type*} {V : Type u}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex ι V → ℝ) (e : ι ≃ κ) (U : κ → V) :
    fourierCoeff B (fun w : HVertex κ V => G (fun i => w (e i))) U =
      fourierCoeff B G (fun i => U (e i)) := by
  classical
  unfold fourierCoeff
  rw [← avg_comp_equiv (Equiv.arrowCongr e (Equiv.refl V))
    (fun w : HVertex κ V => G (fun i => w (e i)) * hCharacter B U w)]
  apply Probability.avg_eq_of_const
  intro v
  have hval : ∀ i : ι, (Equiv.arrowCongr e (Equiv.refl V)) v (e i) = v i := by
    intro i
    simp [Equiv.arrowCongr_apply]
  have hchar :
      hCharacter B U ((Equiv.arrowCongr e (Equiv.refl V)) v) =
        hCharacter B (fun i => U (e i)) v := by
    unfold hCharacter
    rw [← Equiv.prod_comp e
      (fun j => walsh B (U j) ((Equiv.arrowCongr e (Equiv.refl V)) v j))]
    apply Finset.prod_congr rfl
    intro i _
    rw [hval i]
  simp only [hval]
  rw [hchar]

/--
Fixed-static restriction for a split index type: `fourierCoeff_restrict_fixedStatic_sum`
conjugated by an index splitting `e : ι ≃ S ⊕ L`. Fixing the static block to `s` and taking the
Fourier coefficient over the live block leaves the static coordinates as the character factor
`hCharacter B staticFreq s`.
-/
theorem fourierCoeff_restrict_fixedStatic_ofSplit
    {ι S L : Type*} {V : Type u}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (e : ι ≃ S ⊕ L) (G : HVertex ι V → ℝ) (s : HVertex S V)
    (liveFreq : L → V) :
    fourierCoeff B
        (fun y : HVertex L V => G (fun i => Sum.elim s y (e i))) liveFreq =
      ∑ staticFreq : S → V,
        fourierCoeff B G (fun i => Sum.elim staticFreq liveFreq (e i)) *
          hCharacter B staticFreq s := by
  classical
  set G' : HVertex (S ⊕ L) V → ℝ := fun w => G (fun i => w (e i)) with hG'
  have hLHS : (fun y : HVertex L V => G (fun i => Sum.elim s y (e i))) =
      (fun y : HVertex L V => G' (Sum.elim s y)) := by
    funext y; rfl
  rw [hLHS, fourierCoeff_restrict_fixedStatic_sum B hB G' s liveFreq]
  apply Finset.sum_congr rfl
  intro sf _
  have : fourierCoeff B G' (Sum.elim sf liveFreq) =
      fourierCoeff B G (fun i => Sum.elim sf liveFreq (e i)) := by
    rw [hG']
    exact fourierCoeff_comp_indexEquiv B G e (Sum.elim sf liveFreq)
  rw [this]

/--
Fixed-static expansion of the M₁ factor: with the static block fixed to `static`, the Fourier
coefficient over the live block of `CommonAmbientFactor F idx C 0` equals a double sum of
zoom-table Fourier coefficients, weighted by the static character `hCharacter B staticFreq static`
and by the indicator `dualFrequencyAction (C 0) T = (split frequency)`. It is obtained from
`fourierCoeff_restrict_fixedStatic_ofSplit` and the expansion of the factor.
-/
theorem m1_commonAmbientFactor_fixedStatic_expand
    {l d : ℕ} {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (e : Fin d ≃ S ⊕ L) (static : HVertex S V) (liveFreq : L → V) :
    fourierCoeff B
        (fun live : HVertex L V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C 0
            (fun i => Sum.elim static live (e i))) liveFreq =
      ∑ staticFreq : S → V,
        (∑ T : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T *
            (if dualFrequencyAction
                ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T =
                (fun i => Sum.elim staticFreq liveFreq (e i))
              then 1 else 0)) *
          hCharacter B staticFreq static := by
  rw [fourierCoeff_restrict_fixedStatic_ofSplit B hB e
    (fun y : HVertex (Fin d) V => CommonAmbient.Factor.commonAmbientFactor F idx C 0 y)
    static liveFreq]
  apply Finset.sum_congr rfl
  intro staticFreq _
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if B hB F idx C 0
    (fun i => Sum.elim staticFreq liveFreq (e i))]

/--
Cleared fixed-static form of the M₁ factor, the cleared expression in the proof of Lemma 7.2.
With the static block fixed to `static`, the live Fourier coefficient at `liveFreq` is the sum
over source frequencies `T` whose transported frequency `dualFrequencyAction (C 0) T` has live
projection `liveFreq`, each weighted by the zoom-table coefficient `Ĥ(T)` and by the character of
the static projection evaluated at `static`. It follows from
`m1_commonAmbientFactor_fixedStatic_expand` by summing out the static frequency.
-/
theorem m1_commonAmbientFactor_fixedStatic_cleared
    {l d : ℕ} {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (e : Fin d ≃ S ⊕ L) (static : HVertex S V) (liveFreq : L → V) :
    fourierCoeff B
        (fun live : HVertex L V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C 0
            (fun i => Sum.elim static live (e i))) liveFreq =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if (fun l : L =>
                dualFrequencyAction
                  ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
                    (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inr l))) =
              liveFreq
            then
              hCharacter B
                (fun s : S =>
                  dualFrequencyAction
                    ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
                      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inl s)))
                static
            else 0) := by
  classical
  rw [m1_commonAmbientFactor_fixedStatic_expand B hB F idx C e static liveFreq]
  -- For each `T`, the indicator `dualFrequencyAction (C 0) T = elim sf liveFreq ∘ e` selects
  -- `sf` = the static projection of the transported frequency and forces `liveFreq` to be its
  -- live projection.
  have key : ∀ T : Fin idx.1 → V,
      (∑ sf : S → V,
        (if dualFrequencyAction
            ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T =
            (fun i => Sum.elim sf liveFreq (e i)) then (1 : ℝ) else 0) *
          hCharacter B sf static) =
      (if (fun l : L =>
            dualFrequencyAction
              ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inr l))) = liveFreq
        then
          hCharacter B
            (fun s : S =>
              dualFrequencyAction
                ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inl s)))
            static
        else 0) := by
    intro T
    set dfT :=
      dualFrequencyAction
        ((C 0 : FullRowRankMap (Fin idx.1) (Fin d)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T with hdfT
    set staticProj : S → V := fun s => dfT (e.symm (Sum.inl s)) with hsp
    set liveProj : L → V := fun l => dfT (e.symm (Sum.inr l)) with hlp
    have hproj : Sum.elim staticProj liveProj = fun j => dfT (e.symm j) := by
      funext j; rcases j with s | l <;> rfl
    have hiff : ∀ sf : S → V,
        (dfT = (fun i => Sum.elim sf liveFreq (e i))) ↔
          (sf = staticProj ∧ liveFreq = liveProj) := by
      intro sf
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext s
          have hs := congrFun h (e.symm (Sum.inl s))
          simpa [hsp] using hs.symm
        · funext l
          have hl := congrFun h (e.symm (Sum.inr l))
          simpa [hlp] using hl.symm
      · rintro ⟨h1, h2⟩
        funext i
        rw [h1, h2, hproj]
        show dfT i = dfT (e.symm (e i))
        rw [Equiv.symm_apply_apply]
    calc
      (∑ sf : S → V,
          (if dfT = (fun i => Sum.elim sf liveFreq (e i)) then (1 : ℝ) else 0) *
            hCharacter B sf static)
          = ∑ sf : S → V,
              (if (sf = staticProj ∧ liveFreq = liveProj) then (1 : ℝ) else 0) *
                hCharacter B sf static := by
            apply Finset.sum_congr rfl
            intro sf _
            rw [if_congr (hiff sf) rfl rfl]
      _ = (if liveProj = liveFreq then hCharacter B staticProj static else 0) := by
            by_cases hlive : liveFreq = liveProj
            · rw [ite_eq_left hlive.symm,
                Finset.sum_eq_single staticProj
                  (fun sf _ hsf => by rw [ite_eq_right (fun h => hsf h.1), zero_mul])
                  (fun h => absurd (Finset.mem_univ staticProj) h)]
              rw [ite_eq_left (And.intro rfl hlive), one_mul]
            · have hne : liveProj ≠ liveFreq := fun h => hlive h.symm
              rw [ite_eq_right hne]
              apply Finset.sum_eq_zero
              intro sf _
              rw [ite_eq_right (fun h => hlive h.2), zero_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← key T, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro sf _
  ring

end Grassmann.Pseudorandom
