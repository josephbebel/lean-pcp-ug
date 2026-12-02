import PCP.MRLowDegree.Theorem21.NonzeroOffDiagonalBridge
import PCP.MRLowDegree.Section5.LineEventVariance

/-!
# Subfield-line variance for the nonzero Theorem 21 sampler

The point-density variance bound in `PCP.MRLowDegree.Theorem21.NonzeroOffDiagonalBridge`
cannot be improved to `1 / |K|` in general: a point event pulled back through the product-sampler
change of variables is still just a point event.  The subfield sampler estimate of
Moshkovitz–Raz applies after averaging over the subfield line through the sampled point.  This
file proves that line-density variance bound (global agreement density divided by `|K|`) on the
two-view and single-view product samplers and on the nonzero Figure 8 sampler itself.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m : ℕ}

omit [Algebra K F] in
/-- Uniform averages are invariant under finite equivalences. -/
theorem uniformAvg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    Probability.avg (fun ω : Ω => f (e ω)) = Probability.avg f := by
  classical
  unfold Probability.avg
  have hcard : Fintype.card Ω = Fintype.card Ω' := Fintype.card_congr e
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv e
    (fun ω : Ω => f (e ω)) f (fun _ω => rfl)

omit [Algebra K F] in
/-- Averaging a function of the first product coordinate ignores the second coordinate. -/
theorem uniformAvg_prod_fst_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    Probability.avg (fun p : A × B => f p.1) = Probability.avg f := by
  rw [avg_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro a
  unfold Probability.avg
  have hcard : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/--
The two-view product sample space is equivalent to a subfield-line sample
`(direction, point)` times independent remaining randomness.
-/
def manifoldNonzeroBridgeLineProjectionEquiv :
    ((ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)) ≃
      ((ManifoldDirection K m × ManifoldAmbient F m) ×
        (ManifoldNonzeroCore F × ManifoldDirection K m × ManifoldNonzeroHyper K m)) where
  toFun := fun sample =>
    ((sample.2.1.1, sample.1.2), (sample.1.1, sample.2.1.2, sample.2.2))
  invFun := fun sample =>
    ((sample.2.1, sample.1.2), ((sample.1.1, sample.2.2.1), sample.2.2.2))
  left_inv := by
    intro sample
    rcases sample with ⟨⟨c, x⟩, ⟨⟨y₁, y₂⟩, h₂⟩⟩
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨y₁, x⟩, ⟨c, y₂, h₂⟩⟩
    rfl

omit [Algebra K F] in
/--
The projected `(subfield direction, ambient point)` coordinate of the two-view product sample
is uniform.
-/
theorem uniformAvg_manifoldNonzeroBridgeLineProjection_eq
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (f : (ManifoldDirection K m × ManifoldAmbient F m) → ℝ) :
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        f (sample.2.1.1, sample.1.2)) =
      Probability.avg f := by
  classical
  let leftover :=
    ManifoldNonzeroCore F × ManifoldDirection K m × ManifoldNonzeroHyper K m
  let e : ((ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)) ≃
      ((ManifoldDirection K m × ManifoldAmbient F m) × leftover) :=
    manifoldNonzeroBridgeLineProjectionEquiv (K := K) (F := F) (m := m)
  calc
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        f (sample.2.1.1, sample.1.2))
        =
      Probability.avg (fun sample : (ManifoldDirection K m × ManifoldAmbient F m) × leftover =>
        f sample.1) := by
        exact uniformAvg_equiv e (fun sample :
          (ManifoldDirection K m × ManifoldAmbient F m) × leftover => f sample.1)
    _ = Probability.avg f := by
        exact uniformAvg_prod_fst_eq f

/--
Line-averaged agreement density of `B` and `P` along the subfield line through the sampled
ambient point in the first subfield direction of the two-view product sample.
-/
def manifoldNonzeroBridgeSubfieldLineDensity
    [Fintype F]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F)
    (sample :
      (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (sample.2.1.1, sample.1.2)

/--
Subfield line-sampler variance for the two-view product sample: after
averaging agreement along the first subfield line, the centered second moment
is bounded by the global agreement density divided by `|K|`.
-/
theorem manifoldNonzeroBridgeSubfieldLineDensity_variance_le_global_div_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        (manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P / (Fintype.card K : ℝ) := by
  classical
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  have hline :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := m) E
  have havg :
      Probability.avg (fun sample :
          (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
            (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
          (manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) =
        Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
          (subfieldLineEventDensity (K := K) (F := F) E sample -
            eventProb E) ^ (2 : ℕ)) := by
    exact uniformAvg_manifoldNonzeroBridgeLineProjection_eq
      (K := K) (F := F) (m := m)
      (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F) E sample -
          eventProb E) ^ (2 : ℕ))
  rw [havg]
  simpa [E, manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using hline

/--
Normalized form of the two-view line-sampler variance bound (`≤ 1 / |K|`), using that the
global agreement density is at most one.
-/
theorem manifoldNonzeroBridgeSubfieldLineDensity_variance_le_inv_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        (manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  have hvariance :=
    manifoldNonzeroBridgeSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P
  have hglobal :
      manifoldNonzeroBridgeGlobalDensity (F := F) B P ≤ 1 := by
    simpa [manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  exact hvariance.trans
    (div_le_div_of_nonneg_right hglobal (Nat.cast_nonneg _))

/--
The single-view product sample space is equivalent to a subfield-line sample
times independent remaining randomness.
-/
def manifoldNonzeroBridgeSingleLineProjectionEquiv :
    ManifoldNonzeroBridgeSample K F m ≃
      ((ManifoldDirection K m × ManifoldAmbient F m) ×
        (ManifoldNonzeroCore F × ManifoldDirection K m)) where
  toFun := fun sample => ((sample.2.1, sample.1.2), (sample.1.1, sample.2.2))
  invFun := fun sample => ((sample.2.1, sample.1.2), (sample.1.1, sample.2.2))
  left_inv := by
    intro sample
    rcases sample with ⟨⟨c, x⟩, ⟨y₁, y₂⟩⟩
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨y₁, x⟩, ⟨c, y₂⟩⟩
    rfl

omit [Algebra K F] in
/--
The projected `(subfield direction, ambient point)` coordinate of the
single-view bridge sample is uniform.
-/
theorem uniformAvg_manifoldNonzeroBridgeSingleLineProjection_eq
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (f : (ManifoldDirection K m × ManifoldAmbient F m) → ℝ) :
    Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
        f (sample.2.1, sample.1.2)) =
      Probability.avg f := by
  classical
  let leftover := ManifoldNonzeroCore F × ManifoldDirection K m
  let e : ManifoldNonzeroBridgeSample K F m ≃
      ((ManifoldDirection K m × ManifoldAmbient F m) × leftover) :=
    manifoldNonzeroBridgeSingleLineProjectionEquiv (K := K) (F := F) (m := m)
  calc
    Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
        f (sample.2.1, sample.1.2))
        =
      Probability.avg (fun sample : (ManifoldDirection K m × ManifoldAmbient F m) × leftover =>
        f sample.1) := by
        exact uniformAvg_equiv e (fun sample :
          (ManifoldDirection K m × ManifoldAmbient F m) × leftover => f sample.1)
    _ = Probability.avg f := by
        exact uniformAvg_prod_fst_eq f

/--
Line-averaged agreement density along the first subfield line of the single-view product
sample.
-/
def manifoldNonzeroBridgeSingleSubfieldLineDensity
    [Fintype F]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F)
    (sample : ManifoldNonzeroBridgeSample K F m) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (sample.2.1, sample.1.2)

/--
Subfield line-sampler variance for the single-view product sample: the centered second moment
of the line density is at most the global agreement density divided by `|K|`.
-/
theorem manifoldNonzeroBridgeSingleSubfieldLineDensity_variance_le_global_div_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
        (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P sample -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P / (Fintype.card K : ℝ) := by
  classical
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  have hline :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := m) E
  have havg :
      Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
          (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P sample -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) =
        Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
          (subfieldLineEventDensity (K := K) (F := F) E sample -
            eventProb E) ^ (2 : ℕ)) := by
    exact uniformAvg_manifoldNonzeroBridgeSingleLineProjection_eq
      (K := K) (F := F) (m := m)
      (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F) E sample -
          eventProb E) ^ (2 : ℕ))
  rw [havg]
  simpa [E, manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using hline

/--
Line-averaged agreement density on the nonzero Figure 8 sampler.
The line direction is the first sampled subfield direction `y₁` and the line is
based at the queried point.
-/
def manifoldNonzeroSubfieldLineDensity
    [Fintype F]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F)
    (R : ManifoldLDTNonzeroSample K F m) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (R.2.y₁, manifoldNonzeroQuery (K := K) (F := F) (m := m) R)

/--
The nonzero Figure 8 sampler has the same subfield-line variance
bound as the product-sampler coordinates: global agreement density divided by `|K|`.
-/
theorem manifoldNonzeroSubfieldLineDensity_variance_le_global_div_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun R : ManifoldLDTNonzeroSample K F m =>
        (manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      manifoldNonzeroBridgeGlobalDensity (F := F) B P / (Fintype.card K : ℝ) := by
  classical
  have hbridge :=
    manifoldNonzeroBridgeSingleSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P
  have havg :
      Probability.avg (fun R : ManifoldLDTNonzeroSample K F m =>
          (manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) =
        Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
            (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P sample -
              manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) := by
    calc
      Probability.avg (fun R : ManifoldLDTNonzeroSample K F m =>
          (manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ))
          =
        Probability.avg (fun R : ManifoldLDTNonzeroSample K F m =>
          (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P
              (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R) -
            manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) := by
          apply Probability.avg_eq_of_const
          intro R
          cases R with
          | mk t rest =>
            cases rest with
            | mk z rest2 =>
            cases rest2 with
            | mk y1 rest3 =>
            cases rest3 with
            | mk y2 rest4 =>
            cases rest4 with
            | mk t1 t2 =>
              simp [manifoldNonzeroSubfieldLineDensity,
                manifoldNonzeroBridgeSingleSubfieldLineDensity,
                manifoldNonzeroBridgeEquiv, manifoldNonzeroQuery, manifoldNonzeroToFull,
                manifoldQuery, ManifoldLDTRest.y₁, ManifoldLDTRest.t₁,
                ManifoldLDTRest.t₂, ManifoldLDTRest.y₂]
      _ =
        Probability.avg (fun sample : ManifoldNonzeroBridgeSample K F m =>
            (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P sample -
              manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) := by
          exact uniformAvg_equiv
            (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m))
            (fun sample : ManifoldNonzeroBridgeSample K F m =>
              (manifoldNonzeroBridgeSingleSubfieldLineDensity (K := K) (F := F) B P sample -
                manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ))
  rw [havg]
  exact hbridge

/--
Normalized form (`≤ 1 / |K|`) of the subfield-line variance bound on the nonzero Figure 8
sampler.
-/
theorem manifoldNonzeroSubfieldLineDensity_variance_le_inv_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun R : ManifoldLDTNonzeroSample K F m =>
        (manifoldNonzeroSubfieldLineDensity (K := K) (F := F) B P R -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  have hvariance :=
    manifoldNonzeroSubfieldLineDensity_variance_le_global_div_card
      (K := K) (F := F) (m := m) B P
  have hglobal :
      manifoldNonzeroBridgeGlobalDensity (F := F) B P ≤ 1 := by
    simpa [manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  exact hvariance.trans
    (div_le_div_of_nonneg_right hglobal (Nat.cast_nonneg _))

end

end
end PCP.MRLowDegree
