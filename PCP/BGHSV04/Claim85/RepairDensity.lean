import PCP.BGHSV04.Claim85.Sampling
import PCP.BGHSV04.Claim85.SamplingAssembly

/-!
# Claim 8.5: the three bad events under a small-bias sampler

For a `λ`-biased direction sampler with nonzero directions, this file bounds the probabilities, over
the canonical lines (`canonicalLineCarrier`: a direction and one base point per parallel line), of
the three bad events of Claim 8.5 in §8.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*: the line is `1/3`-far from the
corrected polynomial, the line over-samples the input locations `A`, or it under-samples the input
mismatches `B`. Combined with the deterministic argument of `PCP.BGHSV04.Claim85.SamplingAssembly`,
this gives a lower bound `1 - δ/4` on the probability of the line-repair event
(`claim85_canonical_line_repair_probability_ge_of_smallBias`).
-/

namespace PCP.BGHSV04
section

open DHK
open PCP.MRLowDegree
open PCP.RobustLTC Probability Codes

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y] [Nonempty Y]

omit [Fintype Y] [Nonempty Y] in
/-- If `p` is the restriction of `corrected` to the line `s`, the relative distance between
`actual` and `p` on the line equals the density of the event `actual ≠ corrected` on the line. -/
theorem relativeDistance_eq_finiteFieldLineEventDensity {m : ℕ}
    (actual corrected : (Fin m → F) → F)
    (direction : Y → (Fin m → F))
    (pivot : Y → Fin m)
    (s : canonicalLineCarrier (F := F) pivot)
    (p : Polynomial F)
    (hpoly : ∀ t : F, p.eval t = corrected
      (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t)) :
    relativeDistance
        (fun t : F => actual
          (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
        (fun t : F => p.eval t) =
      finiteFieldLineEventDensity (F := F)
        (fun x => actual x ≠ corrected x) direction (s.1, s.2.1) := by
  unfold RobustLTC.relativeDistance RobustLTC.hammingDistance
  simp_rw [hpoly]
  unfold finiteFieldLineEventDensity Probability.avg
  have hcard :
      ((Finset.univ.filter (fun t : F =>
        actual (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t) ≠
          corrected (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))).card : ℝ) =
        ∑ t : F, Agreement.propIndicator
          (actual (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t) ≠
            corrected (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t)) := by
    rw [Finset.card_filter]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _ht
    by_cases h : actual (s.2.1 + subfieldLineMap (K := F) (F := F) m
        (direction s.1) t) ≠ corrected (s.2.1 + subfieldLineMap (K := F) (F := F) m
        (direction s.1) t) <;> simp [Agreement.propIndicator, h]
  rw [hcard]

/-- **Proof-line bad event.** If `actual` disagrees with `corrected` on at most a quarter of
`F^m`, the probability that a canonical line is `1/3`-far from the corrected line polynomial is at
most `Pr[actual ≠ corrected] · (1/|F| + λ) / (1/12)²`. -/
theorem claim85_canonical_proof_bad_probability_le_of_smallBias {m : ℕ}
    (actual corrected : (Fin m → F) → F)
    (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F)
    (hpoly : ∀ (s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir)) (t : F),
      (correctedPoly s).eval t = corrected
        (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
    (lambda : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hglobal : eventProb (fun x => actual x ≠ corrected x) ≤ 1 / 4) :
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        (1 / 3 : ℝ) ≤ relativeDistance
          (fun t : F => actual
            (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
          (fun t : F => (correctedPoly s).eval t)) ≤
      eventProb (fun x => actual x ≠ corrected x) *
        (1 / (Fintype.card F : ℝ) + lambda) / (1 / 12 : ℝ) ^ (2 : ℕ) := by
  let M : (Fin m → F) → Prop := fun x => actual x ≠ corrected x
  have hdev := finiteFieldLineEventDensity_deviation_le_of_smallBias
    (F := F) M direction lambda hsmall hlambda (ε := 1 / 12) (by norm_num)
  have hcanon := finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier_of_nonzero
    (F := F) M direction hdir (ε := 1 / 12)
  have hsubset :
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
          (1 / 3 : ℝ) ≤ relativeDistance
            (fun t : F => actual
              (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
            (fun t : F => (correctedPoly s).eval t)) ≤
        eventProb (fun s : canonicalLineCarrier (F := F)
            (nonzeroDirectionPivot (F := F) direction hdir) =>
          (1 / 12 : ℝ) ≤ |finiteFieldLineEventDensity (F := F) M direction
              (s.1, s.2.1) - eventProb M|) := by
    apply eventProb_mono
    intro s hs
    have hrel := relativeDistance_eq_finiteFieldLineEventDensity
      (F := F) actual corrected direction
        (nonzeroDirectionPivot (F := F) direction hdir) s (correctedPoly s) (hpoly s)
    have hdensity : (1 / 3 : ℝ) ≤
        finiteFieldLineEventDensity (F := F) M direction (s.1, s.2.1) := by
      rw [← hrel]
      exact hs
    have hnonneg : 0 ≤
        finiteFieldLineEventDensity (F := F) M direction (s.1, s.2.1) - eventProb M := by
      linarith [hglobal]
    rw [abs_of_nonneg hnonneg]
    linarith [hdensity, hglobal]
  calc
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        (1 / 3 : ℝ) ≤ relativeDistance
          (fun t : F => actual
            (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
          (fun t : F => (correctedPoly s).eval t)) ≤
        eventProb (fun s : canonicalLineCarrier (F := F)
            (nonzeroDirectionPivot (F := F) direction hdir) =>
          (1 / 12 : ℝ) ≤ |finiteFieldLineEventDensity (F := F) M direction
              (s.1, s.2.1) - eventProb M|) := hsubset
    _ = eventProb (fun sample : Y × (Fin m → F) =>
          (1 / 12 : ℝ) ≤ |finiteFieldLineEventDensity (F := F) M direction sample -
            eventProb M|) := hcanon.symm
    _ ≤ eventProb M * (1 / (Fintype.card F : ℝ) + lambda) /
          (1 / 12 : ℝ) ^ (2 : ℕ) := hdev

/-- **Input-density bad event.** Under `hparam`, the probability that a canonical line has
`A`-density above `(1 + δ/648) · Pr[A]` is at most `δ/12`. -/
theorem claim85_canonical_input_density_bad_probability_le_of_smallBias {m : ℕ}
    (A : (Fin m → F) → Prop)
    (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (lambda δ : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hdelta : 0 < δ)
    (hmu : 0 < eventProb A)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * eventProb A) ≤ δ / 12) :
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        (1 + δ / 648) * eventProb A <
          finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1)) ≤ δ / 12 := by
  have hdev := finiteFieldLineEventDensity_deviation_le_of_smallBias
    (F := F) A direction lambda hsmall hlambda
      (ε := δ * eventProb A / 648) (by positivity)
  have hcanon := finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier_of_nonzero
    (F := F) A direction hdir (ε := δ * eventProb A / 648)
  have hsubset :
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        (1 + δ / 648) * eventProb A <
          finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1)) ≤
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) A direction
            (s.1, s.2.1) - eventProb A|) := by
    apply eventProb_mono
    intro s hs
    have hnonneg : 0 ≤
        finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) - eventProb A := by
      nlinarith [hs, hmu]
    rw [abs_of_nonneg hnonneg]
    nlinarith [hs]
  calc
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        (1 + δ / 648) * eventProb A <
          finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1)) ≤
        eventProb (fun s : canonicalLineCarrier (F := F)
            (nonzeroDirectionPivot (F := F) direction hdir) =>
          δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) A direction
              (s.1, s.2.1) - eventProb A|) := hsubset
    _ = eventProb (fun sample : Y × (Fin m → F) =>
          δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) A direction sample -
            eventProb A|) := hcanon.symm
    _ ≤ eventProb A * (1 / (Fintype.card F : ℝ) + lambda) /
          (δ * eventProb A / 648) ^ (2 : ℕ) := hdev
    _ ≤ δ / 12 := by
      have hμne : eventProb A ≠ 0 := ne_of_gt hmu
      have hδne : δ ≠ 0 := ne_of_gt hdelta
      convert hparam using 1
      field_simp [hμne, hδne]
      ring

/-- **Input-mismatch bad event.** For `B ⊆ A`, under `hparam`, the probability that a canonical
line has `B`-density below `Pr[B] - (δ/648) · Pr[A]` is at most `δ/12`. -/
theorem claim85_canonical_input_mismatch_density_bad_probability_le_of_smallBias {m : ℕ}
    (A B : (Fin m → F) → Prop)
    (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (lambda δ : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hdelta : 0 < δ)
    (hmu : 0 < eventProb A) (hsub : ∀ x, B x → A x)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * eventProb A) ≤ δ / 12) :
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) <
          eventProb B - δ / 648 * eventProb A) ≤ δ / 12 := by
  have hB_le : eventProb B ≤ eventProb A := by
    apply eventProb_mono
    intro x hx
    exact hsub x hx
  have hdev := finiteFieldLineEventDensity_deviation_le_of_smallBias
    (F := F) B direction lambda hsmall hlambda
      (ε := δ * eventProb A / 648) (by positivity)
  have hcanon := finiteFieldLineEventDensity_deviation_eventProb_eq_canonicalCarrier_of_nonzero
    (F := F) B direction hdir (ε := δ * eventProb A / 648)
  have hsubset :
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) <
          eventProb B - δ / 648 * eventProb A) ≤
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) B direction
            (s.1, s.2.1) - eventProb B|) := by
    apply eventProb_mono
    intro s hs
    have heps : 0 < δ * eventProb A / 648 := by positivity
    have hnonpos :
        finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) - eventProb B ≤ 0 := by
      linarith [hs, heps]
    rw [abs_of_nonpos hnonpos]
    linarith [hs]
  calc
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) =>
        finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) <
          eventProb B - δ / 648 * eventProb A) ≤
        eventProb (fun s : canonicalLineCarrier (F := F)
            (nonzeroDirectionPivot (F := F) direction hdir) =>
          δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) B direction
              (s.1, s.2.1) - eventProb B|) := hsubset
    _ = eventProb (fun sample : Y × (Fin m → F) =>
          δ * eventProb A / 648 ≤ |finiteFieldLineEventDensity (F := F) B direction sample -
            eventProb B|) := hcanon.symm
    _ ≤ eventProb B * (1 / (Fintype.card F : ℝ) + lambda) /
          (δ * eventProb A / 648) ^ (2 : ℕ) := hdev
    _ ≤ eventProb A * (1 / (Fintype.card F : ℝ) + lambda) /
          (δ * eventProb A / 648) ^ (2 : ℕ) := by
      apply div_le_div_of_nonneg_right
      exact mul_le_mul_of_nonneg_right hB_le (by positivity)
      positivity
    _ ≤ δ / 12 := by
      have hμne : eventProb A ≠ 0 := ne_of_gt hmu
      have hδne : δ ≠ 0 := ne_of_gt hdelta
      convert hparam using 1
      field_simp [hμne, hδne]
      ring

/-- **Claim 8.5 under a small-bias sampler.** If `actual` is `1/4`-close to `corrected`, the input
mismatches satisfy `δ' · Pr[A] ≤ Pr[B]` with `B ⊆ A` and `δ < δ' ≤ 1`, and the parameter
conditions hold, then a random canonical line satisfies the local repair event
`claim85LocalRepairEvent` (degree `d`, input threshold `δ' - δ/324`) with probability at least
`1 - δ/4`. -/
theorem claim85_canonical_line_repair_probability_ge_of_smallBias {m : ℕ}
    (actual corrected : (Fin m → F) → F)
    (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F)
    (hpoly : ∀ (s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir)) (t : F),
      (correctedPoly s).eval t = corrected
        (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
    (A B : (Fin m → F) → Prop) (hsub : ∀ x, B x → A x)
    (lambda δ δ' : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hdelta : 0 < δ) (hmu : 0 < eventProb A)
    (hglobal : eventProb (fun x => actual x ≠ corrected x) ≤ 1 / 4)
    (hglobal_input : δ' * eventProb A ≤ eventProb B)
    (hdelta_lt : δ < δ') (hdelta'_le_one : δ' ≤ 1)
    {d : ℕ} (hdegree : ∀ s, (correctedPoly s).natDegree ≤ d)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * eventProb A) ≤ δ / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ δ / 12)
    (hdegree_param : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : d + 1 ≤ Fintype.card F) :
    1 - δ / 4 ≤
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        claim85LocalRepairEvent
          (fun _ t => actual
            (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
          correctedPoly
          (claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1)))
          d (δ' - δ / 324) s) := by
  let L := canonicalLineCarrier (F := F)
    (nonzeroDirectionPivot (F := F) direction hdir)
  have hLnonempty : Nonempty L := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : Nonempty L := hLnonempty
  have hproof_bad : eventProb (fun s : L =>
      (1 / 3 : ℝ) ≤ relativeDistance
        (fun t : F => actual
          (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
        (fun t : F => (correctedPoly s).eval t)) ≤ δ / 12 := by
    apply (claim85_canonical_proof_bad_probability_le_of_smallBias
      actual corrected direction hdir correctedPoly hpoly lambda hsmall hlambda hglobal).trans
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hglobal (by positivity)) (by positivity)).trans
    simpa [mul_comm] using hproof_param
  have hinput_bad : eventProb (fun s : L =>
      (1 + δ / 648) * eventProb A <
        finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1)) ≤ δ / 12 := by
    exact claim85_canonical_input_density_bad_probability_le_of_smallBias
      A direction hdir lambda δ hsmall hlambda hdelta hmu hparam
  have hmismatch_bad : eventProb (fun s : L =>
      finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) <
        eventProb B - δ / 648 * eventProb A) ≤ δ / 12 := by
    exact claim85_canonical_input_mismatch_density_bad_probability_le_of_smallBias
      A B direction hdir lambda δ hsmall hlambda hdelta hmu hsub hparam
  have hmismatch_le : ∀ s : L,
      finiteFieldLineEventDensity (F := F) B direction (s.1, s.2.1) ≤
        finiteFieldLineEventDensity (F := F) A direction (s.1, s.2.1) := by
    intro s
    unfold finiteFieldLineEventDensity
    apply Probability.avg_le_avg
    intro t
    by_cases hb : B (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t)
    · have ha := hsub _ hb
      simp [Agreement.propIndicator, hb, ha]
    · simp [Agreement.propIndicator, hb]
      positivity
  have hassembly := claim85_good_line_repair_probability_ge
    (L := L) (F := F)
    (actual := fun s t => actual
      (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
    (corrected := correctedPoly)
    (inputDensity := fun s => finiteFieldLineEventDensity (F := F) A direction
      (s.1, s.2.1))
    (mismatchDensity := fun s => finiteFieldLineEventDensity (F := F) B direction
      (s.1, s.2.1))
    (d := d) (μI := eventProb A) (μB := eventProb B) (δ := δ) (δ' := δ')
    (hIpos := hmu) (hdelta := hdelta) (hdelta_lt := hdelta_lt)
    (hdelta'_le_one := hdelta'_le_one) (hglobal := hglobal_input)
    (hcorrected := hdegree) (hmismatch_le := hmismatch_le)
    (hproof_bad := hproof_bad) (hinput_bad := hinput_bad)
    (hmismatch_bad := hmismatch_bad) (hdegree := hdegree_param) (hcard := hcard)
  exact hassembly

end
end
end PCP.BGHSV04
