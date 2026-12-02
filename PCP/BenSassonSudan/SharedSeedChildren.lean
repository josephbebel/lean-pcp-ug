import PCP.BenSassonSudan.Composition
import PCP.BenSassonSudan.Recursive.Family
import PCP.BenSassonSudan.Parameterized.TopCoefficient
import PCP.BGHSV05.FieldCSP.SharedSeed

/-!
# Section 5 child verifiers on a shared random seed

The two child verifiers used by the field-CSP verifier of the Ben-Sasson–Goldreich–Harsha–
Sudan–Vadhan formalization (`PCP.BGHSV05.FieldCSP`) are built on *product* random-string spaces:

* `vanishingPCPPVerifier` samples the inner Reed–Solomon random string and the quotient-identity
  point independently, so its random strings range over `Rand × S`;
* the structured recursive step pads both branches to a common child random-string type, so its
  random strings range over `structuredRecursiveRandom L1 L00 Rand`.

In both cases the soundness proof is a *case split* in which each case is bounded by an event
depending on only one of the components, so no independence is used. This file rebuilds both
children on a single shared seed: the components are balanced images of the seed
(`PCP.BGHSV05.IsBalanced`), which preserves every event probability, and the randomness
complexity becomes the *maximum* of the component complexities instead of their sum
(`vanishingSeedPCPPVerifier`, `structuredBranchTapePCPPVerifier_at_degree_succ`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ProofIndex Rand : Type*} [Fintype ProofIndex] [Fintype Rand]
variable {q d' : ℕ}
variable {s : ℝ → ℝ}

/-! ## Randomness bounds -/

/-- `rsRandomnessBitsBound k ≤ k + 6 (log₂(n + 1) + 1)` for every `n ≥ k`: a form of
`rsRandomnessBitsBound_le_dimension_add_six_log` without the hypothesis `k > 6` and with the
logarithm taken at any larger argument. -/
theorem rsRandomnessBitsBound_le_add_six_log_of_le (k n : ℕ) (hkn : k ≤ n) :
    rsRandomnessBitsBound k ≤ k + 6 * (Nat.log 2 (n + 1) + 1) := by
  by_cases hk : k ≤ 6
  · rw [rsRandomnessBitsBound_of_le_six k hk]
    omega
  · have h := rsRandomnessBitsBound_le_dimension_add_six_log k (by omega)
    have hlog : Nat.log 2 (k - 6) ≤ Nat.log 2 (n + 1) :=
      Nat.log_mono_right (by omega)
    omega

/-! ## The vanishing composition on a shared seed -/

/-- The Lemma 7 query schedule, with the inner seed and the sampled
quotient-identity point both derived from one shared seed. -/
def vanishingSeedQuery (S : Finset F) {Seed : Type*}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (pR : Seed → Rand) (pS : Seed → S) :
    Seed → Fin (q + 2) → S ⊕ (S ⊕ ProofIndex) :=
  fun r => vanishingQuery S V (pR r, pS r)

/-- The Lemma 7 acceptance predicate on a shared seed. -/
def vanishingSeedAccept (S H : Finset F) {Seed : Type*}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (pR : Seed → Rand) (pS : Seed → S) :
    Seed → (Fin (q + 2) → F) → Prop :=
  fun r a => vanishingAccept S H V (pR r, pS r) a

/-- Completeness of the shared-seed vanishing composition: acceptance holds for every random
string of the product schedule, hence for every seed. -/
theorem vanishingSeedCompleteness (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    {Seed : Type*}
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s)
    (pR : Seed → Rand) (pS : Seed → S) :
    ∀ p : Word S F, p ∈ vanishingReedSolomonCode S H d →
      ∃ π : S ⊕ ProofIndex → F, ∀ r : Seed,
        vanishingSeedAccept S H V pR pS r
          (fun i => Sum.elim p π (vanishingSeedQuery S V pR pS r i)) := by
  intro p hp
  obtain ⟨π, hπ⟩ := vanishingCompleteness S H d hHd V p hp
  exact ⟨π, fun r => hπ (pR r, pS r)⟩

/-- The inner Reed–Solomon case of the shared-seed soundness proof: the balanced seed map
`pR` preserves the rejection probability of the inner verifier. -/
theorem vanishingSeedSoundness_base (S : Finset F)
    {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S d') s)
    (pR : Seed → Rand) (hpR : PCP.BGHSV05.IsBalanced pR)
    (t : Word S F) (ρ : ProofIndex → F) :
    Probability.eventProb (fun r : Seed =>
        ¬ V.accept (pR r) (fun i => Sum.elim t ρ (V.query (pR r) i))) =
      Probability.eventProb (fun R : Rand =>
        ¬ V.accept R (fun i => Sum.elim t ρ (V.query R i))) :=
  PCP.BGHSV05.eventProb_comp_of_isBalanced hpR
    (fun R : Rand => ¬ V.accept R (fun i => Sum.elim t ρ (V.query R i)))

omit [Field F] in
/-- The sampled-point case of the shared-seed soundness proof: the probability over the seed that
`p` and `gt` differ at the sampled point is their relative distance. -/
theorem vanishingSeedSoundness_point (S : Finset F)
    {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (pS : Seed → S) (hpS : PCP.BGHSV05.IsBalanced pS) (p gt : Word S F) :
    Probability.eventProb (fun r : Seed => p (pS r) ≠ gt (pS r)) =
      relativeDistance p gt := by
  calc
    Probability.eventProb (fun r : Seed => p (pS r) ≠ gt (pS r))
        = Probability.eventProb (fun a : S => p a ≠ gt a) :=
          PCP.BGHSV05.eventProb_comp_of_isBalanced hpS (fun a : S => p a ≠ gt a)
    _ = relativeDistance p gt := eventProb_mismatch_eq_relativeDistance p gt

/-- Soundness of the vanishing composition on a shared seed, with the same bound
`min (s (δ/2)) (δ/2)` as `vanishingSoundness`: the two components of the random string are
balanced images of the seed, so their marginal probabilities are unchanged. -/
theorem vanishingSeedSoundness (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    (hS : S.Nonempty) [Nonempty Rand]
    {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (pR : Seed → Rand) (pS : Seed → S)
    (hpR : PCP.BGHSV05.IsBalanced pR) (hpS : PCP.BGHSV05.IsBalanced pS)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s)
    {δ : ℝ} (p : Word S F)
    (hfar : δ ≤ distanceFromCode (vanishingReedSolomonCode S H d) p)
    (π : S ⊕ ProofIndex → F) :
    min (s (δ / 2)) (δ / 2) ≤
      Probability.eventProb (fun r : Seed =>
        ¬ vanishingSeedAccept S H V pR pS r
          (fun i => Sum.elim p π (vanishingSeedQuery S V pR pS r i))) := by
  have hSne : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let : Nonempty S := hSne
  let t : Word S F := fun a => π (Sum.inl a)
  let ρ : ProofIndex → F := fun b => π (Sum.inr b)
  have hbaseView (r : Seed) :
      (fun i : Fin q =>
        Sum.elim p π (vanishingQuery S V (pR r, pS r) (Fin.castAdd 2 i))) =
      (fun i : Fin q => Sum.elim t ρ (V.query (pR r) i)) := by
    funext i
    rw [vanishingQuery_base]
    cases hqi : V.query (pR r) i <;> simp [liftBaseQuery, t, ρ]
  by_cases hfarQ : δ / 2 ≤ distanceFromCode
      (reedSolomonCode S (d - H.card)) t
  · have hbase := V.soundness (δ / 2) t hfarQ ρ
    have hmono :
        Probability.eventProb (fun r : Seed =>
          ¬ V.accept (pR r) (fun i => Sum.elim t ρ (V.query (pR r) i))) ≤
          Probability.eventProb (fun r : Seed =>
            ¬ vanishingSeedAccept S H V pR pS r
              (fun i => Sum.elim p π (vanishingSeedQuery S V pR pS r i))) := by
      apply Probability.eventProb_mono
      intro r hr hcomp
      apply hr
      have hV : V.accept (pR r)
          (fun i => Sum.elim p π
            (vanishingQuery S V (pR r, pS r) (Fin.castAdd 2 i))) := hcomp.1
      rw [hbaseView r] at hV
      exact hV
    calc
      min (s (δ / 2)) (δ / 2) ≤ s (δ / 2) := min_le_left _ _
      _ ≤ Probability.eventProb (fun R : Rand =>
          ¬ V.accept R (fun i => Sum.elim t ρ (V.query R i))) := hbase
      _ = Probability.eventProb (fun r : Seed =>
          ¬ V.accept (pR r) (fun i => Sum.elim t ρ (V.query (pR r) i))) :=
        (vanishingSeedSoundness_base S V pR hpR t ρ).symm
      _ ≤ _ := hmono
  · have hclose : distanceFromCode
        (reedSolomonCode S (d - H.card)) t < δ / 2 := lt_of_not_ge hfarQ
    have hRSnonempty : (reedSolomonCode S (d - H.card)).Nonempty :=
      ⟨fun _ => 0, zero_mem_reedSolomonCode S (d - H.card)⟩
    obtain ⟨c, hc, htc⟩ :=
      exists_codeword_lt_of_distanceFromCode_lt hRSnonempty hclose
    obtain ⟨Q, hQdeg, hcQ⟩ := (mem_reedSolomonCode_iff S (d - H.card) c).mp hc
    let g : Word S F := fun a => (vanishingPolynomial H).eval (a : F)
    let gt : Word S F := fun a => g a * t a
    let gQ : Word S F := fun a => g a * evaluationTable S Q a
    have htcQ : relativeDistance t (evaluationTable S Q) < δ / 2 := by
      simpa [hcQ] using htc
    have hgQmem : gQ ∈ vanishingReedSolomonCode S H d := by
      apply (mem_vanishingReedSolomonCode_iff_factorized S H d hHd gQ).mpr
      refine ⟨Q, hQdeg, ?_⟩
      funext a
      simp [gQ, g, evaluationTable, Polynomial.eval_mul]
    have hglobal : δ ≤ relativeDistance p gQ :=
      hfar.trans (distanceFromCode_le hgQmem)
    have htriangle : relativeDistance p gQ ≤
        relativeDistance p gt + relativeDistance gt gQ :=
      relativeDistance_triangle p gt gQ
    have hcontract : relativeDistance gt gQ ≤
        relativeDistance t (evaluationTable S Q) := by
      simpa [gt, gQ] using
        (relativeDistance_mul_left_le g t (evaluationTable S Q))
    have hhalf : δ / 2 ≤ relativeDistance p gt := by linarith
    have hprob :
        Probability.eventProb (fun r : Seed => p (pS r) ≠ g (pS r) * t (pS r)) =
          relativeDistance p gt := by
      simpa [gt] using vanishingSeedSoundness_point S pS hpS p gt
    have hmono :
        Probability.eventProb (fun r : Seed => p (pS r) ≠ g (pS r) * t (pS r)) ≤
          Probability.eventProb (fun r : Seed =>
            ¬ vanishingSeedAccept S H V pR pS r
              (fun i => Sum.elim p π (vanishingSeedQuery S V pR pS r i))) := by
      apply Probability.eventProb_mono
      intro r hr hcomp
      apply hr
      have heq := hcomp.2
      change
        Sum.elim p π (vanishingQuery S V (pR r, pS r) (inputCheckSlot q)) =
          (vanishingPolynomial H).eval ((pS r : S) : F) *
            Sum.elim p π
              (vanishingQuery S V (pR r, pS r) (quotientCheckSlot q)) at heq
      rw [vanishingQuery_input, vanishingQuery_quotient] at heq
      simpa [g, gt, t] using heq
    calc
      min (s (δ / 2)) (δ / 2) ≤ δ / 2 := min_le_right _ _
      _ ≤ Probability.eventProb (fun r : Seed => p (pS r) ≠ g (pS r) * t (pS r)) :=
        hhalf.trans_eq hprob.symm
      _ ≤ _ := hmono

/-- The Lemma 7 vanishing composition rebuilt on a single shared random seed.
Both random sources are balanced images of `Seed`, so the soundness bound is
unchanged while the randomness complexity becomes the maximum of the two
source complexities. -/
def vanishingSeedPCPPVerifier (S H : Finset F) (d : ℕ) (hHd : H.card < d)
    (hS : S.Nonempty) [Nonempty Rand]
    {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (pR : Seed → Rand) (pS : Seed → S)
    (hpR : PCP.BGHSV05.IsBalanced pR) (hpS : PCP.BGHSV05.IsBalanced pS)
    (V : PCPPVerifier (Index := S) (ProofIndex := ProofIndex)
      q Rand (reedSolomonCode S (d - H.card)) s) :
    PCPPVerifier (Index := S) (ProofIndex := S ⊕ ProofIndex)
      (q + 2) Seed (vanishingReedSolomonCode S H d)
      (fun δ => min (s (δ / 2)) (δ / 2)) :=
  { query := vanishingSeedQuery S V pR pS
    accept := vanishingSeedAccept S H V pR pS
    completeness := fun p hp => vanishingSeedCompleteness S H d hHd V pR pS p hp
    soundness := fun _δ p hp π =>
      vanishingSeedSoundness S H d hHd hS pR pS hpR hpS V p hp π }

/-! ## Transporting a verifier along a balanced seed map -/

/-- Transport of a PCPP verifier along a balanced map `Seed → R` of random-string types. Every
acceptance probability is preserved, so completeness and soundness carry over unchanged. -/
def pcppVerifier_ofBalancedRandom
    {Index ProofIndex Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
    {qc : ℕ} {C : Set (Word Index Alphabet)} {sd : ℝ → ℝ}
    {R Seed : Type*} [Fintype R] [Fintype Seed] [Nonempty Seed]
    (p : Seed → R) (hp : PCP.BGHSV05.IsBalanced p)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc R C sd) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc Seed C sd :=
  { query := fun r => V.query (p r)
    accept := fun r => V.accept (p r)
    completeness := by
      intro x hx
      obtain ⟨π, hπ⟩ := V.completeness x hx
      exact ⟨π, fun r => hπ (p r)⟩
    soundness := by
      intro δ x hx π
      have h := V.soundness δ x hx π
      rwa [PCP.BGHSV05.eventProb_comp_of_isBalanced hp
        (fun R : R => ¬ V.accept R (fun i => Sum.elim x π (V.query R i)))] }

/-! ## Branch-local randomness for one structured recursion step

`structuredRecursiveRandom L1 L00 Rand = Bool × (L1 × Rand) × (L00 × Rand)`
forces both branches to use the *same* child random-string type `Rand`, so the common bit
tape of `structuredRecursiveBitTapePCPPVerifier` costs
`1 + max n1 n00 + r` bits.  The paper's schedule instead costs
`1 + max (n1 + rrow) (n00 + rcol)` bits, where the row branch samples only the
row child's randomness and the column branch only the column child's.

The declarations below realise that schedule for an arbitrary verifier on the product random
space, given that each branch's query and acceptance maps factor through a *balanced*
projection `ρrow`/`ρcol` of the common child random-string type onto the branch-local one. -/

/-- The probability of an event on the product random space `Bool × (A × R) × (B × R)` that
depends on the row component when the bit is `true` and on the column component otherwise is the
average of the two branch probabilities. -/
theorem eventProb_branchRandom_split {A B R : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Nonempty A] [Nonempty B] [Nonempty R]
    (Erow : A × R → Prop) (Ecol : B × R → Prop) :
    Probability.eventProb (fun z : Bool × (A × R) × (B × R) =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) =
      (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
  calc
    Probability.eventProb (fun z : Bool × (A × R) × (B × R) =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) =
        Probability.avg (fun b : Bool =>
          Probability.eventProb (fun z : (A × R) × (B × R) =>
            if b then Erow z.1 else Ecol z.2)) := by
          rw [Probability.eventProb_prod_eq_avg_right]
    _ = Probability.avg (fun b : Bool =>
          if b then Probability.eventProb Erow else Probability.eventProb Ecol) := by
          apply Probability.avg_eq_of_const
          intro b
          cases b
          · calc
              Probability.eventProb (fun z : (A × R) × (B × R) => Ecol z.2) =
                  Probability.avg (fun w : B × R =>
                    Probability.eventProb (fun _z : A × R => Ecol w)) := by
                      rw [Probability.eventProb_prod_eq_avg_left]
              _ = Probability.avg (fun w : B × R => Probability.propIndicator (Ecol w)) := by
                      apply Probability.avg_eq_of_const
                      intro w
                      simpa using (Probability.eventProb_const (Ω := A × R) (Ecol w))
              _ = Probability.eventProb Ecol := by
                      unfold Probability.eventProb
                      apply Probability.avg_eq_of_const
                      intro w
                      simp [Probability.propIndicator]
              _ = _ := by simp
          · calc
              Probability.eventProb (fun z : (A × R) × (B × R) => Erow z.1) =
                  Probability.avg (fun w : A × R =>
                    Probability.eventProb (fun _z : B × R => Erow w)) := by
                      rw [Probability.eventProb_prod_eq_avg_right]
              _ = Probability.avg (fun w : A × R => Probability.propIndicator (Erow w)) := by
                      apply Probability.avg_eq_of_const
                      intro w
                      simpa using (Probability.eventProb_const (Ω := B × R) (Erow w))
              _ = Probability.eventProb Erow := by
                      unfold Probability.eventProb
                      apply Probability.avg_eq_of_const
                      intro w
                      simp [Probability.propIndicator]
              _ = _ := by simp
    _ = (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
          simp [Probability.avg]

/-- A branch event that depends only on a balanced projection `ρ` of the common child
random-string type has the same probability on the branch-local type `RB`. -/
theorem eventProb_of_branchFactor {A RB R : Type*}
    [Fintype A] [Fintype R] [Fintype RB] [Nonempty A] [Nonempty R]
    (ι : RB → R) (ρ : R → RB) (hρ : PCP.BGHSV05.IsBalanced ρ)
    (E : A × R → Prop) (hE : ∀ z : A × R, E z ↔ E (z.1, ι (ρ z.2))) :
    Probability.eventProb E = Probability.eventProb (fun w : A × RB => E (w.1, ι w.2)) := by
  have hbal : PCP.BGHSV05.IsBalanced (fun z : A × R => (z.1, ρ z.2)) :=
    PCP.BGHSV05.isBalanced_prodMap (PCP.BGHSV05.isBalanced_of_bijective Function.bijective_id) hρ
  have hcomp := PCP.BGHSV05.eventProb_comp_of_isBalanced hbal
    (fun w : A × RB => E (w.1, ι w.2))
  have hfun : (fun z : A × R => E (z.1, ι (ρ z.2))) = E := by
    funext z
    exact (propext (hE z)).symm
  rw [← hcomp, hfun]

/-- Decodes a common bit tape into a sample of the product random space using *branch-local*
randomness widths: the first bit selects the branch, a prefix of the rest is decoded as that
branch's index and child randomness, and the other branch is filled with the fixed values `a0`,
`b0`, `r0`. -/
def branchTapeDecode {A B RB RC R : Type*}
    (a0 : A) (b0 : B) (r0 : R)
    (n1 n00 rrow rcol m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ A) (e00 : (Fin n00 → ZMod 2) ≃ B)
    (erow : (Fin rrow → ZMod 2) ≃ RB) (ecol : (Fin rcol → ZMod 2) ≃ RC)
    (ιrow : RB → R) (ιcol : RC → R)
    (hr : n1 + rrow ≤ m) (hc : n00 + rcol ≤ m)
    (t : structuredRecursiveBitTape m) : Bool × (A × R) × (B × R) :=
  if t.1 then
    (true,
      ((structuredRecursiveBitPairDecode n1 rrow m e1 erow hr t.2).1,
        ιrow (structuredRecursiveBitPairDecode n1 rrow m e1 erow hr t.2).2),
      (b0, r0))
  else
    (false, (a0, r0),
      ((structuredRecursiveBitPairDecode n00 rcol m e00 ecol hc t.2).1,
        ιcol (structuredRecursiveBitPairDecode n00 rcol m e00 ecol hc t.2).2))

section BranchTape

variable {Index ProofIndex Alphabet : Type*} [Fintype Index] [DecidableEq Index]
  [Fintype ProofIndex] [Fintype Alphabet] [DecidableEq Alphabet]
  {qc : ℕ} {C : Set (Word Index Alphabet)} {sd : ℝ → ℝ}
  {A B RB RC R : Type*}
  [Fintype A] [Fintype B] [Fintype RB] [Fintype RC] [Fintype R]
  [Nonempty A] [Nonempty B] [Nonempty RB] [Nonempty RC] [Nonempty R]

omit [Nonempty B] [Nonempty RB] in
/-- The rejection probability of the row branch, computed on the row-local random-string type
`RB` instead of the common child type `R`. -/
theorem eventProb_rowBranch_factor
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (b0 : B) (r0 : R) (ιrow : RB → R) (ρrow : R → RB)
    (hρrow : PCP.BGHSV05.IsBalanced ρrow)
    (hqRowFac : ∀ (β : A) (Rr : R) (i : Fin qc),
      W.query (true, (β, Rr), (b0, r0)) i =
        W.query (true, (β, ιrow (ρrow Rr)), (b0, r0)) i)
    (haRowFac : ∀ (β : A) (Rr : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (b0, r0)) ans =
        W.accept (true, (β, ιrow (ρrow Rr)), (b0, r0)) ans)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) :
    Probability.eventProb (fun z : A × R =>
        ¬ W.accept (true, z, (b0, r0))
          (fun i => Sum.elim x π (W.query (true, z, (b0, r0)) i))) =
      Probability.eventProb (fun w : A × RB =>
        ¬ W.accept (true, (w.1, ιrow w.2), (b0, r0))
          (fun i => Sum.elim x π
            (W.query (true, (w.1, ιrow w.2), (b0, r0)) i))) := by
  refine eventProb_of_branchFactor ιrow ρrow hρrow _ ?_
  rintro ⟨β, Rr⟩
  refine Iff.of_eq ?_
  have hq : (fun i => Sum.elim x π (W.query (true, (β, Rr), (b0, r0)) i)) =
      (fun i => Sum.elim x π
        (W.query (true, (β, ιrow (ρrow Rr)), (b0, r0)) i)) := by
    funext i
    rw [hqRowFac]
  show (¬ W.accept (true, (β, Rr), (b0, r0))
      (fun i => Sum.elim x π (W.query (true, (β, Rr), (b0, r0)) i))) =
    (¬ W.accept (true, (β, ιrow (ρrow Rr)), (b0, r0))
      (fun i => Sum.elim x π
        (W.query (true, (β, ιrow (ρrow Rr)), (b0, r0)) i)))
  rw [hq, haRowFac]

omit [Nonempty A] [Nonempty RC] in
/-- The rejection probability of the column branch, computed on the column-local random-string
type `RC`. -/
theorem eventProb_columnBranch_factor
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (a0 : A) (r0 : R) (ιcol : RC → R) (ρcol : R → RC)
    (hρcol : PCP.BGHSV05.IsBalanced ρcol)
    (hqColFac : ∀ (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (a0, r0), (α, Rc)) i =
        W.query (false, (a0, r0), (α, ιcol (ρcol Rc))) i)
    (haColFac : ∀ (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (a0, r0), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, ιcol (ρcol Rc))) ans)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) :
    Probability.eventProb (fun z : B × R =>
        ¬ W.accept (false, (a0, r0), z)
          (fun i => Sum.elim x π (W.query (false, (a0, r0), z) i))) =
      Probability.eventProb (fun w : B × RC =>
        ¬ W.accept (false, (a0, r0), (w.1, ιcol w.2))
          (fun i => Sum.elim x π
            (W.query (false, (a0, r0), (w.1, ιcol w.2)) i))) := by
  refine eventProb_of_branchFactor ιcol ρcol hρcol _ ?_
  rintro ⟨α, Rc⟩
  refine Iff.of_eq ?_
  have hq : (fun i => Sum.elim x π (W.query (false, (a0, r0), (α, Rc)) i)) =
      (fun i => Sum.elim x π
        (W.query (false, (a0, r0), (α, ιcol (ρcol Rc))) i)) := by
    funext i
    rw [hqColFac]
  show (¬ W.accept (false, (a0, r0), (α, Rc))
      (fun i => Sum.elim x π (W.query (false, (a0, r0), (α, Rc)) i))) =
    (¬ W.accept (false, (a0, r0), (α, ιcol (ρcol Rc)))
      (fun i => Sum.elim x π
        (W.query (false, (a0, r0), (α, ιcol (ρcol Rc))) i)))
  rw [hq, haColFac]

omit [Nonempty A] [Nonempty B] [Nonempty R] in
/-- On the product random space the rejection event splits into the two branch-local events,
because neither branch inspects the other's sample. -/
theorem branchReject_split
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (a0 : A) (b0 : B) (r0 : R)
    (hqRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (true, (β, Rr), (α, Rc)) i = W.query (true, (β, Rr), (b0, r0)) i)
    (haRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (α, Rc)) ans =
        W.accept (true, (β, Rr), (b0, r0)) ans)
    (hqCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (β, Rr), (α, Rc)) i = W.query (false, (a0, r0), (α, Rc)) i)
    (haCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (β, Rr), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, Rc)) ans)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) :
    (fun z : Bool × (A × R) × (B × R) =>
        ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) =
      (fun z : Bool × (A × R) × (B × R) =>
        if z.1 then
          (fun w : A × R => ¬ W.accept (true, w, (b0, r0))
            (fun i => Sum.elim x π (W.query (true, w, (b0, r0)) i))) z.2.1
        else
          (fun w : B × R => ¬ W.accept (false, (a0, r0), w)
            (fun i => Sum.elim x π (W.query (false, (a0, r0), w) i))) z.2.2) := by
  funext z
  rcases z with ⟨b, ⟨β, Rr⟩, ⟨α, Rc⟩⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hq : (fun i => Sum.elim x π (W.query (false, (β, Rr), (α, Rc)) i)) =
        (fun i => Sum.elim x π (W.query (false, (a0, r0), (α, Rc)) i)) := by
      funext i
      rw [hqCol]
    rw [hq, haCol]
  · simp only [↓reduceIte]
    have hq : (fun i => Sum.elim x π (W.query (true, (β, Rr), (α, Rc)) i)) =
        (fun i => Sum.elim x π (W.query (true, (β, Rr), (b0, r0)) i)) := by
      funext i
      rw [hqRow]
    rw [hq, haRow]

omit [Fintype RB] [Fintype RC] [Nonempty A] [Nonempty B] [Nonempty RB]
  [Nonempty RC] [Nonempty R] in
/-- On the common bit tape the rejection event splits into the two
branch-local events read off the decoded branch prefixes. -/
theorem branchTapeReject_split
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (a0 : A) (b0 : B) (r0 : R) (ιrow : RB → R) (ιcol : RC → R)
    (n1 n00 rrow rcol m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ A) (e00 : (Fin n00 → ZMod 2) ≃ B)
    (erow : (Fin rrow → ZMod 2) ≃ RB) (ecol : (Fin rcol → ZMod 2) ≃ RC)
    (hr : n1 + rrow ≤ m) (hc : n00 + rcol ≤ m)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) :
    (fun t : structuredRecursiveBitTape m =>
        ¬ W.accept
            (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
              ιrow ιcol hr hc t)
            (fun i => Sum.elim x π (W.query
              (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
                ιrow ιcol hr hc t) i))) =
      (fun t : structuredRecursiveBitTape m =>
        if t.1 then
          (fun w : A × RB => ¬ W.accept (true, (w.1, ιrow w.2), (b0, r0))
            (fun i => Sum.elim x π
              (W.query (true, (w.1, ιrow w.2), (b0, r0)) i)))
            (structuredRecursiveBitPairDecode n1 rrow m e1 erow hr t.2)
        else
          (fun w : B × RC => ¬ W.accept (false, (a0, r0), (w.1, ιcol w.2))
            (fun i => Sum.elim x π
              (W.query (false, (a0, r0), (w.1, ιcol w.2)) i)))
            (structuredRecursiveBitPairDecode n00 rcol m e00 ecol hc t.2)) := by
  funext t
  rcases t with ⟨b, bits⟩
  cases b
  · simp only [branchTapeDecode, Bool.false_eq_true, ↓reduceIte]
  · simp only [branchTapeDecode, ↓reduceIte]

omit [Nonempty RB] [Nonempty RC] in
/-- The branch-local bit tape has exactly the rejection probability of the product schedule `W`:
each branch is selected with probability one half and, conditioned on the branch, its own sample
is uniform. -/
theorem eventProb_branchTapeReject
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (a0 : A) (b0 : B) (r0 : R)
    (ιrow : RB → R) (ιcol : RC → R) (ρrow : R → RB) (ρcol : R → RC)
    (hρrow : PCP.BGHSV05.IsBalanced ρrow) (hρcol : PCP.BGHSV05.IsBalanced ρcol)
    (hqRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (true, (β, Rr), (α, Rc)) i = W.query (true, (β, Rr), (b0, r0)) i)
    (haRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (α, Rc)) ans =
        W.accept (true, (β, Rr), (b0, r0)) ans)
    (hqCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (β, Rr), (α, Rc)) i = W.query (false, (a0, r0), (α, Rc)) i)
    (haCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (β, Rr), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, Rc)) ans)
    (hqRowFac : ∀ (β : A) (Rr : R) (i : Fin qc),
      W.query (true, (β, Rr), (b0, r0)) i =
        W.query (true, (β, ιrow (ρrow Rr)), (b0, r0)) i)
    (haRowFac : ∀ (β : A) (Rr : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (b0, r0)) ans =
        W.accept (true, (β, ιrow (ρrow Rr)), (b0, r0)) ans)
    (hqColFac : ∀ (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (a0, r0), (α, Rc)) i =
        W.query (false, (a0, r0), (α, ιcol (ρcol Rc))) i)
    (haColFac : ∀ (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (a0, r0), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, ιcol (ρcol Rc))) ans)
    (n1 n00 rrow rcol m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ A) (e00 : (Fin n00 → ZMod 2) ≃ B)
    (erow : (Fin rrow → ZMod 2) ≃ RB) (ecol : (Fin rcol → ZMod 2) ≃ RC)
    (hr : n1 + rrow ≤ m) (hc : n00 + rcol ≤ m)
    (x : Word Index Alphabet) (π : ProofIndex → Alphabet) :
    Probability.eventProb (fun t : structuredRecursiveBitTape m =>
        ¬ W.accept
            (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
              ιrow ιcol hr hc t)
            (fun i => Sum.elim x π (W.query
              (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
                ιrow ιcol hr hc t) i))) =
      Probability.eventProb (fun z : Bool × (A × R) × (B × R) =>
        ¬ W.accept z (fun i => Sum.elim x π (W.query z i))) := by
  rw [branchTapeReject_split W a0 b0 r0 ιrow ιcol n1 n00 rrow rcol m
      e1 e00 erow ecol hr hc x π,
    branchReject_split W a0 b0 r0 hqRow haRow hqCol haCol x π,
    structuredRecursiveBitTape_branch_eventProb n1 rrow n00 rcol m
      e1 erow e00 ecol hr hc
      (fun w : A × RB => ¬ W.accept (true, (w.1, ιrow w.2), (b0, r0))
        (fun i => Sum.elim x π
          (W.query (true, (w.1, ιrow w.2), (b0, r0)) i)))
      (fun w : B × RC => ¬ W.accept (false, (a0, r0), (w.1, ιcol w.2))
        (fun i => Sum.elim x π
          (W.query (false, (a0, r0), (w.1, ιcol w.2)) i))),
    eventProb_branchRandom_split
      (fun w : A × R => ¬ W.accept (true, w, (b0, r0))
        (fun i => Sum.elim x π (W.query (true, w, (b0, r0)) i)))
      (fun w : B × R => ¬ W.accept (false, (a0, r0), w)
        (fun i => Sum.elim x π (W.query (false, (a0, r0), w) i))),
    eventProb_rowBranch_factor W b0 r0 ιrow ρrow hρrow hqRowFac haRowFac x π,
    eventProb_columnBranch_factor W a0 r0 ιcol ρcol hρcol hqColFac haColFac x π]

/-- The verifier `W` run on a common bit tape of `1 + m` bits, where `m ≥ n1 + rrow` and
`m ≥ n00 + rcol`: each branch samples only its own index and its own child randomness. When each
branch's queries and acceptance ignore the other branch and factor through the balanced
projections, completeness and soundness are those of `W`. -/
def pcppVerifier_branchTape
    (W : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (Bool × (A × R) × (B × R)) C sd)
    (a0 : A) (b0 : B) (r0 : R)
    (ιrow : RB → R) (ιcol : RC → R) (ρrow : R → RB) (ρcol : R → RC)
    (hρrow : PCP.BGHSV05.IsBalanced ρrow) (hρcol : PCP.BGHSV05.IsBalanced ρcol)
    (hqRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (true, (β, Rr), (α, Rc)) i = W.query (true, (β, Rr), (b0, r0)) i)
    (haRow : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (α, Rc)) ans =
        W.accept (true, (β, Rr), (b0, r0)) ans)
    (hqCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (β, Rr), (α, Rc)) i = W.query (false, (a0, r0), (α, Rc)) i)
    (haCol : ∀ (β : A) (Rr : R) (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (β, Rr), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, Rc)) ans)
    (hqRowFac : ∀ (β : A) (Rr : R) (i : Fin qc),
      W.query (true, (β, Rr), (b0, r0)) i =
        W.query (true, (β, ιrow (ρrow Rr)), (b0, r0)) i)
    (haRowFac : ∀ (β : A) (Rr : R) (ans : Fin qc → Alphabet),
      W.accept (true, (β, Rr), (b0, r0)) ans =
        W.accept (true, (β, ιrow (ρrow Rr)), (b0, r0)) ans)
    (hqColFac : ∀ (α : B) (Rc : R) (i : Fin qc),
      W.query (false, (a0, r0), (α, Rc)) i =
        W.query (false, (a0, r0), (α, ιcol (ρcol Rc))) i)
    (haColFac : ∀ (α : B) (Rc : R) (ans : Fin qc → Alphabet),
      W.accept (false, (a0, r0), (α, Rc)) ans =
        W.accept (false, (a0, r0), (α, ιcol (ρcol Rc))) ans)
    (n1 n00 rrow rcol m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ A) (e00 : (Fin n00 → ZMod 2) ≃ B)
    (erow : (Fin rrow → ZMod 2) ≃ RB) (ecol : (Fin rcol → ZMod 2) ≃ RC)
    (hr : n1 + rrow ≤ m) (hc : n00 + rcol ≤ m) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex) qc
      (structuredRecursiveBitTape m) C sd :=
  { query := fun t =>
      W.query (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
        ιrow ιcol hr hc t)
    accept := fun t =>
      W.accept (branchTapeDecode a0 b0 r0 n1 n00 rrow rcol m e1 e00 erow ecol
        ιrow ιcol hr hc t)
    completeness := by
      intro x hx
      obtain ⟨π, hπ⟩ := W.completeness x hx
      exact ⟨π, fun t => hπ _⟩
    soundness := by
      intro δ x hx π
      have h := W.soundness δ x hx π
      rwa [eventProb_branchTapeReject W a0 b0 r0 ιrow ιcol ρrow ρcol
        hρrow hρcol hqRow haRow hqCol haCol hqRowFac haRowFac hqColFac haColFac
        n1 n00 rrow rcol m e1 e00 erow ecol hr hc x π] }

end BranchTape

/-! ## The degree-parameterized step on a branch-local bit tape -/

set_option maxHeartbeats 800000 in
/-- One degree-parameterized structured recursion step (a PCPP for the Reed–Solomon code of degree
`< |L0| · dg + 1`, soundness `δ / (704 κ)`) whose randomness is a common bit tape of `1 + m` bits,
where `m ≥ n1 + rrow` and `m ≥ n00 + rcol`. The row branch samples a row index and the row
child's own randomness; the column branch samples a column index and the column child's own
randomness. Both children are verifiers on the common random-string type `R`, but their query and
acceptance maps are assumed to factor through the balanced projections `ρrow`, `ρcol`, as they do
for the padded verifiers `randomProductPCPPVerifier` and `randomProductPCPPVerifierRight`. -/
def structuredBranchTapePCPPVerifier_at_degree_succ
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00] [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥) (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0) (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (qc : ℕ) (R : Type*) [Fintype R] [Nonempty R] (κ : ℝ) (hκ : 0 < κ)
    [∀ β : L1, Fintype (RowIndex β)] [∀ α : L00, Fintype (ColumnIndex α)]
    (dg : ℕ) (hd : 0 < dg)
    (hdmax : dg ≤ (structuredColumnCoordinates L0 L1).card / 8)
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex
      qc R dg (fun t : ℝ => t / κ) inferInstance inferInstance)
    {RB RC : Type*} [Fintype RB] [Fintype RC] [Nonempty RB] [Nonempty RC]
    (ιrow : RB → R) (ιcol : RC → R) (ρrow : R → RB) (ρcol : R → RC)
    (hρrow : PCP.BGHSV05.IsBalanced ρrow) (hρcol : PCP.BGHSV05.IsBalanced ρcol)
    (hrowQ : ∀ (β : L1) (Rr : R),
      (V.row β).query Rr = (V.row β).query (ιrow (ρrow Rr)))
    (hrowA : ∀ (β : L1) (Rr : R),
      (V.row β).accept Rr = (V.row β).accept (ιrow (ρrow Rr)))
    (hcolQ : ∀ (α : L00) (Rc : R),
      (V.column α).query Rc = (V.column α).query (ιcol (ρcol Rc)))
    (hcolA : ∀ (α : L00) (Rc : R),
      (V.column α).accept Rc = (V.column α).accept (ιcol (ρcol Rc)))
    (n1 n00 rrow rcol m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1) (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (erow : (Fin rrow → ZMod 2) ≃ RB) (ecol : (Fin rcol → ZMod 2) ≃ RC)
    (hr : n1 + rrow ≤ m) (hc : n00 + rcol ≤ m) :
    PCPPVerifier
      (Index := parentCoordinates (L0 ⊔ L1))
      (ProofIndex :=
        structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex ⊕ Unit)
      (Alphabet := F)
      (qc + 1) (structuredRecursiveBitTape m)
      (reedSolomonCode (parentCoordinates (L0 ⊔ L1)) (Fintype.card L0 * dg + 1))
      (fun δ : ℝ => δ / (704 * κ)) := by
  classical
  haveI : Nonempty L1 := ⟨0⟩
  haveI : Nonempty L00 := ⟨0⟩
  let Vin := structuredRecursivePCPPVerifier_at_degree L0 L1 L00 extra hL0 hdisj
    u v hL00 hu hv hextra RowIndex ColumnIndex qc R κ hκ dg hd hdmax V
  let W := structuredRecursivePCPPVerifier_at_degree_succ L0 L1 L00 extra hL0
    hdisj u v hL00 hu hv hextra RowIndex ColumnIndex qc R κ hκ dg hd hdmax V
  have hWq : ∀ z, W.query z = topCoefficientQuery Vin z := fun _ => rfl
  have hWa : ∀ z, W.accept z = topCoefficientAccept Vin z := fun _ => rfl
  have hcorr : ∀ z z' : structuredRecursiveRandom L1 L00 R,
      Vin.query z = Vin.query z' → ∀ ans : Fin (qc + 1) → F,
        topCoefficientCorrectedAnswers Vin z ans =
          topCoefficientCorrectedAnswers Vin z' ans := by
    intro z z' hz ans
    funext i
    simp only [topCoefficientCorrectedAnswers, hz]
  have hrowFac : ∀ (β : L1) (Rr : R) (α : L00) (Rc : R),
      Vin.query (true, (β, Rr), (α, Rc)) =
        Vin.query (true, (β, ιrow (ρrow Rr)), (α, Rc)) ∧
      Vin.accept (true, (β, Rr), (α, Rc)) =
        Vin.accept (true, (β, ιrow (ρrow Rr)), (α, Rc)) := by
    intro β Rr α Rc
    constructor
    · funext i
      show Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
          (structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
            ((V.row β).query Rr i)) = _
      rw [hrowQ β Rr]
      rfl
    · funext ans
      show (V.row β).accept Rr ans = _
      rw [hrowA β Rr]
      rfl
  have hcolFac : ∀ (β : L1) (Rr : R) (α : L00) (Rc : R),
      Vin.query (false, (β, Rr), (α, Rc)) =
        Vin.query (false, (β, Rr), (α, ιcol (ρcol Rc))) ∧
      Vin.accept (false, (β, Rr), (α, Rc)) =
        Vin.accept (false, (β, Rr), (α, ιcol (ρcol Rc))) := by
    intro β Rr α Rc
    constructor
    · funext i
      show Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
          (structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
            ((V.column α).query Rc i)) = _
      rw [hcolQ α Rc]
      rfl
    · funext ans
      show (V.column α).accept Rc ans = _
      rw [hcolA α Rc]
      rfl
  have hindepRow : ∀ (β : L1) (Rr : R) (α : L00) (Rc : R),
      Vin.query (true, (β, Rr), (α, Rc)) =
        Vin.query (true, (β, Rr), (0, Classical.arbitrary R)) ∧
      Vin.accept (true, (β, Rr), (α, Rc)) =
        Vin.accept (true, (β, Rr), (0, Classical.arbitrary R)) := by
    intro β Rr α Rc
    constructor
    · funext i
      show Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
          (structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
            ((V.row β).query Rr i)) = _
      rfl
    · funext ans
      show (V.row β).accept Rr ans = _
      rfl
  have hindepCol : ∀ (β : L1) (Rr : R) (α : L00) (Rc : R),
      Vin.query (false, (β, Rr), (α, Rc)) =
        Vin.query (false, (0, Classical.arbitrary R), (α, Rc)) ∧
      Vin.accept (false, (β, Rr), (α, Rc)) =
        Vin.accept (false, (0, Classical.arbitrary R), (α, Rc)) := by
    intro β Rr α Rc
    constructor
    · funext i
      show Sum.map (parentCoordinateEquiv (L0 ⊔ L1)) (fun z => z)
          (structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
            ((V.column α).query Rc i)) = _
      rfl
    · funext ans
      show (V.column α).accept Rc ans = _
      rfl
  refine pcppVerifier_branchTape W (0 : L1) (0 : L00)
    (Classical.arbitrary R) ιrow ιcol ρrow ρcol hρrow hρcol
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n1 n00 rrow rcol m e1 e00 erow ecol hr hc
  · intro β Rr α Rc i
    rw [hWq, hWq]
    simp only [topCoefficientQuery, (hindepRow β Rr α Rc).1]
  · intro β Rr α Rc ans
    rw [hWa, hWa]
    simp only [topCoefficientAccept]
    rw [hcorr _ _ (hindepRow β Rr α Rc).1 ans, (hindepRow β Rr α Rc).2]
  · intro β Rr α Rc i
    rw [hWq, hWq]
    simp only [topCoefficientQuery, (hindepCol β Rr α Rc).1]
  · intro β Rr α Rc ans
    rw [hWa, hWa]
    simp only [topCoefficientAccept]
    rw [hcorr _ _ (hindepCol β Rr α Rc).1 ans, (hindepCol β Rr α Rc).2]
  · intro β Rr i
    rw [hWq, hWq]
    simp only [topCoefficientQuery, (hrowFac β Rr 0 (Classical.arbitrary R)).1]
  · intro β Rr ans
    rw [hWa, hWa]
    simp only [topCoefficientAccept]
    rw [hcorr _ _ (hrowFac β Rr 0 (Classical.arbitrary R)).1 ans,
      (hrowFac β Rr 0 (Classical.arbitrary R)).2]
  · intro α Rc i
    rw [hWq, hWq]
    simp only [topCoefficientQuery,
      (hcolFac 0 (Classical.arbitrary R) α Rc).1]
  · intro α Rc ans
    rw [hWa, hWa]
    simp only [topCoefficientAccept]
    rw [hcorr _ _ (hcolFac 0 (Classical.arbitrary R) α Rc).1 ans,
      (hcolFac 0 (Classical.arbitrary R) α Rc).2]

end

end
end PCP.BenSassonSudan
