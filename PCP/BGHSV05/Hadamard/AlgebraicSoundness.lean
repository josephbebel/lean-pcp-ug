import PCP.BGHSV05.Hadamard.AlgebraicBlock

/-!
# The algebraic core of the Hadamard PCP of proximity

**High acceptance probability of the algebraic tests implies a satisfying assignment whose
quadratic-Hadamard encoding is close to the proof table.**

This is the main step in the analysis of the terminal base test (a Hadamard PCP of proximity for
circuit satisfiability) of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding* (BGHSV04a); it is
`PCP.BGHSV05.exists_gf2FullySat_of_algebraicAcceptance`.

## The construction being analysed

The proof string is a **single** table
`π : (Codes.Hadamard.QuadraticIndex (Fin M) → GF(2)) → GF(2)`, where `M = C.numVars = K + gates`.
Using one table on `ι ⊕ (ι × ι)` rather than two tables (one on `GF(2)^M`, one on `GF(2)^{M²}`)
removes the need for a cross-table consistency test: the "linear" and "tensor" blocks are two
coordinate blocks of *the same* Hadamard word, so the multiplication test
`PCP.BGHSV05.linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard`
already ties them together. The table has `2^{M + M²} ≤ 2^{(M+1)²}` entries.

The algebraic block is three tests:

1. **The Blum–Luby–Rubinfeld (BLR) linearity test** on `π`: hypothesis `hblr`.
2. **Tensor consistency**, on *self-corrected* reads: hypothesis `htensor`.
3. **The circuit's constraint system**, as one random `GF(2)` combination read at a single
   self-corrected point: hypothesis `hcons`.

Every read of `π` in tests 2 and 3 is the two-query self-corrected read
`PCP.BGHSV05.scRead π r z = π (r + z) + π r`, never a raw table lookup. This is why the analyses of
tests 2 and 3, which are statements about a *linear* word, apply to an arbitrary table.

## The proof

`hblr` gives, through `PCP.BGHSV05.exists_linear_selfCorrect_of_blrAcceptProb` and
`PCP.BGHSV05.exists_hadamard_eq_of_linear`, a word `w` with `π` within `ε` of
`Codes.Hadamard.hadamard w` and with every self-corrected read returning `hadamard w z` except with
probability `2ε`. A union bound over the three (resp. one) self-corrected reads then transfers
`htensor` and `hcons` from the table to `w`, at a cost of `6ε` (resp. `2ε`), via
`PCP.BGHSV05.eventProb_le_of_selfCorrectionBranch`. On `w`:

* the `3/4` multiplication-test bound forces `w = quadraticHadamardVector a` for
  `a = fun i => w (Sum.inl i)`;
* `PCP.BGHSV05.eventProb_combineConstraints_holds_eq_half_of_exists_violated` (a violated system
  survives a random `GF(2)` combination with probability exactly `1/2`) forces `a` to satisfy
  every constraint, hence (`PCP.BGHSV05.satByInput_of_gf2FullySat`) the circuit itself.

The thresholds `3/4 + 6ε` and `1/2 + 2ε` are `1` minus the constant rejection probabilities of the
two tests, degraded by the self-correction error.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## Marginals of a product sample space -/

/-- An event depending only on the first component has the first component's probability. -/
theorem eventProb_marginal_fst {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
    (A : U → Prop) :
    Probability.eventProb (fun p : U × V => A p.1) = Probability.eventProb A := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right (E := fun p : U × V => A p.1)]
  unfold Probability.eventProb
  refine Probability.avg_eq_of_const ?_
  intro u
  by_cases h : A u <;> simp [h, Probability.avg]

/-- An event depending only on the second component has the second component's probability. -/
theorem eventProb_marginal_snd {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
    (B : V → Prop) :
    Probability.eventProb (fun p : U × V => B p.2) = Probability.eventProb B := by
  classical
  rw [Probability.eventProb_prod_eq_avg_left (E := fun p : U × V => B p.2)]
  unfold Probability.eventProb
  refine Probability.avg_eq_of_const ?_
  intro v
  by_cases h : B v <;> simp [h, Probability.avg]

/-- **The self-correction union bound.**

If every accepting outcome either satisfies a condition depending on the *query* part `p.1` alone,
or lands in a bad event whose conditional probability over the *offset* part is at most `b` for
every query, then the acceptance probability is at most the query part's probability plus `b`.

This transfers the tensor and constraint tests from the table `π` to the linear word `w`: the bad
event is that some self-corrected read disagrees with `w`, of probability at most `2ε` per read
whatever the query. -/
theorem eventProb_le_of_selfCorrectionBranch {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] {E : U × V → Prop} {A : U → Prop} {Bad : U × V → Prop} {b : ℝ}
    (hsub : ∀ p, E p → A p.1 ∨ Bad p)
    (hbad : ∀ u, Probability.eventProb (fun v : V => Bad (u, v)) ≤ b) :
    Probability.eventProb E ≤ Probability.eventProb A + b := by
  classical
  have h1 : Probability.eventProb E ≤ Probability.eventProb (fun p : U × V => A p.1 ∨ Bad p) :=
    Probability.eventProb_mono hsub
  have h2 : Probability.eventProb (fun p : U × V => A p.1 ∨ Bad p)
      ≤ Probability.eventProb (fun p : U × V => A p.1) + Probability.eventProb Bad :=
    Probability.eventProb_or_le _ _
  have h3 : Probability.eventProb Bad ≤ b := by
    rw [Probability.eventProb_prod_eq_avg_right Bad]
    have hle : Probability.avg (fun u : U => Probability.eventProb (fun v : V => Bad (u, v)))
        ≤ Probability.avg (fun _ : U => b) := Probability.avg_le_avg' hbad
    rwa [Probability.avg_const] at hle
  rw [eventProb_marginal_fst] at h2
  linarith

/-! ## The self-corrected read -/

/-- The two-query self-corrected read of the table `π` at the point `z`, with offset `r`. -/
def scRead {ι : Type*} (π : (ι → ZMod 2) → ZMod 2) (r z : ι → ZMod 2) : ZMod 2 :=
  π (r + z) + π r

/-- The self-corrected read returns the word's value at every point, except with probability
`2ε` in the offset. -/
theorem eventProb_scRead_ne_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (ι → ZMod 2) → ZMod 2) (w : ι → ZMod 2) {ε : ℝ}
    (hsc : ∀ x : ι → ZMod 2,
      1 - 2 * ε ≤ Probability.eventProb (fun r : ι → ZMod 2 => π (r + x) + π r
        = Codes.Hadamard.hadamard w x))
    (x : ι → ZMod 2) :
    Probability.eventProb (fun r : ι → ZMod 2 => scRead π r x ≠ Codes.Hadamard.hadamard w x) ≤ 2 * ε := by
  classical
  have hne : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  have hcompl : Probability.eventProb (fun r : ι → ZMod 2 => scRead π r x ≠ Codes.Hadamard.hadamard w x)
      = 1 - Probability.eventProb (fun r : ι → ZMod 2 => scRead π r x = Codes.Hadamard.hadamard w x) :=
    Probability.eventProb_not_eq_one_sub _
  rw [hcompl]
  have h := hsc x
  have heq : Probability.eventProb (fun r : ι → ZMod 2 => scRead π r x = Codes.Hadamard.hadamard w x)
      = Probability.eventProb (fun r : ι → ZMod 2 => π (r + x) + π r = Codes.Hadamard.hadamard w x) := rfl
  rw [heq]
  linarith

/-- **Three independent self-corrected reads are all correct except with probability `6ε`.**

The union bound for the tensor-consistency test, stated for arbitrary query points and independent
offsets. -/
theorem eventProb_scRead_ne_triple_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (ι → ZMod 2) → ZMod 2) (w : ι → ZMod 2) {ε : ℝ}
    (hsc : ∀ x : ι → ZMod 2,
      1 - 2 * ε ≤ Probability.eventProb (fun r : ι → ZMod 2 => π (r + x) + π r
        = Codes.Hadamard.hadamard w x))
    (z₁ z₂ z₃ : ι → ZMod 2) :
    Probability.eventProb (fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
        scRead π v.1 z₁ ≠ Codes.Hadamard.hadamard w z₁
      ∨ scRead π v.2.1 z₂ ≠ Codes.Hadamard.hadamard w z₂
      ∨ scRead π v.2.2 z₃ ≠ Codes.Hadamard.hadamard w z₃) ≤ 6 * ε := by
  classical
  have hne : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  have e1 : Probability.eventProb (fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.1 z₁ ≠ Codes.Hadamard.hadamard w z₁) ≤ 2 * ε := by
    rw [eventProb_marginal_fst (V := (ι → ZMod 2) × (ι → ZMod 2))
      (A := fun r : ι → ZMod 2 => scRead π r z₁ ≠ Codes.Hadamard.hadamard w z₁)]
    exact eventProb_scRead_ne_le π w hsc z₁
  have e2 : Probability.eventProb (fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.2.1 z₂ ≠ Codes.Hadamard.hadamard w z₂) ≤ 2 * ε := by
    rw [eventProb_marginal_snd (U := ι → ZMod 2)
        (B := fun v : (ι → ZMod 2) × (ι → ZMod 2) =>
          scRead π v.1 z₂ ≠ Codes.Hadamard.hadamard w z₂),
      eventProb_marginal_fst (V := ι → ZMod 2)
        (A := fun r : ι → ZMod 2 => scRead π r z₂ ≠ Codes.Hadamard.hadamard w z₂)]
    exact eventProb_scRead_ne_le π w hsc z₂
  have e3 : Probability.eventProb (fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.2.2 z₃ ≠ Codes.Hadamard.hadamard w z₃) ≤ 2 * ε := by
    rw [eventProb_marginal_snd (U := ι → ZMod 2)
        (B := fun v : (ι → ZMod 2) × (ι → ZMod 2) =>
          scRead π v.2 z₃ ≠ Codes.Hadamard.hadamard w z₃),
      eventProb_marginal_snd (U := ι → ZMod 2)
        (B := fun r : ι → ZMod 2 => scRead π r z₃ ≠ Codes.Hadamard.hadamard w z₃)]
    exact eventProb_scRead_ne_le π w hsc z₃
  have hu := Probability.eventProb_union3_le
    (Bad := fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
        scRead π v.1 z₁ ≠ Codes.Hadamard.hadamard w z₁
      ∨ scRead π v.2.1 z₂ ≠ Codes.Hadamard.hadamard w z₂
      ∨ scRead π v.2.2 z₃ ≠ Codes.Hadamard.hadamard w z₃)
    (A := fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.1 z₁ ≠ Codes.Hadamard.hadamard w z₁)
    (B := fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.2.1 z₂ ≠ Codes.Hadamard.hadamard w z₂)
    (C := fun v : (ι → ZMod 2) × ((ι → ZMod 2) × (ι → ZMod 2)) =>
      scRead π v.2.2 z₃ ≠ Codes.Hadamard.hadamard w z₃)
    (fun v hv => hv)
  linarith

/-! ## The two tests of the algebraic block -/

/-- The tensor-consistency test on self-corrected reads: three reads of the table at
`linearQuery β`, `linearQuery γ` and `productQuery β γ`, each with its own offset. -/
def tensorAccept {ι : Type*} [Fintype ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2) :
    ((ι → ZMod 2) × (ι → ZMod 2))
      × ((Codes.Hadamard.QuadraticIndex ι → ZMod 2)
        × ((Codes.Hadamard.QuadraticIndex ι → ZMod 2)
          × (Codes.Hadamard.QuadraticIndex ι → ZMod 2))) → Prop :=
  fun p =>
    scRead π p.2.1 (Codes.Hadamard.linearQuery p.1.1)
        * scRead π p.2.2.1 (Codes.Hadamard.linearQuery p.1.2)
      - scRead π p.2.2.2 (Codes.Hadamard.productQuery p.1.1 p.1.2) = 0

/-- The constraint test: a uniform `GF(2)` combination of the arithmetized constraints, read at a
single self-corrected point.

Stated for an arbitrary finite family `cs` of `GF(2)` quadratic constraints on an arbitrary finite
variable index type, rather than for `PCP.BGHSV05.gf2Constraint C` on `Fin C.numVars`, because the
verifier's random tape is fixed before the circuit is: the tape is indexed by `Fin (K + gates)`
and the circuit's variables `Fin C.numVars` are transported onto it. -/
def constraintAccept {ι κ : Type*} [Fintype ι] [Fintype κ] (cs : κ → GF2Constraint ι)
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2) :
    ((κ → ZMod 2) × (Codes.Hadamard.QuadraticIndex ι → ZMod 2)) → Prop :=
  fun p =>
    (combineConstraints cs p.1).const
      + scRead π p.2 (Codes.Hadamard.quadraticPolynomialQuery
          (combineConstraints cs p.1).lin
          (combineConstraints cs p.1).quad) = 0

/-! ## Transferring the two tests from the table to the word -/

/-- **Transfer of the tensor test to the word**: if every self-corrected read of `π` returns
`hadamard w` except with probability `2ε`, the tensor test on `π` accepts with probability at most
that of the multiplication test on `w` plus `6ε`. -/
theorem eventProb_tensorAccept_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) {ε : ℝ}
    (hsc : ∀ x, 1 - 2 * ε ≤ Probability.eventProb (fun r => π (r + x) + π r
      = Codes.Hadamard.hadamard w x)) :
    Probability.eventProb (tensorAccept π)
      ≤ Probability.eventProb (fun p : (ι → ZMod 2) × (ι → ZMod 2) =>
          Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1)
              * Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.2)
            - Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery p.1 p.2) = 0)
        + 6 * ε := by
  classical
  have hneOff : Nonempty (Codes.Hadamard.QuadraticIndex ι → ZMod 2) := ⟨fun _ => 0⟩
  have hneQ : Nonempty ((ι → ZMod 2) × (ι → ZMod 2)) := ⟨⟨fun _ => 0, fun _ => 0⟩⟩
  refine eventProb_le_of_selfCorrectionBranch
    (A := fun u : (ι → ZMod 2) × (ι → ZMod 2) =>
      Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery u.1)
          * Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery u.2)
        - Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery u.1 u.2) = 0)
    (Bad := fun p => scRead π p.2.1 (Codes.Hadamard.linearQuery p.1.1)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1.1)
        ∨ scRead π p.2.2.1 (Codes.Hadamard.linearQuery p.1.2)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1.2)
        ∨ scRead π p.2.2.2 (Codes.Hadamard.productQuery p.1.1 p.1.2)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery p.1.1 p.1.2))
    ?_ ?_
  · intro p hp
    by_cases hbad : scRead π p.2.1 (Codes.Hadamard.linearQuery p.1.1)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1.1)
        ∨ scRead π p.2.2.1 (Codes.Hadamard.linearQuery p.1.2)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.linearQuery p.1.2)
        ∨ scRead π p.2.2.2 (Codes.Hadamard.productQuery p.1.1 p.1.2)
          ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.productQuery p.1.1 p.1.2)
    · exact Or.inr hbad
    · refine Or.inl ?_
      push Not at hbad
      obtain ⟨h1, h2, h3⟩ := hbad
      have := hp
      unfold tensorAccept at this
      rw [h1, h2, h3] at this
      exact this
  · intro u
    exact eventProb_scRead_ne_triple_le π w hsc
      (Codes.Hadamard.linearQuery u.1) (Codes.Hadamard.linearQuery u.2)
      (Codes.Hadamard.productQuery u.1 u.2)

/-- **Transfer of the constraint test to the word**: if every self-corrected read of `π` returns
`hadamard w` except with probability `2ε`, the constraint test on `π` accepts with probability at
most that of the combined constraint evaluated through `w`, plus `2ε`. -/
theorem eventProb_constraintAccept_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ]
    (cs : κ → GF2Constraint ι)
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2)
    (w : Codes.Hadamard.QuadraticIndex ι → ZMod 2) {ε : ℝ}
    (hsc : ∀ x, 1 - 2 * ε ≤ Probability.eventProb (fun r => π (r + x) + π r
      = Codes.Hadamard.hadamard w x)) :
    Probability.eventProb (constraintAccept cs π)
      ≤ Probability.eventProb (fun c : κ → ZMod 2 =>
          (combineConstraints cs c).const
            + Codes.Hadamard.hadamard w (Codes.Hadamard.quadraticPolynomialQuery
                (combineConstraints cs c).lin
                (combineConstraints cs c).quad) = 0)
        + 2 * ε := by
  classical
  have hneOff : Nonempty (Codes.Hadamard.QuadraticIndex ι → ZMod 2) := ⟨fun _ => 0⟩
  have hneC : Nonempty (κ → ZMod 2) := ⟨fun _ => 0⟩
  refine eventProb_le_of_selfCorrectionBranch
    (A := fun c : κ → ZMod 2 =>
      (combineConstraints cs c).const
        + Codes.Hadamard.hadamard w (Codes.Hadamard.quadraticPolynomialQuery
            (combineConstraints cs c).lin
            (combineConstraints cs c).quad) = 0)
    (Bad := fun p => scRead π p.2 (Codes.Hadamard.quadraticPolynomialQuery
        (combineConstraints cs p.1).lin
        (combineConstraints cs p.1).quad)
      ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.quadraticPolynomialQuery
        (combineConstraints cs p.1).lin
        (combineConstraints cs p.1).quad))
    ?_ ?_
  · intro p hp
    by_cases hbad : scRead π p.2 (Codes.Hadamard.quadraticPolynomialQuery
        (combineConstraints cs p.1).lin
        (combineConstraints cs p.1).quad)
      ≠ Codes.Hadamard.hadamard w (Codes.Hadamard.quadraticPolynomialQuery
        (combineConstraints cs p.1).lin
        (combineConstraints cs p.1).quad)
    · exact Or.inr hbad
    · refine Or.inl ?_
      rw [not_not] at hbad
      have := hp
      unfold constraintAccept at this
      rw [hbad] at this
      exact this
  · intro u
    exact eventProb_scRead_ne_le π w hsc
      (Codes.Hadamard.quadraticPolynomialQuery
        (combineConstraints cs u).lin
        (combineConstraints cs u).quad)

/-! ## The algebraic core -/

/-- **High algebraic acceptance produces a satisfying assignment that the table encodes.**

If the BLR test accepts `π` with probability `≥ 1 - ε`, the tensor test with probability
`> 3/4 + 6ε` and the constraint test with probability `> 1/2 + 2ε`, then there is a `GF(2)`
assignment `a` satisfying every constraint `cs k` such that `π` is within `ε` of the Hadamard
encoding of `quadraticHadamardVector a` (the assignment together with its tensor square).

The closeness clause is used by the input-consistency test, which reads `a`'s input coordinates
through self-corrected reads of the same table. -/
theorem exists_forall_holds_of_algebraicAcceptance {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (cs : κ → GF2Constraint ι)
    (π : (Codes.Hadamard.QuadraticIndex ι → ZMod 2) → ZMod 2) {ε : ℝ}
    (hblr : 1 - ε ≤ blrAcceptProb π)
    (htensor : 3 / 4 + 6 * ε < Probability.eventProb (tensorAccept π))
    (hcons : 1 / 2 + 2 * ε < Probability.eventProb (constraintAccept cs π)) :
    ∃ a : ι → ZMod 2, (∀ k, (cs k).holds a) ∧
      Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex ι → ZMod 2 =>
        π x ≠ Codes.Hadamard.hadamard (Codes.Hadamard.quadraticHadamardVector a) x) ≤ ε := by
  classical
  -- BLR and self-correction, then the identification of the linear functional with a word
  obtain ⟨L, hdist, hsc0⟩ := exists_linear_selfCorrect_of_blrAcceptProb π hblr
  obtain ⟨w, hw⟩ := exists_hadamard_eq_of_linear L
  have hsc : ∀ x, 1 - 2 * ε ≤ Probability.eventProb (fun r => π (r + x) + π r
      = Codes.Hadamard.hadamard w x) := by
    intro x
    have := hsc0 x
    rwa [hw x] at this
  have hdistw : Probability.eventProb (fun x => π x ≠ Codes.Hadamard.hadamard w x) ≤ ε := by
    have hev : (fun x => π x ≠ Codes.Hadamard.hadamard w x) = (fun x => π x ≠ L x) := by
      funext x
      rw [hw x]
    rw [hev]
    exact hdist
  -- the tensor test forces `w` to be a quadratic-Hadamard word
  set a : ι → ZMod 2 := fun i => w (Sum.inl i) with hadef
  have hqhv : w = Codes.Hadamard.quadraticHadamardVector a := by
    by_contra hne
    have hbound := linearHadamard_mulTest_zero_eventProb_le_three_quarters_of_ne_quadraticHadamard
      w hne
    have hle := eventProb_tensorAccept_le π w hsc
    linarith
  -- the constraint test forces `a` to satisfy the whole system
  have hfull : ∀ k, (cs k).holds a := by
    by_contra hnot
    obtain ⟨k0, hk0⟩ := not_forall.mp hnot
    have hhalf := eventProb_combineConstraints_holds_eq_half_of_exists_violated
      cs a (k0 := k0) hk0
    have hle := eventProb_constraintAccept_le cs π w hsc
    have hrw : (fun c : κ → ZMod 2 =>
        (combineConstraints cs c).const
          + Codes.Hadamard.hadamard w (Codes.Hadamard.quadraticPolynomialQuery
              (combineConstraints cs c).lin
              (combineConstraints cs c).quad) = 0)
        = (fun c => (combineConstraints cs c).holds a) := by
      funext c
      rw [hqhv]
      exact propext
        (GF2Constraint.holds_iff_quadraticHadamard (combineConstraints cs c) a).symm
    rw [hrw, hhalf] at hle
    linarith
  exact ⟨a, hfull, by rw [← hqhv]; exact hdistw⟩

/-- **Circuit form of `exists_forall_holds_of_algebraicAcceptance`**: for the arithmetized
constraints `gf2Constraint C`, the assignment `a` is `GF2FullySat C a`. -/
theorem exists_gf2FullySat_of_algebraicAcceptance {n : ℕ} (C : PCP.Circuit n)
    (π : (Codes.Hadamard.QuadraticIndex (Fin C.numVars) → ZMod 2) → ZMod 2) {ε : ℝ}
    (hblr : 1 - ε ≤ blrAcceptProb π)
    (htensor : 3 / 4 + 6 * ε < Probability.eventProb (tensorAccept π))
    (hcons : 1 / 2 + 2 * ε < Probability.eventProb (constraintAccept (gf2Constraint C) π)) :
    ∃ a : Fin C.numVars → ZMod 2, GF2FullySat C a ∧
      Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex (Fin C.numVars) → ZMod 2 =>
        π x ≠ Codes.Hadamard.hadamard (Codes.Hadamard.quadraticHadamardVector a) x) ≤ ε :=
  exists_forall_holds_of_algebraicAcceptance (gf2Constraint C) π hblr htensor hcons

/-- **The circuit is satisfied by the decoded input**: under the same acceptance hypotheses there is
an assignment `a` with `C.satByInput (gf2Input C a)` whose quadratic-Hadamard encoding is within
`ε` of `π`. This is the form used in the soundness analysis of the terminal base test. -/
theorem exists_satByInput_of_algebraicAcceptance {n : ℕ} (C : PCP.Circuit n)
    (π : (Codes.Hadamard.QuadraticIndex (Fin C.numVars) → ZMod 2) → ZMod 2) {ε : ℝ}
    (hblr : 1 - ε ≤ blrAcceptProb π)
    (htensor : 3 / 4 + 6 * ε < Probability.eventProb (tensorAccept π))
    (hcons : 1 / 2 + 2 * ε < Probability.eventProb (constraintAccept (gf2Constraint C) π)) :
    ∃ a : Fin C.numVars → ZMod 2, C.satByInput (gf2Input C a) ∧
      Probability.eventProb (fun x : Codes.Hadamard.QuadraticIndex (Fin C.numVars) → ZMod 2 =>
        π x ≠ Codes.Hadamard.hadamard (Codes.Hadamard.quadraticHadamardVector a) x) ≤ ε := by
  obtain ⟨a, hfull, hclose⟩ := exists_gf2FullySat_of_algebraicAcceptance C π hblr htensor hcons
  exact ⟨a, satByInput_of_gf2FullySat C hfull, hclose⟩

end

end
end PCP.BGHSV05
