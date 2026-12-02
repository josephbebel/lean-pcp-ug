import PCP.BGHSV05.CSP.InputGuards

/-!
# The input-guarded univariate CSP and the dimension of its field

`PCP.BGHSV05.CSP.InputGuards` turns a Generalized de Bruijn Graph Coloring instance `P` into the
input-guarded coloring `InputGuarded.coloring P K`, whose colours are colours of `P` tagged by an
`Option Bool` and whose local rules fix the input length `K`, and arithmetizes it into a
`UniAlgCSP t 18` (Definition 6.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*) by `ProperWitness.exists_at`.

This file applies `ProperWitness.exists_at` once to the guarded coloring and keeps all of its
conclusions about the resulting instance `R`, including the exact values of the dimension `h` of
`H_t` and of `dim_𝔹 𝔽` (`InputGuarded.exists_fixedK_inputGuardedCarrier`). From these it derives
two bounds on `dim_𝔹 𝔽` for the same `R` (`exists_inputGuardedUniAlgCSP_width`): the lower bound
`h + 3·|colours of P| + 10 ≤ dim_𝔹 𝔽`, used in the degree argument of §5, and the upper bound
`dim_𝔹 𝔽 ≤ t + (6·|colours of P| + 22)·(log₂(t+1) + 1)`, i.e. `dim_𝔹 𝔽 = t + O(log t)`, which keeps
the randomness of the resulting verifier at `log₂ T + O(log log T)`.
`exists_inputGuardedUniAlgCSP_width_extractTarget` is the same statement with the clause about the
values of `R.extract` given separately for `some true`, `some false` and `none`.

## Implementation notes

The colour count of the guarded coloring is written out as `Fintype.card` of its colour type and
never abbreviated by a `def`: a closed `Nat`-valued constant makes the kernel's literal evaluator
fire on any non-syntactic definitional-equality check, and this cardinality is far too large to
evaluate.
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace InputGuarded

/-- The guarded coloring has `3 · |colours of P|` colours: a guarded colour is a colour of `P`
paired with an `Option Bool` tag. In particular the count does not depend on the input length
`K`. -/
theorem card_coloring_color (P : GeneralizedDeBruijnGraphColoring) (K : ℕ) :
    Fintype.card (coloring P K).Color = 3 * Fintype.card P.Color := by
  show Fintype.card (P.Color × Option Bool) = 3 * Fintype.card P.Color
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]
  ring

/-- **Input consistency from the decoder.** Suppose every assignment polynomial `A` satisfying the
constraint of `R` decodes to a valid colouring `C` of the guarded coloring, with `R.extract`
applied to `A (I_t i)` equal to the extracted tag of `C` at the `i`-th input vertex (and `none`
at the last position `i = 2^t - 1`). Then every such `A` is consistent with some Boolean input word
`z : Fin K → Bool`. The guard forces a Boolean tag at each of the `K` input positions and a blank
tag at the input positions beyond `K`. -/
theorem inputConsistency_of_decode (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ}
    (hK : K < 2 ^ t) (R : UniAlgCSP t 18)
    (hdecode : ∀ (A : Polynomial R.𝔽), R.SatisfiesConstraint A →
      ∃ C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → (coloring P K).Color,
        (coloring P K).SatisfiesColoringConstraints t C ∧
        (∀ i : Fin (2 ^ t),
          R.extract (A.eval (R.I i).1) =
            if i.val = 2 ^ t - 1 then none else
              (coloring P K).extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)))))
    (A : Polynomial R.𝔽) (hAsat : R.SatisfiesConstraint A) :
    ∃ z : Fin K → Bool, R.inputConsistency K hK.le z (fun x => A.eval x) := by
  classical
  rcases hdecode A hAsat with ⟨C, hC, hfull⟩
  have hprefixSome : ∀ i : Fin K,
      ∃ b : Bool, (coloring P K).extract (C (prefixVertex t K i)) = some b := by
    intro i
    let v := prefixVertex t K i
    have hp : prefixAt t K v := ⟨i, rfl⟩
    have hr := role_eq_prefix_of_prefixAt hp
    have hv := hC v
    change (coloring P K).colorConstraint
      (P.vType t v, role t K v) (C v)
      (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v)) = false at hv
    have hparts := (coloring_colorConstraint_eq_false_iff P K
      (P.vType t v, role t K v) (C v)
      (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v))).mp hv
    have hguard := hparts.2
    rw [hr] at hguard
    obtain ⟨b, hbtag, -⟩ := hguard
    refine ⟨b, ?_⟩
    simpa [coloring, v] using hbtag
  let z : Fin K → Bool := fun i => Classical.choose (hprefixSome i)
  refine ⟨z, ?_⟩
  constructor
  · intro i
    have hi : i.val < 2 ^ t := lt_of_lt_of_le i.isLt hK.le
    let j : Fin (2 ^ t) := ⟨i.val, hi⟩
    have hlast : j.val ≠ 2 ^ t - 1 := by
      dsimp [j]
      omega
    calc
      R.extract (A.eval (R.I ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩).1) =
          (coloring P K).extract
            (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))) := by
        simpa [j, hlast] using hfull j
      _ = some (z i) := by
        simpa [z, prefixVertex] using Classical.choose_spec (hprefixSome i)
  · intro k hk
    by_cases hlast : k.val = 2 ^ t - 1
    · simpa [hlast] using hfull k
    · let v := deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + k.val)
      have hbound : 2 * 2 ^ t + 1 + k.val < 8 * 2 ^ t := by
        omega
      have hs : suffixAt t K v := ⟨k.val, hk, hbound, rfl⟩
      have hr := role_eq_suffix_of_suffixAt hK hs
      have hv := hC v
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C v)
        (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v)) = false at hv
      have hparts := (coloring_colorConstraint_eq_false_iff P K
        (P.vType t v, role t K v) (C v)
        (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v))).mp hv
      have hguard := hparts.2
      rw [hr] at hguard
      have hnone := hguard.1
      calc
        R.extract (A.eval (R.I k).1) =
            (coloring P K).extract (C v) := by
          simpa [v, hlast] using hfull k
        _ = none := by
          simpa [coloring] using hnone

/-- **The input-guarded CSP with its field data.** For `K < 2^t` there is an instance
`R : UniAlgCSP t 18` with nonzero slopes, accepting the same inputs as `P` (`Accepts'`), such that
every satisfying assignment polynomial of degree `≤ 2^h` is consistent with some input word, the
constraint polynomial has degree at most `2^(h + |colours| + 7)` on such assignments, and
`h + |colours| + 10 ≤ dim_𝔹 𝔽`, where `|colours|` is the colour count of the guarded coloring.
It also gives the values of `R.extract` attained when the guarded coloring attains them, and the
exact values `h = max (s + (t+3) + 2) (|colours| + 2)` (with `s` from a `UnivariateFieldChoice t`)
and `dim_𝔹 𝔽 = h + |colours| + 10`. All clauses are about the same `R`, so that the lower and
upper bounds on `dim_𝔹 𝔽` derived from them apply to one instance. -/
theorem exists_fixedK_inputGuardedCarrier
    (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ} (hK : K < 2 ^ t) :
    ∃ (R : UniAlgCSP t 18) (choice : UnivariateFieldChoice t) (carrierDim : ℕ),
      -- If the guarded coloring's `extract` attains a value `some b`, then `R.extract` attains a
      -- value `some b` and the value `none`.
      ((∃ (c : (coloring P K).Color) (b : Bool), (coloring P K).extract c = some b) →
        (∃ (v : R.𝔽) (b : Bool), R.extract v = some b) ∧
          (∃ v : R.𝔽, R.extract v = none)) ∧
      -- For each bit `b`: if the guarded coloring's `extract` attains `some b`, so does
      -- `R.extract`.
      (∀ b : Bool, (∃ c : (coloring P K).Color, (coloring P K).extract c = some b) →
        ∃ v : R.𝔽, R.extract v = some b) ∧
      (∀ y : Fin K → Bool, P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      R.h + (Fintype.card (coloring P K).Color + 1) + 9 ≤ Module.finrank R.𝔹 R.𝔽 ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h → R.SatisfiesConstraint A →
        ∃ z : Fin K → Bool, R.inputConsistency K hK.le z (fun x => A.eval x)) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (Fintype.card (coloring P K).Color + 1) + 6)) ∧
      R.h = carrierDim ∧
      carrierDim =
        max (choice.s + (t + 3) + 2) (Fintype.card (coloring P K).Color + 2) ∧
      Module.finrank R.𝔹 R.𝔽 =
        carrierDim + (Fintype.card (coloring P K).Color + 1) + 9 := by
  classical
  obtain ⟨R, hextract, hextractBool, hslopes, hEquiv, hslack, hdecode, hdegree, choice, carrierDim,
      hh, hcarrier, hrank⟩ :=
    ProperWitness.exists_at (coloring P K) t
  exact ⟨R, choice, carrierDim, hextract, hextractBool,
    fun y => (accepts_iff_coloring P t K hK y).trans (hEquiv K y hK),
    hslopes, hslack,
    fun A _ hAsat => inputConsistency_of_decode P hK R hdecode A hAsat,
    hdegree, hh, hcarrier, hrank⟩

end InputGuarded

/-! ## The field dimension of a guarded CSP is `t + O(log t)`

Arithmetic for the upper bound, for a general colour count `C`. The same computation for the
coloring of `PCP.BGHSV05.Theorem25.CommonHatCSP` appears there as private lemmas. -/

/-- The primitive-period degree `Nat.log 2 ((t + 3) ^ 2 + 1) + 1` used by
`exists_univariateFieldChoice` is logarithmic in `t`. -/
theorem guarded_log_period_bound (t : ℕ) :
    Nat.log 2 ((t + 3) ^ 2 + 1) ≤ 2 * Nat.log 2 (t + 1) + 4 := by
  set L := Nat.log 2 (t + 1) with hL
  have hlt : t + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (t + 1)
  have h1 : t + 3 ≤ 2 ^ (L + 2) := by
    have hexp : (2 : ℕ) ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
    omega
  have hsq : (t + 3) ^ 2 ≤ (2 ^ (L + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
  have hpow : (2 ^ (L + 2) : ℕ) ^ 2 = 2 ^ (2 * L + 4) := by
    rw [← pow_mul]; ring_nf
  rw [hpow] at hsq
  have hone : (1 : ℕ) < 2 ^ (2 * L + 4) := Nat.one_lt_two_pow (by omega)
  have hexp2 : (2 : ℕ) ^ (2 * L + 5) = 2 * 2 ^ (2 * L + 4) := by ring
  have hlt2 : (t + 3) ^ 2 + 1 < 2 ^ (2 * L + 5) := by omega
  have hloglt := Nat.log_lt_of_lt_pow (b := 2) (x := 2 * L + 5) (y := (t + 3) ^ 2 + 1)
    (by positivity) hlt2
  omega

/-- The bound of `guardedFieldWidth_le` in the case `carrierDim = s + (t + 3) + 2`, the first term
of the maximum, for `s ≤ 2·log₂(t+1) + 5`. -/
theorem guardedFieldWidth_branch_left (t C s : ℕ)
    (hslog : s ≤ 2 * Nat.log 2 (t + 1) + 5) :
    s + (t + 3) + 2 + (C + 1) + 9 ≤ t + (2 * C + 22) * (Nat.log 2 (t + 1) + 1) := by
  have hmul : (2 * C + 22) * (Nat.log 2 (t + 1) + 1) ≥
      2 * Nat.log 2 (t + 1) + 2 * C + 22 := by
    nlinarith [Nat.zero_le (Nat.log 2 (t + 1))]
  omega

/-- The bound of `guardedFieldWidth_le` in the case `carrierDim = C + 2`, the second term of the
maximum. -/
theorem guardedFieldWidth_branch_right (t C : ℕ) :
    (C + 2) + (C + 1) + 9 ≤ t + (2 * C + 22) * (Nat.log 2 (t + 1) + 1) := by
  have hmul : (2 * C + 22) * (Nat.log 2 (t + 1) + 1) ≥ 2 * C + 22 := by
    nlinarith [Nat.zero_le (Nat.log 2 (t + 1))]
  omega

/-- If `carrierDim = max (s + (t+3) + 2) (C + 2)`, where `s` is the period degree of a
`UnivariateFieldChoice t`, and `rank = carrierDim + C + 10`, then
`rank ≤ t + (2C + 22)·(log₂(t+1) + 1)`: for a fixed colour count `C` the field dimension is
`t + O(log t)`. -/
theorem guardedFieldWidth_le {t C carrierDim rank : ℕ} (choice : UnivariateFieldChoice t)
    (hcarrier : carrierDim = max (choice.s + (t + 3) + 2) (C + 2))
    (hrank : rank = carrierDim + (C + 1) + 9) :
    rank ≤ t + (2 * C + 22) * (Nat.log 2 (t + 1) + 1) := by
  have hslog : choice.s ≤ 2 * Nat.log 2 (t + 1) + 5 := by
    have hbound := guarded_log_period_bound t
    have hsb := choice.hsbound
    rw [choice.hk] at hsb
    omega
  rw [hrank, hcarrier]
  rcases le_total (C + 2) (choice.s + (t + 3) + 2) with hcase | hcase
  · rw [max_eq_left hcase]
    exact guardedFieldWidth_branch_left t C choice.s hslog
  · rw [max_eq_right hcase]
    exact guardedFieldWidth_branch_right t C

/-- **The input-guarded CSP with both field-dimension bounds.** For `K < 2^t` there is an instance
`R : UniAlgCSP t 18` with nonzero slopes, accepting the same inputs as `P` (`Accepts'`), such that
`h + 3·|P.Color| + 10 ≤ dim_𝔹 𝔽 ≤ t + (6·|P.Color| + 22)·(log₂(t+1) + 1)`, every satisfying
assignment polynomial of degree `≤ 2^h` is consistent with some input word, the constraint
polynomial has degree at most `2^(h + 3·|P.Color| + 7)` on such assignments, and, if `P` has a
colour, `R.extract` attains some value `some b` and the value `none`. The constants
`3·|P.Color| + 1` and `6·|P.Color| + 22` depend only on `P`, not on `t` or `K`; this is the form
used by `exists_uniAlgCSP_binaryPCPPVerifier_constantSoundness`. -/
theorem exists_inputGuardedUniAlgCSP_width
    (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ} (hK : K < 2 ^ t) :
    ∃ R : UniAlgCSP t 18,
      -- The values of `R.extract` needed by
      -- `PCP.BGHSV05.FieldCSP.fullFieldInputCondition_satisfiable`. The guarded coloring's
      -- `extract` is the second projection, so one colour of `P` suffices.
      (Nonempty P.Color →
        (∃ (v : R.𝔽) (b : Bool), R.extract v = some b) ∧
          (∃ v : R.𝔽, R.extract v = none)) ∧
      (∀ y : Fin K → Bool, P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      R.h + (3 * Fintype.card P.Color + 1) + 9 ≤ Module.finrank R.𝔹 R.𝔽 ∧
      Module.finrank R.𝔹 R.𝔽 ≤
        t + (6 * Fintype.card P.Color + 22) * (Nat.log 2 (t + 1) + 1) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h → R.SatisfiesConstraint A →
        ∃ z : Fin K → Bool, R.inputConsistency K hK.le z (fun x => A.eval x)) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (3 * Fintype.card P.Color + 1) + 6)) := by
  classical
  obtain ⟨R, choice, carrierDim, hextract, -, hEquiv, hslopes, hslack, hinput, hdegree, -,
      hcarrier, hrank⟩ :=
    InputGuarded.exists_fixedK_inputGuardedCarrier P hK
  have hcard := InputGuarded.card_coloring_color P K
  rw [hcard] at hslack hdegree hcarrier hrank
  refine ⟨R, ?_, hEquiv, hslopes, hslack, ?_, hinput, hdegree⟩
  · -- `(c, some true)` is a guarded colour whose extracted value is its tag `some true`.
    rintro ⟨c⟩
    exact hextract ⟨(c, some true), true, rfl⟩
  have hwidth := guardedFieldWidth_le (C := 3 * Fintype.card P.Color) choice hcarrier hrank
  have harith : 2 * (3 * Fintype.card P.Color) + 22 = 6 * Fintype.card P.Color + 22 := by ring
  rwa [harith] at hwidth

/-- **The input-guarded CSP with the extraction values given separately.** The conclusion of
`exists_inputGuardedUniAlgCSP_width`, with its clause on `R.extract` replaced by: if `P` has a
colour, then `R.extract` attains each of `some true`, `some false` and `none`. This is needed when
a prescribed bit must be extracted at a sampled position. -/
theorem exists_inputGuardedUniAlgCSP_width_extractTarget
    (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ} (hK : K < 2 ^ t) :
    ∃ R : UniAlgCSP t 18,
      (Nonempty P.Color → ∃ v : R.𝔽, R.extract v = some true) ∧
      (Nonempty P.Color → ∃ v : R.𝔽, R.extract v = some false) ∧
      (Nonempty P.Color → ∃ v : R.𝔽, R.extract v = none) ∧
      (∀ y : Fin K → Bool, P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      R.h + (3 * Fintype.card P.Color + 1) + 9 ≤ Module.finrank R.𝔹 R.𝔽 ∧
      Module.finrank R.𝔹 R.𝔽 ≤
        t + (6 * Fintype.card P.Color + 22) * (Nat.log 2 (t + 1) + 1) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h → R.SatisfiesConstraint A →
        ∃ z : Fin K → Bool, R.inputConsistency K hK.le z (fun x => A.eval x)) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (3 * Fintype.card P.Color + 1) + 6)) := by
  classical
  obtain ⟨R, choice, carrierDim, hextract, hextractBool, hEquiv, hslopes, hslack, hinput, hdegree,
      hh, hcarrier, hrank⟩ :=
    InputGuarded.exists_fixedK_inputGuardedCarrier P hK
  have hcard := InputGuarded.card_coloring_color P K
  rw [hcard] at hslack hdegree hcarrier hrank
  refine ⟨R, ?_, ?_, ?_, hEquiv, hslopes, hslack, ?_, hinput, hdegree⟩
  · -- `(c, some true)` is a guarded colour whose extracted value is `some true`.
    rintro ⟨c⟩
    exact hextractBool true ⟨(c, some true), rfl⟩
  · rintro ⟨c⟩
    exact hextractBool false ⟨(c, some false), rfl⟩
  · rintro ⟨c⟩
    exact (hextract ⟨(c, some true), true, rfl⟩).2
  · have hwidth := guardedFieldWidth_le (C := 3 * Fintype.card P.Color) choice hcarrier hrank
    have harith : 2 * (3 * Fintype.card P.Color) + 22 = 6 * Fintype.card P.Color + 22 := by ring
    rwa [harith] at hwidth

end
end
end PCP.BGHSV05
