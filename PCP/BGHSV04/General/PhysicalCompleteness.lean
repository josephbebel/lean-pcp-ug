import PCP.BGHSV04.General.Readback
import PCP.BGHSV04.Structured.CktSATProximity

/-!
# General-`m` completeness of the bundled physical algebraic tests on Structured-CktSAT

In this component the *logical* tests are the paper's algebraic tests applied to the polynomials
themselves; the *physical* tests are what the verifier checks on the values it actually reads
from the bundled proof oracle, which at ambient dimension `m` stores the shifted values
`Ã_i ∘ S^{⌊i/h⌋}` and `P^{(b)}_{i,j} ∘ S^{j+⌊i/h⌋}` of Equation (5).

`structuredCanonical_algebraicTestFieldAccepts_of_legal` (`PCP.BGHSV04.Structured.CktSATProximity`)
proves that the §6.3 canonical polynomials pass the four logical algebraic tests, at every ambient
dimension.  `bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts`
(`PCP.BGHSV04.General.Readback`) turns logical facts about those polynomials into the general-`m`
physical predicate `generalAlgebraicTestFieldAccepts`.  This file proves the facts that
conversion needs for Structured-CktSAT instances, none of which is a direct instance of the logical
theorem:

* `wrappedDeBruijnLayerSuccessor_blockIndex_mod`: the routing graph's successor moves the
  Equation (5) block index `⌊i/h⌋` by at most one *modulo the ambient dimension*.  The literal
  successor condition fails at the wrap-around layer, where the successor's block index drops back
  to `0`; the congruence still holds there, because `l/h ≡ 0 (mod m)`, the layer count being a
  multiple of the routing dimension `m·h`.
* `structuredConstraintFamily_edgeConsistencyAccepts_at`: Equation (3) holds at every ambient
  point, not only at the sampled fiber point.  This is the content of
  `structuredConstraintFamily_edgeView_accepts`, whose proof never uses the fiber structure; the
  physical test needs it at the shifted point `S^{⌊i/h⌋+1}(x)`, which is not a fiber point.
* `structuredConstraintFamily_terminal_zero` and
  `exists_structuredCanonicalConstraint_polynomialFamily`: the terminal stage vanishes
  identically, and every stage is an explicit polynomial of bounded total degree (needed because
  the physical Low-Degree test reads the polynomial on the `S^k`-image of the canonical line, and
  only its total degree is invariant under that change of variables).
* `conjugatedStageFamily`: the paper's **Equation (6)** prover.  At `m ≥ 2` the correct auxiliary
  stages are not `structuredConstraintFamily`: the bundled stage pair `(c, c+1)` interpolates the
  coordinate `c` of `S^{⌊i/h⌋+1}(x)`, so the ladder has to be run on the conjugated stage zero and
  transported back.  Stage zero is unchanged, so the Edge-Consistency test is unaffected.

The main results are `structuredCanonical_generalAlgebraicTestFieldAccepts_of_legal` (the canonical
bundled physical oracle passes the general-`m` four-test predicate),
`structuredCanonical_generalZeroPropagationAccepts_of_legal` (it passes the all-`(i, c, b)` Robust
Zero Propagation Test on two lines), and their combination
`structuredCanonical_bundledPhysicalGeneralBinaryAccepts_of_legal`: the local predicate of the
general-`m` bundled physical verifier accepts the canonical proof of a legal Structured-CktSAT
instance, at every ambient dimension.  At the verifier level this is
`structuredCanonical_bundledPhysicalGeneralVerifier_completenessOne`: perfect completeness of
`bundledPhysicalGeneralVerifier`, whose query complexity is `6|F| + |H| = O(n^{1/m})` rather than
the `Θ(n)` of the `m = 1` construction.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- **The wrapped routing successor moves the Equation-(5) block index by at most one, mod `m`.**

`bundledPhysicalEdgeFieldViewLast_eq_paper`'s two-line collapse needs
`⌊(i+1)/h⌋ ≡ ⌊i/h⌋` or `⌊i/h⌋+1 (mod m)`.  Off the wrap this is the literal Nat statement; at the
wrap (`i = l-1`, successor `0`) the block index drops from `l/h - 1` to `0`, and the congruence
holds precisely because `l/h` is a multiple of `m`. -/
theorem wrappedDeBruijnLayerSuccessor_blockIndex_mod
    {l h m c : ℕ} (hl : 0 < l) (hh : 0 < h) (hc : 0 < c)
    (hlc : l = h * c) (hcm : c % m = 0) (i : Fin l) :
    (wrappedDeBruijnLayerSuccessor hl i).1 / h = i.1 / h ∨
      (wrappedDeBruijnLayerSuccessor hl i).1 / h % m = (i.1 / h + 1) % m := by
  rcases Nat.lt_or_ge (i.1 + 1) l with hlt | hge
  · have hval : (wrappedDeBruijnLayerSuccessor hl i).1 = i.1 + 1 := by
      simp [wrappedDeBruijnLayerSuccessor, Nat.mod_eq_of_lt hlt]
    rw [hval, Nat.succ_div]
    by_cases hd : h ∣ i.1 + 1
    · right; simp [hd]
    · left; simp [hd]
  · have heq : i.1 + 1 = l := le_antisymm i.isLt hge
    have hval : (wrappedDeBruijnLayerSuccessor hl i).1 = 0 := by
      simp [wrappedDeBruijnLayerSuccessor, heq]
    right
    rw [hval]
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hmul : h * (c' + 1) = h * c' + h := by ring
    have hi : i.1 = (h - 1) + h * c' := by omega
    have hidiv : i.1 / h = c' := by
      rw [hi, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hidiv, hcm]
    simp

/-- **Equation (3) holds at every ambient point.**

The general-`m` analogue of `structuredConstraintFamily_edgeView_accepts`: that theorem asserts the
Edge-Consistency rule only at the sampled fiber point `lastCoordinateFiberPoint r.edgeFiber t`,
whereas the physical bundle at ambient dimension `m ≥ 2` reads the five Edge values at the *shifted*
point `S^{⌊i/h⌋+1}(x)`, which is not a fiber point of the sampled line.  The canonical constraint
value satisfies the rule identically, so no fiber structure is needed. -/
theorem structuredConstraintFamily_edgeConsistencyAccepts_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l n : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (assignmentPolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (hdef : ∀ z, (p₀ z, p₁ z) =
      structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        psi1 gatePolynomial assignmentPolynomial z.1 z.2)
    (i : Fin l) (x : Fin (n + 1) → F) :
    edgeConsistencyAccepts
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁ psi1 gatePolynomial)
      (edgeConsistencyFieldView
        (bundledFieldOracle
          (fun j y => MvPolynomial.aeval y (assignmentPolynomial j))
          (structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁))
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (fun _ z => z)
        (fun j z => structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh j.1 z) i x)
      (i, x) := by
  have hp₀ :
      p₀ (i, x) =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).1 :=
    congrArg Prod.fst (hdef (i, x))
  have hp₁ :
      p₁ (i, x) =
        (structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
          psi1 gatePolynomial assignmentPolynomial i x).2 :=
    congrArg Prod.snd (hdef (i, x))
  unfold edgeConsistencyAccepts edgeConsistencyCode
  constructor
  · simp [edgeConsistencyFieldView, structuredConstraintFamily,
      structuredEdgeRule₀, zeroPropagationFamily, hp₀, hp₁,
      structuredASConstraintValue, structuredPsiPrime]
  · simp [edgeConsistencyFieldView, structuredConstraintFamily,
      structuredEdgeRule₁, zeroPropagationFamily, hp₀, hp₁,
      structuredASConstraintValue, structuredPsiPrime]
    apply congrArg (fun v : Fin 4 → F => MvPolynomial.aeval v psi1)
    funext q
    fin_cases q <;> simp

/-- The terminal stage of the canonical constraint family vanishes identically.

This is the Identity Test's completeness, in the pointwise form the physical bundle needs: the
bundle reads `P^{(b)}_{i,m}` at a *shifted* point, so an assertion restricted to the sampled
identity fiber would not suffice. -/
theorem structuredConstraintFamily_terminal_zero
    {F : Type*} [Field F]
    {H l n : ℕ}
    (nodes : Fin H → F)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (hidentity₀ :
      ∀ i : Fin l,
        zeroPropagationStage nodes (n + 1)
          (zeroPropagationFamily nodes
            (fun z => p₀ (i, z)) (n + 1)))
    (hidentity₁ :
      ∀ i : Fin l,
        zeroPropagationStage nodes (n + 1)
          (zeroPropagationFamily nodes
            (fun z => p₁ (i, z)) (n + 1)))
    (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F) :
    structuredConstraintFamily nodes p₀ p₁ i
      (Fin.last (n + 1)) b x = 0 := by
  by_cases hb : b = 0
  · have h0 : zeroPropagationFamily nodes
        (fun z => p₀ (i, z)) (n + 1) x = 0 := by
      apply hidentity₀ i x
      intro k hk
      omega
    simpa [structuredConstraintFamily, hb] using h0
  · have h1 : zeroPropagationFamily nodes
        (fun z => p₁ (i, z)) (n + 1) x = 0 := by
      apply hidentity₁ i x
      intro k hk
      omega
    simpa [structuredConstraintFamily, hb] using h1

/-- **Every stage of the canonical constraint family is a bounded-total-degree polynomial.**

`structuredCanonicalConstraint_lowDegreeLineAccepts` establishes this only along a canonical line;
the physical bundle reads the same family along the `S^k`-image of that line, and only the ambient
total degree is invariant under that change of variables.  So the polynomial realization has to be
exposed. -/
theorem exists_structuredCanonicalConstraint_polynomialFamily
    {F Gate : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l n : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2)) :
    ∃ Q : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
        structuredConstraintFamily (structuredHNodes basis hhf)
            (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable) i j b x =
          MvPolynomial.eval x (Q i j b)) ∧
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2), (Q i j b).totalDegree ≤
        (if b = 0 then
            Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
          else
            ((Fintype.card Gate - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
          (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1)) := by
  classical
  choose p₀ p₁ hp₀ hp₁ hd₀ hd₁ using
    fun i : Fin l => canonicalStructuredASConstraintValue_stageZero_polynomials basis hh4 hhf hhh
      hl gateNodes rule gateTable assignmentTable i
  have hc₀ :
      (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
        gateTable assignmentTable) =
        (fun z : Fin l × (Fin (n + 1) → F) => MvPolynomial.eval z.2 (p₀ z.1)) := by
    funext z
    exact (hp₀ z.1 z.2).symm
  have hc₁ :
      (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
        gateTable assignmentTable) =
        (fun z : Fin l × (Fin (n + 1) → F) => MvPolynomial.eval z.2 (p₁ z.1)) := by
    funext z
    exact (hp₁ z.1 z.2).symm
  refine ⟨fun i j b => zeroPropagationPolynomialFamily (structuredHNodes basis hhf)
      (if b = 0 then p₀ i else p₁ i) (j : ℕ), ?_, ?_⟩
  · intro i j b x
    rw [hc₀, hc₁]
    exact structuredConstraintFamily_eq_eval_zeroPropagationPolynomialFamily
      (structuredHNodes basis hhf) p₀ p₁ i j b x
  · intro i j b
    refine (totalDegree_zeroPropagationPolynomialFamily_le _ _ _).trans ?_
    have hbase : (if b = 0 then p₀ i else p₁ i).totalDegree ≤
        (if b = 0 then
            Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
          else
            ((Fintype.card Gate - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              ((n + 1) * Fintype.card (Fin h → ZMod 2))) := by
      by_cases hb : b = 0
      · simpa [hb] using hd₀ i
      · simpa [hb] using hd₁ i
    omega

/-! ### The paper's Equation (6) prover

The paper is explicit that at ambient dimension `m ≥ 2` the prover does not run the §6.3 ladder on
`P^{(b)}_{i,0}` itself:

> Since `S(H^m) = H^m`, checking if `P^{(b)}_{i,0}` vanishes on `H^m` is equivalent to checking if
> `P^{(b)}_{i,0} ∘ S^{⌊i/h⌋}` vanishes on `H^m`.  Hence, we can perform the zero propagation on the
> polynomials `P^{(b)}_{i,0} ∘ S^{⌊i/h⌋}` instead […]  In other words, we need to verify
> Equation (6) instead of Equation (4).

`conjugatedStageFamily` is that prover: run the ordinary ladder on the conjugated stage zero, then
transport back by `S^{-⌊i/h⌋}`.  It makes the Equation (4) hypothesis of `bundledConjugatedStage`
in `bundledPhysicalGeneralZeroPropagation_accepts_of_relation` hold.  With the unconjugated family
that hypothesis is false at `m ≥ 2`, because the bundled stage pair `(c, c+1)` interpolates the
coordinate `c` of `S^{⌊i/h⌋}(x)`, which is coordinate `(c - ⌊i/h⌋) mod m` of `x`.

Stage zero is unchanged by the construction (`conjugatedStageFamily_zero`), so the
Edge-Consistency test, the only test that reads stage zero, is unaffected. -/

/-- The §6.3 auxiliary stages of the general-`m` prover: the ordinary zero-propagation ladder run
on the conjugated stage zero `P^{(b)}_{i,0} ∘ S^{shift i}`, transported back by `S^{-shift i}`.

The exponent is a parameter because the verifier reads the relabeled bundle `Π ∘ S`, so the
exponent at which the physical Edge-Consistency, Identity and Zero-Propagation tests read component
`i` is `⌊i/h⌋ + 1`, not the paper's `⌊i/h⌋`. -/
def conjugatedStageFamily
    {F : Type*} [Field F] {l n H : ℕ}
    (nodes : Fin H → F) (shift : Fin l → ℕ)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F) :
    Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F := fun i j b x =>
  structuredConstraintFamily nodes
    (fun z => p₀ (z.1, rightCyclicShiftIterate (shift z.1) z.2))
    (fun z => p₁ (z.1, rightCyclicShiftIterate (shift z.1) z.2))
    i j b (leftCyclicShiftIterate (shift i) x)

/-- **Stage zero is unchanged**: the conjugation and its inverse cancel at `j = 0`.  So the
Edge-Consistency test, which reads only `P^{(b)}_{i,0}`, sees exactly the constraint value of the
§6.2 arithmetization. -/
theorem conjugatedStageFamily_zero
    {F : Type*} [Field F] {l n H : ℕ}
    (nodes : Fin H → F) (shift : Fin l → ℕ)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F) :
    conjugatedStageFamily nodes shift p₀ p₁ i (0 : Fin (n + 2)) b x =
      (if b = 0 then p₀ (i, x) else p₁ (i, x)) := by
  show (if b = 0 then
      p₀ (i, rightCyclicShiftIterate (shift i) (leftCyclicShiftIterate (shift i) x))
    else
      p₁ (i, rightCyclicShiftIterate (shift i) (leftCyclicShiftIterate (shift i) x))) = _
  rw [rightCyclicShiftIterate_leftCyclicShiftIterate]

/-- Equation (6): read at the shifted point, the conjugated prover's stages are the plain ladder
stages, so they satisfy Equation (4) coordinate by coordinate. -/
theorem conjugatedStageFamily_shifted
    {F : Type*} [Field F] {l n H : ℕ}
    (nodes : Fin H → F) (shift : Fin l → ℕ)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (i : Fin l) (b : Fin 2) (j : Fin (n + 2)) (x : Fin (n + 1) → F) :
    conjugatedStageFamily nodes shift p₀ p₁ i j b (rightCyclicShiftIterate (shift i) x) =
      structuredConstraintFamily nodes
        (fun z => p₀ (z.1, rightCyclicShiftIterate (shift z.1) z.2))
        (fun z => p₁ (z.1, rightCyclicShiftIterate (shift z.1) z.2))
        i j b x := by
  show structuredConstraintFamily nodes
      (fun z => p₀ (z.1, rightCyclicShiftIterate (shift z.1) z.2))
      (fun z => p₁ (z.1, rightCyclicShiftIterate (shift z.1) z.2)) i j b
      (leftCyclicShiftIterate (shift i) (rightCyclicShiftIterate (shift i) x)) = _
  rw [leftCyclicShiftIterate_rightCyclicShiftIterate]

/-- **Equation (4) for consecutive ladder stages.**  Stage `c + 1` of `zeroPropagationFamily` is by
construction the `|H|`-term interpolation of stage `c` along coordinate `c`. -/
theorem zeroPropagationRelation_structuredConstraintFamily
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l n H : ℕ} (nodes : Fin H → F)
    (P Q : (Fin l × (Fin (n + 1) → F)) → F) (i : Fin l) (b : Fin 2) (c : Fin (n + 1)) :
    ZeroPropagationRelation nodes c
      (fun x => structuredConstraintFamily nodes P Q i c.castSucc b x)
      (fun x => structuredConstraintFamily nodes P Q i c.succ b x) := by
  intro x
  show zeroPropagationFamily nodes _ ((c.succ : Fin (n + 2)) : ℕ) x = _
  rw [show ((c.succ : Fin (n + 2)) : ℕ) = c.val + 1 from rfl]
  simp only [zeroPropagationFamily, dite_eq_left c.isLt, zeroPropagationNext, Fin.eta]
  rfl

/-- **The conjugated prover's terminal stage vanishes identically.** -/
theorem conjugatedStageFamily_terminal_zero
    {F : Type*} [Field F] {l n H : ℕ}
    (nodes : Fin H → F) (shift : Fin l → ℕ)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (hidentity₀ :
      ∀ i : Fin l,
        zeroPropagationStage nodes (n + 1)
          (zeroPropagationFamily nodes
            (fun z => p₀ (i, rightCyclicShiftIterate (shift i) z)) (n + 1)))
    (hidentity₁ :
      ∀ i : Fin l,
        zeroPropagationStage nodes (n + 1)
          (zeroPropagationFamily nodes
            (fun z => p₁ (i, rightCyclicShiftIterate (shift i) z)) (n + 1)))
    (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F) :
    conjugatedStageFamily nodes shift p₀ p₁ i (Fin.last (n + 1)) b x = 0 :=
  structuredConstraintFamily_terminal_zero nodes _ _ hidentity₀ hidentity₁ i b _

/-- **Every stage of the conjugated prover is a bounded-total-degree polynomial.**

Both conjugations are `MvPolynomial.rename` by a coordinate permutation, so they cost nothing in
total degree; the ladder itself costs `j·(|H| - 1)`. -/
theorem exists_conjugatedStageFamily_polynomials
    {F : Type*} [Field F] {l n H D₀ D₁ : ℕ}
    (nodes : Fin H → F) (shift : Fin l → ℕ)
    (p₀ p₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (q₀ q₁ : Fin l → MvPolynomial (Fin (n + 1)) F)
    (hq₀ : ∀ (i : Fin l) (x : Fin (n + 1) → F), p₀ (i, x) = MvPolynomial.eval x (q₀ i))
    (hq₁ : ∀ (i : Fin l) (x : Fin (n + 1) → F), p₁ (i, x) = MvPolynomial.eval x (q₁ i))
    (hd₀ : ∀ i : Fin l, (q₀ i).totalDegree ≤ D₀)
    (hd₁ : ∀ i : Fin l, (q₁ i).totalDegree ≤ D₁) :
    ∃ Q : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
        conjugatedStageFamily nodes shift p₀ p₁ i j b x =
          MvPolynomial.eval x (Q i j b)) ∧
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
        (Q i j b).totalDegree ≤ (if b = 0 then D₀ else D₁) + (j : ℕ) * (H - 1)) := by
  classical
  set R₀ : Fin l → MvPolynomial (Fin (n + 1)) F := fun i =>
    MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) (shift i))) (q₀ i) with hR₀
  set R₁ : Fin l → MvPolynomial (Fin (n + 1)) F := fun i =>
    MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) (shift i))) (q₁ i) with hR₁
  refine ⟨fun i j b => MvPolynomial.rename ((finRotate (n + 1))^[shift i])
      (zeroPropagationPolynomialFamily nodes (if b = 0 then R₀ i else R₁ i) (j : ℕ)), ?_, ?_⟩
  · intro i j b x
    have hshift₀ : (fun z : Fin l × (Fin (n + 1) → F) =>
          p₀ (z.1, rightCyclicShiftIterate (shift z.1) z.2)) =
        (fun z : Fin l × (Fin (n + 1) → F) => MvPolynomial.eval z.2 (R₀ z.1)) := by
      funext z
      rw [hq₀, hR₀, MvPolynomial.eval_rename,
        rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
    have hshift₁ : (fun z : Fin l × (Fin (n + 1) → F) =>
          p₁ (z.1, rightCyclicShiftIterate (shift z.1) z.2)) =
        (fun z : Fin l × (Fin (n + 1) → F) => MvPolynomial.eval z.2 (R₁ z.1)) := by
      funext z
      rw [hq₁, hR₁, MvPolynomial.eval_rename,
        rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
    show structuredConstraintFamily nodes _ _ i j b
        (leftCyclicShiftIterate (shift i) x) = _
    rw [hshift₀, hshift₁,
      structuredConstraintFamily_eq_eval_zeroPropagationPolynomialFamily nodes R₀ R₁ i j b,
      leftCyclicShiftIterate_eq_comp, ← MvPolynomial.eval_rename]
  · intro i j b
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    refine (totalDegree_zeroPropagationPolynomialFamily_le _ _ _).trans ?_
    have hbase : (if b = 0 then R₀ i else R₁ i).totalDegree ≤ (if b = 0 then D₀ else D₁) := by
      by_cases hb : b = 0
      · simpa [hb, hR₀] using (MvPolynomial.totalDegree_rename_le _ (q₀ i)).trans (hd₀ i)
      · simpa [hb, hR₁] using (MvPolynomial.totalDegree_rename_le _ (q₁ i)).trans (hd₁ i)
    omega

/-- Two constraint families agreeing at stage zero give the same Edge-Consistency view: the
Edge-Consistency test reads only `P^{(b)}_{i,0}` and the assignment slots. -/
theorem edgeConsistencyFieldView_congr_stageZero
    {F : Type*} [Field F] {l n : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (C C' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (hstage : ∀ (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F),
      C i (0 : Fin (n + 2)) b x = C' i (0 : Fin (n + 2)) b x)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (i : Fin l) (x : Fin (n + 1) → F) :
    edgeConsistencyFieldView (bundledFieldOracle assignment C) nextLayer gamma₀ gamma₁ i x =
      edgeConsistencyFieldView (bundledFieldOracle assignment C') nextLayer gamma₀ gamma₁ i x := by
  funext k
  fin_cases k <;>
    simp [edgeConsistencyFieldView, bundledFieldOracle, constraintSlot, assignmentSlot, hstage]

/-- **The conjugated canonical constraint stages are bounded-total-degree polynomials.**

`exists_structuredCanonicalConstraint_polynomialFamily` for the Equation-(6) prover: the same
degree bound survives, because both conjugations are coordinate renamings. -/
theorem exists_structuredConjugatedCanonical_polynomials
    {F Gate : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l n : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (shift : Fin l → ℕ) :
    ∃ Q : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
        conjugatedStageFamily (structuredHNodes basis hhf) shift
            (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable) i j b x =
          MvPolynomial.eval x (Q i j b)) ∧
      (∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2), (Q i j b).totalDegree ≤
        (if b = 0 then
            Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
          else
            ((Fintype.card Gate - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
          (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1)) := by
  classical
  choose a₀ a₁ ha₀ ha₁ hda₀ hda₁ using
    fun i : Fin l => canonicalStructuredASConstraintValue_stageZero_polynomials basis hh4 hhf
      hhh hl gateNodes rule gateTable assignmentTable i
  exact exists_conjugatedStageFamily_polynomials (structuredHNodes basis hhf) shift _ _
    a₀ a₁ (fun i x => (ha₀ i x).symm) (fun i x => (ha₁ i x).symm) hda₀ hda₁

set_option maxHeartbeats 1600000 in
/-- **General-`m` completeness of the bundled physical algebraic tests on Structured-CktSAT.**

The general-`m` analogue of `bundledCanonical_algebraicTestFieldAccepts`
(`PCP.BGHSV04.Bundle.PCPP.Completeness`), obtained by passing the §6.3 canonical polynomials
through `bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts`: for a legal instance the
canonical oracle satisfies `generalAlgebraicTestFieldAccepts`.

The oracle is the relabeled Equation (5) bundle `Π ∘ S` of the canonical assignment family and of
the conjugated constraint stages `conjugatedStageFamily` of Equation (6); see the module docstring
of `PCP.BGHSV04.General.Readback` for why the verifier's last-axis Edge line convention forces the
relabeling, and the Equation (6) section above for why the ladder must be conjugated.

The two numeric side conditions `l = h·c` and `c ≡ 0 (mod n+1)` are what the wrap-around layer of
the routing graph needs (`wrappedDeBruijnLayerSuccessor_blockIndex_mod`); they hold for the routing
network of the construction, whose layer count is `5·(m·h)`. -/
theorem structuredCanonical_generalAlgebraicTestFieldAccepts_of_legal
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n c assignmentDegree constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (hc : 0 < c) (hlc : l = h * c) (hcm : c % (n + 1) = 0)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (Nat.succ_pos n) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n (Fintype.card (Fin h → ZMod 2)) pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    generalAlgebraicTestFieldAccepts pivot h assignmentDegree constraintDegree
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable))
      r
      (bundledPhysicalGeneralCanonicalFieldView h direction pivot
        (structuredHNodes basis hhf)
        (fun j => wrappedDeBruijnLayerSuccessor hl j)
        (bundledPhysicalEdgeLineFlag h (fun j => wrappedDeBruijnLayerSuccessor hl j))
        (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
        (fun j z => MvPolynomial.aeval (rightCyclicShift z)
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
        (fun j jj b z => conjugatedStageFamily (structuredHNodes basis hhf)
          (fun i : Fin l => i.1 / h + 1)
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) j jj b (rightCyclicShift z))
        r zeroBase) := by
  classical
  set p₀ := structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
    gateTable assignmentTable with hp₀def
  set p₁ := structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
    gateTable assignmentTable with hp₁def
  have hdef : ∀ z, (p₀ z, p₁ z) =
      structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable)
        (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) z.1 z.2 := by
    intro z
    rfl
  have hzero : ∀ (i : Fin l) (u : Fin (n + 1) → Fin h → ZMod 2),
      p₀ (i, fun q => structuredBinaryBlockNode basis hhf (u q)) = 0 ∧
      p₁ (i, fun q => structuredBinaryBlockNode basis hhf (u q)) = 0 := by
    intro i u
    have hz := eval_structuredASConstraintValue_eq_zero_of_legal basis hh4 hhf
      (Nat.succ_pos n) hhh hl gateNodes hgate rule gateTable assignmentTable hlegal i u
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have hzeroShift : ∀ (i : Fin l) (u : Fin (n + 1) → Fin h → ZMod 2),
      p₀ (i, rightCyclicShiftIterate (i.1 / h + 1)
        (fun q => structuredBinaryBlockNode basis hhf (u q))) = 0 ∧
      p₁ (i, rightCyclicShiftIterate (i.1 / h + 1)
        (fun q => structuredBinaryBlockNode basis hhf (u q))) = 0 := by
    intro i u
    have hcomp : rightCyclicShiftIterate (i.1 / h + 1)
        (fun q => structuredBinaryBlockNode basis hhf (u q)) =
        (fun q => structuredBinaryBlockNode basis hhf
          (u (cyclicShiftPerm (n + 1) (i.1 / h + 1) q))) := by
      rw [rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
      rfl
    rw [hcomp]
    exact hzero i (fun q => u (cyclicShiftPerm (n + 1) (i.1 / h + 1) q))
  have hidentity₀ := structuredPZero_component_implies_identityFamily basis hhf
    (fun z : Fin l × (Fin (n + 1) → F) =>
      p₀ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2))
    (fun i u => (hzeroShift i u).1)
  have hidentity₁ := structuredPZero_component_implies_identityFamily basis hhf
    (fun z : Fin l × (Fin (n + 1) → F) =>
      p₁ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2))
    (fun i u => (hzeroShift i u).2)
  obtain ⟨Q, hQeval, hQdeg⟩ := exists_structuredConjugatedCanonical_polynomials
    basis hh4 hhf hhh hl gateNodes rule gateTable assignmentTable
    (fun i : Fin l => i.1 / h + 1)
  have hstage : ∀ (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F),
      conjugatedStageFamily (structuredHNodes basis hhf) (fun i : Fin l => i.1 / h + 1)
          p₀ p₁ i (0 : Fin (n + 2)) b x =
        structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁ i (0 : Fin (n + 2)) b x := by
    intro i b x
    rw [conjugatedStageFamily_zero]
    rfl
  exact bundledPhysicalGeneralCanonical_algebraicTestFieldAccepts basis hhf hhh
    (structuredAssignmentInterpolants basis hh4 hhf assignmentTable) Q
    (fun j y => MvPolynomial.aeval y
      (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
    (conjugatedStageFamily (structuredHNodes basis hhf) (fun i : Fin l => i.1 / h + 1) p₀ p₁)
    (fun i x => congrFun (MvPolynomial.aeval_eq_eval x) _)
    (fun i j b x => hQeval i j b x)
    (fun i => (totalDegree_structuredInterpolation_le_card basis hhf _).trans hassignment)
    (fun i j b => (hQdeg i j b).trans (hconstraint i j b))
    direction pivot (structuredHNodes basis hhf)
    (fun j => wrappedDeBruijnLayerSuccessor hl j)
    (fun i => wrappedDeBruijnLayerSuccessor_blockIndex_mod hl hhh hc hlc hcm i)
    (structuredEdgeRule₀ basis hh4)
    (structuredEdgeRule₁
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants basis hhf gateNodes gateTable))
    (fun i x => by
      rw [edgeConsistencyFieldView_congr_stageZero _ _
        (structuredConstraintFamily (structuredHNodes basis hhf) p₀ p₁) hstage]
      exact structuredConstraintFamily_edgeConsistencyAccepts_at basis hh4 hhf hhh hl _ _ _
        p₀ p₁ hdef i x)
    (fun i b x => conjugatedStageFamily_terminal_zero (structuredHNodes basis hhf)
      (fun i : Fin l => i.1 / h + 1) p₀ p₁ hidentity₀ hidentity₁ i b x)
    r zeroBase

set_option maxHeartbeats 1600000 in
/-- **General-`m` completeness of the two-line Robust Zero Propagation Test**.

The Equation-(6) prover's stages, read through the relabeled bundle on the two first-axis lines
`L` and `S^{-1}(L)`, satisfy the all-`(i, c, b)` check
`bundledPhysicalGeneralZeroPropagationAccepts`. The two conjuncts are Equation (7) (from
`zeroPropagationRelation_structuredConstraintFamily` transported by `conjugatedStageFamily_shifted`)
and the low-degree condition on both lines (from `bundledPhysicalGeneralZeroLine_lowDegree`). -/
theorem structuredCanonical_generalZeroPropagationAccepts_of_legal
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n constraintDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n (Fintype.card (Fin h → ZMod 2)) pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    bundledPhysicalGeneralZeroPropagationAccepts constraintDegree (structuredHNodes basis hhf)
      (fun q => bundledPhysicalFieldOracle h
        (fun j z => MvPolynomial.aeval (rightCyclicShift z)
          (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
        (fun j jj b z => conjugatedStageFamily (structuredHNodes basis hhf)
          (fun i : Fin l => i.1 / h + 1)
          (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable)
          (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
            gateTable assignmentTable) j jj b (rightCyclicShift z))
        (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf) r zeroBase
          (Sum.inr (Sum.inr (Sum.inl q))))) := by
  classical
  obtain ⟨Q, hQeval, hQdeg⟩ := exists_structuredConjugatedCanonical_polynomials
    basis hh4 hhf hhh hl gateNodes rule gateTable assignmentTable
    (fun i : Fin l => i.1 / h + 1)
  set p₀ := structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
    gateTable assignmentTable with hp₀def
  set p₁ := structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
    gateTable assignmentTable with hp₁def
  set CC : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F :=
    conjugatedStageFamily (structuredHNodes basis hhf) (fun i : Fin l => i.1 / h + 1) p₀ p₁
    with hCCdef
  have hone : ∀ x : Fin (n + 1) → F,
      rightCyclicShift x = x ∘ ⇑(cyclicShiftPerm (n + 1) 1) :=
    fun x => rightCyclicShiftIterate_eq_comp_cyclicShiftPerm 1 x
  have hQrelEval : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2) (x : Fin (n + 1) → F),
      CC i j b (rightCyclicShift x) =
        MvPolynomial.eval x
          (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) 1)) (Q i j b)) := by
    intro i j b x
    rw [hQeval, MvPolynomial.eval_rename, hone]
  have hQrelDeg : ∀ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) 1)) (Q i j b)).totalDegree ≤
        constraintDegree :=
    fun i j b => (MvPolynomial.totalDegree_rename_le _ _).trans
      ((hQdeg i j b).trans (hconstraint i j b))
  have hstageEq : ∀ (i : Fin l) (b : Fin 2) (j : Fin (n + 2)) (x : Fin (n + 1) → F),
      CC i j b (rightCyclicShift (rightCyclicShiftIterate (i.1 / h) x)) =
        structuredConstraintFamily (structuredHNodes basis hhf)
          (fun z => p₀ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2))
          (fun z => p₁ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2)) i j b x := by
    intro i b j x
    rw [rightCyclicShiftIterate_succ_of_shift]
    exact conjugatedStageFamily_shifted (structuredHNodes basis hhf)
      (fun i : Fin l => i.1 / h + 1) p₀ p₁ i b j x
  refine bundledPhysicalGeneralZeroPropagation_accepts_of_relation
    (fun j z => MvPolynomial.aeval (rightCyclicShift z)
      (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
    (fun j jj b z => CC j jj b (rightCyclicShift z))
    direction pivot (structuredHNodes basis hhf) r zeroBase ?_ ?_
  · intro i j b side
    exact bundledPhysicalGeneralZeroLine_lowDegree _ _
      (fun i j b => MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) 1)) (Q i j b))
      hQrelEval hQrelDeg zeroBase i j b side
  · intro i cc b x
    show CC i cc.succ b (rightCyclicShift (rightCyclicShiftIterate (i.1 / h) x)) = _
    simp only [bundledConjugatedStage, hstageEq]
    exact zeroPropagationRelation_structuredConstraintFamily (structuredHNodes basis hhf)
      (fun z => p₀ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2))
      (fun z => p₁ (z.1, rightCyclicShiftIterate (z.1.1 / h + 1) z.2)) i b cc x

set_option maxHeartbeats 1600000 in
/-- **The general-`m` bundled physical verifier is complete on Structured-CktSAT.**

Every local predicate of `bundledPhysicalGeneralVerifier` (the four algebraic tests read off the
reconstructed logical view, and the all-`(i, c, b)` Robust Zero Propagation Test) accepts the
canonical Equation (5)/(6) proof oracle of the §6.3 arithmetization, at every ambient dimension
and at every random string.

This is the general-`m` analogue of `bundledPhysicalAlgebraicBinaryAccepts_canonical` composed
with `bundledCanonical_algebraicTestFieldAccepts` for `m = 1`. -/
theorem structuredCanonical_bundledPhysicalGeneralBinaryAccepts_of_legal
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n c bundleBits assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (hc : 0 < c) (hlc : l = h * c) (hcm : c % (n + 1) = 0)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (Nat.succ_pos n) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n (Fintype.card (Fin h → ZMod 2)) pivot)
    (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    bundledPhysicalGeneralBinaryAccepts pivot h assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (fun j => wrappedDeBruijnLayerSuccessor hl j)
      (bundledPhysicalEdgeLineFlag h (fun j => wrappedDeBruijnLayerSuccessor hl j))
      (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable))
      r
      (fun q => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle h
          (fun j z => MvPolynomial.aeval (rightCyclicShift z)
            (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
          (fun j jj b z => conjugatedStageFamily (structuredHNodes basis hhf)
            (fun i : Fin l => i.1 / h + 1)
            (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable)
            (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
              gateTable assignmentTable) j jj b (rightCyclicShift z))
          (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf)
            r zeroBase q))) :=
  bundledPhysicalGeneralBinaryAccepts_canonical hcard h direction pivot
    assignmentDegree constraintDegree (structuredHNodes basis hhf)
    (fun j => wrappedDeBruijnLayerSuccessor hl j)
    (bundledPhysicalEdgeLineFlag h (fun j => wrappedDeBruijnLayerSuccessor hl j))
    (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) _ _ _ _ r zeroBase
    (structuredCanonical_generalAlgebraicTestFieldAccepts_of_legal basis hh4 hhf hhh hl
      hc hlc hcm gateNodes hgate rule gateTable assignmentTable hlegal direction pivot r zeroBase
      hassignment hconstraint)
    (structuredCanonical_generalZeroPropagationAccepts_of_legal basis hh4 hhf hhh hl
      gateNodes rule gateTable assignmentTable direction pivot r zeroBase hconstraint)

set_option maxHeartbeats 1600000 in
/-- **Perfect completeness of the general-`m` bundled physical verifier on Structured-CktSAT.**

`bundledPhysicalGeneralVerifier`, instantiated at the §6.3 canonical polynomials of a legal
Structured-CktSAT instance, accepts its canonical Equation (5)/(6) proof oracle on every random
string, at every ambient dimension.  Its query complexity is `6|F| + |H|`
(`bundledPhysicalGeneralQueryCount_eq`), which is `O(n^{1/m})` in the paper's regime
(`bundledPhysicalGeneralQueryCount_pow_lt_of_blockHeight`) rather than the `Θ(n)` of the `m = 1`
construction. -/
theorem structuredCanonical_bundledPhysicalGeneralVerifier_completenessOne
    {F Y Gate : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f h l n c bundleBits assignmentDegree constraintDegree : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (hc : 0 < c) (hlc : l = h * c) (hcm : c % (n + 1) = 0)
    [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin ((n + 1) * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal (Nat.succ_pos n) hhh hl rule gateTable assignmentTable)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ assignmentDegree)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card Gate - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ constraintDegree) :
    (bundledPhysicalGeneralVerifier hcard h direction pivot assignmentDegree constraintDegree
      (structuredHNodes basis hhf)
      (fun j => wrappedDeBruijnLayerSuccessor hl j)
      (bundledPhysicalEdgeLineFlag h (fun j => wrappedDeBruijnLayerSuccessor hl j))
      (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
      (structuredEdgeRule₀ basis hh4)
      (structuredEdgeRule₁
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0) rule)
        (structuredGateInterpolants basis hhf gateNodes gateTable))
      (fun j z => MvPolynomial.aeval (rightCyclicShift z)
        (structuredAssignmentInterpolants basis hh4 hhf assignmentTable j))
      (fun j jj b z => conjugatedStageFamily (structuredHNodes basis hhf)
        (fun i : Fin l => i.1 / h + 1)
        (structuredCanonicalConstraint₀ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable)
        (structuredCanonicalConstraint₁ basis hh4 hhf hhh hl gateNodes rule
          gateTable assignmentTable) j jj b (rightCyclicShift z))).CompletenessOne :=
  bundledPhysicalGeneralVerifier_completenessOne hcard h direction pivot assignmentDegree
    constraintDegree (structuredHNodes basis hhf)
    (fun j => wrappedDeBruijnLayerSuccessor hl j)
    (bundledPhysicalEdgeLineFlag h (fun j => wrappedDeBruijnLayerSuccessor hl j))
    (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) _ _ _ _
    (fun R => structuredCanonical_bundledPhysicalGeneralBinaryAccepts_of_legal hcard basis hh4
      hhf hhh hl hc hlc hcm gateNodes hgate rule gateTable assignmentTable hlegal direction pivot
      R.1 R.2 hassignment hconstraint)

end

end
end PCP.BGHSV04

