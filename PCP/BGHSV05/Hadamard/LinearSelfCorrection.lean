import PCP.BGHSV05.Theorem26.Crossover
import PCP.ABSSW.BooleanBLR

/-!
# Linear self-correction

If a table `f` agrees with a linear map `L` on all but an `ε`-fraction of its domain, then for
**every** point `x`, including the points where `f` itself is wrong, the *self-corrected* read

  `f (r + x) - f r`

equals `L x` for at least a `1 - 2ε` fraction of the offsets `r`. This is used throughout the
soundness analysis of the Hadamard PCP of proximity.

The proof is the union bound over the two reads, using that `r ↦ r + x` is a measure-preserving
bijection of the (uniform) offset space. It is stated three times:

* `PCP.BGHSV05.selfCorrectProb_ge_one_sub_two_mul`: over an arbitrary finite abelian group with an
  arbitrary `AddMonoidHom` target. Nothing about `GF(2)` or about Hadamard codes enters.
* `PCP.BGHSV05.selfCorrectProb_zmod2_ge_one_sub_two_mul`: the `GF(2)` case, where `-` is `+`, so
  the self-corrected read is the sum `f (r + x) + f r` of two table entries. This is the form the
  verifier's local decision predicate checks (two queries, one addition).
* `PCP.BGHSV05.selfCorrectProb_zmod2_ge_of_linearAgreementProb`: the same, with the hypothesis
  phrased as a lower bound on `PCP.DHK.HadLintest.linearAgreementProb`, which is the form of the
  conclusion of the BLR theorem
  `PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2` (an `L` with
  `globalBLRAcceptProb f ≤ linearAgreementProb f L`).

Two related statements elsewhere in the library have a different formulation:
`PCP.ABSSW.degreeHadamardSelfCorrect_received_eventProb_le_two` is stated for the *degree*-Hadamard
encoding against a fixed codeword rather than against an arbitrary close linear map, and
`PCP.GoldreichSudan.mlEncode_selfCorrect` is the multilinear interpolation identity, which is an
exact algebraic identity rather than a probability bound.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## The union bound over the two self-correcting reads -/

/-- **Shifting the offset does not change the error probability.**

`r ↦ r + x` is a bijection of the finite offset group, and `Probability.eventProb` is the uniform
average, so the probability that the *shifted* read `f (r + x)` disagrees with `L` is the probability that
the plain read does. -/
theorem eventProb_ne_add_right {V A : Type*} [Fintype V] [AddCommGroup V]
    (f : V → A) (L : V → A) (x : V) :
    Probability.eventProb (fun r : V => f (r + x) ≠ L (r + x))
      = Probability.eventProb (fun r : V => f r ≠ L r) := by
  classical
  refine Probability.eventProb_equiv (Equiv.addRight x) _ _ ?_
  intro r
  exact Iff.rfl

/-- **Linear self-correction, in the general abelian-group form.**

If `f` disagrees with the homomorphism `L` on at most an `ε`-fraction of the domain, then for every
point `x` the self-corrected read `f (r + x) - f r` equals `L x` for at least a `1 - 2ε` fraction of
the offsets `r`.

The conclusion holds at every `x`, with no hypothesis relating `x` to the disagreement set, so `L`
can be read locally from a corrupted table. -/
theorem selfCorrectProb_ge_one_sub_two_mul {V A : Type*} [Fintype V] [AddCommGroup V]
    [AddCommGroup A] (f : V → A) (L : V →+ A) {ε : ℝ}
    (hL : Probability.eventProb (fun r : V => f r ≠ L r) ≤ ε) (x : V) :
    1 - 2 * ε ≤ Probability.eventProb (fun r : V => f (r + x) - f r = L x) := by
  classical
  have : Nonempty V := ⟨0⟩
  set bad : V → Prop := fun r => f (r + x) ≠ L (r + x) ∨ f r ≠ L r with hbaddef
  have hshift := eventProb_ne_add_right f (fun v => L v) x
  have hbadle : Probability.eventProb bad ≤ 2 * ε := by
    have hor := Probability.eventProb_or_le (fun r : V => f (r + x) ≠ L (r + x))
      (fun r : V => f r ≠ L r)
    have hstep : Probability.eventProb (fun r : V => f (r + x) ≠ L (r + x))
        + Probability.eventProb (fun r : V => f r ≠ L r) ≤ 2 * ε := by
      rw [hshift]
      linarith
    exact le_trans hor hstep
  have hgood : ∀ r : V, ¬ bad r → f (r + x) - f r = L x := by
    intro r hr
    have h1 : f (r + x) = L (r + x) := by
      by_contra h
      exact hr (Or.inl h)
    have h2 : f r = L r := by
      by_contra h
      exact hr (Or.inr h)
    rw [h1, h2, map_add]
    abel
  calc (1 : ℝ) - 2 * ε ≤ 1 - Probability.eventProb bad := by linarith
    _ = Probability.eventProb (fun r : V => ¬ bad r) := (Probability.eventProb_not_eq_one_sub bad).symm
    _ ≤ Probability.eventProb (fun r : V => f (r + x) - f r = L x) := Probability.eventProb_mono hgood

/-! ## The `GF(2)` reading: the self-corrected value is a sum of two entries -/

/-- **GF(2) linear self-correction, as the verifier checks it.**

Over `ZMod 2` subtraction is addition, so the self-corrected read is the *sum* of the two table
entries `f (r + x)` and `f r`, i.e. exactly two queries and one `XOR`. -/
theorem selfCorrectProb_zmod2_ge_one_sub_two_mul {V : Type*} [Fintype V] [AddCommGroup V]
    (f : V → ZMod 2) (L : V →+ ZMod 2) {ε : ℝ}
    (hL : Probability.eventProb (fun r : V => f r ≠ L r) ≤ ε) (x : V) :
    1 - 2 * ε ≤ Probability.eventProb (fun r : V => f (r + x) + f r = L x) := by
  classical
  have hrw : (fun r : V => f (r + x) - f r = L x) = (fun r : V => f (r + x) + f r = L x) := by
    funext r
    have : f (r + x) - f r = f (r + x) + f r := by
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    rw [this]
  have h := selfCorrectProb_ge_one_sub_two_mul f L hL x
  exact h.trans_eq (congrArg Probability.eventProb hrw)

/-! ## Self-correction from a linear-agreement bound -/

/-- **GF(2) linear self-correction from a linear-agreement lower bound.**

`PCP.DHK.HadLintest.linearAgreementProb f L` is the probability that `f` agrees with `L`; the
conclusion of the BLR theorem
(`PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2`) is a lower bound on
this quantity. This restatement turns such a lower bound into the guarantee for the self-corrected
read `f (r + x) + f r`. -/
theorem selfCorrectProb_zmod2_ge_of_linearAgreementProb {V : Type*} [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : V → ZMod 2) (L : V →ₗ[ZMod 2] ZMod 2) {ε : ℝ}
    (h : 1 - ε ≤ DHK.HadLintest.linearAgreementProb f L) (x : V) :
    1 - 2 * ε ≤ Probability.eventProb (fun r : V => f (r + x) + f r = L x) := by
  classical
  have : Nonempty V := ⟨0⟩
  have hne : Probability.eventProb (fun r : V => f r ≠ L r) ≤ ε := by
    have hcompl : Probability.eventProb (fun r : V => ¬ (f r = L r))
        = 1 - DHK.HadLintest.linearAgreementProb f L :=
      Probability.eventProb_not_eq_one_sub (fun r : V => f r = L r)
    have : Probability.eventProb (fun r : V => f r ≠ L r)
        = 1 - DHK.HadLintest.linearAgreementProb f L := hcompl
    rw [this]
    linarith
  exact selfCorrectProb_zmod2_ge_one_sub_two_mul f L.toAddMonoidHom hne x

end

end
end PCP.BGHSV05
