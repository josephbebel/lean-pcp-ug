import PCP.BGHSV05.Hadamard.TensorConsistency

/-!
# BLR linearity testing over an arbitrary finite index type

The soundness theorem for the Boolean Blum–Luby–Rubinfeld (BLR) linearity test,
`PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2`, is stated on
`PCP.DHK.HadLintest.HadAmbient (ZMod 2) m = Fin m → ZMod 2`, i.e. over the index type `Fin m`. The
tensor-consistency test of `Codes.Hadamard.Soundness`, by contrast, lives on
`Codes.Hadamard.QuadraticIndex ι = ι ⊕ (ι × ι)`, which is not of that shape. The Hadamard PCP of
proximity runs BLR on a table indexed by `QuadraticIndex ι`, so this file transports BLR along the
linear equivalence `(Fin (card ι) → GF(2)) ≃ₗ (ι → GF(2))` induced by a bijection
`ι ≃ Fin (card ι)`; the resulting statement
`PCP.BGHSV05.exists_linear_blrAcceptProb_le_agreementProb`
holds for every finite index type.

Combining it with `PCP.BGHSV05.selfCorrectProb_zmod2_ge_one_sub_two_mul` gives
`PCP.BGHSV05.exists_linear_selfCorrect_of_blrAcceptProb`: **a table that passes the BLR test with
probability `1 - ε` admits a linear `L` whose value at every point is recovered by the
self-corrected read `f (r + x) + f r` with probability at least `1 - 2ε`.** The other tests of the
Hadamard PCP of proximity read the table only through such self-corrected reads.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## The index-agnostic BLR acceptance probability -/

/-- The BLR linearity test's acceptance probability for a `GF(2)` table on `ι → GF(2)`:
the probability that `f x + f y = f (x + y)` for a uniform pair `(x, y)`. -/
def blrAcceptProb {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2) : ℝ :=
  Probability.eventProb (fun xy : (ι → ZMod 2) × (ι → ZMod 2) => f xy.1 + f xy.2 = f (xy.1 + xy.2))

/-- The agreement probability of a `GF(2)` table with a linear functional on `ι → GF(2)`. -/
def agreementProb {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ZMod 2)
    (L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) : ℝ :=
  Probability.eventProb (fun x : ι → ZMod 2 => f x = L x)

/-! ## Transporting BLR along a re-indexing -/

/-- **BLR over an arbitrary finite index type**: for every table `f` on `ι → GF(2)` there is a
linear functional `L` with `blrAcceptProb f ≤ agreementProb f L`.

This is `PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2` without the
restriction to `Fin m`. The proof re-indexes by `Fintype.equivFin ι`; both the BLR event and the
agreement event are transported by `Probability.eventProb_equiv` along the induced linear
equivalence. -/
theorem exists_linear_blrAcceptProb_le_agreementProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) :
    ∃ L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2, blrAcceptProb f ≤ agreementProb f L := by
  classical
  set n : ℕ := Fintype.card ι with hn
  set e : ι ≃ Fin n := Fintype.equivFin ι with he
  set Ψ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e with hΨ
  set f' : DHK.HadLintest.HadAmbient (ZMod 2) n → ZMod 2 := fun g => f (Ψ g) with hf'
  obtain ⟨L', hL'⟩ :=
    PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2 f'
  refine ⟨L'.comp (Ψ.symm : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)), ?_⟩
  have hblr : DHK.HadLintest.globalBLRAcceptProb f' = blrAcceptProb f := by
    unfold DHK.HadLintest.globalBLRAcceptProb blrAcceptProb
    refine Probability.eventProb_equiv (Ψ.toEquiv.prodCongr Ψ.toEquiv) _ _ ?_
    intro p
    have hadd : Ψ (p.1 + p.2) = Ψ p.1 + Ψ p.2 := map_add Ψ p.1 p.2
    show f' p.1 + f' p.2 = f' (p.1 + p.2) ↔ _
    rw [hf']
    simp only [hadd]
    exact Iff.rfl
  have hagree : DHK.HadLintest.linearAgreementProb f' L'
      = agreementProb f (L'.comp (Ψ.symm : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))) := by
    unfold DHK.HadLintest.linearAgreementProb agreementProb
    refine Probability.eventProb_equiv Ψ.toEquiv _ _ ?_
    intro g
    show f' g = L' g ↔ f (Ψ g) = L' (Ψ.symm (Ψ g))
    rw [hf', Ψ.symm_apply_apply]
  rw [← hblr, ← hagree]
  exact hL'

/-! ## Closeness to a linear functional and self-correction -/

/-- **A table that passes BLR is close to a linear functional.**

A BLR acceptance probability of at least `1 - ε` produces a linear `L` from which `f` differs on at
most an `ε` fraction of the domain. -/
theorem exists_linear_dist_le_of_blrAcceptProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) {ε : ℝ} (h : 1 - ε ≤ blrAcceptProb f) :
    ∃ L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      Probability.eventProb (fun x : ι → ZMod 2 => f x ≠ L x) ≤ ε := by
  classical
  have hne : Nonempty (ι → ZMod 2) := ⟨fun _ => 0⟩
  obtain ⟨L, hL⟩ := exists_linear_blrAcceptProb_le_agreementProb f
  refine ⟨L, ?_⟩
  have hcompl : Probability.eventProb (fun x : ι → ZMod 2 => f x ≠ L x) = 1 - agreementProb f L :=
    Probability.eventProb_not_eq_one_sub (fun x : ι → ZMod 2 => f x = L x)
  rw [hcompl]
  linarith [h.trans hL]

/-- **BLR plus self-correction: the local decoder for a `GF(2)` Hadamard table.**

If `f` passes the BLR test with probability at least `1 - ε`, then there is a linear functional `L`
such that `f` differs from `L` on at most an `ε` fraction of the domain and, for **every** point
`x`, the two-query self-corrected read `f (r + x) + f r` returns `L x` for at least a `1 - 2ε`
fraction of the offsets `r`.

The other tests of the Hadamard PCP of proximity (tensor consistency, the random linear combination
of the circuit's constraints, and the `⌈1/δ⌉` input-consistency checks) read the table through
this decoder, so their analyses for the *linear* word `L` apply to an arbitrary table. -/
theorem exists_linear_selfCorrect_of_blrAcceptProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ZMod 2) {ε : ℝ} (h : 1 - ε ≤ blrAcceptProb f) :
    ∃ L : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      Probability.eventProb (fun x : ι → ZMod 2 => f x ≠ L x) ≤ ε ∧
      ∀ x : ι → ZMod 2,
        1 - 2 * ε ≤ Probability.eventProb (fun r : ι → ZMod 2 => f (r + x) + f r = L x) := by
  obtain ⟨L, hL⟩ := exists_linear_dist_le_of_blrAcceptProb f h
  exact ⟨L, hL, fun x => selfCorrectProb_zmod2_ge_one_sub_two_mul f L.toAddMonoidHom hL x⟩

end

end
end PCP.BGHSV05
