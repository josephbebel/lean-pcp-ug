import PCP.MRTwoQuery.PowerReductionEmbedding
import PCP.MRTwoQuery.Section10.LDTBridge

/-!
# Power reduction on Reed–Muller function domains (§12, Lemma 8.4)

This file lifts the power-substitution embedding of polynomials in
`PCP.MRTwoQuery.PowerReductionEmbedding` (Section 12 of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error") to the `FunctionDomain` level used by the reader constructions of
Section 10 and Lemma 8.4. It builds, between the two Reed–Muller domains

  `𝒟₁ = reedMullerFunctionDomain F m₁ d₁ d₁'`   (small dim, large enc degree)
  `𝒟₂ = reedMullerFunctionDomain F (m₁·b₁) (m₁·b₁) d₂'`   (the power-reduced domain),

the decoding pullback `φdec : 𝒟₂.Decoded → 𝒟₁.Decoded` (`g ↦ g ∘ φ`), the
encoding lift `φenc : 𝒟₁.Encoded → 𝒟₂.Encoded` (`Q ↦ Q_φ`, the multilinear
lift), and the §12 codeword round-trip

  `powerReduction_hφ : φdec (𝒟₂.encodedToDecoded (φenc g)) = 𝒟₁.encodedToDecoded g`

(Prop 12.1, `Q ≡ Q_φ ∘ φ`). This is the hypothesis `hφ` of
`LeftTargetReaderLDRC.substSigmaA` for this embedding, so power reduction applies to readers
whose `A`-side alphabet is `𝒟₁` (`substSigmaA_reedMuller`, `substSigmaA_reedMuller_point`).

The numeric side conditions are the §12 parameter facts:
`d₁ < 2^b₁` (`b₁ = ⌈log(d₁+1)⌉` bits suffice for exponents up to `d₁`) and
`d₂' · 2^{b₁-1} ≤ d₁'` (the decoding-degree gap `d₂' = ⌊d₁'/d₁⌋`).
-/

namespace PCP.MRTwoQuery
section
namespace PowerReduction

open MvPolynomial PCP.MRTwoQuery
open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The point-level embedding `φ : Fᵐ¹ → Fᵐ²` -/

/-- The §12 point embedding `φ(x)_{v} = x_{(idx v).1} ^ (2^{(idx v).2})`, where
`idx = finProdFinEquiv.symm : Fin (m₁·b₁) ≃ Fin m₁ × Fin b₁`. -/
noncomputable def φPoint (m₁ b₁ : ℕ) (x : Fin m₁ → F) : Fin (m₁ * b₁) → F :=
  fun v => x (finProdFinEquiv.symm v).1 ^ (2 ^ ((finProdFinEquiv.symm v).2 : ℕ))

omit [Fintype F] [DecidableEq F] in
/-- Substituting `g` then evaluating at `x` equals evaluating `P` at the point
`i ↦ eval x (g i)` (the function-level composition identity for `aeval`). -/
theorem eval_aeval_comp {a b : ℕ}
    (g : Fin a → MvPolynomial (Fin b) F) (P : MvPolynomial (Fin a) F) (x : Fin b → F) :
    MvPolynomial.eval x (MvPolynomial.aeval g P)
      = MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

omit [Fintype F] [DecidableEq F] in
/-- Evaluating `P` at the embedded point `φ x` equals evaluating the substituted
polynomial `aeval (ψ ∘ idx) P` at `x` (the §12 identity `P ∘ φ = aeval ψ P`). -/
theorem eval_φPoint (m₁ b₁ : ℕ) (P : MvPolynomial (Fin (m₁ * b₁)) F) (x : Fin m₁ → F) :
    MvPolynomial.eval (φPoint m₁ b₁ x) P
      = MvPolynomial.eval x
          (MvPolynomial.aeval (powerSubst (F := F) m₁ b₁ ∘ finProdFinEquiv.symm) P) := by
  rw [eval_aeval_comp]
  apply congrArg (fun f => MvPolynomial.eval f P)
  funext v
  simp only [Function.comp_apply, powerSubst_apply, map_pow, MvPolynomial.eval_X, φPoint]

omit [Fintype F] [DecidableEq F] in
/-- Renaming the product-variable lift to `Fin m₂` and substituting `ψ ∘ idx`
collapses to substituting `ψ` directly: `aeval (ψ ∘ idx) (rename finProdFinEquiv R)
= aeval ψ R`. -/
theorem aeval_rename_finProd (m₁ b₁ : ℕ) (R : MvPolynomial (Fin m₁ × Fin b₁) F) :
    MvPolynomial.aeval (powerSubst (F := F) m₁ b₁ ∘ finProdFinEquiv.symm)
        (MvPolynomial.rename finProdFinEquiv R)
      = MvPolynomial.aeval (powerSubst (F := F) m₁ b₁) R := by
  rw [MvPolynomial.aeval_rename]; congr 1; ext v; simp [Function.comp]

/-! ## The §12 decoding pullback `φdec` -/

/-- The pullback of a `𝒟₂`-decoded message `g` along the embedding `φ`, as a
`𝒟₁`-decoded message: `φdec g = g ∘ φ`.  Well-defined because if `g` is the
evaluation table of a degree-`≤ d₂'` polynomial `Q̃`, then `g ∘ φ` is the
evaluation table of `aeval (ψ ∘ idx) Q̃` of degree `≤ d₂' · 2^{b₁-1} ≤ d₁'`. -/
noncomputable def powerReductionφdec
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁')
    (g : (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂).Decoded) :
    (reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁).Decoded :=
  ⟨fun x : Fin m₁ → F => g.1 (φPoint m₁ b₁ x), by
    classical
    obtain ⟨Q, hQ, hgQ⟩ := g.2
    refine ⟨MvPolynomial.aeval (powerSubst (F := F) m₁ b₁ ∘ finProdFinEquiv.symm) Q, ?_, ?_⟩
    · refine (aeval_powerSubst_totalDegree_le Q ?_).trans hdeg
      exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hQ
    · funext x
      have hgx : g.1 = fun y : Fin (m₁ * b₁) → F => MvPolynomial.eval y Q := hgQ
      rw [hgx]
      exact eval_φPoint m₁ b₁ Q x⟩

/-! ## The §12 encoding lift `φenc` -/

/-- The multilinear lift of a `𝒟₁`-encoded message `g` to a `𝒟₂`-encoded message:
`φenc g = Q_φ`, where `Q` is the (chosen) degree-`≤ d₁` witness polynomial of `g`,
and `Q_φ = rename finProdFinEquiv (mlift b₁ Q)` is multilinear of degree
`≤ m₁·b₁`. -/
noncomputable def powerReductionφenc
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (g : (reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁).Encoded) :
    (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂).Encoded :=
  ⟨fun y : Fin (m₁ * b₁) → F =>
      MvPolynomial.eval y (MvPolynomial.rename finProdFinEquiv (mlift b₁ g.2.choose)),
    ⟨MvPolynomial.rename finProdFinEquiv (mlift b₁ g.2.choose),
      (MvPolynomial.totalDegree_rename_le _ _).trans (mlift_totalDegree_le _), rfl⟩⟩

/-! ## The §12 codeword round-trip `hφ` (Prop 12.1) -/

/-- **§12 codeword round-trip (Prop 12.1, `Q ≡ Q_φ ∘ φ`).**  For every encoded
`𝒟₁`-message `g`, the decoding pullback of its multilinear lift recovers `g`:
`φdec (encodedToDecoded (φenc g)) = encodedToDecoded g`, assuming `d₁ < 2^b₁` (besides the
degree conditions that make `φdec` well defined). This is the hypothesis `hφ` of
`LeftTargetReaderLDRC.substSigmaA`. -/
theorem powerReduction_hφ
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁') (hbit : d₁ < 2 ^ b₁)
    (g : (reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁).Encoded) :
    powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        ((reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂).encodedToDecoded
          (powerReductionφenc m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ g))
      = (reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁).encodedToDecoded g := by
  classical
  apply Subtype.ext
  funext x
  show MvPolynomial.eval (φPoint m₁ b₁ x)
      (MvPolynomial.rename finProdFinEquiv (mlift b₁ g.2.choose)) = g.1 x
  rw [eval_φPoint m₁ b₁ _ x, aeval_rename_finProd]
  -- The witness `Q` of `g` has degree `≤ d₁ < 2^b₁`, so its multilinear lift is exact.
  obtain ⟨hQdeg, hgQ⟩ := g.2.choose_spec
  rw [aeval_powerSubst_mlift _ (lt_of_le_of_lt hQdeg hbit)]
  exact (congrFun hgQ x).symm

/-! ## The §12 manipulation on a Reed-Muller left-target reader (Lemma 12.2 / 8.4.1) -/

/-- **Power reduction on a Reed–Muller left reader (Lemma 12.2 / Lemma 8.4(1)).**

Given a left-target reader `C` whose `A`-side alphabet is (by `hSigma`) the Reed–Muller domain
`𝒟₁` in dimension `m₁` with encoding degree `d₁`, this is a left-target reader for the same
tuples whose `A`-side alphabet is the multilinear domain
`𝒟₂ = reedMullerFunctionDomain F (m₁·b₁) (m₁·b₁) d₂'`, with the same graph, size, degrees and
quality.

It is `substSigmaA` applied to the embedding `(φdec, φenc)` transported along `hSigma`, with the
codeword round-trip `powerReduction_hφ`. The numeric inputs `d₁ < 2^b₁`,
`d₂'·2^{b₁-1} ≤ d₁'` and `m₁·b₁ ≤ d₂'` are the §12 parameter facts. -/
noncomputable def substSigmaA_reedMuller
    {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}
    (C : LeftTargetReaderLDRC D Target k N tuple)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁') (hbit : d₁ < 2 ^ b₁)
    (hSigma : C.SigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁) :
    LeftTargetReaderLDRC D Target k N tuple :=
  LeftTargetReaderLDRC.substSigmaA C
    (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂)
    -- φdec : 𝒟₂.Decoded → C.SigmaA.Decoded
    (fun σ => (FunctionDomain.decodedEquivOfEq hSigma).symm
      (powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ))
    -- φenc : C.SigmaA.Encoded → 𝒟₂.Encoded
    (fun g => powerReductionφenc m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂
      (FunctionDomain.encodedEquivOfEq hSigma g))
    -- hφ : the codeword round-trip, transported along `hSigma`.
    (by
      intro g
      rw [Equiv.symm_apply_eq]
      have hround := powerReduction_hφ m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg hbit
        (FunctionDomain.encodedEquivOfEq hSigma g)
      rw [hround]
      exact FunctionDomain.encodedEquivOfEq_decoded hSigma g)

/-- **Power reduction on a Reed–Muller left reader with point evaluation (Lemma 8.4(2)).**

The analogue of `substSigmaA_reedMuller` for a left-point reader: the same embedding
`(φdec, φenc)` and codeword round-trip `powerReduction_hφ`, applied via
`LeftPointReaderLDRC.substSigmaA`. The point-evaluation data are unchanged, since `evalPoint`
does not involve `Σ_A`. -/
noncomputable def substSigmaA_reedMuller_point
    {D Target : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}
    (C : LeftPointReaderLDRC D Target k N tuple)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁') (hbit : d₁ < 2 ^ b₁)
    (hSigma : C.SigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁) :
    LeftPointReaderLDRC D Target k N tuple :=
  LeftPointReaderLDRC.substSigmaA C
    (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂)
    (fun σ => (FunctionDomain.decodedEquivOfEq hSigma).symm
      (powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ))
    (fun g => powerReductionφenc m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂
      (FunctionDomain.encodedEquivOfEq hSigma g))
    (by
      intro g
      rw [Equiv.symm_apply_eq]
      have hround := powerReduction_hφ m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg hbit
        (FunctionDomain.encodedEquivOfEq hSigma g)
      rw [hround]
      exact FunctionDomain.encodedEquivOfEq_decoded hSigma g)

end PowerReduction
end
end PCP.MRTwoQuery
