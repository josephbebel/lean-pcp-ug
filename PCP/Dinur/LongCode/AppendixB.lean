import PCP.Dinur.LongCode.FoldingVanishing
import PCP.Dinur.LongCode.CauchySchwarz

/-!
# The concrete Appendix-B Long-Code Test and its soundness

This file instantiates the abstract `LongCodeTest` with Dinur's **concrete** Appendix-B
test (the `τ`-biased correlated-noise dictatorship test) and proves
Prop B.1 (completeness), Prop B.3 (the analytic arithmetization), and Prop B.2
(soundness, giving `LongCodeTestStrongSoundness`).

## Sign / Bool conventions

`signOf : false ↦ +1, true ↦ −1` (so `Bool` value `true` = `−1` = "true/satisfying").

* A word value `A f : Bool`; "`A(f) = 1`" means `signOf (A f) = 1`, i.e. `A f = false`.
* The test **accepts unless `A(f)=A(g)=A(h)=1`**, i.e. rejects iff all
  three queried values are `false`.  Hence the accept predicate is `a || b || c`.
* `±1` multiplication of cube points is `xor` of `Bool`s: `signOf (xor a b) =
  signOf a · signOf b`.  So `h = g·μ` is `fun y => xor (g y) (μ y)`.

## The `τ`-biased noise as a uniform coin

`τ = 1/100`.  Per coordinate `y`, `μ(y)` is:
* `−1` (Bool `true`) deterministically if `f(y) = 1` (Bool `false`);
* if `f(y) = −1` (Bool `true`): `+1` w.p. `1−τ`, `−1` w.p. `τ`.

We realize the `τ`-biased coin as a **uniform** draw `ω y ∈ Fin 100`, with the `−1`
outcome iff `ω y = 0` (probability `1/100 = τ`).  This makes `rejectProb` — a *uniform*
average over the coin space `(f, g, ω)` — reproduce exactly Dinur's `τ`-weighted
probabilities.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open Boolean.CubeFourier

/-- `1/τ`. -/
def tauDen : ℕ := 100

/-- `τ = 1/100` as a real. -/
noncomputable def tau : ℝ := 1 / (tauDen : ℝ)

theorem tau_pos : 0 < tau := by unfold tau tauDen; norm_num

theorem tau_lt_half : tau < 1 / 2 := by unfold tau tauDen; norm_num

theorem tau_lt_one : tau < 1 := by unfold tau tauDen; norm_num

/-- The per-coordinate `τ`-coin source: a uniform draw from `Fin 100` per point `y`. -/
abbrev NoiseCoin (s : ℕ) := (Fin s → Bool) → Fin tauDen

/-- The noise function `μ` correlated with `f`.  `μ y = true`
(`= −1`) iff either `f y = false` (`f(y)=1`) — always — or (`f y = true` and the coin
`ω y = 0`, the probability-`τ` event). -/
def mu {s : ℕ} (f : LongCodeInput s) (ω : NoiseCoin s) : LongCodeInput s :=
  fun y => if f y = true then decide ((ω y).val = 0) else true

/-- Pointwise `±1`-product of two cube points, realized as `xor` of `Bool`s
(`signOf (xor a b) = signOf a · signOf b`). -/
def cubeMul {s : ℕ} (g μ : LongCodeInput s) : LongCodeInput s :=
  fun y => xor (g y) (μ y)

/-- `h = g·μ`. -/
def hWord {s : ℕ} (f g : LongCodeInput s) (ω : NoiseCoin s) : LongCodeInput s :=
  cubeMul g (mu f ω)

/-- The coin space of the concrete test: `(f, g, ω)`, all uniform. -/
abbrev BCoin (s : ℕ) := LongCodeInput s × LongCodeInput s × NoiseCoin s

/-- The three queried locations `[f, g, h]`. -/
def bLoc {s : ℕ} (r : BCoin s) : Fin 3 → LongCodeInput s :=
  fun j => if j = 0 then r.1 else if j = 1 then r.2.1 else hWord r.1 r.2.1 r.2.2

/-- The accept predicate: accept unless `A(f)=A(g)=A(h)=1`; in `Bool`
(`true = −1`) reject iff all three are `false`, so accept `= a || b || c`. -/
def bPred {s : ℕ} : BCoin s → Bool → Bool → Bool → Bool :=
  fun _ a b c => a || b || c

/-- **The concrete Appendix-B Long-Code Test**. -/
def ConcreteAppendixBTest (s : ℕ) : LongCodeTest s where
  R := BCoin s
  loc := bLoc
  pred := bPred

@[simp] theorem ConcreteAppendixBTest_R (s : ℕ) :
    (ConcreteAppendixBTest s).R = BCoin s := rfl

@[simp] theorem ConcreteAppendixBTest_loc (s : ℕ) (r : BCoin s) :
    (ConcreteAppendixBTest s).loc r = bLoc r := rfl

@[simp] theorem ConcreteAppendixBTest_pred (s : ℕ) (r : BCoin s) (a b c : Bool) :
    (ConcreteAppendixBTest s).pred r a b c = bPred r a b c := rfl

/-! ### Proposition B.1 — Perfect completeness -/

/-- On a satisfying dictator, the concrete test accepts on *every* coin outcome.
As in the paper's proof: if `A(f)=f(a)=−1` (Bool `true`) the test accepts directly; if
`A(f)=f(a)=1` (Bool `false`) then `A(h)=h(a)=−g(a)=−A(g)`, and since `g(a)=−1` would
give `A(g)=−1` accepting, the case `g(a)=1` forces `h(a)=−1` accepting.  We just
compute it: with `f a = false`, `μ(a) = true`, so `h a = xor (g a) true = ¬ g a`, hence
`g a` and `h a` cannot both be `false`. -/
theorem ConcreteAppendixBTest_acceptsOn_Acode {s : ℕ} (a : Fin s → Bool)
    (r : BCoin s) :
    (ConcreteAppendixBTest s).acceptsOn (Acode a) r = true := by
  unfold LongCodeTest.acceptsOn
  simp only [ConcreteAppendixBTest_loc, ConcreteAppendixBTest_pred, bPred, bLoc]
  simp only [Acode_apply]
  -- locations: f a, g a, (hWord f g ω) a
  -- accept = (f a) || (g a) || (h a)
  rcases hf : r.1 a with _ | _
  · -- f a = false ⟹ mu f ω a = true ⟹ h a = xor (g a) true = ¬ g a
    rcases hg : r.2.1 a with _ | _
    · -- g a = false ⟹ h a = true
      have : hWord r.1 r.2.1 r.2.2 a = true := by
        simp [hWord, cubeMul, mu, hf, hg]
      simp [this]
    · simp [hg]
  · simp [hf]

/-- **Proposition B.1 (Completeness)**: a satisfying dictator has
rejection probability `0`; the concrete test is complete. -/
theorem ConcreteAppendixBTest_complete {s : ℕ} :
    LongCodeTestComplete (ConcreteAppendixBTest s) := by
  intro ψ a _
  unfold LongCodeTest.rejectProb LongCodeTest.rejectCount
  have hempty : (Finset.univ.filter
      (fun r => (ConcreteAppendixBTest s).acceptsOn (Acode a) r = false)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro r _
    rw [show (ConcreteAppendixBTest s).acceptsOn (Acode a) r = true from
      ConcreteAppendixBTest_acceptsOn_Acode a r]
    simp
  rw [hempty, Finset.card_empty]
  simp

/-! ### Singleton coefficients and distance: `Â_{a} = 1 − 2·wordDist A (Acode a)` -/

/-- `χ_{a}(f) = signOf (f a)`. -/
theorem chiB_singleton {s : ℕ} (a : Fin s → Bool) (f : LongCodeInput s) :
    chiB ({a} : Finset (Fin s → Bool)) f = signOf (f a) := by
  rw [chiB_apply, Finset.prod_singleton]

/-- The per-point summand `signOf (A f) · signOf (Acode a f)` equals `1` when `A` and the
dictator agree at `f`, and `−1` otherwise. -/
theorem signOf_mul_signOf_eq {s : ℕ} (A : LongCodeWord s) (a : Fin s → Bool)
    (f : LongCodeInput s) :
    signOf (A f) * signOf (Acode a f)
      = if A f ≠ Acode a f then (-1 : ℝ) else 1 := by
  rcases hAf : A f with _ | _ <;> rcases hac : Acode a f with _ | _ <;>
    simp [signOf]

/-- The singleton Fourier coefficient measures distance to a dictator:
`Â_{a} = 𝔼_f[A(f)χ_{a}(f)] = 1 − 2·rdist(A, A_a)`, and `rdist = wordDist` here. -/
theorem Acoeff_singleton_eq {s : ℕ} (A : LongCodeWord s) (a : Fin s → Bool) :
    Acoeff A ({a} : Finset (Fin s → Bool)) = 1 - 2 * wordDist A (Acode a) := by
  classical
  unfold Acoeff fourierCoeff expect wordDist
  -- numerator: ∑_f signOf(A f)·χ_{a}(f) = (#agree) - (#disagree)
  have hterm : ∀ f : LongCodeInput s,
      signA A f * chiB ({a} : Finset (Fin s → Bool)) f
        = if A f ≠ Acode a f then (-1 : ℝ) else 1 := by
    intro f
    rw [signA_apply, chiB_singleton]
    have : signOf (f a) = signOf (Acode a f) := by rw [Acode_apply]
    rw [this, signOf_mul_signOf_eq]
  rw [Finset.sum_congr rfl (fun f _ => hterm f)]
  -- ∑ (if disagree then -1 else 1) = card - 2·(#disagree)
  set D : Finset (LongCodeInput s) :=
    Finset.univ.filter (fun f => A f ≠ Acode a f) with hD
  have hsplit : (∑ f : LongCodeInput s, if A f ≠ Acode a f then (-1 : ℝ) else 1)
      = (Fintype.card (LongCodeInput s) : ℝ) - 2 * (D.card : ℝ) := by
    have hpt : ∀ f : LongCodeInput s,
        (if A f ≠ Acode a f then (-1 : ℝ) else 1)
          = 1 - 2 * (if A f ≠ Acode a f then (1 : ℝ) else 0) := by
      intro f; split <;> ring
    rw [Finset.sum_congr rfl (fun f _ => hpt f)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
    have hcount : (∑ f : LongCodeInput s, if A f ≠ Acode a f then (1 : ℝ) else 0)
        = (D.card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hcount, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsplit]
  have hpos : (0 : ℝ) < Fintype.card (LongCodeInput s) := by
    exact_mod_cast Fintype.card_pos
  rw [hD]
  field_simp

/-! ### Parseval normalization for a `±1` word: `∑_α Â_α² = 1` -/

/-- For the `±1`-valued word `signA A`, `(signA A f)² = 1` pointwise. -/
theorem signA_sq {s : ℕ} (A : LongCodeWord s) (f : LongCodeInput s) :
    (signA A f) ^ 2 = 1 := by
  rw [signA_apply, sq]
  exact signOf_sq (A f)

/-- **Parseval** for the long-code word: `∑_α Â_α² = 1`. -/
theorem sum_Acoeff_sq_eq_one {s : ℕ} (A : LongCodeWord s) :
    (∑ α : Finset (Fin s → Bool), (Acoeff A α) ^ 2) = 1 := by
  unfold Acoeff
  rw [parseval (signA A)]
  rw [show (fun f => (signA A f) ^ 2) = (fun _ : LongCodeInput s => (1 : ℝ)) from
    funext (fun f => signA_sq A f)]
  exact expect_const 1

/-! ### Theorem B.4 (Friedgut–Kalai–Naor [15]) — stated for the Appendix-B proof

Dinur cites this; it is the classical "Fourier mass on the
first two levels ⟹ close to a dictator or constant" theorem of Friedgut, Kalai and Naor
[15], not proved in the paper.  We state it as the `Prop` `FKN_FirstTwoLevels` here,
and prove it in `PCP.Dinur.LongCode.FKN` as `fkn_FirstTwoLevels`, so the
results of §7 do not take it as a hypothesis.

It is stated for the analyst's coefficients `Acoeff A = fourierCoeff (signA A)`, at the
long-code coordinate index `Fin s → Bool`. -/

/-- **Theorem B.4 (FKN [15])**, as the Appendix-B intermediate statement.
There is a global constant `C' > 0` (independent of `s`) such that any long-code word
`A` whose Fourier mass above level `1` is `< ρ` is `√(C'ρ)`-close (in coefficient mass)
to a constant or a single dictator. -/
def FKN_FirstTwoLevels : Prop :=
  ∃ C' : ℝ, 0 < C' ∧ ∀ {s : ℕ} (A : LongCodeWord s) (ρ : ℝ), 0 < ρ →
    (∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
        (Acoeff A α) ^ 2) < ρ →
    (Acoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
      ∃ i : Fin s → Bool, (Acoeff A {i}) ^ 2 ≥ 1 - C' * ρ

/-! ### Proposition B.3 — the arithmetization and `ρ ≤ Cε`

We follow the paper's proof of Proposition B.3.  The high-degree Fourier mass is
`ρ := ∑_{|α|>1} Â_α²`.  The acceptance probability arithmetizes
to `1 − ε = 7/8 − E_gh/8 − W/8` with

* `E_gh = 𝔼_{g,h}[A(g)A(h)] = ∑_α Â_α² (−τ)^{|α|}`, bounded by `τ`;
* `W = 𝔼_{f,g,h}[A(f)A(g)A(h)] = ∑_{γ⊆α} Â_γ Â_α² (−1+τ)^{|γ|}(−τ)^{|α∖γ|}`, bounded via
  the cubic Cauchy–Schwarz inequality `inner_cs_sq_le` of `PCP.Dinur.LongCode.CauchySchwarz`.

These give `1 − τ − 8ε ≤ |W| ≤ (1−τ)((1−ρ) + ρ√(1−τ))`, whence
`ρ ≤ 8ε/((1−τ)(1−√(1−τ))) = Cε`. -/

/-- The high-degree Fourier mass `ρ = ∑_{|α|>1} Â_α²`. -/
noncomputable def rho {s : ℕ} (A : LongCodeWord s) : ℝ :=
  ∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
    (Acoeff A α) ^ 2

theorem rho_nonneg {s : ℕ} (A : LongCodeWord s) : 0 ≤ rho A := by
  unfold rho; positivity

/-- The first-level / mean expectation `E_gh = 𝔼_{g,h}[A(g)A(h)]`, in Fourier form
`∑_α Â_α² (−τ)^{|α|}`. -/
noncomputable def E_gh {s : ℕ} (A : LongCodeWord s) : ℝ :=
  ∑ α : Finset (Fin s → Bool), (Acoeff A α) ^ 2 * (-tau) ^ α.card

/-- The cubic expectation `W = 𝔼_{f,g,h}[A(f)A(g)A(h)]`, in Fourier form
`∑_α (∑_{γ⊆α} Â_γ (−1+τ)^{|γ|}(−τ)^{|α∖γ|}) Â_α²`. -/
noncomputable def W {s : ℕ} (A : LongCodeWord s) : ℝ :=
  ∑ α : Finset (Fin s → Bool),
    (∑ γ ∈ α.powerset, Acoeff A γ * (-1 + tau) ^ γ.card * (-tau) ^ (α \ γ).card)
      * (Acoeff A α) ^ 2

/-! ### Noise-Fourier machinery for the arithmetization

We expand the uniform `rejectProb` over the `(f,g,ω)` coin space into Fourier
expectations.  The blocks are: (1) the reject-indicator identity, (2) coin-space
factorization, (3) the bijection `g ↦ cubeMul g μ₀`, (4) character multiplicativity over
`cubeMul`, (5) the per-coordinate noise expectations, and (6) the two Fourier identities
`Eyz = E_gh` and `Exyz = W`. -/

/-- The per-coordinate `±1` value of the noise `μ`, as a function of `(f i, ω i)`. -/
def muSign (b : Bool) (k : Fin tauDen) : ℝ :=
  signOf (if b = true then decide ((k).val = 0) else true)

theorem mu_apply_eq {s : ℕ} (f : LongCodeInput s) (ω : NoiseCoin s) (y : Fin s → Bool) :
    mu f ω y = (if f y = true then decide ((ω y).val = 0) else true) := rfl

theorem signOf_mu_eq {s : ℕ} (f : LongCodeInput s) (ω : NoiseCoin s) (y : Fin s → Bool) :
    signOf (mu f ω y) = muSign (f y) (ω y) := by
  rw [muSign, mu_apply_eq]

/-- Per-coordinate sum of `signOf (k = 0)` over `k ∈ Fin 100`: `98` (one `−1` at `k=0`,
ninety-nine `+1`s). -/
theorem sum_signOf_decide_eq :
    (∑ k : Fin tauDen, signOf (decide ((k).val = 0))) = (98 : ℝ) := by
  have hcong : (∑ k : Fin tauDen, signOf (decide ((k).val = 0)))
      = ∑ k : Fin tauDen, (if (k).val = 0 then (-1 : ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (k).val = 0 <;> simp [hk, signOf]
  rw [hcong, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen))]
  rw [show ((⟨0, by norm_num [tauDen]⟩ : Fin tauDen) : ℕ) = 0 from rfl]
  rw [ite_eq_left rfl]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [ite_eq_right]; intro hc; exact (Finset.mem_erase.mp hk).1 (Fin.ext hc))]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  norm_num [tauDen]

/-- The noise sign `muSign false k` is `−1`: when `f(i) = 1` the noise value is always `−1`. -/
theorem muSign_false (k : Fin tauDen) : muSign false k = -1 := by
  simp [muSign, signOf]

theorem muSign_true (k : Fin tauDen) : muSign true k = signOf (decide ((k).val = 0)) := by
  simp [muSign]

/-- The per-coordinate noise expectation `𝔼_{(b,k)}[signOf (mu)] = −τ`
(`E[μ(i)] = −τ` in `±1` form), as an unnormalized sum over `Bool × Fin 100` equal to `−2`. -/
theorem sum_muSign :
    (∑ p : Bool × Fin tauDen, muSign p.1 p.2) = (-2 : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : (∑ k : Fin tauDen, muSign false k) = (-100 : ℝ) := by
    rw [Finset.sum_congr rfl (fun k _ => muSign_false k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp [tauDen]
  have htrue : (∑ k : Fin tauDen, muSign true k) = (98 : ℝ) := by
    rw [Finset.sum_congr rfl (fun k _ => muSign_true k), sum_signOf_decide_eq]
  rw [hfalse, htrue]; norm_num

/-- The per-coordinate cross expectation `𝔼_{(b,k)}[signOf b · signOf (mu)] = −(1−τ)`
(`E[f(i)μ(i)] = −1+τ` in `±1` form), as an unnormalized sum over
`Bool × Fin 100` equal to `−198`. -/
theorem sum_signOf_mul_muSign :
    (∑ p : Bool × Fin tauDen, signOf p.1 * muSign p.1 p.2) = (-198 : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : (∑ k : Fin tauDen, signOf (false : Bool) * muSign false k) = (-100 : ℝ) := by
    have : ∀ k : Fin tauDen, signOf (false : Bool) * muSign false k = (-1 : ℝ) := by
      intro k; rw [muSign_false, signOf_false]; ring
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    simp [tauDen]
  have htrue : (∑ k : Fin tauDen, signOf (true : Bool) * muSign true k) = (-98 : ℝ) := by
    have hc : ∀ k : Fin tauDen, signOf (true : Bool) * muSign true k
          = signOf (true : Bool) * signOf (decide ((k).val = 0)) := by
      intro k; rw [muSign_true]
    rw [Finset.sum_congr rfl (fun k _ => hc k), ← Finset.mul_sum, sum_signOf_decide_eq,
      signOf_true]; norm_num
  rw [hfalse, htrue]; norm_num

/-- `signOf (xor a b) = signOf a · signOf b` (the `±1` group law of `xor`). -/
theorem signOf_xor (a b : Bool) : signOf (xor a b) = signOf a * signOf b := by
  cases a <;> cases b <;> simp [signOf]

/-- Character multiplicativity over `cubeMul`: `χ_β(g·μ) = χ_β(g)·χ_β(μ)`. -/
theorem chiB_cubeMul {s : ℕ} (β : Finset (Fin s → Bool)) (g μ : LongCodeInput s) :
    chiB β (cubeMul g μ) = chiB β g * chiB β μ := by
  classical
  rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [cubeMul, signOf_xor]

/-! ### The bijection `g ↦ cubeMul g μ₀` -/

/-- For a fixed `μ₀`, `g ↦ cubeMul g μ₀` is an involution (since `xor` is involutive). -/
theorem cubeMul_involutive {s : ℕ} (μ₀ : LongCodeInput s) :
    Function.Involutive (fun g : LongCodeInput s => cubeMul g μ₀) := by
  intro g
  funext y
  simp [cubeMul]

/-- Reindexing a sum over `g` by the bijection `g ↦ cubeMul g μ₀`. -/
theorem sum_cubeMul_reindex {s : ℕ} (μ₀ : LongCodeInput s) (F : LongCodeInput s → ℝ) :
    (∑ g : LongCodeInput s, F (cubeMul g μ₀)) = ∑ g : LongCodeInput s, F g := by
  apply Finset.sum_bijective (fun g => cubeMul g μ₀) (cubeMul_involutive μ₀).bijective
  · intro g; simp
  · intro g _; rfl

/-! ### Coin-space cardinalities and factorization -/

/-- The coin-space cardinality factorizes. -/
theorem card_BCoin (s : ℕ) :
    (Fintype.card (BCoin s) : ℝ)
      = (Fintype.card (LongCodeInput s) : ℝ) * (Fintype.card (LongCodeInput s) : ℝ)
        * (Fintype.card (NoiseCoin s) : ℝ) := by
  unfold BCoin
  rw [Fintype.card_prod, Fintype.card_prod]
  push_cast; ring

theorem card_LongCodeInput_pos (s : ℕ) : 0 < Fintype.card (LongCodeInput s) :=
  Fintype.card_pos

instance NoiseCoin_nonempty (s : ℕ) : Nonempty (NoiseCoin s) :=
  ⟨fun _ => ⟨0, by norm_num [tauDen]⟩⟩

theorem card_NoiseCoin_pos (s : ℕ) : 0 < Fintype.card (NoiseCoin s) :=
  Fintype.card_pos

/-! ### The reject-indicator identity -/

/-- The reject indicator, as a real, equals `(1+x)(1+y)(1+z)/8` in `±1` coordinates
(`x = signOf a`, etc.).  Reject iff all three Bools are `false`. -/
theorem reject_indicator (a b c : Bool) :
    (if (a || b || c) = false then (1 : ℝ) else 0)
      = (1 + signOf a) * (1 + signOf b) * (1 + signOf c) / 8 := by
  cases a <;> cases b <;> cases c <;> norm_num [signOf]

/-- The pointwise reject indicator of the concrete test on coin `r`. -/
theorem acceptsOn_eq (s : ℕ) (A : LongCodeWord s) (r : BCoin s) :
    (ConcreteAppendixBTest s).acceptsOn A r
      = (A r.1 || A r.2.1 || A (hWord r.1 r.2.1 r.2.2)) := by
  unfold LongCodeTest.acceptsOn
  simp only [ConcreteAppendixBTest_loc, ConcreteAppendixBTest_pred, bPred, bLoc]
  simp

/-- The rejection count is the sum of the reject indicator over the coin space. -/
theorem rejectCount_eq_sum (s : ℕ) (A : LongCodeWord s) :
    ((ConcreteAppendixBTest s).rejectCount A : ℝ)
      = ∑ r : BCoin s,
          (1 + signOf (A r.1)) * (1 + signOf (A r.2.1))
            * (1 + signOf (A (hWord r.1 r.2.1 r.2.2))) / 8 := by
  classical
  unfold LongCodeTest.rejectCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr
  · rfl
  · intro r _
    rw [show (ConcreteAppendixBTest s).acceptsOn A r
        = (A r.1 || A r.2.1 || A (hWord r.1 r.2.1 r.2.2)) from acceptsOn_eq s A r]
    exact reject_indicator _ _ _

/-! ### Coin-space sum expansion `∑_r = ∑_f ∑_g ∑_ω` -/

/-- Expand a sum over `BCoin s` into the triple sum over `f, g, ω`. -/
theorem sum_BCoin {s : ℕ} (F : BCoin s → ℝ) :
    (∑ r : BCoin s, F r)
      = ∑ f : LongCodeInput s, ∑ g : LongCodeInput s, ∑ ω : NoiseCoin s, F (f, g, ω) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_prod_type]

/-! ### The eight coin-expectations of the arithmetization

We work with the unnormalized sums `S* := ∑_{f,g,ω} (...)` and divide by `card BCoin`
at the very end.  We abbreviate the `±1` values
`x = signOf (A f)`, `y = signOf (A g)`, `z = signOf (A (hWord f g ω))`. -/

/-- The denominator `card BCoin = N·N·M` (`N = card L`, `M = card NoiseCoin`) is nonzero. -/
theorem card_BCoin_ne (s : ℕ) : (Fintype.card (BCoin s) : ℝ) ≠ 0 := by
  rw [card_BCoin]
  have h1 := card_LongCodeInput_pos s
  have h2 := card_NoiseCoin_pos s
  positivity

/-- `∑_f signOf (A f) = N · Â_∅` (so it is `0` under folding). -/
theorem sum_signOf_eq_card_mul_empty {s : ℕ} (A : LongCodeWord s) :
    (∑ f : LongCodeInput s, signOf (A f))
      = (Fintype.card (LongCodeInput s) : ℝ) * Acoeff A ∅ := by
  unfold Acoeff fourierCoeff expect
  have : (fun f => signA A f * chiB (∅ : Finset (Fin s → Bool)) f) = fun f => signOf (A f) := by
    funext f; rw [chiB_empty, mul_one, signA_apply]
  rw [this]
  have hne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by
    have := card_LongCodeInput_pos s; positivity
  field_simp

/-- **Product factorization**: a separable summand `P f · Q g · R ω` factorizes. -/
theorem sum_BCoin_factor {s : ℕ} (P Q : LongCodeInput s → ℝ) (R : NoiseCoin s → ℝ) :
    (∑ r : BCoin s, P r.1 * Q r.2.1 * R r.2.2)
      = (∑ f : LongCodeInput s, P f) * (∑ g : LongCodeInput s, Q g)
        * (∑ ω : NoiseCoin s, R ω) := by
  rw [sum_BCoin (fun r => P r.1 * Q r.2.1 * R r.2.2)]
  simp only []
  rw [show (∑ f : LongCodeInput s, P f) * (∑ g : LongCodeInput s, Q g) * (∑ ω : NoiseCoin s, R ω)
        = ∑ f : LongCodeInput s, P f * ((∑ g : LongCodeInput s, Q g) * (∑ ω : NoiseCoin s, R ω))
      from by rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _; ring]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem sum_const_L (s : ℕ) :
    (∑ _f : LongCodeInput s, (1 : ℝ)) = (Fintype.card (LongCodeInput s) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem sum_const_NoiseCoin (s : ℕ) :
    (∑ _ω : NoiseCoin s, (1 : ℝ)) = (Fintype.card (NoiseCoin s) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! #### The eight expectations.  We abbreviate `N = card L`, `M = card NoiseCoin`. -/

/-- `S1 = ∑_r 1 = card BCoin`. -/
theorem sum_one_eq {s : ℕ} :
    (∑ _r : BCoin s, (1 : ℝ)) = (Fintype.card (BCoin s) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- `Sx = ∑_r x = Â_∅ · card BCoin`. -/
theorem sum_x_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A r.1)) = Acoeff A ∅ * (Fintype.card (BCoin s) : ℝ) := by
  have h := sum_BCoin_factor (s := s) (fun f => signOf (A f)) (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_const_L, sum_const_NoiseCoin, sum_signOf_eq_card_mul_empty, card_BCoin]; ring

/-- `Sy = ∑_r y = Â_∅ · card BCoin`. -/
theorem sum_y_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A r.2.1)) = Acoeff A ∅ * (Fintype.card (BCoin s) : ℝ) := by
  have h := sum_BCoin_factor (s := s) (fun _ => 1) (fun g => signOf (A g)) (fun _ => 1)
  simp only [one_mul, mul_one] at h
  rw [h, sum_const_L, sum_const_NoiseCoin, sum_signOf_eq_card_mul_empty, card_BCoin]; ring

/-- `Sxy = ∑_r x·y = Â_∅² · card BCoin`. -/
theorem sum_xy_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A r.1) * signOf (A r.2.1))
      = Acoeff A ∅ ^ 2 * (Fintype.card (BCoin s) : ℝ) := by
  have h := sum_BCoin_factor (s := s) (fun f => signOf (A f)) (fun g => signOf (A g)) (fun _ => 1)
  rw [show (∑ r : BCoin s, signOf (A r.1) * signOf (A r.2.1))
        = ∑ r : BCoin s, signOf (A r.1) * signOf (A r.2.1) * 1 from by
    apply Finset.sum_congr rfl; intro r _; ring]
  rw [h, sum_const_NoiseCoin, sum_signOf_eq_card_mul_empty, card_BCoin]; ring

/-- For fixed `f, ω`, summing `signOf (A (hWord f g ω))` over `g` equals summing
`signOf (A g)` over `g` (reindex by the bijection `g ↦ cubeMul g (mu f ω)`). -/
theorem sum_g_signOf_hWord {s : ℕ} (A : LongCodeWord s) (f : LongCodeInput s)
    (ω : NoiseCoin s) :
    (∑ g : LongCodeInput s, signOf (A (hWord f g ω)))
      = ∑ g : LongCodeInput s, signOf (A g) := by
  unfold hWord
  exact sum_cubeMul_reindex (mu f ω) (fun g => signOf (A g))

/-- `Sz = ∑_r z = Â_∅ · card BCoin`. -/
theorem sum_z_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A (hWord r.1 r.2.1 r.2.2)))
      = Acoeff A ∅ * (Fintype.card (BCoin s) : ℝ) := by
  rw [sum_BCoin (fun r => signOf (A (hWord r.1 r.2.1 r.2.2)))]
  -- ∑_f ∑_g ∑_ω signOf(A(hWord f g ω)) ; swap g and ω then reindex g
  have hstep : ∀ f : LongCodeInput s,
      (∑ g : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A (hWord f g ω)))
        = (∑ g : LongCodeInput s, signOf (A g)) * (Fintype.card (NoiseCoin s) : ℝ) := by
    intro f
    rw [Finset.sum_comm]
    rw [show (∑ ω : NoiseCoin s, ∑ g : LongCodeInput s, signOf (A (hWord f g ω)))
          = ∑ _ω : NoiseCoin s, (∑ g : LongCodeInput s, signOf (A g)) from by
      apply Finset.sum_congr rfl; intro ω _; exact sum_g_signOf_hWord A f ω]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun f _ => hstep f)]
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    sum_signOf_eq_card_mul_empty, card_BCoin]
  ring

/-- `Sxz = ∑_r x·z = Â_∅² · card BCoin`. -/
theorem sum_xz_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A r.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))
      = Acoeff A ∅ ^ 2 * (Fintype.card (BCoin s) : ℝ) := by
  rw [sum_BCoin (fun r => signOf (A r.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))]
  have hstep : ∀ f : LongCodeInput s,
      (∑ g : LongCodeInput s, ∑ ω : NoiseCoin s,
          signOf (A f) * signOf (A (hWord f g ω)))
        = signOf (A f) * ((∑ g : LongCodeInput s, signOf (A g))
            * (Fintype.card (NoiseCoin s) : ℝ)) := by
    intro f
    rw [Finset.sum_comm]
    rw [show (∑ ω : NoiseCoin s, ∑ g : LongCodeInput s, signOf (A f) * signOf (A (hWord f g ω)))
          = ∑ _ω : NoiseCoin s, signOf (A f) * (∑ g : LongCodeInput s, signOf (A g)) from by
      apply Finset.sum_congr rfl; intro ω _
      rw [← Finset.mul_sum, sum_g_signOf_hWord A f ω]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun f _ => hstep f)]
  rw [← Finset.sum_mul]
  rw [sum_signOf_eq_card_mul_empty, card_BCoin]; ring

/-! ### Per-coordinate factorization of products over the cube index `I = Fin s → Bool` -/

/-- **General coordinate factorization** over `p : I → J` (`I = Fin s → Bool` finite):
`∑_p ∏_{i∈α} h(p i) = ∏_i (∑_j (if i∈α then h j else 1))`.  Extends the `α`-product to the
full index set by inserting `1`s, then applies `Finset.prod_univ_sum`. -/
theorem sum_pi_prod_factor {s : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (α : Finset (Fin s → Bool)) (h : J → ℝ) :
    (∑ p : (Fin s → Bool) → J, ∏ i ∈ α, h (p i))
      = ∏ i : Fin s → Bool, (∑ j : J, (if i ∈ α then h j else 1)) := by
  classical
  rw [Finset.prod_univ_sum (fun _ : Fin s → Bool => (Finset.univ : Finset J))
        (fun i j => (if i ∈ α then h j else 1))]
  rw [show (Fintype.piFinset (fun _ : Fin s → Bool => (Finset.univ : Finset J)))
        = (Finset.univ : Finset ((Fin s → Bool) → J)) from by
    ext p; simp]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i; simp

/-- Reindex a sum over `(f, ω) : L × NoiseCoin` to a sum over `p : I → Bool × Fin tauDen`,
where `f i = (p i).1`, `ω i = (p i).2`. -/
theorem sum_fω_reindex {s : ℕ}
    (F : LongCodeInput s → NoiseCoin s → ℝ) :
    (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, F f ω)
      = ∑ p : (Fin s → Bool) → Bool × Fin tauDen,
          F (fun i => (p i).1) (fun i => (p i).2) := by
  classical
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin s → Bool) (fun _ => Bool) (fun _ => Fin tauDen)).symm
  intro p
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply]

/-- `Fintype.card (Bool × Fin tauDen) = 200`, and `∏_{i:I} 200 = N · M`. -/
theorem prod_card_eq {s : ℕ} :
    (∏ _i : Fin s → Bool, ((Fintype.card (Bool × Fin tauDen)) : ℝ))
      = (Fintype.card (LongCodeInput s) : ℝ) * (Fintype.card (NoiseCoin s) : ℝ) := by
  rw [Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  -- (2 * tauDen)^cardI = card L * card NoiseCoin
  show ((2 * tauDen : ℕ) : ℝ) ^ (Fintype.card (Fin s → Bool)) = _
  rw [show (Fintype.card (LongCodeInput s) : ℝ) = (2 : ℝ) ^ Fintype.card (Fin s → Bool) from by
        unfold LongCodeInput; rw [Fintype.card_fun, Fintype.card_bool]; push_cast; ring]
  rw [show (Fintype.card (NoiseCoin s) : ℝ) = (tauDen : ℝ) ^ Fintype.card (Fin s → Bool) from by
        unfold NoiseCoin; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring]
  push_cast; rw [mul_pow]

/-- **General coordinate factorization** with `i`-dependent factors:
`∑_{p:I→J} ∏_i h i (p i) = ∏_i (∑_j h i j)`. -/
theorem sum_pi_prod_factor' {s : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (h : (Fin s → Bool) → J → ℝ) :
    (∑ p : (Fin s → Bool) → J, ∏ i : Fin s → Bool, h i (p i))
      = ∏ i : Fin s → Bool, (∑ j : J, h i j) := by
  classical
  rw [Finset.prod_univ_sum (fun _ : Fin s → Bool => (Finset.univ : Finset J)) h]
  rw [show (Fintype.piFinset (fun _ : Fin s → Bool => (Finset.univ : Finset J)))
        = (Finset.univ : Finset ((Fin s → Bool) → J)) from by ext p; simp]

/-- **The first noise identity** (`E[μ(i)] = −τ`):
`∑_{f,ω} χ_α(μ) = (−τ)^{|α|} · N · M`. -/
theorem sum_fω_chiB_mu {s : ℕ} (α : Finset (Fin s → Bool)) :
    (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α (mu f ω))
      = (-tau) ^ α.card
        * ((Fintype.card (LongCodeInput s) : ℝ) * (Fintype.card (NoiseCoin s) : ℝ)) := by
  classical
  -- 1. chiB α (mu f ω) = ∏_{i∈α} muSign (f i) (ω i)
  have hterm : ∀ (f : LongCodeInput s) (ω : NoiseCoin s),
      chiB α (mu f ω) = ∏ i ∈ α, muSign (f i) (ω i) := by
    intro f ω
    rw [chiB_apply]
    apply Finset.prod_congr rfl
    intro i _
    rw [signOf_mu_eq]
  rw [show (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α (mu f ω))
        = ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, ∏ i ∈ α, muSign (f i) (ω i) from by
    apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro ω _
    exact hterm f ω]
  -- 2. reindex to p : I → Bool × Fin tauDen
  rw [sum_fω_reindex (fun f ω => ∏ i ∈ α, muSign (f i) (ω i))]
  -- 3. apply the factorization
  rw [show (∑ p : (Fin s → Bool) → Bool × Fin tauDen, ∏ i ∈ α, muSign ((p i).1) ((p i).2))
        = ∑ p : (Fin s → Bool) → Bool × Fin tauDen,
            ∏ i ∈ α, (fun q : Bool × Fin tauDen => muSign q.1 q.2) (p i) from rfl]
  rw [sum_pi_prod_factor α (fun q : Bool × Fin tauDen => muSign q.1 q.2)]
  -- 4. evaluate per-coordinate: i∈α ⟹ ∑ muSign = -2 ; i∉α ⟹ ∑ 1 = card J
  have hcoord : ∀ i : Fin s → Bool,
      (∑ q : Bool × Fin tauDen, (if i ∈ α then (fun q : Bool × Fin tauDen => muSign q.1 q.2) q else 1))
        = (if i ∈ α then (-tau) else 1) * ((Fintype.card (Bool × Fin tauDen)) : ℝ) := by
    intro i
    by_cases hi : i ∈ α
    · simp only [ite_eq_left hi]
      rw [show (∑ q : Bool × Fin tauDen, muSign q.1 q.2)
            = ∑ p : Bool × Fin tauDen, muSign p.1 p.2 from rfl, sum_muSign]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      unfold tau tauDen; push_cast; ring
    · simp only [ite_eq_right hi]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul]
  rw [Finset.prod_congr rfl (fun i _ => hcoord i)]
  rw [Finset.prod_mul_distrib, prod_card_eq]
  rw [show (∏ i : Fin s → Bool, (if i ∈ α then (-tau) else 1)) = (-tau) ^ α.card from by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]]

/-- `∑_g χ_α(g)·χ_β(g) = N·[α=β]` (orthogonality, unnormalized). -/
theorem sum_g_chiB_mul {s : ℕ} (α β : Finset (Fin s → Bool)) :
    (∑ g : LongCodeInput s, chiB α g * chiB β g)
      = (if α = β then (1 : ℝ) else 0) * (Fintype.card (LongCodeInput s) : ℝ) := by
  have h := expect_chiB_mul_chiB α β
  unfold expect at h
  have hne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by
    have := card_LongCodeInput_pos s; positivity
  rw [div_eq_iff hne] at h
  exact h

/-- **Inner `g`-sum for `Eyz`** (fixed `f, ω`, write `μ = mu f ω`):
`∑_g (signA A g)·(signA A (cubeMul g μ)) = N · ∑_α Â_α² χ_α(μ)`. -/
theorem sum_g_yz {s : ℕ} (A : LongCodeWord s) (μ : LongCodeInput s) :
    (∑ g : LongCodeInput s, signOf (A g) * signOf (A (cubeMul g μ)))
      = (Fintype.card (LongCodeInput s) : ℝ)
        * ∑ α : Finset (Fin s → Bool), (Acoeff A α) ^ 2 * chiB α μ := by
  classical
  -- substitute Fourier inversion for both factors
  have hg : ∀ g : LongCodeInput s, signOf (A g) * signOf (A (cubeMul g μ))
      = (∑ α : Finset (Fin s → Bool), Acoeff A α * chiB α g)
        * (∑ β : Finset (Fin s → Bool), Acoeff A β * (chiB β g * chiB β μ)) := by
    intro g
    have h1 : signOf (A g) = ∑ α : Finset (Fin s → Bool), Acoeff A α * chiB α g := by
      rw [show signOf (A g) = signA A g from rfl, ← fourier_inversion (signA A) g]; rfl
    have h2 : signOf (A (cubeMul g μ))
        = ∑ β : Finset (Fin s → Bool), Acoeff A β * (chiB β g * chiB β μ) := by
      rw [show signOf (A (cubeMul g μ)) = signA A (cubeMul g μ) from rfl,
        ← fourier_inversion (signA A) (cubeMul g μ)]
      apply Finset.sum_congr rfl
      intro β _
      rw [chiB_cubeMul]; rfl
    rw [h1, h2]
  rw [Finset.sum_congr rfl (fun g _ => hg g)]
  -- expand product of sums, swap g innermost
  rw [show (∑ g : LongCodeInput s,
        (∑ α : Finset (Fin s → Bool), Acoeff A α * chiB α g)
          * (∑ β : Finset (Fin s → Bool), Acoeff A β * (chiB β g * chiB β μ)))
        = ∑ α : Finset (Fin s → Bool), ∑ β : Finset (Fin s → Bool),
            Acoeff A α * Acoeff A β * chiB β μ * (∑ g : LongCodeInput s, chiB α g * chiB β g) from by
    rw [show (∑ g : LongCodeInput s,
          (∑ α : Finset (Fin s → Bool), Acoeff A α * chiB α g)
            * (∑ β : Finset (Fin s → Bool), Acoeff A β * (chiB β g * chiB β μ)))
          = ∑ g : LongCodeInput s, ∑ α : Finset (Fin s → Bool), ∑ β : Finset (Fin s → Bool),
              (Acoeff A α * chiB α g) * (Acoeff A β * (chiB β g * chiB β μ)) from by
      apply Finset.sum_congr rfl; intro g _; rw [Finset.sum_mul_sum]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    ring]
  -- evaluate orthogonality and collapse the β-sum
  rw [show (∑ α : Finset (Fin s → Bool), ∑ β : Finset (Fin s → Bool),
        Acoeff A α * Acoeff A β * chiB β μ * (∑ g : LongCodeInput s, chiB α g * chiB β g))
        = ∑ α : Finset (Fin s → Bool), ∑ β : Finset (Fin s → Bool),
            Acoeff A α * Acoeff A β * chiB β μ
              * ((if α = β then (1:ℝ) else 0) * (Fintype.card (LongCodeInput s) : ℝ)) from by
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
    rw [sum_g_chiB_mul]]
  -- collapse β = α
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]; ring
  · intro β _ hβ; rw [ite_eq_right (by rw [eq_comm]; exact hβ)]; ring
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Bring the innermost (third) summation index to the front of a triple sum. -/
theorem triple_sum_rotate {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : A → B → C → ℝ) :
    (∑ a : A, ∑ b : B, ∑ c : C, G a b c) = ∑ c : C, ∑ a : A, ∑ b : B, G a b c := by
  rw [show (∑ a : A, ∑ b : B, ∑ c : C, G a b c)
        = ∑ a : A, ∑ c : C, ∑ b : B, G a b c from by
    apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]]
  rw [Finset.sum_comm]

/-- `Syz = ∑_r y·z = E_gh · card BCoin`. -/
theorem sum_yz_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, signOf (A r.2.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))
      = E_gh A * (Fintype.card (BCoin s) : ℝ) := by
  classical
  rw [sum_BCoin (fun r => signOf (A r.2.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))]
  -- for fixed f, swap g and ω, apply sum_g_yz
  have hstep : ∀ f : LongCodeInput s,
      (∑ g : LongCodeInput s, ∑ ω : NoiseCoin s,
          signOf (A g) * signOf (A (hWord f g ω)))
        = (Fintype.card (LongCodeInput s) : ℝ)
            * ∑ ω : NoiseCoin s, ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2 * chiB α (mu f ω) := by
    intro f
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← sum_g_yz A (mu f ω)]
    apply Finset.sum_congr rfl
    intro g _
    rw [hWord]
  rw [Finset.sum_congr rfl (fun f _ => hstep f)]
  -- ∑_f N · ∑_ω ∑_α Â_α² χ_α(μ) = N · ∑_α Â_α² ∑_{f,ω} χ_α(μ)
  rw [← Finset.mul_sum]
  rw [show (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
        ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2 * chiB α (mu f ω))
        = ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2
            * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α (mu f ω)) from by
    rw [triple_sum_rotate (fun f ω α => (Acoeff A α)^2 * chiB α (mu f ω))]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.mul_sum]]
  rw [show (∑ α : Finset (Fin s → Bool), (Acoeff A α)^2
        * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α (mu f ω)))
        = ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2
            * ((-tau)^α.card
              * ((Fintype.card (LongCodeInput s):ℝ) * (Fintype.card (NoiseCoin s):ℝ))) from by
    apply Finset.sum_congr rfl; intro α _; rw [sum_fω_chiB_mu]]
  -- factor out N²M = card BCoin
  unfold E_gh
  rw [card_BCoin, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  ring

/-- Per-coordinate sum `∑_{(b,k)} signOf b = 0` (the mean of `signOf` over `b ∈ Bool`,
times `tauDen`). -/
theorem sum_signOf_fst_zero :
    (∑ p : Bool × Fin tauDen, signOf p.1) = (0 : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signOf_false, signOf_true]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- The per-coordinate coefficient `coef α γ i` in the `Exyz` factorization. -/
noncomputable def coefAG {s : ℕ} (α γ : Finset (Fin s → Bool)) (i : Fin s → Bool) : ℝ :=
  if i ∈ α then (if i ∈ γ then (-1 + tau) else 0) else (if i ∈ γ then (-tau) else 1)

/-- The per-coordinate two-character sum equals `coefAG · cardJ`. -/
theorem coord_sum_AG {s : ℕ} (α γ : Finset (Fin s → Bool)) (i : Fin s → Bool) :
    (∑ q : Bool × Fin tauDen,
        (if i ∈ α then signOf q.1 else 1) * (if i ∈ γ then muSign q.1 q.2 else 1))
      = coefAG α γ i * ((Fintype.card (Bool × Fin tauDen)) : ℝ) := by
  unfold coefAG
  by_cases hα : i ∈ α <;> by_cases hγ : i ∈ γ <;>
    simp only [hα, hγ, ite_true, ite_false]
  · -- i∈α, i∈γ : ∑ signOf·muSign = -198 = (-1+tau)·200
    rw [show (∑ q : Bool × Fin tauDen, signOf q.1 * muSign q.1 q.2)
          = ∑ p : Bool × Fin tauDen, signOf p.1 * muSign p.1 p.2 from rfl,
      sum_signOf_mul_muSign]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; unfold tau tauDen
    push_cast; ring
  · -- i∈α, i∉γ : ∑ signOf·1 = 0
    rw [show (∑ q : Bool × Fin tauDen, signOf q.1 * 1)
          = ∑ p : Bool × Fin tauDen, signOf p.1 from by
      apply Finset.sum_congr rfl; intro p _; ring, sum_signOf_fst_zero]; ring
  · -- i∉α, i∈γ : ∑ 1·muSign = -2 = (-tau)·200
    rw [show (∑ q : Bool × Fin tauDen, (1:ℝ) * muSign q.1 q.2)
          = ∑ p : Bool × Fin tauDen, muSign p.1 p.2 from by
      apply Finset.sum_congr rfl; intro p _; ring, sum_muSign]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; unfold tau tauDen
    push_cast; ring
  · -- i∉α, i∉γ : ∑ 1·1 = cardJ
    rw [show (∑ _q : Bool × Fin tauDen, (1:ℝ) * 1) = ∑ _q : Bool × Fin tauDen, (1:ℝ) from by
      apply Finset.sum_congr rfl; intro p _; ring]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul]

/-- `∏_i coefAG α γ i = if α⊆γ then (-1+τ)^{|α|}(-τ)^{|γ∖α|} else 0`. -/
theorem prod_coefAG {s : ℕ} (α γ : Finset (Fin s → Bool)) :
    (∏ i : Fin s → Bool, coefAG α γ i)
      = if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0 := by
  classical
  by_cases hsub : α ⊆ γ
  · rw [ite_eq_left hsub]
    -- split univ into α, γ\α, and the rest (∉ γ)
    rw [show (Finset.univ : Finset (Fin s → Bool))
          = α ∪ (γ \ α) ∪ (Finset.univ \ γ) from by
      ext i; by_cases hiα : i ∈ α <;> by_cases hiγ : i ∈ γ <;>
        simp [hiα, hiγ]]
    rw [Finset.prod_union, Finset.prod_union]
    · -- evaluate each block
      have hαblock : (∏ i ∈ α, coefAG α γ i) = (-1 + tau) ^ α.card := by
        rw [show (∏ i ∈ α, coefAG α γ i) = ∏ _i ∈ α, (-1 + tau) from by
          apply Finset.prod_congr rfl; intro i hi
          unfold coefAG; rw [ite_eq_left hi, ite_eq_left (hsub hi)]]
        rw [Finset.prod_const]
      have hγαblock : (∏ i ∈ γ \ α, coefAG α γ i) = (-tau) ^ (γ \ α).card := by
        rw [show (∏ i ∈ γ \ α, coefAG α γ i) = ∏ _i ∈ γ \ α, (-tau) from by
          apply Finset.prod_congr rfl; intro i hi
          rw [Finset.mem_sdiff] at hi
          unfold coefAG; rw [ite_eq_right hi.2, ite_eq_left hi.1]]
        rw [Finset.prod_const]
      have hrest : (∏ i ∈ Finset.univ \ γ, coefAG α γ i) = 1 := by
        rw [show (∏ i ∈ Finset.univ \ γ, coefAG α γ i) = ∏ _i ∈ Finset.univ \ γ, (1:ℝ) from by
          apply Finset.prod_congr rfl; intro i hi
          rw [Finset.mem_sdiff] at hi
          unfold coefAG
          have hiα : i ∉ α := fun h => hi.2 (hsub h)
          rw [ite_eq_right hiα, ite_eq_right hi.2]]
        rw [Finset.prod_const, one_pow]
      rw [hαblock, hγαblock, hrest]; ring
    · -- disjointness α and γ\α
      rw [Finset.disjoint_left]
      intro i hi hi2
      rw [Finset.mem_sdiff] at hi2
      exact hi2.2 hi
    · -- disjointness α ∪ (γ\α) and univ\γ
      rw [Finset.disjoint_left]
      intro i hi hi2
      rw [Finset.mem_union, Finset.mem_sdiff] at hi
      rw [Finset.mem_sdiff] at hi2
      rcases hi with h | h
      · exact hi2.2 (hsub h)
      · exact hi2.2 h.1
  · rw [ite_eq_right hsub]
    -- some i ∈ α \ γ gives coefAG = 0
    rw [Finset.not_subset] at hsub
    obtain ⟨i, hiα, hiγ⟩ := hsub
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold coefAG; rw [ite_eq_left hiα, ite_eq_right hiγ]

/-- **The second noise identity**: `∑_{f,ω} χ_α(f)·χ_γ(μ)` factorizes
to `(∏_i coefAG α γ i)·N·M`, which is `(−1+τ)^{|α|}(−τ)^{|γ∖α|}·N·M` if `α⊆γ`, else `0`. -/
theorem sum_fω_chiB_f_mu {s : ℕ} (α γ : Finset (Fin s → Bool)) :
    (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α f * chiB γ (mu f ω))
      = (if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0)
        * ((Fintype.card (LongCodeInput s) : ℝ) * (Fintype.card (NoiseCoin s) : ℝ)) := by
  classical
  -- 1. χ_α(f)·χ_γ(μ) = ∏_i ((if i∈α then signOf(f i) else 1)*(if i∈γ then muSign(f i)(ω i) else 1))
  have hterm : ∀ (f : LongCodeInput s) (ω : NoiseCoin s),
      chiB α f * chiB γ (mu f ω)
        = ∏ i : Fin s → Bool,
            ((if i ∈ α then signOf (f i) else 1) * (if i ∈ γ then muSign (f i) (ω i) else 1)) := by
    intro f ω
    rw [chiB_apply, chiB_apply]
    rw [show (∏ i ∈ α, signOf (f i)) = ∏ i : Fin s → Bool, (if i ∈ α then signOf (f i) else 1) from by
      rw [← Finset.prod_filter]; apply Finset.prod_congr _ (fun _ _ => rfl); ext i; simp]
    rw [show (∏ i ∈ γ, signOf (mu f ω i)) = ∏ i : Fin s → Bool, (if i ∈ γ then muSign (f i) (ω i) else 1) from by
      rw [← Finset.prod_filter]
      apply Finset.prod_congr
      · ext i; simp
      · intro i _; exact signOf_mu_eq f ω i]
    rw [← Finset.prod_mul_distrib]
  rw [show (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α f * chiB γ (mu f ω))
        = ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
            ∏ i : Fin s → Bool,
              ((if i ∈ α then signOf (f i) else 1) * (if i ∈ γ then muSign (f i) (ω i) else 1)) from by
    apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro ω _
    exact hterm f ω]
  -- 2. reindex to p : I → Bool × Fin tauDen
  rw [sum_fω_reindex (fun f ω => ∏ i : Fin s → Bool,
        ((if i ∈ α then signOf (f i) else 1) * (if i ∈ γ then muSign (f i) (ω i) else 1)))]
  -- 3. factorize per coordinate
  rw [sum_pi_prod_factor' (fun i (q : Bool × Fin tauDen) =>
        (if i ∈ α then signOf q.1 else 1) * (if i ∈ γ then muSign q.1 q.2 else 1))]
  -- 4. each coordinate = coefAG · cardJ
  rw [Finset.prod_congr rfl (fun i _ => coord_sum_AG α γ i)]
  rw [Finset.prod_mul_distrib, prod_card_eq, prod_coefAG]

/-- The inner coefficient sum `inner_α = ∑_{γ⊆α} Â_γ (−1+τ)^{|γ|}(−τ)^{|α∖γ|}`. -/
noncomputable def Winner {s : ℕ} (A : LongCodeWord s) (α : Finset (Fin s → Bool)) : ℝ :=
  ∑ γ ∈ α.powerset, Acoeff A γ * (-1 + tau) ^ γ.card * (-tau) ^ (α \ γ).card

/-- `∑_{f,ω} signOf(A f)·χ_γ(μ) = (∑_{α⊆γ} Â_α (−1+τ)^{|α|}(−τ)^{|γ∖α|}) · N · M`
(`= Winner A γ · N · M`). -/
theorem sum_fω_signOf_f_mu {s : ℕ} (A : LongCodeWord s) (γ : Finset (Fin s → Bool)) :
    (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A f) * chiB γ (mu f ω))
      = Winner A γ
        * ((Fintype.card (LongCodeInput s) : ℝ) * (Fintype.card (NoiseCoin s) : ℝ)) := by
  classical
  -- expand signOf(A f) = ∑_α Â_α χ_α(f)
  have hf : ∀ (f : LongCodeInput s) (ω : NoiseCoin s),
      signOf (A f) * chiB γ (mu f ω)
        = ∑ α : Finset (Fin s → Bool), Acoeff A α * (chiB α f * chiB γ (mu f ω)) := by
    intro f ω
    rw [show signOf (A f) = ∑ α : Finset (Fin s → Bool), Acoeff A α * chiB α f from by
      rw [show signOf (A f) = signA A f from rfl, ← fourier_inversion (signA A) f]; rfl,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    ring
  rw [show (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A f) * chiB γ (mu f ω))
        = ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
            ∑ α : Finset (Fin s → Bool), Acoeff A α * (chiB α f * chiB γ (mu f ω)) from by
    apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro ω _; exact hf f ω]
  -- bring α-sum outermost
  rw [triple_sum_rotate (fun f ω α => Acoeff A α * (chiB α f * chiB γ (mu f ω)))]
  -- ∑_α Â_α · ∑_{f,ω} χ_α(f)χ_γ(μ)
  rw [show (∑ α : Finset (Fin s → Bool), ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
        Acoeff A α * (chiB α f * chiB γ (mu f ω)))
        = ∑ α : Finset (Fin s → Bool), Acoeff A α
            * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α f * chiB γ (mu f ω)) from by
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _
    rw [Finset.mul_sum]]
  rw [Finset.sum_congr rfl (fun α _ => by rw [sum_fω_chiB_f_mu] :
    ∀ α ∈ (Finset.univ : Finset (Finset (Fin s → Bool))),
      Acoeff A α * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, chiB α f * chiB γ (mu f ω))
        = Acoeff A α * ((if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0)
            * ((Fintype.card (LongCodeInput s):ℝ) * (Fintype.card (NoiseCoin s):ℝ))))]
  -- factor out N·M and recognize Winner A γ
  rw [show (∑ α : Finset (Fin s → Bool), Acoeff A α
        * ((if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0)
            * ((Fintype.card (LongCodeInput s):ℝ) * (Fintype.card (NoiseCoin s):ℝ))))
        = (∑ α : Finset (Fin s → Bool),
            Acoeff A α * (if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0))
          * ((Fintype.card (LongCodeInput s):ℝ) * (Fintype.card (NoiseCoin s):ℝ)) from by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro α _; ring]
  unfold Winner
  congr 1
  -- ∑_α Â_α·(if α⊆γ then ... else 0) = ∑_{α∈γ.powerset} Â_α (-1+τ)^|α|(-τ)^|γ\α|
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin s → Bool)))
        (fun α => α ⊆ γ)]
  rw [show (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ α ⊆ γ),
        Acoeff A α * (if α ⊆ γ then (-1 + tau) ^ α.card * (-tau) ^ (γ \ α).card else 0)) = 0 from by
    apply Finset.sum_eq_zero; intro α hα
    rw [Finset.mem_filter] at hα
    rw [ite_eq_right hα.2]; ring]
  rw [add_zero]
  -- the α⊆γ filter ↔ γ.powerset
  rw [show (Finset.univ.filter (fun α : Finset (Fin s → Bool) => α ⊆ γ)) = γ.powerset from by
    ext α; simp [Finset.mem_powerset]]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Finset.mem_powerset] at hα
  rw [ite_eq_left hα]; ring

/-- `Sxyz = ∑_r x·y·z = W · card BCoin`. -/
theorem sum_xyz_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s,
        signOf (A r.1) * signOf (A r.2.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))
      = W A * (Fintype.card (BCoin s) : ℝ) := by
  classical
  rw [sum_BCoin (fun r =>
    signOf (A r.1) * signOf (A r.2.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))]
  -- reorder `∑_f ∑_g ∑_ω` to `∑_f ∑_ω ∑_g` and apply `sum_g_yz` for fixed `f, ω`
  have hstepA : (∑ f : LongCodeInput s, ∑ g : LongCodeInput s, ∑ ω : NoiseCoin s,
        signOf (A f) * signOf (A g) * signOf (A (hWord f g ω)))
      = ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
          signOf (A f) * ((Fintype.card (LongCodeInput s) : ℝ)
            * ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2 * chiB α (mu f ω)) := by
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [← sum_g_yz A (mu f ω), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [hWord]; ring
  rw [hstepA]
  -- the summand as `Â_α²·(signOf(A f)·χ_α(μ))·N`, summed over `α` inside
  have hstepB : ∀ (f : LongCodeInput s) (ω : NoiseCoin s),
      signOf (A f) * ((Fintype.card (LongCodeInput s) : ℝ)
        * ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2 * chiB α (mu f ω))
        = ∑ α : Finset (Fin s → Bool),
            (Fintype.card (LongCodeInput s) : ℝ)
              * ((Acoeff A α)^2 * (signOf (A f) * chiB α (mu f ω))) := by
    intro f ω
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _
    ring
  rw [Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun ω _ => hstepB f ω))]
  -- pull the `α`-sum to the front, and `N`, `Â_α²` out of the `f, ω` sums
  rw [show (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
        ∑ α : Finset (Fin s → Bool),
          (Fintype.card (LongCodeInput s) : ℝ)
            * ((Acoeff A α)^2 * (signOf (A f) * chiB α (mu f ω))))
        = (Fintype.card (LongCodeInput s) : ℝ)
          * ∑ α : Finset (Fin s → Bool), (Acoeff A α)^2
              * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A f) * chiB α (mu f ω)) from by
    rw [triple_sum_rotate (fun f ω α =>
      (Fintype.card (LongCodeInput s) : ℝ) * ((Acoeff A α)^2 * (signOf (A f) * chiB α (mu f ω))))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _
    -- ∑_f ∑_ω N·(Â²·(signOf·chiB)) = N·(Â²·∑_f ∑_ω signOf·chiB)
    rw [show (Fintype.card (LongCodeInput s) : ℝ)
          * ((Acoeff A α)^2 * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A f) * chiB α (mu f ω)))
          = ∑ f : LongCodeInput s, ∑ ω : NoiseCoin s,
              (Fintype.card (LongCodeInput s) : ℝ) * ((Acoeff A α)^2 * (signOf (A f) * chiB α (mu f ω)))
        from by
      simp only [Finset.mul_sum]]]
  -- substitute `sum_fω_signOf_f_mu`
  rw [Finset.sum_congr rfl (fun α _ => by rw [sum_fω_signOf_f_mu] :
    ∀ α ∈ (Finset.univ : Finset (Finset (Fin s → Bool))),
      (Acoeff A α)^2 * (∑ f : LongCodeInput s, ∑ ω : NoiseCoin s, signOf (A f) * chiB α (mu f ω))
        = (Acoeff A α)^2 * (Winner A α
            * ((Fintype.card (LongCodeInput s):ℝ) * (Fintype.card (NoiseCoin s):ℝ))))]
  -- assemble `= W·card BCoin`
  unfold W Winner
  rw [card_BCoin, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α _
  ring

/-- The expanded reject-product sum splits into the eight coin-expectations. -/
theorem sum_reject_product_eq {s : ℕ} (A : LongCodeWord s) :
    (∑ r : BCoin s, (1 + signOf (A r.1)) * (1 + signOf (A r.2.1))
        * (1 + signOf (A (hWord r.1 r.2.1 r.2.2))))
      = (∑ _r : BCoin s, (1:ℝ))
        + (∑ r : BCoin s, signOf (A r.1))
        + (∑ r : BCoin s, signOf (A r.2.1))
        + (∑ r : BCoin s, signOf (A (hWord r.1 r.2.1 r.2.2)))
        + (∑ r : BCoin s, signOf (A r.1) * signOf (A r.2.1))
        + (∑ r : BCoin s, signOf (A r.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))
        + (∑ r : BCoin s, signOf (A r.2.1) * signOf (A (hWord r.1 r.2.1 r.2.2)))
        + (∑ r : BCoin s, signOf (A r.1) * signOf (A r.2.1)
            * signOf (A (hWord r.1 r.2.1 r.2.2))) := by
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Under folding (`Â_∅ = 0`), the reject-product sum is `(1 + E_gh + W)·card BCoin`. -/
theorem sum_reject_product_folded {s : ℕ} {ψ : LongCodeInput s} (A : LongCodeWord s)
    (hF : Folded ψ A) :
    (∑ r : BCoin s, (1 + signOf (A r.1)) * (1 + signOf (A r.2.1))
        * (1 + signOf (A (hWord r.1 r.2.1 r.2.2))))
      = (1 + E_gh A + W A) * (Fintype.card (BCoin s) : ℝ) := by
  have hempty : Acoeff A ∅ = 0 := Acoeff_empty_eq_zero hF.1
  rw [sum_reject_product_eq A, sum_one_eq, sum_x_eq, sum_y_eq, sum_z_eq, sum_xy_eq,
    sum_xz_eq, sum_yz_eq, sum_xyz_eq, hempty]
  ring

/-- **The arithmetization** (proof of Proposition B.3): for a folded word, the acceptance
probability of the concrete test is `1 − ε = 7/8 − E_gh/8 − W/8`.

This is the expansion of the uniform `rejectProb` over the `(f,g,ω)` coin space,
`𝔼[1 − (1+A(f))(1+A(g))(1+A(h))/8]`, into the two Fourier expectations, using
`𝔼[A] = Â_∅ = 0` and the two noise identities above. -/
theorem accept_arith {s : ℕ} {ψ : LongCodeInput s} (A : LongCodeWord s)
    (hF : Folded ψ A) :
    1 - (ConcreteAppendixBTest s).rejectProb A = 7 / 8 - (1 / 8) * E_gh A - (1 / 8) * W A := by
  unfold LongCodeTest.rejectProb
  rw [show ((ConcreteAppendixBTest s).rejectCount A : ℝ) = _ from rejectCount_eq_sum s A]
  -- the rejectCount sum = (1/8)·(reject-product sum)
  rw [show (∑ r : BCoin s, (1 + signOf (A r.1)) * (1 + signOf (A r.2.1))
        * (1 + signOf (A (hWord r.1 r.2.1 r.2.2))) / 8)
        = (∑ r : BCoin s, (1 + signOf (A r.1)) * (1 + signOf (A r.2.1))
            * (1 + signOf (A (hWord r.1 r.2.1 r.2.2)))) / 8 from by
    rw [← Finset.sum_div]]
  rw [sum_reject_product_folded A hF]
  have hcard : (Fintype.card (ConcreteAppendixBTest s).R : ℝ) = (Fintype.card (BCoin s) : ℝ) := rfl
  rw [hcard]
  have hne : (Fintype.card (BCoin s) : ℝ) ≠ 0 := card_BCoin_ne s
  field_simp
  ring

/-! ### Bounding `E_gh` -/

/-- `|(-τ)^k| ≤ τ` for `k ≥ 1` (since `0 ≤ τ ≤ 1`). -/
theorem abs_neg_tau_pow_le {k : ℕ} (hk : 1 ≤ k) : |(-tau) ^ k| ≤ tau := by
  rw [abs_pow, abs_neg, abs_of_nonneg tau_pos.le]
  calc tau ^ k ≤ tau ^ 1 := pow_le_pow_of_le_one tau_pos.le tau_lt_one.le hk
    _ = tau := pow_one tau

/-- **First-term bound**: `|E_gh| ≤ τ` for a folded word.  The `α = ∅`
term vanishes (`Â_∅ = 0`), and each remaining `|(-τ)^{|α|}| ≤ τ`, with `∑ Â_α² = 1`. -/
theorem abs_E_gh_le_tau {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) : |E_gh A| ≤ tau := by
  classical
  have hempty : Acoeff A ∅ = 0 := Acoeff_empty_eq_zero hF.1
  -- |E_gh| ≤ ∑_α |Â_α² (-τ)^|α||
  calc |E_gh A| ≤ ∑ α : Finset (Fin s → Bool), |(Acoeff A α) ^ 2 * (-tau) ^ α.card| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : Finset (Fin s → Bool), (Acoeff A α) ^ 2 * tau := by
        apply Finset.sum_le_sum
        intro α _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        by_cases hα : α = ∅
        · subst hα; rw [hempty]; simp
        · have hcard : 1 ≤ α.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hα)
          apply mul_le_mul_of_nonneg_left (abs_neg_tau_pow_le hcard) (sq_nonneg _)
    _ = tau := by
        rw [← Finset.sum_mul, sum_Acoeff_sq_eq_one, one_mul]

/-! ### Bounding `W` -/


/-- `|inner_α|² ≤ (∑_{γ⊆α} Â_γ²) · (1−τ)^{|α|}` (squared).  Triangle
inequality reduces `|inner_α|` to the weighted `|Â_γ|` sum, then `inner_cs_sq_le`. -/
theorem Winner_sq_le {s : ℕ} (A : LongCodeWord s) (α : Finset (Fin s → Bool)) :
    (Winner A α) ^ 2
      ≤ (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2) * (1 - tau) ^ α.card := by
  classical
  -- |inner_α| ≤ ∑ |Â_γ| (1−τ)^|γ| τ^|α∖γ|
  have htau1 : (0:ℝ) ≤ 1 - tau := by linarith [tau_lt_one]
  have htri : |Winner A α|
      ≤ ∑ γ ∈ α.powerset, |Acoeff A γ| * ((1 - tau) ^ γ.card * tau ^ (α \ γ).card) := by
    unfold Winner
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro γ _
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    rw [show |(-1 + tau)| = 1 - tau by rw [abs_of_nonpos (by linarith [tau_lt_one])]; ring]
    rw [show |(-tau)| = tau by rw [abs_neg, abs_of_nonneg tau_pos.le]]
    ring_nf
    rfl
  have hcs := inner_cs_sq_le α tau tau_pos.le tau_lt_half.le (Acoeff A)
    (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2) le_rfl (by positivity)
  -- |inner|² = (Winner)² ; (∑ |Â| w)² ≤ M·(1−τ)^|α|
  have hsq : (Winner A α) ^ 2 = |Winner A α| ^ 2 := (sq_abs _).symm
  rw [hsq]
  calc |Winner A α| ^ 2
      ≤ (∑ γ ∈ α.powerset, |Acoeff A γ| * ((1 - tau) ^ γ.card * tau ^ (α \ γ).card)) ^ 2 := by
        apply pow_le_pow_left₀ (abs_nonneg _) htri
    _ ≤ (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2) * (1 - tau) ^ α.card := hcs

/-- The square-root bookkeeping constant `√(1−τ)`. -/
noncomputable def sqrtOneMinusTau : ℝ := Real.sqrt (1 - tau)

/-- Each squared Fourier coefficient is `≤ 1` (a single term of Parseval `∑ Â² = 1`). -/
theorem Acoeff_sq_le_one {s : ℕ} (A : LongCodeWord s) (α : Finset (Fin s → Bool)) :
    (Acoeff A α) ^ 2 ≤ 1 := by
  calc (Acoeff A α) ^ 2
      ≤ ∑ β : Finset (Fin s → Bool), (Acoeff A β) ^ 2 :=
        Finset.single_le_sum (f := fun β => (Acoeff A β) ^ 2)
          (fun β _ => sq_nonneg _) (Finset.mem_univ α)
    _ = 1 := sum_Acoeff_sq_eq_one A

/-- For a singleton, `Winner_{i} = −Â_{i}(1−τ)` once `Â_∅ = 0` (the only other powerset
member `∅` contributes `−τ·Â_∅ = 0`). -/
theorem Winner_singleton_eq {s : ℕ} (A : LongCodeWord s) (i : Fin s → Bool)
    (hempty : Acoeff A ∅ = 0) :
    Winner A ({i} : Finset (Fin s → Bool)) = - Acoeff A {i} * (1 - tau) := by
  classical
  unfold Winner
  have hpow : ({i} : Finset (Fin s → Bool)).powerset = {∅, {i}} := by
    ext t
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hpow, Finset.sum_insert (by simp), Finset.sum_singleton,
    Finset.sdiff_empty, Finset.sdiff_self]
  simp only [Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
  rw [hempty]; ring

/-- For `|α| ≥ 3`, `|Winner_α| ≤ (1−τ)√(1−τ)`.  From `Winner_sq_le` and `∑_{γ⊆α}Â_γ² ≤ 1`,
`Winner_α² ≤ (1−τ)^{|α|} ≤ (1−τ)³`; take square roots. -/
theorem Winner_abs_le_of_three_le {s : ℕ} (A : LongCodeWord s)
    {α : Finset (Fin s → Bool)} (h3 : 3 ≤ α.card) :
    |Winner A α| ≤ (1 - tau) * sqrtOneMinusTau := by
  classical
  have htau1 : (0:ℝ) ≤ 1 - tau := by linarith [tau_lt_one]
  have hle1 : (1 : ℝ) - tau ≤ 1 := by linarith [tau_pos]
  have hsub : (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2) ≤ 1 := by
    calc (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2)
        ≤ ∑ γ : Finset (Fin s → Bool), (Acoeff A γ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun γ _ _ => sq_nonneg _)
      _ = 1 := sum_Acoeff_sq_eq_one A
  have hwsq : (Winner A α) ^ 2 ≤ (1 - tau) ^ 3 := by
    calc (Winner A α) ^ 2
        ≤ (∑ γ ∈ α.powerset, (Acoeff A γ) ^ 2) * (1 - tau) ^ α.card := Winner_sq_le A α
      _ ≤ 1 * (1 - tau) ^ α.card :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = (1 - tau) ^ α.card := one_mul _
      _ ≤ (1 - tau) ^ 3 := pow_le_pow_of_le_one htau1 hle1 h3
  have heq : Real.sqrt ((1 - tau) ^ 3) = (1 - tau) * sqrtOneMinusTau := by
    unfold sqrtOneMinusTau
    rw [show (1 - tau) ^ 3 = (1 - tau) ^ 2 * (1 - tau) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq htau1]
  calc |Winner A α| = Real.sqrt ((Winner A α) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((1 - tau) ^ 3) := Real.sqrt_le_sqrt hwsq
    _ = (1 - tau) * sqrtOneMinusTau := heq

/-- Per-term bound for `|α| > 1`: `|Winner_α|·Â_α² ≤ (1−τ)√(1−τ)·Â_α²`.  Even `|α|` give
`Â_α = 0` (folding), so both sides vanish; odd `|α| > 1` means `|α| ≥ 3`, where
`Winner_abs_le_of_three_le` applies. -/
theorem Winner_term_le_highdeg {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) {α : Finset (Fin s → Bool)} (hcard : 1 < α.card) :
    |Winner A α| * (Acoeff A α) ^ 2 ≤ ((1 - tau) * sqrtOneMinusTau) * (Acoeff A α) ^ 2 := by
  rcases Nat.even_or_odd α.card with hev | hodd
  · have hz : Acoeff A α = 0 := Acoeff_eq_zero_of_foldedTrue_even hF.1 hev
    rw [hz]; simp
  · have h3 : 3 ≤ α.card := by
      rcases hodd with ⟨k, hk⟩; omega
    exact mul_le_mul_of_nonneg_right (Winner_abs_le_of_three_le A h3) (sq_nonneg _)

/-- Per-term bound for `|α| ≤ 1`: `|Winner_α|·Â_α² ≤ (1−τ)·Â_α²`.  `|α|=0` gives `Â_∅=0`;
`|α|=1` gives `Winner_{i}=−Â_{i}(1−τ)`, so the term is `(1−τ)|Â_{i}|³ ≤ (1−τ)Â_{i}²` using
`|Â_{i}| ≤ 1`. -/
theorem Winner_term_le_lowdeg {s : ℕ} (A : LongCodeWord s) (hempty : Acoeff A ∅ = 0)
    {α : Finset (Fin s → Bool)} (hcard : ¬ 1 < α.card) :
    |Winner A α| * (Acoeff A α) ^ 2 ≤ (1 - tau) * (Acoeff A α) ^ 2 := by
  classical
  have hle1 : α.card ≤ 1 := by omega
  rcases Nat.lt_or_ge α.card 1 with h0 | h1
  · have hαe : α = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hαe; rw [hempty]; simp
  · have hc1 : α.card = 1 := le_antisymm hle1 h1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    subst hi
    rw [Winner_singleton_eq A i hempty]
    have habs : |(- Acoeff A {i}) * (1 - tau)| = (1 - tau) * |Acoeff A {i}| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [tau_lt_one] : (0:ℝ) ≤ 1 - tau)]; ring
    rw [habs]
    have hle : |Acoeff A {i}| ≤ 1 := by
      have h := Acoeff_sq_le_one A {i}
      nlinarith [abs_nonneg (Acoeff A {i}), sq_abs (Acoeff A {i})]
    rw [show (Acoeff A {i}) ^ 2 = |Acoeff A {i}| ^ 2 from (sq_abs _).symm]
    nlinarith [mul_nonneg (mul_nonneg (by linarith [tau_lt_one] : (0:ℝ) ≤ 1 - tau)
        (sq_nonneg (|Acoeff A {i}|))) (by linarith [hle] : (0:ℝ) ≤ 1 - |Acoeff A {i}|)]

/-- **`W`-bound** (proof of Proposition B.3): for a folded word,
`|W| ≤ (1−ρ)(1−τ) + ρ(1−τ)√(1−τ)`.

`W = ∑_α Winner_α · Â_α²`.  Folding kills even `|α|` (`Acoeff_eq_zero_of_folded`), so only
odd `|α| ∈ {1, 3, …}` contribute.  For `|α|=1`, `Winner_{i} = Â_{i}(−1+τ)` (since
`Â_∅=0`), so the term is `(1−τ)|Â_{i}|³ ≤ (1−τ)Â_{i}²` (as `|Â_{i}| ≤ 1`).  For odd
`|α| ≥ 3`, `Winner_sq_le` + `∑_{γ⊆α}Â_γ² ≤ 1` give `|Winner_α| ≤ (1−τ)^{|α|/2} ≤
(1−τ)^{3/2} = (1−τ)√(1−τ)`, so the term is `≤ (1−τ)√(1−τ)·Â_α²`.  Summing with
`∑_{|α|=1}Â² = 1−ρ` and `∑_{|α|>1}Â² = ρ` gives the bound. -/
theorem abs_W_le {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s} (hF : Folded ψ A) :
    |W A| ≤ (1 - rho A) * (1 - tau) + rho A * ((1 - tau) * sqrtOneMinusTau) := by
  classical
  have hempty : Acoeff A ∅ = 0 := Acoeff_empty_eq_zero hF.1
  have hWdef : W A = ∑ α : Finset (Fin s → Bool), Winner A α * (Acoeff A α) ^ 2 := rfl
  -- |W| ≤ ∑_α |Winner_α| Â_α²
  have hWabs : |W A| ≤ ∑ α : Finset (Fin s → Bool), |Winner A α| * (Acoeff A α) ^ 2 := by
    rw [hWdef]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro α _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Acoeff A α))]
  -- split the bounding sum by `1 < α.card`
  have hsplit : (∑ α : Finset (Fin s → Bool), |Winner A α| * (Acoeff A α) ^ 2)
      = (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
            |Winner A α| * (Acoeff A α) ^ 2)
        + (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ 1 < α.card),
            |Winner A α| * (Acoeff A α) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- high-degree part ≤ (1−τ)√(1−τ)·ρ
  have hhigh : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
            |Winner A α| * (Acoeff A α) ^ 2)
      ≤ ((1 - tau) * sqrtOneMinusTau) * rho A := by
    rw [show rho A = ∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
        (Acoeff A α) ^ 2 from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α hα
    exact Winner_term_le_highdeg hF (Finset.mem_filter.mp hα).2
  -- low-degree part ≤ (1−τ)(1−ρ)
  have h1mρ : (1 : ℝ) - rho A
      = ∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ 1 < α.card),
          (Acoeff A α) ^ 2 := by
    have hsum := sum_Acoeff_sq_eq_one A
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun α : Finset (Fin s → Bool) => 1 < α.card) (fun α => (Acoeff A α) ^ 2)] at hsum
    rw [show rho A = ∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
        (Acoeff A α) ^ 2 from rfl]
    linarith
  have hlow : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ 1 < α.card),
            |Winner A α| * (Acoeff A α) ^ 2)
      ≤ (1 - tau) * (1 - rho A) := by
    rw [h1mρ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α hα
    exact Winner_term_le_lowdeg A hempty (Finset.mem_filter.mp hα).2
  calc |W A| ≤ ∑ α : Finset (Fin s → Bool), |Winner A α| * (Acoeff A α) ^ 2 := hWabs
    _ = _ := hsplit
    _ ≤ ((1 - tau) * sqrtOneMinusTau) * rho A + (1 - tau) * (1 - rho A) := by
        exact add_le_add hhigh hlow
    _ = (1 - rho A) * (1 - tau) + rho A * ((1 - tau) * sqrtOneMinusTau) := by ring

/-! ### Concluding Proposition B.3 -/

/-- The constant `C` of Prop B.3, `C = 8/((1−τ)(1−√(1−τ)))`. -/
noncomputable def C_B3 : ℝ := 8 / ((1 - tau) * (1 - sqrtOneMinusTau))

theorem sqrtOneMinusTau_lt_one : sqrtOneMinusTau < 1 := by
  unfold sqrtOneMinusTau
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith [tau_pos]

theorem sqrtOneMinusTau_nonneg : 0 ≤ sqrtOneMinusTau := Real.sqrt_nonneg _

theorem C_B3_pos : 0 < C_B3 := by
  unfold C_B3
  apply div_pos (by norm_num)
  apply mul_pos (by linarith [tau_lt_one]) (by linarith [sqrtOneMinusTau_lt_one])

/-- **Proposition B.3**: for a folded word, the
high-degree Fourier mass is `≤ C·ε` where `ε` is the rejection probability.
From the arithmetization `accept_arith`, `abs_E_gh_le_tau`, and
`abs_W_le`: from `1 − ε = 7/8 − E_gh/8 − W/8` we get `8ε = 1 + E_gh + W`, so
`1 − τ − 8ε ≤ −W ≤ |W| ≤ (1−τ)((1−ρ)+ρ√(1−τ))`,
yielding `ρ((1−τ)(1−√(1−τ))) ≤ 8ε`, i.e. `ρ ≤ C·ε`. -/
theorem prop_B3 {s : ℕ} {ψ : LongCodeInput s} (A : LongCodeWord s) (hF : Folded ψ A) :
    rho A ≤ C_B3 * (ConcreteAppendixBTest s).rejectProb A := by
  set ε := (ConcreteAppendixBTest s).rejectProb A with hε
  have harith := accept_arith A hF
  have hE := abs_E_gh_le_tau hF
  have hW := abs_W_le hF
  -- 8ε = 1 + E_gh + W  (from harith: 1 − ε = 7/8 − E/8 − W/8)
  have h8 : 8 * ε = 1 + E_gh A + W A := by
    have : 1 - ε = 7 / 8 - (1 / 8) * E_gh A - (1 / 8) * W A := harith
    linarith
  -- 1 − τ − 8ε ≤ |W|: `W = 8ε − 1 − E_gh` and `E_gh ≥ −τ` give `1 − τ − 8ε ≤ −W ≤ |W|`.
  have hWval : W A = 8 * ε - 1 - E_gh A := by linarith
  have hElb : E_gh A ≤ tau := le_trans (le_abs_self _) hE
  have hEge : -tau ≤ E_gh A := neg_le_of_abs_le hE
  have hnegW_lb : 1 - tau - 8 * ε ≤ -W A := by rw [hWval]; linarith
  have hWabs : 1 - tau - 8 * ε ≤ |W A| := le_trans hnegW_lb (neg_le_abs _)
  have hsqrt_lt := sqrtOneMinusTau_lt_one
  have hsqrt_nn := sqrtOneMinusTau_nonneg
  have htau1 : (0:ℝ) < 1 - tau := by linarith [tau_lt_one]
  have hρ := rho_nonneg A
  -- 1 − τ − 8ε ≤ (1−ρ)(1−τ) + ρ(1−τ)√  ⟹  ρ(1−τ)(1−√) ≤ 8ε
  have hchain : 1 - tau - 8 * ε ≤ (1 - rho A) * (1 - tau) + rho A * ((1 - tau) * sqrtOneMinusTau) :=
    le_trans hWabs hW
  have hkey : rho A * ((1 - tau) * (1 - sqrtOneMinusTau)) ≤ 8 * ε := by nlinarith [hchain]
  -- divide by (1−τ)(1−√) > 0
  have hden : 0 < (1 - tau) * (1 - sqrtOneMinusTau) := by
    apply mul_pos htau1 (by linarith)
  rw [hε] at *
  unfold C_B3
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith [hkey]

/-! ### Proposition B.2 — soundness via the dictatorship case analysis

Combining Prop B.3 (`prop_B3`), the FKN statement (`FKN_FirstTwoLevels`), and the
folding-vanishing lemmas: the `Â_∅` disjunct of FKN is killed (`Â_∅ = 0` under folding),
and the surviving dictator coordinate `i` must satisfy `ψ i = true` (else
`Â_{i} = 0` by ψ-incompatibility), giving `∃ i, ψ i = true ∧ Â_{i}² ≥ 1 − C'·C·ε`.  Then
the two sign cases of `Â_{i}` finish the bound. -/

/-- **Case 1**: if the surviving dictator coefficient is `≥ 0` and
large, `A` is close to `χ_{i} = A_i`, so the far-ness hypothesis bounds `δ` by `ε`.
Here `K := C'·C` and `ε := rejectProb`; from `Â_{i} ≥ 1 − Kε` and the identity
`Â_{i} = 1 − 2·wordDist`, `wordDist A (Acode i) ≤ Kε/2`, and `δ ≤ wordDist`. -/
theorem B2_case1 {s : ℕ} {A : LongCodeWord s} {ψ : LongCodeInput s}
    (i : Fin s → Bool) (hψi : ψ i = true) {δ K ε : ℝ}
    (hfar : ∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a))
    (hpos : 1 - K * ε ≤ Acoeff A {i}) :
    K * ε ≥ 2 * δ := by
  have hbridge := Acoeff_singleton_eq A i
  have hδ := hfar i hψi
  -- `Acoeff A {i} = 1 − 2·wordDist`, so `1 − Kε ≤ 1 − 2·wordDist` gives `2·wordDist ≤ Kε`
  rw [hbridge] at hpos
  linarith

/-- **FKN + folding ⟹ a satisfying near-dictator**.  Given the FKN
constant `C'` and a folded `A`, *whenever* the FKN target `1 − C'·(ρ+ν) > 0` is positive
(the small-`ρ` regime), there is a coordinate `i` with `ψ i = true` and
`Â_{i}² ≥ 1 − C'·(ρ + ν)`.  The `Â_∅` disjunct of FKN is killed by `Acoeff_empty_eq_zero`
(folding, even case: `Â_∅ = 0`, so `Â_∅² = 0 < 1 − C'(ρ+ν)`), and any `i` with
`ψ i = false` would force `Â_{i} = 0` (`Acoeff_eq_zero_of_foldedPsi_incompat`),
contradicting the positive bound; so the surviving `i` satisfies `ψ i = true`. -/
theorem exists_sat_near_dictator {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    {C' : ℝ} (_hC'pos : 0 < C')
    (hfkn : ∀ {s : ℕ} (A : LongCodeWord s) (ρ : ℝ), 0 < ρ →
      (∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
        (Acoeff A α) ^ 2) < ρ →
      (Acoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
        ∃ i : Fin s → Bool, (Acoeff A {i}) ^ 2 ≥ 1 - C' * ρ)
    (hF : Folded ψ A) {ν : ℝ} (hν : 0 < ν)
    (hpos : 0 < 1 - C' * (rho A + ν)) :
    ∃ i : Fin s → Bool, ψ i = true ∧ (Acoeff A {i}) ^ 2 ≥ 1 - C' * (rho A + ν) := by
  have hlt : (∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
      (Acoeff A α) ^ 2) < rho A + ν := by
    unfold rho; linarith
  have hρν : (0:ℝ) < rho A + ν := by linarith [rho_nonneg A]
  rcases hfkn A (rho A + ν) hρν hlt with hemp | ⟨i, hi⟩
  · -- Â_∅ = 0 ⟹ 0 ≥ 1 − C'(ρ+ν) > 0, contradiction
    exfalso
    rw [Acoeff_empty_eq_zero hF.1] at hemp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hemp
    linarith
  · -- dictator at i; show ψ i = true
    by_cases hψi : ψ i = true
    · exact ⟨i, hψi, hi⟩
    · -- ψ i = false ⟹ Â_{i} = 0 ⟹ 0 ≥ 1 − C'(ρ+ν) > 0, contradiction
      exfalso
      have hψi' : ψ i = false := Bool.not_eq_true _ ▸ hψi
      have hzero : Acoeff A {i} = 0 :=
        Acoeff_eq_zero_of_foldedPsi_incompat hF.2 (Finset.mem_singleton_self i) hψi'
      rw [hzero] at hi
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hi
      linarith

/-! ### Case 2 and the final dictatorship case analysis -/

/-! #### Step 0: the anti-dictator word and its distance to `A` -/

/-- The anti-dictator Bool word for coordinate `i`: `B(f) = ¬ f i`, so
`signOf (B f) = − signOf (f i) = − χ_{i}(f)`. -/
def antiDictator {s : ℕ} (i : Fin s → Bool) : LongCodeWord s := fun f => ! (f i)

@[simp] theorem antiDictator_apply {s : ℕ} (i : Fin s → Bool) (f : LongCodeInput s) :
    antiDictator i f = ! (f i) := rfl

/-- The disagreement set of `(A, antiDictator i)` is the complement of the disagreement
set of `(A, Acode i)`: `A f ≠ ¬ (f i) ↔ ¬ (A f ≠ f i)`. -/
theorem antiDictator_disagree_iff {s : ℕ} (A : LongCodeWord s) (i : Fin s → Bool)
    (f : LongCodeInput s) :
    (A f ≠ antiDictator i f) ↔ ¬ (A f ≠ Acode i f) := by
  rw [antiDictator_apply, Acode_apply]
  rcases hAf : A f with _ | _ <;> rcases hfi : f i with _ | _ <;> simp

/-- **Step 1**: the distance to the anti-dictator is `1 − wordDist A (Acode i)`. -/
theorem wordDist_antiDictator_eq {s : ℕ} (A : LongCodeWord s) (i : Fin s → Bool) :
    wordDist A (antiDictator i) = 1 - wordDist A (Acode i) := by
  classical
  unfold wordDist
  have hne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by
    have := card_LongCodeInput_pos s; positivity
  -- the two filter sets are complementary
  set Dac : Finset (LongCodeInput s) :=
    Finset.univ.filter (fun f : LongCodeInput s => A f ≠ Acode i f) with hDac
  set Db : Finset (LongCodeInput s) :=
    Finset.univ.filter (fun f : LongCodeInput s => A f ≠ antiDictator i f) with hDb
  have hcompl : Db = Finset.univ \ Dac := by
    rw [hDb, hDac]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact antiDictator_disagree_iff A i f
  have hcard : (Db.card : ℝ) = (Fintype.card (LongCodeInput s) : ℝ) - (Dac.card : ℝ) := by
    have hle : Dac.card ≤ Fintype.card (LongCodeInput s) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Nat.cast_sub hle]
  rw [hcard]
  field_simp

/-! #### Step 2: counting lemmas for the anti-dictator rejection probability -/

/-- The involution `f ↦ Function.update f i (! (f i))` flips coordinate `i`. -/
theorem flipCoord_involutive {s : ℕ} (i : Fin s → Bool) :
    Function.Involutive
      (fun f : LongCodeInput s => Function.update f i (! (f i))) := by
  intro f
  funext x
  by_cases hx : x = i
  · subst hx; simp [Function.update_self]
  · simp [Function.update_of_ne hx]

/-- The "flip coordinate `i`" map sends `{f i = true}` to `{f i = false}` and vice-versa:
`((flip f) i = true) ↔ (f i = false)`. -/
theorem flipCoord_coord {s : ℕ} (i : Fin s → Bool) (f : LongCodeInput s) :
    (Function.update f i (! (f i))) i = ! (f i) := by
  simp [Function.update_self]

/-- The two filtered counts `{f i = true}` and `{f i = false}` are equal (the flip is a
bijection between them). -/
theorem sum_coord_true_eq_false {s : ℕ} (i : Fin s → Bool) :
    (∑ f : LongCodeInput s, (if f i = true then (1 : ℝ) else 0))
      = ∑ f : LongCodeInput s, (if f i = false then (1 : ℝ) else 0) := by
  classical
  apply Finset.sum_bijective
    (fun f : LongCodeInput s => Function.update f i (! (f i)))
    (flipCoord_involutive i).bijective
  · intro f; simp
  · intro f _
    rw [flipCoord_coord]
    rcases hfi : f i with _ | _ <;> simp

/-- The sum of the two complementary indicators is `card L`. -/
theorem sum_coord_true_add_false {s : ℕ} (i : Fin s → Bool) :
    (∑ f : LongCodeInput s, (if f i = true then (1 : ℝ) else 0))
      + (∑ f : LongCodeInput s, (if f i = false then (1 : ℝ) else 0))
      = (Fintype.card (LongCodeInput s) : ℝ) := by
  rw [← Finset.sum_add_distrib]
  rw [show (∑ f : LongCodeInput s,
        ((if f i = true then (1 : ℝ) else 0) + (if f i = false then (1 : ℝ) else 0)))
        = ∑ _f : LongCodeInput s, (1 : ℝ) from by
    apply Finset.sum_congr rfl; intro f _
    rcases hfi : f i with _ | _ <;> simp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **Step 2 count, coordinate**: `∑_f [f i = true] = (card L)/2`. -/
theorem sum_coord_true_eq {s : ℕ} (i : Fin s → Bool) :
    (∑ f : LongCodeInput s, (if f i = true then (1 : ℝ) else 0))
      = (Fintype.card (LongCodeInput s) : ℝ) / 2 := by
  have h1 := sum_coord_true_eq_false i
  have h2 := sum_coord_true_add_false i
  linarith

/-- The noise-coordinate filtered count `∑_ω [ω i ≠ 0] = card NoiseCoin · (99/100)`.
We factor the product `∏_j (if j = i then [ω j ≠ 0] else 1)` over the cube index. -/
theorem sum_noise_ne_zero_eq {s : ℕ} (i : Fin s → Bool) :
    (∑ ω : NoiseCoin s, (if ω i ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0))
      = (Fintype.card (NoiseCoin s) : ℝ) * (99 / 100) := by
  classical
  -- write the indicator as a product over the cube index
  have hterm : ∀ ω : NoiseCoin s,
      (if ω i ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)
        = ∏ j : Fin s → Bool,
            (if j = i then (if ω j ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)
              else 1) := by
    intro ω
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [show (∑ ω : NoiseCoin s,
        (if ω i ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0))
        = ∑ ω : NoiseCoin s, ∏ j : Fin s → Bool,
            (fun (j : Fin s → Bool) (v : Fin tauDen) =>
              (if j = i then (if v ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)
                else 1)) j (ω j) from by
    apply Finset.sum_congr rfl; intro ω _; exact hterm ω]
  rw [sum_pi_prod_factor' (s := s) (J := Fin tauDen)
      (fun (j : Fin s → Bool) (v : Fin tauDen) =>
        (if j = i then (if v ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)
          else 1))]
  -- per-coordinate: i ↦ ∑_v [v ≠ 0] = 99 ; j ≠ i ↦ ∑_v 1 = 100
  have hcoord : ∀ j : Fin s → Bool,
      (∑ v : Fin tauDen,
        (if j = i then (if v ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)
          else 1))
        = (if j = i then (99 : ℝ) else (100 : ℝ)) := by
    intro j
    by_cases hj : j = i
    · simp only [ite_eq_left hj]
      -- ∑_v [v ≠ 0] = card (Fin 100) - 1 = 99
      rw [show (∑ v : Fin tauDen, (if v ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0))
            = ∑ v : Fin tauDen, ((1 : ℝ) - (if v = (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)) from by
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : v = (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) <;> simp [hv]]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_boole]
      rw [Finset.filter_eq']
      simp only [Finset.mem_univ, ite_true, Finset.card_singleton, Nat.cast_one]
      norm_num [tauDen]
    · simp only [ite_eq_right hj]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [tauDen]
  rw [Finset.prod_congr rfl (fun j _ => hcoord j)]
  -- ∏_j (if j=i then 99 else 100) = 99 · 100^(card I - 1) ; and card NoiseCoin = 100^(card I)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then (99 : ℝ) else 100)
      (Finset.mem_univ i)]
  rw [ite_eq_left rfl]
  rw [Finset.prod_congr rfl (fun j hj => by
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)] : ∀ j ∈ Finset.univ.erase i, _)]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  -- card NoiseCoin = 100 ^ card I
  rw [show (Fintype.card (NoiseCoin s) : ℝ) = (100 : ℝ) ^ Fintype.card (Fin s → Bool) from by
    unfold NoiseCoin
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast [tauDen]; ring]
  have hcard_pos : 0 < Fintype.card (Fin s → Bool) := Fintype.card_pos
  -- 99 * 100^(card-1) = 100^card * (99/100) ; use 100^card = 100 * 100^(card-1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  rw [hm]
  simp only [Nat.succ_sub_one, pow_succ]
  ring

/-! #### Step 2 (continued): the exact anti-dictator rejection indicator and probability -/

/-- **Pointwise reject indicator of the anti-dictator** equals the product indicator
`[f i = true]·[g i = true]·[ω i ≠ 0]`.  The test rejects iff all three queried values are
`false`, i.e. `B f = B g = B h = false`, i.e. `f i = g i = h i = true`. -/
theorem antiDictator_reject_indicator {s : ℕ} (i : Fin s → Bool) (r : BCoin s) :
    (if (ConcreteAppendixBTest s).acceptsOn (antiDictator i) r = false then (1 : ℝ) else 0)
      = (if r.1 i = true then (1 : ℝ) else 0)
        * (if r.2.1 i = true then (1 : ℝ) else 0)
        * (if r.2.2 i ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0) := by
  rw [acceptsOn_eq]
  simp only [antiDictator_apply, hWord, cubeMul, mu]
  by_cases hf : r.1 i = true <;> by_cases hg : r.2.1 i = true <;>
    by_cases hω : (r.2.2 i).val = 0 <;>
    simp_all [Fin.ext_iff, Bool.not_eq_true]

/-- **Step 2**: the exact anti-dictator rejection probability is
`(1−τ)/4 = 99/400`. -/
theorem rejectProb_antiDictator {s : ℕ} (i : Fin s → Bool) :
    (ConcreteAppendixBTest s).rejectProb (antiDictator i) = 99 / 400 := by
  classical
  unfold LongCodeTest.rejectProb LongCodeTest.rejectCount
  -- the reject count, as a real, equals the sum of the reject indicator
  have hcount : ((Finset.univ.filter
      (fun r => (ConcreteAppendixBTest s).acceptsOn (antiDictator i) r = false)).card : ℝ)
      = ∑ r : BCoin s, (if (ConcreteAppendixBTest s).acceptsOn (antiDictator i) r = false
          then (1 : ℝ) else 0) := by
    exact Finset.natCast_card_filter _ _
  rw [show (Fintype.card (ConcreteAppendixBTest s).R : ℝ) = (Fintype.card (BCoin s) : ℝ) from rfl,
    hcount]
  rw [Finset.sum_congr rfl (fun r _ => antiDictator_reject_indicator i r)]
  -- factorize the separable product
  rw [sum_BCoin_factor (s := s)
      (fun f => if f i = true then (1 : ℝ) else 0)
      (fun g => if g i = true then (1 : ℝ) else 0)
      (fun ω => if ω i ≠ (⟨0, by norm_num [tauDen]⟩ : Fin tauDen) then (1 : ℝ) else 0)]
  rw [sum_coord_true_eq i, sum_noise_ne_zero_eq i, card_BCoin]
  have hN := card_LongCodeInput_pos s
  have hM := card_NoiseCoin_pos s
  have hNne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by positivity
  have hMne : (Fintype.card (NoiseCoin s) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! #### Step 3: the union/Lipschitz bound `rejectProb A ≥ rejectProb B − 3·wordDist A B` -/

/-- The disagreement sum `∑_f [A f ≠ B f] = wordDist A B · card L`. -/
theorem sum_disagree_word {s : ℕ} (A B : LongCodeWord s) :
    (∑ f : LongCodeInput s, (if A f ≠ B f then (1 : ℝ) else 0))
      = wordDist A B * (Fintype.card (LongCodeInput s) : ℝ) := by
  classical
  unfold wordDist
  have hne : (Fintype.card (LongCodeInput s) : ℝ) ≠ 0 := by
    have := card_LongCodeInput_pos s; positivity
  rw [Finset.sum_boole]
  field_simp

/-- **Pointwise union bound**: the anti-dictator reject indicator exceeds the `A` reject
indicator by at most the sum of the three query-disagreement indicators. -/
theorem reject_indicator_disagree_bound {s : ℕ} (A B : LongCodeWord s) (r : BCoin s) :
    (if (ConcreteAppendixBTest s).acceptsOn B r = false then (1 : ℝ) else 0)
      - (if (ConcreteAppendixBTest s).acceptsOn A r = false then (1 : ℝ) else 0)
      ≤ (if A r.1 ≠ B r.1 then (1 : ℝ) else 0)
        + (if A r.2.1 ≠ B r.2.1 then (1 : ℝ) else 0)
        + (if A (hWord r.1 r.2.1 r.2.2) ≠ B (hWord r.1 r.2.1 r.2.2) then (1 : ℝ) else 0) := by
  rw [acceptsOn_eq, acceptsOn_eq]
  -- full case bash on the six queried Bool values
  rcases A r.1 with _ | _ <;> rcases B r.1 with _ | _ <;>
    rcases A r.2.1 with _ | _ <;> rcases B r.2.1 with _ | _ <;>
    rcases A (hWord r.1 r.2.1 r.2.2) with _ | _ <;>
    rcases B (hWord r.1 r.2.1 r.2.2) with _ | _ <;>
    norm_num

/-- `∑_r [A r.1 ≠ B r.1] = wordDist A B · card BCoin`. -/
theorem sum_disagree_fst {s : ℕ} (A B : LongCodeWord s) :
    (∑ r : BCoin s, (if A r.1 ≠ B r.1 then (1 : ℝ) else 0))
      = wordDist A B * (Fintype.card (BCoin s) : ℝ) := by
  rw [show (∑ r : BCoin s, (if A r.1 ≠ B r.1 then (1 : ℝ) else 0))
        = ∑ r : BCoin s, (if A r.1 ≠ B r.1 then (1 : ℝ) else 0) * 1 * 1 from by
    apply Finset.sum_congr rfl; intro r _; ring]
  rw [sum_BCoin_factor (s := s) (fun f => if A f ≠ B f then (1 : ℝ) else 0)
      (fun _ => 1) (fun _ => 1)]
  rw [sum_disagree_word, sum_const_L, sum_const_NoiseCoin, card_BCoin]
  ring

/-- `∑_r [A r.2.1 ≠ B r.2.1] = wordDist A B · card BCoin`. -/
theorem sum_disagree_snd {s : ℕ} (A B : LongCodeWord s) :
    (∑ r : BCoin s, (if A r.2.1 ≠ B r.2.1 then (1 : ℝ) else 0))
      = wordDist A B * (Fintype.card (BCoin s) : ℝ) := by
  rw [show (∑ r : BCoin s, (if A r.2.1 ≠ B r.2.1 then (1 : ℝ) else 0))
        = ∑ r : BCoin s, (1 : ℝ) * (if A r.2.1 ≠ B r.2.1 then (1 : ℝ) else 0) * 1 from by
    apply Finset.sum_congr rfl; intro r _; ring]
  rw [sum_BCoin_factor (s := s) (fun _ => 1)
      (fun g => if A g ≠ B g then (1 : ℝ) else 0) (fun _ => 1)]
  rw [sum_disagree_word, sum_const_L, sum_const_NoiseCoin, card_BCoin]
  ring

/-- For fixed `f, ω`, summing `[A (hWord f g ω) ≠ B (hWord f g ω)]` over `g` equals summing
`[A g ≠ B g]` over `g` (reindex by `g ↦ cubeMul g (mu f ω)`). -/
theorem sum_g_disagree_hWord {s : ℕ} (A B : LongCodeWord s) (f : LongCodeInput s)
    (ω : NoiseCoin s) :
    (∑ g : LongCodeInput s, (if A (hWord f g ω) ≠ B (hWord f g ω) then (1 : ℝ) else 0))
      = ∑ g : LongCodeInput s, (if A g ≠ B g then (1 : ℝ) else 0) := by
  unfold hWord
  exact sum_cubeMul_reindex (mu f ω)
    (fun g => if A g ≠ B g then (1 : ℝ) else 0)

/-- `∑_r [A (hWord ..) ≠ B (hWord ..)] = wordDist A B · card BCoin`. -/
theorem sum_disagree_hWord {s : ℕ} (A B : LongCodeWord s) :
    (∑ r : BCoin s,
        (if A (hWord r.1 r.2.1 r.2.2) ≠ B (hWord r.1 r.2.1 r.2.2) then (1 : ℝ) else 0))
      = wordDist A B * (Fintype.card (BCoin s) : ℝ) := by
  rw [sum_BCoin (fun r =>
    if A (hWord r.1 r.2.1 r.2.2) ≠ B (hWord r.1 r.2.1 r.2.2) then (1 : ℝ) else 0)]
  have hstep : ∀ f : LongCodeInput s,
      (∑ g : LongCodeInput s, ∑ ω : NoiseCoin s,
          (if A (hWord f g ω) ≠ B (hWord f g ω) then (1 : ℝ) else 0))
        = (∑ g : LongCodeInput s, (if A g ≠ B g then (1 : ℝ) else 0))
            * (Fintype.card (NoiseCoin s) : ℝ) := by
    intro f
    rw [Finset.sum_comm]
    rw [show (∑ ω : NoiseCoin s, ∑ g : LongCodeInput s,
          (if A (hWord f g ω) ≠ B (hWord f g ω) then (1 : ℝ) else 0))
          = ∑ _ω : NoiseCoin s, (∑ g : LongCodeInput s, (if A g ≠ B g then (1 : ℝ) else 0)) from by
      apply Finset.sum_congr rfl; intro ω _; exact sum_g_disagree_hWord A B f ω]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun f _ => hstep f)]
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, sum_disagree_word, card_BCoin]
  ring

/-- **Step 3**: the union bound
`rejectProb A ≥ rejectProb B − 3·wordDist A B`. -/
theorem rejectProb_ge_of_close {s : ℕ} (A B : LongCodeWord s) :
    (ConcreteAppendixBTest s).rejectProb B - 3 * wordDist A B
      ≤ (ConcreteAppendixBTest s).rejectProb A := by
  classical
  -- the unnormalized count inequality
  have hsum : (∑ r : BCoin s,
        (if (ConcreteAppendixBTest s).acceptsOn B r = false then (1 : ℝ) else 0))
      - (∑ r : BCoin s,
        (if (ConcreteAppendixBTest s).acceptsOn A r = false then (1 : ℝ) else 0))
      ≤ 3 * wordDist A B * (Fintype.card (BCoin s) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc (∑ r : BCoin s,
            ((if (ConcreteAppendixBTest s).acceptsOn B r = false then (1 : ℝ) else 0)
              - (if (ConcreteAppendixBTest s).acceptsOn A r = false then (1 : ℝ) else 0)))
        ≤ ∑ r : BCoin s,
            ((if A r.1 ≠ B r.1 then (1 : ℝ) else 0)
              + (if A r.2.1 ≠ B r.2.1 then (1 : ℝ) else 0)
              + (if A (hWord r.1 r.2.1 r.2.2) ≠ B (hWord r.1 r.2.1 r.2.2) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun r _ => reject_indicator_disagree_bound A B r)
      _ = 3 * wordDist A B * (Fintype.card (BCoin s) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_disagree_fst, sum_disagree_snd, sum_disagree_hWord]; ring
  -- divide by card BCoin
  have hpos : (0 : ℝ) < (Fintype.card (BCoin s) : ℝ) :=
    lt_of_le_of_ne (by positivity) (Ne.symm (card_BCoin_ne s))
  unfold LongCodeTest.rejectProb LongCodeTest.rejectCount
  have hcountB : ((Finset.univ.filter
      (fun r => (ConcreteAppendixBTest s).acceptsOn B r = false)).card : ℝ)
      = ∑ r : BCoin s, (if (ConcreteAppendixBTest s).acceptsOn B r = false
          then (1 : ℝ) else 0) := by exact Finset.natCast_card_filter _ _
  have hcountA : ((Finset.univ.filter
      (fun r => (ConcreteAppendixBTest s).acceptsOn A r = false)).card : ℝ)
      = ∑ r : BCoin s, (if (ConcreteAppendixBTest s).acceptsOn A r = false
          then (1 : ℝ) else 0) := by exact Finset.natCast_card_filter _ _
  rw [show (Fintype.card (ConcreteAppendixBTest s).R : ℝ) = (Fintype.card (BCoin s) : ℝ) from rfl,
    hcountA, hcountB]
  set N := (Fintype.card (BCoin s) : ℝ) with hN
  set SB := ∑ r : BCoin s,
    (if (ConcreteAppendixBTest s).acceptsOn B r = false then (1 : ℝ) else 0) with hSB
  set SA := ∑ r : BCoin s,
    (if (ConcreteAppendixBTest s).acceptsOn A r = false then (1 : ℝ) else 0) with hSA
  -- from `hsum`: `S_B − S_A ≤ 3w·N`
  rw [sub_le_iff_le_add, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
  nlinarith [hsum, hpos]

/-! #### Step 4: the final arithmetic -/

/-- **Step 4 arithmetic**: `99/400 − 3·(Kε/2) ≤ ε` and `K > 0` ⟹ `1/(8(1+3K)) < ε`. -/
theorem B2_case2_arith {K ε : ℝ} (hK : 0 < K)
    (hcomb : (99 : ℝ) / 400 - 3 * (K * ε / 2) ≤ ε) :
    1 / (8 * (1 + 3 * K)) < ε := by
  have hden : (0 : ℝ) < 8 * (1 + 3 * K) := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith [hcomb, hK, sq_nonneg K, sq_nonneg ε, mul_pos hK hK]

/-- **Case 2**: if the surviving dictator coefficient satisfies
`−Â_{i} ≥ 1 − K·ε` (i.e. `A ≈ −χ_{i}`), then `ε` exceeds an absolute constant.  In the
ideal `A = −χ_{i}` the event `f(i)=g(i)=h(i)=−1` has probability `≥ (1−τ)/4` and forces
the test to reject; the discrepancy from `−χ_{i}` lowers this by at most `3·rdist`, giving
`ε ≥ (1−τ)/4 − 3·rdist(A,−χ_{i}) > 1/8 − 3Kε`, hence `ε > 1/(8(1+3K))`.
The proof uses the exact
anti-dictator rejection probability `rejectProb_antiDictator = 99/400 = (1−τ)/4`, the
union bound `rejectProb_ge_of_close`, and the distance identity `wordDist_antiDictator_eq`. -/
theorem B2_case2 {s : ℕ} {A : LongCodeWord s} {i : Fin s → Bool} {K ε : ℝ}
    (hK : 0 < K) (hε : ε = (ConcreteAppendixBTest s).rejectProb A)
    (hneg : 1 - K * ε ≤ - Acoeff A {i}) :
    1 / (8 * (1 + 3 * K)) < ε := by
  -- distance to the anti-dictator `B = antiDictator i`
  have hdist : wordDist A (antiDictator i) = (1 + Acoeff A {i}) / 2 := by
    rw [wordDist_antiDictator_eq, Acoeff_singleton_eq]
    ring
  -- `Acoeff A {i} ≤ Kε − 1`, so `wordDist A B ≤ Kε/2`
  have hAcoeff_le : Acoeff A {i} ≤ K * ε - 1 := by linarith [hneg]
  have hwd_le : wordDist A (antiDictator i) ≤ K * ε / 2 := by
    rw [hdist]; linarith
  -- `ε = rejectProb A ≥ rejectProb B − 3·wordDist A B = 99/400 − 3·wordDist A B`
  have hstep3 := rejectProb_ge_of_close A (antiDictator i)
  rw [rejectProb_antiDictator] at hstep3
  rw [← hε] at hstep3
  -- hence `ε ≥ 99/400 − 3·(Kε/2)`
  have hcomb : (99 : ℝ) / 400 - 3 * (K * ε / 2) ≤ ε := by
    have h3wd : 3 * wordDist A (antiDictator i) ≤ 3 * (K * ε / 2) := by linarith [hwd_le]
    linarith [hstep3, h3wd]
  exact B2_case2_arith hK hcomb

/-- The square-root extraction `Â² ≥ 1−Kε ⟹ Â ≥ 1−Kε ∨ −Â ≥ 1−Kε` (for `1−Kε ∈ [0,1]`),
using `√t ≥ t` on `[0,1]`. -/
theorem sq_ge_split {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : x ^ 2 ≥ t) :
    1 - (1 - t) ≤ x ∨ 1 - (1 - t) ≤ -x := by
  -- |x| ≥ √t ≥ t ; so x ≥ t or -x ≥ t (when x ≥ 0 resp. x < 0)
  have hsqrt_le : Real.sqrt t ≤ |x| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hx
  have ht_le_sqrt : t ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [ht0, ht1]
  have habs : t ≤ |x| := le_trans ht_le_sqrt hsqrt_le
  simp only [show (1:ℝ) - (1 - t) = t by ring]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · left; rw [h] at habs; exact habs
  · right; rw [h] at habs; linarith

/-! ### Proposition B.2 and `LongCodeTestStrongSoundness` -/

/-- The soundness constant `c = min(2/K, 1/(8(1+3K)))` with `K = C'·(C+1)`. -/
noncomputable def c_B2 (K : ℝ) : ℝ := min (2 / K) (1 / (8 * (1 + 3 * K)))

/-! ### The `ε = 0` degenerate case: `ρ = 0` forces an exact dictator

When `ε = 0` the arithmetization gives `E_gh + W = −1`; with `ρ = 0` all Fourier mass sits
on level `1` (`Â_∅ = 0`), so `E_gh = −τ` and `W = −(1−τ)∑Â_{i}³`, forcing `∑Â_{i}² = 1` and
`∑Â_{i}³ = 1`.  Then `∑Â_{i}²(1−Â_{i}) = 0` with each term `≥ 0` pins a single `Â_{i*} = 1`,
i.e. `A` is *exactly* a dictator, so `wordDist = 0` and the far-ness hypothesis forces
`δ = 0`. -/

/-- If `ρ = 0`, every coefficient above level `1` vanishes. -/
theorem Acoeff_eq_zero_of_rho_zero {s : ℕ} {A : LongCodeWord s} (hρ : rho A = 0)
    {α : Finset (Fin s → Bool)} (hα : 1 < α.card) : Acoeff A α = 0 := by
  classical
  unfold rho at hρ
  have hnn : ∀ β ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card),
      0 ≤ (Acoeff A β) ^ 2 := fun β _ => sq_nonneg _
  have hmem : α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
  have hsq : (Acoeff A α) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hρ α hmem
  exact pow_eq_zero_iff (by norm_num) |>.mp hsq

/-- Under folding with `ρ = 0`, every coefficient of degree `≠ 1` vanishes (`Â_∅ = 0` by
folding; degree `> 1` by `ρ = 0`). -/
theorem Acoeff_eq_zero_of_card_ne_one {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) (hρ : rho A = 0) {α : Finset (Fin s → Bool)} (hα : α.card ≠ 1) :
    Acoeff A α = 0 := by
  rcases Nat.lt_or_ge α.card 1 with h0 | h1
  · have : α = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; exact Acoeff_empty_eq_zero hF.1
  · exact Acoeff_eq_zero_of_rho_zero hρ (by omega)

/-- With `ρ = 0`, all the Parseval mass is on level `1`: `∑_{|α|=1} Â_α² = 1`. -/
theorem sum_card_one_sq_eq_one {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) (hρ : rho A = 0) :
    (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
        (Acoeff A α) ^ 2) = 1 := by
  classical
  have hall := sum_Acoeff_sq_eq_one A
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Finset (Fin s → Bool) => α.card = 1) (fun α => (Acoeff A α) ^ 2)] at hall
  have hzero : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ α.card = 1),
      (Acoeff A α) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro α hα
    rw [Acoeff_eq_zero_of_card_ne_one hF hρ (Finset.mem_filter.mp hα).2]; ring
  rw [hzero, add_zero] at hall; exact hall

/-- With `ρ = 0`, `E_gh = −τ`. -/
theorem E_gh_eq_neg_tau {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) (hρ : rho A = 0) : E_gh A = -tau := by
  classical
  unfold E_gh
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Finset (Fin s → Bool) => α.card = 1)
      (fun α => (Acoeff A α) ^ 2 * (-tau) ^ α.card)]
  have hnot : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ α.card = 1),
      (Acoeff A α) ^ 2 * (-tau) ^ α.card) = 0 := by
    apply Finset.sum_eq_zero
    intro α hα
    rw [Acoeff_eq_zero_of_card_ne_one hF hρ (Finset.mem_filter.mp hα).2]; ring
  have hone : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
      (Acoeff A α) ^ 2 * (-tau) ^ α.card)
      = -tau * (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
          (Acoeff A α) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α hα
    rw [(Finset.mem_filter.mp hα).2]; ring
  rw [hnot, add_zero, hone, sum_card_one_sq_eq_one hF hρ, mul_one]

/-- With `ρ = 0`, `W = −(1−τ)·∑_{|α|=1} Â_α³` (each level-1 `Winner_{i} = −Â_{i}(1−τ)`). -/
theorem W_eq_of_rho_zero {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    (hF : Folded ψ A) (hρ : rho A = 0) :
    W A = -(1 - tau) * (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
        (Acoeff A α) ^ 3) := by
  classical
  have hempty : Acoeff A ∅ = 0 := Acoeff_empty_eq_zero hF.1
  have hWdef : W A = ∑ α : Finset (Fin s → Bool), Winner A α * (Acoeff A α) ^ 2 := rfl
  rw [hWdef, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : Finset (Fin s → Bool) => α.card = 1)
      (fun α => Winner A α * (Acoeff A α) ^ 2)]
  have hnot : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => ¬ α.card = 1),
      Winner A α * (Acoeff A α) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro α hα
    rw [Acoeff_eq_zero_of_card_ne_one hF hρ (Finset.mem_filter.mp hα).2]; ring
  have hone : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
      Winner A α * (Acoeff A α) ^ 2)
      = -(1 - tau) * (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
          (Acoeff A α) ^ 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α hα
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hα).2
    subst hi
    rw [Winner_singleton_eq A i hempty]; ring
  rw [hnot, add_zero, hone]

/-- If `∑Â² = 1`, `∑Â³ = 1` over a finset of coefficients each `≤ 1`, then some `Â = 1`.
`∑Â²(1−Â) = 0` with each term `≥ 0` forces every term to `0`, i.e. each `Â ∈ {0,1}`; since
`∑Â² = 1 > 0`, some coefficient is `1`. -/
theorem exists_Acoeff_eq_one_of_sums {s : ℕ} (A : LongCodeWord s)
    (T : Finset (Finset (Fin s → Bool)))
    (h2 : (∑ α ∈ T, (Acoeff A α) ^ 2) = 1) (h3 : (∑ α ∈ T, (Acoeff A α) ^ 3) = 1)
    (hle : ∀ α ∈ T, Acoeff A α ≤ 1) :
    ∃ α ∈ T, Acoeff A α = 1 := by
  classical
  have hdiff : (∑ α ∈ T, ((Acoeff A α) ^ 2 - (Acoeff A α) ^ 3)) = 0 := by
    rw [Finset.sum_sub_distrib, h2, h3]; ring
  have hnn : ∀ α ∈ T, 0 ≤ (Acoeff A α) ^ 2 - (Acoeff A α) ^ 3 := by
    intro α hα
    rw [show (Acoeff A α) ^ 2 - (Acoeff A α) ^ 3
        = (Acoeff A α) ^ 2 * (1 - Acoeff A α) from by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith [hle α hα])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff
  by_contra hc
  push Not at hc
  have hall0 : ∀ α ∈ T, (Acoeff A α) ^ 2 = 0 := by
    intro α hα
    have h' : (Acoeff A α) ^ 2 * (1 - Acoeff A α) = 0 := by
      rw [show (Acoeff A α) ^ 2 * (1 - Acoeff A α)
          = (Acoeff A α) ^ 2 - (Acoeff A α) ^ 3 from by ring]
      exact hzero α hα
    rcases mul_eq_zero.mp h' with h | h
    · exact h
    · exact absurd (by linarith [h] : Acoeff A α = 1) (hc α hα)
  rw [Finset.sum_eq_zero hall0] at h2; norm_num at h2

/-- **The small-`ε` dictatorship case analysis**.  In the regime
`1 − Kε > 0` (`K := C'·(C_B3+1)`), the bound `c_B2 K · δ ≤ ε` holds.
Proof: for `ε > 0`, take
`ν := (C_B3+1)ε − ρ ≥ ε > 0`, so `1 − C'(ρ+ν) = 1 − Kε > 0`; `exists_sat_near_dictator`
gives a satisfying `i` with `Â_{i}² ≥ 1 − Kε`; `sq_ge_split` splits into
`Â_{i} ≥ 1 − Kε` (run `B2_case1`: `Kε ≥ 2δ`, and `c_B2 ≤ 2/K`) or `−Â_{i} ≥ 1 − Kε`
(run `B2_case2`: `ε > 1/(8(1+3K))`, and `c_B2 ≤ that`, with `δ ≤ 1`).
For `ε = 0`: `ρ = 0`, so `Â_{i}² = 1` for some satisfying `i`, then `Â_{i} = 1` (else
`B2_case2` gives `ε > 0`), so `wordDist = 0` and far-ness gives `δ = 0`. -/
theorem dictatorship_smallcase {s : ℕ} {ψ : LongCodeInput s} {A : LongCodeWord s}
    {C' : ℝ} (hC'pos : 0 < C')
    (hfkn : ∀ {s : ℕ} (A : LongCodeWord s) (ρ : ℝ), 0 < ρ →
      (∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
        (Acoeff A α) ^ 2) < ρ →
      (Acoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
        ∃ i : Fin s → Bool, (Acoeff A {i}) ^ 2 ≥ 1 - C' * ρ)
    (hF : Folded ψ A) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hfar : ∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a))
    (hbig : 0 < 1 - C' * (C_B3 + 1) * (ConcreteAppendixBTest s).rejectProb A)
    (hB3 : rho A ≤ C_B3 * (ConcreteAppendixBTest s).rejectProb A)
    (hcpos : 0 < c_B2 (C' * (C_B3 + 1)))
    (hc_le1 : c_B2 (C' * (C_B3 + 1)) ≤ 2 / (C' * (C_B3 + 1)))
    (hc_le2 : c_B2 (C' * (C_B3 + 1)) ≤ 1 / (8 * (1 + 3 * (C' * (C_B3 + 1))))) :
    c_B2 (C' * (C_B3 + 1)) * δ ≤ (ConcreteAppendixBTest s).rejectProb A := by
  set ε := (ConcreteAppendixBTest s).rejectProb A with hε
  set K : ℝ := C' * (C_B3 + 1) with hKdef
  have hKpos : 0 < K := by rw [hKdef]; apply mul_pos hC'pos; linarith [C_B3_pos]
  have hεnn : 0 ≤ ε := by rw [hε]; exact LongCodeTest.rejectProb_nonneg _ _
  have hbig' : 0 < 1 - K * ε := by rw [hKdef]; rw [show C' * (C_B3 + 1) * ε = C' * (C_B3 + 1) * ε from rfl]; exact hbig
  rcases eq_or_lt_of_le hεnn with hε0 | hεpos
  · -- ε = 0 (degenerate): ρ = 0 forces an exact dictator, so far-ness gives δ = 0.
    have hρ0 : rho A = 0 := by
      have hle0 : rho A ≤ 0 := by rw [← hε0] at hB3; simpa using hB3
      linarith [rho_nonneg A]
    -- E_gh + W = −1 from the arithmetization at ε = 0
    have harith := accept_arith A hF
    rw [← hε] at harith
    have hEW : E_gh A + W A = -1 := by rw [← hε0] at harith; linarith [harith]
    have hEgh : E_gh A = -tau := E_gh_eq_neg_tau hF hρ0
    have hW := W_eq_of_rho_zero hF hρ0
    have h2 : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
        (Acoeff A α) ^ 2) = 1 := sum_card_one_sq_eq_one hF hρ0
    -- −τ + −(1−τ)·S₃ = −1  ⟹  S₃ = 1
    have h3 : (∑ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
        (Acoeff A α) ^ 3) = 1 := by
      have hne : -(1 - tau) ≠ 0 :=
        neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt tau_lt_one).symm)
      have hkey : -(1 - tau) * (∑ α ∈ Finset.univ.filter
          (fun α : Finset (Fin s → Bool) => α.card = 1), (Acoeff A α) ^ 3)
          = -(1 - tau) * 1 := by
        rw [mul_one]
        have h := hEW; rw [hEgh, hW] at h; linarith [h]
      exact mul_left_cancel₀ hne hkey
    -- some level-1 coefficient is exactly 1 ⟹ A is an exact dictator
    have hle : ∀ α ∈ Finset.univ.filter (fun α : Finset (Fin s → Bool) => α.card = 1),
        Acoeff A α ≤ 1 := by
      intro α _; nlinarith [Acoeff_sq_le_one A α, sq_nonneg (Acoeff A α - 1)]
    obtain ⟨α, hαmem, hα1⟩ := exists_Acoeff_eq_one_of_sums A _ h2 h3 hle
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hαmem).2
    subst hi
    have hwd : wordDist A (Acode i) = 0 := by
      have hb := Acoeff_singleton_eq A i; rw [hα1] at hb; linarith
    have hψi : ψ i = true := by
      by_contra hcψ
      have hψf : ψ i = false := Bool.not_eq_true _ ▸ hcψ
      have hz : Acoeff A {i} = 0 :=
        Acoeff_eq_zero_of_foldedPsi_incompat hF.2 (Finset.mem_singleton_self i) hψf
      rw [hz] at hα1; norm_num at hα1
    have hδ0 : δ ≤ 0 := by have := hfar i hψi; rw [hwd] at this; linarith
    rw [← hε0]
    have := mul_le_mul_of_nonneg_left hδ0 (le_of_lt hcpos)
    simpa using this
  · -- ε > 0 : the dictatorship case analysis
    -- ν := (C_B3+1)ε − ρ ≥ ε > 0
    set ν : ℝ := (C_B3 + 1) * ε - rho A with hνdef
    have hνpos : 0 < ν := by rw [hνdef]; nlinarith [hB3, hεpos]
    have htarget : (1 : ℝ) - C' * (rho A + ν) = 1 - K * ε := by
      rw [hνdef, hKdef]; ring
    have hposν : 0 < 1 - C' * (rho A + ν) := by rw [htarget]; exact hbig'
    obtain ⟨i, hψi, hi⟩ := exists_sat_near_dictator hC'pos hfkn hF hνpos hposν
    rw [htarget] at hi   -- Â_{i}² ≥ 1 − Kε
    -- split on the sign of Â_{i}
    have ht0 : (0:ℝ) ≤ 1 - K * ε := le_of_lt hbig'
    have ht1 : 1 - K * ε ≤ 1 := by nlinarith [mul_nonneg hKpos.le hεnn]
    rcases sq_ge_split ht0 ht1 hi with hpos | hneg
    · -- Â_{i} ≥ 1 − Kε : Case 1
      simp only [show (1:ℝ) - (1 - (1 - K*ε)) = 1 - K*ε by ring] at hpos
      have hcase1 := B2_case1 i hψi hfar (by linarith [hpos] : 1 - K * ε ≤ Acoeff A {i})
      -- Kε ≥ 2δ ⟹ ε ≥ (2/K)δ ≥ c_B2·δ
      have : (2 / K) * δ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]; nlinarith [hcase1]
      calc c_B2 K * δ ≤ (2 / K) * δ := by nlinarith [hc_le1, hδ]
        _ ≤ ε := this
    · -- −Â_{i} ≥ 1 − Kε : Case 2
      simp only [show (1:ℝ) - (1 - (1 - K*ε)) = 1 - K*ε by ring] at hneg
      have hcase2 := B2_case2 (i := i) hKpos hε (by linarith [hneg] : 1 - K * ε ≤ - Acoeff A {i})
      -- ε > 1/(8(1+3K)) ≥ c_B2 ≥ c_B2·δ
      calc c_B2 K * δ ≤ c_B2 K * 1 := by nlinarith [hcpos, hδ1, hδ]
        _ = c_B2 K := by ring
        _ ≤ 1 / (8 * (1 + 3 * K)) := hc_le2
        _ ≤ ε := le_of_lt hcase2

/-! ### Proposition B.2 (Soundness)

Given the FKN statement, the concrete Appendix-B test satisfies `LongCodeTestStrongSoundness`
with constant `c_B2 (C'·(C_B3+1))`: a folded `A` that is `δ`-far (`δ ≤ 1`) from
every satisfying dictator is rejected with probability `≥ c·δ`.

The proof combines `prop_B3` (`ρ ≤ Cε`),
`exists_sat_near_dictator` (FKN + folding ⟹ a satisfying near-dictator), `sq_ge_split`
(the `Â² ≥ 1−Kε` sign dichotomy), `B2_case1` (the close case), and `B2_case2` (the
anti-dictator case). -/

/-- The Appendix-B strong-soundness constant `c_B2 (C'·(C_B3+1))`, where `C'` is the constant
chosen from the FKN theorem. It does not depend on the dimension `s`. -/
noncomputable def appendixBStrongSoundnessConstant (hFKN : FKN_FirstTwoLevels) : ℝ :=
  c_B2 (hFKN.choose * (C_B3 + 1))

/-- Positivity of the explicit Appendix-B strong-soundness constant. -/
theorem appendixBStrongSoundnessConstant_pos (hFKN : FKN_FirstTwoLevels) :
    0 < appendixBStrongSoundnessConstant hFKN := by
  unfold appendixBStrongSoundnessConstant c_B2
  have hC'pos : 0 < hFKN.choose := hFKN.choose_spec.1
  have hKpos : 0 < hFKN.choose * (C_B3 + 1) := by
    apply mul_pos hC'pos
    linarith [C_B3_pos]
  apply lt_min
  · exact div_pos (by norm_num) hKpos
  · apply div_pos (by norm_num)
    nlinarith [hKpos]

/-- **Proposition B.2 with the explicit constant.**  This is the same soundness
statement as `ConcreteAppendixBTest_strongSoundness`, but with the constant
chosen once from `hFKN`, not separately for every dimension `s`. -/
theorem ConcreteAppendixBTest_strongSoundness_explicit {s : ℕ}
    (hFKN : FKN_FirstTwoLevels) :
    ∀ (ψ : LongCodeInput s) (A : LongCodeWord s), Folded ψ A →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a)) →
        appendixBStrongSoundnessConstant hFKN * δ ≤
          (ConcreteAppendixBTest s).rejectProb A := by
  let C' : ℝ := hFKN.choose
  have hC'pos : 0 < C' := hFKN.choose_spec.1
  have hfkn : ∀ {s : ℕ} (A : LongCodeWord s) (ρ : ℝ), 0 < ρ →
      (∑ α ∈ (Finset.univ.filter (fun α : Finset (Fin s → Bool) => 1 < α.card)),
        (Acoeff A α) ^ 2) < ρ →
      (Acoeff A ∅) ^ 2 ≥ 1 - C' * ρ ∨
        ∃ i : Fin s → Bool, (Acoeff A {i}) ^ 2 ≥ 1 - C' * ρ :=
    hFKN.choose_spec.2
  set K : ℝ := C' * (C_B3 + 1) with hKdef
  have hKpos : 0 < K := by
    apply mul_pos hC'pos; linarith [C_B3_pos]
  have hconst : appendixBStrongSoundnessConstant hFKN = c_B2 K := by
    unfold appendixBStrongSoundnessConstant
    rw [hKdef]
  intro ψ A hF δ hδ hδ1 hfar
  rw [hconst]
  set ε := (ConcreteAppendixBTest s).rejectProb A with hε
  have hεnn : 0 ≤ ε := by rw [hε]; exact LongCodeTest.rejectProb_nonneg _ _
  have hB3 := prop_B3 A hF        -- rho A ≤ C_B3 · ε
  -- `c_B2 K ≤ 2/K` and `c_B2 K ≤ 1/(8(1+3K))`
  have hc_le1 : c_B2 K ≤ 2 / K := min_le_left _ _
  have hc_le2 : c_B2 K ≤ 1 / (8 * (1 + 3 * K)) := min_le_right _ _
  have hcpos : 0 < c_B2 K := by
    unfold c_B2; apply lt_min (by positivity)
    apply div_pos (by norm_num); nlinarith [hKpos]
  -- Regime split on whether the FKN target `1 − Kε` is positive.
  by_cases hbig : 1 - K * ε ≤ 0
  · -- Large ε: `Kε ≥ 1`, so `ε ≥ 1/K`.  With `δ ≤ 1` and
    -- `c_B2 ≤ 1/(8(1+3K)) ≤ 1/K ≤ ε`, get `c_B2·δ ≤ c_B2 ≤ ε`.
    have hKe : 1 ≤ K * ε := by linarith
    have hεlb : 1 / K ≤ ε := by rw [div_le_iff₀ hKpos]; nlinarith [hKe]
    have hsmall : (1 : ℝ) / (8 * (1 + 3 * K)) ≤ 1 / K := by
      apply div_le_div_of_nonneg_left (by norm_num) hKpos; nlinarith [hKpos]
    have hcε : c_B2 K ≤ ε := le_trans (le_trans hc_le2 hsmall) hεlb
    calc c_B2 K * δ ≤ c_B2 K * 1 := by nlinarith [hcpos, hδ1, hδ]
      _ = c_B2 K := by ring
      _ ≤ ε := hcε
  · -- Small ε: extract a satisfying near-dictator and run Case 1 / Case 2.
    push Not at hbig
    exact dictatorship_smallcase hC'pos hfkn hF hδ hδ1 hfar hbig hB3 hcpos hc_le1 hc_le2

/-- **Proposition B.2 (Soundness)**, in existential form: for each `s` there is a constant
`c > 0` such that every folded word `δ`-far (`0 ≤ δ ≤ 1`) from all satisfying dictators is
rejected with probability at least `c·δ`. -/
theorem ConcreteAppendixBTest_strongSoundness {s : ℕ} (hFKN : FKN_FirstTwoLevels) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : LongCodeInput s) (A : LongCodeWord s), Folded ψ A →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin s → Bool, ψ a = true → δ ≤ wordDist A (Acode a)) →
        c * δ ≤ (ConcreteAppendixBTest s).rejectProb A :=
  ⟨appendixBStrongSoundnessConstant hFKN,
    appendixBStrongSoundnessConstant_pos hFKN,
    ConcreteAppendixBTest_strongSoundness_explicit hFKN⟩

end LongCode
end
end PCP.Dinur
