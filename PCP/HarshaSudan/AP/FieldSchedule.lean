import PCP.HarshaSudan.BinaryField.PrimitiveExistence
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PCP.HarshaSudan

open Polynomial

/-- The exact ceiling-division step between Polishchuk--Spielman Proposition 17 and
Harsha--Sudan Proposition 23. For a positive block count `mm`, round the least binary routing
dimension for capacity `C*n` up to a multiple `mm*e`. The resulting dimension still has the
required capacity, lies above the unrounded ceiling, and is strictly less than that ceiling plus
`mm`.

In `lemma4`, setting `n' = mm*e` makes `mm ∣ n'` hold definitionally before the reduction of
Proposition 23 is applied. The strict upper bound
records the entire padding cost used later in the randomness estimate. -/
theorem exists_routeBlockExponent (C n mm : ℕ) (hC : 0 < C) (hn : 2 ≤ n)
    (hmm : 0 < mm) :
    ∃ e : ℕ, 0 < e ∧ Nat.clog 2 (C * n) ≤ mm * e ∧ C * n ≤ 2 ^ (mm * e) ∧
      mm * e < Nat.clog 2 (C * n) + mm := by
  let L := Nat.clog 2 (C * n)
  let e := (L + (mm - 1)) / mm
  have htarget : 1 < C * n := by
    nlinarith
  have hLpos : 0 < L := by
    exact Nat.clog_pos (by norm_num) htarget
  have hdiv : mm * ((L + (mm - 1)) / mm) + (L + (mm - 1)) % mm =
      L + (mm - 1) := Nat.div_add_mod _ _
  have hmod : (L + (mm - 1)) % mm < mm := Nat.mod_lt _ hmm
  have hepos : 0 < e := by
    dsimp [e]
    apply Nat.div_pos
    · omega
    · exact hmm
  have hLle : L ≤ mm * e := by
    dsimp [e]
    omega
  have hroute_lt : mm * e < L + mm := by
    dsimp [e]
    omega
  have hbase : C * n ≤ 2 ^ L := by
    exact Nat.le_pow_clog (by norm_num) _
  have hpow : 2 ^ L ≤ 2 ^ (mm * e) :=
    Nat.pow_le_pow_right (by norm_num) hLle
  exact ⟨e, hepos, hLle, hbase.trans hpow, hroute_lt⟩

/-- The primitive-order endpoint needed by Proposition 23. Suppose the padded routing dimension
`mm*e` is below `L+mm`, the block count is at most `L`, and one block contains at least
`2*clog₂ L` bits. Once `L ≥ 16`, a primitive element of `GF(2^e)` has enough order for all
`5*mm*e` layers:

`5*mm*e < 2^e-1`.

The proof is the paper's exact comparison: `mm*e < 2L`, while
`2^e ≥ 2^(2*clog₂ L) ≥ L² > 10L+1`. This theorem is used for the rounded `mm(n)` choice in
`lemma4`. -/
theorem primitiveMargin_of_routeBounds {L mm e : ℕ} (hL : 16 ≤ L)
    (hroute : mm * e < L + mm) (hmm : mm ≤ L)
    (he : 2 * Nat.clog 2 L ≤ e) :
    5 * (mm * e) < 2 ^ e - 1 := by
  let t := Nat.clog 2 L
  have hLpow : L ≤ 2 ^ t := by
    exact Nat.le_pow_clog (by norm_num) _
  have hsquare : L ^ 2 ≤ 2 ^ (2 * t) := by
    calc
      L ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left hLpow 2
      _ = 2 ^ (2 * t) := by rw [← pow_mul]; congr 1; omega
  have hpow : 2 ^ (2 * t) ≤ 2 ^ e :=
    Nat.pow_le_pow_right (by norm_num) he
  have hroute2 : mm * e < 2 * L := by omega
  have hsmall : 5 * (mm * e) + 1 < L ^ 2 := by
    nlinarith
  have hfinal : 5 * (mm * e) + 1 < 2 ^ e :=
    lt_of_lt_of_le hsmall (hsquare.trans hpow)
  omega

/-- The exact cardinality of the outer characteristic-two field used in Lemma 4. If `p` is a
degree-`e` irreducible modulus over `GF(2)`, then the degree-`u` finite extension of
`AdjoinRoot p` has `2^(e*u)` elements. In particular its binary tape degree is definitionally a
multiple of the inner degree `e`, so the canonical algebra map supplies the field embedding that
cardinality alone could not provide. -/
theorem natCard_adjoinRootExtension (e u : ℕ) [NeZero u]
    (p : Polynomial (ZMod 2)) [Fact (Irreducible p)] [CharP (AdjoinRoot p) 2]
    (hpmonic : p.Monic) (hpdeg : p.natDegree = e) :
    Nat.card (FiniteField.Extension (AdjoinRoot p) 2 u) = 2 ^ (e * u) := by
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  let : Fintype (AdjoinRoot p) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  have hcardRoot : Nat.card (AdjoinRoot p) = 2 ^ e := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
    simp [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim, hpdeg]
  rw [FiniteField.natCard_extension, hcardRoot, pow_mul]

/-- The outer-field evaluation points required by the direct Proposition 30 construction.
The primitive-order margin for the `mm * e` routing dimension already implies that `mm + 4`
distinct points fit in every positive-degree extension of the inner field.  The returned carrier
is the finite extension itself, so the reduction can use its canonical algebra map rather than a
cardinality-only surrogate embedding. -/
theorem exists_outerEvaluationPoints_of_primitiveMargin (mm e u : ℕ)
    (hmm : 0 < mm) (he : 0 < e) [NeZero u]
    (p : Polynomial (ZMod 2)) [Fact (Irreducible p)] [CharP (AdjoinRoot p) 2]
    (hpmonic : p.Monic) (hpdeg : p.natDegree = e)
    (hprimitive : 5 * (mm * e) < 2 ^ e - 1) :
    ∃ fs : Fin (mm + 4) → FiniteField.Extension (AdjoinRoot p) 2 u,
      Function.Injective fs ∧
        Nat.card (FiniteField.Extension (AdjoinRoot p) 2 u) = 2 ^ (e * u) := by
  let F := FiniteField.Extension (AdjoinRoot p) 2 u
  let : Fintype F := Fintype.ofFinite F
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  let : Fintype (AdjoinRoot p) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  have hu : 0 < u := NeZero.pos u
  have hwidthRoute : mm + 4 ≤ 5 * (mm * e) := by
    nlinarith
  have hrouteInner : 5 * (mm * e) ≤ 2 ^ e := by
    omega
  have heu : e ≤ e * u := by
    nlinarith
  have hwidth : mm + 4 ≤ 2 ^ (e * u) :=
    hwidthRoute.trans (hrouteInner.trans
      (Nat.pow_le_pow_right (by norm_num) heu))
  have hcard : Nat.card F = 2 ^ (e * u) :=
    natCard_adjoinRootExtension e u p hpmonic hpdeg
  have hfit : Fintype.card (Fin (mm + 4)) ≤ Fintype.card F := by
    calc
      Fintype.card (Fin (mm + 4)) = mm + 4 := by simp
      _ ≤ 2 ^ (e * u) := hwidth
      _ = Fintype.card F := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨fs⟩ : Nonempty (Fin (mm + 4) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (α := Fin (mm + 4)) (β := F) hfit
  exact ⟨fs, fs.injective, hcard⟩

/-- Four distinct nonzero field tags, as required by the color arithmetization in Lemma 10.
Any finite field with at least five elements has at least four units; embedding `Fin 4` into its
unit group supplies injectivity and makes the two explicitly constrained tags nonzero. -/
theorem exists_fourNonzeroTags (F : Type) [Field F] [Fintype F]
    (hcard : 5 ≤ Fintype.card F) :
    ∃ tag : Fin 4 → F, Function.Injective tag ∧ tag 0 ≠ 0 ∧ tag 1 ≠ 0 := by
  classical
  let : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hUnits : Fintype.card (Fin 4) ≤ Fintype.card Fˣ := by
    calc
      Fintype.card (Fin 4) = 4 := by simp
      _ ≤ Nat.card F - 1 := by rw [Nat.card_eq_fintype_card]; omega
      _ = Nat.card Fˣ := (Nat.card_units F).symm
      _ = Fintype.card Fˣ := Nat.card_eq_fintype_card
  obtain ⟨tagUnits⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := Fˣ) hUnits
  let tag : Fin 4 → F := fun i => (tagUnits i : F)
  have htag : Function.Injective tag :=
    Units.val_injective.comp tagUnits.injective
  exact ⟨tag, htag, Units.ne_zero (tagUnits 0), Units.ne_zero (tagUnits 1)⟩

/-- For every fixed block scale, the square of `scale * clog₂ L` is eventually at most `L`.
This is the rounding margin that keeps the block exponent within one bit of
`scale * clog₂ L`, rather than losing a factor of two in the exponent of the inner-field size. -/
theorem exists_eventual_clogSquareBound (scale : ℕ) (hscale : 0 < scale) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → (scale * Nat.clog 2 L) ^ 2 ≤ L := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 ^ 2 / (4 * (scale : ℝ) ^ 2)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlogSqReal := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hc
  have hlogSqNat : ∀ᶠ L : ℕ in Filter.atTop,
      |Real.log (L : ℝ) ^ 2| ≤ c * |(L : ℝ)| :=
    tendsto_natCast_atTop_atTop.eventually hlogSqReal
  have hlarge : ∀ᶠ L : ℕ in Filter.atTop, 2 ≤ L :=
    Filter.eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlogSqNat.and hlarge)
  refine ⟨N, fun L hL => ?_⟩
  obtain ⟨hlogSq, hL2⟩ := hN L hL
  have hlognonneg : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hlog2le : Real.log 2 ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hL2)
  have hclog : (Nat.clog 2 L : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 + 1 := by
    set M : ℕ := Nat.clog 2 L with hM
    have key : ((M : ℝ) - 1) * Real.log 2 ≤ Real.log (L : ℝ) := by
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0]
        push_cast
        nlinarith [hlognonneg]
      · have hlt : 2 ^ (M - 1) < L :=
          Nat.pow_pred_clog_lt_self 2 (x := L) (by omega)
        have hltR : (2 : ℝ) ^ (M - 1) < (L : ℝ) := by
          exact_mod_cast hlt
        have hle : Real.log ((2 : ℝ) ^ (M - 1)) ≤ Real.log (L : ℝ) :=
          Real.log_le_log (by positivity) hltR.le
        rw [Real.log_pow] at hle
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
          ring
        rwa [hcast] at hle
    rw [div_add' _ _ _ (ne_of_gt hlog2), le_div_iff₀ hlog2]
    nlinarith
  have hratio : (1 : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    simpa using hlog2le
  have hclog' : (Nat.clog 2 L : ℝ) ≤ 2 * Real.log (L : ℝ) / Real.log 2 := by
    calc
      (Nat.clog 2 L : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 + 1 := hclog
      _ ≤ 2 * Real.log (L : ℝ) / Real.log 2 := by
        rw [show 2 * Real.log (L : ℝ) / Real.log 2 =
          2 * (Real.log (L : ℝ) / Real.log 2) by ring]
        linarith
  have hscaleR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hmul : (scale : ℝ) * (Nat.clog 2 L : ℝ) ≤
      (scale : ℝ) * (2 * Real.log (L : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hclog' hscaleR.le
  have hleft : 0 ≤ (scale : ℝ) * (Nat.clog 2 L : ℝ) := by positivity
  have hright : 0 ≤ (scale : ℝ) * (2 * Real.log (L : ℝ) / Real.log 2) := by
    positivity
  have hsquare : ((scale : ℝ) * (Nat.clog 2 L : ℝ)) ^ 2 ≤
      ((scale : ℝ) * (2 * Real.log (L : ℝ) / Real.log 2)) ^ 2 := by
    nlinarith
  have hlogSq' : Real.log (L : ℝ) ^ 2 ≤ c * (L : ℝ) := by
    simpa [abs_of_nonneg (show 0 ≤ Real.log (L : ℝ) ^ 2 by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) by positivity)] using hlogSq
  have hresult : ((scale : ℝ) * (Nat.clog 2 L : ℝ)) ^ 2 ≤ (L : ℝ) := by
    calc
      ((scale : ℝ) * (Nat.clog 2 L : ℝ)) ^ 2 ≤
          ((scale : ℝ) * (2 * Real.log (L : ℝ) / Real.log 2)) ^ 2 := hsquare
      _ = (4 * (scale : ℝ) ^ 2 / Real.log 2 ^ 2) * Real.log (L : ℝ) ^ 2 := by
        field_simp
        ring
      _ ≤ (4 * (scale : ℝ) ^ 2 / Real.log 2 ^ 2) * (c * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogSq' (by positivity)
      _ = (L : ℝ) := by
        dsimp [c]
        field_simp
  exact_mod_cast hresult

/-- The paper's integer block schedule for Proposition 23. Put
`L=clog₂(C*n)`, `t=clog₂ L`, and choose the AP dimension

`mm = floor(L/(s*t))`

for a fixed scale constant `s≥2`. Once `s*t≤L`, this dimension is positive and the exact ceiling
exponent from `exists_routeBlockExponent` has at least `s*t` bits per block. Consequently the
chosen routing dimension `n'=mm*e` has the required circuit capacity, less than `mm` bits of
padding, and a primitive element of `GF(2^e)` has order exceeding all `5n'` routing layers.

This is the rounded natural-number version of the choice
`m≈epsilon*log n/loglog n` in the proof of Lemma 4. It is used directly by `lemma4`; the
remaining asymptotic obligation is precisely that the fixed multiple `s*clog₂ L` is eventually
at most `L`. -/
theorem exists_routeBlockSchedule (C n s : ℕ) (hC : 0 < C) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hL : 16 ≤ Nat.clog 2 (C * n))
    (hfit : 2 * (s * Nat.clog 2 (Nat.clog 2 (C * n))) ≤ Nat.clog 2 (C * n))
    (hfitSquare : (s * Nat.clog 2 (Nat.clog 2 (C * n))) ^ 2 ≤
      Nat.clog 2 (C * n)) :
    ∃ mm e : ℕ,
      mm = Nat.clog 2 (C * n) / (s * Nat.clog 2 (Nat.clog 2 (C * n))) ∧
      0 < mm ∧ 0 < e ∧ Nat.clog 2 (C * n) ≤ mm * e ∧
      C * n ≤ 2 ^ (mm * e) ∧ mm * e < Nat.clog 2 (C * n) + mm ∧
      s * Nat.clog 2 (Nat.clog 2 (C * n)) ≤ e ∧
      e ≤ s * Nat.clog 2 (Nat.clog 2 (C * n)) + 1 ∧
      5 * (mm * e) < 2 ^ e - 1 := by
  let L := Nat.clog 2 (C * n)
  let t := Nat.clog 2 L
  let mm := L / (s * t)
  have ht : 0 < t := by
    exact Nat.clog_pos (by omega) (by omega)
  have hst : 0 < s * t := Nat.mul_pos (by omega) ht
  have hfit' : 2 * (s * t) ≤ L := by
    simpa [L, t] using hfit
  have hfitSquare' : (s * t) ^ 2 ≤ L := by
    simpa [L, t] using hfitSquare
  have hfitOne : s * t ≤ L := by omega
  have hmm : 0 < mm := by
    dsimp [mm]
    exact Nat.div_pos hfitOne hst
  have hmmL : mm ≤ L := by
    dsimp [mm]
    exact Nat.div_le_self _ _
  have hscaleBlocks : mm * (s * t) ≤ L := by
    dsimp [mm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨e, hepos, hLroute, hcapacity, hroute⟩ :=
    exists_routeBlockExponent C n mm hC hn hmm
  have heScale : s * t ≤ e := by
    exact Nat.le_of_mul_le_mul_left (hscaleBlocks.trans hLroute) hmm
  have hstmm : s * t ≤ mm := by
    dsimp [mm]
    exact (Nat.le_div_iff_mul_le hst).2 (by simpa [pow_two] using hfitSquare')
  have hdiv : (s * t) * (L / (s * t)) + L % (s * t) = L :=
    Nat.div_add_mod L (s * t)
  have hrem : L % (s * t) < s * t := Nat.mod_lt L hst
  have heUpper : e ≤ s * t + 1 := by
    rw [← show mm = L / (s * t) from rfl] at hdiv
    nlinarith
  have he : 2 * t ≤ e := (Nat.mul_le_mul_right t hs).trans heScale
  have hprimitive : 5 * (mm * e) < 2 ^ e - 1 :=
    primitiveMargin_of_routeBounds hL hroute hmmL he
  exact ⟨mm, e, rfl, hmm, hepos, hLroute, hcapacity, hroute, heScale, heUpper,
    hprimitive⟩

/-- The eventual form of the paper's Proposition 23 routing schedule. For every fixed scale
constant `s≥2`, all sufficiently large SAT lengths admit the exact block count and exponent from
`exists_routeBlockSchedule`.

The only asymptotic input is `log L=o(L)`, used to prove
`s*clog₂ L≤L` for `L=clog₂(C*n)`. The final power-of-two threshold then ensures both this estimate
and `L≥16`. Thus the conclusion retains the exact floor defining `mm`, the routing-capacity and
padding bounds, and the primitive-order bound needed by the next field-construction step in
`lemma4`. -/
theorem exists_eventual_routeBlockSchedule (C s : ℕ) (hC : 0 < C) (hs : 2 ≤ s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ mm e : ℕ,
        mm = Nat.clog 2 (C * n) / (s * Nat.clog 2 (Nat.clog 2 (C * n))) ∧
        2 ≤ n ∧ 16 ≤ Nat.clog 2 (C * n) ∧ 0 < mm ∧ 0 < e ∧
        Nat.clog 2 (C * n) ≤ mm * e ∧
        C * n ≤ 2 ^ (mm * e) ∧ mm * e < Nat.clog 2 (C * n) + mm ∧
        s * Nat.clog 2 (Nat.clog 2 (C * n)) ≤ e ∧
        e ≤ s * Nat.clog 2 (Nat.clog 2 (C * n)) + 1 ∧
        5 * (mm * e) < 2 ^ e - 1 := by
  have hspos : 0 < s := by omega
  obtain ⟨NSquare, hSquare⟩ := exists_eventual_clogSquareBound s hspos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let w : ℕ := 2 * s
  have hwpos : 0 < w := by dsimp [w]; positivity
  let c : ℝ := Real.log 2 / (2 * w)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlogReal := Real.isLittleO_log_id_atTop.bound hc
  have hlogNat : ∀ᶠ L : ℕ in Filter.atTop,
      |Real.log (L : ℝ)| ≤ c * |(L : ℝ)| :=
    tendsto_natCast_atTop_atTop.eventually hlogReal
  have hlarge : ∀ᶠ L : ℕ in Filter.atTop, max 2 (2 * w) ≤ L :=
    Filter.eventually_ge_atTop (max 2 (2 * w))
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.mp (hlogNat.and hlarge)
  have hfitLarge : ∀ L : ℕ, NL ≤ L → w * Nat.clog 2 L ≤ L := by
    intro L hL
    obtain ⟨hlog, hlargeL⟩ := hNL L hL
    have hL2 : 2 ≤ L := (Nat.le_max_left _ _).trans hlargeL
    have hLw : 2 * w ≤ L := (Nat.le_max_right _ _).trans hlargeL
    have hlognonneg : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    have hlog' : Real.log (L : ℝ) ≤ c * (L : ℝ) := by
      simpa [abs_of_nonneg hlognonneg,
        abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) by positivity)] using hlog
    have hclog : (Nat.clog 2 L : ℝ) ≤ Real.log (L : ℝ) / Real.log 2 + 1 := by
      set M : ℕ := Nat.clog 2 L with hM
      have key : ((M : ℝ) - 1) * Real.log 2 ≤ Real.log (L : ℝ) := by
        rcases Nat.eq_zero_or_pos M with hM0 | hMpos
        · rw [hM0]
          push_cast
          nlinarith [hlognonneg]
        · have hlt : 2 ^ (M - 1) < L :=
            Nat.pow_pred_clog_lt_self 2 (x := L) (by omega)
          have hltR : (2 : ℝ) ^ (M - 1) < (L : ℝ) := by
            exact_mod_cast hlt
          have hle : Real.log ((2 : ℝ) ^ (M - 1)) ≤ Real.log (L : ℝ) :=
            Real.log_le_log (by positivity) hltR.le
          rw [Real.log_pow] at hle
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
            ring
          rwa [hcast] at hle
      rw [div_add' _ _ _ (ne_of_gt hlog2), le_div_iff₀ hlog2]
      nlinarith
    have hwR : (0 : ℝ) < w := by exact_mod_cast hwpos
    have hfirst : (w : ℝ) * (Real.log (L : ℝ) / Real.log 2) ≤ (L : ℝ) / 2 := by
      dsimp [c] at hlog'
      have hmul := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg w)
      calc
        (w : ℝ) * (Real.log (L : ℝ) / Real.log 2)
            = (w : ℝ) * Real.log (L : ℝ) / Real.log 2 := by ring
        _ ≤ ((w : ℝ) * (Real.log 2 / (2 * (w : ℝ)) * (L : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_right hmul hlog2.le
        _ = (L : ℝ) / 2 := by field_simp
    have hsecond : (w : ℝ) ≤ (L : ℝ) / 2 := by
      have hLwR : (2 : ℝ) * (w : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLw
      linarith
    have hresult : (w : ℝ) * (Nat.clog 2 L : ℝ) ≤ (L : ℝ) := by
      calc
        (w : ℝ) * (Nat.clog 2 L : ℝ)
            ≤ (w : ℝ) * (Real.log (L : ℝ) / Real.log 2 + 1) :=
              mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg w)
        _ ≤ (L : ℝ) := by
          rw [mul_add, mul_one]
          linarith
    exact_mod_cast hresult
  let K := max 16 (max NL NSquare)
  let N := 2 ^ K
  refine ⟨N, fun n hn => ?_⟩
  have hK16 : 16 ≤ K := Nat.le_max_left _ _
  have hKNL : NL ≤ K := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hKSquare : NSquare ≤ K :=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hN2 : 2 ≤ N := by
    dsimp [N]
    exact (show 2 ≤ 2 ^ 16 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) hK16)
  have hn2 : 2 ≤ n := hN2.trans hn
  have hpow : 2 ^ K ≤ C * n := by
    have hCn : n ≤ C * n := by nlinarith
    exact hn.trans hCn
  have hKclog : K ≤ Nat.clog 2 (C * n) := by
    calc
      K = Nat.clog 2 (2 ^ K) := (Nat.clog_pow 2 K (by norm_num)).symm
      _ ≤ Nat.clog 2 (C * n) := Nat.clog_mono_right 2 hpow
  have hL16 : 16 ≤ Nat.clog 2 (C * n) := hK16.trans hKclog
  have hLNL : NL ≤ Nat.clog 2 (C * n) := hKNL.trans hKclog
  have hLSquare : NSquare ≤ Nat.clog 2 (C * n) := hKSquare.trans hKclog
  have hfit : 2 * (s * Nat.clog 2 (Nat.clog 2 (C * n))) ≤
      Nat.clog 2 (C * n) := by
    simpa [w, Nat.mul_assoc] using hfitLarge _ hLNL
  have hfitSquare : (s * Nat.clog 2 (Nat.clog 2 (C * n))) ^ 2 ≤
      Nat.clog 2 (C * n) := hSquare _ hLSquare
  obtain ⟨mm, e, hmmDef, hmm, he, hLroute, hcapacity, hroutePad, heScale,
    heUpper, hprimitive⟩ :=
    exists_routeBlockSchedule C n s hC hn2 hs hL16 hfit hfitSquare
  exact ⟨mm, e, hmmDef, hn2, hL16, hmm, he, hLroute, hcapacity, hroutePad,
    heScale, heUpper, hprimitive⟩

end PCP.HarshaSudan
