import Mathlib
import Probability.Events.ProductConditioning

/-!
# Spanning tuples and a nonzero functional

A finite-field counting estimate for uniformly random spanning tuples.  Let `W` be a
finite-dimensional vector space over a finite field `F` with `q = |F|`, and let `λ` be a nonzero
linear functional on `W`.  For independent uniform vectors `Y₀, …, Y_n` in `W`,

> the conditional probability that `λ (Y 0) = 0`, given that `Y₀, …, Y_n` span `W`, is at most
> `1/q`.

This is the local-consistency estimate for a subspace sampler whose sampled subspace is the span
of the query points.  The arithmetic form is `spanFunctional_ratio_lt_inv`: a fraction
`(q^j − 1)/(q^{j+1} − 1) < 1/q` of the nonzero functionals on `F^{j+1}` vanish at a fixed
coordinate.  The counting form `condSpan_count` (and its probability form `condSpan_eventProb`)
fibers over the tail `Y₁, …, Y_n` (`card_tuple_fiber_tail`) and applies the per-subspace count
`core_count`.
-/

namespace UniqueGames
section
section

/--
**Arithmetic core of the local-consistency estimate.**

The fraction of nonzero functionals on `Fᵏ` (here `k = j+1`) vanishing at the first coordinate is
`(q^j − 1)/(q^{j+1} − 1)`: `q^{k-1} − 1` nonzero functionals vanish at `e₁`, out of `q^k − 1`
nonzero functionals.  This fraction is strictly below `1/q` whenever `q > 1`. -/
theorem _root_.Probability.SamplerGeometry.spanFunctional_ratio_lt_inv {q : ℝ} (hq : 1 < q) (j : ℕ) :
    (q ^ j - 1) / (q ^ (j + 1) - 1) < 1 / q := by
  have hq0 : 0 < q := by linarith
  have hpow : (1 : ℝ) ≤ q ^ j := one_le_pow₀ hq.le
  have hden : 0 < q ^ (j + 1) - 1 := by
    have h1 : (1 : ℝ) < q ^ (j + 1) := one_lt_pow₀ hq (Nat.succ_ne_zero j)
    linarith
  rw [div_lt_div_iff₀ hden hq0]
  have hsucc : q ^ (j + 1) = q * q ^ j := by rw [pow_succ]; ring
  nlinarith [hsucc, hpow, hq0, hq]

/-- For `q > 1`, the vanishing fraction `(q^j − 1)/(q^{j+1} − 1)` is nonnegative. -/
theorem _root_.Probability.SamplerGeometry.spanFunctional_ratio_nonneg {q : ℝ} (hq : 1 < q) (j : ℕ) :
    0 ≤ (q ^ j - 1) / (q ^ (j + 1) - 1) := by
  have hq0 : 0 < q := by linarith
  have hnum : (0 : ℝ) ≤ q ^ j - 1 := by
    have : (1 : ℝ) ≤ q ^ j := one_le_pow₀ hq.le
    linarith
  have hden : 0 < q ^ (j + 1) - 1 := by
    have h1 : (1 : ℝ) < q ^ (j + 1) := one_lt_pow₀ hq (Nat.succ_ne_zero j)
    linarith
  exact div_nonneg hnum hden.le

/-! ## Finite-field counting building blocks -/

open scoped Classical

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W] [Fintype W]

/-- The cardinality of a subspace of a finite vector space is `q ^ finrank`. -/
theorem _root_.Probability.SamplerGeometry.card_submodule (S : Submodule F W) :
    Fintype.card S = Fintype.card F ^ Module.finrank F S :=
  Module.card_eq_pow_finrank

omit [Fintype F] [Fintype W] in
/-- A nonzero linear functional to a field is surjective. -/
theorem _root_.Probability.SamplerGeometry.functional_surjective {lam : W →ₗ[F] F} (h : lam ≠ 0) : Function.Surjective lam := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h
  intro c
  refine ⟨(c / lam w) • w, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hw]

omit [Fintype F] [Fintype W] in
/-- The kernel of a nonzero functional has finrank `d - 1`. -/
theorem _root_.Probability.SamplerGeometry.finrank_ker_functional [FiniteDimensional F W] {lam : W →ₗ[F] F} (h : lam ≠ 0) :
    Module.finrank F (LinearMap.ker lam) = Module.finrank F W - 1 := by
  have hr : LinearMap.range lam = ⊤ := LinearMap.range_eq_top.2 (Probability.SamplerGeometry.functional_surjective h)
  have hrn := lam.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at hrn
  omega

/-- The kernel of a nonzero functional has cardinality `q ^ (d - 1)`. -/
theorem _root_.Probability.SamplerGeometry.card_ker_functional [FiniteDimensional F W] {lam : W →ₗ[F] F} (h : lam ≠ 0) :
    Fintype.card (LinearMap.ker lam) = Fintype.card F ^ (Module.finrank F W - 1) := by
  rw [Probability.SamplerGeometry.card_submodule, Probability.SamplerGeometry.finrank_ker_functional h]

omit [Fintype F] [Fintype W] in
/-- A single vector spans a subspace of finrank at most one. -/
theorem _root_.Probability.SamplerGeometry.finrank_span_singleton_le (v : W) :
    Module.finrank F (Submodule.span F {v}) ≤ 1 := by
  rcases eq_or_ne v 0 with hv | hv
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

omit [Fintype F] [Fintype W] in
/-- Subadditivity of finrank under join. -/
theorem _root_.Probability.SamplerGeometry.finrank_sup_le [FiniteDimensional F W] (s t : Submodule F W) :
    Module.finrank F ↥(s ⊔ t) ≤ Module.finrank F s + Module.finrank F t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t
  omega

/-! ## Core per-subspace counting lemma -/

/-- Arithmetic skeleton of the core count: from the two partition equations, the geometric
identity `pd = q·p1`, and `p1 ≤ q·B`, conclude `q·N0 ≤ N`. -/
theorem _root_.Probability.SamplerGeometry.core_arith {q N N0 B p1 pd : ℤ}
    (hbig : N + p1 = pd) (hsmall : N0 + B = p1) (hpd : pd = q * p1)
    (hqB : p1 ≤ q * B) : q * N0 ≤ N := by
  have hmul : q * N0 + q * B = q * p1 := by rw [← hsmall]; ring
  linarith

/--
**Core counting lemma.**  For a nonzero functional `λ` and a
subspace `V`, among the vectors `v` that complete `V` to a spanning set, at most a `1/q` fraction
annihilate `λ`:

`q · #{v : V ⊔ ⟨v⟩ = ⊤ ∧ λ v = 0} ≤ #{v : V ⊔ ⟨v⟩ = ⊤}`.

The proof has three cases: `V = ⊤` (all `v` work, exactly `1/q` annihilate), `codim V ≥ 2`
(no `v` works), and `codim V = 1` (the `v ∉ V` case, where the intersection `ker λ ⊓ V` has
finrank `≥ d-2`, giving the bound). -/
theorem _root_.Probability.SamplerGeometry.core_count [FiniteDimensional F W] {lam : W →ₗ[F] F} (hlam : lam ≠ 0)
    (V : Submodule F W) :
    Fintype.card F *
        Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤ ∧ lam v = 0}
      ≤ Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤} := by
  classical
  set q := Fintype.card F with hq
  set d := Module.finrank F W with hd_def
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hNontriv : Nontrivial W := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hlam
    refine ⟨w, 0, ?_⟩
    rintro rfl
    exact hw (by simp)
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hVle : Module.finrank F V ≤ d := Submodule.finrank_le V
  have hpow_succ : q ^ d = q * q ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  rcases lt_trichotomy (Module.finrank F V) (d - 1) with hcase | hcase | hcase
  · -- codim ≥ 2: no completing vector exists
    have hnone : ∀ v, ¬ (V ⊔ Submodule.span F {v} = ⊤) := by
      intro v hP
      have h1 : Module.finrank F ↥(V ⊔ Submodule.span F {v}) ≤ Module.finrank F V + 1 := by
        have ha := Probability.SamplerGeometry.finrank_sup_le V (Submodule.span F {v})
        have hb := Probability.SamplerGeometry.finrank_span_singleton_le (F := F) v
        omega
      rw [hP, finrank_top] at h1
      omega
    have hbig0 : Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤} = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨v, hv⟩ => hnone v hv⟩
    have hsmall0 : Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤ ∧ lam v = 0} = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨v, hv⟩ => hnone v hv.1⟩
    rw [hbig0, hsmall0]; simp
  · -- codim 1: the main case
    have hPiff : ∀ v, (V ⊔ Submodule.span F {v} = ⊤) ↔ v ∉ V := by
      intro v
      constructor
      · intro hP hvV
        have hsp : Submodule.span F {v} ≤ V := by rwa [Submodule.span_singleton_le_iff_mem]
        rw [sup_eq_left.2 hsp] at hP
        have : Module.finrank F V = d := by rw [hP, finrank_top]
        omega
      · intro hvV
        have hlt : V < V ⊔ Submodule.span F {v} := by
          rw [lt_iff_le_and_ne]
          refine ⟨le_sup_left, ?_⟩
          intro heq
          have hsp : Submodule.span F {v} ≤ V := by rw [heq]; exact le_sup_right
          exact hvV (by rwa [Submodule.span_singleton_le_iff_mem] at hsp)
        have hfle : Module.finrank F ↥(V ⊔ Submodule.span F {v}) ≤ d := by
          have ha := Probability.SamplerGeometry.finrank_sup_le V (Submodule.span F {v})
          have hb := Probability.SamplerGeometry.finrank_span_singleton_le (F := F) v
          omega
        have hfgt := Submodule.finrank_lt_finrank_of_lt hlt
        have hfeq : Module.finrank F ↥(V ⊔ Submodule.span F {v}) = d := by omega
        exact Submodule.eq_top_of_finrank_eq hfeq
    rw [Fintype.card_subtype, Fintype.card_subtype]
    -- big filter = vectors not in V
    have hbigeq : (Finset.univ.filter fun v => V ⊔ Submodule.span F {v} = ⊤)
        = Finset.univ.filter fun v => v ∉ V :=
      Finset.filter_congr (fun v _ => by simp [hPiff v])
    -- small filter = (lam = 0) ∧ ∉ V
    have hsmalleq : (Finset.univ.filter fun v => V ⊔ Submodule.span F {v} = ⊤ ∧ lam v = 0)
        = Finset.univ.filter fun v => lam v = 0 ∧ v ∉ V :=
      Finset.filter_congr (fun v _ => by rw [hPiff v]; tauto)
    rw [hbigeq, hsmalleq]
    have hcardW : Fintype.card W = q ^ d := Module.card_eq_pow_finrank
    have hcardV : (Finset.univ.filter fun v => v ∈ V).card = q ^ (d - 1) := by
      rw [← Fintype.card_subtype]
      have : Fintype.card {v // v ∈ V} = Fintype.card V := rfl
      rw [this, Probability.SamplerGeometry.card_submodule, hcase]
    have hcardKer : (Finset.univ.filter fun v => lam v = 0).card = q ^ (d - 1) := by
      rw [← Fintype.card_subtype]
      have e : {v // lam v = 0} ≃ (LinearMap.ker lam) :=
        Equiv.subtypeEquivRight fun v => (LinearMap.mem_ker).symm
      rw [Fintype.card_congr e, Probability.SamplerGeometry.card_ker_functional hlam]
    have hcardKerV : (Finset.univ.filter fun v => lam v = 0 ∧ v ∈ V).card
        = q ^ Module.finrank F ↥(LinearMap.ker lam ⊓ V) := by
      rw [← Fintype.card_subtype]
      have e : {v // lam v = 0 ∧ v ∈ V} ≃ ↥(LinearMap.ker lam ⊓ V) :=
        Equiv.subtypeEquivRight fun v => by
          rw [Submodule.mem_inf, LinearMap.mem_ker]
      rw [Fintype.card_congr e, Probability.SamplerGeometry.card_submodule]
    -- finrank (ker ⊓ V) ≥ d - 2
    have hkerVge : d - 2 ≤ Module.finrank F ↥(LinearMap.ker lam ⊓ V) := by
      have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker lam) V
      have hsuple : Module.finrank F ↥(LinearMap.ker lam ⊔ V) ≤ d := Submodule.finrank_le _
      have hker := Probability.SamplerGeometry.finrank_ker_functional hlam
      omega
    have hBge : q ^ (d - 2) ≤ q ^ Module.finrank F ↥(LinearMap.ker lam ⊓ V) :=
      Nat.pow_le_pow_right hq1 hkerVge
    -- big = #{∉V}: additive complement
    have hbigadd : (Finset.univ.filter fun v => v ∉ V).card + q ^ (d - 1) = q ^ d := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
        (fun v : W => v ∈ V)
      rw [hcardV, Finset.card_univ, hcardW] at h
      omega
    -- small + B: partition of {lam = 0}
    have hsmalladd : (Finset.univ.filter fun v => lam v = 0 ∧ v ∉ V).card
        + q ^ Module.finrank F ↥(LinearMap.ker lam ⊓ V) = q ^ (d - 1) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun v => lam v = 0) (fun v : W => v ∈ V)
      rw [Finset.filter_filter, Finset.filter_filter, hcardKer, hcardKerV] at h
      omega
    -- key inequality q^(d-1) ≤ q·B (valid even at d = 1, where it is strict)
    have hpow2le : q ^ (d - 1) ≤ q * q ^ (d - 2) := by
      calc q ^ (d - 1) ≤ q ^ (1 + (d - 2)) := Nat.pow_le_pow_right hq1 (by omega)
        _ = q * q ^ (d - 2) := by rw [pow_add, pow_one]
    have hqB : q ^ (d - 1) ≤ q * q ^ Module.finrank F ↥(LinearMap.ker lam ⊓ V) :=
      le_trans hpow2le (Nat.mul_le_mul le_rfl hBge)
    have hfin := Probability.SamplerGeometry.core_arith (q := (q : ℤ))
      (N := ((Finset.univ.filter fun v => v ∉ V).card : ℤ))
      (N0 := ((Finset.univ.filter fun v => lam v = 0 ∧ v ∉ V).card : ℤ))
      (B := ((q ^ Module.finrank F ↥(LinearMap.ker lam ⊓ V) : ℕ) : ℤ))
      (p1 := ((q ^ (d - 1) : ℕ) : ℤ)) (pd := ((q ^ d : ℕ) : ℤ))
      (by exact_mod_cast hbigadd) (by exact_mod_cast hsmalladd)
      (by exact_mod_cast hpow_succ) (by exact_mod_cast hqB)
    exact_mod_cast hfin
  · -- V = ⊤
    have hVtop : V = ⊤ := by
      have : Module.finrank F V = d := le_antisymm hVle (by omega)
      exact Submodule.eq_top_of_finrank_eq this
    have hPall : ∀ v, V ⊔ Submodule.span F {v} = ⊤ := by
      intro v; rw [hVtop, top_sup_eq]
    have hbig : Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤} = q ^ d := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hPall)]
      exact Module.card_eq_pow_finrank
    have hsmall : Fintype.card {v // V ⊔ Submodule.span F {v} = ⊤ ∧ lam v = 0}
        = q ^ (d - 1) := by
      have e : {v // V ⊔ Submodule.span F {v} = ⊤ ∧ lam v = 0} ≃ (LinearMap.ker lam) :=
        Equiv.subtypeEquivRight fun v => by
          rw [LinearMap.mem_ker]
          exact ⟨fun h => h.2, fun h => ⟨hPall v, h⟩⟩
      rw [Fintype.card_congr e, Probability.SamplerGeometry.card_ker_functional hlam]
    rw [hbig, hsmall, hpow_succ]

/-! ## Conditioned-span uniformity (tuple level) -/

omit [AddCommGroup W] [Module F W] in
/-- Fibration of a tuple subtype over its tail: counting `(n+1)`-tuples with a property splits as
the sum over tails of the count of valid heads. -/
theorem _root_.Probability.SamplerGeometry.card_tuple_fiber_tail {n : ℕ} (P : (Fin (n + 1) → W) → Prop) :
    Nat.card (Subtype P)
      = ∑ t : Fin n → W, Nat.card (Subtype fun v => P (Fin.cons v t)) := by
  classical
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  exact
    { toFun := fun Y => ⟨Fin.tail Y.1, ⟨Y.1 0, by rw [Fin.cons_self_tail]; exact Y.2⟩⟩
      invFun := fun p => ⟨Fin.cons p.2.1 p.1, p.2.2⟩
      left_inv := by rintro ⟨Y, hY⟩; exact Subtype.ext (Fin.cons_self_tail Y)
      right_inv := fun _ => rfl }

set_option maxHeartbeats 1000000 in
/--
**Conditioned-span uniformity.**  For a nonzero functional `λ` and
independent uniform vectors `Y₀,…,Y_n`, among the spanning tuples at most a `1/q` fraction
annihilate `λ` at the first coordinate:

`q · #{Y : span(range Y) = ⊤ ∧ λ (Y 0) = 0} ≤ #{Y : span(range Y) = ⊤}`.

Dividing, `Pr[λ (Y 0) = 0 | span(range Y) = ⊤] ≤ 1/q = 1/|F|`, the local-consistency
estimate described in the module docstring.  Proved by fibering over the tail
`Y₁,…,Y_n` and applying the per-subspace count `core_count` with `V = span(range tail)`. -/
theorem _root_.Probability.SamplerGeometry.condSpan_count [FiniteDimensional F W] {lam : W →ₗ[F] F} (hlam : lam ≠ 0) (n : ℕ) :
    Fintype.card F *
        Fintype.card {Y : Fin (n + 1) → W //
          Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0}
      ≤ Fintype.card {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤} := by
  classical
  -- Pass to `Nat.card`, which takes no `Fintype` instance, and fiber over the tail.
  have h0 : Nat.card {Y : Fin (n + 1) → W //
        Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0}
      = ∑ t : Fin n → W, Nat.card {v //
          Submodule.span F (Set.range (Fin.cons v t)) = ⊤ ∧ lam v = 0} :=
    Probability.SamplerGeometry.card_tuple_fiber_tail _
  have h1 : Nat.card {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤}
      = ∑ t : Fin n → W, Nat.card {v //
          Submodule.span F (Set.range (Fin.cons v t)) = ⊤} :=
    Probability.SamplerGeometry.card_tuple_fiber_tail _
  rw [← Nat.card_eq_fintype_card
        (α := {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0}),
    ← Nat.card_eq_fintype_card
        (α := {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤}),
    h0, h1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hspan : ∀ v : W,
      Submodule.span F (Set.range (Fin.cons v t))
        = Submodule.span F (Set.range t) ⊔ Submodule.span F {v} := by
    intro v
    rw [Fin.range_cons, Submodule.span_insert, sup_comm]
  have hbig : Nat.card {v // Submodule.span F (Set.range (Fin.cons v t)) = ⊤}
      = Fintype.card {v // Submodule.span F (Set.range t) ⊔ Submodule.span F {v} = ⊤} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by rw [hspan v])
  have hsmall : Nat.card {v // Submodule.span F (Set.range (Fin.cons v t)) = ⊤
        ∧ lam v = 0}
      = Fintype.card {v // Submodule.span F (Set.range t) ⊔ Submodule.span F {v} = ⊤
        ∧ lam v = 0} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by rw [hspan v])
  rw [hbig, hsmall]
  exact Probability.SamplerGeometry.core_count hlam (Submodule.span F (Set.range t))

/--
**Conditioned-span uniformity in `eventProb` form.**  The probability that `λ` vanishes at the
first coordinate of a uniform tuple, *intersected* with the spanning event, is at most `(1/q)`
times the spanning probability:

`Pr[span = ⊤ ∧ λ (Y 0) = 0] ≤ (1/q) · Pr[span = ⊤]`.

This is the conditional-probability statement `Pr[λ(Y 0)=0 | span = ⊤] ≤ 1/|F|`, in the
`Probability.eventProb` framework. -/
theorem _root_.Probability.SamplerGeometry.condSpan_eventProb [FiniteDimensional F W] {lam : W →ₗ[F] F} (hlam : lam ≠ 0) (n : ℕ) :
    Probability.eventProb (fun Y : Fin (n + 1) → W =>
        Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0)
      ≤ (1 / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun Y : Fin (n + 1) → W => Submodule.span F (Set.range Y) = ⊤) := by
  classical
  have hq0 : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcast : (Fintype.card F : ℝ) *
        (Fintype.card {Y : Fin (n + 1) → W //
          Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0} : ℝ)
      ≤ (Fintype.card {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤} : ℝ) := by
    exact_mod_cast Probability.SamplerGeometry.condSpan_count hlam n
  rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  calc (Fintype.card {Y : Fin (n + 1) → W //
            Submodule.span F (Set.range Y) = ⊤ ∧ lam (Y 0) = 0} : ℝ)
          / (Fintype.card (Fin (n + 1) → W) : ℝ)
      ≤ ((Fintype.card {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤} : ℝ)
            / (Fintype.card F : ℝ)) / (Fintype.card (Fin (n + 1) → W) : ℝ) := by
        gcongr
        rw [le_div_iff₀ hq0]
        nlinarith [hcast]
    _ = (1 / (Fintype.card F : ℝ)) *
          ((Fintype.card {Y : Fin (n + 1) → W // Submodule.span F (Set.range Y) = ⊤} : ℝ)
            / (Fintype.card (Fin (n + 1) → W) : ℝ)) := by ring

end
end
end UniqueGames
