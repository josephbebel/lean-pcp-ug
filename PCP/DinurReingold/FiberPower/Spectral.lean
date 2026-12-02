import Mathlib
import PCP.DinurReingold.FiberPower.Basic

/-!
# Spectral bound for the fiber-separated power

`PCP.DinurReingold.FiberSeparatedPower.fiberGraph` builds, from a permutation presentation `P` of a
base graph `G` on `V` (generators `S`, involution `inv`, permutations `U`), a fixed odd word
length `t`, and a fiber labelling `L : FiberLabel Fib (Word S t) (wordInv P)`, a
simple, `(|Fib| - 1)`-regular graph on `V × Fib` (`PCP.DinurReingold.FiberPower.Basic`, which
proves simplicity and exact regularity).

This file proves its **spectral bound**, generalizing the `Fib = ZMod 5`-specific
argument of `PCP.DinurReingold.MGGLift.liftGraph_spectral_bound` to an arbitrary finite additive
group `Fib` (the intended instantiation is the additive group of a finite field `F_q`).

## The Fourier decomposition

Functions on `V × Fib` are decomposed via the (Pontryagin-dual) additive characters
`ψ : AddChar Fib ℂ` of `Fib`; Mathlib's finite-abelian-group Pontryagin duality
(`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`) supplies the orthogonality
relation (`AddChar.sum_apply_eq_ite`) for a general finite abelian group.

For a word `w` and character `ψ`, put `η_w(ψ) := ∑_{h ∈ L.C w} ψ h` (`eta`).  The adjacency
operator of `fiberGraph L` is **exactly block-diagonal** across characters (`fibAdj_fibEmb`):
on the `ψ`-fibre it acts as `g ↦ (v ↦ ∑_w η_w(ψ) · g (wordPerm P w v))` (`Bop`).

* For the **trivial** character, `η_w(1) = |L.C w|`; assuming (as holds for the intended
  finite-field instantiation, via `PCP.DinurReingold.card_unitsCoset`, but does not follow from
  the defining conditions of `NegPartition` and `FiberLabel`) that all blocks have the same size `d`,
  this block is *exactly* `d · |S|^t · (baseOp P)^[t]`, the `t`-th **iterate** of the base
  graph's own single-step normalized adjacency operator (`Bop_one_eq`).  Bounding its numerical
  range by `θG^t` (`nrmV_baseOp_iter_le`) needs only the hypothesis that the base graph's own
  operator norm on mean-zero vectors is `≤ θG` — no spectral theorem is needed because we track
  operator *norms* (submultiplicative under iteration) rather than raw quadratic forms.
* For each **nontrivial** character, the block is bounded by elementary Cauchy–Schwarz
  (`abs_innV_Bop_le`) given a bound `‖η_w(ψ)‖ ≤ boundConst` as a hypothesis; for `Fib` a
  finite field and `L.C w` a multiplicative coset this bound is
  `PCP.DinurReingold.norm_sum_unitsCoset_le`, and the instantiation is in
  `PCP.DinurReingold.Codes.Assembly`. This file uses no finite-field theory.

## Main results

* `wordPerm_avg_eq_baseOp_iter` — the word-average identity `∑_w f(wordPerm w v)
  = |S|^t · (baseOp P)^[t] f v`, proved by induction on `t` via the `Fin.snoc` splitting of
  words (no field theory, pure permutation combinatorics).
* `fibAdj_fibEmb` — the exact block-diagonalization of the fiber adjacency operator.
* `fibEmb_fiberComp_sum`, `innF_fibEmb_sum`, `nrm2F_fiber_decomp` — Fourier inversion, the
  energy pairing, and the norm decomposition across the `Fib`-many character fibres.
* `fiberGraph_spectral_bound` — the assembled bound: for mean-zero `f` on `V × Fib`,
  `‖innF f (fibAdj L f)‖ ≤ |S|^t · max (d · θG^t) boundConst · nrm2F f`, given the per-word
  Gauss-sum-type hypothesis `hEta` and the base-graph operator-norm hypothesis `hG`.
-/

namespace PCP.DinurReingold
section
namespace FiberSpectralAssembly

open FiberSeparatedPower Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {V S Fib : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype Fib] [DecidableEq Fib] [AddCommGroup Fib]

/-! ## §1. The base graph's own single-step operator -/

section BaseGraph

variable (P : PermPresentation V S)

/-- `ℓ²` (unnormalized) Hermitian inner product on `V → ℂ`. -/
def innV (f g : V → ℂ) : ℂ := ∑ v : V, conj (f v) * g v

/-- `‖f‖² = ∑_v |f v|²` on `V → ℂ`. -/
def nrm2V (f : V → ℂ) : ℝ := ∑ v : V, ‖f v‖ ^ 2

/-- `‖f‖ = √(∑_v |f v|²)` on `V → ℂ`. -/
def nrmV (f : V → ℂ) : ℝ := Real.sqrt (nrm2V f)

omit [DecidableEq V] in
lemma nrm2V_nonneg (f : V → ℂ) : 0 ≤ nrm2V f := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
lemma nrmV_nonneg (f : V → ℂ) : 0 ≤ nrmV f := Real.sqrt_nonneg _

omit [DecidableEq V] in
lemma nrmV_sq (f : V → ℂ) : nrmV f ^ 2 = nrm2V f := Real.sq_sqrt (nrm2V_nonneg f)

omit [DecidableEq V] in
/-- **Cauchy–Schwarz** for `innV`/`nrmV`, from the real Cauchy–Schwarz inequality for finite
sums (`Finset.sum_mul_sq_le_sq_mul_sq`) applied to the pointwise norms. -/
lemma abs_innV_le (f g : V → ℂ) : ‖innV f g‖ ≤ nrmV f * nrmV g := by
  have htri : ‖innV f g‖ ≤ ∑ v : V, ‖f v‖ * ‖g v‖ := by
    calc ‖innV f g‖ ≤ ∑ v : V, ‖conj (f v) * g v‖ := norm_sum_le _ _
      _ = ∑ v : V, ‖f v‖ * ‖g v‖ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ v : V, ‖f v‖ * ‖g v‖) ^ 2 ≤ (∑ v : V, ‖f v‖ ^ 2) * ∑ v : V, ‖g v‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => ‖f v‖) (fun v => ‖g v‖)
  have hsum_nonneg : 0 ≤ ∑ v : V, ‖f v‖ * ‖g v‖ :=
    Finset.sum_nonneg fun v _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound : ∑ v : V, ‖f v‖ * ‖g v‖ ≤ nrmV f * nrmV g := by
    have hrw : nrmV f * nrmV g = Real.sqrt (nrm2V f * nrm2V g) := by
      rw [nrmV, nrmV, ← Real.sqrt_mul (nrm2V_nonneg f)]
    rw [hrw]
    have := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hsum_nonneg] at this
  exact htri.trans hbound

/-- The base graph's own single-step normalized adjacency operator, `(Mf)(v)
= (1/|S|) ∑_s f(U_s v)`. -/
def baseOp (f : V → ℂ) (v : V) : ℂ :=
  (1 / (Fintype.card S : ℂ)) * ∑ s : S, f (P.U s v)

omit [DecidableEq V] [DecidableEq S] in
/-- The base operator preserves the mean-zero subspace: reindexing the `s`-sum by the
bijection `U_s` shows `∑_v baseOp f v = ∑_v f v`. -/
lemma sum_baseOp_eq_sum (f : V → ℂ) : ∑ v : V, baseOp P f v = ∑ v : V, f v := by
  have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [baseOp]
  rw [← Finset.mul_sum]
  have hswap : ∑ v : V, ∑ s : S, f (P.U s v) = ∑ s : S, ∑ v : V, f (P.U s v) := Finset.sum_comm
  rw [hswap]
  have hreindex : ∀ s : S, ∑ v : V, f (P.U s v) = ∑ v : V, f v := fun s => Equiv.sum_comp (P.U s) f
  simp_rw [hreindex]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hS, one_mul]

omit [DecidableEq V] [DecidableEq S] in
lemma sum_baseOp_iter_eq_sum (f : V → ℂ) : ∀ n : ℕ, ∑ v : V, (baseOp P)^[n] f v = ∑ v : V, f v
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', sum_baseOp_eq_sum]
      exact sum_baseOp_iter_eq_sum f n

omit [DecidableEq V] [DecidableEq S] in
/-- **The base graph's operator-norm hypothesis, iterated.**  Given `‖baseOp h‖ ≤ θG · ‖h‖` for
every mean-zero `h`, the `t`-fold iterate satisfies `‖(baseOp)^[t] h‖ ≤ θG^t · ‖h‖`, by
induction on `t` (each iterate is again mean-zero, by `sum_baseOp_iter_eq_sum`). -/
lemma nrmV_baseOp_iter_le {θG : ℝ} (hθG : 0 ≤ θG)
    (hG : ∀ h : V → ℂ, (∑ v : V, h v = 0) → nrmV (baseOp P h) ≤ θG * nrmV h)
    (f : V → ℂ) (hf : ∑ v : V, f v = 0) :
    ∀ n : ℕ, nrmV ((baseOp P)^[n] f) ≤ θG ^ n * nrmV f
  | 0 => by simp
  | n + 1 => by
      have hmz : ∑ v : V, (baseOp P)^[n] f v = 0 := by
        rw [sum_baseOp_iter_eq_sum]; exact hf
      have hstep : nrmV (baseOp P ((baseOp P)^[n] f)) ≤ θG * nrmV ((baseOp P)^[n] f) := hG _ hmz
      have hiter : nrmV ((baseOp P)^[n] f) ≤ θG ^ n * nrmV f :=
        nrmV_baseOp_iter_le hθG hG f hf n
      rw [Function.iterate_succ_apply']
      calc nrmV (baseOp P ((baseOp P)^[n] f)) ≤ θG * nrmV ((baseOp P)^[n] f) := hstep
        _ ≤ θG * (θG ^ n * nrmV f) := mul_le_mul_of_nonneg_left hiter hθG
        _ = θG ^ (n + 1) * nrmV f := by ring

omit [DecidableEq V] [DecidableEq S] in
/-- **Cauchy–Schwarz consequence:** if `‖(baseOp P)^[t] g‖ ≤ θG^t · ‖g‖` (mean-zero `g`), then
the quadratic form `|⟨g, (baseOp P)^[t] g⟩|` is bounded by `θG^t · ‖g‖²`. -/
lemma abs_innV_baseOp_iter_le {θG : ℝ} (hθG : 0 ≤ θG)
    (hG : ∀ h : V → ℂ, (∑ v : V, h v = 0) → nrmV (baseOp P h) ≤ θG * nrmV h)
    (t : ℕ) (g : V → ℂ) (hg : ∑ v : V, g v = 0) :
    ‖innV g ((baseOp P)^[t] g)‖ ≤ θG ^ t * nrm2V g := by
  have h1 : ‖innV g ((baseOp P)^[t] g)‖ ≤ nrmV g * nrmV ((baseOp P)^[t] g) := abs_innV_le g _
  have h2 : nrmV ((baseOp P)^[t] g) ≤ θG ^ t * nrmV g := nrmV_baseOp_iter_le P hθG hG g hg t
  have h3 : nrmV g * nrmV ((baseOp P)^[t] g) ≤ nrmV g * (θG ^ t * nrmV g) :=
    mul_le_mul_of_nonneg_left h2 (nrmV_nonneg g)
  have h4 : nrmV g * (θG ^ t * nrmV g) = θG ^ t * nrm2V g := by
    rw [← nrmV_sq g]; ring
  linarith [h1, h3, h4]

end BaseGraph

/-! ## §2. The word-average identity -/

section WordAverage

variable {t : ℕ} (P : PermPresentation V S)

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Splitting off the last letter: `wordPerm P (Fin.snoc w' s₀) v = wordPerm P w' (P.U s₀ v)`:
appending a letter at the *last* word-position corresponds to applying its permutation *first*
(matches the "rightmost letter acts first" convention of `wordPerm`). -/
lemma wordPerm_snoc (w' : Word S t) (s0 : S) (v : V) :
    wordPerm P (Fin.snoc w' s0) v = wordPerm P w' (P.U s0 v) := by
  have hfun : wordPerm P (Fin.snoc w' s0) = wordPerm P w' * P.U s0 := by
    unfold wordPerm
    have hofFn : (List.ofFn fun i : Fin (t + 1) => P.U ((Fin.snoc w' s0 : Word S (t+1)) i))
        = (List.ofFn fun i : Fin t => P.U (w' i)).concat (P.U s0) := by
      rw [List.ofFn_succ']
      congr 1
      · exact congrArg List.ofFn (funext fun i => by rw [Fin.snoc_castSucc])
      · rw [Fin.snoc_last]
    rw [hofFn, List.concat_eq_append, List.prod_append, List.prod_singleton]
  rw [hfun]
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- **The word-average identity.**  Summing `f ∘ wordPerm w` over all `K = |S|^t` words equals
`|S|^t` times the `t`-th iterate of the base graph's own single-step operator. -/
theorem wordPerm_avg_eq_baseOp_iter (f : V → ℂ) :
    ∀ (n : ℕ) (v : V), ∑ w : Word S n, f (wordPerm P w v)
      = (Fintype.card S : ℂ) ^ n * (baseOp P)^[n] f v
  | 0, v => by
      have hsub : (Finset.univ : Finset (Word S 0)) = {(fun i => i.elim0 : Word S 0)} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact i.elim0
      have hw0 : wordPerm P (fun i : Fin 0 => i.elim0) v = v := by
        unfold wordPerm
        simp
      rw [hsub, Finset.sum_singleton, hw0]
      simp
  | n + 1, v => by
      let e : Word S (n + 1) ≃ S × Word S n :=
        { toFun := fun w => (w (Fin.last n), Fin.init w)
          invFun := fun p => Fin.snoc p.2 p.1
          left_inv := fun w => Fin.snoc_init_self w
          right_inv := fun p => by
            refine Prod.ext ?_ ?_
            · show (Fin.snoc p.2 p.1 : Word S (n + 1)) (Fin.last n) = p.1
              simp
            · show Fin.init (Fin.snoc p.2 p.1 : Word S (n + 1)) = p.2
              simp }
      have hsplit : ∑ w : Word S (n + 1), f (wordPerm P w v)
          = ∑ p : S × Word S n, f (wordPerm P (Fin.snoc p.2 p.1) v) :=
        Fintype.sum_equiv e _ _ (fun w => by
          show f (wordPerm P w v) = f (wordPerm P (Fin.snoc (Fin.init w) (w (Fin.last n))) v)
          rw [Fin.snoc_init_self])
      rw [hsplit]
      have hstep : ∀ p : S × Word S n, f (wordPerm P (Fin.snoc p.2 p.1) v)
          = f (wordPerm P p.2 (P.U p.1 v)) := by
        intro p
        rw [wordPerm_snoc]
      simp_rw [hstep]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ s0 : S, ∑ w' : Word S n, f (wordPerm P w' (P.U s0 v))
          = (Fintype.card S : ℂ) ^ n * (baseOp P)^[n] f (P.U s0 v) :=
        fun s0 => wordPerm_avg_eq_baseOp_iter f n (P.U s0 v)
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsdef : ∑ s0 : S, (baseOp P)^[n] f (P.U s0 v)
          = (Fintype.card S : ℂ) * baseOp P ((baseOp P)^[n] f) v := by
        unfold baseOp
        rw [← mul_assoc, mul_one_div, div_self hS, one_mul]
      rw [hsdef]
      rw [Function.iterate_succ_apply']
      ring

end WordAverage

/-! ## §3. Character theory on `Fib` -/

section CharTheory

omit [DecidableEq Fib] in
/-- `ψ (-a) = conj (ψ a)`, since `ψ` takes unit-norm values on the finite group `Fib`
(`AddChar.norm_apply`). -/
lemma addChar_neg_eq_conj (ψ : AddChar Fib ℂ) (a : Fib) : ψ (-a) = conj (ψ a) := by
  have hne : ψ a ≠ 0 := by
    have hn := AddChar.norm_apply ψ a
    intro h0; rw [h0] at hn; norm_num at hn
  have h1 : ψ (-a) * ψ a = 1 := by rw [← AddChar.map_add_eq_mul]; simp
  have h2 : conj (ψ a) * ψ a = 1 := by
    rw [Complex.conj_mul', AddChar.norm_apply]; norm_num
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

omit [DecidableEq Fib] in
/-- **Group-element orthogonality of characters** (the Plancherel/Parseval ingredient):
`∑_{c ∈ Fib} ψ(-c) · τ(c) = |Fib|` if `ψ = τ`, else `0`.  The summand is
`(ψ⁻¹ * τ) c` in the group `AddChar Fib ℂ`, so the sum is `|Fib|` or `0` according as
`ψ⁻¹ * τ` is trivial or not. -/
lemma sum_addChar_mul_conj (ψ τ : AddChar Fib ℂ) :
    (∑ c : Fib, ψ (-c) * τ c) = if ψ = τ then (Fintype.card Fib : ℂ) else 0 := by
  have heq : ∀ c : Fib, ψ (-c) * τ c = (ψ⁻¹ * τ) c := fun c => by
    rw [AddChar.mul_apply, AddChar.inv_apply]
  simp_rw [heq]
  by_cases h : ψ = τ
  · rw [ite_eq_left h]
    have h1 : ψ⁻¹ * τ = 1 := by rw [inv_mul_eq_one, h]
    rw [AddChar.sum_eq_card_of_eq_one h1]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (fun hcontra => h (inv_mul_eq_one.mp hcontra))

end CharTheory

/-! ## §4. The fiber-graph adjacency operator and its Fourier block-diagonalization -/

section Fiber

variable {t : ℕ} {P : PermPresentation V S} (L : FiberLabel Fib (Word S t) (wordInv P))

/-- Unnormalized adjacency operator of `fiberGraph L`: sum over the `|Fib| - 1` neighbours. -/
def fibAdj (f : V × Fib → ℂ) (x : V × Fib) : ℂ :=
  ∑ w : Word S t, ∑ h ∈ L.C w, f (wordPerm P w x.1, x.2 + h)

/-- `ℓ²` (unnormalized) Hermitian inner product on `V × Fib → ℂ`. -/
def innF (f g : V × Fib → ℂ) : ℂ := ∑ x : V × Fib, conj (f x) * g x

/-- `‖f‖² = ∑_x |f x|²` on `V × Fib → ℂ`. -/
def nrm2F (f : V × Fib → ℂ) : ℝ := ∑ x : V × Fib, ‖f x‖ ^ 2

/-- The per-word Gauss-sum-type quantity `η_w(ψ) = ∑_{h ∈ L.C w} ψ h`. -/
def eta (ψ : AddChar Fib ℂ) (w : Word S t) : ℂ := ∑ h ∈ L.C w, ψ h

/-- The `ψ`-fibre embedding of a function on `V`: `(v,c) ↦ g v · ψ c`. -/
def fibEmb (ψ : AddChar Fib ℂ) (g : V → ℂ) (x : V × Fib) : ℂ := g x.1 * ψ x.2

/-- The `ψ`-fibre Fourier coefficient of a function on `V × Fib`. -/
def fiberComp (f : V × Fib → ℂ) (ψ : AddChar Fib ℂ) (v : V) : ℂ :=
  (1 / (Fintype.card Fib : ℂ)) * ∑ a : Fib, f (v, a) * ψ (-a)

/-- The `ψ`-fibre block of the (unnormalized) adjacency operator:
`(Bop ψ g)(v) = ∑_w η_w(ψ) · g(wordPerm w v)`. -/
def Bop (ψ : AddChar Fib ℂ) (g : V → ℂ) (v : V) : ℂ :=
  ∑ w : Word S t, eta L ψ w * g (wordPerm P w v)

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- **Exact block-diagonalization.**  The fiber adjacency operator sends the `ψ`-fibre
embedding of `g` to the `ψ`-fibre embedding of the block operator applied to `g`; this
uses only the identity `ψ(a+h) = ψ a · ψ h`. -/
lemma fibAdj_fibEmb (ψ : AddChar Fib ℂ) (g : V → ℂ) (x : V × Fib) :
    fibAdj L (fibEmb ψ g) x = fibEmb ψ (Bop L ψ g) x := by
  simp only [fibAdj, fibEmb, Bop, eta]
  have hstep : ∀ w : Word S t, (∑ h ∈ L.C w, g (wordPerm P w x.1) * ψ (x.2 + h))
      = g (wordPerm P w x.1) * (∑ h ∈ L.C w, ψ h) * ψ x.2 := by
    intro w
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun w _ => hstep w, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- **Fourier inversion.**  `f` is recovered from its `Fib`-many character-fibre components. -/
lemma fibEmb_fiberComp_sum (f : V × Fib → ℂ) (x : V × Fib) :
    (∑ ψ : AddChar Fib ℂ, fibEmb ψ (fiberComp f ψ) x) = f x := by
  obtain ⟨v, a⟩ := x
  have hcard : (Fintype.card Fib : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have step1 : ∀ ψ : AddChar Fib ℂ, fibEmb ψ (fiberComp f ψ) (v, a)
      = (1 / (Fintype.card Fib : ℂ)) * ∑ b : Fib, f (v, b) * ψ (a - b) := by
    intro ψ
    simp only [fibEmb, fiberComp]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  have step2 : (∑ ψ : AddChar Fib ℂ, fibEmb ψ (fiberComp f ψ) (v, a))
      = (1 / (Fintype.card Fib : ℂ)) * ∑ b : Fib, f (v, b) * ∑ ψ : AddChar Fib ℂ, ψ (a - b) := by
    simp_rw [step1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  have step3 : (∑ b : Fib, f (v, b) * ∑ ψ : AddChar Fib ℂ, ψ (a - b))
      = (Fintype.card Fib : ℂ) * f (v, a) := by
    have hstep : ∀ b : Fib, f (v, b) * ∑ ψ : AddChar Fib ℂ, ψ (a - b)
        = if b = a then (Fintype.card Fib : ℂ) * f (v, b) else 0 := by
      intro b
      rw [AddChar.sum_apply_eq_ite]
      by_cases h : b = a
      · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h.symm)]; ring
      · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.mpr (Ne.symm h))]; ring
    simp only [hstep]
    rw [Finset.sum_ite_eq' Finset.univ a (fun b => (Fintype.card Fib : ℂ) * f (v, b))]
    simp
  rw [step2, step3]
  field_simp

omit [DecidableEq V] [DecidableEq Fib] in
/-- **Energy pairing (Parseval) across the `Fib`-many character fibres.**  For any two families
of base functions `a, b : AddChar Fib ℂ → (V → ℂ)`, the `innF` pairing of their fibre-embedded
sums equals `|Fib|` times the sum of the fibrewise `innV` pairings.  Character orthogonality on
`Fib` (`sum_addChar_mul_conj`) kills all the cross (`ψ ≠ τ`) terms — this is the general finite
abelian group analogue of `PCP.DinurReingold.MGGLift.Linn_fibEmb_sum`. -/
lemma innF_fibEmb_sum (a b : AddChar Fib ℂ → V → ℂ) :
    innF (fun x => ∑ ψ : AddChar Fib ℂ, fibEmb ψ (a ψ) x)
         (fun x => ∑ τ : AddChar Fib ℂ, fibEmb τ (b τ) x)
      = (Fintype.card Fib : ℂ) * ∑ ψ : AddChar Fib ℂ, innV (a ψ) (b ψ) := by
  have hpt : ∀ x : V × Fib,
      conj (∑ ψ : AddChar Fib ℂ, fibEmb ψ (a ψ) x) * (∑ τ : AddChar Fib ℂ, fibEmb τ (b τ) x)
        = ∑ ψ : AddChar Fib ℂ, ∑ τ : AddChar Fib ℂ,
            conj (a ψ x.1) * b τ x.1 * (ψ (-x.2) * τ x.2) := by
    intro x
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [fibEmb, map_mul]
    rw [addChar_neg_eq_conj]
    ring
  have step1 : innF (fun x => ∑ ψ : AddChar Fib ℂ, fibEmb ψ (a ψ) x)
      (fun x => ∑ τ : AddChar Fib ℂ, fibEmb τ (b τ) x)
      = ∑ ψ : AddChar Fib ℂ, ∑ τ : AddChar Fib ℂ, ∑ x : V × Fib,
          conj (a ψ x.1) * b τ x.1 * (ψ (-x.2) * τ x.2) := by
    simp only [innF]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ψ _ => Finset.sum_comm
  have step2 : ∀ ψ τ : AddChar Fib ℂ,
      (∑ x : V × Fib, conj (a ψ x.1) * b τ x.1 * (ψ (-x.2) * τ x.2))
        = (if ψ = τ then (Fintype.card Fib : ℂ) else 0) * innV (a ψ) (b τ) := by
    intro ψ τ
    simp only [innV]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hrw : (∑ c : Fib, conj (a ψ v) * b τ v * (ψ (-c) * τ c))
        = conj (a ψ v) * b τ v * ∑ c : Fib, ψ (-c) * τ c := by
      rw [Finset.mul_sum]
    rw [hrw, sum_addChar_mul_conj]
    ring
  rw [step1]
  simp_rw [step2]
  have step3 : ∀ ψ : AddChar Fib ℂ,
      (∑ τ : AddChar Fib ℂ, (if ψ = τ then (Fintype.card Fib : ℂ) else 0) * innV (a ψ) (b τ))
        = (Fintype.card Fib : ℂ) * innV (a ψ) (b ψ) := by
    intro ψ
    have hif : ∀ τ : AddChar Fib ℂ,
        (if ψ = τ then (Fintype.card Fib : ℂ) else 0) * innV (a ψ) (b τ)
        = if τ = ψ then (Fintype.card Fib : ℂ) * innV (a ψ) (b ψ) else 0 := by
      intro τ
      by_cases h : τ = ψ
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (fun he => h he.symm)]; ring
    simp only [hif]
    rw [Finset.sum_ite_eq' Finset.univ ψ (fun _ => (Fintype.card Fib : ℂ) * innV (a ψ) (b ψ))]
    simp
  simp_rw [step3]
  rw [Finset.mul_sum]

omit [DecidableEq V] in
/-- **Norm decomposition across the `Fib`-many character fibres.**  Special case (`a = b`) of
`innF_fibEmb_sum`, via Fourier inversion (`fibEmb_fiberComp_sum`). -/
lemma nrm2F_fiber_decomp (f : V × Fib → ℂ) :
    nrm2F f = (Fintype.card Fib : ℝ) * ∑ ψ : AddChar Fib ℂ, nrm2V (fiberComp f ψ) := by
  have hf' : f = fun x => ∑ ψ : AddChar Fib ℂ, fibEmb ψ (fiberComp f ψ) x :=
    funext fun x => (fibEmb_fiberComp_sum f x).symm
  have hpair := innF_fibEmb_sum (fiberComp f) (fiberComp f)
  rw [← hf'] at hpair
  have hL : innF f f = ((nrm2F f : ℝ) : ℂ) := by
    simp only [innF, nrm2F]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.conj_mul']
  have hRψ : ∀ ψ : AddChar Fib ℂ, innV (fiberComp f ψ) (fiberComp f ψ)
      = ((nrm2V (fiberComp f ψ) : ℝ) : ℂ) := by
    intro ψ
    simp only [innV, nrm2V]
    push_cast
    exact Finset.sum_congr rfl fun v _ => by rw [Complex.conj_mul']
  simp_rw [hRψ] at hpair
  rw [hL] at hpair
  have hpair' : ((nrm2F f : ℝ) : ℂ)
      = (((Fintype.card Fib : ℝ) * ∑ ψ : AddChar Fib ℂ, nrm2V (fiberComp f ψ) : ℝ) : ℂ) := by
    push_cast
    exact hpair
  exact_mod_cast hpair'

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- The fiber adjacency operator decomposes fibrewise into the block operators of
`fibAdj_fibEmb`. -/
lemma fibAdj_fiberComp_sum (f : V × Fib → ℂ) (x : V × Fib) :
    fibAdj L f x = ∑ ψ : AddChar Fib ℂ, fibEmb ψ (Bop L ψ (fiberComp f ψ)) x := by
  have step : fibAdj L f x = ∑ ψ : AddChar Fib ℂ, fibAdj L (fibEmb ψ (fiberComp f ψ)) x := by
    simp only [fibAdj]
    have h1 : ∀ w : Word S t, (∑ h ∈ L.C w, f (wordPerm P w x.1, x.2 + h))
        = ∑ h ∈ L.C w, ∑ ψ : AddChar Fib ℂ,
            fibEmb ψ (fiberComp f ψ) (wordPerm P w x.1, x.2 + h) :=
      fun w => Finset.sum_congr rfl fun h _ => (fibEmb_fiberComp_sum f _).symm
    simp_rw [h1]
    have h2 : ∀ w : Word S t, (∑ h ∈ L.C w, ∑ ψ : AddChar Fib ℂ,
        fibEmb ψ (fiberComp f ψ) (wordPerm P w x.1, x.2 + h))
        = ∑ ψ : AddChar Fib ℂ, ∑ h ∈ L.C w,
            fibEmb ψ (fiberComp f ψ) (wordPerm P w x.1, x.2 + h) :=
      fun w => Finset.sum_comm
    simp_rw [h2]
    exact Finset.sum_comm
  rw [step]
  exact Finset.sum_congr rfl fun ψ _ => fibAdj_fibEmb L ψ (fiberComp f ψ) x

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- **The trivial-character block is exactly `d · |S|^t` times the `t`-th iterate of the base
graph's own operator.**  Uses the uniformity hypothesis (see the module docstring)
`|L.C w| = d` for all words `w`, together with `wordPerm_avg_eq_baseOp_iter`. -/
lemma Bop_one_eq {d : ℕ} (hCard : ∀ w : Word S t, (L.C w).card = d) (g : V → ℂ) (v : V) :
    Bop L 1 g v = (d : ℂ) * (Fintype.card S : ℂ) ^ t * (baseOp P)^[t] g v := by
  have heta : ∀ w : Word S t, eta L 1 w = (d : ℂ) := by
    intro w
    simp only [eta, AddChar.one_apply]
    rw [Finset.sum_const, hCard w, nsmul_eq_mul, mul_one]
  simp only [Bop]
  simp_rw [heta]
  rw [← Finset.mul_sum, wordPerm_avg_eq_baseOp_iter P g t v]
  ring

omit [DecidableEq V] [DecidableEq S] [Nonempty S] in
/-- **Nontrivial-character blocks are bounded** by elementary Cauchy–Schwarz, given the
per-word Gauss-sum-type hypothesis `‖η_w(ψ)‖ ≤ boundConst` (supplied, for the intended
finite-field instantiation, by `PCP.DinurReingold.norm_sum_unitsCoset_le`). -/
lemma abs_innV_Bop_le {boundConst : ℝ} (ψ : AddChar Fib ℂ)
    (hEta : ∀ w : Word S t, ‖eta L ψ w‖ ≤ boundConst) (g : V → ℂ) :
    ‖innV g (Bop L ψ g)‖ ≤ (Fintype.card (Word S t) : ℝ) * boundConst * nrm2V g := by
  have heq : innV g (Bop L ψ g)
      = ∑ w : Word S t, eta L ψ w * innV g (fun v => g (wordPerm P w v)) := by
    simp only [innV, Bop]
    have hstep : ∀ v : V, conj (g v) * ∑ w : Word S t, eta L ψ w * g (wordPerm P w v)
        = ∑ w : Word S t, eta L ψ w * (conj (g v) * g (wordPerm P w v)) := by
      intro v
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hterm : ∀ w : Word S t,
      ‖eta L ψ w * innV g (fun v => g (wordPerm P w v))‖ ≤ boundConst * nrm2V g := by
    intro w
    have h2 : nrm2V (fun v => g (wordPerm P w v)) = nrm2V g := by
      simp only [nrm2V]
      exact Equiv.sum_comp (wordPerm P w) (fun v => ‖g v‖ ^ 2)
    have h2' : nrmV (fun v => g (wordPerm P w v)) = nrmV g := by
      unfold nrmV; rw [h2]
    have h1 : ‖innV g (fun v => g (wordPerm P w v))‖ ≤ nrmV g * nrmV g := by
      have := abs_innV_le g (fun v => g (wordPerm P w v))
      rwa [h2'] at this
    have h3 : nrmV g * nrmV g = nrm2V g := by rw [← nrmV_sq g]; ring
    rw [h3] at h1
    calc ‖eta L ψ w * innV g (fun v => g (wordPerm P w v))‖
        = ‖eta L ψ w‖ * ‖innV g (fun v => g (wordPerm P w v))‖ := norm_mul _ _
      _ ≤ boundConst * nrm2V g := by
          have he := hEta w
          have hn1 : 0 ≤ ‖innV g (fun v => g (wordPerm P w v))‖ := norm_nonneg _
          have hbc : 0 ≤ boundConst := le_trans (norm_nonneg _) he
          exact mul_le_mul he h1 hn1 hbc
  calc ‖∑ w : Word S t, eta L ψ w * innV g (fun v => g (wordPerm P w v))‖
      ≤ ∑ w : Word S t, ‖eta L ψ w * innV g (fun v => g (wordPerm P w v))‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Word S t, boundConst * nrm2V g := Finset.sum_le_sum fun w _ => hterm w
    _ = (Fintype.card (Word S t) : ℝ) * boundConst * nrm2V g := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq S] [Nonempty S] in
lemma card_word_eq_pow : Fintype.card (Word S t) = (Fintype.card S) ^ t := by
  rw [Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq V] [DecidableEq S] in
/-- **The assembled spectral bound for the fiber-separated power.**  Given:

* the base-graph operator-norm hypothesis `hG` (`‖baseOp h‖ ≤ θG · ‖h‖` for mean-zero `h`;
  for the lifted Margulis–Gabber–Galil graph this is `CodeAssembly.mggBaseOp_norm_le`, obtained
  from the `5√2/8` numerical-radius bound),
* the uniform block-size hypothesis `hCard` (true for the intended finite-field instantiation
  via `PCP.DinurReingold.card_unitsCoset`, but not implied by the defining conditions of
  `NegPartition` and `FiberLabel`),
* the per-word Gauss-sum-type hypothesis `hEta` for nontrivial `ψ` (supplied, for the intended
  instantiation, by `PCP.DinurReingold.norm_sum_unitsCoset_le`),

the fiber adjacency operator satisfies, on mean-zero `f`,
`‖⟨f, fibAdj f⟩‖ ≤ |S|^t · max(d·θG^t, boundConst) · ‖f‖²`.  Since `fibAdj` is unnormalized
(degree `|Fib| - 1 = |S|^t · d`), the normalized bound is `θ(fiberGraph L)
≤ max(θG^t, boundConst / d)`. -/
theorem fiberGraph_spectral_bound {d : ℕ} (hCard : ∀ w : Word S t, (L.C w).card = d)
    {θG boundConst : ℝ} (hθG : 0 ≤ θG)
    (hG : ∀ h : V → ℂ, (∑ v : V, h v = 0) → nrmV (baseOp P h) ≤ θG * nrmV h)
    (hEta : ∀ (ψ : AddChar Fib ℂ) (w : Word S t), ψ ≠ 1 → ‖eta L ψ w‖ ≤ boundConst)
    (f : V × Fib → ℂ) (hf : ∑ x : V × Fib, f x = 0) :
    ‖innF f (fibAdj L f)‖
      ≤ (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2F f := by
  set g : AddChar Fib ℂ → V → ℂ := fun ψ => fiberComp f ψ with hg_def
  have hLAop_eq : fibAdj L f = fun x => ∑ ψ : AddChar Fib ℂ, fibEmb ψ (Bop L ψ (g ψ)) x :=
    funext fun x => fibAdj_fiberComp_sum L f x
  have hf_eq : f = fun x => ∑ ψ : AddChar Fib ℂ, fibEmb ψ (g ψ) x :=
    funext fun x => (fibEmb_fiberComp_sum f x).symm
  have hpair : innF f (fibAdj L f)
      = (Fintype.card Fib : ℂ) * ∑ ψ : AddChar Fib ℂ, innV (g ψ) (Bop L ψ (g ψ)) := by
    conv_lhs => rw [hLAop_eq, hf_eq]
    exact innF_fibEmb_sum g (fun ψ => Bop L ψ (g ψ))
  have hg1_meanzero : ∑ v : V, g 1 v = 0 := by
    have heq : ∑ v : V, g 1 v = (1 / (Fintype.card Fib : ℂ)) * ∑ x : V × Fib, f x := by
      simp only [hg_def, fiberComp, AddChar.one_apply, mul_one]
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    rw [heq, hf, mul_zero]
  have hfiber_bound : ∀ ψ : AddChar Fib ℂ,
      ‖innV (g ψ) (Bop L ψ (g ψ))‖
        ≤ (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2V (g ψ) := by
    intro ψ
    by_cases hψ : ψ = 1
    · subst hψ
      have hBop1 : Bop L 1 (g 1)
          = fun v => (d : ℂ) * (Fintype.card S : ℂ) ^ t * (baseOp P)^[t] (g 1) v :=
        funext fun v => Bop_one_eq L hCard (g 1) v
      rw [hBop1]
      have hlin : innV (g 1) (fun v => (d : ℂ) * (Fintype.card S : ℂ) ^ t * (baseOp P)^[t] (g 1) v)
          = (d : ℂ) * (Fintype.card S : ℂ) ^ t * innV (g 1) ((baseOp P)^[t] (g 1)) := by
        simp only [innV]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hlin, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_pow, Complex.norm_natCast]
      have hb := abs_innV_baseOp_iter_le P hθG hG t (g 1) hg1_meanzero
      have hstep : (d : ℝ) * (Fintype.card S : ℝ) ^ t * ‖innV (g 1) ((baseOp P)^[t] (g 1))‖
          ≤ (d : ℝ) * (Fintype.card S : ℝ) ^ t * (θG ^ t * nrm2V (g 1)) := by
        have h0 : (0:ℝ) ≤ (d : ℝ) * (Fintype.card S : ℝ) ^ t := by positivity
        exact mul_le_mul_of_nonneg_left hb h0
      calc (d : ℝ) * (Fintype.card S : ℝ) ^ t * ‖innV (g 1) ((baseOp P)^[t] (g 1))‖
          ≤ (d : ℝ) * (Fintype.card S : ℝ) ^ t * (θG ^ t * nrm2V (g 1)) := hstep
        _ = (Fintype.card S : ℝ) ^ t * ((d : ℝ) * θG ^ t) * nrm2V (g 1) := by ring
        _ ≤ (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2V (g 1) := by
            have h1 : (0:ℝ) ≤ (Fintype.card S : ℝ) ^ t := by positivity
            have h2 : (d : ℝ) * θG ^ t ≤ max ((d : ℝ) * θG ^ t) boundConst := le_max_left _ _
            have h3 : (0:ℝ) ≤ nrm2V (g 1) := nrm2V_nonneg _
            nlinarith [mul_le_mul_of_nonneg_left h2 h1]
    · have hb := abs_innV_Bop_le L ψ (fun w => hEta ψ w hψ) (g ψ)
      have hcard : (Fintype.card (Word S t) : ℝ) = (Fintype.card S : ℝ) ^ t := by
        exact_mod_cast card_word_eq_pow (S := S) (t := t)
      rw [hcard] at hb
      calc ‖innV (g ψ) (Bop L ψ (g ψ))‖
          ≤ (Fintype.card S : ℝ) ^ t * boundConst * nrm2V (g ψ) := hb
        _ ≤ (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2V (g ψ) := by
            have h1 : (0:ℝ) ≤ (Fintype.card S : ℝ) ^ t := by positivity
            have h2 : boundConst ≤ max ((d : ℝ) * θG ^ t) boundConst := le_max_right _ _
            have h3 : (0:ℝ) ≤ nrm2V (g ψ) := nrm2V_nonneg _
            nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  have hsum_bound : ‖∑ ψ : AddChar Fib ℂ, innV (g ψ) (Bop L ψ (g ψ))‖
      ≤ ∑ ψ : AddChar Fib ℂ,
          (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2V (g ψ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => hfiber_bound ψ)
  rw [hpair]
  calc ‖(Fintype.card Fib : ℂ) * ∑ ψ : AddChar Fib ℂ, innV (g ψ) (Bop L ψ (g ψ))‖
      = (Fintype.card Fib : ℝ) * ‖∑ ψ : AddChar Fib ℂ, innV (g ψ) (Bop L ψ (g ψ))‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ (Fintype.card Fib : ℝ)
        * ∑ ψ : AddChar Fib ℂ,
            (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2V (g ψ) := by
        have h0 : (0:ℝ) ≤ (Fintype.card Fib : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left hsum_bound h0
    _ = (Fintype.card S : ℝ) ^ t * max ((d : ℝ) * θG ^ t) boundConst * nrm2F f := by
        rw [← Finset.mul_sum, nrm2F_fiber_decomp f]
        ring

end Fiber

end
end FiberSpectralAssembly
end
end PCP.DinurReingold
