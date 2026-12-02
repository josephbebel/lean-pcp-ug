import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Algebra
import PCP.HarshaSudan.AP.DeBruijn

/-!
# Appendix A.2: the algebraic description of de Bruijn graphs

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Definition 18** (the Galois graph `G_n`),
**Claim 19** (`G_n ≅ B_n`), **Claim 20** (the block form on
`H^m` for `H = GF(2^{n/m})`) and **Proposition 21** (the extended de Bruijn
graph as a graph on `H^m × 𝒞`). The de Bruijn graph `B_n` itself is
`PCP.HarshaSudan.deBruijnSucc` from `PCP.HarshaSudan.AP.DeBruijn`.

## Modeling

`GF(2^n)` is `AdjoinRoot p` for a monic irreducible `p : (ZMod 2)[X]` of degree `n`, so that the
coefficients `c_1,…,c_n` of `p(α) = α^n + c_1α^{n-1} + ⋯ + c_n` that Claim 19's isomorphism needs
are literally `p.coeff (n - j)` (`galoisCoeff`), and `α = AdjoinRoot.root p`. The map `φ` in
the proof of Claim 19 is `galoisPhi`: `φ(x) = ∑_i x_i · w_{n-1-i}`, where the weights
`w_0 = 1`, `w_{j+1} = α·w_j + c_{j+1}` (`galoisHornerWeight`) are the Horner-type weights
that the paper's display spells out term by term. The single fact that drives everything is
`w_n = p(α) = 0` (`galoisHornerWeight_root_eq_zero`), which turns the Horner recursion into the
shift identity `galoisEncode_deBruijnSucc`.

Bijectivity of `φ` comes from triangularity: over `(ZMod 2)[X]` the weight `w_j` is *monic of
degree exactly `j`* (`galoisHornerWeight_X_monic`), so a vanishing `ZMod 2`-combination of
`w_0,…,w_{n-1}` must be trivial (`hornerCombo_eq_zero`, by reading off the top coefficient); the
combination has degree `< n = p.natDegree`, so it survives `AdjoinRoot.mk`. Injectivity plus
`Fintype.card (AdjoinRoot p) = 2^n` (via `AdjoinRoot.powerBasis`) gives the `Equiv`.

Claim 20 is Claim 19 applied blockwise along the interleaving `i ↦ (i % m, i / m)`
(`interleaveIdx`): the `mk`-bit cyclic shift permutes the `m` interleaved blocks cyclically, and
on the last block it acts as the `k`-bit cyclic shift of block `0`
(`deBruijnBlock_deBruijnSucc_ne`, `deBruijnBlock_deBruijnSucc_last`) — exactly the paper's own
"Shuffling the order of the `b_i`'s".

The subsection on homogeneous block coordinates gives a second embedding
(`homogeneousExtendedEncode`), in which the row of block encodings is scaled by the layer value
`α^j` and the layer value is the last coordinate; the two successors then become fixed
homogeneous expressions `homogeneousBlockSucc` (`homogeneousExtendedEncode_succ`), and the
embedding is injective when `5n < orderOf α` (`homogeneousExtendedEncode_injective`).

## Errata

* **"Generator" is used in two different senses.** Claim 19 needs only that
  `α` generates `GF(2^n)` *as a field*, i.e. that it is a root of the defining monic irreducible
  `p`; the paper's footnote on generators however defines "generator" *multiplicatively*
  (`α^{2^n-1} = 1` and `α^k ≠ 1` for `1 ≤ k < 2^n - 1`), i.e. a primitive element, and then adds
  the field-generation property as a second sentence. Claim 19 does not need primitivity — and
  in fact the proof below does not even use irreducibility of `p` for the *edge* relation, only
  `p.Monic` and `p.natDegree = n`; irreducibility enters only to make `AdjoinRoot p` the field
  `GF(2^n)` of Definition 18. Proposition 21, by contrast, needs the
  multiplicative sense: `|{1, α, …, α^{5n}}| = 5n + 1` is exactly `5n < orderOf α`, which is the
  explicit hypothesis `hord` of `extendedDeBruijn_iso_galoisCycle` and of `card_cyclePowers`.
* **Typos in the displayed `φ`** (in the proof of Claim 19, where it is displayed twice):
  `α^{n-2}(b_2 + c b_1)` should read `α^{n-2}(b_2 + c_1 b_1)`; the trailing sum
  `∑_{i=1}^{n-1} c_i b_{n-1}` should read `∑_{i=1}^{n-1} c_i b_{n-i}` (a later display gets
  this right); and the second display writes `α^{n-1}` for the second term where the first
  correctly has `α^{n-2}`. In addition the subsequent expansion writes
  `b_1(c_1α^{n-1} + c_{n-1}α + c_n)`, dropping the intermediate terms
  `c_2α^{n-2} + ⋯` of `b_1·p(α)`.
* **No purely linear `φ` can satisfy `φ ∘ ϱ_1 = μ_α ∘ φ` on the nose**, so the paper's
  "(not necessarily in that order)" is unavoidable rather than a convenience.
  Indeed `ϱ_1` (the `b = false` edge) is the cyclic rotation of `GF(2)^n`, whose characteristic
  polynomial is `X^n - 1 = X^n + 1`, while multiplication by `α` on `GF(2^n)` has characteristic
  polynomial `p`, irreducible of degree `n`. For `n ≥ 2` these differ (`X + 1` always divides
  `X^n + 1` over `GF(2)`, whereas an irreducible `p` of degree `≥ 2` has no linear factor), so the
  two linear maps are not conjugate and no linear bijection `φ` can intertwine them. What the
  Horner weights *do* achieve is `φ(ϱ_b(x)) = α·φ(x) + κ` with `κ ∈ {0,1}`
  (`galoisPhi_deBruijnSucc`), which is why the Lean conclusion is an equality of the two-element
  out-neighbourhood **sets**. Concretely, `κ = x_1 + ∑_i c_{n-i+1} x_i` is a nonzero `GF(2)`-linear
  functional of `x`, so the "correct order" varies with `x`.
* **Proposition 21 has an unstated hypothesis.** With `H = GF(2^{n/m})` and `α` a generator of
  `H`, `orderOf α = 2^{n/m} - 1`, so `𝒞 = {1, α, …, α^{5n}}` has `5n + 1` elements — and the
  claimed vertex count `(5n+1)·2^n` of `H^m × 𝒞` is correct — only when `5n < 2^{n/m} - 1`.
  This fails for many admissible `(m, n)` (e.g. `m = n/2`, where `2^{n/m} - 1 = 3`), and the paper
  never states it. It is carried here as the explicit hypothesis `hord`.

Two typeclass relaxations relative to the paper's phrasing: `galoisSucc`, `galoisBlockSucc` and
`galoisExtendedSucc` are stated over a `CommRing` rather than a `Field` (the successor rules use
only the ring structure, and this lets the statements elaborate before `Fact (Irreducible p)` is
in scope), and `galoisHornerWeight`/`galoisEncode` over a `CommRing` so that they can be
instantiated at `(ZMod 2)[X]` for the triangularity argument.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

/-! ## Definition 18: the Galois graph -/

/-- **Definition 18**: the Galois graph `G_n`; the vertex `γ` has
out-neighbours `αγ` and `αγ + 1`, selected by `b : Bool`. The paper takes `F = GF(2^n)`; the rule
uses only the ring structure, so it is stated over a `CommRing` (see the module docstring). -/
def galoisSucc {F : Type*} [CommRing F] (α γ : F) (b : Bool) : F := α * γ + (if b then 1 else 0)

/-- The block-shift successor of Claim 20:
`(σ_1,…,σ_m) ↦ (σ_2,…,σ_m, α σ_1 (+1))`, written with the same index convention as
`PCP.HarshaSudan.deBruijnSucc`. -/
def galoisBlockSucc {m : ℕ} [NeZero m] {H : Type*} [CommRing H] (α : H) (σ : Fin m → H)
    (b : Bool) : Fin m → H :=
  fun i => if i.val + 1 = m then α * σ 0 + (if b then 1 else 0) else σ (i + 1)

/-- The Horner-type weights `w_0 = 1`, `w_{j+1} = α·w_j + c_{j+1}` behind Claim 19's
isomorphism. -/
def galoisHornerWeight {F : Type*} [CommRing F] (α : F) (c : ℕ → F) : ℕ → F
  | 0 => 1
  | (j + 1) => α * galoisHornerWeight α c j + c (j + 1)

/-- Claim 19's map `φ`, written in the Horner weights: the bit `x i`
(i.e. the paper's `b_{i+1}`) is weighted by `w_{n-1-i}`. -/
def galoisEncode {n : ℕ} {F : Type*} [CommRing F] (α : F) (c : ℕ → F) (x : Fin n → Bool) : F :=
  ∑ i : Fin n, (if x i then (1 : F) else 0) * galoisHornerWeight α c (n - 1 - i.val)

/-! ## Generic properties of the Horner weights -/

theorem map_galoisHornerWeight {F F' : Type*} [CommRing F] [CommRing F'] (f : F →+* F')
    (α : F) (c : ℕ → F) :
    ∀ j : ℕ, f (galoisHornerWeight α c j) = galoisHornerWeight (f α) (fun k => f (c k)) j
  | 0 => by simp [galoisHornerWeight]
  | (j + 1) => by
      simp [galoisHornerWeight, map_galoisHornerWeight f α c j]

theorem map_galoisEncode {n : ℕ} {F F' : Type*} [CommRing F] [CommRing F'] (f : F →+* F')
    (α : F) (c : ℕ → F) (x : Fin n → Bool) :
    f (galoisEncode α c x) = galoisEncode (f α) (fun k => f (c k)) x := by
  classical
  simp only [galoisEncode, map_sum, map_mul, apply_ite f, map_one, map_zero,
    map_galoisHornerWeight]

/-- Closed form of the Horner weights: `w_j = ∑_{t ≤ j} c_t α^{j-t}` (with `c_0 = 1`). -/
theorem galoisHornerWeight_eq_sum {F : Type*} [CommRing F] (α : F) (c : ℕ → F) (hc : c 0 = 1) :
    ∀ j : ℕ, galoisHornerWeight α c j = ∑ t ∈ Finset.range (j + 1), c t * α ^ (j - t)
  | 0 => by simp [galoisHornerWeight, hc]
  | (j + 1) => by
      rw [Finset.sum_range_succ, galoisHornerWeight, galoisHornerWeight_eq_sum α c hc j,
        Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro t ht
      have ht' : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have : j + 1 - t = (j - t) + 1 := by omega
      rw [this, pow_succ]
      ring

/-! ## The Horner shift identity -/

/-- On the first `m` coordinates the de Bruijn successor is a plain left shift. -/
theorem deBruijnSucc_castSucc {m : ℕ} (x : Fin (m + 1) → Bool) (b : Bool) (j : Fin m) :
    deBruijnSucc x b (j.castSucc : Fin (m + 1)) = x j.succ := by
  have hne : ¬ ((j.castSucc : Fin (m + 1)).val + 1 = m + 1) := by
    simp only [Fin.val_castSucc]; omega
  have hsucc : (j.castSucc : Fin (m + 1)) + 1 = j.succ := by
    apply Fin.ext
    have hv : ((j.castSucc : Fin (m + 1)) + 1).val = (j.val + 1) % (m + 1) := by
      simp [Fin.add_def]
    rw [hv, Nat.mod_eq_of_lt (by omega)]
    simp
  simp only [deBruijnSucc]
  rw [ite_eq_right hne, hsucc]

/-- At the last coordinate the de Bruijn successor is the wrapped (possibly flipped) first bit. -/
theorem deBruijnSucc_last {m : ℕ} (x : Fin (m + 1) → Bool) (b : Bool) :
    deBruijnSucc x b (Fin.last m) = xor (x 0) b := by
  have hlast : ((Fin.last m : Fin (m + 1)).val + 1 = m + 1) := by simp
  simp only [deBruijnSucc]
  rw [ite_eq_left hlast]

/-- Splitting `galoisEncode` of a de Bruijn successor: the first `m` weighted terms are the
shifted string, and the last (weight-`w_0 = 1`) term is the wrapped bit. -/
theorem galoisEncode_deBruijnSucc_split {F : Type*} [CommRing F] {m : ℕ} (α : F) (c : ℕ → F)
    (x : Fin (m + 1) → Bool) (b : Bool) :
    galoisEncode α c (deBruijnSucc x b)
      = (∑ j : Fin m, (if x j.succ then (1 : F) else 0) * galoisHornerWeight α c (m - j.val))
        + (if xor (x 0) b then (1 : F) else 0) := by
  classical
  rw [galoisEncode, Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [deBruijnSucc_castSucc, Fin.val_castSucc]
  · rw [deBruijnSucc_last]
    simp only [Fin.val_last, Nat.sub_self, galoisHornerWeight, mul_one]

/-- The Horner recursion applied to `α · φ(x)`: using `w_n = 0`, multiplication by `α` shifts
the weights, up to the `c`-correction sum. -/
theorem alpha_mul_galoisEncode_eq {F : Type*} [CommRing F] {m : ℕ} (α : F) (c : ℕ → F)
    (hW : galoisHornerWeight α c (m + 1) = 0) (x : Fin (m + 1) → Bool) :
    α * galoisEncode α c x
        + (∑ i : Fin (m + 1), (if x i then (1 : F) else 0) * c (m + 1 - i.val))
      = ∑ j : Fin m, (if x j.succ then (1 : F) else 0) * galoisHornerWeight α c (m - j.val) := by
  classical
  have key : α * galoisEncode α c x
      = (∑ i : Fin (m + 1), (if x i then (1 : F) else 0) * galoisHornerWeight α c (m + 1 - i.val))
        - (∑ i : Fin (m + 1), (if x i then (1 : F) else 0) * c (m + 1 - i.val)) := by
    rw [galoisEncode, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hidx : m + 1 - i.val = (m - i.val) + 1 := by omega
    simp only [Nat.add_sub_cancel, hidx, galoisHornerWeight]
    ring
  rw [key]
  have hsplit : (∑ i : Fin (m + 1), (if x i then (1 : F) else 0)
        * galoisHornerWeight α c (m + 1 - i.val))
      = ∑ j : Fin m, (if x j.succ then (1 : F) else 0) * galoisHornerWeight α c (m - j.val) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, hW, mul_zero, zero_add]
    refine Finset.sum_congr rfl ?_
    intro j _
    congr 2
    simp
  rw [hsplit]
  ring

/-- **The Horner shift identity.** If the top Horner weight vanishes (`w_n = 0`, which for the
Galois graph is exactly `p(α) = 0`), then the encoding of a de Bruijn successor is `α` times the
encoding, shifted by a correction that lies in the prime subfield. -/
theorem galoisEncode_deBruijnSucc {F : Type*} [CommRing F] {n : ℕ} [NeZero n] (α : F) (c : ℕ → F)
    (hW : galoisHornerWeight α c n = 0) (x : Fin n → Bool) (b : Bool) :
    galoisEncode α c (deBruijnSucc x b)
      = α * galoisEncode α c x
        + (∑ i : Fin n, (if x i then (1 : F) else 0) * c (n - i.val))
        + (if xor (x 0) b then (1 : F) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [galoisEncode_deBruijnSucc_split, alpha_mul_galoisEncode_eq α c hW x]

/-! ## The Horner weight polynomials -/

section Polynomials

open Polynomial

/-- The Horner weight `w_j` over `(ZMod 2)[X]` (i.e. before passing to `AdjoinRoot p`) is monic
of degree exactly `j`. This triangularity is what makes Claim 19's `φ` a bijection. -/
theorem galoisHornerWeight_X_monic (a : ℕ → ZMod 2) (j : ℕ) :
    (galoisHornerWeight (X : (ZMod 2)[X]) (fun k => C (a k)) j).Monic ∧
      (galoisHornerWeight (X : (ZMod 2)[X]) (fun k => C (a k)) j).natDegree = j := by
  induction j with
  | zero => exact ⟨by simp [galoisHornerWeight], by simp [galoisHornerWeight]⟩
  | succ j ih =>
    obtain ⟨hm, hd⟩ := ih
    set w := galoisHornerWeight (X : (ZMod 2)[X]) (fun k => C (a k)) j with hw
    have hXw : ((X : (ZMod 2)[X]) * w).Monic := monic_X.mul hm
    have hXwdeg : ((X : (ZMod 2)[X]) * w).natDegree = j + 1 := by
      rw [Monic.natDegree_mul monic_X hm, natDegree_X, hd, Nat.add_comm]
    have hlt : (C (a (j + 1)) : (ZMod 2)[X]).degree < ((X : (ZMod 2)[X]) * w).degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree hXw.ne_zero, hXwdeg]
      exact_mod_cast Nat.succ_pos j
    refine ⟨?_, ?_⟩
    · show ((X : (ZMod 2)[X]) * w + C (a (j + 1))).Monic
      exact hXw.add_of_left hlt
    · show ((X : (ZMod 2)[X]) * w + C (a (j + 1))).natDegree = j + 1
      rw [natDegree_add_C, hXwdeg]

/-- `∑ i, d_i · w_{n-1-i}`: the `ZMod 2`-linear combination of the Horner weight polynomials
with coefficient vector `d`. `galoisEncode` over `(ZMod 2)[X]` is the special case where `d` is a
`0/1` vector. -/
noncomputable def hornerCombo (a : ℕ → ZMod 2) {n : ℕ} (d : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (d i) * galoisHornerWeight (X : (ZMod 2)[X]) (fun k => C (a k)) (n - 1 - i.val)

theorem hornerCombo_sub (a : ℕ → ZMod 2) {n : ℕ} (d d' : Fin n → ZMod 2) :
    hornerCombo a d - hornerCombo a d' = hornerCombo a (d - d') := by
  simp only [hornerCombo, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub, sub_mul]

theorem hornerCombo_natDegree_le (a : ℕ → ZMod 2) {n : ℕ} (d : Fin n → ZMod 2) :
    (hornerCombo a d).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C]
  have := (galoisHornerWeight_X_monic a (n - 1 - i.val)).2
  omega

/-- **Triangularity.** The Horner weight polynomials are `ZMod 2`-linearly independent: the only
vanishing combination is the trivial one. -/
theorem hornerCombo_eq_zero (a : ℕ → ZMod 2) {n : ℕ} (d : Fin n → ZMod 2)
    (h : hornerCombo a d = 0) : d = 0 := by
  classical
  by_contra hd
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h'
    exact hd (funext fun i => not_not.mp (fun hne => h' ⟨i, hne⟩))
  set S : Finset (Fin n) := Finset.univ.filter (fun i => d i ≠ 0) with hSdef
  have hSne : S.Nonempty := ⟨i, by simp [hSdef, hi]⟩
  set i₀ := S.min' hSne with hi₀def
  have hi₀ne : d i₀ ≠ 0 := by
    have := S.min'_mem hSne
    simpa [hSdef, ← hi₀def] using this
  set k := n - 1 - i₀.val with hk
  have hone : (galoisHornerWeight (X : (ZMod 2)[X]) (fun t => C (a t)) k).coeff k = 1 := by
    have h1 := (galoisHornerWeight_X_monic a k).1
    have h2 := (galoisHornerWeight_X_monic a k).2
    have h3 := h1.coeff_natDegree
    rwa [h2] at h3
  have hcoeff : (hornerCombo a d).coeff k = d i₀ := by
    rw [hornerCombo, finsetSum_coeff, Finset.sum_eq_single i₀]
    · rw [coeff_C_mul, ← hk, hone, mul_one]
    · intro j _ hj
      rcases lt_or_gt_of_ne (fun hval : j.val = i₀.val => hj (Fin.ext hval)) with hlt | hgt
      · have hjS : j ∉ S := fun hmem => absurd (S.min'_le j hmem) (by
          simp only [← hi₀def]
          exact not_le.mpr (Fin.lt_def.mpr hlt))
        have : d j = 0 := by
          by_contra hne
          exact hjS (by simp [hSdef, hne])
        simp [this]
      · have hdeg : (galoisHornerWeight (X : (ZMod 2)[X]) (fun t => C (a t))
            (n - 1 - j.val)).natDegree < k := by
          rw [(galoisHornerWeight_X_monic a (n - 1 - j.val)).2, hk]
          have := j.isLt
          have := i₀.isLt
          omega
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [h] at hcoeff
  exact hi₀ne (by simpa using hcoeff.symm)

end Polynomials

/-! ## Claim 19: `G_n ≅ B_n` -/

section Claim19

open Polynomial

/-- Claim 19's coefficient sequence: writing `p(X) = X^n + c₁X^{n-1} + ⋯ + c_n`,
`c_j` is `p.coeff (n - j)`. (In particular `c_0 = p.coeff n = 1`.) -/
def galoisCoeff (p : (ZMod 2)[X]) (n j : ℕ) : ZMod 2 := p.coeff (n - j)

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

/-- `w_n = p(α) = 0`: the top Horner weight is exactly the defining relation of `AdjoinRoot p`.
This is the hypothesis `hW` of `galoisEncode_deBruijnSucc`. -/
theorem galoisHornerWeight_root_eq_zero (p : (ZMod 2)[X]) (hmonic : p.Monic) {n : ℕ}
    (hdeg : p.natDegree = n) :
    galoisHornerWeight (AdjoinRoot.root p) (fun j => AdjoinRoot.of p (galoisCoeff p n j)) n = 0 := by
  have hc0 : AdjoinRoot.of p (galoisCoeff p n 0) = 1 := by
    have h : galoisCoeff p n 0 = 1 := by
      simp only [galoisCoeff, Nat.sub_zero, ← hdeg]
      exact hmonic.coeff_natDegree
    rw [h, map_one]
  rw [galoisHornerWeight_eq_sum _ _ hc0]
  calc ∑ t ∈ Finset.range (n + 1),
        AdjoinRoot.of p (galoisCoeff p n t) * AdjoinRoot.root p ^ (n - t)
      = ∑ t ∈ Finset.range (n + 1),
          (fun s => AdjoinRoot.of p (p.coeff s) * AdjoinRoot.root p ^ s) (n - t) :=
        Finset.sum_congr rfl (fun t _ => by simp [galoisCoeff])
    _ = ∑ s ∈ Finset.range (n + 1), AdjoinRoot.of p (p.coeff s) * AdjoinRoot.root p ^ s := by
        simpa using
          Finset.sum_range_reflect
            (fun s => AdjoinRoot.of p (p.coeff s) * AdjoinRoot.root p ^ s) (n + 1)
    _ = 0 := by
        rw [← hdeg, ← Polynomial.eval₂_eq_sum_range]
        exact AdjoinRoot.eval₂_root p

/-- Claim 19's map `φ`, concretely: `φ(x) = ∑_i x_i · w_{n-1-i}` in `AdjoinRoot p`. -/
noncomputable def galoisPhi (p : (ZMod 2)[X]) (n : ℕ) (x : Fin n → Bool) : AdjoinRoot p :=
  galoisEncode (AdjoinRoot.root p) (fun j => AdjoinRoot.of p (galoisCoeff p n j)) x

theorem galoisPhi_injective (p : (ZMod 2)[X]) {n : ℕ}
    (hdeg : p.natDegree = n) : Function.Injective (galoisPhi p n) := by
  classical
  intro x y hxy
  set a : ℕ → ZMod 2 := galoisCoeff p n with ha
  set dx : Fin n → ZMod 2 := fun i => if x i then (1 : ZMod 2) else 0 with hdx
  set dy : Fin n → ZMod 2 := fun i => if y i then (1 : ZMod 2) else 0 with hdy
  have hcombo : ∀ z : Fin n → Bool,
      galoisEncode (X : (ZMod 2)[X]) (fun k => C (a k)) z
        = hornerCombo a (fun i => if z i then (1 : ZMod 2) else 0) := by
    intro z
    rw [galoisEncode, hornerCombo]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    split <;> simp
  have hmap : ∀ z : Fin n → Bool,
      AdjoinRoot.mk p (galoisEncode (X : (ZMod 2)[X]) (fun k => C (a k)) z) = galoisPhi p n z := by
    intro z
    rw [galoisPhi, map_galoisEncode (AdjoinRoot.mk p)]
    simp only [AdjoinRoot.mk_X, AdjoinRoot.mk_C, ha]
  have hQ : AdjoinRoot.mk p (hornerCombo a dx) = AdjoinRoot.mk p (hornerCombo a dy) := by
    rw [hdx, hdy, ← hcombo, ← hcombo, hmap, hmap]
    exact hxy
  have hdvd : p ∣ hornerCombo a (dx - dy) := by
    rw [← hornerCombo_sub]
    exact AdjoinRoot.mk_eq_mk.mp hQ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    funext i
    exact i.elim0
  have hlt : (hornerCombo a (dx - dy)).natDegree < p.natDegree := by
    have hle := hornerCombo_natDegree_le a (dx - dy)
    omega
  have hd : dx - dy = 0 :=
    hornerCombo_eq_zero a _ (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hlt)
  funext i
  have hi : dx i = dy i := by
    have := congrFun hd i
    simpa [Pi.sub_apply, sub_eq_zero] using this
  rw [hdx, hdy] at hi
  simp only at hi
  cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- **The core of Claim 19.** `φ(ϱ_b(x)) = α·φ(x) + (b ⊕ s)` for a bit `s = s(x)` depending only
on `x`: the paper's "(not necessarily in that order)", made explicit. -/
theorem galoisPhi_deBruijnSucc (p : (ZMod 2)[X]) (hmonic : p.Monic) {n : ℕ} [NeZero n]
    (hdeg : p.natDegree = n) (x : Fin n → Bool) :
    ∃ s : Bool, ∀ b : Bool,
      galoisPhi p n (deBruijnSucc x b)
        = galoisSucc (AdjoinRoot.root p) (galoisPhi p n x) (xor s b) := by
  classical
  set a : ℕ → ZMod 2 := galoisCoeff p n with ha
  set κ : ZMod 2 := ∑ i : Fin n, (if x i then (1 : ZMod 2) else 0) * a (n - i.val) with hκ
  obtain ⟨k, hk⟩ : ∃ k : Bool, κ = (if k then (1 : ZMod 2) else 0) := by
    rcases zmod_two_eq_zero_or_one κ with h | h
    · exact ⟨false, by simp [h]⟩
    · exact ⟨true, by simp [h]⟩
  have hxorZ : ∀ u v : Bool,
      ((if u then (1 : ZMod 2) else 0) + (if v then (1 : ZMod 2) else 0))
        = (if xor u v then (1 : ZMod 2) else 0) := by decide
  have hxorA : ∀ u v : Bool,
      ((if u then (1 : AdjoinRoot p) else 0) + (if v then (1 : AdjoinRoot p) else 0))
        = (if xor u v then (1 : AdjoinRoot p) else 0) := by
    intro u v
    have h := congrArg (AdjoinRoot.of p) (hxorZ u v)
    simpa only [map_add, apply_ite (AdjoinRoot.of p), map_one, map_zero] using h
  have hsum : (∑ i : Fin n, (if x i then (1 : AdjoinRoot p) else 0)
        * AdjoinRoot.of p (a (n - i.val))) = AdjoinRoot.of p κ := by
    rw [hκ, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul]
    congr 1
    split <;> simp
  refine ⟨xor k (x 0), fun b => ?_⟩
  rw [galoisPhi, galoisPhi, galoisSucc,
    galoisEncode_deBruijnSucc _ _ (galoisHornerWeight_root_eq_zero p hmonic hdeg) x b, ← ha,
    hsum, hk]
  simp only [apply_ite (AdjoinRoot.of p), map_one, map_zero]
  rw [add_assoc, hxorA, Bool.xor_assoc]

/-- **Claim 19**: the Galois graph `G_n` is isomorphic to the de Bruijn graph
`B_n`. The conclusion is an equality of the two-element out-neighbourhood *sets*, faithful to the
paper's own "(not necessarily in that order)". -/
theorem galoisGraph_iso_deBruijn (n : ℕ) [NeZero n]
    (p : Polynomial (ZMod 2)) (hmonic : p.Monic) (hirr : Irreducible p) (hdeg : p.natDegree = n) :
    ∃ e : (Fin n → Bool) ≃ AdjoinRoot p,
      ∀ x : Fin n → Bool,
        ({e (deBruijnSucc x false), e (deBruijnSucc x true)} : Set (AdjoinRoot p)) =
          {galoisSucc (AdjoinRoot.root p) (e x) false,
            galoisSucc (AdjoinRoot.root p) (e x) true} := by
  classical
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hp0 : p ≠ 0 := hmonic.ne_zero
  let _ : Fintype (AdjoinRoot p) := Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  have hcard : Fintype.card (AdjoinRoot p) = 2 ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2)]
    simp [(AdjoinRoot.powerBasis hp0).finrank, hdeg]
  have hbij : Function.Bijective (galoisPhi p n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨galoisPhi_injective p hdeg, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun x => ?_⟩
  obtain ⟨s, hs⟩ := galoisPhi_deBruijnSucc p hmonic hdeg x
  simp only [Equiv.ofBijective_apply, hs]
  cases s
  · simp
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]
    exact Set.pair_comm _ _

end Claim19

/-! ## Claim 20: the block form -/

section Claim20

open Polynomial

/-- The interleaving in the proof of Claim 20: coordinate `t` of block `j` is the bit at position
`j + m·t`. Shuffling the `b_i` into these `m` interleaved blocks is exactly the paper's own
"Shuffling the order of `b_i`'s". -/
def interleaveIdx (m k : ℕ) (j : Fin m) (t : Fin k) : Fin (m * k) :=
  ⟨j.val + m * t.val, by
    have hj := j.isLt
    have ht : t.val + 1 ≤ k := t.isLt
    have h1 : m * (t.val + 1) ≤ m * k := Nat.mul_le_mul_left m ht
    have h2 : m * (t.val + 1) = m * t.val + m := by ring
    omega⟩

@[simp] theorem interleaveIdx_val (m k : ℕ) (j : Fin m) (t : Fin k) :
    (interleaveIdx m k j t).val = j.val + m * t.val := rfl

/-- Block `j` of an `m·k`-bit string. -/
def deBruijnBlock {m k : ℕ} (x : Fin (m * k) → Bool) (j : Fin m) : Fin k → Bool :=
  fun t => x (interleaveIdx m k j t)

theorem exists_interleave {m k : ℕ} [NeZero m] (i : Fin (m * k)) :
    ∃ (j : Fin m) (t : Fin k), interleaveIdx m k j t = i := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨⟨i.val % m, Nat.mod_lt _ hm⟩, ⟨i.val / m, ?_⟩, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hm]
    have h := i.isLt
    have hc : m * k = k * m := Nat.mul_comm m k
    omega
  · apply Fin.ext
    simpa using Nat.mod_add_div i.val m

/-- On every block but the last, the `mk`-bit de Bruijn shift is a *block* shift. -/
theorem deBruijnBlock_deBruijnSucc_ne {m k : ℕ} [NeZero m] [NeZero (m * k)]
    (x : Fin (m * k) → Bool) (b : Bool) (j : Fin m) (hj : j.val + 1 ≠ m) :
    deBruijnBlock (deBruijnSucc x b) j = deBruijnBlock x (j + 1) := by
  funext t
  have hjlt : j.val + 1 < m := by have := j.isLt; omega
  have hj1 : ((j + 1 : Fin m)).val = j.val + 1 := by
    have hv : ((j + 1 : Fin m)).val = (j.val + 1) % m := by simp [Fin.add_def]
    rw [hv, Nat.mod_eq_of_lt hjlt]
  have hval : (interleaveIdx m k j t).val = j.val + m * t.val := rfl
  have hcond : ¬ ((interleaveIdx m k j t).val + 1 = m * k) := by
    rw [hval]
    have htk : t.val < k := t.isLt
    have h1 : m * k = m * t.val + m * (k - t.val) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : m ≤ m * (k - t.val) := Nat.le_mul_of_pos_right m (by omega)
    omega
  show deBruijnSucc x b (interleaveIdx m k j t) = x (interleaveIdx m k (j + 1) t)
  simp only [deBruijnSucc]
  rw [ite_eq_right hcond]
  congr 1
  apply Fin.ext
  have hlt : (interleaveIdx m k j t).val + 1 < m * k := by
    have h := (interleaveIdx m k j t).isLt
    omega
  have hv : ((interleaveIdx m k j t + 1 : Fin (m * k))).val
      = ((interleaveIdx m k j t).val + 1) % (m * k) := by simp [Fin.add_def]
  rw [hv, Nat.mod_eq_of_lt hlt]
  simp only [interleaveIdx_val, hj1]
  omega

/-- On the last block, the `mk`-bit de Bruijn shift is the `k`-bit de Bruijn shift of block `0`.
This is the whole content of Claim 20's shuffle. -/
theorem deBruijnBlock_deBruijnSucc_last {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (x : Fin (m * k) → Bool) (b : Bool) (j : Fin m) (hj : j.val + 1 = m) :
    deBruijnBlock (deBruijnSucc x b) j = deBruijnSucc (deBruijnBlock x 0) b := by
  funext t
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hval : (interleaveIdx m k j t).val = j.val + m * t.val := rfl
  have hzero : interleaveIdx m k (0 : Fin m) (0 : Fin k) = (0 : Fin (m * k)) := by
    apply Fin.ext; simp
  show deBruijnSucc x b (interleaveIdx m k j t)
      = deBruijnSucc (fun s : Fin k => x (interleaveIdx m k 0 s)) b t
  simp only [deBruijnSucc]
  by_cases ht : t.val + 1 = k
  · have hcond : (interleaveIdx m k j t).val + 1 = m * k := by
      rw [hval]
      have h1 : m * k = m * (t.val + 1) := by rw [ht]
      have h2 : m * (t.val + 1) = m * t.val + m := by ring
      omega
    rw [ite_eq_left hcond, ite_eq_left ht, hzero]
  · have hcond : ¬ ((interleaveIdx m k j t).val + 1 = m * k) := by
      rw [hval]
      have htk : t.val < k := t.isLt
      have h1 : m * k = m * (t.val + 1) + m * (k - (t.val + 1)) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : m ≤ m * (k - (t.val + 1)) := Nat.le_mul_of_pos_right m (by omega)
      have h3 : m * (t.val + 1) = m * t.val + m := by ring
      omega
    rw [ite_eq_right hcond, ite_eq_right ht]
    congr 1
    apply Fin.ext
    have hlt : (interleaveIdx m k j t).val + 1 < m * k := by
      have h := (interleaveIdx m k j t).isLt
      omega
    have hv : ((interleaveIdx m k j t + 1 : Fin (m * k))).val
        = ((interleaveIdx m k j t).val + 1) % (m * k) := by simp [Fin.add_def]
    have ht1 : ((t + 1 : Fin k)).val = t.val + 1 := by
      have hv' : ((t + 1 : Fin k)).val = (t.val + 1) % k := by simp [Fin.add_def]
      rw [hv', Nat.mod_eq_of_lt (by have := t.isLt; omega)]
    rw [hv, Nat.mod_eq_of_lt hlt]
    simp only [interleaveIdx_val, ht1, Fin.val_zero, Nat.zero_add]
    have h4 : m * (t.val + 1) = m * t.val + m := by ring
    omega

/-- Claim 20's map: apply Claim 19's `φ` to each of the `m` interleaved blocks. -/
noncomputable def galoisBlockEncode (p : (ZMod 2)[X]) (m k : ℕ) (x : Fin (m * k) → Bool) :
    Fin m → AdjoinRoot p :=
  fun j => galoisPhi p k (deBruijnBlock x j)

theorem galoisBlockEncode_injective (p : (ZMod 2)[X]) {m k : ℕ} [NeZero m]
    (hdeg : p.natDegree = k) : Function.Injective (galoisBlockEncode p m k) := by
  intro x y h
  funext i
  obtain ⟨j, t, hjt⟩ := exists_interleave (m := m) (k := k) i
  have hb : deBruijnBlock x j = deBruijnBlock y j :=
    galoisPhi_injective p hdeg (congrFun h j)
  have ht := congrFun hb t
  simp only [deBruijnBlock, hjt] at ht
  exact ht

/-- **The core of Claim 20.** The same "up to a global bit flip `s`" form as Claim 19. -/
theorem galoisBlockEncode_deBruijnSucc (p : (ZMod 2)[X]) (hmonic : p.Monic) {m k : ℕ}
    [NeZero m] [NeZero k] [NeZero (m * k)] (hdeg : p.natDegree = k) (x : Fin (m * k) → Bool) :
    ∃ s : Bool, ∀ b : Bool,
      galoisBlockEncode p m k (deBruijnSucc x b)
        = galoisBlockSucc (AdjoinRoot.root p) (galoisBlockEncode p m k x) (xor s b) := by
  obtain ⟨s, hs⟩ := galoisPhi_deBruijnSucc p hmonic hdeg (deBruijnBlock x 0)
  refine ⟨s, fun b => ?_⟩
  funext j
  by_cases hj : j.val + 1 = m
  · rw [galoisBlockEncode, deBruijnBlock_deBruijnSucc_last x b j hj, hs b, galoisBlockSucc,
      ite_eq_left hj, galoisSucc]
    rfl
  · rw [galoisBlockEncode, deBruijnBlock_deBruijnSucc_ne x b j hj, galoisBlockSucc, ite_eq_right hj]
    rfl

/-! ### Homogeneous block coordinates -/

/-- The homogeneous point `(layer · row, layer) ∈ H^{m+1}` of a block row `row ∈ H^m` at layer
value `layer`. -/
def homogeneousBlockPoint {m : ℕ} {H : Type*} [CommRing H]
    (row : Fin m → H) (layer : H) : Fin (m + 1) → H :=
  Fin.snoc (fun i => layer * row i) layer

/-- The homogeneous form of the block successor `galoisBlockSucc`: with last coordinate `ℓ`,
entry `i < m - 1` becomes `α · x_{i+1}`, entry `m - 1` becomes `α² x_0 + α ℓ` (the `+ α ℓ` only
when `b`), and the last coordinate becomes `α ℓ`. The affine `+1` of `galoisBlockSucc` becomes
the term `α ℓ`, so the map is linear in `x`. -/
def homogeneousBlockSucc {m : ℕ} [NeZero m] {H : Type*} [CommRing H]
    (α : H) (x : Fin (m + 1) → H) (b : Bool) : Fin (m + 1) → H :=
  Fin.snoc
    (fun i : Fin m =>
      if i.val + 1 = m then
        α ^ 2 * x 0 + if b then α * x (Fin.last m) else 0
      else α * x ((i + 1).castSucc))
    (α * x (Fin.last m))

/-- Homogenization intertwines the successors: the homogeneous point of `galoisBlockSucc α row b`
at layer `α · layer` is `homogeneousBlockSucc α` applied to the homogeneous point of `row` at
`layer`. -/
theorem homogeneousBlockPoint_galoisBlockSucc {m : ℕ} [NeZero m]
    {H : Type*} [CommRing H] (α layer : H) (row : Fin m → H) (b : Bool) :
    homogeneousBlockPoint (galoisBlockSucc α row b) (α * layer) =
      homogeneousBlockSucc α (homogeneousBlockPoint row layer) b := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [homogeneousBlockPoint, homogeneousBlockSucc]
  | cast i =>
      by_cases hi : i.val + 1 = m
      · simp [homogeneousBlockPoint, homogeneousBlockSucc, galoisBlockSucc, hi]
        cases b <;> simp <;> ring
      · simp [homogeneousBlockPoint, homogeneousBlockSucc, galoisBlockSucc, hi]
        ring

/-- The homogeneous embedding of the extended de Bruijn graph: a vertex `(x, j)` goes to the
homogeneous point of the block encoding `galoisBlockEncode p m k x` at layer value `α^j`. -/
noncomputable def homogeneousExtendedEncode (p : (ZMod 2)[X]) (m k : ℕ)
    (v : ExtendedDeBruijnVertex (m * k)) : Fin (m + 1) → AdjoinRoot p :=
  homogeneousBlockPoint (galoisBlockEncode p m k v.1)
    (AdjoinRoot.root p ^ (v.2 : ℕ))

/-- For a vertex `v` with layer `j < 5mk`, the images of its two de Bruijn successors at layer
`j + 1` are, as a set, the two images of `homogeneousExtendedEncode v` under
`homogeneousBlockSucc α`. -/
theorem homogeneousExtendedEncode_succ (p : (ZMod 2)[X]) (hmonic : p.Monic)
    {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (hdeg : p.natDegree = k) (v : ExtendedDeBruijnVertex (m * k))
    (hv : (v.2 : ℕ) < 5 * (m * k)) :
    ({homogeneousExtendedEncode p m k
          (deBruijnSucc v.1 false, ⟨(v.2 : ℕ) + 1, by omega⟩),
        homogeneousExtendedEncode p m k
          (deBruijnSucc v.1 true, ⟨(v.2 : ℕ) + 1, by omega⟩)} :
        Set (Fin (m + 1) → AdjoinRoot p)) =
      {homogeneousBlockSucc (AdjoinRoot.root p) (homogeneousExtendedEncode p m k v) false,
        homogeneousBlockSucc (AdjoinRoot.root p) (homogeneousExtendedEncode p m k v) true} := by
  obtain ⟨s, hs⟩ := galoisBlockEncode_deBruijnSucc p hmonic hdeg v.1
  have key : ∀ b : Bool,
      homogeneousExtendedEncode p m k
          (deBruijnSucc v.1 b, ⟨(v.2 : ℕ) + 1, by omega⟩) =
        homogeneousBlockSucc (AdjoinRoot.root p)
          (homogeneousExtendedEncode p m k v) (xor s b) := by
    intro b
    rw [homogeneousExtendedEncode, homogeneousExtendedEncode, hs b]
    rw [show AdjoinRoot.root p ^ ((v.2 : ℕ) + 1) =
        AdjoinRoot.root p * AdjoinRoot.root p ^ (v.2 : ℕ) by
      rw [pow_succ]
      ring]
    exact homogeneousBlockPoint_galoisBlockSucc _ _ _ _
  simp only [key]
  cases s
  · simp
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]
    exact Set.pair_comm _ _

/-- If `p` is irreducible of degree `k` and `5mk < orderOf α`, the homogeneous embedding is
injective: the last coordinate `α^j` recovers the layer `j`, and the nonzero scale `α^j` then
cancels from the block encoding. -/
theorem homogeneousExtendedEncode_injective (p : (ZMod 2)[X])
    {m k : ℕ} [NeZero m] [NeZero k] [NeZero (m * k)]
    (hirr : Irreducible p) (hdeg : p.natDegree = k)
    (hord : 5 * (m * k) < orderOf (AdjoinRoot.root p)) :
    Function.Injective (homogeneousExtendedEncode p m k) := by
  classical
  let : Fact (Irreducible p) := ⟨hirr⟩
  intro v w h
  let α := AdjoinRoot.root p
  have hordα : 5 * (m * k) < orderOf α := by simpa [α] using hord
  have hα : α ≠ 0 := by
    intro hzero
    have hmk : 0 < m * k := Nat.pos_of_ne_zero (NeZero.ne (m * k))
    have horder : 1 < orderOf α := by omega
    simp [hzero] at horder
  have hlast : α ^ (v.2 : ℕ) = α ^ (w.2 : ℕ) := by
    have h' := congrFun h (Fin.last m)
    simpa [homogeneousExtendedEncode, homogeneousBlockPoint, α] using h'
  have hvmem : (v.2 : ℕ) ∈ Set.Iio (orderOf α) := by
    simp only [Set.mem_Iio]
    have := v.2.isLt
    omega
  have hwmem : (w.2 : ℕ) ∈ Set.Iio (orderOf α) := by
    simp only [Set.mem_Iio]
    have := w.2.isLt
    omega
  have hlayer : (v.2 : ℕ) = (w.2 : ℕ) :=
    pow_injOn_Iio_orderOf hvmem hwmem hlast
  have hscale : α ^ (v.2 : ℕ) ≠ 0 := pow_ne_zero _ hα
  have hrow : galoisBlockEncode p m k v.1 = galoisBlockEncode p m k w.1 := by
    funext i
    have h' := congrFun h i.castSucc
    have hs : α ^ (v.2 : ℕ) * galoisBlockEncode p m k v.1 i =
        α ^ (v.2 : ℕ) * galoisBlockEncode p m k w.1 i := by
      simpa [homogeneousExtendedEncode, homogeneousBlockPoint, α, hlayer] using h'
    exact mul_left_cancel₀ hscale hs
  exact Prod.ext (galoisBlockEncode_injective p hdeg hrow) (Fin.ext hlayer)

/-- **Claim 20**: for `m ∣ n`, the block graph on `H^m`,
`H = GF(2^{n/m}) = AdjoinRoot p`, is isomorphic to the de Bruijn graph `B_n`. -/
theorem galoisBlockGraph_iso_deBruijn (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ∣ n)
    (p : Polynomial (ZMod 2)) (hmonic : p.Monic) (hirr : Irreducible p)
    (hdeg : p.natDegree = n / m) :
    ∃ e : (Fin n → Bool) ≃ (Fin m → AdjoinRoot p),
      ∀ x : Fin n → Bool,
        ({e (deBruijnSucc x false), e (deBruijnSucc x true)} : Set (Fin m → AdjoinRoot p)) =
          {galoisBlockSucc (AdjoinRoot.root p) (e x) false,
            galoisBlockSucc (AdjoinRoot.root p) (e x) true} := by
  classical
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨k, rfl⟩ := hmn
  have hk : p.natDegree = k := by
    rwa [Nat.mul_div_cancel_left k hm] at hdeg
  have : NeZero k := ⟨by
    intro h
    exact (NeZero.ne (m * k)) (by simp [h])⟩
  have hp0 : p ≠ 0 := hmonic.ne_zero
  let _ : Fintype (AdjoinRoot p) := Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
  have hcard : Fintype.card (AdjoinRoot p) = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2)]
    simp [(AdjoinRoot.powerBasis hp0).finrank, hk]
  have hcards : Fintype.card (Fin (m * k) → Bool) = Fintype.card (Fin m → AdjoinRoot p) := by
    simp [hcard, ← pow_mul, Nat.mul_comm]
  have hbij : Function.Bijective (galoisBlockEncode p m k) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨galoisBlockEncode_injective p hk, hcards⟩
  refine ⟨Equiv.ofBijective _ hbij, fun x => ?_⟩
  obtain ⟨s, hs⟩ := galoisBlockEncode_deBruijnSucc p hmonic hk x
  simp only [Equiv.ofBijective_apply, hs]
  cases s
  · simp
  · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]
    exact Set.pair_comm _ _

end Claim20

/-! ## Proposition 21: the extended de Bruijn graph -/

section Prop21

open Polynomial

/-- `𝒞 = {1, α, …, α^L}` (with `L = 5n`). -/
def cyclePowers {H : Type*} [Monoid H] [DecidableEq H] (α : H) (L : ℕ) : Finset H :=
  (Finset.range (L + 1)).image (fun j => α ^ j)

/-- `|𝒞| = L + 1`, provided `α` has multiplicative order `> L`. This is where Proposition 21
needs `α` to be a *primitive* element, unlike Claim 19. -/
theorem card_cyclePowers {H : Type*} [Monoid H] [DecidableEq H] (α : H) (L : ℕ)
    (hord : L < orderOf α) : (cyclePowers α L).card = L + 1 := by
  rw [cyclePowers, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a ∈ Set.Iio (orderOf α) := by
    simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢
    omega
  have hb' : b ∈ Set.Iio (orderOf α) := by
    simp only [Finset.coe_range, Set.mem_Iio] at hb ⊢
    omega
  exact pow_injOn_Iio_orderOf ha' hb' hab

/-- `ϱ_1`, `ϱ_2` on all of `H^{m+1}`: the block shift on the first `m`
coordinates, and plain multiplication by `α` on the layer coordinate. -/
def galoisExtendedSucc {m : ℕ} [NeZero m] {H : Type*} [CommRing H] (α : H)
    (v : Fin (m + 1) → H) (b : Bool) : Fin (m + 1) → H :=
  Fin.snoc (galoisBlockSucc α (fun i : Fin m => v i.castSucc) b) (α * v (Fin.last m))

/-- **Proposition 21**: the extended de Bruijn graph on `(5n+1)·2^n`
vertices embeds into `H^{m+1}` (`H = GF(2^{n/m}) = AdjoinRoot p`) with the layer coordinate
carried by `α^j`, and the embedding preserves out-neighbourhoods on the first `5n` layers.
The hypothesis `hord : 5n < orderOf α` is the one the paper leaves unstated (module docstring).

Stated as an injection whose last coordinate is `α^{layer}` (so the image of the layer
coordinate is `𝒞 = cyclePowers α (5n)`), rather than as an `Equiv` onto a `Finset` subtype. -/
theorem extendedDeBruijn_iso_galoisCycle (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ∣ n)
    (p : Polynomial (ZMod 2)) (hmonic : p.Monic) (hirr : Irreducible p)
    (hdeg : p.natDegree = n / m) (hord : 5 * n < orderOf (AdjoinRoot.root p)) :
    ∃ e : ExtendedDeBruijnVertex n → (Fin (m + 1) → AdjoinRoot p),
      Function.Injective e ∧
      (∀ v : ExtendedDeBruijnVertex n, e v (Fin.last m) = AdjoinRoot.root p ^ (v.2 : ℕ)) ∧
      (∀ (v : ExtendedDeBruijnVertex n) (hv : (v.2 : ℕ) < 5 * n),
        ({e (deBruijnSucc v.1 false, ⟨(v.2 : ℕ) + 1, by omega⟩),
            e (deBruijnSucc v.1 true, ⟨(v.2 : ℕ) + 1, by omega⟩)} :
              Set (Fin (m + 1) → AdjoinRoot p))
          = {galoisExtendedSucc (AdjoinRoot.root p) (e v) false,
              galoisExtendedSucc (AdjoinRoot.root p) (e v) true}) := by
  classical
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨k, rfl⟩ := hmn
  have hk : p.natDegree = k := by rwa [Nat.mul_div_cancel_left k hm] at hdeg
  have : NeZero k := ⟨fun h => (NeZero.ne (m * k)) (by simp [h])⟩
  set α := AdjoinRoot.root p with hα
  refine ⟨fun v => Fin.snoc (galoisBlockEncode p m k v.1) (α ^ (v.2 : ℕ)), ?_, ?_, ?_⟩
  · intro v w h
    have hlast : α ^ (v.2 : ℕ) = α ^ (w.2 : ℕ) := by
      have h' := congrFun h (Fin.last m)
      simpa using h'
    have hvmem : (v.2 : ℕ) ∈ Set.Iio (orderOf α) := by
      have := v.2.isLt
      simp only [Set.mem_Iio]
      omega
    have hwmem : (w.2 : ℕ) ∈ Set.Iio (orderOf α) := by
      have := w.2.isLt
      simp only [Set.mem_Iio]
      omega
    have h2 : (v.2 : ℕ) = (w.2 : ℕ) := pow_injOn_Iio_orderOf hvmem hwmem hlast
    have h1 : galoisBlockEncode p m k v.1 = galoisBlockEncode p m k w.1 := by
      funext i
      have h' := congrFun h i.castSucc
      simpa using h'
    exact Prod.ext (galoisBlockEncode_injective p hk h1) (Fin.ext h2)
  · intro v
    simp
  · intro v hv
    obtain ⟨s, hs⟩ := galoisBlockEncode_deBruijnSucc p hmonic hk v.1
    have hcast : (fun i : Fin m =>
        (Fin.snoc (galoisBlockEncode p m k v.1) (α ^ (v.2 : ℕ)) :
          Fin (m + 1) → AdjoinRoot p) i.castSucc) = galoisBlockEncode p m k v.1 := by
      funext i
      simp
    have key : ∀ b : Bool,
        (Fin.snoc (galoisBlockEncode p m k (deBruijnSucc v.1 b)) (α ^ ((v.2 : ℕ) + 1)) :
            Fin (m + 1) → AdjoinRoot p)
          = galoisExtendedSucc α
              (Fin.snoc (galoisBlockEncode p m k v.1) (α ^ (v.2 : ℕ))) (xor s b) := by
      intro b
      rw [galoisExtendedSucc, hcast, hs b]
      congr 1
      rw [Fin.snoc_last, pow_succ, mul_comm]
    simp only [key]
    cases s
    · simp
    · simp only [Bool.xor_false, Bool.xor_true, Bool.not_true]
      exact Set.pair_comm _ _

end Prop21

end
end PCP.HarshaSudan
