import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.AgreementTest.Occurrence
import UniqueGames.DKKMS.Reduction.Weight
import Probability.Average.Lemmas

/-!
# DKKMS Section 5.2, step 5 of the soundness proof: the two players' answers

This file proves the parts of the fifth step of the proof of the soundness lemma (Section 5.2 of
Dinur, Khot, Kindler, Minzer and Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*; the lemma is `lem_s` in `UniqueGames.DKKMS.Soundness.LemS`) that do not depend on
the outer PCP game itself.  In §5.2 of the paper, that step is:

> Assume `E₁ ∧ E₂ ∧ E₃` and suppose the first player chooses `(f,W) ∈ M_Q^τ(F_U)`, completing `f`
> to `X_U` with `i = codim(W)` random coins. … `(f|_{W∩X_V}, W∩X_V)` `η`-occurs w.r.t. `Q` in
> `F_V`, so there is `(f₁,W₁) ∈ M_Q^η(F_V)` with `W₁ ⊇ W∩X_V` and `f₁|_{W∩X_V} = f|_{W∩X_V}`.
> The second player chooses `(f₁,W₁)` with probability at least `1/M`, `M = |M_Q^η(F_V)|`; if it
> does, then with probability at least `2^{-i} ≥ 2^{-r}` over the first player's coins the players
> win.

Three of the four ingredients of that paragraph are here, each stated without reference to the
game:

* **the second player's answer**, `exists_qList_extends`: an occurring pair is extended by a
  maximal one of no larger codimension.  This is `exists_maximal_extension` plus the
  codimension count that `M_Q^η` requires;
* **the selection bound**, `inv_le_avg_indicator` together with `exists_fin_family_of_card_le`:
  a list of size at most `N` can be enumerated by `Fin N`, and a uniform index then selects any
  prescribed member with probability at least `1/N`.  `N` is the `2^q 2^{8r²ℓ} η_r^{-exp r}` of
  the first main lemma of §3.5, and it does not depend on `k`;
* **the agreement event**, `inv_pow_le_avg_indicator_of_finrank_le`, the probability that a
  uniform seed lands in a prescribed fiber of a linear map, together with the annihilator
  computation `range_annihRes` that identifies the fiber in question.  This is where the
  `2^{-i}` comes from: extending `f` from `W` to `X_U` by uniform coins makes the induced
  functional on `X_V` uniform among the extensions of `f|_{W∩X_V}`, of which there are `2^i`.

The fourth ingredient, combining these into a bound on `outerValue`, needs the game and is in
`UniqueGames.DKKMS.Soundness.LemS`.  The file ends with the exchange of averages over the
players' random seed with the expectations of the outer game.

## The `2^{-i}`, precisely

Player 1's answer is a vector `a` of the ambient space whose induced functional on `W` is `f`;
the set of such `a` is a coset of the annihilator `annih W`, and the coins choose a uniform
element of it.  Player 2's answer `b` induces `f₁` on `W₁ ⊇ W ∩ X_V`, so `a` and `b` already
agree on `W ∩ X_V`, and the players win exactly when they agree on all of `X_V`.  The map

    `annih W → LocalFun X_V`,   `u ↦ u|_{X_V}`

has image exactly the functionals on `X_V` vanishing on `W ∩ X_V` (`range_annihRes`), a space
of dimension `dim X_V - dim(W ∩ X_V) = i` when the dimension count of the auxiliary lemma
(`lem_aux`) holds.  So the difference `(b - a)|_{X_V}` is hit, and is hit with probability
`2^{-i}`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

/-! ## The second player's answer -/

section PlayerTwo

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V] {ell : ℕ}

/-- **The second player's answer exists.**  A pair that `η`-occurs relative to `Q` is extended by
a maximal one, whose codimension is no larger, so the extension is a member of the `Q`-list
`M_Q^η(F)` in the codimension-restricted sense that `qList_nonempty_and_small` uses.

This is the formal content of the paper's "there is some `(f₁,W₁) ∈ M_Q^η(F_V)` such that
`W₁ ⊇ W ∩ X_V` and `f₁|_{W∩X_V} = f|_{W∩X_V}`": `Extends p p₁` is exactly those two clauses. -/
theorem exists_qList_extends (F : Assignment ell V) (η : ℕ → ℝ) (Q : Submodule F2 V)
    (p : Pair V) (hocc : OccursQ F η Q p) {r : ℕ} (hr : submoduleCodim p.W ≤ r) :
    ∃ p₁ ∈ QList F η Q, submoduleCodim p₁.W ≤ r ∧ Extends p p₁ := by
  obtain ⟨p₁, hext, hmax⟩ := exists_maximal_extension F η Q p hocc
  exact ⟨p₁, hmax, le_trans (submoduleCodim_le_of_le hext.choose) hr, hext⟩

end PlayerTwo

/-! ## Finiteness of the objects the second player chooses among -/

section Finiteness

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-- A pair is the same data as a dependent pair. -/
def pairEquivSigma : Pair V ≃ Σ W : Submodule F2 V, LocalFun W where
  toFun p := ⟨p.W, p.g⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteSubmodule [Finite V] : Finite (Submodule F2 V) :=
  Finite.of_injective (fun p : Submodule F2 V => (p : Set V)) SetLike.coe_injective

instance instFinitePair [Finite V] : Finite (Pair V) :=
  Finite.of_equiv _ pairEquivSigma.symm

end Finiteness

/-! ## The selection bound

The second player picks a member of its `Q`-list; the list has at most `M` members, so a uniform
choice hits any prescribed one with probability at least `1/M`.  Formally the choice is a uniform
index into an enumeration by `Fin N` for any `N ≥ M`, which makes the second player's
randomness a fixed finite seed type, independent of the instance.
-/

section Selection

open Boolean
open Classical in
/-- **A uniform index hits an attained value with probability at least `1/N`.** -/
theorem inv_le_avg_indicator {α : Type*} {N : ℕ} (g : Fin N → α) (x : α)
    (hx : ∃ j, g j = x) :
    ((N : ℝ))⁻¹ ≤ Probability.avg fun j : Fin N => if g j = x then (1 : ℝ) else 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hx
  have hN : 0 < N := Fin.pos j₀
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hone : (1 : ℝ) ≤ ∑ j : Fin N, if g j = x then (1 : ℝ) else 0 := by
    have hj : (if g j₀ = x then (1 : ℝ) else 0) = 1 := ite_eq_left hj₀
    have hsum := Finset.single_le_sum (f := fun j : Fin N => if g j = x then (1 : ℝ) else 0)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ j₀)
    rwa [hj] at hsum
  rw [Probability.avg, Fintype.card_fin, le_div_iff₀ hNR, inv_mul_cancel₀ (ne_of_gt hNR)]
  exact hone

/-- **A small list is enumerated by `Fin N`.**  Any nonempty set of size at most `N` is the image
of a family indexed by `Fin N`; padding is harmless because the second player's wrong guesses only
lose. -/
theorem exists_fin_family_of_card_le {α : Type*} {S : Set α} [Finite S] (hne : S.Nonempty)
    {N : ℕ} (hcard : Nat.card S ≤ N) :
    ∃ g : Fin N → α, (∀ j, g j ∈ S) ∧ ∀ x ∈ S, ∃ j, g j = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  set m := Nat.card S with hm
  let e : S ≃ Fin m := Finite.equivFin S
  refine ⟨fun j => if h : (j : ℕ) < m then (e.symm ⟨(j : ℕ), h⟩ : S) else x₀, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact (e.symm _).2
    · exact hx₀
  · intro x hx
    refine ⟨⟨((e ⟨x, hx⟩ : Fin m) : ℕ), lt_of_lt_of_le (e ⟨x, hx⟩).isLt hcard⟩, ?_⟩
    have hval : (e.symm ⟨((e ⟨x, hx⟩ : Fin m) : ℕ), (e ⟨x, hx⟩).isLt⟩ : S) = ⟨x, hx⟩ := by
      rw [show (⟨((e ⟨x, hx⟩ : Fin m) : ℕ), (e ⟨x, hx⟩).isLt⟩ : Fin m) = e ⟨x, hx⟩ from rfl,
        Equiv.symm_apply_apply]
    dsimp only
    rw [dite_eq_left (e ⟨x, hx⟩).isLt]
    exact congrArg Subtype.val hval

end Selection

/-! ## The enumerated second-player answer -/

section PlayerTwoEnumeration

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V] {ell : ℕ}

open Boolean Grassmann
open Classical in
/-- An occurring pair `p` of codimension at most `r`, and a bound `N` on the size of the
restricted `Q`-list, give an enumeration of that list by `Fin N` containing a maximal extension
of `p`. -/
theorem exists_qList_enum_extends (F : Assignment ell V) (η : ℕ → ℝ)
    (Q : Submodule F2 V) (p : Pair V) (hocc : OccursQ F η Q p) {r N : ℕ}
    (hr : submoduleCodim p.W ≤ r)
    (hcard : Nat.card {p ∈ QList F η Q | submoduleCodim p.W ≤ r} ≤ N) :
    ∃ enum : Fin N → Pair V,
      (∀ j, enum j ∈ QList F η Q ∧ submoduleCodim (enum j).W ≤ r) ∧
      ∃ j, Extends p (enum j) := by
  let S : Set (Pair V) := {p ∈ QList F η Q | submoduleCodim p.W ≤ r}
  obtain ⟨p₁, hp₁, hp₁cod, hext⟩ := exists_qList_extends F η Q p hocc hr
  have hp₁S : p₁ ∈ S := ⟨hp₁, hp₁cod⟩
  obtain ⟨enum, henum, hcover⟩ := exists_fin_family_of_card_le
    (S := S) ⟨p₁, hp₁S⟩ hcard
  refine ⟨enum, ?_, ?_⟩
  · intro j
    exact henum j
  · obtain ⟨j, hj⟩ := hcover p₁ hp₁S
    exact ⟨j, hj ▸ hext⟩

open Boolean Grassmann
open Classical in
/-- The real-valued list bound of the first main lemma of §3.5, `2^q 2^{8r²ℓ} / C^{e r}`, gives a
positive natural number `N` (its ceiling) and an enumeration by `Fin N` of the restricted
`Q`-list containing a maximal extension of the occurring pair. -/
theorem exists_qList_enum_extends_of_encaps_bound (F : Assignment ell V) (η : ℕ → ℝ)
    (Q : Submodule F2 V) (p : Pair V) (hocc : OccursQ F η Q p)
    {q r : ℕ} (C : ℝ) (hC : 0 < C) (e : ℕ → ℕ) (hr : submoduleCodim p.W ≤ r)
    (hcard : (Nat.card {p ∈ QList F η Q | submoduleCodim p.W ≤ r} : ℝ) ≤
      2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r) :
    let N := Nat.ceil (2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r)
    0 < N ∧ ∃ enum : Fin N → Pair V,
      (∀ j, enum j ∈ QList F η Q ∧ submoduleCodim (enum j).W ≤ r) ∧
      ∃ j, Extends p (enum j) := by
  let B : ℝ := 2 ^ q * 2 ^ (8 * r ^ 2 * ell) / C ^ e r
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  have hN : 0 < Nat.ceil B := Nat.ceil_pos.2 hB
  have hcardNat : Nat.card {p ∈ QList F η Q | submoduleCodim p.W ≤ r} ≤ Nat.ceil B := by
    exact_mod_cast hcard.trans (Nat.le_ceil B)
  refine ⟨hN, ?_⟩
  exact exists_qList_enum_extends F η Q p hocc hr hcardNat

end PlayerTwoEnumeration

/-! ## The agreement event: a uniform seed lands in a prescribed fiber

The first player's coins choose a uniform element of a coset of `annih W`, and the players win
when the induced functional on `X_V` takes a prescribed value.  That is the event `φ z = t` for a
linear `φ` and a `t` in its range, whose probability is `1/|range φ|`.
-/

section Fiber

variable {M N : Type*} [AddCommGroup M] [Module F2 M] [AddCommGroup N] [Module F2 N]
variable [Fintype M] [Module.Finite F2 M] [Module.Finite F2 N]

omit [Fintype M] [Module.Finite F2 M] [Module.Finite F2 N] in
/-- The fibre of a linear map over a point of its range has as many elements as the kernel. -/
theorem card_fiber_eq_card_ker (φ : M →ₗ[F2] N) {t : N} (ht : t ∈ LinearMap.range φ) :
    Nat.card {z : M // φ z = t} = Nat.card (LinearMap.ker φ) := by
  classical
  obtain ⟨z₀, hz₀⟩ := ht
  refine Nat.card_eq_of_bijective (fun z => ⟨(z : M) - z₀, ?_⟩) ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, z.2, hz₀, sub_self]
  · intro z z' h
    have : (z : M) - z₀ = (z' : M) - z₀ := congrArg Subtype.val h
    exact Subtype.ext (by linear_combination (norm := module) this)
  · intro w
    refine ⟨⟨(w : M) + z₀, ?_⟩, ?_⟩
    · rw [map_add, hz₀, (LinearMap.mem_ker).1 w.2, zero_add]
    · exact Subtype.ext (by simp)

omit [Fintype M] [Module.Finite F2 M] [Module.Finite F2 N] in
/-- The number of elements of a finite `F₂`-module is `2` to its dimension. -/
theorem natCard_eq_two_pow_finrank (P : Type*) [AddCommGroup P] [Module F2 P] [Finite P]
    [Module.Finite F2 P] : Nat.card P = 2 ^ Module.finrank F2 P := by
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := P), Nat.card_eq_fintype_card, ZMod.card]

open Boolean
omit [Module.Finite F2 N] in
open Classical in
/-- **The probability of landing in a prescribed fibre.**  A uniform seed satisfies `φ z = t`, for
`t` in the range of `φ`, with probability `1/|range φ| = 2^{-dim range φ}`; so with probability at
least `2^{-i}` whenever the range has dimension at most `i`. -/
theorem inv_pow_le_avg_indicator_of_finrank_le (φ : M →ₗ[F2] N) {t : N}
    (ht : t ∈ LinearMap.range φ) {i : ℕ}
    (hi : Module.finrank F2 (LinearMap.range φ) ≤ i) :
    (((2 : ℝ) ^ i))⁻¹ ≤ Probability.avg fun z : M => if φ z = t then (1 : ℝ) else 0 := by
  classical
  -- the fibre, counted
  have hfib : (Finset.univ.filter fun z : M => φ z = t).card
      = 2 ^ Module.finrank F2 (LinearMap.ker φ) := by
    rw [← natCard_eq_two_pow_finrank (LinearMap.ker φ), ← card_fiber_eq_card_ker φ ht,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : Fintype.card M = 2 ^ Module.finrank F2 M := by
    rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank M]
  have hrk : Module.finrank F2 (LinearMap.range φ) + Module.finrank F2 (LinearMap.ker φ)
      = Module.finrank F2 M := LinearMap.finrank_range_add_finrank_ker φ
  -- the average is the fraction
  have havg : (Probability.avg fun z : M => if φ z = t then (1 : ℝ) else 0)
      = ((Finset.univ.filter fun z : M => φ z = t).card : ℝ) / (Fintype.card M : ℝ) := by
    rw [Probability.avg]
    congr 1
    simp [Finset.sum_boole]
  rw [havg, hfib, hcard]
  push_cast
  have hkey : ((2 : ℝ) ^ Module.finrank F2 (LinearMap.ker φ))
        / ((2 : ℝ) ^ Module.finrank F2 M)
      = ((2 : ℝ) ^ Module.finrank F2 (LinearMap.range φ))⁻¹ := by
    rw [← hrk, pow_add]
    field_simp
  rw [hkey]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hi)

end Fiber

/-! ## Annihilators, and the functionals a random extension realizes

Player 1 answers with a global functional inducing `f` on `W`; the coins move it inside the coset
`ga + annih W`.  What the second player sees is the induced functional on `Y = X_V`, so the
question is which functionals on `Y` are realized, and the answer is: exactly those that vanish
on `W ⊓ Y` (`range_annihRes`).  That set has dimension `dim Y - dim (W ⊓ Y)`, which under the
auxiliary lemma `lem_aux` is `i`, and this is the source of the paper's `2^{-i}`.
-/

section Dual

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]

/-- Restriction of a global functional to a subspace, as a linear map. -/
def resGlob (S : Submodule F2 V) : (V →ₗ[F2] F2) →ₗ[F2] LocalFun S :=
  LinearMap.lcomp F2 F2 S.subtype

omit [Module.Finite F2 V] in
@[simp] theorem resGlob_apply (S : Submodule F2 V) (g : V →ₗ[F2] F2) :
    resGlob S g = globalRes g S :=
  rfl

omit [Module.Finite F2 V] in
/-- Every functional on a subspace is the restriction of a global one. -/
theorem resGlob_surjective (S : Submodule F2 V) : Function.Surjective (resGlob S) := by
  intro f
  obtain ⟨g, hg⟩ := f.exists_extend
  exact ⟨g, hg⟩

/-- Restriction of a local functional along an inclusion, as a linear map. -/
def resLEHom {K S : Submodule F2 V} (h : K ≤ S) : LocalFun S →ₗ[F2] LocalFun K :=
  LinearMap.lcomp F2 F2 (Submodule.inclusion h)

omit [Module.Finite F2 V] in
@[simp] theorem resLEHom_apply {K S : Submodule F2 V} (h : K ≤ S) (f : LocalFun S) :
    resLEHom h f = resLE h f :=
  rfl

omit [Module.Finite F2 V] in
/-- Restriction along an inclusion is onto: extend globally, then restrict. -/
theorem resLEHom_surjective {K S : Submodule F2 V} (h : K ≤ S) :
    Function.Surjective (resLEHom h) := by
  intro f
  obtain ⟨g, hg⟩ := resGlob_surjective K f
  exact ⟨globalRes g S, by rw [resLEHom_apply, resLE_globalRes, ← hg, resGlob_apply]⟩

omit [Module.Finite F2 V] in
/-- **The annihilator of a subspace**, inside the dual: the global functionals vanishing on it.
Player 1's coins move its answer inside a coset of this space. -/
def annih (S : Submodule F2 V) : Submodule F2 (V →ₗ[F2] F2) :=
  LinearMap.ker (resGlob S)

omit [Module.Finite F2 V] in
theorem mem_annih {S : Submodule F2 V} {g : V →ₗ[F2] F2} :
    g ∈ annih S ↔ ∀ x ∈ S, g x = 0 := by
  constructor
  · intro hg x hx
    have := congrArg (fun f : LocalFun S => f ⟨x, hx⟩) ((LinearMap.mem_ker).1 hg)
    simpa using this
  · intro h
    refine (LinearMap.mem_ker).2 ?_
    ext x
    simpa using h (x : V) x.2

omit [Module.Finite F2 V] in
/-- The annihilator of a sum is the intersection of the annihilators. -/
theorem annih_sup (S T : Submodule F2 V) : annih (S ⊔ T) = annih S ⊓ annih T := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact fun g hg => mem_annih.2 fun x hx => mem_annih.1 hg x ((le_sup_left : S ≤ S ⊔ T) hx)
  · exact fun g hg => mem_annih.2 fun x hx => mem_annih.1 hg x ((le_sup_right : T ≤ S ⊔ T) hx)
  · rintro g ⟨hS, hT⟩
    refine mem_annih.2 fun x hx => ?_
    have hle : S ⊔ T ≤ LinearMap.ker g :=
      sup_le (fun y hy => (LinearMap.mem_ker).2 (mem_annih.1 hS y hy))
        (fun y hy => (LinearMap.mem_ker).2 (mem_annih.1 hT y hy))
    exact (LinearMap.mem_ker).1 (hle hx)

/-- **The annihilator has complementary dimension.**  This is rank–nullity for `resGlob`, whose
range is everything (`resGlob_surjective`) and has the dimension of `S`. -/
theorem finrank_annih_add (S : Submodule F2 V) :
    Module.finrank F2 (annih S) + Module.finrank F2 S = Module.finrank F2 V := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (resGlob S)
  rw [LinearMap.range_eq_top.2 (resGlob_surjective S), finrank_top,
    Module.finrank_linearMap_self, Module.finrank_linearMap_self] at hrk
  have hannih : Module.finrank F2 (annih S) = Module.finrank F2 (LinearMap.ker (resGlob S)) := rfl
  omega

/-- The dimension of the functionals on `S` vanishing on `K`. -/
theorem finrank_ker_resLEHom_add {K S : Submodule F2 V} (h : K ≤ S) :
    Module.finrank F2 (LinearMap.ker (resLEHom h)) + Module.finrank F2 K
      = Module.finrank F2 S := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (resLEHom h)
  rw [LinearMap.range_eq_top.2 (resLEHom_surjective h), finrank_top,
    Module.finrank_linearMap_self, Module.finrank_linearMap_self] at hrk
  omega

/-- **The functionals on `Y` that a random extension realizes.**  Restricting the annihilator of
`W` to `Y` gives exactly the functionals on `Y` vanishing on `W ⊓ Y`. -/
def annihRes (W Y : Submodule F2 V) : ↥(annih W) →ₗ[F2] LocalFun Y :=
  (resGlob Y).comp (annih W).subtype

omit [Module.Finite F2 V] in
theorem annihRes_apply (W Y : Submodule F2 V) (u : ↥(annih W)) :
    annihRes W Y u = globalRes (u : V →ₗ[F2] F2) Y :=
  rfl

omit [Module.Finite F2 V] in
theorem range_annihRes_le (W Y : Submodule F2 V) :
    LinearMap.range (annihRes W Y) ≤ LinearMap.ker (resLEHom (inf_le_right : W ⊓ Y ≤ Y)) := by
  rintro _ ⟨u, rfl⟩
  refine (LinearMap.mem_ker).2 ?_
  rw [resLEHom_apply, annihRes_apply, resLE_globalRes]
  ext x
  exact mem_annih.1 u.2 (x : V) (Submodule.mem_inf.1 x.2).1

theorem finrank_range_annihRes_add (W Y : Submodule F2 V) :
    Module.finrank F2 (LinearMap.range (annihRes W Y)) + Module.finrank F2 (W ⊓ Y : Submodule F2 V)
      = Module.finrank F2 Y := by
  classical
  -- rank–nullity for `annihRes`, with its kernel identified as `annih (W ⊔ Y)`
  have hker : LinearMap.ker (annihRes W Y)
      = Submodule.comap (annih W).subtype (annih Y) := LinearMap.ker_comp _ _
  have hmap : Module.finrank F2 (LinearMap.ker (annihRes W Y))
      = Module.finrank F2 (annih W ⊓ annih Y : Submodule F2 (V →ₗ[F2] F2)) := by
    rw [hker, ← Submodule.finrank_map_subtype_eq (annih W)
      (Submodule.comap (annih W).subtype (annih Y)), Submodule.map_comap_subtype]
  have hrk := @LinearMap.finrank_range_add_finrank_ker F2 (↥(annih W))
    inferInstance inferInstance inferInstance inferInstance inferInstance (LocalFun Y)
    inferInstance inferInstance inferInstance (annihRes W Y)
  rw [hmap, ← annih_sup] at hrk
  have hW := finrank_annih_add W
  have hWY := finrank_annih_add (W ⊔ Y)
  have hmod : Module.finrank F2 (W ⊔ Y : Submodule F2 V)
      + Module.finrank F2 (W ⊓ Y : Submodule F2 V)
      = Module.finrank F2 W + Module.finrank F2 Y :=
    Submodule.finrank_sup_add_finrank_inf_eq W Y
  have hle : Module.finrank F2 W ≤ Module.finrank F2 (W ⊔ Y : Submodule F2 V) :=
    Submodule.finrank_mono le_sup_left
  omega

/-- **The functionals realized are exactly those vanishing on `W ⊓ Y`.**  The inclusion is clear;
equality is the dimension count `finrank_range_annihRes_add`. -/
theorem range_annihRes (W Y : Submodule F2 V) :
    LinearMap.range (annihRes W Y) = LinearMap.ker (resLEHom (inf_le_right : W ⊓ Y ≤ Y)) := by
  refine Submodule.eq_of_le_of_finrank_le (range_annihRes_le W Y) ?_
  have h₁ := finrank_range_annihRes_add W Y
  have h₂ := finrank_ker_resLEHom_add (inf_le_right : W ⊓ Y ≤ Y)
  omega

end Dual

/-! ## The agreement event

Putting the two halves together: player 1's answer is `ga` moved by a uniform element of
`annih W`, player 2's is `gb`, the two already agree on `W ⊓ Y`, and they agree on all of `Y` with
probability `2^{-(dim Y - dim (W ⊓ Y))} ≥ 2^{-i}`.
-/

section Agreement

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]
variable {M : Type*} [AddCommGroup M] [Module F2 M] [Fintype M] [Module.Finite F2 M]

omit [Fintype M] [Module.Finite F2 M] in
/-- A submodule of a vector space is the surjective image of a linear projection. -/
theorem exists_surjective_proj (p : Submodule F2 M) :
    ∃ π : M →ₗ[F2] ↥p, Function.Surjective π := by
  obtain ⟨c, hc⟩ := Submodule.exists_isCompl p
  refine ⟨Submodule.projectionOnto p c hc, fun x => ⟨(x : M), ?_⟩⟩
  exact Submodule.projectionOnto_apply_left hc x

open Boolean
open Classical in
/-- **The agreement event of step 5.**  Player 1's coins push its answer around the coset
`ga + annih W`; the answer agrees with player 2's `gb` on `Y` with probability at least `2^{-i}`,
provided the two already agree on `W ⊓ Y` and `i` bounds `dim Y - dim (W ⊓ Y)`.

In the application `W` is the zoom-out of the pair player 1 chose, `Y = X_V`, and the dimension
hypothesis is the conclusion `dim(W ∩ X_V) = |V| - i` of the auxiliary lemma `lem_aux`. -/
theorem inv_pow_le_avg_agree (W Y : Submodule F2 V) (π : M →ₗ[F2] ↥(annih W))
    (hπ : Function.Surjective π) (ga gb : V →ₗ[F2] F2)
    (hagr : ∀ x ∈ W ⊓ Y, ga x = gb x) {i : ℕ}
    (hi : Module.finrank F2 Y ≤ Module.finrank F2 (W ⊓ Y : Submodule F2 V) + i) :
    (((2 : ℝ) ^ i))⁻¹ ≤ Probability.avg fun z : M =>
      if globalRes (ga + (π z : V →ₗ[F2] F2)) Y = globalRes gb Y then (1 : ℝ) else 0 := by
  classical
  set φ : M →ₗ[F2] LocalFun Y := (annihRes W Y).comp π with hφ
  set t : LocalFun Y := globalRes gb Y - globalRes ga Y with ht
  -- the event is the fibre of `φ` over `t`
  have hev : ∀ z : M,
      (globalRes (ga + (π z : V →ₗ[F2] F2)) Y = globalRes gb Y) ↔ φ z = t := by
    intro z
    rw [hφ, ht, globalRes_add]
    constructor
    · intro h
      rw [← h]
      abel_nf
      rfl
    · intro h
      have : globalRes (↑(π z) : V →ₗ[F2] F2) Y = globalRes gb Y - globalRes ga Y := h
      rw [this]
      abel
  have hrange : LinearMap.range φ
      = LinearMap.ker (resLEHom (inf_le_right : W ⊓ Y ≤ Y)) := by
    rw [hφ, LinearMap.range_comp, LinearMap.range_eq_top.2 hπ, Submodule.map_top,
      range_annihRes]
  -- `t` vanishes on `W ⊓ Y`, hence lies in the range
  have hmem : t ∈ LinearMap.range φ := by
    rw [hrange]
    refine (LinearMap.mem_ker).2 ?_
    ext x
    have hx := (Submodule.mem_inf.1 x.2)
    simp only [resLEHom_apply, resLE_apply, ht, LinearMap.sub_apply, globalRes_apply,
      LinearMap.zero_apply]
    rw [hagr (x : V) (Submodule.mem_inf.2 hx), sub_self]
  have hfin : Module.finrank F2 (LinearMap.range φ) ≤ i := by
    have h₁ := finrank_ker_resLEHom_add (inf_le_right : W ⊓ Y ≤ Y)
    rw [hrange]
    omega
  have := inv_pow_le_avg_indicator_of_finrank_le φ hmem hfin
  refine le_trans this (le_of_eq ?_)
  refine congrArg Probability.avg (funext fun z => ?_)
  by_cases h : φ z = t
  · rw [ite_eq_left h, ite_eq_left ((hev z).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((hev z).1 hc)]

end Agreement

/-! ## Averaging over a seed

The players' randomness is a single finite seed, so the success probability of the randomized
pair is an average over the seed of the game's own expectation.  Exchanging the two lets the
analysis bound the game's expectation of the conditional success probability; the lemmas below
are the exchange, for each of the shapes the outer game is built from.
-/

section Seed

variable {Ω : Type*} [Fintype Ω]

theorem avg_const_mul (c : ℝ) (h : Ω → ℝ) :
    Probability.avg (fun ω => c * h ω) = c * Probability.avg h := by
  rw [Probability.avg, Probability.avg, ← Finset.mul_sum]
  ring

theorem avg_div (h : Ω → ℝ) (c : ℝ) :
    Probability.avg (fun ω => h ω / c) = Probability.avg h / c := by
  rw [Probability.avg, Probability.avg, ← Finset.sum_div]
  ring

/-- A uniform average commutes with a finite sum. -/
theorem avg_sum_comm {α : Type*} (s : Finset α) (g : Ω → α → ℝ) :
    Probability.avg (fun ω => ∑ x ∈ s, g ω x) = ∑ x ∈ s, Probability.avg fun ω => g ω x := by
  classical
  rw [Probability.avg, Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by rw [Probability.avg]

/-- A uniform average commutes with a weighted expectation. -/
theorem avg_wexp_comm {α : Type*} (s : Finset α) (w : α → ℝ) (g : Ω → α → ℝ) :
    Probability.avg (fun ω => wexp s w (g ω)) = wexp s w fun x => Probability.avg fun ω => g ω x := by
  simp only [wexp]
  rw [avg_sum_comm]
  exact Finset.sum_congr rfl fun x _ => avg_const_mul (w x) fun ω => g ω x

/-- A uniform average commutes with a uniform average over a `Finset`. -/
theorem avg_avgOn_comm {α : Type*} [DecidableEq α] (s : Finset α) (g : Ω → α → ℝ) :
    Probability.avg (fun ω => Probability.avgOn s (g ω)) = Probability.avgOn s fun x => Probability.avg fun ω => g ω x := by
  classical
  by_cases hc : s.card = 0
  · simp only [Probability.avgOn, dite_eq_left hc]
    rw [Probability.avg]
    simp
  · simp only [Probability.avgOn, dite_eq_right hc]
    rw [avg_div, avg_sum_comm]

end Seed

/-! ## Homogeneity of the two expectations -/

section Homogeneous

theorem wexp_const_mul {α : Type*} (s : Finset α) (w : α → ℝ) (c : ℝ) (f : α → ℝ) :
    wexp s w (fun x => c * f x) = c * wexp s w f := by
  simp only [wexp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Homogeneous

/-! ## Independent coins

The two players' coins are independent, so their joint seed is a product and the success
probability is an iterated average.  `avg_prod` is that exchange and `single_div_le_avg` is the
selection step: only one of the second player's `N` choices is the right one, and it contributes
its share.
-/

section Independent

/-- A uniform average over a product is an iterated uniform average. -/
theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun p : α × β => f p.1 p.2) = Probability.avg fun b : β => Probability.avg fun a : α => f a b := by
  classical
  have h1 : (Probability.avg fun b : β => Probability.avg fun a : α => f a b)
      = (∑ b : β, ∑ a : α, f a b) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
    simp only [Probability.avg]
    rw [← Finset.sum_div, div_div]
  rw [h1, Probability.avg, Fintype.card_prod, Fintype.sum_prod_type, Finset.sum_comm]
  push_cast
  ring

/-- One term of a nonnegative uniform average contributes its share. -/
theorem single_div_le_avg {N : ℕ} (g : Fin N → ℝ) (hg : ∀ j, 0 ≤ g j) (j₀ : Fin N) :
    g j₀ / (N : ℝ) ≤ Probability.avg g := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fin.pos j₀
  have hsum : g j₀ ≤ ∑ j : Fin N, g j :=
    Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ j₀)
  rw [Probability.avg, Fintype.card_fin]
  gcongr

end Independent

end UniqueGames.DKKMS
