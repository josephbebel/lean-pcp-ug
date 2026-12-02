import Hardness.FourToOne.Prelim.Grassmann

/-!
# Folded agreement forces a legal extension

This file proves an exact legal-extension theorem for folded tables.  It gives an *exact* threshold
in place of the unquantified `2^{-Ω(ℓ₁)}` denominator estimate at the end of Claim 6.58 of Fei,
Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179).

## The statement

Let `V` be a finite-dimensional `𝔽₂`-vector space, `N W Q ≤ V` with `Q ≤ W` and `dim Q = q`, and
let `q ≤ ℓ ≤ dim W`.  Let `𝒦` be *any* set of permitted linear functionals on `N`: an arbitrary
`Set (↥N →ₗ[𝔽₂] 𝔽₂)`, with no linearity, closure or symmetry assumed.  So the legality condition
on the folded part may be nonlinear (in TR26-179 it is "SNR-satisfying").

For each folded domain `T = N + L` that occurs, its label is a linear functional `a_T` with
`a_T|_N ∈ 𝒦`, and the (partial, prunable) table is `F[L] = a_{N+L}|_L` or `nil`.  Then for
`f ∈ W^*`,

`P_{L ∈ Gr(W,ℓ), Q ⊆ L}[ F[L] = f|_L ] > 2^{-(ℓ-q)}  ⟹  ∃ f̃ ∈ V^*, f̃|_W = f ∧ f̃|_N ∈ 𝒦`.

`foldedAgreement_gt_implies_legalExtension` is that statement; `foldedFiber_card` is the per-fiber
counting bound it rests on, and `foldedAgreement_card_le` is the counting form of the whole
theorem (`2^{ℓ-q} · #{agreeing L} ≤ #{sampled L}` when no legal extension exists).  The last
section proves that a uniformly random extension of `f` is legal with probability at least
`2^{-codim W}` (`prob_uniform_extension_legal_ge`), and defines the repair map `legalRepair`.

## Ambient encoding

Functionals are ambient maps `V →ₗ[𝔽₂] 𝔽₂`; "a functional on `T`" is an ambient functional, read
only on `T`, and `a_T|_N` is `LinearMap.domRestrict _ N`.  This keeps every statement
non-dependent (as in `Hardness.FourToOne.Prelim.Ambient`).  Pruning is handled by letting the
agreement event be an arbitrary predicate `Ev` that *implies* pointwise agreement on `L`: a pruned
table has a smaller event, so the hypothesis is only weakened.

## Proof method

The per-fiber ratio bound can be derived from Gaussian-binomial counts such as
`#{R ≤ X : dim R = a, R + K₀ = X} = [m choose b]₂ · 2^{r(m-b)}` and the estimate
`2^{-r}(2^{m-b}-1)/(2^m-1) ≤ 2^{-a}`.  We prove the inequality `2^a · #successful ≤ #total`
directly, by an explicit injection, which avoids Gaussian binomials and needs no quotient by `Q`:

fix `w ∈ M` with `h w = 1` (such a `w` exists as soon as the successful set is nonempty, since
`L ⊆ ker h` and `L + M = E` would otherwise force `h|_E = 0`), and send a successful `L` together
with a functional `λ` on `L` vanishing on `Q` to the *twisted* subspace

  `L_λ = { v + λ(v)·w : v ∈ L }`  (`twistSub`).

`L_λ` again satisfies `dim L_λ = ℓ`, `Q ≤ L_λ ≤ E` and `L_λ + M = E`, and the retraction
`ρ(u) = u - h(u)·w` (`untwist`) recovers `L` from `L_λ`, while `w ∉ L_λ` recovers `λ`.  There are
`2^{ℓ-q}` admissible `λ` (`qDual`), which is exactly the claimed factor.

## The repair map

In a strategy whose alphabet is the legal answers, an illegally sampled extension has to be
replaced by a fixed legal answer; `legalRepair` does this.  The repaired answer is always legal
(`legalRepair_mem`), and on the successful event the repair is the identity
(`legalRepair_eq_self`).  `naeFixVec` in `Hardness.FourToOne.Outer.Game1a` is the analogous map for
the outer game.
-/

namespace Hardness.FourToOne

open Boolean Boolean Boolean
open Grassmann

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## The twist and its retraction -/

/-- The twisting map `v ↦ v + λ(v)·w` on a subspace `L`, as a linear map `↥L →ₗ V`. -/
def twistHom (w : V) (L : Submodule F2 V) (lam : ↥L →ₗ[F2] F2) : ↥L →ₗ[F2] V :=
  L.subtype + (LinearMap.toSpanSingleton F2 V w).comp lam

/-- Evaluation of the twisting map. -/
@[simp] theorem twistHom_apply (w : V) (L : Submodule F2 V) (lam : ↥L →ₗ[F2] F2) (v : ↥L) :
    twistHom w L lam v = (v : V) + lam v • w := rfl

/-- The twisted subspace `L_λ = {v + λ(v)·w : v ∈ L}`. -/
def twistSub (w : V) (L : Submodule F2 V) (lam : ↥L →ₗ[F2] F2) : Submodule F2 V :=
  LinearMap.range (twistHom w L lam)

/-- Every twisted vector lies in the twisted subspace. -/
theorem mem_twistSub (w : V) (L : Submodule F2 V) (lam : ↥L →ₗ[F2] F2) (v : ↥L) :
    (v : V) + lam v • w ∈ twistSub w L lam := ⟨v, rfl⟩

/-- The retraction `ρ(u) = u - h(u)·w` used to recover `L` from `L_λ`. -/
def untwist (h : V →ₗ[F2] F2) (w : V) : V →ₗ[F2] V :=
  LinearMap.id - (LinearMap.toSpanSingleton F2 V w).comp h

/-- Evaluation of the retraction. -/
@[simp] theorem untwist_apply (h : V →ₗ[F2] F2) (w u : V) :
    untwist h w u = u - h u • w := rfl

variable {h : V →ₗ[F2] F2} {w : V} {L : Submodule F2 V} {lam : ↥L →ₗ[F2] F2}

/-- `h` reads off the twisting functional: `h(v + λ(v)·w) = λ(v)` when `L ≤ ker h` and `h w = 1`. -/
theorem apply_twistHom (hw : h w = 1) (hL : L ≤ LinearMap.ker h) (v : ↥L) :
    h (twistHom w L lam v) = lam v := by
  have hv : h (v : V) = 0 := hL v.2
  simp [twistHom, hv, hw]

/-- The retraction undoes the twist. -/
theorem untwist_twistHom (hw : h w = 1) (hL : L ≤ LinearMap.ker h) (v : ↥L) :
    untwist h w (twistHom w L lam v) = (v : V) := by
  rw [untwist_apply, apply_twistHom hw hL v, twistHom_apply]
  abel

/-- The retraction composed with the twist is the inclusion of `L`. -/
theorem untwist_comp_twistHom (hw : h w = 1) (hL : L ≤ LinearMap.ker h) :
    (untwist h w).comp (twistHom w L lam) = L.subtype := by
  ext v
  simpa using untwist_twistHom hw hL v

/-- The twisting map is injective, so the twisted subspace has the same dimension as `L`. -/
theorem twistHom_injective (hw : h w = 1) (hL : L ≤ LinearMap.ker h) :
    Function.Injective (twistHom w L lam) := by
  intro a b hab
  have : ((a : V)) = (b : V) := by
    rw [← untwist_twistHom (lam := lam) hw hL a, ← untwist_twistHom (lam := lam) hw hL b, hab]
  exact Subtype.ext this

/-- `L` is recovered from the twisted subspace by the retraction. -/
theorem map_untwist_twistSub (hw : h w = 1) (hL : L ≤ LinearMap.ker h) :
    Submodule.map (untwist h w) (twistSub w L lam) = L := by
  rw [twistSub, ← LinearMap.range_comp, untwist_comp_twistHom hw hL, Submodule.range_subtype]

/-- The twisting direction never lies in the twisted subspace. -/
theorem notMem_twistSub (hw : h w = 1) (hL : L ≤ LinearMap.ker h) :
    w ∉ twistSub w L lam := by
  rintro ⟨v, hv⟩
  have h1 : h (twistHom w L lam v) = lam v := apply_twistHom hw hL v
  rw [hv, hw] at h1
  have hv0 : (v : V) + lam v • w = w := hv
  rw [← h1, one_smul] at hv0
  have hz : (v : V) = 0 := by
    have h2 : (v : V) + w = 0 + w := by rw [hv0, zero_add]
    exact add_right_cancel h2
  have hvz : v = 0 := Subtype.ext hz
  rw [hvz, map_zero] at h1
  exact absurd h1 (by decide)

/-- Twisting preserves the dimension. -/
theorem finrank_twistSub [Module.Finite F2 V] (hw : h w = 1) (hL : L ≤ LinearMap.ker h) :
    Module.finrank F2 ↥(twistSub w L lam) = Module.finrank F2 ↥L :=
  ((LinearEquiv.ofInjective _ (twistHom_injective hw hL)).finrank_eq).symm

/-- A twist by a functional vanishing on `Q` keeps `Q` inside the subspace. -/
theorem le_twistSub (hQL : Q ≤ L) (hlam : ∀ v : ↥L, (v : V) ∈ Q → lam v = 0) :
    Q ≤ twistSub w L lam := by
  intro x hx
  have hxL : x ∈ L := hQL hx
  have := mem_twistSub w L lam ⟨x, hxL⟩
  rwa [hlam ⟨x, hxL⟩ hx, zero_smul, add_zero] at this

/-- Twisting inside `E` by a direction of `E` stays inside `E`. -/
theorem twistSub_le {E : Submodule F2 V} (hLE : L ≤ E) (hwE : w ∈ E) :
    twistSub w L lam ≤ E := by
  rintro _ ⟨v, rfl⟩
  exact Submodule.add_mem _ (hLE v.2) (Submodule.smul_mem _ _ hwE)

/-- Twisting by a direction of `M` does not change the sum with `M`: `L ≤ L_λ + M`. -/
theorem le_sup_twistSub {M : Submodule F2 V} (hwM : w ∈ M) :
    L ≤ twistSub w L lam ⊔ M := by
  intro x hx
  have h1 : (⟨x, hx⟩ : ↥L) + lam ⟨x, hx⟩ • w ∈ twistSub w L lam := mem_twistSub w L lam ⟨x, hx⟩
  have h2 : x = ((x : V) + lam ⟨x, hx⟩ • w) - lam ⟨x, hx⟩ • w := by abel
  rw [h2]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left h1)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ hwM))

/-! ## `𝔽₂^{ℓ-q}` many admissible twists -/

/-- An injective parametrization, by `𝔽₂^a`, of the linear functionals on `L` that vanish on `Q`.
Unconditionally it produces functionals vanishing on `Q ⊓ L`; it is injective exactly when
`dim (L/(Q ⊓ L)) = a`, which for `Q ≤ L` means `a = dim L - dim Q`. -/
def qDual (Q : Submodule F2 V) (a : ℕ) (L : Submodule F2 V) (c : Fin a → F2) : ↥L →ₗ[F2] F2 := by
  classical
  exact if hb : Nonempty (Module.Basis (Fin a) F2 (↥L ⧸ Submodule.comap L.subtype Q)) then
    ((hb.some.constr F2) c).comp (Submodule.comap L.subtype Q).mkQ
  else 0

/-- Every functional produced by `qDual` vanishes on `Q ⊓ L`, hence on `Q` when `Q ≤ L`. -/
theorem qDual_eq_zero_of_mem (Q : Submodule F2 V) (a : ℕ) (L : Submodule F2 V) (c : Fin a → F2)
    (v : ↥L) (hv : (v : V) ∈ Q) : qDual Q a L c v = 0 := by
  classical
  have hmem : v ∈ Submodule.comap L.subtype Q := hv
  have hz : (Submodule.comap L.subtype Q).mkQ v = 0 := by
    rw [Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 hmem
  unfold qDual
  split
  · rw [LinearMap.comp_apply, hz, map_zero]
  · simp

set_option linter.deprecated false in
/-- `qDual Q a L` is injective as soon as `L/(Q ⊓ L)` has a basis indexed by `Fin a`. -/
theorem qDual_injective (Q : Submodule F2 V) (a : ℕ) (L : Submodule F2 V)
    (hb : Nonempty (Module.Basis (Fin a) F2 (↥L ⧸ Submodule.comap L.subtype Q))) :
    Function.Injective (qDual Q a L) := by
  classical
  intro c₁ c₂ hc
  unfold qDual at hc
  rw [dif_pos hb, dif_pos hb] at hc
  have hsurj : Function.Surjective (Submodule.comap L.subtype Q).mkQ :=
    Submodule.mkQ_surjective _
  have : (hb.some.constr F2) c₁ = (hb.some.constr F2) c₂ := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := hsurj x
    exact congrArg (fun (φ : ↥L →ₗ[F2] F2) => φ y) hc
  exact (hb.some.constr F2).injective this

/-- With `Q ≤ L`, `dim L = ℓ` and `dim Q = q`, the quotient `L/Q` has a basis indexed by
`Fin (ℓ - q)`, so `qDual Q (ℓ-q) L` is injective. -/
theorem nonempty_basis_qQuot [Module.Finite F2 V] {Q L : Submodule F2 V} {ell q : ℕ}
    (hQL : Q ≤ L) (hL : Module.finrank F2 ↥L = ell) (hQ : Module.finrank F2 ↥Q = q) :
    Nonempty (Module.Basis (Fin (ell - q)) F2 (↥L ⧸ Submodule.comap L.subtype Q)) := by
  have hfin : Module.finrank F2 ↥(Submodule.comap L.subtype Q) = q := by
    rw [(Submodule.comapSubtypeEquivOfLe hQL).finrank_eq, hQ]
  have hq : Module.finrank F2 (↥L ⧸ Submodule.comap L.subtype Q) = ell - q := by
    have := Submodule.finrank_quotient_add_finrank (Submodule.comap L.subtype Q)
    rw [hfin, hL] at this
    omega
  exact ⟨Module.finBasisOfFinrankEq F2 (↥L ⧸ Submodule.comap L.subtype Q) hq⟩

/-! ## The per-fiber counting bound -/

/-- **Per-fiber bound.**

Inside one folded fiber (the `ℓ`-dimensional `L` with `Q ≤ L ≤ E` and `L + M = E`) the
subspaces that in addition lie in `ker h` are at most a `2^{-(ℓ-q)}` fraction, provided `h` does
not vanish identically on `E`.

The proof is the twist injection described in the module docstring.  Both degenerate cases are
absorbed: if `h|_Q ≠ 0` or `h|_{M} = 0` the successful set is empty and the bound is trivial. -/
theorem foldedFiber_card [Finite V] [Module.Finite F2 V]
    (Q M E : Submodule F2 V) (h : V →ₗ[F2] F2) (ell q : ℕ)
    (hQ : Module.finrank F2 ↥Q = q) (hEne : ∃ v ∈ E, h v ≠ 0) :
    2 ^ (ell - q) *
        Nat.card {L : Submodule F2 V //
          (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ E ∧ L ⊔ M = E) ∧ L ≤ LinearMap.ker h}
      ≤ Nat.card {L : Submodule F2 V //
          Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ E ∧ L ⊔ M = E} := by
  classical
  set Good : Submodule F2 V → Prop :=
    fun L => Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ E ∧ L ⊔ M = E with hGood
  by_cases hempty : IsEmpty {L : Submodule F2 V // Good L ∧ L ≤ LinearMap.ker h}
  · rw [@Nat.card_of_isEmpty _ hempty]
    simp
  -- a successful subspace exists; extract the twisting direction `w ∈ M` with `h w = 1`
  rw [not_isEmpty_iff] at hempty
  obtain ⟨⟨L₀, ⟨hL₀dim, hL₀Q, hL₀E, hL₀sup⟩, hL₀ker⟩⟩ := hempty
  have hME : M ≤ E := hL₀sup ▸ le_sup_right
  have hwex : ∃ w ∈ M, h w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hvE, hv⟩ := hEne
    apply hv
    have : E ≤ LinearMap.ker h := by
      rw [← hL₀sup]
      exact sup_le hL₀ker (fun x hx => hcon x hx)
    exact this hvE
  obtain ⟨w, hwM, hw0⟩ := hwex
  have hw : h w = 1 := by
    revert hw0; generalize h w = t; revert t; decide
  have hwE : w ∈ E := hME hwM
  -- the twist injection
  set a := ell - q with ha
  have hgood : ∀ L : Submodule F2 V, Good L → L ≤ LinearMap.ker h → ∀ c : Fin a → F2,
      Good (twistSub w L (qDual Q a L c)) := by
    rintro L ⟨hdim, hQL, hLE, hsup⟩ hker c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [finrank_twistSub hw hker, hdim]
    · exact le_twistSub hQL (fun v hv => qDual_eq_zero_of_mem Q a L c v hv)
    · exact twistSub_le hLE hwE
    · refine le_antisymm (sup_le (twistSub_le hLE hwE) hME) ?_
      exact le_trans (le_of_eq hsup.symm) (sup_le (le_sup_twistSub hwM) le_sup_right)
  set Φ : {L : Submodule F2 V // Good L ∧ L ≤ LinearMap.ker h} × (Fin a → F2) →
      {L : Submodule F2 V // Good L} := fun p =>
    ⟨twistSub w p.1.1 (qDual Q a p.1.1 p.2), hgood p.1.1 p.1.2.1 p.1.2.2 p.2⟩ with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨L₁, ⟨hdim₁, hQL₁, hLE₁, hsup₁⟩, hker₁⟩, c₁⟩
      ⟨⟨L₂, ⟨hdim₂, hQL₂, hLE₂, hsup₂⟩, hker₂⟩, c₂⟩ hEq
    have hSeq : twistSub w L₁ (qDual Q a L₁ c₁) = twistSub w L₂ (qDual Q a L₂ c₂) :=
      congrArg Subtype.val hEq
    have hL : L₁ = L₂ := by
      rw [← map_untwist_twistSub (lam := qDual Q a L₁ c₁) hw hker₁,
        ← map_untwist_twistSub (lam := qDual Q a L₂ c₂) hw hker₂, hSeq]
    subst hL
    have hnw : w ∉ twistSub w L₁ (qDual Q a L₁ c₁) := notMem_twistSub hw hker₁
    have hlam : qDual Q a L₁ c₁ = qDual Q a L₁ c₂ := by
      ext v
      by_contra hne
      have h1 : (v : V) + qDual Q a L₁ c₁ v • w ∈ twistSub w L₁ (qDual Q a L₁ c₁) :=
        mem_twistSub _ _ _ v
      have h2 : (v : V) + qDual Q a L₁ c₂ v • w ∈ twistSub w L₁ (qDual Q a L₁ c₁) := by
        rw [hSeq]; exact mem_twistSub _ _ _ v
      have hdiff : (qDual Q a L₁ c₁ v - qDual Q a L₁ c₂ v) • w
          ∈ twistSub w L₁ (qDual Q a L₁ c₁) := by
        have := Submodule.sub_mem _ h1 h2
        rwa [show ((v : V) + qDual Q a L₁ c₁ v • w) - ((v : V) + qDual Q a L₁ c₂ v • w)
          = (qDual Q a L₁ c₁ v - qDual Q a L₁ c₂ v) • w by rw [sub_smul]; abel] at this
      have hone : qDual Q a L₁ c₁ v - qDual Q a L₁ c₂ v = 1 := by
        revert hne
        generalize qDual Q a L₁ c₁ v = s
        generalize qDual Q a L₁ c₂ v = t
        revert s t; decide
      rw [hone, one_smul] at hdiff
      exact hnw hdiff
    have hc : c₁ = c₂ :=
      qDual_injective Q a L₁ (nonempty_basis_qQuot hQL₁ hdim₁ hQ) hlam
    subst hc
    rfl
  have hcard := Nat.card_le_card_of_injective Φ hinj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin a → F2),
    show Fintype.card (Fin a → F2) = 2 ^ a by simp, mul_comm] at hcard

/-! ## Gluing on `W + T` -/

/-- Two functionals agreeing on `W ⊓ T` glue to a single ambient functional agreeing with the
first on `W` and with the second on `T`.  (The glued functional is first built on `W + T`; its
extension to `V` is unconstrained.) -/
theorem exists_glue [Module.Finite F2 V] (W T : Submodule F2 V) (f g : V →ₗ[F2] F2)
    (hag : ∀ v ∈ W ⊓ T, f v = g v) :
    ∃ F : V →ₗ[F2] F2, (∀ v ∈ W, F v = f v) ∧ (∀ v ∈ T, F v = g v) := by
  classical
  set fp : V →ₗ.[F2] F2 := ⟨W, f.domRestrict W⟩ with hfp
  set gp : V →ₗ.[F2] F2 := ⟨T, g.domRestrict T⟩ with hgp
  have hcompat : ∀ (x : fp.domain) (y : gp.domain), (x : V) = (y : V) → fp x = gp y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : x = y := hxy
    subst hxy'
    have hxW : x ∈ W := hx
    have hxT : x ∈ T := hy
    show f x = g x
    exact hag x ⟨hxW, hxT⟩
  set s := fp.sup gp hcompat with hs
  obtain ⟨F, hF⟩ := (LinearMap.dualMap_surjective_of_injective
    (Submodule.injective_subtype (W ⊔ T))) (s.toFun : ↥(W ⊔ T) →ₗ[F2] F2)
  have hval : ∀ (v : V) (hmem : v ∈ W ⊔ T), F v = s ⟨v, hmem⟩ := by
    intro v hmem
    have h4 : ((W ⊔ T).subtype.dualMap F) ⟨v, hmem⟩ = s.toFun ⟨v, hmem⟩ :=
      congrArg (fun φ : Module.Dual F2 ↥(W ⊔ T) => φ (⟨v, hmem⟩ : ↥(W ⊔ T))) hF
    rw [LinearMap.dualMap_apply] at h4
    exact h4
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    have hmem : v ∈ W ⊔ T := Submodule.mem_sup_left hv
    have h2 : (fp ⟨v, hv⟩ : F2) = s ⟨v, hmem⟩ := (LinearPMap.left_le_sup fp gp hcompat).2 rfl
    rw [hval v hmem]
    exact h2.symm
  · intro v hv
    have hmem : v ∈ W ⊔ T := Submodule.mem_sup_right hv
    have h2 : (gp ⟨v, hv⟩ : F2) = s ⟨v, hmem⟩ := (LinearPMap.right_le_sup fp gp hcompat).2 rfl
    rw [hval v hmem]
    exact h2.symm

/-! ## The fiber of a folded domain -/

/-- **The step that makes the fiber decomposition work.**  If `L ≤ W` then, writing `T = N + L`,
`E = W ⊓ T` and `M = N ⊓ E`, we have `L + M = E`.

Proof: write `x ∈ E` as `n + l` with `n ∈ N`, `l ∈ L`, using `T = N + L`; since `x` and `l` both
lie in `W`, so does `n`, hence `n ∈ M`. -/
theorem sup_inf_eq_of_folded (N W L : Submodule F2 V) (hLW : L ≤ W) :
    L ⊔ (N ⊓ (W ⊓ (N ⊔ L))) = W ⊓ (N ⊔ L) := by
  refine le_antisymm (sup_le ?_ (le_trans inf_le_right le_rfl)) ?_
  · exact le_inf hLW le_sup_right
  · intro x hx
    obtain ⟨hxW, hxT⟩ := hx
    obtain ⟨n, hn, l, hl, rfl⟩ := Submodule.mem_sup.1 hxT
    have hlW : l ∈ W := hLW hl
    have hnW : n ∈ W := by
      have : n = (n + l) - l := by abel
      rw [this]
      exact Submodule.sub_mem _ hxW hlW
    have hnM : n ∈ N ⊓ (W ⊓ (N ⊔ L)) :=
      ⟨hn, hnW, Submodule.mem_sup_left hn⟩
    have : n + l = l + n := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hl) (Submodule.mem_sup_right hnM)

/-- The converse direction: a subspace of `E = W ⊓ T` with `L + M = E` has folded domain `T`
again, provided `T` itself is a folded domain `N + L₀` with `L₀ ≤ W`. -/
theorem folded_eq_of_sup_inf (N W L₀ L : Submodule F2 V) (hL₀W : L₀ ≤ W)
    (hLE : L ≤ W ⊓ (N ⊔ L₀))
    (hsup : L ⊔ (N ⊓ (W ⊓ (N ⊔ L₀))) = W ⊓ (N ⊔ L₀)) :
    N ⊔ L = N ⊔ L₀ := by
  refine le_antisymm (sup_le le_sup_left (le_trans hLE inf_le_right)) ?_
  have hL₀E : L₀ ≤ W ⊓ (N ⊔ L₀) := le_inf hL₀W le_sup_right
  calc N ⊔ L₀ ≤ N ⊔ (W ⊓ (N ⊔ L₀)) := sup_le_sup_left hL₀E N
    _ = N ⊔ (L ⊔ (N ⊓ (W ⊓ (N ⊔ L₀)))) := by rw [hsup]
    _ ≤ N ⊔ L := by
        rw [← sup_assoc]
        exact sup_le le_rfl (le_trans inf_le_left le_sup_left)

/-! ## Counting conversions -/

/-- `Nat.card` of a subtype as the cardinality of the corresponding `Finset.filter`. -/
private theorem natCard_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `unifProb` as a ratio of `Nat.card`s, with the convention `x / 0 = 0` covering the empty
type. -/
theorem unifProb_eq_natCard_div (α : Type*) [Fintype α] (E : α → Prop) :
    unifProb α E = (Nat.card {a : α // E a} : ℝ) / (Nat.card α : ℝ) := by
  classical
  by_cases hne : Nonempty α
  · have := hne
    rw [unifProb_eq_ratio α E]
    congr 1
    · rw [Finset.sum_boole, natCard_eq_filter_card]
    · rw [Nat.card_eq_fintype_card]
  · rw [not_nonempty_iff] at hne
    have h1 : Nat.card α = 0 := Nat.card_of_isEmpty
    have h2 : Nat.card {a : α // E a} = 0 := Nat.card_of_isEmpty
    have h3 : unifProb α E = 0 := by
      unfold unifProb
      split
      · next hh => exact absurd hh (not_nonempty_iff.2 hne)
      · rfl
    rw [h1, h2, h3]
    simp

/-! ## The counting form of the theorem -/

/-- **Counting form of the folded-extension theorem.**  If no permitted extension of `f` exists,
then among the `ℓ`-dimensional `L` with `Q ≤ L ≤ W` at most a `2^{-(ℓ-q)}` fraction satisfy the
(possibly pruned) agreement event `Ev`. -/
theorem foldedAgreement_card_le [Finite V] [Module.Finite F2 V]
    {N W Q : Submodule F2 V} {ell q : ℕ}
    (hQ : Module.finrank F2 ↥Q = q)
    (K : Set (↥N →ₗ[F2] F2))
    (lab : Submodule F2 V → (V →ₗ[F2] F2))
    (f : V →ₗ[F2] F2)
    (Ev : Submodule F2 V → Prop)
    (hlab : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      (lab (N ⊔ L)).domRestrict N ∈ K)
    (hEv : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      ∀ v ∈ L, lab (N ⊔ L) v = f v)
    (hno : ¬ ∃ ftilde : V →ₗ[F2] F2,
      (∀ v ∈ W, ftilde v = f v) ∧ ftilde.domRestrict N ∈ K) :
    2 ^ (ell - q) *
        Nat.card {L : Submodule F2 V //
          (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W) ∧ Ev L}
      ≤ Nat.card {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} := by
  classical
  let _ : Fintype (Submodule F2 V) := Fintype.ofFinite _
  set Win : Submodule F2 V → Prop := fun L => Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W with hWin
  set Z : Finset (Submodule F2 V) := Finset.univ.filter Win with hZ
  set A : Finset (Submodule F2 V) := Finset.univ.filter (fun L => Win L ∧ Ev L) with hA
  have hAZ : A ⊆ Z := by
    intro L hL
    simp only [hA, hZ, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
    exact hL.1
  -- the fibre decomposition, indexed by the folded domains that occur
  set S : Finset (Submodule F2 V) := A.image (fun L => N ⊔ L) with hS
  have hcardA : A.card = ∑ T ∈ S, (A.filter (fun L => N ⊔ L = T)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  have hcardZ : ∑ T ∈ S, (Z.filter (fun L => N ⊔ L = T)).card ≤ Z.card := by
    have h1 : Z.card = ∑ T ∈ Z.image (fun L => N ⊔ L), (Z.filter (fun L => N ⊔ L = T)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [h1]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_image hAZ)
  -- the per-fibre bound
  have hfiber : ∀ T ∈ S, 2 ^ (ell - q) * (A.filter (fun L => N ⊔ L = T)).card
      ≤ (Z.filter (fun L => N ⊔ L = T)).card := by
    intro T hT
    obtain ⟨L₀, hL₀A, hL₀T⟩ := Finset.mem_image.1 hT
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hL₀A
    obtain ⟨⟨hL₀dim, hL₀Q, hL₀W⟩, hL₀Ev⟩ := hL₀A
    set E : Submodule F2 V := W ⊓ T with hE
    set M : Submodule F2 V := N ⊓ E with hM
    set hh : V →ₗ[F2] F2 := f - lab T with hhh
    have hNT : N ≤ T := by rw [← hL₀T]; exact le_sup_left
    -- `hh` cannot vanish on `E`: otherwise `f` and `a_T` glue to a permitted extension
    have hEne : ∃ v ∈ E, hh v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hag : ∀ v ∈ W ⊓ T, f v = lab T v := by
        intro v hv
        have := hcon v hv
        simp only [hhh, LinearMap.sub_apply, sub_eq_zero] at this
        exact this
      obtain ⟨F, hFW, hFT⟩ := exists_glue W T f (lab T) hag
      refine hno ⟨F, hFW, ?_⟩
      have : F.domRestrict N = (lab T).domRestrict N := by
        ext v
        simpa using hFT v (hNT v.2)
      rw [this, ← hL₀T]
      exact hlab L₀ hL₀dim hL₀Q hL₀W hL₀Ev
    -- the fibre is exactly the set of `Good` subspaces
    set Good : Submodule F2 V → Prop :=
      fun L => Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ E ∧ L ⊔ M = E with hGood
    have hfwd : ∀ L ∈ A.filter (fun L => N ⊔ L = T), Good L ∧ L ≤ LinearMap.ker hh := by
      intro L hL
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hL
      obtain ⟨⟨⟨hdim, hQL, hLW⟩, hEvL⟩, hLT⟩ := hL
      have hLE : L ≤ E := by
        rw [hE, ← hLT]
        exact le_inf hLW le_sup_right
      refine ⟨⟨hdim, hQL, hLE, ?_⟩, ?_⟩
      · have := sup_inf_eq_of_folded N W L hLW
        rw [hLT] at this
        rw [hM, hE]
        exact this
      · intro v hv
        have := hEv L hdim hQL hLW hEvL v hv
        rw [hLT] at this
        simp only [LinearMap.mem_ker, hhh, LinearMap.sub_apply, sub_eq_zero]
        exact this.symm
    have hbwd : ∀ L : Submodule F2 V, Good L → L ∈ Z.filter (fun L => N ⊔ L = T) := by
      intro L hL
      obtain ⟨hdim, hQL, hLE, hsup⟩ := hL
      have hLW : L ≤ W := le_trans hLE inf_le_left
      have hLT : N ⊔ L = T := by
        rw [← hL₀T]
        refine folded_eq_of_sup_inf N W L₀ L hL₀W ?_ ?_
        · rw [hL₀T]; exact hLE
        · rw [hL₀T]; exact hsup
      simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hdim, hQL, hLW⟩, hLT⟩
    have hstep1 : (A.filter (fun L => N ⊔ L = T)).card
        ≤ Nat.card {L : Submodule F2 V // Good L ∧ L ≤ LinearMap.ker hh} := by
      rw [natCard_eq_filter_card]
      refine Finset.card_le_card ?_
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfwd L hL
    have hstep3 : Nat.card {L : Submodule F2 V // Good L}
        ≤ (Z.filter (fun L => N ⊔ L = T)).card := by
      rw [natCard_eq_filter_card]
      refine Finset.card_le_card ?_
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      exact hbwd L hL
    calc 2 ^ (ell - q) * (A.filter (fun L => N ⊔ L = T)).card
        ≤ 2 ^ (ell - q) * Nat.card {L : Submodule F2 V // Good L ∧ L ≤ LinearMap.ker hh} :=
          Nat.mul_le_mul_left _ hstep1
      _ ≤ Nat.card {L : Submodule F2 V // Good L} := foldedFiber_card Q M E hh ell q hQ hEne
      _ ≤ (Z.filter (fun L => N ⊔ L = T)).card := hstep3
  -- assemble
  have hmain : 2 ^ (ell - q) * A.card ≤ Z.card := by
    calc 2 ^ (ell - q) * A.card
        = ∑ T ∈ S, 2 ^ (ell - q) * (A.filter (fun L => N ⊔ L = T)).card := by
          rw [hcardA, Finset.mul_sum]
      _ ≤ ∑ T ∈ S, (Z.filter (fun L => N ⊔ L = T)).card := Finset.sum_le_sum hfiber
      _ ≤ Z.card := hcardZ
  rw [natCard_eq_filter_card, natCard_eq_filter_card]
  exact hmain

/-! ## The theorem -/

/-- The equivalence between the zoom window `{L ∈ Gr(V,ℓ) : Q ⊆ L ⊆ W}` and the ambient
subspaces of dimension `ℓ` caught between `Q` and `W`. -/
def grZoomEquiv [Finite V] [Module.Finite F2 V] (ell : ℕ) (Q W : Submodule F2 V) :
    GrZoom V ell Q W ≃ {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} where
  toFun L := ⟨L.1.1, L.1.2, (mem_grZoom L).1, (mem_grZoom L).2⟩
  invFun L := ⟨⟨L.1, L.2.1⟩, mem_zoom.2 ⟨L.2.2.1, L.2.2.2⟩⟩
  left_inv L := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv L := by apply Subtype.ext; rfl

/-- `zoomProb` as a ratio of subspace counts. -/
theorem zoomProb_eq_natCard_div [Finite V] [Module.Finite F2 V] (ell : ℕ)
    (Q W : Submodule F2 V) (Ev : Submodule F2 V → Prop) :
    zoomProb ell Q W (fun L => Ev (L : Submodule F2 V))
      = (Nat.card {L : Submodule F2 V //
            (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W) ∧ Ev L} : ℝ)
        / (Nat.card {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} : ℝ) := by
  classical
  rw [zoomProb, unifProb_eq_natCard_div]
  congr 1
  · congr 1
    refine Nat.card_congr (Equiv.trans
      (Equiv.subtypeEquiv (grZoomEquiv ell Q W)
        (q := fun b : {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} =>
          Ev b.1) (fun _ => Iff.rfl))
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _))
  · congr 1
    exact Nat.card_congr (grZoomEquiv ell Q W)

/-- **Folded agreement forces a legal extension.**

`V` is a finite-dimensional `𝔽₂`-space, `N`, `W`, `Q` are subspaces with `Q ≤ W`, `dim Q = q` and
`q ≤ ℓ ≤ dim W`, and `K` is an **arbitrary** set of permitted linear functionals on `N` (no
linearity, closure or symmetry is assumed; the legality condition on the folded part may be
nonlinear, e.g. SNR-satisfying).

`lab T` is the label `a_T` of the folded domain `T`, carried as an ambient functional; `hlab` says
every occurring label is permitted on `N`, and `Ev` is the (possibly pruned) table-agreement event
`F[L] = f|_L`, of which `hEv` records that it implies pointwise agreement of `a_{N+L}` with `f`
on `L`.

If the agreement probability over `L ∈ Gr(W,ℓ)` with `Q ⊆ L` exceeds `2^{-(ℓ-q)}`, then `f`
extends to a functional on all of `V` whose restriction to `N` is permitted. -/
theorem foldedAgreement_gt_implies_legalExtension [Finite V] [Module.Finite F2 V]
    {N W Q : Submodule F2 V} {ell q : ℕ}
    (hQW : Q ≤ W) (hQ : Module.finrank F2 ↥Q = q)
    (hqell : q ≤ ell) (hellW : ell ≤ Module.finrank F2 ↥W)
    (K : Set (↥N →ₗ[F2] F2))
    (lab : Submodule F2 V → (V →ₗ[F2] F2))
    (f : V →ₗ[F2] F2)
    (Ev : Submodule F2 V → Prop)
    (hlab : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      (lab (N ⊔ L)).domRestrict N ∈ K)
    (hEv : ∀ L : Submodule F2 V, Module.finrank F2 ↥L = ell → Q ≤ L → L ≤ W → Ev L →
      ∀ v ∈ L, lab (N ⊔ L) v = f v)
    (hgt : ((2 : ℝ) ^ (ell - q))⁻¹
      < zoomProb ell Q W (fun L => Ev (L : Submodule F2 V))) :
    ∃ ftilde : V →ₗ[F2] F2, (∀ v ∈ W, ftilde v = f v) ∧ ftilde.domRestrict N ∈ K := by
  classical
  by_contra hno
  -- the window is nonempty, so its cardinality is positive
  have hnonempty : Nonempty (GrZoom V ell Q W) := by
    refine nonempty_grZoom hQW ?_ hellW
    rw [hQ]; exact hqell
  have hden : 0 < Nat.card {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} := by
    have : Nonempty {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} :=
      ⟨grZoomEquiv ell Q W hnonempty.some⟩
    exact Nat.card_pos
  have hcount := foldedAgreement_card_le hQ K lab f Ev hlab hEv hno
  rw [zoomProb_eq_natCard_div] at hgt
  set nA := Nat.card {L : Submodule F2 V //
      (Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W) ∧ Ev L} with hnA
  set nZ := Nat.card {L : Submodule F2 V // Module.finrank F2 ↥L = ell ∧ Q ≤ L ∧ L ≤ W} with hnZ
  have hZpos : (0 : ℝ) < (nZ : ℝ) := by exact_mod_cast hden
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (ell - q) := by positivity
  have hcast : (2 : ℝ) ^ (ell - q) * (nA : ℝ) ≤ (nZ : ℝ) := by exact_mod_cast hcount
  have hle : (nA : ℝ) / (nZ : ℝ) ≤ ((2 : ℝ) ^ (ell - q))⁻¹ := by
    rw [div_le_iff₀ hZpos, inv_mul_eq_div, le_div_iff₀ hpow]
    linarith
  exact absurd hgt (not_lt.2 hle)

/-! ## Corollaries: legality of a uniformly sampled extension, and the repair map -/

/-- The repair map: `g` itself if `g|_N ∈ K`, and the fixed fallback `g₀` otherwise.  With a legal
`g₀` it turns any answer into a legal one (`legalRepair_mem`). -/
def legalRepair {N : Submodule F2 V} (K : Set (↥N →ₗ[F2] F2)) (g₀ g : V →ₗ[F2] F2) :
    V →ₗ[F2] F2 := by
  classical
  exact if g.domRestrict N ∈ K then g else g₀

/-- The repaired answer is always legal. -/
theorem legalRepair_mem {N : Submodule F2 V} (K : Set (↥N →ₗ[F2] F2)) {g₀ : V →ₗ[F2] F2}
    (h₀ : g₀.domRestrict N ∈ K) (g : V →ₗ[F2] F2) :
    (legalRepair K g₀ g).domRestrict N ∈ K := by
  classical
  unfold legalRepair
  split
  · assumption
  · exact h₀

/-- Subtracting `f` identifies the extensions of `f|_W` with the annihilator of `W` in `V^*`. -/
def extensionEquivAnnihilator (W : Submodule F2 V) (f : V →ₗ[F2] F2) :
    {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} ≃ ↥(W.dualAnnihilator) where
  toFun g := ⟨g.1 - f, by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    simp [g.2 w hw]⟩
  invFun φ := ⟨f + φ.1, by
    intro v hv
    have hφ := (Submodule.mem_dualAnnihilator _).1 φ.2 v hv
    simp [hφ]⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv φ := by apply Subtype.ext; simp

/-- The extensions of `f` from `W` to the ambient space are in bijection with `V/W`. -/
def extensionEquivQuot [Module.Finite F2 V] (W : Submodule F2 V) (f : V →ₗ[F2] F2) :
    {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} ≃ (V ⧸ W) :=
  (extensionEquivAnnihilator W f).trans (Subspace.quotEquivAnnihilator W).toEquiv.symm

/-- There are exactly `2^{codim W}` linear extensions of `f|_W` to the ambient space. -/
theorem natCard_extensions [Module.Finite F2 V] (W : Submodule F2 V) (f : V →ₗ[F2] F2) :
    Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v}
      = 2 ^ (Module.finrank F2 V - Module.finrank F2 ↥W) := by
  have hcard : Nat.card F2 = 2 := by simp [Nat.card_eq_fintype_card]
  have hrk : Module.finrank F2 (V ⧸ W) = Module.finrank F2 V - Module.finrank F2 ↥W := by
    have := Submodule.finrank_quotient_add_finrank W
    omega
  rw [Nat.card_congr (extensionEquivQuot W f), Module.natCard_eq_pow_finrank (K := F2), hcard,
    hrk]

/-- **The form in which Claim 6.58 uses the folded-extension theorem**, stated abstractly in the
codimension of the zoom-out: if `codim W ≤ c` and some extension of `f|_W` is permitted on `N`,
then a uniformly random linear extension of `f|_W` to `V` is permitted with probability at least
`2^{-c}`.

Claim 6.58 imposes the occurrence threshold `τ_{codim W_A} > 2^{-(ℓ₁ - dim Q*)}` on every
occurring list pair `(f_A, W_A)`; by `foldedAgreement_gt_implies_legalExtension` that threshold
forces a permitted (SNR-satisfying) global extension to exist, which is the hypothesis here.  With
`codim W_A ≤ 2q₀` this is the paper's `2^{-2q₀}` for Alice, and the same statement at
`codim = q₀` is the `2^{-q₀}` with which Bob's uniformly extended decoding matches.  In a strategy
over the legal alphabet an illegally sampled extension is replaced by `legalRepair`, which leaves
the successful event unchanged (`legalRepair_eq_self`). -/
theorem prob_uniform_extension_legal_ge [Finite V] [Module.Finite F2 V]
    {N W : Submodule F2 V} (K : Set (↥N →ₗ[F2] F2)) (f : V →ₗ[F2] F2) (c : ℕ)
    (hcodim : Module.finrank F2 V ≤ Module.finrank F2 ↥W + c)
    (hex : ∃ ftilde : V →ₗ[F2] F2, (∀ v ∈ W, ftilde v = f v) ∧ ftilde.domRestrict N ∈ K) :
    ((2 : ℝ) ^ c)⁻¹
      ≤ (Nat.card {g : V →ₗ[F2] F2 // (∀ v ∈ W, g v = f v) ∧ g.domRestrict N ∈ K} : ℝ)
        / (Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} : ℝ) := by
  classical
  have hquot : Finite (V ⧸ W) := Finite.of_surjective W.mkQ (Submodule.mkQ_surjective W)
  have hfin : Finite {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} :=
    Finite.of_equiv _ (extensionEquivQuot W f).symm
  have hfin2 : Finite {g : V →ₗ[F2] F2 // (∀ v ∈ W, g v = f v) ∧ g.domRestrict N ∈ K} :=
    Finite.of_injective
      (fun g => (⟨g.1, g.2.1⟩ : {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v}))
      (by
        intro a b hab
        apply Subtype.ext
        exact congrArg (fun z : {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} =>
          (z : V →ₗ[F2] F2)) hab)
  obtain ⟨ft, hftW, hftK⟩ := hex
  have hne : Nonempty {g : V →ₗ[F2] F2 // (∀ v ∈ W, g v = f v) ∧ g.domRestrict N ∈ K} :=
    ⟨⟨ft, hftW, hftK⟩⟩
  have hnum : 1 ≤ Nat.card {g : V →ₗ[F2] F2 // (∀ v ∈ W, g v = f v) ∧ g.domRestrict N ∈ K} :=
    Nat.card_pos
  have hden : Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v}
      = 2 ^ (Module.finrank F2 V - Module.finrank F2 ↥W) := natCard_extensions W f
  have hdenle : Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} ≤ 2 ^ c := by
    rw [hden]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdenpos : (0 : ℝ) < (Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} : ℝ) := by
    rw [hden]; positivity
  rw [le_div_iff₀ hdenpos, inv_mul_eq_div, div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ c)]
  have h1 : (1 : ℝ) ≤ (Nat.card {g : V →ₗ[F2] F2 // (∀ v ∈ W, g v = f v)
      ∧ g.domRestrict N ∈ K} : ℝ) := by exact_mod_cast hnum
  have h2 : (Nat.card {g : V →ₗ[F2] F2 // ∀ v ∈ W, g v = f v} : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast hdenle
  nlinarith [h1, h2, (by positivity : (0:ℝ) < (2:ℝ) ^ c)]

/-- On the successful event the repair map is the identity, so the replacement does not remove
the legal-extension event. -/
theorem legalRepair_eq_self {N : Submodule F2 V} (K : Set (↥N →ₗ[F2] F2)) (g₀ : V →ₗ[F2] F2)
    {g : V →ₗ[F2] F2} (hg : g.domRestrict N ∈ K) : legalRepair K g₀ g = g := by
  classical
  unfold legalRepair
  split
  · rfl
  · next hh => exact absurd hg hh

end

end Hardness.FourToOne
