import PCP.Max3Lin.Basic
import Boolean.FKN.CubeFourier
import Probability.Events.Basic

/-!
# Harsha–Sudan §4: the constant-query inner verifier

This file formalizes the objects of §4 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

Given an outer `p`-prover verifier that has produced questions `q₁, …, q_p` and a circuit
`C : (Fin p → 𝒜) → Bool` on the (would-be) answers, the *inner verifier* `V_inner` accesses long
codes of the `p` answers through oracles `A₁, …, A_p` and an auxiliary oracle `B` and probes them
with one query to each `Aᵢ` and seven queries to `B` (steps 1–5 of `V_inner` in §4).

## Sign convention

§4 fixes `𝒜 = {+1,-1}^a` and says explicitly: "we will assume all Boolean
functions map to `{+1,-1}`, with `-1` representing the logical true." So the paper's accept
condition `C(a₁,…,a_p) = -1` is, under this library's fixed convention (`false = +1`,
`true = -1`, matching `PCP.BoolCube`, `Boolean.CubeFourier.signOf` and `Boolean.Cube.sgn`)
exactly `C x = true`. As a number this is the opposite of the accept value `C(a₁,…,a_p) = 1` of
Definition 3 (`PCP.HarshaSudan.MIPClass`): `accept … = true` there is the paper's `C = 1`. Both
denote the event "the outer verifier accepts"; the module `PCP.HarshaSudan.Inner.ComposedVerifier`
explains how the composition matches them. The paper's `∧` on `{+1,-1}`-valued (Boolean)
quantities is `Bool.and` (`&&`) on the `Bool` encoding, since `true ↦ -1` is logical truth.
Multiplication of signs is `Bool.xor`, per `PCP.BoolCube.mul`/`sgn_xor`.

## Main definitions

* `SatSet C` — the paper's `ℬ = {a | C(a) = -1}`, as a subtype.
* `proj C i` — the projection `π_i : ℬ → 𝒜`.
* `Oracles C` — the `p+1` oracles `A₁,…,A_p,B`.
* `InnerRand C` — the inner verifier's random choices (steps 1–2).
* `accepts`, `acceptanceProb` — the verifier's accept predicate and acceptance probability
  (step 5).

## Main results

* `accepts_of_longCode` / `acceptanceProb_eq_one_of_longCode` — **perfect completeness**:
  the long codes of a satisfying assignment always accept.
* `false_of_folded_isEmpty` — a folded table on an empty index set cannot exist.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

noncomputable section

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]

/-! ## The satisfying set `ℬ`, its projections, and the oracles -/

/-- `ℬ = {(a₁,…,a_p) | C(a₁,…,a_p) = -1}`, i.e. (under the sign convention
above) the strings on which `C` evaluates to `true`. -/
abbrev SatSet (C : (Fin p → 𝒜) → Bool) := {x : Fin p → 𝒜 // C x = true}

instance instFintypeSatSet (C : (Fin p → 𝒜) → Bool) : Fintype (SatSet C) :=
  Subtype.fintype _

instance instDecidableEqSatSet (C : (Fin p → 𝒜) → Bool) : DecidableEq (SatSet C) :=
  Subtype.instDecidableEq

/-- The projection `π_i : ℬ → 𝒜`. -/
def proj (C : (Fin p → 𝒜) → Bool) (i : Fin p) : SatSet C → 𝒜 := fun x => x.1 i

/-- The `p + 1` oracles `A₁,…,A_p` and `B`: queries to `Aᵢ` are functions
`𝒜 → Bool`, queries to `B` are functions `ℬ → Bool`. -/
structure Oracles (C : (Fin p → 𝒜) → Bool) where
  /-- The `p` answer-encoding oracles `A₁,…,A_p`. -/
  A : Fin p → (𝒜 → Bool) → Bool
  /-- The auxiliary oracle `B`. -/
  B : (SatSet C → Bool) → Bool

/-! ## The inner verifier's randomness (steps 1–2) -/

/-- The inner verifier's random choices: `f₁,…,f_p : 𝒜 → Bool` and `f, g₁, g₂, h₁, h₂ : ℬ → Bool`
(steps 1–2). -/
structure InnerRand (C : (Fin p → 𝒜) → Bool) where
  /-- The `p` random queries `f₁, …, f_p` to `A₁, …, A_p` (step 1). -/
  fs : Fin p → 𝒜 → Bool
  /-- The random query `f` to `B` (step 2). -/
  f : SatSet C → Bool
  /-- The random query `g₁` to `B` (step 2). -/
  g₁ : SatSet C → Bool
  /-- The random query `g₂` to `B` (step 2). -/
  g₂ : SatSet C → Bool
  /-- The random query `h₁` to `B` (step 2). -/
  h₁ : SatSet C → Bool
  /-- The random query `h₂` to `B` (step 2). -/
  h₂ : SatSet C → Bool

/-- Repackage `InnerRand C` as the product of its six fields, to transport the `Fintype`
instance. -/
def innerRandEquivProd (C : (Fin p → 𝒜) → Bool) :
    InnerRand C ≃
      (Fin p → 𝒜 → Bool) × (SatSet C → Bool) × (SatSet C → Bool) × (SatSet C → Bool) ×
        (SatSet C → Bool) × (SatSet C → Bool) where
  toFun r := (r.fs, r.f, r.g₁, r.g₂, r.h₁, r.h₂)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _r := rfl
  right_inv _t := rfl

instance instFintypeInnerRand (C : (Fin p → 𝒜) → Bool) : Fintype (InnerRand C) :=
  Fintype.ofEquiv _ (innerRandEquivProd C).symm

instance instInhabitedInnerRand (C : (Fin p → 𝒜) → Bool) : Inhabited (InnerRand C) :=
  ⟨{ fs := fun _ _ => false, f := fun _ => false, g₁ := fun _ => false, g₂ := fun _ => false,
      h₁ := fun _ => false, h₂ := fun _ => false }⟩

/-! ## The xor-fold product `∏ᵢ fᵢ ∘ πᵢ`

The product of signs is a right fold of `Bool.xor` over `List.finRange p`, which matches sign
multiplication under `Boolean.CubeFourier.signOf` (`signOf_xor`). -/

/-- Fold `Bool.xor` over `g` along a list, the `Bool`-under-xor analogue of `List.prod`. -/
private def xorFold {β : Type*} (g : β → Bool) (l : List β) : Bool :=
  l.foldr (fun i acc => Bool.xor (g i) acc) false

/-- Sign multiplication is `Bool.xor`, per `PCP.BoolCube.mul`/`sgn_xor` (used by the ACC identity
in `PCP.HarshaSudan.Inner.Acc`). -/
theorem signOf_xor (a b : Bool) : signOf (Bool.xor a b) = signOf a * signOf b := by
  cases a <;> cases b <;> simp [signOf]

private theorem signOf_xorFold {β : Type*} (g : β → Bool) (l : List β) :
    signOf (xorFold g l) = (l.map (fun i => signOf (g i))).prod := by
  induction l with
  | nil => simp [xorFold, signOf]
  | cons a l ih =>
      simp only [xorFold, List.foldr_cons, List.map_cons, List.prod_cons]
      rw [signOf_xor]
      congr 1

/-- `∏_{i=1}^p f_i ∘ π_i` in the `Bool`/xor encoding (step 3). -/
def projProduct (C : (Fin p → 𝒜) → Bool) (fs : Fin p → 𝒜 → Bool) : SatSet C → Bool :=
  fun x => xorFold (fun i => fs i (proj C i x)) (List.finRange p)

omit [Fintype 𝒜] [DecidableEq 𝒜] in
theorem signOf_projProduct (C : (Fin p → 𝒜) → Bool) (fs : Fin p → 𝒜 → Bool) (x : SatSet C) :
    signOf (projProduct C fs x) = ∏ i : Fin p, signOf (fs i (proj C i x)) := by
  unfold projProduct
  rw [signOf_xorFold, Fin.prod_univ_def]

/-! ## `g` and `h` (step 3) -/

/-- `g = f·(g₁ ∧ g₂)·(∏ f_i ∘ π_i)`. -/
def gQuery (C : (Fin p → 𝒜) → Bool) (ρ : InnerRand C) : SatSet C → Bool :=
  fun x => Bool.xor (ρ.f x) (Bool.xor (ρ.g₁ x && ρ.g₂ x) (projProduct C ρ.fs x))

/-- `h = f·(h₁ ∧ h₂)·(∏ f_i ∘ π_i)`. -/
def hQuery (C : (Fin p → 𝒜) → Bool) (ρ : InnerRand C) : SatSet C → Bool :=
  fun x => Bool.xor (ρ.f x) (Bool.xor (ρ.h₁ x && ρ.h₂ x) (projProduct C ρ.fs x))

/-! ## The `p + 7` queried bits (step 4) -/

variable {C : (Fin p → 𝒜) → Bool}

/-- `y_i = A_i(f_i)`, for `i ∈ {1,…,p}` (step 4). -/
def yBit (O : Oracles C) (ρ : InnerRand C) (i : Fin p) : Bool := O.A i (ρ.fs i)

/-- `∏_{i=1}^p y_i` (step 5), in the `Bool`/xor encoding. -/
def yProduct (O : Oracles C) (ρ : InnerRand C) : Bool := xorFold (yBit O ρ) (List.finRange p)

omit [Fintype 𝒜] [DecidableEq 𝒜] in
theorem signOf_yProduct (O : Oracles C) (ρ : InnerRand C) :
    signOf (yProduct O ρ) = ∏ i : Fin p, signOf (yBit O ρ i) := by
  unfold yProduct
  rw [signOf_xorFold, Fin.prod_univ_def]

/-- `w = B(f)` (step 4). -/
def wBit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B ρ.f

/-- `u_1 = B(g_1)` (step 4). -/
def u₁Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B ρ.g₁

/-- `u_2 = B(g_2)` (step 4). -/
def u₂Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B ρ.g₂

/-- `v_1 = B(h_1)` (step 4). -/
def v₁Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B ρ.h₁

/-- `v_2 = B(h_2)` (step 4). -/
def v₂Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B ρ.h₂

/-- `z_1 = B(g)` (step 4). -/
def z₁Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B (gQuery C ρ)

/-- `z_2 = B(h)` (step 4). -/
def z₂Bit (O : Oracles C) (ρ : InnerRand C) : Bool := O.B (hQuery C ρ)

/-! ## The accept condition (step 5) -/

/-- `w ∏_i y_i = (u_1 ∧ u_2) z_1 = (v_1 ∧ v_2) z_2` (step 5), in the `Bool`/xor
encoding: sign multiplication is `Bool.xor` and `∧` is `Bool.and`. -/
def accepts (O : Oracles C) (ρ : InnerRand C) : Prop :=
  Bool.xor (wBit O ρ) (yProduct O ρ) = Bool.xor (u₁Bit O ρ && u₂Bit O ρ) (z₁Bit O ρ) ∧
    Bool.xor (wBit O ρ) (yProduct O ρ) = Bool.xor (v₁Bit O ρ && v₂Bit O ρ) (z₂Bit O ρ)

/-- The inner verifier's acceptance probability, averaged over its randomness `ρ`. -/
def acceptanceProb (O : Oracles C) : ℝ := Probability.eventProb (fun ρ : InnerRand C => accepts O ρ)

/-! ## Perfect completeness -/

/-- The `Bool`-under-xor identity behind perfect completeness:
`xor A (xor f (xor A P)) = xor f P`. -/
private theorem xor_conjugate_cancel (f A P : Bool) :
    Bool.xor A (Bool.xor f (Bool.xor A P)) = Bool.xor f P := by
  cases f <;> cases A <;> cases P <;> rfl

omit [Fintype 𝒜] [DecidableEq 𝒜] in
/-- **Perfect completeness** (§4): the long codes of any `x ∈ ℬ` (i.e.
`A_i(f) = f(a_i)`, `B(g) = g(a_1,…,a_p)`) always accept. -/
theorem accepts_of_longCode (x : SatSet C) (O : Oracles C)
    (hA : ∀ i f, O.A i f = f (x.1 i)) (hB : ∀ g, O.B g = g x) (ρ : InnerRand C) :
    accepts O ρ := by
  have hy : yBit O ρ = fun i => ρ.fs i (proj C i x) := by
    funext i
    exact hA i (ρ.fs i)
  have hyprod : yProduct O ρ = projProduct C ρ.fs x := by
    unfold yProduct projProduct
    rw [hy]
  have hw : wBit O ρ = ρ.f x := hB ρ.f
  have hu₁ : u₁Bit O ρ = ρ.g₁ x := hB ρ.g₁
  have hu₂ : u₂Bit O ρ = ρ.g₂ x := hB ρ.g₂
  have hv₁ : v₁Bit O ρ = ρ.h₁ x := hB ρ.h₁
  have hv₂ : v₂Bit O ρ = ρ.h₂ x := hB ρ.h₂
  have hz₁ : z₁Bit O ρ = Bool.xor (ρ.f x) (Bool.xor (ρ.g₁ x && ρ.g₂ x) (projProduct C ρ.fs x)) := by
    unfold z₁Bit
    rw [hB (gQuery C ρ)]
    rfl
  have hz₂ : z₂Bit O ρ = Bool.xor (ρ.f x) (Bool.xor (ρ.h₁ x && ρ.h₂ x) (projProduct C ρ.fs x)) := by
    unfold z₂Bit
    rw [hB (hQuery C ρ)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hw, hyprod, hu₁, hu₂, hz₁, xor_conjugate_cancel]
  · rw [hw, hyprod, hv₁, hv₂, hz₂, xor_conjugate_cancel]

private theorem eventProb_true_of_nonempty {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    Probability.eventProb (fun _ : Ω => True) = 1 := by
  classical
  unfold Probability.eventProb Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Perfect completeness, as an acceptance probability: the long codes of any `x ∈ ℬ` are
accepted with probability `1`. -/
theorem acceptanceProb_eq_one_of_longCode (x : SatSet C) (O : Oracles C)
    (hA : ∀ i f, O.A i f = f (x.1 i)) (hB : ∀ g, O.B g = g x) :
    acceptanceProb O = 1 := by
  unfold acceptanceProb
  have heq : (fun ρ : InnerRand C => accepts O ρ) = (fun _ : InnerRand C => True) := by
    funext ρ
    exact propext ⟨fun _ => trivial, fun _ => accepts_of_longCode x O hA hB ρ⟩
  rw [heq]
  exact eventProb_true_of_nonempty

/-! ## A degenerate case ruled out -/

/-- A folded table on an empty index type cannot exist: this rules out the degenerate `ℬ = ∅`
case (a folded oracle table on `SatSet C → Bool` would need `SatSet C` nonempty). -/
theorem false_of_folded_isEmpty {I : Type*} [IsEmpty I] {T : (I → Bool) → Bool}
    (hT : PCP.BoolCube.Folded T) : False := by
  set x : I → Bool := fun a => (IsEmpty.elim ‹IsEmpty I› a) with hx
  have hxx : PCP.BoolCube.neg x = x := funext (fun a => (IsEmpty.elim ‹IsEmpty I› a))
  have h := hT x
  rw [hxx] at h
  cases hval : T x <;> rw [hval] at h <;> simp at h

end

end Inner
end
end PCP.HarshaSudan
