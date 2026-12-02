import PCP.BGHSV05.CSP.Universality

/-!
# Fixed-input extraction guards for the §5 soundness argument

The uniform `ProperWitness` construction has no input length in its local constraint system.  For
the corrected `Accepts'` predicate (erratum E6), the soundness argument of §5, which samples the
input, needs a CSP instance whose fixed input length `K` is already reflected in its local
coloring rules.  This file builds one (`InputGuarded.coloring`): colors carry an `Option Bool`
tag, and a vertex role requires a Boolean tag, equal to the extracted bit, on the `K` input
vertices and a blank tag on the input positions beyond `K`.  The original coloring check and the
original extraction map remain in the local constraint, so acceptance is unchanged
(`InputGuarded.accepts_iff_coloring`), and every satisfying assignment of the arithmetized CSP is
consistent with some Boolean input word (`InputGuarded.exists_fixedK_inputGuardedUniAlgCSP`).
-/

namespace PCP.BGHSV05
section

noncomputable section

namespace InputGuarded

/-- The three vertex roles: input vertex, input position beyond `K`, and every other vertex. -/
abbrev Role := Fin 3

/-- The role of the `K` input vertices. -/
def prefixRole : Role := ⟨0, by decide⟩

/-- The role of the input positions at index `K` or beyond. -/
def suffixRole : Role := ⟨1, by decide⟩

/-- The role of all remaining vertices. -/
def otherRole : Role := ⟨2, by decide⟩

/-- The vertex carrying the `i`-th input bit, at index `2 · 2 ^ t + 1 + i` of the de Bruijn
graph. -/
def prefixVertex (t K : ℕ) (i : Fin K) :
    DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)

/-- `v` is one of the `K` input vertices. -/
def prefixAt (t K : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
  ∃ i : Fin K, v = prefixVertex t K i

/-- `v` is an input position at index `m ≥ K` (with `2 · 2 ^ t + 1 + m < 8 · 2 ^ t`). -/
def suffixAt (t K : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
  ∃ m : ℕ, K ≤ m ∧ 2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
    v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)

/-- The role of a vertex: input vertex, input position beyond `K`, or other. -/
noncomputable def role (t K : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Role := by
  classical
  exact if prefixAt t K v then prefixRole else
    if suffixAt t K v then suffixRole else otherRole

/-- The guard on a tagged color at a vertex of role `r`: on input vertices the tag is a bit equal to
the extracted bit; beyond the input, the tag is blank and nothing is extracted; elsewhere the tag
is blank. -/
def colorGuard (P : GeneralizedDeBruijnGraphColoring) (r : Role)
    (c : P.Color × Option Bool) : Prop :=
  if r = prefixRole then ∃ b : Bool, c.2 = some b ∧ P.extract c.1 = some b
  else if r = suffixRole then c.2 = none ∧ P.extract c.1 = none
  else c.2 = none

/-- The input-guarded coloring problem: colors of `P` tagged by `Option Bool`, vertex types
refined by `role`, and the local constraint of `P` conjoined with `colorGuard`. Extraction reads
the tag. -/
def coloring (P : GeneralizedDeBruijnGraphColoring) (K : ℕ) :
    GeneralizedDeBruijnGraphColoring where
  Color := P.Color × Option Bool
  extract c := c.2
  VType := P.VType × Role
  colorConstraint vt a b c :=
    constraintBool
      (P.colorConstraint vt.1 a.1 b.1 c.1 = false ∧ colorGuard P vt.2 a)
  vType t v := (P.vType t v, role t K v)

@[simp] theorem coloring_colorConstraint_eq_false_iff
    (P : GeneralizedDeBruijnGraphColoring) (K : ℕ)
    (vt : P.VType × Role) (a b c : P.Color × Option Bool) :
    (coloring P K).colorConstraint vt a b c = false ↔
      P.colorConstraint vt.1 a.1 b.1 c.1 = false ∧ colorGuard P vt.2 a := by
  exact constraintBool_eq_false_iff _

theorem deBruijnVertexOfIndex_injective_bounded {t a b : ℕ}
    (ha : a < 2 ^ (t + 3)) (hb : b < 2 ^ (t + 3))
    (h : deBruijnVertexOfIndex t a = deBruijnVertexOfIndex t b) : a = b := by
  have hbits := congrArg Prod.snd h
  have hnatBits : natBits (t + 3) ⟨a, ha⟩ = natBits (t + 3) ⟨b, hb⟩ := by
    funext j
    have hj := congrFun hbits j
    change a.testBit j.val = b.testBit j.val at hj
    simpa [natBits] using hj
  exact congrArg Fin.val ((natBits_injective (t + 3)) hnatBits)

theorem not_prefixAt_of_suffixAt {t K : ℕ} (hK : K < 2 ^ t)
    {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
    (hsuffix : suffixAt t K v) : ¬ prefixAt t K v := by
  intro hprefix
  obtain ⟨m, hmK, hmbound, hmv⟩ := hsuffix
  obtain ⟨i, hiv⟩ := hprefix
  have hindex : 2 * 2 ^ t + 1 + m = 2 * 2 ^ t + 1 + i.val :=
    deBruijnVertexOfIndex_injective_bounded
      (by rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]; exact hmbound)
      (by rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]; omega)
      (hmv.symm.trans hiv)
  omega

theorem role_eq_prefix_of_prefixAt {t K : ℕ}
    {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
    (hprefix : prefixAt t K v) : role t K v = prefixRole := by
  simp [role, hprefix]

theorem role_eq_suffix_of_suffixAt {t K : ℕ} (hK : K < 2 ^ t)
    {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
    (hsuffix : suffixAt t K v) : role t K v = suffixRole := by
  have hnotprefix := not_prefixAt_of_suffixAt hK hsuffix
  simp [role, hnotprefix, hsuffix]

/-- `P` and its input-guarded coloring accept the same inputs of length `K < 2 ^ t`. -/
theorem accepts_iff_coloring (P : GeneralizedDeBruijnGraphColoring)
    (t K : ℕ) (hK : K < 2 ^ t) (y : Fin K → Bool) :
    P.Accepts' t K y ↔ (coloring P K).Accepts' t K y := by
  classical
  constructor
  · rintro ⟨C, hC, hInput⟩
    let C' : DeBruijnVertex (t + 3) ((t + 3) ^ 2) →
        (coloring P K).Color := fun v =>
      (C v, if prefixAt t K v then P.extract (C v) else none)
    have hC' : (coloring P K).SatisfiesColoringConstraints t C' := by
      intro v
      have hguard : colorGuard P (role t K v) (C' v) := by
        by_cases hp : prefixAt t K v
        · obtain ⟨i, hiv⟩ := hp
          have hp' : prefixAt t K v := ⟨i, hiv⟩
          have hi : P.extract (C v) = some (y i) := by
            rw [hiv]
            exact hInput.1 i
          have hr := role_eq_prefix_of_prefixAt ⟨i, hiv⟩
          rw [hr]
          refine ⟨y i, ?_, hi⟩
          simp [C', hp', hi]
        · by_cases hs : suffixAt t K v
          · obtain ⟨m, hm, hmbound, hmv⟩ := hs
            have hmblank : P.extract (C v) = none := by
              rw [hmv]
              exact hInput.2 m hm hmbound
            have hr := role_eq_suffix_of_suffixAt hK ⟨m, hm, hmbound, hmv⟩
            rw [hr]
            simp [colorGuard, C', hp, hmblank, prefixRole, suffixRole]
          · have hr : role t K v = otherRole := by
              simp [role, hp, hs]
            rw [hr]
            simp [colorGuard, C', hp, prefixRole, suffixRole, otherRole]
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v)) = false
      rw [coloring_colorConstraint_eq_false_iff]
      exact ⟨hC v, hguard⟩
    refine ⟨C', hC', ?_⟩
    constructor
    · intro i
      have hp : prefixAt t K (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)) :=
        ⟨i, rfl⟩
      have hi := hInput.1 i
      change (C' (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))).2 = some (y i)
      simp [C', hp, hi]
    · intro m hm hmbound
      have hs : suffixAt t K (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)) :=
        ⟨m, hm, hmbound, rfl⟩
      have hp := not_prefixAt_of_suffixAt hK hs
      simp [C', coloring, hp]
      
  · rintro ⟨C', hC', hInput⟩
    let C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color := fun v => (C' v).1
    have hC : P.SatisfiesColoringConstraints t C := by
      intro v
      have hv := hC' v
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v)) = false at hv
      have hparts := (coloring_colorConstraint_eq_false_iff P K
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v))).mp hv
      simpa [C] using hparts.1
    refine ⟨C, hC, ?_⟩
    constructor
    · intro i
      let v := prefixVertex t K i
      have hp : prefixAt t K v := ⟨i, rfl⟩
      have hr := role_eq_prefix_of_prefixAt hp
      have hv := hC' v
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v)) = false at hv
      have hparts := (coloring_colorConstraint_eq_false_iff P K
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v))).mp hv
      have hguard := hparts.2
      rw [hr] at hguard
      obtain ⟨b, hbtag, hbextract⟩ := hguard
      have htag : (C' v).2 = some (y i) := by
        change (C' (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))).2 = some (y i)
        simpa [coloring] using hInput.1 i
      have hby : b = y i := by
        apply Option.some.inj
        exact hbtag.symm.trans htag
      have horig : P.extract (C v) = some b := by
        simpa [C, v] using hbextract
      simpa [hby, v, prefixVertex] using horig
    · intro m hm hmbound
      let v := deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
      have hs : suffixAt t K v := ⟨m, hm, hmbound, rfl⟩
      have hr := role_eq_suffix_of_suffixAt hK hs
      have hv := hC' v
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v)) = false at hv
      have hparts := (coloring_colorConstraint_eq_false_iff P K
        (P.vType t v, role t K v) (C' v)
        (C' (deBruijnSucc0 v)) (C' (deBruijnSucc1 v))).mp hv
      have hguard := hparts.2
      rw [hr] at hguard
      have hnone := hguard.2
      simpa [C, v] using hnone

/-- The input-guarded coloring, arithmetized by `ProperWitness.exists_at`: a `UniAlgCSP t 18`
accepting the same inputs of length `K` as `P`, with nonzero slopes, field room
`R.h + cBits + 9`, the degree bound `2 ^ (R.h + cBits + 6)` on constraint polynomials, and the
property that every satisfying assignment of degree at most `2 ^ R.h` is consistent with some
Boolean input word `z : Fin K → Bool`. Here `cBits = Fintype.card (coloring P K).Color + 1`. -/

theorem exists_fixedK_inputGuardedUniAlgCSP
    (P : GeneralizedDeBruijnGraphColoring) {t K : ℕ} (hK : K < 2 ^ t) :
    ∃ R : UniAlgCSP t 18,
      (∀ y : Fin K → Bool, P.Accepts' t K y ↔ R.Accepts' K hK.le y) ∧
      (∀ i : Fin 18, R.slope i ≠ 0) ∧
      R.h + (Fintype.card (coloring P K).Color + 1) + 9 ≤
        Module.finrank R.𝔹 R.𝔽 ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h → R.SatisfiesConstraint A →
        ∃ z : Fin K → Bool,
          R.inputConsistency K hK.le z (fun x => A.eval x)) ∧
      (∀ (A : Polynomial R.𝔽), A.natDegree ≤ 2 ^ R.h →
        (R.constraintPolynomial A).natDegree ≤
          2 ^ (R.h + (Fintype.card (coloring P K).Color + 1) + 6)) := by
  classical
  obtain ⟨R, -, -, hslopes, hEquiv, hslack, hdecode, hdegree, _hparameters⟩ :=
    ProperWitness.exists_at (coloring P K) t
  refine ⟨R, ?_, hslopes, hslack, ?_, hdegree⟩
  · intro y
    exact (accepts_iff_coloring P t K hK y).trans (hEquiv K y hK)
  · intro A hAdeg hAsat
    rcases hdecode A hAsat with ⟨C, hC, hfull⟩
    have hprefixSome : ∀ i : Fin K,
        ∃ b : Bool, (coloring P K).extract (C (prefixVertex t K i)) = some b := by
      intro i
      let v := prefixVertex t K i
      have hp : prefixAt t K v := ⟨i, rfl⟩
      have hr := role_eq_prefix_of_prefixAt hp
      have hv := hC v
      change (coloring P K).colorConstraint
        (P.vType t v, role t K v) (C v)
        (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v)) = false at hv
      have hparts := (coloring_colorConstraint_eq_false_iff P K
        (P.vType t v, role t K v) (C v)
        (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v))).mp hv
      have hguard := hparts.2
      rw [hr] at hguard
      obtain ⟨b, hbtag, -⟩ := hguard
      refine ⟨b, ?_⟩
      simpa [coloring, v] using hbtag
    let z : Fin K → Bool := fun i => Classical.choose (hprefixSome i)
    refine ⟨z, ?_⟩
    constructor
    · intro i
      have hi : i.val < 2 ^ t := lt_of_lt_of_le i.isLt hK.le
      let j : Fin (2 ^ t) := ⟨i.val, hi⟩
      have hlast : j.val ≠ 2 ^ t - 1 := by
        dsimp [j]
        omega
      calc
        R.extract (A.eval (R.I ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩).1) =
            (coloring P K).extract
              (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val))) := by
          simpa [j, hlast] using hfull j
        _ = some (z i) := by
          simpa [z, prefixVertex] using Classical.choose_spec (hprefixSome i)
    · intro k hk
      by_cases hlast : k.val = 2 ^ t - 1
      · simpa [hlast] using hfull k
      · let v := deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + k.val)
        have hbound : 2 * 2 ^ t + 1 + k.val < 8 * 2 ^ t := by
          omega
        have hs : suffixAt t K v := ⟨k.val, hk, hbound, rfl⟩
        have hr := role_eq_suffix_of_suffixAt hK hs
        have hv := hC v
        change (coloring P K).colorConstraint
          (P.vType t v, role t K v) (C v)
          (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v)) = false at hv
        have hparts := (coloring_colorConstraint_eq_false_iff P K
          (P.vType t v, role t K v) (C v)
          (C (deBruijnSucc0 v)) (C (deBruijnSucc1 v))).mp hv
        have hguard := hparts.2
        rw [hr] at hguard
        have hnone := hguard.1
        calc
          R.extract (A.eval (R.I k).1) =
              (coloring P K).extract (C v) := by
            simpa [v, hlast] using hfull k
          _ = none := by
            simpa [coloring] using hnone

end InputGuarded

end
end
end PCP.BGHSV05
