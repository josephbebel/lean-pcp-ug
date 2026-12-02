import UniqueGames.DKKMS.Reduction.ThreeLin

/-!
# Unfolding a folded assignment, and the unfolding claim (Section 4.2 of DKKMS)

In Section 4.2 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games
Conjecture?*, an assignment to a folded vertex is a linear function `σ : R → F₂` on the class
representative.  It is *unfolded* at `(U, L)` by taking the `(H_U, h_U)`-extension of `σ` and
restricting it to `L`, the paper's `A(U,L) = σ̃_U|_L` (`ThreeLin.unfoldFull`,
`ThreeLin.unfoldAt`).

The unfolding claim (`ThreeLin.unfoldAt_agree`) is what makes the folded constraint graph
non-degenerate: the unfoldings of a single `σ` at two members of the same class agree on any
subspace `D` contained in both `L₁` and `L₂`.  The paper's proof produces a single linear
function `h` on `H_{U₁} + H_{U₂}` restricting to `h_{U₁}` and to `h_{U₂}`; then the
`(H, h)`-extension of `σ` computes both unfoldings at once, so they cannot disagree anywhere.

Here that consistent `h` is given by a global functional `⟪w, ·⟫` with `⟪w, x_e⟫ = b_e` for
every `e ∈ U₁ ∪ U₂`, which exists as soon as the two tuples are *jointly separated*
(`ThreeLin.Separated`): every equation of `U₁ ∪ U₂` owns a variable that no other equation of
`U₁ ∪ U₂` uses.  That is the intersection structure the paper checks ("the equations can be
reordered so that ... the collection `{x_e}` consists of linearly independent vectors").
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]

namespace ThreeLin
open Grassmann

variable (inst : ThreeLin ι E)

/-! ## A functional on `H_U` is determined by its values on the generators -/

omit [DecidableEq E] in
/-- Two global functionals agreeing on the generators `x_e`, `e ∈ U`, agree on all of `H_U`. -/
theorem eqOn_eqSpace_of_agrees {U : Finset E} {w w' : Space ι}
    (hw : ∀ e ∈ U, dotFun w (inst.eqVec e) = dotFun w' (inst.eqVec e)) :
    ∀ v ∈ inst.eqSpace U, dotFun w v = dotFun w' v := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨e, he, rfl⟩
    exact hw e he
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro c x _ hx
    simp [map_smul, hx]

omit [DecidableEq E] in
/-- Hence the side condition `h_U` is computed by any global witness with the prescribed values
on the generators, in particular by one chosen for a larger tuple. -/
theorem globalRes_eq_eqFun {U : Finset E} (hU : inst.Legit U) {w : Space ι}
    (hw : ∀ e ∈ U, dotFun w (inst.eqVec e) = inst.rhs e) :
    globalRes (dotFun w) (inst.eqSpace U) = inst.eqFun U := by
  ext v
  refine inst.eqOn_eqSpace_of_agrees ?_ (v : Space ι) v.2
  intro e he
  rw [hw e he, inst.dotFun_rhsWitness_eqVec hU he]

/-! ## Jointly separated tuples admit a common witness -/

/-- A family of equations is *separated* when every member owns a variable that no other member
uses.  Legitimate tuples are separated, and so is the union of two legitimate tuples of an
instance in which distinct equations share at most one variable (`separated_union`). -/
def Separated (U : Finset E) : Prop :=
  ∀ e ∈ U, ∃ i ∈ inst.vars e, ∀ e' ∈ U, e' ≠ e → i ∉ inst.vars e'

omit [Fintype ι] [DecidableEq E] in
theorem Separated.of_legit {U : Finset E} (hU : inst.Legit U) : inst.Separated U := by
  intro e he
  refine ⟨inst.repr e, inst.repr_mem e, ?_⟩
  intro e' he' hne
  exact Finset.disjoint_left.1 (hU e he e' he' (Ne.symm hne)) (inst.repr_mem e)

omit [DecidableEq E] in
/-- **A common witness for a separated family.**  There is a global functional whose pairing
with `x_e` is `b_e`, simultaneously for every `e` in the family. -/
theorem exists_witness_of_separated {U : Finset E} (hU : inst.Separated U) :
    ∃ w : Space ι, ∀ e ∈ U, dotFun w (inst.eqVec e) = inst.rhs e := by
  classical
  -- choose the private variable of each equation
  choose pick hpick_mem hpick_private using fun e (he : e ∈ U) => hU e he
  -- and place the right-hand side there
  refine ⟨fun i => ∑ e ∈ U.attach, if pick e.1 e.2 = i then inst.rhs e.1 else 0, ?_⟩
  intro e he
  rw [inst.dotFun_eqVec]
  have hswap : ∑ i ∈ inst.vars e,
        (∑ e' ∈ U.attach, if pick e'.1 e'.2 = i then inst.rhs e'.1 else 0) =
      ∑ e' ∈ U.attach, if pick e'.1 e'.2 ∈ inst.vars e then inst.rhs e'.1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e' _
    by_cases hmem : pick e'.1 e'.2 ∈ inst.vars e
    · rw [ite_eq_left hmem, Finset.sum_eq_single (pick e'.1 e'.2)]
      · rw [ite_eq_left rfl]
      · intro i _ hne
        rw [ite_eq_right fun h => hne h.symm]
      · intro hcon
        exact absurd hmem hcon
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [ite_eq_right]
      intro hp
      exact hmem (hp ▸ hi)
  rw [hswap, Finset.sum_eq_single (⟨e, he⟩ : {x // x ∈ U})]
  · rw [ite_eq_left (hpick_mem e he)]
  · intro e' _ hne
    rw [ite_eq_right]
    intro hmem
    exact hpick_private e'.1 e'.2 e he (fun heq => hne (Subtype.ext heq.symm)) hmem
  · intro hcon
    exact absurd (Finset.mem_attach _ _) hcon

/-! ## Unfolding -/

variable {inst}

/-- **Definition (Unfolding).**  The `(H_U, h_U)`-extension of an assignment `σ` to the class
representative `R`, defined when `R ∩ H_U = {0}`. -/
def unfoldFull {R : Submodule F2 (Space ι)} {U : Finset E}
    (hR : R ⊓ inst.eqSpace U = ⊥) (σ : LocalFun R) :
    LocalFun (R ⊔ inst.eqSpace U) :=
  extend hR σ (inst.eqFun U)

/-- The unfolded assignment at `(U, L)`: restrict the extension to `L`. -/
def unfoldAt {R L : Submodule F2 (Space ι)} {U : Finset E}
    (hR : R ⊓ inst.eqSpace U = ⊥) (σ : LocalFun R)
    (hL : L ≤ R ⊔ inst.eqSpace U) :
    LocalFun L :=
  resLE hL (unfoldFull hR σ)

/-! ## The unfolding claim -/

omit [DecidableEq E] in
/-- The unfolding at `(U, L)` is the restriction of the `(H, h)`-extension built from a joint
witness, where `H = H_{U₁} + H_{U₂}`.  This is the step that lets two unfoldings be compared. -/
theorem unfoldFull_eq_resLE_joint {R : Submodule F2 (Space ι)} {U : Finset E}
    (hUlegit : inst.Legit U) {H : Submodule F2 (Space ι)} (hUH : inst.eqSpace U ≤ H)
    (hR : R ⊓ inst.eqSpace U = ⊥) (hRH : R ⊓ H = ⊥) (σ : LocalFun R)
    {w : Space ι} (hw : ∀ e ∈ U, dotFun w (inst.eqVec e) = inst.rhs e) :
    unfoldFull hR σ =
      resLE (sup_le_sup_left hUH R) (extend hRH σ (globalRes (dotFun w) H)) := by
  -- both sides restrict to `σ` on `R` and to `h_U` on `H_U`, so uniqueness identifies them
  rw [unfoldFull]
  refine (eq_extend hR σ (inst.eqFun U) _ ?_ ?_).symm
  · rw [resLE_trans]
    exact extend_restrict_left hRH σ (globalRes (dotFun w) H)
  · rw [resLE_trans]
    have hres : resLE (hUH.trans (le_sup_right : H ≤ R ⊔ H))
        (extend hRH σ (globalRes (dotFun w) H)) =
        resLE hUH (resLE (le_sup_right : H ≤ R ⊔ H)
          (extend hRH σ (globalRes (dotFun w) H))) := (resLE_trans _ _ _).symm
    rw [hres, extend_restrict_right hRH σ (globalRes (dotFun w) H)]
    rw [resLE_globalRes]
    exact globalRes_eq_eqFun inst hUlegit hw

/-- **The unfolding claim of Section 4.2.**  Let `σ` be an assignment to the class
representative `R`, and let `(U₁, L₁)` and `(U₂, L₂)` both unfold it.  Then for any subspace `D`
contained in both `L₁` and `L₂` the two unfoldings agree on `D`.

The hypothesis `inst.Separated (U₁ ∪ U₂)` is the paper's check that "the collection `{x_e}`
consists of linearly independent vectors": every equation of the union owns a variable no other
equation of the union uses.  `separated_union` derives it from legitimacy of `U₁`, `U₂` and the
sharing bound `PairwiseThin`, and `unfoldAt_agree_of_regular` is the resulting form of this claim
stated in terms of the source instance. -/
theorem unfoldAt_agree {R L₁ L₂ D : Submodule F2 (Space ι)} {U₁ U₂ : Finset E}
    (hU₁ : inst.Legit U₁) (hU₂ : inst.Legit U₂)
    (hsep : inst.Separated (U₁ ∪ U₂))
    (hR₁ : R ⊓ inst.eqSpace U₁ = ⊥) (hR₂ : R ⊓ inst.eqSpace U₂ = ⊥)
    (hRH : R ⊓ (inst.eqSpace U₁ ⊔ inst.eqSpace U₂) = ⊥)
    (σ : LocalFun R)
    (hL₁ : L₁ ≤ R ⊔ inst.eqSpace U₁) (hL₂ : L₂ ≤ R ⊔ inst.eqSpace U₂)
    (hD₁ : D ≤ L₁) (hD₂ : D ≤ L₂) :
    resLE hD₁ (unfoldAt hR₁ σ hL₁) = resLE hD₂ (unfoldAt hR₂ σ hL₂) := by
  -- one global witness serves both tuples ...
  obtain ⟨w, hw⟩ := exists_witness_of_separated inst hsep
  have hw₁ : ∀ e ∈ U₁, dotFun w (inst.eqVec e) = inst.rhs e :=
    fun e he => hw e (Finset.mem_union_left _ he)
  have hw₂ : ∀ e ∈ U₂, dotFun w (inst.eqVec e) = inst.rhs e :=
    fun e he => hw e (Finset.mem_union_right _ he)
  -- ... so both unfoldings are restrictions of the single `(H, h)`-extension of `σ`
  rw [unfoldAt, unfoldAt,
    unfoldFull_eq_resLE_joint hU₁ (le_sup_left) hR₁ hRH σ hw₁,
    unfoldFull_eq_resLE_joint hU₂ (le_sup_right) hR₂ hRH σ hw₂]
  simp only [resLE_trans]

end ThreeLin

end UniqueGames.DKKMS
