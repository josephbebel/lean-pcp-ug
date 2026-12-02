import Slice.BKM.Gap.Triangle

/-!
# Juntas on the balanced multislice and equivariant operators

The level bound of Section 6 of the notes on the Braverman–Khot–Minzer (BKM) balanced multislice
(see `Slice.BKM.Gap.Basic`) uses a *compression* step: an
eigenvalue of an `S_N`-equivariant operator on a low-degree space is already an eigenvalue on a
fixed-coordinate junta space.  The step follows Braverman--Khot--Lifshitz--Minzer (BKLM), *An
Invariance Principle for the Multi-slice, with Applications*, Section 3, whose argument is short:

* a function `f` is a `J`-junta iff `f` is invariant under every permutation fixing `J`
  pointwise.  The `⟸` direction rests on the coordinate action of `Stab J` being transitive on
  `{z : z|_J = α}`, which holds because two such points have the same colour counts off `J`;
* the operator commutes with the `S_N` action (for `T_n` this is `actOnFun_walkOp_comm`);
* hence the operator preserves every junta space `V_J`: for `π` fixing `J` and `f` a `J`-junta,
  `π·(Rf) = R(π·f) = Rf`, so `Rf` is `Stab J`-invariant, so it is a `J`-junta.

This file proves the first and the third statement for the BKM balanced multislice
(`isJunta_iff_stabilizer_invariant`, `isJunta_of_equivariant`), and applies the third to the
walk operator (`isJunta_walkOp`).
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-! ## Relative transitivity of the coordinate action -/

/-- Off a set `J` on which `x` and `y` agree, each colour occupies the same number of
coordinates under `x` as under `y`. -/
lemma card_offJ_fiber_eq (n : ℕ) (J : Finset (Fin (6 * n))) (x y : MultiSlice n)
    (hJ : ∀ i ∈ J, x.1 i = y.1 i) (a : Fin 3) :
    (Finset.univ.filter (fun i : Fin (6 * n) => i ∉ J ∧ x.1 i = a)).card
      = (Finset.univ.filter (fun i : Fin (6 * n) => i ∉ J ∧ y.1 i = a)).card := by
  classical
  have hsplit : ∀ z : MultiSlice n,
      (Finset.univ.filter (fun i : Fin (6 * n) => z.1 i = a)).card
        = (Finset.univ.filter (fun i : Fin (6 * n) => i ∈ J ∧ z.1 i = a)).card
          + (Finset.univ.filter (fun i : Fin (6 * n) => i ∉ J ∧ z.1 i = a)).card := by
    intro z
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      by_cases hi : i ∈ J <;> simp [hi]
    · refine Finset.disjoint_left.mpr (fun i hi hi' => ?_)
      simp only [Finset.mem_filter] at hi hi'
      exact hi'.2.1 hi.2.1
  have hJeq : (Finset.univ.filter (fun i : Fin (6 * n) => i ∈ J ∧ x.1 i = a)).card
      = (Finset.univ.filter (fun i : Fin (6 * n) => i ∈ J ∧ y.1 i = a)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, ha⟩
      exact ⟨hi, by rw [← hJ i hi]; exact ha⟩
    · rintro ⟨hi, ha⟩
      exact ⟨hi, by rw [hJ i hi]; exact ha⟩
  have hx := hsplit x
  have hy := hsplit y
  rw [x.2 a] at hx
  rw [y.2 a] at hy
  omega

/-- The same count, as a `Fintype.card` of the off-`J` subtype fibres. -/
lemma card_subtype_offJ_fiber_eq (n : ℕ) (J : Finset (Fin (6 * n))) (x y : MultiSlice n)
    (hJ : ∀ i ∈ J, x.1 i = y.1 i) (a : Fin 3) :
    Fintype.card {i : {i : Fin (6 * n) // i ∉ J} // x.1 i.1 = a}
      = Fintype.card {i : {i : Fin (6 * n) // i ∉ J} // y.1 i.1 = a} := by
  classical
  have hcount : ∀ z : MultiSlice n,
      Fintype.card {i : {i : Fin (6 * n) // i ∉ J} // z.1 i.1 = a}
        = (Finset.univ.filter (fun i : Fin (6 * n) => i ∉ J ∧ z.1 i = a)).card := by
    intro z
    rw [Fintype.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (p := fun i : Fin (6 * n) => i ∉ J)
        (q := fun i : Fin (6 * n) => z.1 i = a)),
      Fintype.card_subtype]
  rw [hcount x, hcount y]
  exact card_offJ_fiber_eq n J x y hJ a

/-- **Relative transitivity.**  If `x` and `y` agree on `J`, some permutation fixing `J`
pointwise carries `x` to `y`. -/
lemma exists_perm_fixing_of_agree_on (n : ℕ) (J : Finset (Fin (6 * n))) (x y : MultiSlice n)
    (hJ : ∀ i ∈ J, x.1 i = y.1 i) :
    ∃ π : Equiv.Perm (Fin (6 * n)),
      (∀ i ∈ J, π i = i) ∧ coordAct n π x = y := by
  classical
  -- the colour-fibre bijection off `J`
  let ex : {i : Fin (6 * n) // i ∉ J} ≃
      Σ a : Fin 3, {i : {i : Fin (6 * n) // i ∉ J} // x.1 i.1 = a} :=
    (Equiv.sigmaFiberEquiv (fun i : {i : Fin (6 * n) // i ∉ J} => x.1 i.1)).symm
  let ey : {i : Fin (6 * n) // i ∉ J} ≃
      Σ a : Fin 3, {i : {i : Fin (6 * n) // i ∉ J} // y.1 i.1 = a} :=
    (Equiv.sigmaFiberEquiv (fun i : {i : Fin (6 * n) // i ∉ J} => y.1 i.1)).symm
  let emid : (Σ a : Fin 3, {i : {i : Fin (6 * n) // i ∉ J} // x.1 i.1 = a}) ≃
      Σ a : Fin 3, {i : {i : Fin (6 * n) // i ∉ J} // y.1 i.1 = a} :=
    Equiv.sigmaCongrRight (fun a =>
      Fintype.equivOfCardEq (card_subtype_offJ_fiber_eq n J x y hJ a))
  let en : Equiv.Perm {i : Fin (6 * n) // i ∉ J} := ex.trans (emid.trans ey.symm)
  refine ⟨Equiv.Perm.subtypeCongr (Equiv.refl {i : Fin (6 * n) // i ∈ J}) en, ?_, ?_⟩
  · intro i hi
    simpa using Equiv.Perm.subtypeCongr.left_apply
      (ep := Equiv.refl {i : Fin (6 * n) // i ∈ J}) (en := en) (p := fun i => i ∈ J)
      (h := hi)
  · apply Subtype.ext
    funext i
    show x.1 ((Equiv.Perm.subtypeCongr (Equiv.refl {i : Fin (6 * n) // i ∈ J}) en).symm i)
      = y.1 i
    by_cases hi : i ∈ J
    · have hfix : (Equiv.Perm.subtypeCongr
          (Equiv.refl {i : Fin (6 * n) // i ∈ J}) en).symm i = i := by
        have := Equiv.Perm.subtypeCongr.left_apply
          (ep := (Equiv.refl {i : Fin (6 * n) // i ∈ J}).symm) (en := en.symm)
          (p := fun i => i ∈ J) (h := hi)
        simpa [Equiv.Perm.subtypeCongr.symm] using this
      rw [hfix]
      exact hJ i hi
    · have hval : (Equiv.Perm.subtypeCongr
          (Equiv.refl {i : Fin (6 * n) // i ∈ J}) en).symm i = (en.symm ⟨i, hi⟩).1 := by
        have := Equiv.Perm.subtypeCongr.right_apply
          (ep := (Equiv.refl {i : Fin (6 * n) // i ∈ J}).symm) (en := en.symm)
          (p := fun i => i ∈ J) (h := hi)
        simpa [Equiv.Perm.subtypeCongr.symm] using this
      rw [hval]
      -- `en` matches colour fibres, so its inverse carries the `y`-colour of `i` back to `x`
      set u : {i : Fin (6 * n) // i ∉ J} := ⟨i, hi⟩ with hu
      set v : {i : Fin (6 * n) // i ∉ J} := en.symm u with hv
      have hvu : en v = u := by rw [hv]; exact en.apply_symm_apply u
      have hstep : emid (ex v) = ey u := by
        have h1 : ey (en v) = ey u := congrArg ey hvu
        have h2 : ey (en v) = emid (ex v) := by
          show ey (ey.symm (emid (ex v))) = emid (ex v)
          exact ey.apply_symm_apply _
        rw [← h2, h1]
      have hfst : (emid (ex v)).1 = (ex v).1 := rfl
      have hgoal : (ex v).1 = (ey u).1 := by
        rw [← hfst, hstep]
      show x.1 v.1 = y.1 i
      exact hgoal

/-! ## Juntas are the stabilizer-invariant functions -/

/-- A function on the balanced multislice is a `J`-junta exactly when it is invariant under every
coordinate permutation fixing `J` pointwise (BKLM, Section 3). -/
lemma isJunta_iff_stabilizer_invariant (n : ℕ) (J : Finset (Fin (6 * n)))
    (h : MultiSlice n → ℝ) :
    IsJunta n J h ↔
      ∀ π : Equiv.Perm (Fin (6 * n)), (∀ i ∈ J, π i = i) → actOnFun n π h = h := by
  constructor
  · intro hJ π hπ
    funext x
    refine hJ (coordAct n π x) x (fun i hi => ?_)
    show x.1 (π.symm i) = x.1 i
    have : π.symm i = i := by
      have := hπ i hi
      exact (Equiv.symm_apply_eq π).mpr this.symm
    rw [this]
  · intro hinv x y hxy
    obtain ⟨π, hπJ, hπxy⟩ := exists_perm_fixing_of_agree_on n J y x (fun i hi => (hxy i hi).symm)
    have := congrFun (hinv π hπJ) y
    show h x = h y
    rw [← hπxy]
    exact this

/-! ## Equivariant operators preserve junta spaces -/

/-- Any operator commuting with the coordinate action preserves every junta space (BKLM,
Section 3): for `π` fixing `J` and `f` a `J`-junta, `π·(Rf) = R(π·f) = Rf`, so `Rf` is
`Stab J`-invariant, hence a `J`-junta. -/
lemma isJunta_of_equivariant {n : ℕ} (R : (MultiSlice n → ℝ) → (MultiSlice n → ℝ))
    (hcomm : ∀ (π : Equiv.Perm (Fin (6 * n))) (f : MultiSlice n → ℝ),
      actOnFun n π (R f) = R (actOnFun n π f))
    {J : Finset (Fin (6 * n))} {h : MultiSlice n → ℝ} (hJ : IsJunta n J h) :
    IsJunta n J (R h) := by
  rw [isJunta_iff_stabilizer_invariant] at hJ ⊢
  intro π hπ
  rw [hcomm π h, hJ π hπ]

/-- The BKM walk operator preserves every junta space. -/
lemma isJunta_walkOp {n : ℕ} {J : Finset (Fin (6 * n))} {h : MultiSlice n → ℝ}
    (hJ : IsJunta n J h) : IsJunta n J (walkOp n h) :=
  isJunta_of_equivariant (walkOp n) (fun π f => actOnFun_walkOp_comm n π f) hJ

end Slice.BKM.Gap
