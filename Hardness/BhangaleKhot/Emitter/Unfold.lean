import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# Unfolding a folded assignment along an arbitrary splitting

A folded vertex `c` of the folded 3-Lin game of Dinur–Khot–Kindler–Minzer–Safra (DKKMS,
`UniqueGames.DKKMS.ThreeLin.foldedGame`) is a class of A-vertices `(U, L)`; an assignment `σ` to
`c` is a linear function on the representative subspace `c.repSpace`, and
`FoldedVertex.unfold σ h` is its unfolding at a member of the class.

The main result, `unfold_apply_of_split`, evaluates the unfolding at a member `b`, at a vector of
`b.L` written as `ya + za + zb` with `ya` in another member `a`'s subspace `a.L` and `za`, `zb` in
the equation spaces `a.H`, `b.H`: the value is `unfold σ ha ya + h_{U_a} za + h_{U_b} zb`, where
`h_U = inst.eqFun U` is the right-hand-side function of the tuple `U`. This holds for every such
splitting. General position (`generalPosition`) makes `ya` unique (`L_inf_sup_H`), and a common
solution of the equations of both tuples makes the constant independent of how `za + zb` is split.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open Boolean Grassmann UniqueGames.DKKMS.ThreeLin Boolean Grassmann Boolean Grassmann
open UniqueGames.DKKMS

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ} {hthin : inst.PairwiseThin}

/-- The extension of `f` on `L` by `h` on `H` evaluates to `f y + h z` at `y + z`. -/
theorem extend_apply_add {V : Type*} [AddCommGroup V] [Module F2 V] {L H : Submodule F2 V}
    (hdisj : L ⊓ H = ⊥) (f : LocalFun L) (h : LocalFun H) (x : (L ⊔ H : Submodule F2 V)) (y : L)
    (z : H) (hx : (x : V) = (y : V) + (z : V)) : extend hdisj f h x = f y + h z := by
  have hl : extend hdisj f h ⟨(y : V), (le_sup_left : L ≤ L ⊔ H) y.2⟩ = f y :=
    congrFun (congrArg DFunLike.coe (extend_restrict_left hdisj f h)) y
  have hr : extend hdisj f h ⟨(z : V), (le_sup_right : H ≤ L ⊔ H) z.2⟩ = h z :=
    congrFun (congrArg DFunLike.coe (extend_restrict_right hdisj f h)) z
  have hxeq : x = ⟨(y : V), (le_sup_left : L ≤ L ⊔ H) y.2⟩ + ⟨(z : V), (le_sup_right : H ≤ L ⊔ H) z.2⟩ :=
    Subtype.ext hx
  rw [hxeq, map_add, hl, hr]

/-- The unfolding at a member `a` of `c`, at `x = y + z` with `y ∈ c.repSpace` and `z ∈ a.H`, is
`σ y + h_{U_a} z`. -/
theorem unfold_apply_rep {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) (σ : LocalFun c.repSpace)
    (x : a.L) (y : c.repSpace) (z : a.H) (hx : (x : Space ι) = (y : Space ι) + (z : Space ι)) :
    FoldedVertex.unfold σ h x = σ y + inst.eqFun a.U z := by
  unfold FoldedVertex.unfold unfoldAt unfoldFull
  rw [resLE_apply]
  exact extend_apply_add _ σ (inst.eqFun a.U) _ y z hx

/-- For two members `a`, `b` of the same class, `a.L ⊓ (a.H ⊔ b.H) = ⊥`. -/
theorem L_inf_sup_H {c : FoldedVertex hthin k ell} {a b : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c)
    (hb : (FoldedVertex.mk b : FoldedVertex hthin k ell) = c) : a.L ⊓ (a.H ⊔ b.H) = ⊥ := by
  refine eq_bot_iff.2 fun d hd => ?_
  obtain ⟨hdL, hdH⟩ := Submodule.mem_inf.1 hd
  obtain ⟨r, hr, h, hh, hrh⟩ := Submodule.mem_sup.1 (FoldedVertex.le_sup_repSpace ha hdL)
  have hrH : r ∈ a.H ⊔ b.H := by
    have : r = d - h := by rw [← hrh]; abel
    rw [this]
    exact Submodule.sub_mem _ hdH (Submodule.mem_sup_left hh)
  have hr0 : r = 0 := by
    have := generalPosition c a b ha hb
    have hmem : r ∈ c.repSpace ⊓ (a.H ⊔ b.H) := Submodule.mem_inf.2 ⟨hr, hrH⟩
    rw [this] at hmem
    exact (Submodule.mem_bot F2).1 hmem
  subst hr0
  rw [zero_add] at hrh
  subst hrh
  have hmem : h ∈ a.L ⊓ a.H := Submodule.mem_inf.2 ⟨hdL, hh⟩
  rw [a.L_inf] at hmem
  exact hmem

/-- **Unfolding at an arbitrary splitting across two members of a class.** If `a`, `b` lie in the
class `c` and `x ∈ b.L` equals `ya + za + zb` with `ya ∈ a.L`, `za ∈ a.H`, `zb ∈ b.H`, then the
unfolding of `σ` at `b` takes the value `unfold σ ha ya + h_{U_a} za + h_{U_b} zb` at `x`. -/
theorem unfold_apply_of_split {c : FoldedVertex hthin k ell} {a b : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c)
    (hb : (FoldedVertex.mk b : FoldedVertex hthin k ell) = c) (σ : LocalFun c.repSpace)
    (x : b.L) (ya : a.L) (za : a.H) (zb : b.H)
    (hx : (x : Space ι) = (ya : Space ι) + (za : Space ι) + (zb : Space ι)) :
    FoldedVertex.unfold σ hb x
      = FoldedVertex.unfold σ ha ya + inst.eqFun a.U za + inst.eqFun b.U zb := by
  classical
  -- a common solution `w` of the equations of both tuples
  obtain ⟨w, hw⟩ := inst.exists_witness_of_separated
    (separated_union hthin a.legit b.legit a.legitB b.legitB)
  have hwa : ∀ z : a.H, inst.eqFun a.U z = dotFun w z := fun z => by
    rw [← inst.globalRes_eq_eqFun a.legit (w := w) (fun e he => hw e (Finset.mem_union_left _ he))]
    rfl
  have hwb : ∀ z : b.H, inst.eqFun b.U z = dotFun w z := fun z => by
    rw [← inst.globalRes_eq_eqFun b.legit (w := w) (fun e he => hw e (Finset.mem_union_right _ he))]
    rfl
  -- the splitting through the representative
  obtain ⟨y, hy, zb', hzb', hsum⟩ := Submodule.mem_sup.1 (FoldedVertex.le_sup_repSpace hb x.2)
  have hyA : y ∈ a.L ⊔ a.H := by
    rw [FoldedVertex.sup_eq_of_mk_eq ha]
    exact Submodule.mem_sup_left hy
  obtain ⟨ya', hya', za', hza', hsum'⟩ := Submodule.mem_sup.1 hyA
  -- unfold at `b` through the representative
  have h1 := unfold_apply_rep hb σ x ⟨y, hy⟩ ⟨zb', hzb'⟩ hsum.symm
  -- unfold at `a` at `ya'`, through the representative
  have h2 := unfold_apply_rep ha σ ⟨ya', hya'⟩ ⟨y, hy⟩ ⟨za', hza'⟩ (by
    show ya' = y + za'
    have hzz : za' + za' = (0 : Space ι) := by
      funext i
      exact CharTwo.add_self_eq_zero (za' i)
    rw [← hsum', add_assoc, hzz, add_zero])
  -- the two `A`-parts agree
  have hd : (ya : Space ι) - ya' ∈ a.L ⊓ (a.H ⊔ b.H) := by
    refine Submodule.mem_inf.2 ⟨Submodule.sub_mem _ ya.2 hya', ?_⟩
    have : (ya : Space ι) - ya' = (za' + zb') - (za + zb) := by
      have e1 : (x : Space ι) = ya' + za' + zb' := by rw [hsum', hsum]
      have : (ya : Space ι) + za + zb = ya' + za' + zb' := hx.symm.trans e1
      rw [sub_eq_sub_iff_add_eq_add]
      calc (ya : Space ι) + (za + zb) = ya + za + zb := by abel
        _ = ya' + za' + zb' := this
        _ = (za' + zb') + ya' := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.add_mem_sup hza' hzb')
      (Submodule.add_mem_sup za.2 zb.2)
  rw [L_inf_sup_H ha hb, Submodule.mem_bot, sub_eq_zero] at hd
  have hyy : ya = ⟨ya', hya'⟩ := Subtype.ext hd
  -- and the two constants agree
  have hz : (za : Space ι) + zb = za' + zb' := by
    have e1 : (x : Space ι) = ya' + za' + zb' := by rw [hsum', hsum]
    have : (ya : Space ι) + za + zb = ya' + za' + zb' := hx.symm.trans e1
    rw [hd] at this
    calc (za : Space ι) + zb = ya' + za + zb - ya' := by abel
      _ = ya' + za' + zb' - ya' := by rw [this]
      _ = za' + zb' := by abel
  rw [h1, hyy, h2, hwa, hwa, hwb, hwb]
  have hlin : dotFun w (za : Space ι) + dotFun w zb = dotFun w za' + dotFun w zb' := by
    rw [← map_add, ← map_add, hz]
  show σ ⟨y, hy⟩ + dotFun w zb' = σ ⟨y, hy⟩ + dotFun w za' + dotFun w za + dotFun w zb
  have key : ∀ A B C D F : F2, B + D = C + F → A + F = A + C + B + D := by decide
  exact key _ _ _ _ _ hlin

end Hardness.BhangaleKhot.Poly.FE
