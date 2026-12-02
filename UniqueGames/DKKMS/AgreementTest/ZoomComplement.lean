import UniqueGames.DKKMS.TestSide.Modularity
import Grassmann.Subspace.SideCondition
import UniqueGames.DKKMS.AgreementTest.SmallIntersection
import UniqueGames.DKKMS.Reduction.Alphabet

/-!
# The zoom window as a Grassmannian of a complement

The proof of `card_qList_le` (the bound on the size of the `Q`-list in the soundness analysis of
Dinur, Khot, Kindler, Minzer and Safra (DKKMS)) uses an **erasure** in place of the paper's
quotient shift. The erasure rests on a concrete identification

    Zoom[Q, W]  ≃  Gr(W ⊓ U, ℓ - q),        L ↦ L ⊓ U

for `U` a complement of `Q`. The cardinality equality alone is `card_zoom_eq_grCard`; the erasure
needs the *map*, because it transports a table on the window to a table on `Gr(U, ℓ-q)`.

Everything follows from the modular law (module `UniqueGames.DKKMS.TestSide.Modularity`):
`L = Q ⊔ (L ⊓ U)` recovers `L`, so the map is injective, and `(Q ⊔ M) ⊓ U = M` for `M ≤ U` gives
the inverse.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## Splitting along a complement -/

omit [Finite V] [Module.Finite F2 V] in
/-- **A subspace above `Q` is recovered from its trace on a complement.** -/
theorem sup_inf_complement {Q U L : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQL : Q ≤ L) :
    Q ⊔ (L ⊓ U) = L := by
  have h := sup_inf_eq_self (H := Q) (W := U) (Y := L) hQL (by rw [sup_comm, hQU]; exact le_top)
  rw [sup_comm] at h
  exact h

omit [Finite V] [Module.Finite F2 V] in
/-- **Conversely, the trace of `Q ⊔ M` on `U` is `M`.** -/
theorem inf_sup_complement {Q U M : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) (hMU : M ≤ U) :
    (Q ⊔ M) ⊓ U = M := by
  have hmod : (M ⊔ Q) ⊓ U = M ⊔ (Q ⊓ U) := sup_inf_assoc_of_le Q hMU
  rw [hQUbot, sup_bot_eq] at hmod
  rw [sup_comm]
  exact hmod

omit [Finite V] in
/-- **The trace has the expected dimension.** -/
theorem finrank_inf_complement {Q U L : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQL : Q ≤ L) :
    Module.finrank F2 (L ⊓ U : Submodule F2 V) + Module.finrank F2 Q = Module.finrank F2 L := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ U) Q
  have hsup : (L ⊓ U) ⊔ Q = L := by rw [sup_comm]; exact sup_inf_complement hQU hQL
  have hinf : ((L ⊓ U) ⊓ Q : Submodule F2 V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine le_trans (le_inf (le_trans inf_le_left inf_le_right) inf_le_right) ?_
    rw [inf_comm]
    exact le_of_eq hQUbot
  rw [hsup, hinf, finrank_bot] at hsum
  omega

omit [Finite V] in
/-- **The dimension going the other way.** -/
theorem finrank_sup_complement {Q U M : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) (hMU : M ≤ U) :
    Module.finrank F2 (Q ⊔ M : Submodule F2 V)
      = Module.finrank F2 Q + Module.finrank F2 M := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q M
  have hinf : (Q ⊓ M : Submodule F2 V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine le_trans (le_inf inf_le_left (le_trans inf_le_right hMU)) ?_
    exact le_of_eq hQUbot
  rw [hinf, finrank_bot] at hsum
  omega

/-! ## The window correspondence

Both directions of the bijection `Zoom[Q,W] ≃ {M ≤ W ⊓ U : dim M = ℓ - q}`.
-/

omit [Module.Finite F2 V] in
/-- The trace of a window member lands below `W ⊓ U`. -/
theorem inf_le_inf_of_mem_zoom {ell : ℕ} {Q U W : Submodule F2 V} {L : GrVertex ell V}
    (hL : L ∈ zoom ell Q W) : (L : Submodule F2 V) ⊓ U ≤ W ⊓ U :=
  le_inf (le_trans inf_le_left (mem_zoom.1 hL).2) inf_le_right

omit [Module.Finite F2 V] in
/-- **Injectivity**: distinct window members have distinct traces. -/
theorem inf_injOn_zoom {ell : ℕ} {Q U W : Submodule F2 V} (hQU : Q ⊔ U = ⊤)
    {L L' : GrVertex ell V} (hL : L ∈ zoom ell Q W) (hL' : L' ∈ zoom ell Q W)
    (h : (L : Submodule F2 V) ⊓ U = (L' : Submodule F2 V) ⊓ U) : L = L' := by
  refine Subtype.ext ?_
  rw [← sup_inf_complement hQU (mem_zoom.1 hL).1, ← sup_inf_complement hQU (mem_zoom.1 hL').1, h]

/-- **Surjectivity**: every subspace of `W ⊓ U` of the right dimension is a trace. -/
theorem exists_mem_zoom_inf_eq {ell q : ℕ} {Q U W M : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    (hMW : M ≤ W ⊓ U) (hM : Module.finrank F2 M + q = ell) :
    ∃ L : GrVertex ell V, L ∈ zoom ell Q W ∧ (L : Submodule F2 V) ⊓ U = M := by
  have hMU : M ≤ U := le_trans hMW inf_le_right
  have hdim : Module.finrank F2 (Q ⊔ M : Submodule F2 V) = ell := by
    rw [finrank_sup_complement hQUbot hMU, hQ]
    omega
  refine ⟨⟨Q ⊔ M, hdim⟩, mem_zoom.2 ⟨le_sup_left, sup_le hQW (le_trans hMW inf_le_left)⟩, ?_⟩
  exact inf_sup_complement hQUbot hMU

/-! ## The agreement correspondence

This is the property the erasure is built for: on the `λ`-class, where the table already agrees
with `g` on `Q`, a window member agrees with `g` **exactly when its trace does**. So agreement
upstairs and agreement downstairs are the same event, in both directions, and both occurrence and
maximality transport. (The paper's shift gives only one direction, which is why the paper's
argument proves occurrence of the transported pair but not its maximality.)

The underlying fact is `eq_of_restrict_eq`: a function on `Q ⊕ M` is determined by its
restrictions to `Q` and `M`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- Restricting along an equality of subspaces is injective. -/
theorem localFun_eq_of_resLE_eq {A B : Submodule F2 V} (hAB : A = B) (h : B ≤ A)
    {f g : LocalFun A} (hres : resLE h f = resLE h g) : f = g := by
  ext x
  have hx : (x : V) ∈ B := hAB ▸ x.2
  exact congrArg (fun u : LocalFun B => u ⟨(x : V), hx⟩) hres

omit [Finite V] [Module.Finite F2 V] in
/-- **Two functions agreeing on `Q` are equal exactly when they agree on `M`.** -/
theorem localFun_eq_iff_of_disjoint {Q M : Submodule F2 V} (hQM : Q ⊓ M = ⊥)
    (f g : LocalFun (Q ⊔ M))
    (hQ : resLE (le_sup_left : Q ≤ Q ⊔ M) f = resLE (le_sup_left : Q ≤ Q ⊔ M) g) :
    f = g ↔ resLE (le_sup_right : M ≤ Q ⊔ M) f = resLE (le_sup_right : M ≤ Q ⊔ M) g := by
  constructor
  · intro h; rw [h]
  · intro h; exact eq_of_restrict_eq hQM f g hQ h

omit [Finite V] [Module.Finite F2 V] in
/-- **The correspondence at a window member.**  With `Q ≤ L` and `U` a complement of `Q`, two
functions on `L` that agree on `Q` are equal exactly when they agree on the trace `L ⊓ U`. -/
theorem localFun_eq_iff_trace {Q U L : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQL : Q ≤ L) (f g : LocalFun L)
    (hQ : resLE hQL f = resLE hQL g) :
    f = g ↔ resLE (inf_le_left : L ⊓ U ≤ L) f = resLE (inf_le_left : L ⊓ U ≤ L) g := by
  have hsplit : Q ⊔ (L ⊓ U) = L := sup_inf_complement hQU hQL
  have hdisj : (Q ⊓ (L ⊓ U) : Submodule F2 V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine le_trans (le_inf inf_le_left (le_trans inf_le_right inf_le_right)) ?_
    exact le_of_eq hQUbot
  constructor
  · intro h; rw [h]
  · intro h
    -- transport both to `Q ⊔ (L ⊓ U)` and pin them there
    refine localFun_eq_of_resLE_eq hsplit.symm (le_of_eq hsplit) ?_
    refine eq_of_restrict_eq hdisj _ _ ?_ ?_
    · exact hQ
    · exact h

/-! ## Shifting a table by a global function

The erasure subtracts a fixed global `λ̂` from the table, so that on the `λ`-class the values
become local. Shifting the table and the target by the *same* global function preserves agreement
exactly. This part of the paper's construction is correct; the paper's argument fails only at
transporting maximality, which the correspondence above handles.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem globalRes_sub (g p : V →ₗ[F2] F2) (S : Submodule F2 V) :
    globalRes (g - p) S = globalRes g S - globalRes p S := rfl

/-- The table shifted by a global function. -/
def shiftAssignment {ell : ℕ} (F : Assignment ell V) (p : V →ₗ[F2] F2) : Assignment ell V :=
  fun L => F L - globalRes p (L : Submodule F2 V)

omit [Finite V] [Module.Finite F2 V] in
/-- **Shifting preserves agreement, exactly.** -/
theorem agreesWith_shift_iff {ell : ℕ} (F : Assignment ell V) (p g : V →ₗ[F2] F2)
    (L : GrVertex ell V) :
    shiftAssignment F p L = globalRes (g - p) (L : Submodule F2 V)
      ↔ F L = globalRes g (L : Submodule F2 V) := by
  rw [shiftAssignment, globalRes_sub, sub_left_inj]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **Hence shifting preserves the global agreement rate.** -/
theorem globalAgreement_shift {ell : ℕ} (F : Assignment ell V) (p g : V →ₗ[F2] F2) :
    globalAgreement (shiftAssignment F p) (g - p) = globalAgreement F g := by
  classical
  unfold globalAgreement
  congr 1
  funext L
  by_cases h : F L = globalRes g (L : Submodule F2 V)
  · rw [ite_eq_left h, ite_eq_left ((agreesWith_shift_iff F p g L).2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h ((agreesWith_shift_iff F p g L).1 hc))]

/-! ## Changing ambient to the complement

`F_λ` lives on `Gr(U, ℓ-q)`, i.e. over the ambient **type** `↥U`, so running `card_mList_le` on it
is a change of ambient.  These are the three facts that change needs: the dimension of `U`, and
the two directions of the correspondence between subspaces of `V` below `U` and subspaces of
`↥U`, with dimension preserved.
-/

omit [Finite V] in
/-- **The complement's dimension.** -/
theorem finrank_complement {Q U : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) :
    Module.finrank F2 Q + Module.finrank F2 U = Module.finrank F2 V := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q U
  rw [hQU, hQUbot, finrank_bot, finrank_top] at hsum
  omega

omit [Finite V] [Module.Finite F2 V] in
/-- Going down and back up is the identity. -/
theorem comap_map_subtype (U : Submodule F2 V) (N : Submodule F2 ↥U) :
    Submodule.comap U.subtype (N.map U.subtype) = N :=
  Submodule.comap_map_eq_of_injective (Submodule.injective_subtype U) N

omit [Finite V] [Module.Finite F2 V] in
/-- Going up and back down is the identity, for subspaces below `U`. -/
theorem map_comap_subtype {U M : Submodule F2 V} (h : M ≤ U) :
    (Submodule.comap U.subtype M).map U.subtype = M := by
  rw [Submodule.map_comap_eq, Submodule.range_subtype]
  exact inf_eq_right.2 h

omit [Finite V] [Module.Finite F2 V] in
/-- The correspondence preserves dimension. -/
theorem finrank_comap_subtype {U M : Submodule F2 V} (h : M ≤ U) :
    Module.finrank F2 (Submodule.comap U.subtype M) = Module.finrank F2 M := by
  conv_rhs => rw [← map_comap_subtype h]
  rw [Submodule.finrank_map_subtype_eq]

omit [Finite V] in
/-- **A window member's trace, as a subspace of `↥U` of the right dimension.** -/
theorem finrank_comap_trace {ell q : ℕ} {Q U L : Submodule F2 V} (hQU : Q ⊔ U = ⊤)
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQL : Q ≤ L)
    (hL : Module.finrank F2 L = ell) :
    Module.finrank F2 (Submodule.comap U.subtype (L ⊓ U)) + q = ell := by
  rw [finrank_comap_subtype (inf_le_right : L ⊓ U ≤ U), ← hQ, ← hL]
  exact finrank_inf_complement hQU hQUbot hQL

/-! ## The erased table

Assembling `F_λ`.  For `N` a subspace of `↥U` of dimension `ℓ - q`, push it up to `M ≤ U ≤ V`,
form `L = Q ⊔ M` (dimension `ℓ`), and read off the shifted table there — **provided** `F[L]`
restricts to `λ` on `Q`.  Off that class the table is whatever the supplied `D` says, which is
where the random values go.
-/

/-- The subspace of `V` under a subspace of `↥U`. -/
def liftSub (U : Submodule F2 V) (N : Submodule F2 ↥U) : Submodule F2 V := N.map U.subtype

omit [Finite V] [Module.Finite F2 V] in
theorem liftSub_le (U : Submodule F2 V) (N : Submodule F2 ↥U) : liftSub U N ≤ U :=
  Submodule.map_subtype_le _ _

omit [Finite V] [Module.Finite F2 V] in
theorem finrank_liftSub (U : Submodule F2 V) (N : Submodule F2 ↥U) :
    Module.finrank F2 (liftSub U N) = Module.finrank F2 N :=
  Submodule.finrank_map_subtype_eq _ _

omit [Finite V] [Module.Finite F2 V] in
theorem mem_liftSub {U : Submodule F2 V} {N : Submodule F2 ↥U} (x : ↥N) :
    ((x : ↥U) : V) ∈ liftSub U N :=
  Submodule.mem_map_of_mem x.2

/-- **The window member over `N`.**  `Q ⊔ (the lift of N)`, of dimension `ℓ`. -/
def vertexOver {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (N : GrVertex (ell - q) ↥U) : GrVertex ell V :=
  ⟨Q ⊔ liftSub U (N : Submodule F2 ↥U), by
    rw [finrank_sup_complement hQUbot (liftSub_le U _), hQ, finrank_liftSub, N.2]
    omega⟩

omit [Finite V] in
theorem vertexOver_coe {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (N : GrVertex (ell - q) ↥U) :
    (vertexOver hq hQUbot hQ N : Submodule F2 V) = Q ⊔ liftSub U (N : Submodule F2 ↥U) := rfl

/-- The embedding of `N` into the window member over it. -/
def embOver {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (N : GrVertex (ell - q) ↥U) :
    ↥(N : Submodule F2 ↥U) →ₗ[F2] ↥(vertexOver hq hQUbot hQ N : Submodule F2 V) :=
  LinearMap.codRestrict _ (U.subtype.comp (N : Submodule F2 ↥U).subtype) fun x => by
    rw [vertexOver_coe]
    exact (le_sup_right : liftSub U (N : Submodule F2 ↥U) ≤ _) (mem_liftSub x)

open Boolean
open Classical in
/-- **The erased table.**  On the `λ`-class it is the shifted table pulled back along the
identification; off it, whatever `D` supplies. -/
def erasedAssignment {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (F : Assignment ell V) (lamhat : V →ₗ[F2] F2)
    (lam : LocalFun Q) (D : Assignment (ell - q) ↥U) : Assignment (ell - q) ↥U :=
  fun N =>
    if resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (F (vertexOver hq hQUbot hQ N)) = lam then
      (shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)).comp (embOver hq hQUbot hQ N)
    else D N

open Boolean Grassmann
omit [Finite V] in
open Classical in
/-- On the `λ`-class the erased table *is* the pullback of the shifted table. -/
theorem erasedAssignment_of_class {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (F : Assignment ell V)
    (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) (D : Assignment (ell - q) ↥U)
    {N : GrVertex (ell - q) ↥U}
    (h : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (F (vertexOver hq hQUbot hQ N)) = lam) :
    erasedAssignment hq hQUbot hQ F lamhat lam D N
      = (shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)).comp (embOver hq hQUbot hQ N) := by
  rw [erasedAssignment, ite_eq_left h]

open Boolean Grassmann
omit [Finite V] in
open Classical in
/-- Off the class it is `D`. -/
theorem erasedAssignment_of_not_class {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (F : Assignment ell V)
    (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) (D : Assignment (ell - q) ↥U)
    {N : GrVertex (ell - q) ↥U}
    (h : ¬ resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (F (vertexOver hq hQUbot hQ N)) = lam) :
    erasedAssignment hq hQUbot hQ F lamhat lam D N = D N := by
  rw [erasedAssignment, ite_eq_right h]

/-! ## The correspondence for the erased table

Composing with `embOver` is exactly restricting to the trace, so two functions on the window
member that agree on `Q` and agree after composing are equal. This turns the one-way implication
the paper's shift gives into an equivalence.
-/

omit [Finite V] in
/-- **Composing with `embOver` cancels**, given agreement on `Q`. -/
theorem eq_of_comp_embOver_eq {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) {N : GrVertex (ell - q) ↥U}
    {f g : LocalFun (vertexOver hq hQUbot hQ N : Submodule F2 V)}
    (hQeq : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U)) f
      = resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U)) g)
    (hMeq : f.comp (embOver hq hQUbot hQ N) = g.comp (embOver hq hQUbot hQ N)) :
    f = g := by
  have hdisj : (Q ⊓ liftSub U (N : Submodule F2 ↥U) : Submodule F2 V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine le_trans (le_inf inf_le_left (le_trans inf_le_right (liftSub_le U _))) ?_
    exact le_of_eq hQUbot
  refine eq_of_restrict_eq hdisj f g hQeq ?_
  ext y
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 y.2
  have hpt := congrArg (fun u : LocalFun (N : Submodule F2 ↥U) => u ⟨x, hx⟩) hMeq
  simp only [LinearMap.comp_apply] at hpt
  have hcoe : embOver hq hQUbot hQ N ⟨x, hx⟩
      = ⟨(y : V), (le_sup_right : liftSub U (N : Submodule F2 ↥U) ≤ _) y.2⟩ := by
    apply Subtype.ext
    exact hxy
  rw [hcoe] at hpt
  exact hpt

open Boolean Grassmann
omit [Finite V] in
open Classical in
/-- **The correspondence.**  On the `λ`-class, the erased table agrees with the induced global
function exactly when the original table agrees with `g`.

Both directions hold. The paper's shift gives only one, which is why the paper's argument proves
occurrence of the transported pair but not its maximality. -/
theorem erased_agrees_iff {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q)
    (F : Assignment ell V) (lamhat g : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (hg : globalRes g Q = lam)
    (D : Assignment (ell - q) ↥U) {N : GrVertex (ell - q) ↥U}
    (hclass : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (F (vertexOver hq hQUbot hQ N)) = lam) :
    erasedAssignment hq hQUbot hQ F lamhat lam D N
        = globalRes ((g - lamhat).comp U.subtype) (N : Submodule F2 ↥U)
      ↔ F (vertexOver hq hQUbot hQ N)
        = globalRes g (vertexOver hq hQUbot hQ N : Submodule F2 V) := by
  classical
  rw [erasedAssignment_of_class hq hQUbot hQ F lamhat lam D hclass]
  -- the induced target is the pullback of the shifted target
  have htarget : globalRes ((g - lamhat).comp U.subtype) (N : Submodule F2 ↥U)
      = (globalRes (g - lamhat) (vertexOver hq hQUbot hQ N : Submodule F2 V)).comp
        (embOver hq hQUbot hQ N) := rfl
  rw [htarget]
  constructor
  · intro h
    -- cancel the embedding, using that both sides vanish on `Q`
    refine (agreesWith_shift_iff F lamhat g (vertexOver hq hQUbot hQ N)).1 ?_
    refine eq_of_comp_embOver_eq hq hQUbot hQ ?_ h
    -- both restrict to `lam - lam = 0` on `Q`
    have h1 : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)) = lam - lam := by
      rw [shiftAssignment]
      rw [show resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
            (F (vertexOver hq hQUbot hQ N)
              - globalRes lamhat (vertexOver hq hQUbot hQ N : Submodule F2 V))
          = resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
              (F (vertexOver hq hQUbot hQ N))
            - resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
              (globalRes lamhat (vertexOver hq hQUbot hQ N : Submodule F2 V)) from rfl]
      rw [hclass, ← hlamhat]
      rfl
    have h2 : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (globalRes (g - lamhat) (vertexOver hq hQUbot hQ N : Submodule F2 V)) = lam - lam := by
      show globalRes g Q - globalRes lamhat Q = lam - lam
      rw [hg, hlamhat]
    rw [h1, h2]
  · intro h
    rw [(agreesWith_shift_iff F lamhat g (vertexOver hq hQUbot hQ N)).2 h]

/-! ## The union over classes

Where the `2^q` in `card_qList_le` comes from: a pair `(f, W)` of the `Q`-list has a well-defined
class `f|_Q ∈ LocalFun Q`, and there are `2^q` classes.  So a bound `B` holding *per class* gives
`2^q · B` overall — no injectivity or transport needed, just fibrewise counting.
-/

open Boolean
open Classical in
/-- The class of a pair: its restriction to `Q`, with a junk value when `Q ⊄ W`. -/
def classOfPair (Q : Submodule F2 V) (p : Pair V) : LocalFun Q :=
  if h : Q ≤ p.W then resLE h p.g else 0

open Boolean
open Classical in
/-- **The `2^q` factor.**  A per-class bound gives a `2^q`-fold bound overall. -/
theorem card_le_two_pow_mul_of_classes {q : ℕ} {Q : Submodule F2 V}
    (hQ : Module.finrank F2 Q = q) (S : Finset (Pair V)) (B : ℕ)
    (hB : ∀ lam : LocalFun Q, (S.filter fun p => classOfPair Q p = lam).card ≤ B) :
    S.card ≤ 2 ^ q * B := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := classOfPair Q) (t := (Finset.univ : Finset (LocalFun Q))) fun p _ => Finset.mem_univ _]
  calc ∑ lam ∈ (Finset.univ : Finset (LocalFun Q)),
        (S.filter fun p => classOfPair Q p = lam).card
      ≤ ∑ _lam ∈ (Finset.univ : Finset (LocalFun Q)), B := Finset.sum_le_sum fun lam _ => hB lam
    _ = Fintype.card (LocalFun Q) * B := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    _ = 2 ^ q * B := by
        rw [← Nat.card_eq_fintype_card, natCard_localFun, hQ]

/-! ## Transporting a pair

The last step maps a pair `(f, W)` of the `Q`-list to a pair on `↥U`.  The subspace is the trace
`W ⊓ U` read inside `↥U`; the function is `f` shifted by `λ̂` and pulled back along the inclusion.
-/

/-- The trace of `W`, as a subspace of `↥U`. -/
def traceSub (U W : Submodule F2 V) : Submodule F2 ↥U := Submodule.comap U.subtype (W ⊓ U)

omit [Finite V] [Module.Finite F2 V] in
theorem mem_traceSub_coe {U W : Submodule F2 V} (x : ↥(traceSub U W)) :
    ((x : ↥U) : V) ∈ W :=
  (Submodule.mem_inf.1 x.2).1

/-- The inclusion of the trace into `W`. -/
def embInto (U W : Submodule F2 V) : ↥(traceSub U W) →ₗ[F2] ↥W :=
  LinearMap.codRestrict W (U.subtype.comp (traceSub U W).subtype) fun x => mem_traceSub_coe x

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem embInto_coe (U W : Submodule F2 V) (x : ↥(traceSub U W)) :
    ((embInto U W x : ↥W) : V) = ((x : ↥U) : V) := rfl

/-- **The transported function**: `f` shifted by `λ̂`, read on the trace. -/
def erasedFun (U : Submodule F2 V) {W : Submodule F2 V} (f : LocalFun W)
    (lamhat : V →ₗ[F2] F2) : LocalFun (traceSub U W) :=
  (f - globalRes lamhat W).comp (embInto U W)

omit [Finite V] in
/-- The trace has the expected dimension. -/
theorem finrank_traceSub {q : ℕ} {Q U W : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) :
    Module.finrank F2 (traceSub U W) + q = Module.finrank F2 W := by
  rw [traceSub, finrank_comap_subtype (inf_le_right : W ⊓ U ≤ U), ← hQ]
  exact finrank_inf_complement hQU hQUbot hQW

open Boolean Grassmann
omit [Finite V] in
open Classical in
/-- **The correspondence for a pair.**  On the `λ`-class, the erased table matches the transported
function at `N` exactly when the original table matches `f` at the window member over `N`.

Both directions again — `⟸` is what carries maximality, and is what the paper's shift lacks. -/
theorem erased_agrees_pair_iff {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {f : LocalFun W} (hQW : Q ≤ W) (hf : resLE hQW f = lam)
    {N : GrVertex (ell - q) ↥U}
    (hLW : (vertexOver hq hQUbot hQ N : Submodule F2 V) ≤ W)
    (hclass : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
        (F (vertexOver hq hQUbot hQ N)) = lam) :
    erasedAssignment hq hQUbot hQ F lamhat lam D N
        = (resLE hLW (f - globalRes lamhat W)).comp (embOver hq hQUbot hQ N)
      ↔ F (vertexOver hq hQUbot hQ N) = resLE hLW f := by
  classical
  rw [erasedAssignment_of_class hq hQUbot hQ F lamhat lam D hclass]
  -- the two sides differ from the originals by the same shift
  have hshift : resLE hLW (f - globalRes lamhat W)
      = resLE hLW f - globalRes lamhat (vertexOver hq hQUbot hQ N : Submodule F2 V) := rfl
  constructor
  · intro h
    -- cancel the embedding, then cancel the shift
    have hcancel : shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)
        = resLE hLW (f - globalRes lamhat W) := by
      refine eq_of_comp_embOver_eq hq hQUbot hQ ?_ h
      have h1 : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
          (shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)) = lam - lam := by
        show resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
            (F (vertexOver hq hQUbot hQ N)) - globalRes lamhat Q = lam - lam
        rw [hclass, hlamhat]
      have h2 : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
          (resLE hLW (f - globalRes lamhat W)) = lam - lam := by
        show resLE hQW f - globalRes lamhat Q = lam - lam
        rw [hf, hlamhat]
      rw [h1]
      exact h2.symm
    rw [shiftAssignment, hshift] at hcancel
    exact sub_left_inj.1 hcancel
  · intro h
    have hcancel : shiftAssignment F lamhat (vertexOver hq hQUbot hQ N)
        = resLE hLW (f - globalRes lamhat W) := by
      rw [shiftAssignment, hshift, h]
    rw [hcancel]

/-! ## The window bijection

`vertexOver` carries the subspaces of `traceSub U W` bijectively onto the window `Zoom[Q,W]`.
This is what turns the per-member correspondence into a comparison of agreement *rates*: the two
windows have the same members, matched up.
-/

theorem vertexOver_mem_zoom {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    {N : GrVertex (ell - q) ↥U} (hN : (N : Submodule F2 ↥U) ≤ traceSub U W) :
    vertexOver hq hQUbot hQ N ∈ zoom ell Q W := by
  refine mem_zoom.2 ⟨le_sup_left, sup_le hQW ?_⟩
  have : liftSub U (N : Submodule F2 ↥U) ≤ W ⊓ U :=
    (Submodule.map_le_iff_le_comap).2 hN
  exact le_trans this inf_le_left

omit [Finite V] in
theorem vertexOver_injective {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) :
    Function.Injective (vertexOver hq hQUbot hQ (U := U)) := by
  intro N N' h
  have hc : Q ⊔ liftSub U (N : Submodule F2 ↥U) = Q ⊔ liftSub U (N' : Submodule F2 ↥U) :=
    Subtype.ext_iff.1 h
  have hM : Submodule.map U.subtype (N : Submodule F2 ↥U)
      = Submodule.map U.subtype (N' : Submodule F2 ↥U) := by
    have h1 : (Q ⊔ liftSub U (N : Submodule F2 ↥U)) ⊓ U
        = (Q ⊔ liftSub U (N' : Submodule F2 ↥U)) ⊓ U := by rw [hc]
    rwa [inf_sup_complement hQUbot (liftSub_le U _),
      inf_sup_complement hQUbot (liftSub_le U _)] at h1
  refine Subtype.ext ?_
  have h2 := congrArg (Submodule.comap U.subtype) hM
  rwa [comap_map_subtype, comap_map_subtype] at h2

/-- **Surjectivity**: every window member is `vertexOver` of its own trace. -/
theorem exists_vertexOver_eq {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q)
    {L : GrVertex ell V} (hL : L ∈ zoom ell Q W) :
    ∃ N : GrVertex (ell - q) ↥U, (N : Submodule F2 ↥U) ≤ traceSub U W ∧
      vertexOver hq hQUbot hQ N = L := by
  have hQL : Q ≤ (L : Submodule F2 V) := (mem_zoom.1 hL).1
  have hLW : (L : Submodule F2 V) ≤ W := (mem_zoom.1 hL).2
  have hdim : Module.finrank F2 (traceSub U (L : Submodule F2 V)) = ell - q := by
    have := finrank_traceSub hQU hQUbot hQ hQL
    rw [L.2] at this
    omega
  refine ⟨⟨traceSub U (L : Submodule F2 V), hdim⟩, ?_, ?_⟩
  · exact Submodule.comap_mono (le_inf (le_trans inf_le_left hLW) inf_le_right)
  · refine Subtype.ext ?_
    show Q ⊔ liftSub U (traceSub U (L : Submodule F2 V)) = (L : Submodule F2 V)
    rw [liftSub, traceSub, map_comap_subtype (inf_le_right : (L : Submodule F2 V) ⊓ U ≤ U)]
    exact sup_inf_complement hQU hQL

/-! ## Transporting occurrence

The `F`-agreeing members inject into the `F_λ`-agreeing members.  Two things make this work with
no extra hypothesis: an agreeing member is *automatically* on the `λ`-class (agreement forces
`F[L]|_Q = f|_Q = λ`), and `exists_vertexOver_eq` says every window member is `vertexOver` of its
own trace, so the comparison is a `Finset.card_le_card_of_surjOn`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **An agreeing member lies on the class of the pair.** -/
theorem class_of_agrees {ell : ℕ} {Q W : Submodule F2 V} {F : Assignment ell V}
    {f : LocalFun W} {lam : LocalFun Q} (hQW : Q ≤ W) (hf : resLE hQW f = lam)
    {L : GrVertex ell V} (hLW : (L : Submodule F2 V) ≤ W) (hQL : Q ≤ (L : Submodule F2 V))
    (h : F L = resLE hLW f) : resLE hQL (F L) = lam := by
  rw [h]
  exact hf

omit [Finite V] in
/-- The transported function, restricted to a trace, is the pullback of the shifted function. -/
theorem resLE_erasedFun_eq {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (f : LocalFun W)
    (lamhat : V →ₗ[F2] F2) {N : GrVertex (ell - q) ↥U}
    (hNT : (N : Submodule F2 ↥U) ≤ traceSub U W)
    (hLW : (vertexOver hq hQUbot hQ N : Submodule F2 V) ≤ W) :
    resLE hNT (erasedFun U f lamhat)
      = (resLE hLW (f - globalRes lamhat W)).comp (embOver hq hQUbot hQ N) := rfl

open Boolean Grassmann
open Classical in
/-- **Occurrence transports.**  The agreeing members downstairs are at least as many as
upstairs. -/
theorem card_agree_le_erased {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {f : LocalFun W} (hf : resLE hQW f = lam) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        agreesWith F ⟨W, f⟩ L = 1).card
      ≤ ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).filter
          fun N : GrVertex (ell - q) ↥U =>
            agreesWith (erasedAssignment hq hQUbot hQ F lamhat lam D)
              ⟨traceSub U W, erasedFun U f lamhat⟩ N = 1).card := by
  classical
  refine Finset.card_le_card_of_surjOn (vertexOver hq hQUbot hQ) ?_
  intro L hL
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hL
  obtain ⟨hLz, hLagr⟩ := hL
  have hLW : (L : Submodule F2 V) ≤ W := (mem_zoom.1 hLz).2
  have hQL : Q ≤ (L : Submodule F2 V) := (mem_zoom.1 hLz).1
  -- read the indicator
  have hFL : F L = resLE hLW f := by
    rw [agreesWith, dite_eq_left hLW] at hLagr
    by_contra hne
    rw [ite_eq_right hne] at hLagr
    exact zero_ne_one hLagr
  obtain ⟨N, hNT, hNL⟩ := exists_vertexOver_eq hq hQU hQUbot hQ hLz
  subst hNL
  refine ⟨N, ?_, rfl⟩
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  refine ⟨mem_zoom.2 ⟨bot_le, hNT⟩, ?_⟩
  -- the class condition holds automatically: agreement forces `F[L]|_Q = f|_Q = λ`
  have hclass : resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
      (F (vertexOver hq hQUbot hQ N)) = lam := class_of_agrees hQW hf hLW hQL hFL
  have hagr : erasedAssignment hq hQUbot hQ F lamhat lam D N
      = resLE hNT (erasedFun U f lamhat) := by
    rw [resLE_erasedFun_eq hq hQUbot hQ f lamhat hNT hLW]
    exact (erased_agrees_pair_iff hq hQUbot hQ F lamhat lam hlamhat D hQW hf hLW hclass).2 hFL
  rw [agreesWith, dite_eq_left hNT, ite_eq_left hagr]

/-! ## Transporting maximality

The reverse inequality, with its error term.  An `F_λ`-agreeing member is either on the
`λ`-class — and then it comes from an `F`-agreeing member — or off it, where the erased table is
`D` and the agreement is charged to the good draw.

The target is taken **global** on `↥U`: every local function extends
(`LinearMap.exists_extend`), and agreement with a local function on `N ≤ W''` is agreement with
its extension, so ranging the union bound over global functions covers every pair.
-/

open Boolean Grassmann
open Classical in
/-- **Maximality transports.**  The `F_λ`-agreeing members are at most the `F`-agreeing ones plus
the members where the *supplied* table `D` happens to agree. -/
theorem card_erased_agree_le {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {f : LocalFun W} (hf : resLE hQW f = lam) (g : ↥U →ₗ[F2] F2)
    (hg : globalRes g (traceSub U W) = erasedFun U f lamhat) :
    ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).filter
        fun N : GrVertex (ell - q) ↥U =>
          agreesWith (erasedAssignment hq hQUbot hQ F lamhat lam D)
            ⟨traceSub U W, erasedFun U f lamhat⟩ N = 1).card
      ≤ ((zoom ell Q W).filter fun L : GrVertex ell V => agreesWith F ⟨W, f⟩ L = 1).card
        + ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).filter
            fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card := by
  classical
  set A := (zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).filter
      fun N : GrVertex (ell - q) ↥U =>
        agreesWith (erasedAssignment hq hQUbot hQ F lamhat lam D)
          ⟨traceSub U W, erasedFun U f lamhat⟩ N = 1 with hA
  set onCl : GrVertex (ell - q) ↥U → Prop := fun N =>
    resLE (le_sup_left : Q ≤ Q ⊔ liftSub U (N : Submodule F2 ↥U))
      (F (vertexOver hq hQUbot hQ N)) = lam with honCl
  -- read the erased indicator
  have hread : ∀ N ∈ A, (N : Submodule F2 ↥U) ≤ traceSub U W ∧
      erasedAssignment hq hQUbot hQ F lamhat lam D N
        = globalRes g (N : Submodule F2 ↥U) := by
    intro N hN
    obtain ⟨hNz, hNagr⟩ := Finset.mem_filter.1 hN
    have hNT : (N : Submodule F2 ↥U) ≤ traceSub U W := (mem_zoom.1 hNz).2
    refine ⟨hNT, ?_⟩
    rw [agreesWith, dite_eq_left hNT] at hNagr
    by_cases hc : erasedAssignment hq hQUbot hQ F lamhat lam D N
        = resLE hNT (⟨traceSub U W, erasedFun U f lamhat⟩ : Pair ↥U).g
    · rw [hc, ← hg]
      rfl
    · rw [ite_eq_right hc] at hNagr
      exact absurd hNagr zero_ne_one
  -- on the class, an agreeing member comes from an `F`-agreeing one
  have hon : (A.filter onCl).card
      ≤ ((zoom ell Q W).filter fun L : GrVertex ell V => agreesWith F ⟨W, f⟩ L = 1).card := by
    refine Finset.card_le_card_of_injOn (vertexOver hq hQUbot hQ) ?_ ?_
    · intro N hN
      obtain ⟨hNA, hNcl⟩ := Finset.mem_filter.1 hN
      obtain ⟨hNT, hNeq⟩ := hread N hNA
      have hmem := vertexOver_mem_zoom hq hQUbot hQ hQW hNT
      have hLW : (vertexOver hq hQUbot hQ N : Submodule F2 V) ≤ W := (mem_zoom.1 hmem).2
      refine Finset.mem_filter.2 ⟨hmem, ?_⟩
      have hFL : F (vertexOver hq hQUbot hQ N) = resLE hLW f := by
        refine (erased_agrees_pair_iff hq hQUbot hQ F lamhat lam hlamhat D hQW hf hLW hNcl).1 ?_
        rw [hNeq, ← resLE_erasedFun_eq hq hQUbot hQ f lamhat hNT hLW, ← hg]
        rfl
      rw [agreesWith, dite_eq_left hLW, ite_eq_left hFL]
    · exact Set.injOn_of_injective (vertexOver_injective hq hQUbot hQ)
  -- off the class, the erased table is `D`
  have hoff : (A.filter fun N => ¬ onCl N).card
      ≤ ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).filter
          fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card := by
    refine Finset.card_le_card ?_
    intro N hN
    obtain ⟨hNA, hNcl⟩ := Finset.mem_filter.1 hN
    obtain ⟨hNT, hNeq⟩ := hread N hNA
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hNA).1, ?_⟩
    rw [← erasedAssignment_of_not_class hq hQUbot hQ F lamhat lam D hNcl]
    exact hNeq
  have hsplit : A.card ≤ (A.filter onCl).card + (A.filter fun N => ¬ onCl N).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro N hN
    by_cases hc : onCl N
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hN, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hN, hc⟩)
  exact le_trans hsplit (Nat.add_le_add hon hoff)

/-! ## The two windows have the same size

Which is what turns the two card comparisons into a comparison of *rates*.  Both windows are
`grCard (dim W - q) (ℓ - q)`: upstairs by `card_zoom_eq_grCard` at `Q`, downstairs at `⊥` inside
`↥U`, and `finrank_traceSub` identifies the two dimensions.
-/

theorem card_zoom_eq_card_zoom_trace {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) :
    (zoom ell Q W).card
      = (zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).card := by
  rw [card_zoom_eq_grCard hQW hQ hq,
    card_zoom_eq_grCard (bot_le : (⊥ : Submodule F2 ↥U) ≤ traceSub U W)
      (finrank_bot F2 ↥U) (Nat.zero_le _)]
  have hdim := finrank_traceSub hQU hQUbot hQ hQW
  have h1 : Module.finrank F2 (traceSub U W) - 0 = Module.finrank F2 W - q := by omega
  have h2 : ell - q - 0 = ell - q := by omega
  rw [h1, h2]

/-! ## Summing the indicator

`agreesWith` is a `{0,1}`-indicator, so its sum over a window is the number of agreeing members —
which connects the two card comparisons above to `agrWith`.
-/

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
theorem agreesWith_eq_zero_or_one' {ell : ℕ} (F : Assignment ell V) (p : Pair V)
    (L : GrVertex ell V) : agreesWith F p L = 0 ∨ agreesWith F p L = 1 := by
  classical
  rw [agreesWith]
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

open Grassmann
omit [Module.Finite F2 V] [Finite V] in
open Classical in
theorem sum_agreesWith_eq_card' {ell : ℕ} (F : Assignment ell V) (p : Pair V)
    (s : Finset (GrVertex ell V)) :
    ∑ L ∈ s, agreesWith F p L = ((s.filter fun L => agreesWith F p L = 1).card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s fun L => agreesWith F p L = 1]
  have hone : ∑ L ∈ s.filter fun L => agreesWith F p L = 1, agreesWith F p L
      = ((s.filter fun L => agreesWith F p L = 1).card : ℝ) := by
    rw [Finset.sum_congr rfl fun L hL => (Finset.mem_filter.1 hL).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hzero : ∑ L ∈ s.filter fun L => ¬ agreesWith F p L = 1, agreesWith F p L = 0 := by
    refine Finset.sum_eq_zero fun L hL => ?_
    rcases agreesWith_eq_zero_or_one' F p L with h | h
    · exact h
    · exact absurd h (Finset.mem_filter.1 hL).2
  rw [hone, hzero, add_zero]

/-! ## The rate comparison

Both card comparisons divided by the common window size.
-/

open Boolean Grassmann
open Classical in
/-- **Occurrence, as a rate.** -/
theorem agrWith_le_agr_erased {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {f : LocalFun W} (hf : resLE hQW f = lam) :
    agrWith F Q ⟨W, f⟩
      ≤ Probability.avgOn (zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W))
          (agreesWith (erasedAssignment hq hQUbot hQ F lamhat lam D)
            ⟨traceSub U W, erasedFun U f lamhat⟩) := by
  classical
  have hcard := card_zoom_eq_card_zoom_trace hq hQU hQUbot hQ hQW
  have hle := card_agree_le_erased hq hQU hQUbot hQ hQW F lamhat lam hlamhat D hf
  rw [agrWith, Probability.avgOn, Probability.avgOn, sum_agreesWith_eq_card', sum_agreesWith_eq_card']
  by_cases hz : (zoom ell Q W).card = 0
  · rw [dite_eq_left hz, dite_eq_left (hcard ▸ hz)]
  · have hz' : ¬ (zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).card = 0 := hcard ▸ hz
    rw [dite_eq_right hz, dite_eq_right hz']
    have hpos : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by
      have : 0 < (zoom ell Q W).card := Nat.pos_of_ne_zero hz
      exact_mod_cast this
    have hpos' : (0 : ℝ) < ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).card : ℝ) := by
      rw [← hcard]; exact hpos
    rw [div_le_div_iff₀ hpos hpos']
    have hcastle := (Nat.cast_le (α := ℝ)).2 hle
    have hcardR : ((zoom ell Q W).card : ℝ)
        = ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U W)).card : ℝ) := by
      exact_mod_cast hcard
    rw [hcardR]
    nlinarith [hcastle, hpos']

/-! ## Codimension is unchanged

The trace of `W` inside `↥U` has the **same codimension** as `W` has in `V`: both ambient and
subspace drop by `q`.

So the threshold vector needs no shifting: `card_mList_le` at the ambient `↥U` can be run with the
same `τ`, and the index `i = codim W` at which a pair of the `Q`-list occurs is the index at which
its transport occurs.
-/

omit [Finite V] in
theorem submoduleCodim_traceSub {q : ℕ} {Q U W : Submodule F2 V} (hQU : Q ⊔ U = ⊤)
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) :
    submoduleCodim (traceSub U W) = submoduleCodim W := by
  have hUdim := finrank_complement hQU hQUbot
  have htdim := finrank_traceSub hQU hQUbot hQ hQW
  have hWle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  rw [submoduleCodim, submoduleCodim]
  omega

/-- **Occurrence transports, at the same threshold index.**  No shift of `τ` is needed, because
`submoduleCodim_traceSub` says the codimension is unchanged. -/
theorem occurs_erased_of_occursQ {ell q : ℕ} (hq : q ≤ ell) {Q U W : Submodule F2 V}
    (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {f : LocalFun W} (hf : resLE hQW f = lam) (τ : ℕ → ℝ)
    (hocc : OccursQ F τ Q ⟨W, f⟩) :
    Occurs (erasedAssignment hq hQUbot hQ F lamhat lam D) τ
      ⟨traceSub U W, erasedFun U f lamhat⟩ := by
  have hrate := agrWith_le_agr_erased hq hQU hQUbot hQ hQW F lamhat lam hlamhat D hf
  rw [OccursQ] at hocc
  show τ (submoduleCodim (traceSub U W)) ≤ _
  rw [submoduleCodim_traceSub hQU hQUbot hQ hQW]
  exact le_trans hocc hrate

/-! ## Pulling a strict extension back

Maximality transports by contraposition: a strict extension of the transported pair pulls back to
a strict extension of the original.  The subspace half is here — strictness survives because
`liftSub` is injective and `Q ⊔ ·` is injective on subspaces of `U`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- `liftSub` is strictly monotone. -/
theorem liftSub_strictMono {U : Submodule F2 V} {A B : Submodule F2 ↥U} (h : A < B) :
    liftSub U A < liftSub U B := by
  refine lt_of_le_of_ne (Submodule.map_mono (le_of_lt h)) fun heq => ?_
  have heq' : Submodule.map U.subtype A = Submodule.map U.subtype B := heq
  have hc := congrArg (Submodule.comap U.subtype) heq'
  rw [comap_map_subtype, comap_map_subtype] at hc
  exact absurd hc (ne_of_lt h)

omit [Finite V] [Module.Finite F2 V] in
/-- `Q ⊔ ·` is injective on subspaces of `U`. -/
theorem sup_liftSub_injective {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {A B : Submodule F2 V} (hA : A ≤ U) (hB : B ≤ U) (h : Q ⊔ A = Q ⊔ B) : A = B := by
  have h1 : (Q ⊔ A) ⊓ U = (Q ⊔ B) ⊓ U := by rw [h]
  rwa [inf_sup_complement hQUbot hA, inf_sup_complement hQUbot hB] at h1

omit [Finite V] [Module.Finite F2 V] in
/-- **A strict extension downstairs pulls back to a strict extension upstairs.** -/
theorem lt_sup_liftSub {Q U W : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQW : Q ≤ W) {W'' : Submodule F2 ↥U} (h : traceSub U W < W'') :
    W < Q ⊔ liftSub U W'' := by
  have hWeq : Q ⊔ liftSub U (traceSub U W) = W := by
    rw [liftSub, traceSub, map_comap_subtype (inf_le_right : W ⊓ U ≤ U)]
    exact sup_inf_complement hQU hQW
  have hstrict : liftSub U (traceSub U W) < liftSub U W'' := liftSub_strictMono h
  refine lt_of_le_of_ne ?_ ?_
  · rw [← hWeq]
    exact sup_le_sup_left (le_of_lt hstrict) Q
  · intro heq
    rw [← hWeq] at heq
    exact absurd (sup_liftSub_injective hQUbot (liftSub_le U _) (liftSub_le U _) heq)
      (ne_of_lt hstrict)

/-! ## Pulling the function back

The other half.  A function on `W''` becomes one on `Q ⊔ liftSub U W''` by transporting it across
the isomorphism `liftSub U W'' ≅ W''`, adding `λ̂` back (undoing the shift), and extending by `λ`
across `Q`.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem inf_liftSub_eq_bot {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) (N : Submodule F2 ↥U) :
    Q ⊓ liftSub U N = ⊥ :=
  le_antisymm
    (le_trans (le_inf inf_le_left (le_trans inf_le_right (liftSub_le U N))) (le_of_eq hQUbot))
    bot_le

/-- The isomorphism `liftSub U N ≅ N`. -/
def liftEquiv (U : Submodule F2 V) (N : Submodule F2 ↥U) : ↥(liftSub U N) ≃ₗ[F2] ↥N :=
  (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) N).symm

/-- **The pulled-back function**: `f''` transported up, with the shift undone. -/
def pullFun (U : Submodule F2 V) {W'' : Submodule F2 ↥U} (f'' : LocalFun W'')
    (lamhat : V →ₗ[F2] F2) : LocalFun (liftSub U W'') :=
  f''.comp (liftEquiv U W'' : ↥(liftSub U W'') →ₗ[F2] ↥W'')
    + globalRes lamhat (liftSub U W'')

/-- **The pulled-back pair.** -/
def pullPair {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) {W'' : Submodule F2 ↥U}
    (f'' : LocalFun W'') (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) : Pair V :=
  ⟨Q ⊔ liftSub U W'',
    extend (inf_liftSub_eq_bot hQUbot W'') lam (pullFun U f'' lamhat)⟩

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem pullPair_W {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {W'' : Submodule F2 ↥U} (f'' : LocalFun W'') (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) :
    (pullPair hQUbot f'' lamhat lam).W = Q ⊔ liftSub U W'' := rfl

omit [Finite V] [Module.Finite F2 V] in
/-- The pulled-back pair restricts to `λ` on `Q` — so it lies in the same class. -/
theorem pullPair_restrict_Q {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {W'' : Submodule F2 ↥U} (f'' : LocalFun W'') (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) :
    resLE (le_sup_left : Q ≤ Q ⊔ liftSub U W'') (pullPair hQUbot f'' lamhat lam).g = lam :=
  extend_restrict_left (inf_liftSub_eq_bot hQUbot W'') lam (pullFun U f'' lamhat)

omit [Finite V] [Module.Finite F2 V] in
/-- And to the transported function on the lift. -/
theorem pullPair_restrict_lift {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {W'' : Submodule F2 ↥U} (f'' : LocalFun W'') (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) :
    resLE (le_sup_right : liftSub U W'' ≤ Q ⊔ liftSub U W'')
        (pullPair hQUbot f'' lamhat lam).g
      = pullFun U f'' lamhat :=
  extend_restrict_right (inf_liftSub_eq_bot hQUbot W'') lam (pullFun U f'' lamhat)

/-! ## The pullback is a section of the transport

`traceSub` undoes `Q ⊔ liftSub U ·`.  This is what lets the reverse card comparison
(`card_erased_agree_le`), which is stated for a pair upstairs and its transport, be applied to a
pair *downstairs* and its pullback.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem traceSub_sup_liftSub {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    (W'' : Submodule F2 ↥U) : traceSub U (Q ⊔ liftSub U W'') = W'' := by
  rw [traceSub, inf_sup_complement hQUbot (liftSub_le U W'')]
  exact comap_map_subtype U W''

omit [Finite V] [Module.Finite F2 V] in
/-- The lift of a point of `W''` is inverted by `liftEquiv`. -/
theorem liftEquiv_lift {U : Submodule F2 V} {W'' : Submodule F2 ↥U} (x : ↥W'') :
    liftEquiv U W'' ⟨((x : ↥U) : V), Submodule.mem_map_of_mem x.2⟩ = x := by
  have hfwd : (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) W'') x
      = ⟨((x : ↥U) : V), Submodule.mem_map_of_mem x.2⟩ := rfl
  rw [liftEquiv]
  have hinv : (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) W'').symm
      ((Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) W'') x) = x :=
    LinearEquiv.symm_apply_apply _ _
  rw [hfwd] at hinv
  exact hinv

omit [Finite V] [Module.Finite F2 V] in
/-- **The pullback is a section on functions too.**  `erasedFun` of the pulled-back pair is the
original `f''`, modulo the cast along `traceSub_sup_liftSub`. -/
theorem resLE_erasedFun_pullPair {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {W'' : Submodule F2 ↥U} (f'' : LocalFun W'') (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q) :
    resLE (le_of_eq (traceSub_sup_liftSub hQUbot W'').symm)
        (erasedFun U (pullPair hQUbot f'' lamhat lam).g lamhat) = f'' := by
  ext x
  have hv : ((x : ↥U) : V) ∈ liftSub U W'' := Submodule.mem_map_of_mem x.2
  have hgpt : (pullPair hQUbot f'' lamhat lam).g
        ⟨((x : ↥U) : V), (le_sup_right : liftSub U W'' ≤ Q ⊔ liftSub U W'') hv⟩
      = pullFun U f'' lamhat ⟨((x : ↥U) : V), hv⟩ :=
    congrArg (fun u : LocalFun (liftSub U W'') => u ⟨((x : ↥U) : V), hv⟩)
      (pullPair_restrict_lift hQUbot f'' lamhat lam)
  calc resLE (le_of_eq (traceSub_sup_liftSub hQUbot W'').symm)
        (erasedFun U (pullPair hQUbot f'' lamhat lam).g lamhat) x
      = (pullPair hQUbot f'' lamhat lam).g
          ⟨((x : ↥U) : V), (le_sup_right : liftSub U W'' ≤ Q ⊔ liftSub U W'') hv⟩
        - lamhat ((x : ↥U) : V) := rfl
    _ = pullFun U f'' lamhat ⟨((x : ↥U) : V), hv⟩ - lamhat ((x : ↥U) : V) := by rw [hgpt]
    _ = f'' (liftEquiv U W'' ⟨((x : ↥U) : V), hv⟩) + lamhat ((x : ↥U) : V)
        - lamhat ((x : ↥U) : V) := rfl
    _ = f'' x := by rw [liftEquiv_lift x]; ring

/-! ## The other section identity

Going the other way: pulling back the *transport* of a pair recovers it.  This is what shows the
pulled-back function restricts to `f` on `W`, which is the second half of `StrictlyExtends`.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem liftSub_traceSub {U W : Submodule F2 V} : liftSub U (traceSub U W) = W ⊓ U :=
  map_comap_subtype (inf_le_right : W ⊓ U ≤ U)

omit [Finite V] [Module.Finite F2 V] in
/-- `liftEquiv` does not move the underlying vector. -/
theorem coe_liftEquiv {U : Submodule F2 V} {N : Submodule F2 ↥U} (y : ↥(liftSub U N)) :
    ((liftEquiv U N y : ↥U) : V) = (y : V) :=
  congrArg Subtype.val
    ((Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) N).apply_symm_apply y)

omit [Finite V] [Module.Finite F2 V] in
/-- **Pulling back the transport recovers the function.** -/
theorem pullFun_erasedFun {U W : Submodule F2 V} (f : LocalFun W) (lamhat : V →ₗ[F2] F2) :
    pullFun U (erasedFun U f lamhat) lamhat
      = resLE (le_trans (le_of_eq liftSub_traceSub) inf_le_left) f := by
  ext y
  have hcoe : ((liftEquiv U (traceSub U W) y : ↥U) : V) = (y : V) := coe_liftEquiv y
  have hy : (y : V) ∈ W := (le_trans (le_of_eq liftSub_traceSub) inf_le_left) y.2
  calc pullFun U (erasedFun U f lamhat) lamhat y
      = f ⟨((liftEquiv U (traceSub U W) y : ↥U) : V), mem_traceSub_coe _⟩
        - lamhat ((liftEquiv U (traceSub U W) y : ↥U) : V) + lamhat (y : V) := rfl
    _ = f ⟨(y : V), hy⟩ - lamhat (y : V) + lamhat (y : V) := by
        have hsub : (⟨((liftEquiv U (traceSub U W) y : ↥U) : V), mem_traceSub_coe _⟩ : ↥W)
            = ⟨(y : V), hy⟩ := Subtype.ext hcoe
        rw [hsub, hcoe]
    _ = f ⟨(y : V), hy⟩ := by ring
    _ = resLE (le_trans (le_of_eq liftSub_traceSub) inf_le_left) f y := rfl

omit [Finite V] [Module.Finite F2 V] in
/-- **Pulling back commutes with restriction.**  Both sides evaluate `g` at the point of `B` over
`y`, and `coe_liftEquiv` says that point does not depend on which of `A`, `B` we go through. -/
theorem pullFun_resLE {U : Submodule F2 V} {A B : Submodule F2 ↥U} (hAB : A ≤ B)
    (g : LocalFun B) (lamhat : V →ₗ[F2] F2) :
    resLE (Submodule.map_mono hAB : liftSub U A ≤ liftSub U B) (pullFun U g lamhat)
      = pullFun U (resLE hAB g) lamhat := by
  ext y
  have hmem : ((y : V)) ∈ liftSub U B := (Submodule.map_mono hAB : liftSub U A ≤ liftSub U B) y.2
  have hpt : liftEquiv U B ⟨(y : V), hmem⟩
      = ⟨((liftEquiv U A y : ↥U)), hAB (liftEquiv U A y).2⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_liftEquiv]
    exact (coe_liftEquiv y).symm
  calc resLE (Submodule.map_mono hAB : liftSub U A ≤ liftSub U B) (pullFun U g lamhat) y
      = g (liftEquiv U B ⟨(y : V), hmem⟩) + lamhat (y : V) := rfl
    _ = g ⟨((liftEquiv U A y : ↥U)), hAB (liftEquiv U A y).2⟩ + lamhat (y : V) := by rw [hpt]
    _ = pullFun U (resLE hAB g) lamhat y := rfl

/-! ## The pulled-back function restricts to `f`

Two agreements, which together pin it: on `Q` (both sides are `λ`) and on the trace `W ⊓ U`, where
the chain `pullPair_restrict_lift → pullFun_resLE → pullFun_erasedFun` collapses everything.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **On `Q`.** -/
theorem resLE_pullPair_Q {Q U W : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥) (hQW : Q ≤ W)
    {f : LocalFun W} {lam : LocalFun Q} (hf : resLE hQW f = lam) (lamhat : V →ₗ[F2] F2)
    {W'' : Submodule F2 ↥U} (f'' : LocalFun W'') (h : W ≤ Q ⊔ liftSub U W'') :
    resLE hQW (resLE h (pullPair hQUbot f'' lamhat lam).g) = resLE hQW f := by
  rw [hf]
  exact pullPair_restrict_Q hQUbot f'' lamhat lam

omit [Finite V] [Module.Finite F2 V] in
/-- **On the trace.** -/
theorem resLE_pullPair_lift {Q U W : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {f : LocalFun W} (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    {W'' : Submodule F2 ↥U} {f'' : LocalFun W''} (hTW'' : traceSub U W ≤ W'')
    (hext : resLE hTW'' f'' = erasedFun U f lamhat) :
    resLE (le_trans (Submodule.map_mono hTW'' : liftSub U (traceSub U W) ≤ liftSub U W'')
        (le_sup_right : liftSub U W'' ≤ Q ⊔ liftSub U W''))
        (pullPair hQUbot f'' lamhat lam).g
      = resLE (le_trans (le_of_eq liftSub_traceSub) inf_le_left) f := by
  have hstep : resLE (le_trans (Submodule.map_mono hTW'' :
        liftSub U (traceSub U W) ≤ liftSub U W'')
      (le_sup_right : liftSub U W'' ≤ Q ⊔ liftSub U W''))
      (pullPair hQUbot f'' lamhat lam).g
      = resLE (Submodule.map_mono hTW'' : liftSub U (traceSub U W) ≤ liftSub U W'')
        (pullFun U f'' lamhat) := by
    rw [← pullPair_restrict_lift hQUbot f'' lamhat lam]
    rfl
  rw [hstep, pullFun_resLE hTW'' f'' lamhat, hext, pullFun_erasedFun]

/-! ## The maximality contradiction

The cast is handled once, at the proof level rather than the term level: `resLE_congr_subspace`
transports an agreement across an *equality of subspaces* by evaluating both sides pointwise,
which never rewrites a submodule underneath a `LocalFun`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- Transporting an agreement across an equality of subspaces. -/
theorem resLE_congr_subspace {A B L : Submodule F2 V} (hAB : A = B) (hAL : A ≤ L) (hBL : B ≤ L)
    {u v : LocalFun L} (h : resLE hAL u = resLE hAL v) : resLE hBL u = resLE hBL v := by
  ext x
  have hx : (x : V) ∈ A := hAB ▸ x.2
  exact congrArg (fun w : LocalFun A => w ⟨(x : V), hx⟩) h

omit [Finite V] [Module.Finite F2 V] in
/-- **A strict extension of the transport pulls back to a strict extension.**  This is what
maximality of the original pair forbids. -/
theorem strictlyExtends_pullPair {Q U W : Submodule F2 V} (hQU : Q ⊔ U = ⊤) (hQUbot : Q ⊓ U = ⊥)
    (hQW : Q ≤ W) {f : LocalFun W} {lam : LocalFun Q} (hf : resLE hQW f = lam)
    (lamhat : V →ₗ[F2] F2) {W'' : Submodule F2 ↥U} {f'' : LocalFun W''}
    (hlt : traceSub U W < W'')
    (hext : resLE (le_of_lt hlt) f'' = erasedFun U f lamhat) :
    StrictlyExtends ⟨W, f⟩ (pullPair hQUbot f'' lamhat lam) := by
  have hltW := lt_sup_liftSub hQU hQUbot hQW hlt
  refine ⟨hltW, le_of_lt hltW, ?_⟩
  refine (localFun_eq_iff_trace hQU hQUbot hQW _ _ ?_).2 ?_
  · exact resLE_pullPair_Q hQUbot hQW hf lamhat f'' (le_of_lt hltW)
  · exact resLE_congr_subspace liftSub_traceSub _ _
      (resLE_pullPair_lift hQUbot lamhat lam (le_of_lt hlt) hext)

/-! ## Comparing pairs across an equality of subspaces

The reverse comparison (`card_erased_agree_le`) is stated for the *transport* of a pair; applying
it to a pullback means recognising `⟨traceSub U (Q ⊔ liftSub U W''), erasedFun …⟩` as `⟨W'', f''⟩`.
Those are equal only modulo a cast, and `Pair` is a structure, so the equality is a `Sigma` one.

Rather than proving the pairs equal, it is enough that their **agreement indicators** agree —
which is a statement about `ℝ`-values and needs no transport.
-/

open Boolean Grassmann
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- **The agreement indicator only sees the pair up to a cast.** -/
theorem agreesWith_congr {ell : ℕ} (F : Assignment ell V) {W₁ W₂ : Submodule F2 V}
    (h : W₁ = W₂) {g₁ : LocalFun W₁} {g₂ : LocalFun W₂}
    (hg : resLE (le_of_eq h.symm) g₁ = g₂) (L : GrVertex ell V) :
    agreesWith F ⟨W₁, g₁⟩ L = agreesWith F ⟨W₂, g₂⟩ L := by
  classical
  by_cases hL : (L : Submodule F2 V) ≤ W₁
  · have hL2 : (L : Submodule F2 V) ≤ W₂ := h ▸ hL
    have heq : resLE hL g₁ = resLE hL2 g₂ := by rw [← hg]; rfl
    rw [agreesWith, agreesWith, dite_eq_left hL, dite_eq_left hL2, heq]
  · have hL2 : ¬ (L : Submodule F2 V) ≤ W₂ := fun hc => hL (h ▸ hc)
    rw [agreesWith, agreesWith, dite_eq_right hL, dite_eq_right hL2]

omit [Finite V] [Module.Finite F2 V] in
/-- **Transporting the target across the section.**  A global `g` inducing `f''` on `W''` induces
the erased function of the pullback on its trace.  Both sides restrict to `f''` along
`traceSub_sup_liftSub`, and restriction along an equality is injective. -/
theorem globalRes_traceSub_pullPair {Q U : Submodule F2 V} (hQUbot : Q ⊓ U = ⊥)
    {W'' : Submodule F2 ↥U} {f'' : LocalFun W''} (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (g : ↥U →ₗ[F2] F2) (hg : globalRes g W'' = f'') :
    globalRes g (traceSub U (Q ⊔ liftSub U W''))
      = erasedFun U (pullPair hQUbot f'' lamhat lam).g lamhat := by
  have h1 : resLE (le_of_eq (traceSub_sup_liftSub hQUbot W'').symm)
      (globalRes g (traceSub U (Q ⊔ liftSub U W''))) = f'' := hg
  have h2 : resLE (le_of_eq (traceSub_sup_liftSub hQUbot W'').symm)
      (erasedFun U (pullPair hQUbot f'' lamhat lam).g lamhat) = f'' :=
    resLE_erasedFun_pullPair hQUbot f'' lamhat lam
  exact localFun_eq_of_resLE_eq (traceSub_sup_liftSub hQUbot W'')
    (le_of_eq (traceSub_sup_liftSub hQUbot W'').symm) (h1.trans h2.symm)

open Boolean Grassmann
open Classical in
/-- **The reverse comparison, for a pullback.**  `card_erased_agree_le` applied at the pullback,
with the trace recognised as `W''` — the Finsets by a non-dependent `congrArg`, the predicates by
`agreesWith_congr`. -/
theorem card_erased_agree_le_pull {ell q : ℕ} (hq : q ≤ ell) {Q U : Submodule F2 V}
    (hQUbot : Q ⊓ U = ⊥) (hQ : Module.finrank F2 Q = q)
    (F : Assignment ell V) (lamhat : V →ₗ[F2] F2) (lam : LocalFun Q)
    (hlamhat : globalRes lamhat Q = lam) (D : Assignment (ell - q) ↥U)
    {W'' : Submodule F2 ↥U} {f'' : LocalFun W''} (g : ↥U →ₗ[F2] F2)
    (hg : globalRes g W'' = f'') :
    ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
        fun N : GrVertex (ell - q) ↥U =>
          agreesWith (erasedAssignment hq hQUbot hQ F lamhat lam D) ⟨W'', f''⟩ N = 1).card
      ≤ ((zoom ell Q (Q ⊔ liftSub U W'')).filter fun L : GrVertex ell V =>
            agreesWith F ⟨Q ⊔ liftSub U W'', (pullPair hQUbot f'' lamhat lam).g⟩ L = 1).card
        + ((zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
            fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card := by
  classical
  set Fl := erasedAssignment hq hQUbot hQ F lamhat lam D with hFl
  have htr := traceSub_sup_liftSub hQUbot W''
  have hbase := card_erased_agree_le hq hQUbot hQ (le_sup_left : Q ≤ Q ⊔ liftSub U W'')
    F lamhat lam hlamhat D (pullPair_restrict_Q hQUbot f'' lamhat lam) g
    (globalRes_traceSub_pullPair hQUbot lamhat lam g hg)
  have hzoom : zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U (Q ⊔ liftSub U W''))
      = zoom (ell - q) (⊥ : Submodule F2 ↥U) W'' :=
    congrArg (fun S => zoom (ell - q) (⊥ : Submodule F2 ↥U) S) htr
  -- the agreeing sets match
  have hagr : ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U (Q ⊔ liftSub U W''))).filter
        fun N : GrVertex (ell - q) ↥U =>
          agreesWith Fl ⟨traceSub U (Q ⊔ liftSub U W''),
            erasedFun U (pullPair hQUbot f'' lamhat lam).g lamhat⟩ N = 1)
      = (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
          fun N : GrVertex (ell - q) ↥U => agreesWith Fl ⟨W'', f''⟩ N = 1 := by
    rw [hzoom]
    refine Finset.filter_congr fun N _ => ?_
    rw [agreesWith_congr Fl htr (resLE_erasedFun_pullPair hQUbot f'' lamhat lam) N]
  -- the discarded set matches
  have hbad : ((zoom (ell - q) (⊥ : Submodule F2 ↥U) (traceSub U (Q ⊔ liftSub U W''))).filter
        fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U))
      = (zoom (ell - q) (⊥ : Submodule F2 ↥U) W'').filter
          fun N : GrVertex (ell - q) ↥U => D N = globalRes g (N : Submodule F2 ↥U) := by
    rw [hzoom]
  rw [hagr, hbad] at hbase
  exact hbase

end UniqueGames.DKKMS
