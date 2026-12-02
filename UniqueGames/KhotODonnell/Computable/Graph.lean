import UniqueGames.KhotODonnell.Computable.Enum
import UniqueGames.KhotODonnell.Computable.Leaves
import UniqueGames.KhotODonnell.Computable.Field
import UniqueGames.KhotODonnell.Computable.RationalWeights
import UniqueGames.KhotODonnell.Construction.Graph

/-!
# `koGraphComputable`: a computable Khot–O'Donnell graph

This file assembles the computable ingredients of `UniqueGames.KhotODonnell.Computable` into a
computable `UniqueGames.DKKMS.BundledGraph`, `koGraphComputable`, and proves for it the three
theorems that `UniqueGames.KhotODonnell.Construction.Graph` proves about `koGraph`
(`koGraph_yes`, `koGraph_no`, `koGraph_size_explicit`): `koGraphComputable_yes`,
`koGraphComputable_no` and `koGraphComputable_size`. Every noncomputable choice in `koGraph`
(`Classical.choice`, `Fintype.equivFin`, `Equiv.ofBijective`, classical decidability, ceilings of
real numbers) is replaced by an explicit construction.

## Decidability instances

`Slice.YoungBasis.Basic` declares `attribute [instance] Classical.propDecidable` globally, which
would take priority over the computable `Decidable` instances this file needs.
`UniqueGames.KhotODonnell.Computable.Enum` and
`UniqueGames.KhotODonnell.Computable.RationalWeights` lower its priority with
`attribute [-instance] Classical.propDecidable` / `attribute [instance 10] Classical.propDecidable`.
Neither is `local`, and the change is not repeated here. That it takes effect in this file is
checked by the file itself: the definitions below compile without the `noncomputable` keyword and
the `#guard`s at the end run, which would fail if instance resolution for
`DecidableEq (dupOuter G m).V` and for the `acc` tables picked `Classical.propDecidable`.
-/

namespace UniqueGames.KhotODonnell
open Boolean

open scoped BigOperators
open ConstantRegime ComputableEnum ComputableLeaves ComputableField ComputableBlowup

/-! ## 1. The outer game, computably

`outerOfAux` builds its `edgePerm` field with mathlib's `Equiv.ofBijective`, which
goes through `Function.surjInv` and is *noncomputable*.  `ComputableEnum.equivOfBij` is the same
equivalence built by taking the least preimage.  Two `Equiv`s with the same forward map are equal
(`Equiv.ext`), so the two outer games are literally the same term-level object and every lemma
proved about `outerOfAux` transfers by `rw`. -/

section Outer

variable {nA nB sA sB : ℕ} {Ed : Type}

/-- `outerOfAux`, computably.  Identical to `UniqueGames.KhotODonnell.outerOfAux` except that the
label bijection is turned into an `Equiv` by `ComputableEnum.equivOfBij` instead of the
noncomputable `Equiv.ofBijective`. -/
def outerOfAuxC (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ} (aux : OuterAux edges left mult acc D) :
    UniqueGames.LongCodeOuter.{0, 0} sA D where
  U := Σ e : ↥edges, Fin (mult (e : Ed))
  V := Fin nB
  uFintype := inferInstance
  vFintype := inferInstance
  edgeVertex u k := right (aux.enum u k)
  edgePerm u k :=
    (equivOfBij (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm

/-- The two ways of turning a bijection into an `Equiv` agree. -/
lemma equivOfBij_eq_ofBijective (f : Fin sA → Fin sB) (hf : Function.Bijective f) :
    equivOfBij f hf = Equiv.ofBijective f hf :=
  Equiv.ext fun _ => rfl

/-- The computable outer game equals `outerOfAux`, as built in
`UniqueGames.KhotODonnell.Construction.NegProbOp`. -/
theorem outerOfAuxC_eq (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) {D : ℕ}
    (aux : OuterAux edges left mult acc D) :
    outerOfAuxC edges left right mult acc aux = outerOfAux edges left right mult acc aux := by
  have h : (fun (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D) =>
        (equivOfBij (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm)
      = fun u k =>
        (Equiv.ofBijective (aux.perm (aux.enum u k)) (aux.perm_bij _)).trans aux.ref.symm := by
    funext u k
    rw [equivOfBij_eq_ofBijective]
  simp only [outerOfAuxC, outerOfAux, h]

/-! ### The four facts `outerOfAux` supplies, about `outerOfAuxC`

Each is the corresponding `outerOfAux` lemma rewritten along `outerOfAuxC_eq`. -/

variable (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB) (mult : Ed → ℕ)
  (acc : Ed → Fin sA → Fin sB → Prop)

lemma outerOfAuxC_card_V {D : ℕ} (aux : OuterAux edges left mult acc D) :
    Fintype.card (outerOfAuxC edges left right mult acc aux).V = nB := Fintype.card_fin nB

lemma nonempty_outerOfAuxC_U {D : ℕ} (aux : OuterAux edges left mult acc D)
    (hM : 0 < ∑ e ∈ edges, mult e) :
    Nonempty (outerOfAuxC edges left right mult acc aux).U := nonempty_copyType hM

/-- Completeness of the regularized game, about `outerOfAuxC`. -/
theorem outerOfAuxC_yes [∀ e x y, Decidable (acc e x y)] {D : ℕ}
    (aux : OuterAux edges left mult acc D) (hM : 0 < ∑ e ∈ edges, mult e) (hD : 0 < D)
    {eta : ℝ} (hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ) / (D : ℝ) ≤ eta) (c : ℝ)
    (hc : ∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) :
    ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue
      (outerOfAuxC edges left right mult acc aux) labU labV := by
  rw [outerOfAuxC_eq]
  exact outerOfAux_yes edges left right mult acc aux hM hD hslack c hc

/-- Soundness of the regularized game, about `outerOfAuxC`. -/
theorem outerOfAuxC_no [∀ e x y, Decidable (acc e x y)] {D : ℕ}
    (aux : OuterAux edges left mult acc D) (hM : 0 < ∑ e ∈ edges, mult e) (hD : 0 < D)
    {eta : ℝ} (hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ) / (D : ℝ) ≤ eta) (c : ℝ)
    (hno : ∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) :
    ∀ labU labV, UniqueGames.longCodeOuterValue
      (outerOfAuxC edges left right mult acc aux) labU labV ≤ c + eta := by
  rw [outerOfAuxC_eq]
  exact fun labU labV => outerOfAux_no edges left right mult acc aux hM hD hslack c hno labU labV

end Outer

/-! ## 2. The Khot–O'Donnell operator on the duplicated outer game, computably

`koKilled` and `koBundled` are built from two noncomputable choices: the scoped
`KoDefScope.dupOuterDecidableEq` (which is `Classical.decEq`) and `Fintype.equivFin` (via
`Trunc.out`). The two definitions below are the same objects at
`ComputableLeaves.dupOuterDecidableEq` and at an arbitrary indexing `eV` of the outer game's right
vertices. Both are `NegProbOp`s, hence real-valued and noncomputable; what matters is that the
`DecidableEq` instance and the vertex indexing they are built from are computable, because the
edge multiplicities of the blow-up are computed through those two pieces. -/

section KoBundledC

variable {R D : ℕ} (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
  (G : LongCodeOuter R D) {m : ℕ} [Nonempty G.U] [NeZero D] [NeZero m] [DecidableEq G.V]

/-- The operator at the *computable* equality instance has diagonal mass below one — the classical
statement, transported along `koOperator_dupOuter_decidableEq`. -/
lemma diagMass_koOperatorC_lt_one (hm2 : 2 ≤ m) :
    (@koOperator R (D * m) eps (dupOuter G m) inferInstance inferInstance
      (dupOuterDecidableEq G m) heps0 heps1).diagMass < 1 := by
  rw [← koOperator_dupOuter_decidableEq eps G m heps0 heps1]
  exact diagMass_koOperator_dupOuter_lt_one eps heps0 heps1 G hm2

/-- `koKilled` at the computable equality instance. -/
noncomputable def koKilledC (hm2 : 2 ≤ m) : NegProbOp (KOVertex (dupOuter G m)) :=
  (@koOperator R (D * m) eps (dupOuter G m) inferInstance inferInstance
    (dupOuterDecidableEq G m) heps0 heps1).killDiag
      (diagMass_koOperatorC_lt_one eps heps0 heps1 G hm2)

/-- `koBundled` at the computable equality instance and an explicit vertex indexing. -/
noncomputable def koBundledC (eV : G.V ≃ Fin (Fintype.card G.V)) (hm2 : 2 ≤ m) : BundledNegProbOp :=
  ⟨Fintype.card (KOVertex (dupOuter G m)),
    (koKilledC eps heps0 heps1 G hm2).reindex (koVertexEquivFinOfV G m eV).symm⟩

variable (eV : G.V ≃ Fin (Fintype.card G.V))

lemma koBundledC_n (hm2 : 2 ≤ m) :
    (koBundledC eps heps0 heps1 G eV hm2).n = Fintype.card (KOVertex (dupOuter G m)) := rfl

/-- The vertex count: right vertices times copies times the long code. -/
lemma koBundledC_card (hm2 : 2 ≤ m) :
    (koBundledC eps heps0 heps1 G eV hm2).n = Fintype.card G.V * m * 2 ^ R :=
  (card_koVertex_dupOuter G m).symm

lemma koBundledC_diagFree (hm2 : 2 ≤ m) :
    ∀ a, (koBundledC eps heps0 heps1 G eV hm2).op.A a a = 0 := by
  intro a
  show (koKilledC eps heps0 heps1 G hm2).A _ _ = 0
  simp [koKilledC]

/-- The YES transfer, about `koBundledC`: this is `koBundled_cut_ge` with `Fintype.equivFin`
replaced by the explicit indexing `koVertexEquivFinOfV`. -/
lemma koBundledC_cut_ge {δ : ℝ} (hm2 : 2 ≤ m)
    (hdiagδ : (koOperator eps (dupOuter G m) heps0 heps1).diagMass ≤ δ)
    (labU : (dupOuter G m).U → Fin R) (labV : (dupOuter G m).V → Fin R)
    (hv : (19 : ℝ) / 40 ≤ UniqueGames.longCodeOuterValue (dupOuter G m) labU labV) :
    ∃ t : Fin (koBundledC eps heps0 heps1 G eV hm2).n → Bool,
      1 / 2 + eps / 9 - δ ≤ (koBundledC eps heps0 heps1 G eV hm2).op.cutFraction t := by
  show ∃ t : Fin (Fintype.card (KOVertex (dupOuter G m))) → Bool,
    1 / 2 + eps / 9 - δ
      ≤ ((koKilledC eps heps0 heps1 G hm2).reindex
          (koVertexEquivFinOfV G m eV).symm).cutFraction t
  refine ⟨fun a => koDictatorCut (dupOuter G m) labV ((koVertexEquivFinOfV G m eV).symm a), ?_⟩
  rw [NegProbOp.cutFraction_reindex_comp]
  have hPcut : 1 / 2 + eps / 9
      ≤ (koOperator eps (dupOuter G m) heps0 heps1).cutFraction
          (koDictatorCut (dupOuter G m) labV) := by
    refine le_trans ?_ (koCutFraction_dictatorCut_ge eps (dupOuter G m) labU labV heps0 heps1)
    have hsq : (2 : ℝ) / 9
        ≤ (UniqueGames.longCodeOuterValue (dupOuter G m) labU labV) ^ 2 := by nlinarith
    nlinarith [heps0, hsq]
  have habs := (koOperator eps (dupOuter G m) heps0 heps1).abs_cutFraction_sub_killDiag_le
    (diagMass_koOperatorC_lt_one eps heps0 heps1 G hm2) hdiagδ
    (koDictatorCut (dupOuter G m) labV)
  have h2 := (abs_le.mp habs).2
  show 1 / 2 + eps / 9 - δ
    ≤ (koKilledC eps heps0 heps1 G hm2).cutFraction (koDictatorCut (dupOuter G m) labV)
  simp only [koKilledC]
  linarith

/-- The NO transfer, about `koBundledC`: this is `koBundled_soundness` with `Fintype.equivFin`
replaced by the explicit indexing `koVertexEquivFinOfV`. -/
lemma koBundledC_soundness [NeZero R] {δ : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (hm2 : 2 ≤ m)
    (hdiagδ : (koOperator eps (dupOuter G m) heps0 heps1).diagMass ≤ δ)
    (t : Fin (Fintype.card (KOVertex (dupOuter G m))) → Bool)
    (hcut : 1 / 2 + koGoodThreshold eps + δ
      ≤ ((koKilledC eps heps0 heps1 G hm2).reindex
          (koVertexEquivFinOfV G m eV).symm).cutFraction t) :
    ∃ labU labV, koGamma eps
      ≤ UniqueGames.longCodeOuterValue (dupOuter G m) labU labV := by
  have hcut' := hcut
  rw [NegProbOp.cutFraction_reindex] at hcut'
  have habs := (koOperator eps (dupOuter G m) heps0 heps1).abs_cutFraction_sub_killDiag_le
    (diagMass_koOperatorC_lt_one eps heps0 heps1 G hm2) hdiagδ
    (fun v => t ((koVertexEquivFinOfV G m eV).symm.symm v))
  have h1 := (abs_le.mp habs).1
  have hkill : (koKilledC eps heps0 heps1 G hm2).cutFraction
      (fun v => t ((koVertexEquivFinOfV G m eV).symm.symm v))
      = ((koOperator eps (dupOuter G m) heps0 heps1).killDiag
          (diagMass_koOperatorC_lt_one eps heps0 heps1 G hm2)).cutFraction
        (fun v => t ((koVertexEquivFinOfV G m eV).symm.symm v)) := rfl
  rw [hkill] at hcut'
  have hPcut : 1 / 2 + koGoodThreshold eps
      ≤ (koOperator eps (dupOuter G m) (le_of_lt heps) heps1).cutFraction
        (fun v => t ((koVertexEquivFinOfV G m eV).symm.symm v)) := by
    linarith
  exact koReduction_soundness (dupOuter G m) heps heps' heps1 _ hPcut

end KoBundledC

/-! ## 3. The source instance: a `MultWeightedGame`, read computably

The input is a `UniqueGames.DKKMS.MultWeightedGame` rather than a
`UniqueGames.DKKMS.WeightedBundledGame` because `MultWeightedGame.toWeighted` is noncomputable (the
weight of an edge is a real quotient `mult e / ∑ mult`). The four definitions below read the
presentation directly; each agrees with the corresponding field of `Q.toWeighted` by `rfl`, so
the real-valued game may still appear in every statement.

On a `MultWeightedGame` the edge masses are already integers, so the rounding step `multApprox` of
`UniqueGames.KhotODonnell.Construction.NegProbOp` (whose scale `⌈2·|E|/η⌉₊` is a ceiling of a
real) is not needed: `Q.mult` itself is an exact multiplicity presentation of the weights, with
total-variation error `0`. -/

section Source

variable (Q : DKKMS.MultWeightedGame)

/-- The left endpoint map of the presented game. -/
def srcLeft (e : Fin Q.nE) : Fin Q.nA := ⟨Q.leftIdx e, Q.leftIdx_lt e⟩

/-- The right endpoint map of the presented game. -/
def srcRight (e : Fin Q.nE) : Fin Q.nB := ⟨Q.rightIdx e, Q.rightIdx_lt e⟩

/-- The constraint relation of the presented game — a `Bool` table, hence decidable. -/
def srcAcc (e : Fin Q.nE) (x : Fin Q.sA) (y : Fin Q.sB) : Prop := Q.acc e x y = true

instance decSrcAcc : ∀ e x y, Decidable (srcAcc Q e x y) :=
  fun _ _ _ => inferInstanceAs (Decidable (_ = true))

/-- The total edge mass. -/
def srcTotal : ℕ := ∑ e, Q.mult e

lemma srcTotal_pos : 0 < srcTotal Q := Q.total_pos

lemma toWeighted_edges : Q.toWeighted.game.edges = (Finset.univ : Finset (Fin Q.nE)) := rfl

lemma toWeighted_left : Q.toWeighted.game.left = srcLeft Q := rfl

lemma toWeighted_right : Q.toWeighted.game.right = srcRight Q := rfl

lemma toWeighted_accepts :
    (fun e => Q.toWeighted.game.accepts e) = fun e => srcAcc Q e := rfl

lemma toWeighted_weight (e : Fin Q.nE) :
    Q.toWeighted.game.weight e = (Q.mult e : ℝ) / ((srcTotal Q : ℕ) : ℝ) := rfl

/-- The presentation is exact: the multiplicities `Q.mult` reproduce the real weights with
total-variation error `0`.  This is what replaces `multApprox`. -/
lemma srcTotalVariation :
    ∑ e ∈ Q.toWeighted.game.edges,
        |(Q.mult e : ℝ) / ((srcTotal Q : ℕ) : ℝ) - Q.toWeighted.game.weight e| = 0 :=
  Finset.sum_eq_zero fun _ _ => abs_eq_zero.mpr (sub_eq_zero_of_eq rfl)

/-- The weighted value `wvalue` does not depend on the decidability instance of the constraint.
`abs_wvalue_sub_value_le` is stated under `open scoped Classical`, so its `wvalue` uses
`Classical.propDecidable`, while the computable side uses `decSrcAcc`; `Decidable` is a
subsingleton, so the two agree. -/
lemma wvalue_congr_inst {nA nB sA sB : ℕ} {Ed : Type} (edges : Finset Ed) (left : Ed → Fin nA)
    (right : Ed → Fin nB) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    (i j : ∀ e x y, Decidable (acc e x y)) (lA : Fin nA → Fin sA) (lB : Fin nB → Fin sB) :
    @wvalue nA nB sA sB Ed edges left right mult acc i lA lB
      = @wvalue nA nB sA sB Ed edges left right mult acc j lA lB :=
  congrArg (fun inst => @wvalue nA nB sA sB Ed edges left right mult acc inst lA lB)
    (Subsingleton.elim i j)

/-- The rounded value of the presented game, in the two shapes it occurs in. -/
lemma wvalue_src (i : ∀ e x y, Decidable (Q.toWeighted.game.accepts e x y))
    (lA : Fin Q.nA → Fin Q.sA) (lB : Fin Q.nB → Fin Q.sB) :
    @wvalue _ _ _ _ _ Q.toWeighted.game.edges Q.toWeighted.game.left Q.toWeighted.game.right
        Q.mult (fun e => Q.toWeighted.game.accepts e) i lA lB
      = wvalue (Finset.univ : Finset (Fin Q.nE)) (srcLeft Q) (srcRight Q) Q.mult (srcAcc Q)
          lA lB :=
  wvalue_congr_inst _ _ _ _ _ i _ lA lB

/-- The weighted value of the presentation equals the value of the real-weighted game. Because
the multiplicity presentation is exact, the `η`-approximation of
`UniqueGames.KhotODonnell.Construction.NegProbOp` becomes an equality. -/
lemma wvalue_eq_value (lA : Fin Q.nA → Fin Q.sA) (lB : Fin Q.nB → Fin Q.sB) :
    wvalue (Finset.univ : Finset (Fin Q.nE)) (srcLeft Q) (srcRight Q) Q.mult (srcAcc Q) lA lB
      = Q.toWeighted.game.value ⟨lA, lB⟩ := by
  have habs := abs_wvalue_sub_value_le Q.toWeighted Q.mult (srcTotal Q) (srcTotal_pos Q) rfl
    (le_of_eq (srcTotalVariation Q)) lA lB
  rw [wvalue_src Q _ lA lB] at habs
  have h := abs_le.mp habs
  linarith [h.1, h.2]

/-- The unique-game hypothesis in the form used by the regularization, obtained from the Boolean
check `isUniqueGameB`. -/
lemma srcUniq (h : isUniqueGameB Q = true) :
    ∀ e ∈ (Finset.univ : Finset (Fin Q.nE)), ∃ f : Fin Q.sA → Fin Q.sB,
      (∀ x y, srcAcc Q e x y ↔ f x = y) ∧
      ∀ y : Fin Q.sB, (Finset.univ.filter fun x => f x = y).card = 1 :=
  koUniqFilter Q.toWeighted ((isUniqueGameB_iff Q).mp h)

/-! ### The regularized outer game

The slot count is `D = M · (c + 1)`, which is `outerDeg` with the natural number `c` given as a
parameter rather than computed as `⌈1/η⌉₊` from a real `η`, since a program cannot take a real
input. `c` is fixed by `ε` before the instance; the construction uses only the property
`srcDeg_slack_of_le`, and `koEtaNat_spec` shows that a suitable `c` always exists. -/

/-- The regularized outer game's slot count, at an explicit `c` in place of `⌈1/η⌉₊`. -/
def srcDeg (c : ℕ) : ℕ := srcTotal Q * (c + 1)

lemma srcDeg_pos (c : ℕ) : 0 < srcDeg Q c :=
  Nat.mul_pos (srcTotal_pos Q) (Nat.succ_pos _)

instance neZero_srcDeg (c : ℕ) : NeZero (srcDeg Q c) := ⟨(srcDeg_pos Q c).ne'⟩

/-- The enumeration slack of the regularization, at the explicit degree. -/
lemma srcDeg_slack_of_le {c : ℕ} {eta : ℝ} (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ eta) :
    ((srcTotal Q : ℕ) : ℝ) / ((srcDeg Q c : ℕ) : ℝ) ≤ eta := by
  have hM : (0 : ℝ) < ((srcTotal Q : ℕ) : ℝ) := by exact_mod_cast srcTotal_pos Q
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have : ((srcDeg Q c : ℕ) : ℝ) = ((srcTotal Q : ℕ) : ℝ) * ((c : ℝ) + 1) := by
    simp only [srcDeg]; push_cast; ring
  rw [this, ← div_div, div_self hM.ne']
  exact hc

/-- A suitable `c` always exists: `c = ⌈1/η⌉₊` satisfies `1/(c + 1) ≤ η`. -/
lemma koEtaNat_spec {eta : ℝ} (heta : 0 < eta) :
    (1 : ℝ) / ((⌈1 / eta⌉₊ : ℝ) + 1) ≤ eta := by
  have h1 : (1 : ℝ) / eta ≤ (⌈1 / eta⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (0 : ℝ) < (⌈1 / eta⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ h2]
  rw [div_le_iff₀ heta] at h1
  nlinarith

/-- The hypothesis on `c` in `koGraphComputable_yes` and `koGraphComputable_no` is satisfiable:
`c := ⌈1 / koEta ε⌉₊` satisfies it for every `ε` in range, so those theorems are not vacuous. -/
lemma koEtaNat_spec_koEta {t : ℚ} (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) ≤ 1 / 100) :
    (1 : ℝ) / (((⌈1 / koEta (t : ℝ)⌉₊ : ℕ) : ℝ) + 1) ≤ koEta (t : ℝ) :=
  koEtaNat_spec (koEta_pos ht ht')

/-- The regularized outer game of the presented instance, computably.

This is `koOuterOf` with its three noncomputable ingredients replaced:
`ComputableEnum.outerAuxOf` for the `OuterAux` data, `outerOfAuxC` for the label `Equiv`s, and
the exact multiplicities `Q.mult` for the rounded edge multiplicities. -/
def koOuterQ (c : ℕ) (h : isUniqueGameB Q = true) :
    UniqueGames.LongCodeOuter.{0, 0} Q.sA (srcDeg Q c) :=
  outerOfAuxC Finset.univ (srcLeft Q) (srcRight Q) Q.mult (srcAcc Q)
    (outerAuxOf Finset.univ (srcLeft Q) Q.mult (srcAcc Q) (srcTotal_pos Q) (srcUniq Q h)
      (srcDeg Q c))

instance nonempty_koOuterQ_U (c : ℕ) (h : isUniqueGameB Q = true) :
    Nonempty (koOuterQ Q c h).U := nonempty_copyType (srcTotal_pos Q)

instance decEq_koOuterQ_V (c : ℕ) (h : isUniqueGameB Q = true) :
    DecidableEq (koOuterQ Q c h).V := inferInstanceAs (DecidableEq (Fin Q.nB))

lemma koOuterQ_card_V (c : ℕ) (h : isUniqueGameB Q = true) :
    Fintype.card (koOuterQ Q c h).V = Q.nB := Fintype.card_fin _

/-- The explicit indexing of the outer game's right vertices — they are `Fin Q.nB` already. -/
def koOuterQ_eV (c : ℕ) (h : isUniqueGameB Q = true) :
    (koOuterQ Q c h).V ≃ Fin (Fintype.card (koOuterQ Q c h).V) :=
  finCongr (koOuterQ_card_V Q c h).symm

/-- Completeness of the regularized outer game, about `koOuterQ`. -/
lemma koOuterQ_yes (c : ℕ) (h : isUniqueGameB Q = true) {eta : ℝ}
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ eta) (v : ℝ) (hv : Q.toWeighted.Yes v) :
    ∃ labU labV, v - eta
      ≤ UniqueGames.longCodeOuterValue (koOuterQ Q c h) labU labV := by
  obtain ⟨x, hx⟩ := hv
  have hxv : v ≤ Q.toWeighted.game.value ⟨x.labelA, x.labelB⟩ := hx
  exact outerOfAuxC_yes Finset.univ (srcLeft Q) (srcRight Q) Q.mult (srcAcc Q) _
    (srcTotal_pos Q) (srcDeg_pos Q c) (srcDeg_slack_of_le Q hc) v
    ⟨x.labelA, x.labelB, le_of_le_of_eq hxv (wvalue_eq_value Q x.labelA x.labelB).symm⟩

/-- Soundness of the regularized outer game, about `koOuterQ`. -/
lemma koOuterQ_no (c : ℕ) (h : isUniqueGameB Q = true) {eta : ℝ}
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ eta) (v : ℝ) (hno : Q.toWeighted.No v) :
    ∀ labU labV, UniqueGames.longCodeOuterValue (koOuterQ Q c h) labU labV ≤ v + eta := by
  refine outerOfAuxC_no Finset.univ (srcLeft Q) (srcRight Q) Q.mult (srcAcc Q) _
    (srcTotal_pos Q) (srcDeg_pos Q c) (srcDeg_slack_of_le Q hc) v (fun lA lB => ?_)
  rw [wvalue_eq_value]
  exact hno ⟨lA, lB⟩

end Source

/-! ## 4. The degenerate case at an explicit copy count

`degenerateOp` is indexed by `dupCount δ = max 2 ⌈1/δ⌉₊`, a ceiling of a real.
`degenerateOpAt` is the same operator at a copy count `m` given as a natural number, with
`1/m ≤ δ` as the hypothesis in place of the formula. -/

section Degenerate

/-- The copy count used by the construction: the parameter `m`, clamped below by `2`. Clamping
makes `2 ≤ dupAt m` and `NeZero (dupAt m)` unconditional, as `dupCount` does with
`max 2 ⌈1/δ⌉₊`, without the real ceiling. -/
def dupAt (m : ℕ) : ℕ := max 2 m

lemma two_le_dupAt (m : ℕ) : 2 ≤ dupAt m := le_max_left _ _

lemma le_dupAt (m : ℕ) : m ≤ dupAt m := le_max_right _ _

instance neZero_dupAt (m : ℕ) : NeZero (dupAt m) := ⟨by have := two_le_dupAt m; omega⟩

variable (m : ℕ)

lemma diagMass_uniformOp_dupAt_lt_one : (uniformOp (dupAt m)).diagMass < 1 := by
  have h2 : (2 : ℝ) ≤ ((dupAt m : ℕ) : ℝ) := by exact_mod_cast two_le_dupAt m
  rw [diagMass_uniformOp, div_lt_one (by linarith)]
  linarith

/-- The uniform operator on `dupAt m` vertices with its diagonal deleted. -/
noncomputable def degenerateOpAt : NegProbOp (Fin (dupAt m)) :=
  (uniformOp (dupAt m)).killDiag (diagMass_uniformOp_dupAt_lt_one m)

lemma degenerateOpAt_diagFree (a : Fin (dupAt m)) : (degenerateOpAt m).A a a = 0 := by
  simp [degenerateOpAt]

/-- `degenerateOp_spec` at the explicit copy count: every cut of `degenerateOpAt m` has cut
fraction at most `1/2 + δ` when `1 / dupAt m ≤ δ`. -/
lemma degenerateOpAt_cut_le {δ : ℝ} (hmδ : (1 : ℝ) / ((dupAt m : ℕ) : ℝ) ≤ δ)
    (t : Fin (dupAt m) → Bool) : (degenerateOpAt m).cutFraction t ≤ 1 / 2 + δ := by
  have hdδ : (uniformOp (dupAt m)).diagMass ≤ δ := by rw [diagMass_uniformOp]; exact hmδ
  have habs := (uniformOp (dupAt m)).abs_cutFraction_sub_killDiag_le
    (diagMass_uniformOp_dupAt_lt_one m) hdδ t
  have h1 := (abs_le.mp habs).1
  have h2 := cutFraction_uniformOp_le (dupAt m) t
  show ((uniformOp (dupAt m)).killDiag (diagMass_uniformOp_dupAt_lt_one m)).cutFraction t
    ≤ 1 / 2 + δ
  linarith

/-- The operator of the degenerate case, bundled with its vertex count. -/
noncomputable def koDegenerateAt : BundledNegProbOp := ⟨dupAt m, degenerateOpAt m⟩

end Degenerate

/-! ## 5. `koNegProbOpComp`: the operator built from computable ingredients

This mirrors `koNegProbOpDef`, with

* `outerAux` (a `Classical.choice`) replaced by `ComputableEnum.outerAuxOf`,
* `Equiv.ofBijective` replaced by `ComputableEnum.equivOfBij` (inside `outerOfAuxC`),
* the scoped classical `DecidableEq (dupOuter G m).V` replaced by
  `ComputableLeaves.dupOuterDecidableEq` (justified by `koOperator_dupOuter_decidableEq`, used in
  `diagMass_koOperatorC_lt_one`),
* `Fintype.equivFin (KOVertex (dupOuter G m))` replaced by `ComputableLeaves.koVertexEquivFinOfV`,
* the `IsUniqueGame` case split replaced by the Boolean check `ComputableLeaves.isUniqueGameB`,
* the real ceilings `⌈1/η⌉₊` and `dupCount δ = max 2 ⌈1/δ⌉₊` replaced by the natural-number
  parameters `c` and `m`,
* `multApprox` (a floor of a real) replaced by the exact `Q.mult`.

It is a `BundledNegProbOp`, hence `noncomputable`: `NegProbOp.A` is `ℝ`-valued. It is the object
about which the value transfers are stated; every piece of data it is built from is computable,
so `koGraphComputable` below can compute the edge multiplicities of the blow-up. -/

section Composite

variable (Q : DKKMS.MultWeightedGame) (q : ℚ) (c m : ℕ)

/-- `koNegProbOpDef` at the computable ingredients and the explicit naturals `c`, `m`. -/
noncomputable def koNegProbOpComp (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) :
    BundledNegProbOp :=
  if _hsA : Q.sA = 0 then koDegenerateAt m
  else if h : isUniqueGameB Q = true then
    koBundledC (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m)
  else koDegenerateAt m

variable {Q q c m}

lemma koNegProbOpComp_eq_degenerate_of_sA (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hsA : Q.sA = 0) :
    koNegProbOpComp Q q c m hq0 hq1 = koDegenerateAt m := by
  simp only [koNegProbOpComp, dite_eq_left hsA]

lemma koNegProbOpComp_eq_degenerate_of_not_uniq (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hsA : ¬ Q.sA = 0) (huniq : ¬ isUniqueGameB Q = true) :
    koNegProbOpComp Q q c m hq0 hq1 = koDegenerateAt m := by
  simp only [koNegProbOpComp, dite_eq_right hsA, dite_eq_right huniq]

lemma koNegProbOpComp_eq_main (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hsA : ¬ Q.sA = 0) (h : isUniqueGameB Q = true) :
    koNegProbOpComp Q q c m hq0 hq1
      = koBundledC (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m) := by
  simp only [koNegProbOpComp, dite_eq_right hsA, dite_eq_left h]

theorem koNegProbOpComp_diagFree (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) :
    ∀ a, (koNegProbOpComp Q q c m hq0 hq1).op.A a a = 0 := by
  by_cases hsA : Q.sA = 0
  · rw [koNegProbOpComp_eq_degenerate_of_sA (c := c) (m := m) hq0 hq1 hsA]
    exact degenerateOpAt_diagFree m
  by_cases h : isUniqueGameB Q = true
  · rw [koNegProbOpComp_eq_main (c := c) (m := m) hq0 hq1 hsA h]
    exact koBundledC_diagFree (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m)
  · rw [koNegProbOpComp_eq_degenerate_of_not_uniq (c := c) (m := m) hq0 hq1 hsA h]
    exact degenerateOpAt_diagFree m

theorem koNegProbOpComp_size (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) :
    (koNegProbOpComp Q q c m hq0 hq1).n ≤ (Q.nB + 1) * dupAt m * 2 ^ Q.sA := by
  have hdeg : dupAt m ≤ (Q.nB + 1) * dupAt m * 2 ^ Q.sA := by
    have h1 : dupAt m ≤ (Q.nB + 1) * dupAt m := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (Q.nB + 1) * dupAt m ≤ (Q.nB + 1) * dupAt m * 2 ^ Q.sA :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  by_cases hsA : Q.sA = 0
  · rw [koNegProbOpComp_eq_degenerate_of_sA (c := c) (m := m) hq0 hq1 hsA]
    exact hdeg
  by_cases h : isUniqueGameB Q = true
  · rw [koNegProbOpComp_eq_main (c := c) (m := m) hq0 hq1 hsA h]
    refine le_trans (le_of_eq (koBundledC_card (q : ℝ) hq0 hq1 (koOuterQ Q c h)
      (koOuterQ_eV Q c h) (two_le_dupAt m))) ?_
    rw [koOuterQ_card_V]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [koNegProbOpComp_eq_degenerate_of_not_uniq (c := c) (m := m) hq0 hq1 hsA h]
    exact hdeg

/-- The YES transfer for `koNegProbOpComp`, the statement of `koNegProbOpDef_yes` with the
copy count `dupAt m` and the regularization budget `c` supplied as naturals. -/
theorem koNegProbOpComp_yes (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100) {δ : ℝ}
    (hmδ : (1 : ℝ) / ((dupAt m : ℕ) : ℝ) ≤ δ)
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ koEta (q : ℝ))
    (h : Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2)) :
    ∃ t : Fin (koNegProbOpComp Q q c m hq0 hq1).n → Bool,
      1 / 2 + (q : ℝ) / 9 - δ ≤ (koNegProbOpComp Q q c m hq0 hq1).op.cutFraction t := by
  by_cases hsA : Q.sA = 0
  · exact absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _)
  have hb : isUniqueGameB Q = true := (isUniqueGameB_iff Q).mpr h.1
  rw [koNegProbOpComp_eq_main (c := c) (m := m) hq0 hq1 hsA hb]
  have hetapos := koEta_pos hq hq'
  have heta80 := koEta_le_80 (q : ℝ)
  obtain ⟨labU, labV, hval⟩ := koOuterQ_yes Q c hb hc (1 / 2) h.2
  have hval' : 1 / 2 - koEta (q : ℝ)
      ≤ UniqueGames.longCodeOuterValue (dupOuter (koOuterQ Q c hb) (dupAt m)) labU
          (fun p => labV p.1) := by
    rw [longCodeOuterValue_dupOuter_comp_fst (koOuterQ Q c hb)
      (by have := two_le_dupAt m; omega) labU labV]
    exact hval
  have hd := diagMass_koOperator_dupOuter_le (m := dupAt m) (koOuterQ Q c hb) (q : ℝ) hq0 hq1
  exact koBundledC_cut_ge (q : ℝ) hq0 hq1 (koOuterQ Q c hb) (koOuterQ_eV Q c hb)
    (two_le_dupAt m) (by linarith) labU (fun p => labV p.1) (by linarith)

/-- The NO transfer for `koNegProbOpComp`, the statement of `koNegProbOpDef_no` with the
copy count `dupAt m` and the regularization budget `c` supplied as naturals. -/
theorem koNegProbOpComp_no (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100) {δ : ℝ}
    (hmδ : (1 : ℝ) / ((dupAt m : ℕ) : ℝ) ≤ δ)
    (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ koEta (q : ℝ))
    (h : Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No (koGamma (q : ℝ) / 2)) :
    ∀ t : Fin (koNegProbOpComp Q q c m hq0 hq1).n → Bool,
      (koNegProbOpComp Q q c m hq0 hq1).op.cutFraction t
        ≤ 1 / 2 + koGoodThreshold (q : ℝ) + δ := by
  have hgpos := koGamma_pos hq hq'
  have hetapos := koEta_pos hq hq'
  have hetag := koEta_le_gamma (q : ℝ)
  by_cases hsA : Q.sA = 0
  · rw [koNegProbOpComp_eq_degenerate_of_sA (c := c) (m := m) hq0 hq1 hsA]
    intro t
    show (degenerateOpAt m).cutFraction t ≤ 1 / 2 + koGoodThreshold (q : ℝ) + δ
    have hcut := degenerateOpAt_cut_le m hmδ t
    linarith [koGoodThreshold_pos hq hq']
  have hb : isUniqueGameB Q = true := (isUniqueGameB_iff Q).mpr h.1
  rw [koNegProbOpComp_eq_main (c := c) (m := m) hq0 hq1 hsA hb]
  intro t
  by_contra hcon
  have : NeZero Q.sA := ⟨hsA⟩
  have hd := diagMass_koOperator_dupOuter_le (m := dupAt m) (koOuterQ Q c hb) (q : ℝ) hq0 hq1
  have hgt : 1 / 2 + koGoodThreshold (q : ℝ) + δ
      ≤ ((koKilledC (q : ℝ) hq0 hq1 (koOuterQ Q c hb) (two_le_dupAt m)).reindex
          (koVertexEquivFinOfV (koOuterQ Q c hb) (dupAt m)
            (koOuterQ_eV Q c hb)).symm).cutFraction t :=
    le_of_lt (not_le.mp hcon)
  obtain ⟨labU, labV, hval⟩ := koBundledC_soundness (q : ℝ) hq0 hq1 (koOuterQ Q c hb)
    (koOuterQ_eV Q c hb) (δ := δ) hq hq' (two_le_dupAt m) (by linarith) t hgt
  obtain ⟨labV', hle⟩ := exists_longCodeOuterValue_le_of_dupOuter (koOuterQ Q c hb)
    (by have := two_le_dupAt m; omega) labU labV
  have hle2 := koOuterQ_no Q c hb hc (koGamma (q : ℝ) / 2) h.2 labU labV'
  linarith

end Composite

/-! ## 6. The blow-up at an arbitrary field kernel

`Blowup.koField` is `(exists_fieldKernel …).choose`, so `Blowup.blowupGraphOfE`,
`blowupGraphOf` and `blowupGraphExplicit`, which all mention `koField P eta` in the type of their
edge set, cannot be instantiated at `ComputableField.koFieldKernel`. This section generalizes them
further, with the kernel itself a parameter. Every proof is the corresponding one of
`ComputableBlowup`, with `koField_card` replaced by the hypothesis `hκ`. -/

section Kernel

open Blowup QuasirandomField

variable (P : BundledNegProbOp) (eta : ℝ)

/-- The blow-up's edge set at an arbitrary kernel and an arbitrary multiplicity function, with the
pattern sets taken from `ComputableBlowup.patternsOfCard`. -/
def koEdgesAt {n L : ℕ} (κ : FieldKernel L) (mult : Fin n × Fin n → ℕ) :
    Finset (Vtx n κ × Vtx n κ) :=
  edgeSet κ (fun p => patternsOfCard L (mult p))

/-- The blow-up graph at an arbitrary kernel, multiplicity function and carrier indexing. -/
def koGraphAt {n L : ℕ} (κ : FieldKernel L) (mult : Fin n × Fin n → ℕ)
    (hne : (koEdgesAt κ mult).Nonempty)
    (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier)) : DKKMS.BundledGraph :=
  transportGraphOf eC (koEdgesAt κ mult) hne

@[simp] lemma koGraphAt_n {n L : ℕ} (κ : FieldKernel L) (mult : Fin n × Fin n → ℕ)
    (hne : (koEdgesAt κ mult).Nonempty)
    (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier)) :
    (koGraphAt κ mult hne eC).n = Fintype.card (Vtx n κ) := rfl

variable {P eta}

/-- The pattern family realizes the multiplicities. -/
lemma card_patternsOfCard_koMult (hdiag : ∀ a, P.op.A a a = 0)
    (mult : Fin P.n × Fin P.n → ℕ) (hmult : ∀ p, mult p = koMult P eta p) :
    ∀ p ∈ Pairs P.n, (patternsOfCard (koL P eta) (mult p)).card = koMult P eta p := by
  intro p hp
  rw [hmult p]
  exact card_patternsOfCard _ _ (koMult_le_pow P eta hdiag p hp)

/-- The per-pair error bound, at an arbitrary kernel of the right cardinality. -/
lemma theta_le_half_koS_at {κ : FieldKernel (koL P eta)}
    (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta / Real.sqrt (Fintype.card κ.Carrier)
      ≤ ((koM P eta : ℝ) / 2 ^ koL P eta) / 2 := by
  have hth : (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta / Real.sqrt (Fintype.card κ.Carrier)
      = koTheta P eta := by
    rw [koTheta, hκ, koField_card]
  rw [hth]
  exact koTheta_le_half_koS P eta hdiag heta

/-- The blow-up's quotient error bound, at an arbitrary kernel of the right cardinality. -/
lemma quot_le_at {κ : FieldKernel (koL P eta)}
    (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    4 * ((P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta / Real.sqrt (Fintype.card κ.Carrier))
        / ((koM P eta : ℝ) / 2 ^ koL P eta) ≤ eta / 8 := by
  have hth : (P.n : ℝ) ^ 2 * (2 : ℝ) ^ koL P eta / Real.sqrt (Fintype.card κ.Carrier)
      = koTheta P eta := by
    rw [koTheta, hκ, koField_card]
  rw [hth]
  exact koQuot_le P eta hdiag heta

/-- The blow-up has edges, at an arbitrary kernel of the right cardinality. -/
lemma koEdgesAt_nonempty {κ : FieldKernel (koL P eta)}
    (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (mult : Fin P.n × Fin P.n → ℕ) (hmult : ∀ p, mult p = koMult P eta p) :
    (koEdgesAt κ mult).Nonempty :=
  edgeSet_nonempty (koM_pos P eta hdiag heta) rfl
    (card_patternsOfCard_koMult hdiag mult hmult) (theta_le_half_koS_at hκ hdiag heta)

/-- The main estimate, at an arbitrary kernel of the right cardinality: the blow-up's cut
ratio tracks the relaxation. -/
lemma koEdgesAt_main {κ : FieldKernel (koL P eta)}
    (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (mult : Fin P.n × Fin P.n → ℕ) (hmult : ∀ p, mult p = koMult P eta p)
    (t' : Vtx P.n κ → Bool) :
    |cutRatio (koEdgesAt κ mult) t' - P.op.relaxedCut (blowX t')| ≤ eta / 4 := by
  have h1 := abs_cutRatio_sub_relApprox (κ := κ) (koM_pos P eta hdiag heta) rfl
    (card_patternsOfCard_koMult hdiag mult hmult) t' (theta_le_half_koS_at hκ hdiag heta)
  have h2 := abs_relApprox_sub_relaxedCut P.op hdiag (koMult P eta) (koM P eta) t'
    (koErr_le P eta hdiag heta)
  have h1' := abs_le.mp (le_trans h1 (quot_le_at hκ hdiag heta))
  have h2' := abs_le.mp h2
  show |cutRatio (edgeSet κ (fun p => patternsOfCard (koL P eta) (mult p))) t'
      - P.op.relaxedCut (blowX t')| ≤ eta / 4
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- The blow-up's vertex count, at an arbitrary kernel of the right cardinality. -/
lemma card_Vtx_at {κ : FieldKernel (koL P eta)}
    (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta) :
    Fintype.card (Vtx P.n κ) = P.n * 2 ^ koK P eta := by
  rw [Fintype.card_prod, Fintype.card_fin, hκ]

variable {κ : FieldKernel (koL P eta)} {mult : Fin P.n × Fin P.n → ℕ}

/-- The size bound, at an arbitrary kernel of the right cardinality. -/
lemma koGraphAt_size (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta) (heta : 0 < eta)
    (hne : (koEdgesAt κ mult).Nonempty) (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier)) :
    (koGraphAt κ mult hne eC).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 := by
  have hbound : P.n * 2 ^ koK P eta ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 :=
    card_bound_aux (two_le_scaled P eta heta) (le_scaled_left P eta) (le_scaled_right P eta)
      (pow_logScale_le P.n (scaleC eta)) (pow_fieldExp_le P.n (scaleC eta))
  calc (koGraphAt κ mult hne eC).n = Fintype.card (Vtx P.n κ) := rfl
    _ = P.n * 2 ^ koK P eta := card_Vtx_at hκ
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 := hbound
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 :=
        Nat.pow_le_pow_right (by have := two_le_scaled P eta heta; omega) (by norm_num)

/-- Completeness, at an arbitrary kernel of the right cardinality. -/
lemma koGraphAt_yes (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (hmult : ∀ p, mult p = koMult P eta p)
    (hne : (koEdgesAt κ mult).Nonempty) (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier))
    (s : Fin P.n → Bool) :
    ∃ t : Fin (koGraphAt κ mult hne eC).n → Bool,
      P.op.cutFraction s - eta ≤ (koGraphAt κ mult hne eC).cutFraction t := by
  obtain ⟨t, ht⟩ := transportGraphOf_surjective eC (koEdgesAt κ mult) hne
    (fun q : Vtx P.n κ => s q.1)
  refine ⟨t, ?_⟩
  have h := abs_le.mp (koEdgesAt_main hκ hdiag heta mult hmult (fun q : Vtx P.n κ => s q.1))
  rw [blowX_const, NegProbOp.relaxedCut_signVec] at h
  rw [show (koGraphAt κ mult hne eC).cutFraction t
      = cutRatio (koEdgesAt κ mult) (fun a => t (vtxEquivFin eC a)) from
        transportGraphOf_cutFraction _ _ _ t, ht]
  linarith [h.1]

/-- Soundness, at an arbitrary kernel of the right cardinality. -/
lemma koGraphAt_no (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (hmult : ∀ p, mult p = koMult P eta p)
    (hne : (koEdgesAt κ mult).Nonempty) (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier))
    (t : Fin (koGraphAt κ mult hne eC).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (koGraphAt κ mult hne eC).cutFraction t ≤ P.op.cutFraction s + eta := by
  obtain ⟨s, hs⟩ := P.op.exists_cutFraction_ge_relaxedCut hdiag
    (x := blowX (fun a : Vtx P.n κ => t (vtxEquivFin eC a)))
    (fun v => abs_blowX_le_one _ v)
  refine ⟨s, ?_⟩
  have h := abs_le.mp
    (koEdgesAt_main hκ hdiag heta mult hmult (fun a : Vtx P.n κ => t (vtxEquivFin eC a)))
  rw [show (koGraphAt κ mult hne eC).cutFraction t
      = cutRatio (koEdgesAt κ mult) (fun a => t (vtxEquivFin eC a)) from
        transportGraphOf_cutFraction _ _ _ t]
  linarith [h.2]

/-! ### The same with the rounding scale given by an equation

The computable rounding scale `RationalWeights.koLQ P.n t` equals `Blowup.koL P (t : ℝ)` but not
definitionally (the real ceiling `⌈1/eta⌉₊` does not reduce), so the kernel it indexes lives in
`FieldKernel (koLQ …)` rather than `FieldKernel (koL P eta)`. The four lemmas below take the
equation as a hypothesis and `subst` it. -/

section ScaleParam

variable {L : ℕ} {κ : FieldKernel L} {mult : Fin P.n × Fin P.n → ℕ}

lemma koEdgesAtL_nonempty (hL : L = koL P eta) (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) (hmult : ∀ p, mult p = koMult P eta p) :
    (koEdgesAt κ mult).Nonempty := by
  subst hL
  exact koEdgesAt_nonempty hκ hdiag heta mult hmult

lemma koGraphAtL_size (hL : L = koL P eta) (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (heta : 0 < eta) (hne : (koEdgesAt κ mult).Nonempty)
    (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier)) :
    (koGraphAt κ mult hne eC).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 := by
  subst hL
  exact koGraphAt_size hκ heta hne eC

lemma koGraphAtL_yes (hL : L = koL P eta) (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) (hmult : ∀ p, mult p = koMult P eta p)
    (hne : (koEdgesAt κ mult).Nonempty) (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier))
    (s : Fin P.n → Bool) :
    ∃ t : Fin (koGraphAt κ mult hne eC).n → Bool,
      P.op.cutFraction s - eta ≤ (koGraphAt κ mult hne eC).cutFraction t := by
  subst hL
  exact koGraphAt_yes hκ hdiag heta hmult hne eC s

lemma koGraphAtL_no (hL : L = koL P eta) (hκ : Fintype.card κ.Carrier = 2 ^ koK P eta)
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) (hmult : ∀ p, mult p = koMult P eta p)
    (hne : (koEdgesAt κ mult).Nonempty) (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier))
    (t : Fin (koGraphAt κ mult hne eC).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (koGraphAt κ mult hne eC).cutFraction t ≤ P.op.cutFraction s + eta := by
  subst hL
  exact koGraphAt_no hκ hdiag heta hmult hne eC t

end ScaleParam

end Kernel

/-! ## 7. The blow-up's parameters and multiplicities, computably -/

section BlowupParams

/-- `Blowup.fieldExp`, written out as a computable definition. -/
def fieldExpC (n c : ℕ) : ℕ :=
  logScaleC n c + (Nat.log 2 ((64 * n ^ 2 * 2 ^ logScaleC n c * c) ^ 2 + 1) + 1)

lemma fieldExpC_eq (n c : ℕ) : fieldExpC n c = Blowup.fieldExp n c := rfl

/-- The field exponent at a rational unweighting budget `t`; it equals `Blowup.koK P t`
(`koKQ_eq`). Compare `RationalWeights.koLQ`. -/
def koKQ (n : ℕ) (t : ℚ) : ℕ := fieldExpC n ⌈1 / t⌉₊

lemma koKQ_eq (P : BundledNegProbOp) (t : ℚ) : koKQ P.n t = Blowup.koK P (t : ℝ) := by
  rw [koKQ, fieldExpC_eq, Blowup.koK, Blowup.scaleC]
  congr 1
  rw [show ((1 : ℝ) / (t : ℝ)) = (((1 / t : ℚ)) : ℝ) by push_cast; ring, natCeil_ratCast]

/-- The blow-up's field kernel, computably: `ComputableField.koFieldKernel` at the rounding
scale `koLQ n t` and the field exponent `koKQ n t`. -/
def koKernelC (n : ℕ) (t : ℚ) : QuasirandomField.FieldKernel (koLQ n t) :=
  ComputableField.koFieldKernel (koLQ n t) (koKQ n t)
    (Blowup.logScale_le_fieldExp n ⌈1 / t⌉₊) (Blowup.fieldExp_pos n ⌈1 / t⌉₊)

lemma card_koKernelC (n : ℕ) (t : ℚ) :
    Fintype.card (koKernelC n t).Carrier = 2 ^ koKQ n t :=
  ComputableField.card_koFieldKernel _ _ _ _

/-- The indexing of the kernel's carrier by `Fin`; the carrier is `Fin (2 ^ k)` by
construction. -/
def koKernelC_eC (n : ℕ) (t : ℚ) :
    (koKernelC n t).Carrier ≃ Fin (Fintype.card (koKernelC n t).Carrier) :=
  finCongr (card_koKernelC n t).symm

end BlowupParams

/-! ### The multiplicities in the main case -/

section MultMain

variable {R D : ℕ} (q : ℚ) (G : LongCodeOuter R D) {m : ℕ}
  [Nonempty G.U] [NeZero D] [NeZero m] [DecidableEq G.V]
  (eV : G.V ≃ Fin (Fintype.card G.V)) (hm2 : 2 ≤ m)

/-- The blow-up multiplicities of `koBundledC`, computably. -/
def koMultC (L : ℕ) (p : Fin (Fintype.card (KOVertex (dupOuter G m)))
    × Fin (Fintype.card (KOVertex (dupOuter G m)))) : ℕ :=
  koMultQ q (dupOuter G m) L ((koVertexEquivFinOfV G m eV).symm p.1)
    ((koVertexEquivFinOfV G m eV).symm p.2)

/-- `koMultC` computes `Blowup.koMult` at `koBundledC`.
`RationalWeights.koMultQ_eq_koMult_koBundled` is the same statement at `koBundled`, that is, at the noncomputable `Fintype.equivFin`. -/
theorem koMultC_eq (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (eta : ℝ) (L : ℕ)
    (hL : L = Blowup.koL (koBundledC (q : ℝ) hq0 hq1 G eV hm2) eta)
    (p : Fin (Fintype.card (KOVertex (dupOuter G m)))
      × Fin (Fintype.card (KOVertex (dupOuter G m)))) :
    koMultC q G eV L p = Blowup.koMult (koBundledC (q : ℝ) hq0 hq1 G eV hm2) eta p :=
  koMultQ_eq_koMult q (dupOuter G m) hq0 hq1
    (diagMass_koOperatorC_lt_one (q : ℝ) hq0 hq1 G hm2)
    (koBundledC (q : ℝ) hq0 hq1 G eV hm2)
    (fun i => (koVertexEquivFinOfV G m eV).symm i) (fun _ _ => rfl) eta L hL p

end MultMain

/-! ### The degenerate case's multiplicities

The uniform operator's off-diagonal weight is `1 / (d (d − 1))` at `d` vertices, which is
rational, so the multiplicities of the degenerate case are computable as well. -/

section MultDegenerate

/-- The degenerate operator's edge weight, rationally. -/
def degWeightQ (d : ℕ) (a b : Fin d) : ℚ :=
  if a = b then 0 else 1 / ((d : ℚ) * ((d : ℚ) - 1))

lemma degWeightQ_cast (m : ℕ) (a b : Fin (dupAt m)) :
    ((degWeightQ (dupAt m) a b : ℚ) : ℝ) = (degenerateOpAt m).w a b := by
  have h2 : (2 : ℝ) ≤ ((dupAt m : ℕ) : ℝ) := by exact_mod_cast two_le_dupAt m
  have hd0 : ((dupAt m : ℕ) : ℝ) ≠ 0 := by linarith
  have hd1 : ((dupAt m : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hA : ((uniformOp (dupAt m)).killDiag (diagMass_uniformOp_dupAt_lt_one m)).A a b
      = if a = b then 0
        else (uniformOp (dupAt m)).A a b / (1 - (uniformOp (dupAt m)).diagMass) := rfl
  have hU : (uniformOp (dupAt m)).A a b = -(1 / (((dupAt m : ℕ) : ℝ) * ((dupAt m : ℕ) : ℝ))) := rfl
  show ((degWeightQ (dupAt m) a b : ℚ) : ℝ)
    = -((uniformOp (dupAt m)).killDiag (diagMass_uniformOp_dupAt_lt_one m)).A a b
  rw [hA, diagMass_uniformOp, hU]
  by_cases hab : a = b
  · simp [degWeightQ, hab]
  · rw [ite_eq_right hab]
    simp only [degWeightQ, ite_eq_right hab, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_natCast]
    field_simp

/-- The blow-up multiplicities of the degenerate case, computably. -/
def degMultQ (m L : ℕ) (p : Fin (dupAt m) × Fin (dupAt m)) : ℕ :=
  ⌊degWeightQ (dupAt m) p.1 p.2 * 2 ^ L⌋₊

theorem degMultQ_eq (m : ℕ) (eta : ℝ) (L : ℕ) (hL : L = Blowup.koL (koDegenerateAt m) eta)
    (p : Fin (dupAt m) × Fin (dupAt m)) :
    degMultQ m L p = Blowup.koMult (koDegenerateAt m) eta p := by
  subst hL
  have hcast : ((degWeightQ (dupAt m) p.1 p.2 * 2 ^ Blowup.koL (koDegenerateAt m) eta : ℚ) : ℝ)
      = (koDegenerateAt m).op.w p.1 p.2
          * ((2 ^ Blowup.koL (koDegenerateAt m) eta : ℕ) : ℝ) := by
    push_cast
    rw [degWeightQ_cast]
    rfl
  show ⌊degWeightQ (dupAt m) p.1 p.2 * 2 ^ Blowup.koL (koDegenerateAt m) eta⌋₊ = _
  rw [← natFloor_ratCast, hcast]
  rfl

end MultDegenerate

/-! ## 8. `koGraphComputable`

The graphs of the two cases of the construction, then the combined definition. -/

section Branches

variable (Q : DKKMS.MultWeightedGame) (q etaq : ℚ) (c m : ℕ)
  (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)

/-! ### The main case -/

/-- The vertex count of the operator in the main case. -/
def nMainC (h : isUniqueGameB Q = true) : ℕ :=
  Fintype.card (KOVertex (dupOuter (koOuterQ Q c h) (dupAt m)))

/-- The blow-up multiplicities in the main case, computably. -/
def multMainC (h : isUniqueGameB Q = true) :
    Fin (nMainC Q c m h) × Fin (nMainC Q c m h) → ℕ :=
  koMultC (m := dupAt m) q (koOuterQ Q c h) (koOuterQ_eV Q c h) (koLQ (nMainC Q c m h) etaq)

/-- The bundled operator of the main case: the non-degenerate case of `koNegProbOpComp`. -/
noncomputable def bundledMainC (h : isUniqueGameB Q = true) : BundledNegProbOp :=
  koBundledC (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m)

lemma bundledMainC_n (h : isUniqueGameB Q = true) :
    (bundledMainC Q q c m hq0 hq1 h).n = nMainC Q c m h := rfl

/-- In the non-degenerate case `koNegProbOpComp` is `bundledMainC`. -/
lemma koNegProbOpComp_eq_bundledMainC (hsA : ¬ Q.sA = 0) (h : isUniqueGameB Q = true) :
    koNegProbOpComp Q q c m hq0 hq1 = bundledMainC Q q c m hq0 hq1 h :=
  koNegProbOpComp_eq_main hq0 hq1 hsA h

/-- The vertex count of the main case, explicitly. -/
lemma nMainC_card (h : isUniqueGameB Q = true) :
    nMainC Q c m h = Q.nB * dupAt m * 2 ^ Q.sA := by
  rw [← koOuterQ_card_V Q c h]
  exact (card_koVertex_dupOuter (koOuterQ Q c h) (dupAt m)).symm

lemma multMainC_eq (h : isUniqueGameB Q = true)
    (p : Fin (nMainC Q c m h) × Fin (nMainC Q c m h)) :
    multMainC Q q etaq c m h p
      = Blowup.koMult (bundledMainC Q q c m hq0 hq1 h) (etaq : ℝ) p :=
  koMultC_eq q (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m) hq0 hq1 (etaq : ℝ)
    (koLQ (nMainC Q c m h) etaq) (koLQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq) p

lemma card_koKernelC_main (h : isUniqueGameB Q = true) :
    Fintype.card (koKernelC (nMainC Q c m h) etaq).Carrier
      = 2 ^ Blowup.koK (bundledMainC Q q c m hq0 hq1 h) (etaq : ℝ) := by
  rw [card_koKernelC]
  exact congrArg (fun k => 2 ^ k) (koKQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq)

include hq0 hq1 in
lemma koEdgesMainC_ne (heta : (0 : ℝ) < (etaq : ℝ)) (h : isUniqueGameB Q = true) :
    (koEdgesAt (koKernelC (nMainC Q c m h) etaq) (multMainC Q q etaq c m h)).Nonempty :=
  koEdgesAtL_nonempty (P := bundledMainC Q q c m hq0 hq1 h) (eta := (etaq : ℝ))
    (koLQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq)
    (card_koKernelC_main Q q etaq c m hq0 hq1 h)
    (koBundledC_diagFree (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m))
    heta (multMainC_eq Q q etaq c m hq0 hq1 h)

/-- The blow-up graph of the main case. -/
def koGraphMainC (heta : (0 : ℝ) < (etaq : ℝ)) (h : isUniqueGameB Q = true) :
    DKKMS.BundledGraph :=
  koGraphAt (koKernelC (nMainC Q c m h) etaq) (multMainC Q q etaq c m h)
    (koEdgesMainC_ne Q q etaq c m hq0 hq1 heta h) (koKernelC_eC (nMainC Q c m h) etaq)

include hq0 hq1 in
/-- The size bound for the graph of the main case. -/
lemma koGraphMainC_size (heta : (0 : ℝ) < (etaq : ℝ)) (h : isUniqueGameB Q = true) :
    (koGraphMainC Q q etaq c m hq0 hq1 heta h).n
      ≤ (((bundledMainC Q q c m hq0 hq1 h).n + 1) * (Blowup.scaleC (etaq : ℝ) + 1)) ^ 64 :=
  koGraphAtL_size (P := bundledMainC Q q c m hq0 hq1 h) (eta := (etaq : ℝ))
    (koLQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq)
    (card_koKernelC_main Q q etaq c m hq0 hq1 h) heta _ _

include hq0 hq1 in
/-- Completeness transfer for the main case: for every cut `s` of the operator, some cut of the
graph has cut fraction at least that of `s` minus `etaq`. -/
lemma koGraphMainC_yes (heta : (0 : ℝ) < (etaq : ℝ)) (h : isUniqueGameB Q = true)
    (s : Fin (bundledMainC Q q c m hq0 hq1 h).n → Bool) :
    ∃ t : Fin (koGraphMainC Q q etaq c m hq0 hq1 heta h).n → Bool,
      (bundledMainC Q q c m hq0 hq1 h).op.cutFraction s - (etaq : ℝ)
        ≤ (koGraphMainC Q q etaq c m hq0 hq1 heta h).cutFraction t :=
  koGraphAtL_yes (P := bundledMainC Q q c m hq0 hq1 h) (eta := (etaq : ℝ))
    (koLQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq)
    (card_koKernelC_main Q q etaq c m hq0 hq1 h)
    (koBundledC_diagFree (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m))
    heta (multMainC_eq Q q etaq c m hq0 hq1 h) _ _ s

include hq0 hq1 in
/-- Soundness transfer for the main case: for every cut `t` of the graph, some cut of the operator
has cut fraction at least that of `t` minus `etaq`. -/
lemma koGraphMainC_no (heta : (0 : ℝ) < (etaq : ℝ)) (h : isUniqueGameB Q = true)
    (t : Fin (koGraphMainC Q q etaq c m hq0 hq1 heta h).n → Bool) :
    ∃ s : Fin (bundledMainC Q q c m hq0 hq1 h).n → Bool,
      (koGraphMainC Q q etaq c m hq0 hq1 heta h).cutFraction t
        ≤ (bundledMainC Q q c m hq0 hq1 h).op.cutFraction s + (etaq : ℝ) :=
  koGraphAtL_no (P := bundledMainC Q q c m hq0 hq1 h) (eta := (etaq : ℝ))
    (koLQ_eq (bundledMainC Q q c m hq0 hq1 h) etaq)
    (card_koKernelC_main Q q etaq c m hq0 hq1 h)
    (koBundledC_diagFree (q : ℝ) hq0 hq1 (koOuterQ Q c h) (koOuterQ_eV Q c h) (two_le_dupAt m))
    heta (multMainC_eq Q q etaq c m hq0 hq1 h) _ _ t

/-! ### The degenerate case -/

/-- The blow-up multiplicities in the degenerate case, computably. -/
def multDegC : Fin (dupAt m) × Fin (dupAt m) → ℕ := degMultQ m (koLQ (dupAt m) etaq)

lemma multDegC_eq (p : Fin (dupAt m) × Fin (dupAt m)) :
    multDegC etaq m p = Blowup.koMult (koDegenerateAt m) (etaq : ℝ) p :=
  degMultQ_eq m (etaq : ℝ) (koLQ (dupAt m) etaq) (koLQ_eq (koDegenerateAt m) etaq) p

lemma card_koKernelC_deg :
    Fintype.card (koKernelC (dupAt m) etaq).Carrier
      = 2 ^ Blowup.koK (koDegenerateAt m) (etaq : ℝ) := by
  rw [card_koKernelC]
  exact congrArg (fun k => 2 ^ k) (koKQ_eq (koDegenerateAt m) etaq)

lemma koEdgesDegC_ne (heta : (0 : ℝ) < (etaq : ℝ)) :
    (koEdgesAt (koKernelC (dupAt m) etaq) (multDegC etaq m)).Nonempty :=
  koEdgesAtL_nonempty (P := koDegenerateAt m) (eta := (etaq : ℝ))
    (koLQ_eq (koDegenerateAt m) etaq)
    (card_koKernelC_deg etaq m) (degenerateOpAt_diagFree m) heta (multDegC_eq etaq m)

/-- The blow-up graph of the degenerate case. -/
def koGraphDegC (heta : (0 : ℝ) < (etaq : ℝ)) : DKKMS.BundledGraph :=
  koGraphAt (koKernelC (dupAt m) etaq) (multDegC etaq m) (koEdgesDegC_ne etaq m heta)
    (koKernelC_eC (dupAt m) etaq)

/-- The size bound for the graph of the degenerate case. -/
lemma koGraphDegC_size (heta : (0 : ℝ) < (etaq : ℝ)) :
    (koGraphDegC etaq m heta).n
      ≤ (((koDegenerateAt m).n + 1) * (Blowup.scaleC (etaq : ℝ) + 1)) ^ 64 :=
  koGraphAtL_size (P := koDegenerateAt m) (eta := (etaq : ℝ)) (koLQ_eq (koDegenerateAt m) etaq)
    (card_koKernelC_deg etaq m) heta _ _

/-- Soundness transfer for the degenerate case. -/
lemma koGraphDegC_no (heta : (0 : ℝ) < (etaq : ℝ))
    (t : Fin (koGraphDegC etaq m heta).n → Bool) :
    ∃ s : Fin (koDegenerateAt m).n → Bool,
      (koGraphDegC etaq m heta).cutFraction t
        ≤ (koDegenerateAt m).op.cutFraction s + (etaq : ℝ) :=
  koGraphAtL_no (P := koDegenerateAt m) (eta := (etaq : ℝ)) (koLQ_eq (koDegenerateAt m) etaq)
    (card_koKernelC_deg etaq m) (degenerateOpAt_diagFree m) heta (multDegC_eq etaq m) _ _ t

end Branches

/-! ## 9. The combined graph

`koGraphComputable` is the analogue of `UniqueGames.KhotODonnell.koGraph`. It differs in three
ways, all needed for computability:

* the source instance is a `UniqueGames.DKKMS.MultWeightedGame` (a `WeightedBundledGame` has real
  weights, so it has no finite encoding, and `toWeighted` is noncomputable);
* `eps`, `δ` and `eta` are rational;
* the regularization budget is a natural number `c` in the role of `⌈1/koEta ε⌉₊`, with
  `koEtaNat_spec` showing that a suitable `c` exists; `c` is fixed by `ε` before the instance. -/

section Final

variable (Q : DKKMS.MultWeightedGame) (q δ etaq : ℚ) (c : ℕ)
  (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (heta : (0 : ℝ) < (etaq : ℝ))

/-- The Khot–O'Donnell graph of a `MultWeightedGame`, computably: the degenerate graph when the
alphabet `Q.sA` is empty or `Q` is not a unique game, and the blow-up of the Khot–O'Donnell
operator on the regularized outer game otherwise. -/
def koGraphComputable : DKKMS.BundledGraph :=
  if _hsA : Q.sA = 0 then koGraphDegC etaq ⌈1 / δ⌉₊ heta
  else if h : isUniqueGameB Q = true then koGraphMainC Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta h
  else koGraphDegC etaq ⌈1 / δ⌉₊ heta

lemma koGraphComputable_eq_deg_of_sA (hsA : Q.sA = 0) :
    koGraphComputable Q q δ etaq c hq0 hq1 heta = koGraphDegC etaq ⌈1 / δ⌉₊ heta := by
  simp only [koGraphComputable, dite_eq_left hsA]

lemma koGraphComputable_eq_deg_of_not_uniq (hsA : ¬ Q.sA = 0) (hb : ¬ isUniqueGameB Q = true) :
    koGraphComputable Q q δ etaq c hq0 hq1 heta = koGraphDegC etaq ⌈1 / δ⌉₊ heta := by
  simp only [koGraphComputable, dite_eq_right hsA, dite_eq_right hb]

lemma koGraphComputable_eq_main (hsA : ¬ Q.sA = 0) (hb : isUniqueGameB Q = true) :
    koGraphComputable Q q δ etaq c hq0 hq1 heta
      = koGraphMainC Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta hb := by
  simp only [koGraphComputable, dite_eq_right hsA, dite_eq_left hb]

/-! ### Arithmetic of the derived naturals -/

lemma scaleC_ratCast (t : ℚ) : Blowup.scaleC (t : ℝ) = ⌈1 / t⌉₊ := by
  rw [Blowup.scaleC, show ((1 : ℝ) / (t : ℝ)) = (((1 / t : ℚ)) : ℝ) by push_cast; ring,
    natCeil_ratCast]

lemma dupAt_ceil_le : dupAt ⌈1 / δ⌉₊ ≤ 2 + ⌈1 / δ⌉₊ := by
  simp only [dupAt]; omega

/-- The clamped copy count satisfies `1 / dupAt ⌈1/δ⌉₊ ≤ δ`. -/
lemma one_div_dupAt_ceil_le (hδ : (0 : ℝ) < (δ : ℝ)) :
    (1 : ℝ) / ((dupAt ⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ (δ : ℝ) := by
  have hc : ((⌈1 / (δ : ℝ)⌉₊ : ℕ) : ℝ) = ((⌈1 / δ⌉₊ : ℕ) : ℝ) := by
    rw [show ((1 : ℝ) / (δ : ℝ)) = (((1 / δ : ℚ)) : ℝ) by push_cast; ring, natCeil_ratCast]
  have h1 : (1 : ℝ) / (δ : ℝ) ≤ ((⌈1 / (δ : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : ((⌈1 / δ⌉₊ : ℕ) : ℝ) ≤ ((dupAt ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_dupAt (⌈1 / δ⌉₊)
  have h2 : (2 : ℝ) ≤ ((dupAt ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast two_le_dupAt (⌈1 / δ⌉₊)
  rw [hc] at h1
  have h4 : (1 : ℝ) / (δ : ℝ) ≤ ((dupAt ⌈1 / δ⌉₊ : ℕ) : ℝ) := le_trans h1 h3
  rw [div_le_iff₀ hδ] at h4
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma pow64_mono {a b cc : ℕ} (h : a ≤ b) :
    ((a + 1) * (cc + 1)) ^ 64 ≤ ((b + 1) * (cc + 1)) ^ 64 :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 64

/-! ### The three theorems -/

/-- The size bound for `koGraphComputable`: `koGraph_size_explicit`, with the ceilings taken over
`ℚ` (they agree with the real ones by `natCeil_ratCast`). -/
theorem koGraphComputable_size :
    (koGraphComputable Q q δ etaq c hq0 hq1 heta).n
      ≤ (((Q.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Q.sA + 1) * (⌈1 / etaq⌉₊ + 1)) ^ 64 := by
  have hdeg : dupAt ⌈1 / δ⌉₊ ≤ (Q.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Q.sA := by
    have h0 := dupAt_ceil_le δ
    have h1 : 2 + ⌈1 / δ⌉₊ ≤ (Q.nB + 1) * (2 + ⌈1 / δ⌉₊) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (Q.nB + 1) * (2 + ⌈1 / δ⌉₊) ≤ (Q.nB + 1) * (2 + ⌈1 / δ⌉₊) * 2 ^ Q.sA :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  by_cases hsA : Q.sA = 0
  · rw [koGraphComputable_eq_deg_of_sA Q q δ etaq c hq0 hq1 heta hsA]
    refine le_trans (koGraphDegC_size etaq ⌈1 / δ⌉₊ heta) ?_
    rw [scaleC_ratCast]
    exact pow64_mono hdeg
  by_cases hb : isUniqueGameB Q = true
  · rw [koGraphComputable_eq_main Q q δ etaq c hq0 hq1 heta hsA hb]
    refine le_trans (koGraphMainC_size Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta hb) ?_
    rw [scaleC_ratCast]
    refine pow64_mono ?_
    rw [bundledMainC_n, nMainC_card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (dupAt_ceil_le δ))
  · rw [koGraphComputable_eq_deg_of_not_uniq Q q δ etaq c hq0 hq1 heta hsA hb]
    refine le_trans (koGraphDegC_size etaq ⌈1 / δ⌉₊ heta) ?_
    rw [scaleC_ratCast]
    exact pow64_mono hdeg

/-- Completeness of `koGraphComputable`, the analogue of `koGraph_yes`: if `Q` is a unique game
with `Yes (1/2)`, some cut has fraction at least `1/2 + q/9 - δ - etaq`. -/
theorem koGraphComputable_yes (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100)
    (hδ : (0 : ℝ) < (δ : ℝ)) (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ koEta (q : ℝ))
    (h : Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2)) :
    ∃ t : Fin (koGraphComputable Q q δ etaq c hq0 hq1 heta).n → Bool,
      1 / 2 + (q : ℝ) / 9 - (δ : ℝ) - (etaq : ℝ)
        ≤ (koGraphComputable Q q δ etaq c hq0 hq1 heta).cutFraction t := by
  by_cases hsA : Q.sA = 0
  · exact absurd h.2 (not_yes_of_sA_eq_zero_weighted hsA _)
  have hb : isUniqueGameB Q = true := (isUniqueGameB_iff Q).mpr h.1
  rw [koGraphComputable_eq_main Q q δ etaq c hq0 hq1 heta hsA hb]
  have hyes := koNegProbOpComp_yes (Q := Q) (q := q) (c := c) (m := ⌈1 / δ⌉₊) hq0 hq1 hq hq'
    (one_div_dupAt_ceil_le δ hδ) hc h
  rw [koNegProbOpComp_eq_bundledMainC Q q c ⌈1 / δ⌉₊ hq0 hq1 hsA hb] at hyes
  obtain ⟨s, hs⟩ := hyes
  obtain ⟨t, ht⟩ := koGraphMainC_yes Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta hb s
  exact ⟨t, by linarith⟩

/-- Soundness of `koGraphComputable`, the analogue of `koGraph_no`: if `Q` is a unique game with
`No (koGamma q / 2)`, every cut has fraction at most `1/2 + koGoodThreshold q + δ + etaq`. -/
theorem koGraphComputable_no (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) ≤ 1 / 100)
    (hδ : (0 : ℝ) < (δ : ℝ)) (hc : (1 : ℝ) / ((c : ℝ) + 1) ≤ koEta (q : ℝ))
    (h : Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No (koGamma (q : ℝ) / 2))
    (t : Fin (koGraphComputable Q q δ etaq c hq0 hq1 heta).n → Bool) :
    (koGraphComputable Q q δ etaq c hq0 hq1 heta).cutFraction t
      ≤ 1 / 2 + koGoodThreshold (q : ℝ) + (δ : ℝ) + (etaq : ℝ) := by
  have hno := koNegProbOpComp_no (Q := Q) (q := q) (c := c) (m := ⌈1 / δ⌉₊) hq0 hq1 hq hq'
    (one_div_dupAt_ceil_le δ hδ) hc h
  by_cases hsA : Q.sA = 0
  · rw [koNegProbOpComp_eq_degenerate_of_sA (c := c) (m := ⌈1 / δ⌉₊) hq0 hq1 hsA] at hno
    revert t
    rw [koGraphComputable_eq_deg_of_sA Q q δ etaq c hq0 hq1 heta hsA]
    intro t
    obtain ⟨s, hs⟩ := koGraphDegC_no etaq ⌈1 / δ⌉₊ heta t
    have := hno s
    linarith
  have hb : isUniqueGameB Q = true := (isUniqueGameB_iff Q).mpr h.1
  rw [koNegProbOpComp_eq_bundledMainC Q q c ⌈1 / δ⌉₊ hq0 hq1 hsA hb] at hno
  revert t
  rw [koGraphComputable_eq_main Q q δ etaq c hq0 hq1 heta hsA hb]
  intro t
  obtain ⟨s, hs⟩ := koGraphMainC_no Q q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta hb t
  have := hno s
  linarith

end Final

end UniqueGames.KhotODonnell

/-! ## 10. Computability checks

Two separate facts are recorded here.

(a) `koGraphComputable` is a computable definition. None of `koGraphAt`, `koEdgesAt`,
`koKernelC`, `multMainC`, `multDegC`, `koOuterQ`, `koGraphMainC`, `koGraphDegC`,
`koGraphComputable` carries the `noncomputable` keyword, and Lean refuses to compile a `def` whose
body depends on a noncomputable constant unless the keyword is present. (`bundledMainC`,
`koBundledC`, `koKilledC`, `degenerateOpAt`, `koDegenerateAt` and `koNegProbOpComp` are marked
`noncomputable`, necessarily, since a `NegProbOp` has an `ℝ`-valued matrix; they occur only in
statements.)

(b) The pieces evaluate. The `#guard`s below evaluate the blow-up's edge set (`koGraphAt`) at a
small kernel, and the whole source half (`outerAuxOf`, `outerOfAuxC`, `koVertexEquivFinOfV`,
`koMultQ` and `koLQ`/`koKQ`) at the one-edge game `UniqueGames.DKKMS.MultWeightedGame.trivial`.

`koGraphComputable` itself cannot be evaluated on any instance. The blow-up's field has
`2 ^ fieldExp n c` elements, and `fieldExp` is `Θ(n⁸c⁴)` in the exponent: the check below records
`koKQ (nMainC …) 1 = 48` even for the one-edge game, i.e. a field with `2 ^ 48` elements, found by
a search of cost `Θ(8 ^ 48)` (the modulus search of `ComputableField`). This concerns the
constants of the reduction, not computability; `koGraphComputable_size` shows that the vertex
count is polynomial. -/

namespace UniqueGames.KhotODonnell.KoGraphComputableTest

open KhotODonnell KhotODonnell.ComputableField KhotODonnell.ComputableLeaves
open Boolean.QuasirandomField

/-! ### The blow-up half evaluates -/

/-- `GF(4)` with one pattern level. -/
def testKernel : FieldKernel 1 := koFieldKernel 1 2 (by norm_num) (by norm_num)

/-- Two vertices, one unit of mass on each off-diagonal pair. -/
def testMult : Fin 2 × Fin 2 → ℕ := fun p => if p.1 = p.2 then 0 else 1

/-- The indexing of the test kernel's carrier by `Fin`. -/
def testEC : testKernel.Carrier ≃ Fin (Fintype.card testKernel.Carrier) :=
  finCongr (card_koFieldKernel 1 2 (by norm_num) (by norm_num)).symm

#guard (koEdgesAt testKernel testMult).card = 20

/-- The blow-up graph itself, at a small kernel: it evaluates. -/
def testGraph : DKKMS.BundledGraph := koGraphAt testKernel testMult (by decide) testEC

#guard testGraph.n = 8
#guard testGraph.edges.card = 20

/-! ### The source half evaluates -/

/-- The one-edge, one-label game. -/
def Qt : DKKMS.MultWeightedGame := DKKMS.MultWeightedGame.trivial

theorem hQt : isUniqueGameB Qt = true := by decide

#guard srcTotal Qt = 1
#guard srcDeg Qt 0 = 1

-- the vertex count of the main case: `nB · dupAt m · 2 ^ sA = 1 · 2 · 2`
#guard nMainC Qt 0 2 hQt = 4

-- the rounding scale and the field exponent at the unweighting budget `eta = 1`
#guard koLQ (nMainC Qt 0 2 hQt) 1 = 9
#guard koKQ (nMainC Qt 0 2 hQt) 1 = 48

/-! The blow-up multiplicities of the main case: `⌊w · 2 ^ 9⌋ = ⌊512/12⌋ = 42` off the diagonal.
This one `#guard` runs `outerAuxOf`, `outerOfAuxC`, `koVertexEquivFinOfV` and the whole rational
kernel chain of `RationalWeights`. -/
#guard (List.ofFn fun i : Fin (nMainC Qt 0 2 hQt) =>
    List.ofFn fun j : Fin (nMainC Qt 0 2 hQt) => multMainC Qt (1 / 200) 1 0 2 hQt (i, j))
  = [[0, 42, 42, 42], [42, 0, 42, 42], [42, 42, 0, 42], [42, 42, 42, 0]]

/-! ### The degenerate case evaluates -/

#guard koLQ (dupAt 2) 1 = 7

#guard (List.ofFn fun i : Fin (dupAt 2) =>
    List.ofFn fun j : Fin (dupAt 2) => multDegC 1 2 (i, j)) = [[0, 64], [64, 0]]

end UniqueGames.KhotODonnell.KoGraphComputableTest
