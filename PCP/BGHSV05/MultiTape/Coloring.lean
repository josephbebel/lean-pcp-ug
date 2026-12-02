import PCP.BGHSV05.MultiTape.CSP
import PCP.BGHSV05.Coloring.DeBruijnEmbedding
import PCP.BGHSV05.CSP.Universality

/-!
# Multi-tape de Bruijn coloring (BGHSV §4, Lemma 4.7)

This file proves the multi-tape analogue of Lemma 4.7 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, in the form with the strengthened input
condition of `ERRATA.md` E6: the multi-tape recursive CSP of `PCP.BGHSV05.MultiTape.CSP` is
satisfiable if and only if the de Bruijn graph `𝒢_t` has a coloring satisfying the constraints of
`multiL47Coloring` and consistent with the input. A color stores a complete multi-tape triple at
one cell, the per-track shift vector, the gathered eight-tuple, and the blank-channel bit; the
machine is not encoded as a single-tape `BHMachine`. Composing with the algebraic-CSP
constructions gives multi-tape forms of Theorems 6.2 and 6.4.

## Main results

* `multiLemma4_7`: CSP satisfiability is equivalent to `(multiL47Coloring Mach).Accepts'`.
* `multiAccepts_iff_multiAccepts'`: acceptance is equivalent to colorability.
* `multiTheorem6_2`, `multiTheorem6_4`: reductions to the univariate and multivariate algebraic
  CSPs.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- The basic color: the unknowns `𝕋_i(j, r)` of one cell together with the per-track shift
pairs `ℍ_i(j)`. -/
abbrev MultiBasicValue (Q : Type*) (k : ℕ) :=
  MultiConfigTriple TapeAlphabet Q k × (Fin k → Fin 5 × Fin 5)

/-- The color set of the multi-tape Lemma 4.7 coloring: a vertex's own value, the eight-tuple of
basic values in transport through the vertex, and the blank flag. -/
abbrev MultiL47Color (Q : Type*) (k : ℕ) :=
  MultiBasicValue Q k × (Fin 8 → MultiBasicValue Q k) × Bool

/-- Track `0`, the track that holds the input. -/
def multiTrackZero {k : ℕ} [NeZero k] : Fin k :=
  ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩

/-- `MultiConfigTriple Γ Q k` is equivalent to a triple of cells. -/
def multiConfigTripleEquivProd (Γ Q : Type*) (k : ℕ) :
    MultiConfigTriple Γ Q k ≃
      MultiTMCell Γ Q k × MultiTMCell Γ Q k × MultiTMCell Γ Q k where
  toFun c := (c.I, c.M, c.F)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance multiConfigTripleFintype {Q : Type} [Fintype Q] (k : ℕ) :
    Fintype (MultiConfigTriple TapeAlphabet Q k) := by
  classical
  exact Fintype.ofEquiv _ (multiConfigTripleEquivProd TapeAlphabet Q k).symm

/-- The payload leaving a vertex: its own value if `src`, otherwise the entry `x` of the tuple in
transit. -/
def multiSrcVal {Q : Type*} {k : ℕ} (src : Bool) (a : MultiL47Color Q k)
    (x : Fin 8) : MultiBasicValue Q k :=
  if src then a.1 else a.2.1 x

/-- The transport rule, as a condition on the vertex's color `a` and its two successors' colors
`b` (straight) and `c` (flipped). -/
def multiTransportCheck {Q : Type*} {k : ℕ} (tk : TransportKind)
    (a b c : MultiL47Color Q k) : Prop :=
  match tk with
  | .inert => True
  | .low src =>
      (∀ x, (b.2.1 x) = multiSrcVal src a x) ∧
        ((c.2.1 0).2 = (multiSrcVal src a 0).2)
  | .high src => ∀ x, b.2.1 x = multiSrcVal src a x
  | .block src s bit =>
      ∀ x : Fin 8, x.val.testBit s.val = bit →
        b.2.1 x = multiSrcVal src a x ∧ c.2.1 x = multiSrcVal src a x

/-- The arrival check (Items 3–7 of the multi-tape Lemma 4.6) on a vertex's own color: the root
positions check the initial and accepting configurations cell by cell, internal-node vertices check
`ψ_0`/`ψ_1` and `ψ_2` against the gathered tuple, and leaf vertices check `ψ_3`. -/
def multiArrivalCheck {Q : Type*} {k : ℕ} [NeZero k] (Mach : MultiBHMachine Q k)
    (ak : ArrivalKind) (a : MultiL47Color Q k) : Prop :=
  match ak with
  | .inert => True
  | .root pos =>
      if pos.val = 0 then
        (∀ track, a.1.1.I track = (none, none)) ∧
          (∀ track, (a.1.1.F track).2 = none ∨
            (a.1.1.F track).2 = some Mach.qAccept)
      else if pos.val = 1 then
        (∀ track, a.1.1.I track = (none, some Mach.qStart)) ∧
          (∀ track, (a.1.1.F track).2 = none ∨
            (a.1.1.F track).2 = some Mach.qAccept)
      else
        (∀ track,
          (a.1.1.I track).2 = none ∧
            (track ≠ multiTrackZero (k := k) → (a.1.1.I track).1 = none)) ∧
          (∀ track, (a.1.1.F track).2 = none ∨
            (a.1.1.F track).2 = some Mach.qAccept)
  | .node tau cc =>
      (∀ x : Fin 8, (a.2.1 x).2 = (a.2.1 0).2) ∧
        (match tau with
        | true =>
            multiPsi1 (fun h : Fin 5 => (a.2.1 (blockIdx cc h)).1)
              a.1.1 (a.2.1 0).2
        | false =>
            multiPsi0 (fun h : Fin 5 => (a.2.1 (blockIdx cc h)).1)
              a.1.1 (a.2.1 0).2) ∧
        (∀ x : Fin 8, multiPsi2 (a.2.1 x).1 (a.2.1 0).2 x.val)
  | .leaf => multiPsi3 Mach.M (fun x : Fin 8 => (a.2.1 x).1)

/-- The blank flag's transport rule along the increment route; the blank status is read from the
symbol on track `0`. -/
def multiBlankTransCheck {Q : Type} {k : ℕ} [NeZero k] (src : Bool) (br : Option Bool)
    (a b c : MultiL47Color Q k) : Prop :=
  match br with
  | none => True
  | some β =>
      (match β with | true => c.2.2 | false => b.2.2) =
        (match src with
        | true => (a.1.1.I ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).1.isNone
        | false => a.2.2)

/-- The blank-monotonicity check: if the flag is set, the gathered cell `d` is blank with no head
on track `0`. -/
def multiBlankFinalCheck {Q : Type} {k : ℕ} [NeZero k] (bc : Option (Fin 8))
    (a : MultiL47Color Q k) : Prop :=
  match bc with
  | none => True
  | some d =>
      a.2.2 → (a.2.1 d).1.I ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ = (none, none)

/-- The full coloring constraint at a vertex of type `vt`: transport, arrival, and the two blank
checks. -/
def multiL47Check {Q : Type} {k : ℕ} [NeZero k] (Mach : MultiBHMachine Q k)
    (vt : L47VType) (a b c : MultiL47Color Q k) : Prop :=
  multiTransportCheck vt.transport a b c ∧
    multiArrivalCheck Mach vt.arrival a ∧
    multiBlankTransCheck vt.blankSrc vt.blankBranch a b c ∧
    multiBlankFinalCheck vt.blankCheck a

/-- The extraction function: the input symbol on track `0` of a vertex's own `I`-cell, when that
cell carries no state marker. -/
def multiL47Extract {Q : Type*} {k : ℕ} [NeZero k] (col : MultiL47Color Q k) : Option Bool :=
  if (col.1.1.I ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).2.isNone then
    (col.1.1.I ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).1
  else none

/-- The multi-tape Lemma 4.7 coloring problem: the fixed finite parameters (colors, extraction,
vertex types, constraint, type assignment) built from `Mach`. Only the constraint depends on the
machine. -/
def multiL47Coloring {Q : Type} {k : ℕ} [Fintype Q] [NeZero k]
    (Mach : MultiBHMachine Q k) : GeneralizedDeBruijnGraphColoring where
  Color := MultiL47Color Q k
  extract := multiL47Extract
  VType := L47VType
  colorConstraint vt a b c := constraintBool (multiL47Check Mach vt a b c)
  vType := vTypeOf

@[simp] lemma multiL47Coloring_colorConstraint_eq_false_iff {Q : Type} {k : ℕ}
    [Fintype Q] [NeZero k] (Mach : MultiBHMachine Q k) (vt : L47VType)
    (a b c : MultiL47Color Q k) :
    (multiL47Coloring Mach).colorConstraint vt a b c = false ↔
      multiL47Check Mach vt a b c :=
  constraintBool_eq_false_iff _

/-! ## The forward coloring -/

section Forward

variable {Q : Type} {k : ℕ} [NeZero k]
variable (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
  (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5)

/-- The own value `(𝕋_i(j, r), ℍ_i(j))` with which a layer-`(i,0)` vertex is colored. -/
def multiOwnVal (t i : ℕ) (w : Fin (t + 3) → Bool) : MultiBasicValue Q k :=
  (𝕋 i (jOf t i w) (kOf t i w), ℍ i (jOf t i w))

/-- The forward direction's color of the vertex `w` of layer `L`. -/
def multiFwdColor (t L : ℕ) (w : Fin (t + 3) → Bool) : MultiL47Color Q k :=
  (multiOwnVal 𝕋 ℍ t (L / (t + 3)) w,
    (fun b : Fin 8 =>
      multiOwnVal 𝕋 ℍ t (transLev t L)
        (mixBits w (t - transLev t L) (transStage t L) b.val)),
    ((𝕋 0 0 (srcNum L (bitField w 0 (t + 3)))).I (multiTrackZero (k := k))).1.isNone)

/-- The forward direction's coloring of `𝒢_t`, built from a CSP assignment `(𝕋, ℍ)`. -/
def multiFwdColoring (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    MultiL47Color Q k :=
  multiFwdColor 𝕋 ℍ t v.layer.val v.bits

lemma multiFwdColoring_succ0 (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer.val + 1 < (t + 3) ^ 2) :
    multiFwdColoring 𝕋 ℍ t (deBruijnSucc0 v) =
      multiFwdColor 𝕋 ℍ t (v.layer.val + 1) v.bits := by
  show multiFwdColor 𝕋 ℍ t ((v.layer + 1 : Fin ((t + 3) ^ 2)) : ℕ) v.bits = _
  rw [layer_val_add_one_of_lt v.layer h]

lemma multiFwdColoring_succ1 (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (h : v.layer.val + 1 < (t + 3) ^ 2) (q : Fin (t + 3))
    (hq : (q : ℕ) = v.layer.val % (t + 3)) :
    multiFwdColoring 𝕋 ℍ t (deBruijnSucc1 v) =
      multiFwdColor 𝕋 ℍ t (v.layer.val + 1) (flipBit v.bits q) := by
  have hb : (deBruijnSucc1 v).bits = flipBit v.bits q := by
    show flipBit v.bits (deBruijnFlipIndex v.layer) = flipBit v.bits q
    exact congrArg (flipBit v.bits) (Fin.ext hq.symm)
  show multiFwdColor 𝕋 ℍ t ((v.layer + 1 : Fin ((t + 3) ^ 2)) : ℕ) _ = _
  rw [layer_val_add_one_of_lt v.layer h, hb]

lemma multiFwdColor_trans_succ (t i i' : ℕ) (hi' : i' < t + 3)
    (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (multiFwdColor 𝕋 ℍ t (layerNum t i i' + 1) w).2.1 x =
      multiOwnVal 𝕋 ℍ t i
        (mixBits w (t - i) (stageOf t i (i' + 1)) x.val) := by
  show multiOwnVal 𝕋 ℍ t (transLev t (layerNum t i i' + 1))
    (mixBits w (t - transLev t (layerNum t i i' + 1))
      (transStage t (layerNum t i i' + 1)) x.val) = _
  rw [transLev_layerNum_succ hi', transStage_layerNum_succ hi']

lemma multiFwdColor_srcVal (t i i' : ℕ) (hi' : i' < t + 3)
    (w : Fin (t + 3) → Bool) (x : Fin 8) :
    multiSrcVal (decide (i' = 0)) (multiFwdColor 𝕋 ℍ t (layerNum t i i') w) x =
      multiOwnVal 𝕋 ℍ t i (mixBits w (t - i) (stageOf t i i') x.val) := by
  by_cases h : i' = 0
  · subst h
    rw [show (decide (0 = 0)) = true from rfl]
    show multiOwnVal 𝕋 ℍ t (layerNum t i 0 / (t + 3)) w = _
    rw [layerNum_div (by omega), stageOf_zero, mixBits_zero]
  · rw [show (decide (i' = 0)) = false from decide_eq_false h]
    show multiOwnVal 𝕋 ℍ t (transLev t (layerNum t i i'))
      (mixBits w (t - transLev t (layerNum t i i'))
        (transStage t (layerNum t i i')) x.val) = _
    rw [transLev_layerNum hi' (by omega), transStage_layerNum hi' (by omega)]

omit [NeZero k] in
lemma multiOwnVal_snd_flipBit (t i : ℕ) (w : Fin (t + 3) → Bool) (q : Fin (t + 3))
    (hq : (q : ℕ) < t - i + 3) :
    (multiOwnVal 𝕋 ℍ t i (flipBit w q)).2 = (multiOwnVal 𝕋 ℍ t i w).2 := by
  show ℍ i (jOf t i (flipBit w q)) = ℍ i (jOf t i w)
  rw [show jOf t i (flipBit w q) = jOf t i w from
    bitField_flipBit_of_outside w q (t - i + 3) i (Or.inl hq)]

lemma multiFwd_transport (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    multiTransportCheck (vTypeOf t v).transport (multiFwdColoring 𝕋 ℍ t v)
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc0 v))
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_transport_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hit : i ≤ t
  swap
  · rw [ite_eq_right hit]
    trivial
  rw [ite_eq_left hit]
  have hsucclt : v.layer.val + 1 < (t + 3) ^ 2 := by
    rw [hL]
    exact layerNum_succ_lt hit hi'lt
  rw [multiFwdColoring_succ0 𝕋 ℍ t v hsucclt,
    multiFwdColoring_succ1 𝕋 ℍ t v hsucclt ⟨i', by omega⟩
      (by rw [hL, layerNum_mod hi'lt])]
  show multiTransportCheck (transportOf t i i' v.bits)
    (multiFwdColor 𝕋 ℍ t v.layer.val v.bits) _ _
  rw [hL]
  set w := v.bits with hw
  unfold transportOf
  by_cases h1 : i' < t - i
  · rw [dite_eq_left h1]
    refine ⟨fun x => ?_, ?_⟩
    · rw [multiFwdColor_trans_succ 𝕋 ℍ t i i' hi'lt,
        multiFwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_lt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := i') (by omega)]
    · rw [multiFwdColor_trans_succ 𝕋 ℍ t i i' hi'lt,
        multiFwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_lt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := i') (by omega),
        mixBits_zero, mixBits_zero]
      exact multiOwnVal_snd_flipBit 𝕋 ℍ t i w ⟨i', by omega⟩ (by simp; omega)
  · rw [dite_eq_right h1]
    by_cases h2 : i' ≤ t - i + 2
    · rw [dite_eq_left h2]
      intro x hx
      have hb1 : t - i ≤ i' := by omega
      have hstage : stageOf t i i' = i' - (t - i) :=
        stageOf_of_mem hb1 h2
      have hstage' : stageOf t i (i' + 1) = (i' - (t - i)) + 1 := by
        have hs := stageOf_of_pos (t := t) (i := i) (s := i' + 1) (by omega)
        omega
      have hx' : (x : ℕ).testBit (i' - (t - i)) =
          decide (bitAt w i' = 1) := hx
      have hagree : mixBits w (t - i) ((i' - (t - i)) + 1) x.val =
          mixBits w (t - i) (i' - (t - i)) x.val := by
        refine mixBits_succ_of_agree w (t - i) (i' - (t - i)) x.val (fun hq => ?_)
        have hfin : (⟨t - i + (i' - (t - i)), hq⟩ : Fin (t + 3)) =
            ⟨i', show i' < t + 3 by omega⟩ :=
          Fin.ext (show t - i + (i' - (t - i)) = i' from by omega)
        rw [hfin, hx', bitAt_of_lt w (show i' < t + 3 by omega)]
        cases hb : w ⟨i', show i' < t + 3 by omega⟩ <;> simp
      constructor
      · rw [multiFwdColor_trans_succ 𝕋 ℍ t i i' hi'lt,
          multiFwdColor_srcVal 𝕋 ℍ t i i' hi'lt, hstage, hstage', hagree]
      · rw [multiFwdColor_trans_succ 𝕋 ℍ t i i' hi'lt,
          multiFwdColor_srcVal 𝕋 ℍ t i i' hi'lt, hstage, hstage',
          mixBits_flipBit_inside w ⟨i', by omega⟩
            (t - i) ((i' - (t - i)) + 1) x.val
            (by simp; omega) (by simp; omega), hagree]
    · rw [dite_eq_right h2]
      intro x
      rw [multiFwdColor_trans_succ 𝕋 ℍ t i i' hi'lt,
        multiFwdColor_srcVal 𝕋 ℍ t i i' hi'lt,
        stageOf_of_gt (t := t) (i := i) (s := i' + 1) (by omega),
        stageOf_of_gt (t := t) (i := i) (s := i') (by omega)]

lemma multiFwdColor_own_zero (t i : ℕ) (w : Fin (t + 3) → Bool) :
    (multiFwdColor 𝕋 ℍ t (layerNum t i 0) w).1 = multiOwnVal 𝕋 ℍ t i w := by
  show multiOwnVal 𝕋 ℍ t (layerNum t i 0 / (t + 3)) w = _
  rw [layerNum_div (by omega)]

lemma multiFwdColor_trans_zero (t i : ℕ) (hi : 1 ≤ i)
    (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (multiFwdColor 𝕋 ℍ t (layerNum t i 0) w).2.1 x =
      multiOwnVal 𝕋 ℍ t (i - 1)
        (mixBits w (t - (i - 1)) 3 x.val) := by
  show multiOwnVal 𝕋 ℍ t (transLev t (layerNum t i 0))
    (mixBits w (t - transLev t (layerNum t i 0))
      (transStage t (layerNum t i 0)) x.val) = _
  rw [transLev_layerNum_zero hi, transStage_layerNum_zero hi]

omit [NeZero k] in
lemma multiOwnVal_mixBits (t p : ℕ) (w : Fin (t + 3) → Bool)
    (x : ℕ) (hx : x < 8) :
    multiOwnVal 𝕋 ℍ t p (mixBits w (t - p) 3 x) =
      (𝕋 p (jOf t p w)
        (bitField w 0 (t - p) + 2 ^ (t - p) * x), ℍ p (jOf t p w)) := by
  have hj : jOf t p (mixBits w (t - p) 3 x) = jOf t p w :=
    bitField_mixBits_of_outside w (t - p) 3 x (t - p + 3) p (Or.inr (by omega))
  have hk : kOf t p (mixBits w (t - p) 3 x) =
      bitField w 0 (t - p) + 2 ^ (t - p) * x := by
    show bitField (mixBits w (t - p) 3 x) 0 (t - p + 3) = _
    rw [bitField_split,
      bitField_mixBits_of_outside w (t - p) 3 x 0 (t - p) (Or.inl (by omega)),
      show (0 : ℕ) + (t - p) = t - p from by omega,
      bitField_mixBits_window w (t - p) 3 x (by omega),
      show x % 2 ^ 3 = x from Nat.mod_eq_of_lt (by norm_num; omega)]
  show (𝕋 p (jOf t p _) (kOf t p _), ℍ p (jOf t p _)) = _
  rw [hj, hk]

lemma multiFwd_arrival (Mach : MultiBHMachine Q k) (t K : ℕ) (y : Fin K → Bool)
    (h : MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
      Mach K y t 𝕋 ℍ)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    multiArrivalCheck Mach (vTypeOf t v).arrival (multiFwdColoring 𝕋 ℍ t v) := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := h
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_arrival_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hi'0 : i' = 0
  swap
  · rw [show arrivalOf t i i' v.bits = ArrivalKind.inert from by
      unfold arrivalOf
      rw [ite_eq_left hi'0]]
    trivial
  subst hi'0
  rw [show multiFwdColoring 𝕋 ℍ t v =
      multiFwdColor 𝕋 ℍ t (layerNum t i 0) v.bits from by
        show multiFwdColor 𝕋 ℍ t v.layer.val v.bits = _
        rw [hL]]
  set w := v.bits with hw
  unfold arrivalOf
  rw [ite_eq_right (by simp)]
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl]
    have hn : bitField w 0 (t + 3) < 8 * 2 ^ t := by
      have h1 := bitField_lt w 0 (t + 3)
      have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
      omega
    have hown : (multiFwdColor 𝕋 ℍ t (layerNum t 0 0) w).1.1 =
        𝕋 0 0 (bitField w 0 (t + 3)) := by
      rw [multiFwdColor_own_zero]
      rfl
    have hI := h3 ⟨bitField w 0 (t + 3), hn⟩
    have hinit : (𝕋 0 0 (bitField w 0 (t + 3))).I =
        fun j => multiInitialConfig k K y Mach.qStart t
          ⟨bitField w 0 (t + 3), hn⟩ j := hI
    have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
    by_cases hp1 : bitField w 0 (t + 3) < 2 ^ (t + 1)
    · rw [show rootPos t w = 0 from by unfold rootPos; rw [ite_eq_left hp1]]
      have hlt : ¬ 2 * 2 ^ t < bitField w 0 (t + 3) := by omega
      have hne : bitField w 0 (t + 3) ≠ 2 * 2 ^ t := by omega
      refine ⟨?_, ?_⟩
      · intro track
        rw [hown, hinit]
        simp [multiInitialConfig, hlt, hne]
      · intro track
        rw [hown]
        exact h4 ⟨bitField w 0 (t + 3), hn⟩ track
    by_cases hp2 : bitField w 0 (t + 3) = 2 ^ (t + 1)
    · rw [show rootPos t w = 1 from by
        unfold rootPos
        rw [ite_eq_right hp1, ite_eq_left hp2]]
      refine ⟨?_, ?_⟩
      · intro track
        rw [hown, hinit]
        simp [multiInitialConfig, hp2, h2t]
      · intro track
        rw [hown, show bitField w 0 (t + 3) = 2 * 2 ^ t from by omega]
        exact h4 ⟨2 * 2 ^ t, two_mul_two_pow_lt t⟩ track
    · rw [show rootPos t w = 2 from by
        unfold rootPos
        rw [ite_eq_right hp1, ite_eq_right hp2]]
      have hgt : 2 * 2 ^ t < bitField w 0 (t + 3) := by omega
      have hne2 : bitField w 0 (t + 3) ≠ 2 * 2 ^ t := by omega
      refine ⟨?_, ?_⟩
      · intro track
        refine ⟨?_, ?_⟩
        · rw [hown, hinit]
          simp [multiInitialConfig, hgt, hne2]
        · intro htrack
          have htrack0 : track ≠ 0 := by
            intro hzero
            apply htrack
            apply Fin.ext
            simpa [multiTrackZero] using congrArg Fin.val hzero
          rw [hown, hinit]
          simp [multiInitialConfig, hgt, hne2, htrack0]
      · intro track
        rw [hown]
        exact h4 ⟨bitField w 0 (t + 3), hn⟩ track
  rw [ite_eq_right hi0]
  by_cases hit : i ≤ t
  · rw [ite_eq_left hit]
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have hpt : p < t := by omega
    have htrans : ∀ x : Fin 8, (multiFwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).2.1 x =
        (𝕋 p (jOf t p w)
          (bitField w 0 (t - p) + 2 ^ (t - p) * x.val),
          ℍ p (jOf t p w)) := by
      intro x
      rw [multiFwdColor_trans_zero 𝕋 ℍ t (p + 1) (by omega) w x,
        Nat.add_sub_cancel, multiOwnVal_mixBits 𝕋 ℍ t p w x.val x.isLt]
    have hjsplit : jOf t (p + 1) w =
        bitAt w (t - (p + 1) + 3) + 2 * jOf t p w := by
      have hs := bitField_split w (t - (p + 1) + 3) 1 p
      rw [show 1 + p = p + 1 from by omega, bitField_one,
        show t - (p + 1) + 3 + 1 = t - p + 3 from by omega] at hs
      show bitField w (t - (p + 1) + 3) (p + 1) = _
      rw [hs]
      show _ = bitAt w (t - (p + 1) + 3) + 2 * bitField w (t - p + 3) p
      ring
    have hksplit : kOf t (p + 1) w =
        bitField w 0 (t - p) + 2 ^ (t - p) *
          bitField w (t - (p + 1) + 1) 2 := by
      have hs := bitField_split w 0 (t - p) 2
      rw [show (0 : ℕ) + (t - p) = t - (p + 1) + 1 from by omega] at hs
      show bitField w 0 (t - (p + 1) + 3) = _
      rw [show t - (p + 1) + 3 = (t - p) + 2 from by omega, hs]
    have hkbound : kOf t (p + 1) w < 4 * 2 ^ (t - p) := by
      have h1 := kOf_lt t (p + 1) w
      have h2 : (2 : ℕ) ^ (t - (p + 1) + 3) = 4 * 2 ^ (t - p) := by
        rw [show t - (p + 1) + 3 = (t - p) + 2 from by omega]
        ring
      omega
    have hrec := h5 p hpt (jOf t p w) (jOf_lt t p w)
      (kOf t (p + 1) w) hkbound
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [htrans x, htrans 0]
    · have hfun :
          (fun hh : Fin 5 =>
            ((multiFwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).2.1
              (blockIdx ⟨bitField w (t - (p + 1) + 1) 2,
                bitField_lt _ _ _⟩ hh)).1) =
          (fun hh : Fin 5 =>
            𝕋 p (jOf t p w)
              (kOf t (p + 1) w + hh.val * 2 ^ (t - p))) := by
        funext hh
        rw [htrans, hksplit]
        show 𝕋 p (jOf t p w) (bitField w 0 (t - p) +
          2 ^ (t - p) * (bitField w (t - (p + 1) + 1) 2 + hh.val)) = _
        ring_nf
      have hbnd := bitAt_le_one w (t - (p + 1) + 3)
      by_cases htau : bitAt w (t - (p + 1) + 3) = 1
      · rw [show decide (bitAt w (t - (p + 1) + 3) = 1) = true from
          decide_eq_true htau]
        show multiPsi1 _ _ _
        rw [hfun, htrans 0,
          show (multiFwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).1.1 =
              𝕋 (p + 1) (2 * jOf t p w + 1) (kOf t (p + 1) w) from by
            rw [multiFwdColor_own_zero]
            show 𝕋 (p + 1) (jOf t (p + 1) w) (kOf t (p + 1) w) = _
            rw [hjsplit, htau]
            ring_nf]
        exact hrec.2
      · rw [show decide (bitAt w (t - (p + 1) + 3) = 1) = false from
          decide_eq_false htau]
        show multiPsi0 _ _ _
        rw [hfun, htrans 0,
          show (multiFwdColor 𝕋 ℍ t (layerNum t (p + 1) 0) w).1.1 =
              𝕋 (p + 1) (2 * jOf t p w) (kOf t (p + 1) w) from by
            rw [multiFwdColor_own_zero]
            show 𝕋 (p + 1) (jOf t (p + 1) w) (kOf t (p + 1) w) = _
            rw [hjsplit, show bitAt w (t - (p + 1) + 3) = 0 from by omega]
            ring_nf]
        exact hrec.1
    · intro x
      have hkx : bitField w 0 (t - p) + 2 ^ (t - p) * x.val <
          8 * 2 ^ (t - p) := by
        have h1 := bitField_lt w 0 (t - p)
        have h2 : x.val ≤ 7 := by have := x.isLt; omega
        have h3 : 2 ^ (t - p) * x.val ≤ 2 ^ (t - p) * 7 := by gcongr
        omega
      have hunc := h6 p hpt (jOf t p w) (jOf_lt t p w) _ hkx
      rw [show (bitField w 0 (t - p) + 2 ^ (t - p) * x.val) /
          2 ^ (t - p) = x.val from by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (bitField_lt w 0 (t - p))]
        omega] at hunc
      rw [htrans x, htrans 0]
      exact hunc
  rw [ite_eq_right hit]
  by_cases hit1 : i = t + 1
  · rw [ite_eq_left hit1]
    subst hit1
    have htrans : ∀ x : Fin 8,
        (multiFwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x =
          (𝕋 t (jOf t t w) x.val, ℍ t (jOf t t w)) := by
      intro x
      rw [multiFwdColor_trans_zero 𝕋 ℍ t (t + 1) (by omega) w x,
        Nat.add_sub_cancel, multiOwnVal_mixBits 𝕋 ℍ t t w x.val x.isLt,
        Nat.sub_self]
      simp
    show multiPsi3 Mach.M
      (fun x : Fin 8 => ((multiFwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x).1)
    rw [show (fun x : Fin 8 =>
        ((multiFwdColor 𝕋 ℍ t (layerNum t (t + 1) 0) w).2.1 x).1) =
        (fun x : Fin 8 => 𝕋 t (jOf t t w) x.val) from
          funext fun x => by rw [htrans x]]
    exact h7 (jOf t t w) (jOf_lt t t w)
  · rw [ite_eq_right hit1]
    trivial

lemma multiFwd_blankTrans (t : ℕ) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    multiBlankTransCheck (vTypeOf t v).blankSrc (vTypeOf t v).blankBranch
      (multiFwdColoring 𝕋 ℍ t v)
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc0 v))
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_blankBranch_eq, hL, layerNum_div hi'lt, layerNum_mod hi'lt]
  by_cases hi0 : i = 0
  swap
  · rw [ite_eq_right hi0]
    trivial
  subst hi0
  rw [ite_eq_left rfl, vTypeOf_blankSrc_eq, hL, layerNum_mod hi'lt]
  have hL0 : v.layer.val = i' := by
    rw [hL]
    unfold layerNum
    omega
  have hsucclt : v.layer.val + 1 < (t + 3) ^ 2 := by
    rw [hL]
    exact layerNum_succ_lt (by omega) hi'lt
  rw [multiFwdColoring_succ0 𝕋 ℍ t v hsucclt,
    multiFwdColoring_succ1 𝕋 ℍ t v hsucclt ⟨i', hi'lt⟩
      (by rw [hL, layerNum_mod hi'lt]),
    show multiFwdColoring 𝕋 ℍ t v =
      multiFwdColor 𝕋 ℍ t i' v.bits from by
        show multiFwdColor 𝕋 ℍ t v.layer.val v.bits = _
        rw [hL0], hL0]
  set w := v.bits with hw
  by_cases hb : bitField w 0 i' = 0
  · rw [show decide (bitField w 0 i' = 0) = true from decide_eq_true hb]
    show ((𝕋 0 0
      (srcNum (i' + 1) (bitField (flipBit w ⟨i', hi'lt⟩) 0 (t + 3)))).I
        (multiTrackZero (k := k))).1.isNone = _
    rw [srcNum_step_flip t i' hi'lt w hb]
    by_cases hz : i' = 0
    · subst hz
      rw [show decide (0 = 0) = true from rfl]
      show ((𝕋 0 0 (srcNum 0 (bitField w 0 (t + 3)))).I
          (multiTrackZero (k := k))).1.isNone =
        ((multiFwdColor 𝕋 ℍ t 0 w).1.1.I (multiTrackZero (k := k))).1.isNone
      rw [show (multiFwdColor 𝕋 ℍ t 0 w).1.1 =
          𝕋 0 0 (bitField w 0 (t + 3)) from by
            show (multiOwnVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
            rw [Nat.zero_div]
            rfl,
        show srcNum 0 (bitField w 0 (t + 3)) = bitField w 0 (t + 3) from by
          unfold srcNum
          rw [pow_zero, Nat.mod_one, ite_eq_left rfl]
          omega]
    · rw [show decide (i' = 0) = false from decide_eq_false hz]
      rfl
  · rw [show decide (bitField w 0 i' = 0) = false from decide_eq_false hb]
    show ((𝕋 0 0
      (srcNum (i' + 1) (bitField w 0 (t + 3)))).I
        (multiTrackZero (k := k))).1.isNone = _
    rw [srcNum_step_straight t i' (by omega) w hb (by omega)]
    by_cases hz : i' = 0
    · exact absurd (by rw [hz]; rfl) hb
    · rw [show decide (i' = 0) = false from decide_eq_false hz]
      rfl

lemma multiInputSymbol_step_none {K : ℕ} (y : Fin K → Bool) (m : ℕ)
    (h : inputSymbol K y m = none) : inputSymbol K y (m + 1) = none := by
  exact inputSymbol_step_none y m h

lemma multiFwd_blankFinal (Mach : MultiBHMachine Q k) (t K : ℕ) (y : Fin K → Bool)
    (h3 : MultiCSPInitial K y Mach.qStart t 𝕋)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    multiBlankFinalCheck (vTypeOf t v).blankCheck
      (multiFwdColoring 𝕋 ℍ t v) := by
  obtain ⟨i, i', hi'lt, hL⟩ := exists_layerPair t v
  rw [vTypeOf_blankCheck_eq]
  by_cases hc : v.layer.val / (t + 3) = 1 ∧
      v.layer.val % (t + 3) = 0 ∧
        2 ^ (t + 1) + 2 ≤ bitField v.bits 0 (t + 3)
  swap
  · rw [ite_eq_right hc]
    trivial
  rw [ite_eq_left hc]
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hLval : v.layer.val = layerNum t 1 0 := by
    rw [hL, layerNum_div hi'lt] at hc1
    rw [hL, layerNum_mod hi'lt] at hc2
    rw [hL, hc1, hc2]
  set w := v.bits with hw
  have hcol : multiFwdColoring 𝕋 ℍ t v =
      multiFwdColor 𝕋 ℍ t (layerNum t 1 0) w := by
    show multiFwdColor 𝕋 ℍ t v.layer.val w = _
    rw [hLval]
  rw [hcol]
  have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
  have hn8 : bitField w 0 (t + 3) < 8 * 2 ^ t := by
    have h1 := bitField_lt w 0 (t + 3)
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  have hflag : (multiFwdColor 𝕋 ℍ t (layerNum t 1 0) w).2.2 =
      ((𝕋 0 0 (bitField w 0 (t + 3) - 1)).I
        (multiTrackZero (k := k))).1.isNone := by
    show ((𝕋 0 0
      (srcNum (layerNum t 1 0) (bitField w 0 (t + 3)))).I
        (multiTrackZero (k := k))).1.isNone = _
    rw [show srcNum (layerNum t 1 0) (bitField w 0 (t + 3)) =
        bitField w 0 (t + 3) - 1 from by
      unfold srcNum layerNum
      rw [ite_eq_right (by
        rw [show 1 * (t + 3) + 0 = t + 3 from by ring,
          Nat.mod_eq_of_lt (bitField_lt w 0 (t + 3))]
        omega)]]
  have hcell : ((multiFwdColor 𝕋 ℍ t (layerNum t 1 0) w).2.1
      ⟨bitField w t 3, bitField_lt _ _ _⟩).1.I (multiTrackZero (k := k)) =
      (𝕋 0 0 (bitField w 0 (t + 3))).I (multiTrackZero (k := k)) := by
    rw [multiFwdColor_trans_zero 𝕋 ℍ t 1 (by omega) w
      ⟨bitField w t 3, bitField_lt _ _ _⟩]
    show (multiOwnVal 𝕋 ℍ t 0
      (mixBits w (t - 0) 3 (bitField w t 3))).1.I (multiTrackZero (k := k)) = _
    rw [show t - 0 = t from by omega, mixBits_self]
    rfl
  intro hblank
  change ((multiFwdColor 𝕋 ℍ t (layerNum t 1 0) w).2.1
      ⟨bitField w t 3, bitField_lt _ _ _⟩).1.I (multiTrackZero (k := k)) = (none, none)
  rw [hcell]
  rw [hflag] at hblank
  have hI1 := h3 ⟨bitField w 0 (t + 3) - 1, by omega⟩
  have hI2 := h3 ⟨bitField w 0 (t + 3), hn8⟩
  have hzero : multiTrackZero (k := k) = 0 := by
    apply Fin.ext
    rfl
  have hprev : 2 * 2 ^ t < bitField w 0 (t + 3) - 1 := by omega
  have hcur : 2 * 2 ^ t < bitField w 0 (t + 3) := by omega
  have hnecur : bitField w 0 (t + 3) ≠ 2 * 2 ^ t := by omega
  have hfst1 : ((𝕋 0 0 (bitField w 0 (t + 3) - 1)).I
      (multiTrackZero (k := k))).1 =
      inputSymbol K y (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) := by
    have hI1' := congrFun hI1 (multiTrackZero (k := k))
    simpa [multiInitialConfig, h2t, hprev, hzero] using congrArg Prod.fst hI1'
  have hfst2 : ((𝕋 0 0 (bitField w 0 (t + 3))).I
      (multiTrackZero (k := k))).1 =
      inputSymbol K y (bitField w 0 (t + 3) - 2 * 2 ^ t - 1) := by
    have hI2' := congrFun hI2 (multiTrackZero (k := k))
    simpa [multiInitialConfig, h2t, hcur, hnecur, hzero] using congrArg Prod.fst hI2'
  have hcell2 : (𝕋 0 0 (bitField w 0 (t + 3))).I
      (multiTrackZero (k := k)) =
      (inputSymbol K y (bitField w 0 (t + 3) - 2 * 2 ^ t - 1), none) := by
    have hI2' := congrFun hI2 (multiTrackZero (k := k))
    rw [hzero] at hI2'
    rw [multiInitialConfig] at hI2'
    rw [ite_eq_right hnecur] at hI2'
    simpa [hzero, hcur] using hI2'
  have hnone : inputSymbol K y
      (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) = none := by
    revert hblank
    rw [hfst1]
    cases hs : inputSymbol K y
        (bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1) <;> simp
  have hnext := multiInputSymbol_step_none y _ hnone
  have hcurrent : inputSymbol K y
      (bitField w 0 (t + 3) - 2 * 2 ^ t - 1) = none := by
    have hidx : bitField w 0 (t + 3) - 1 - 2 * 2 ^ t - 1 + 1 =
        bitField w 0 (t + 3) - 2 * 2 ^ t - 1 := by
      omega
    rw [← hidx]
    exact hnext
  rw [hcell2, hcurrent]

/-- The forward coloring built from a satisfying assignment of the CSP satisfies every coloring
constraint. -/
theorem multiFwd_satisfiesColoringConstraints (Mach : MultiBHMachine Q k) [Fintype Q]
    (t K : ℕ) (y : Fin K → Bool)
    (h : MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
      Mach K y t 𝕋 ℍ) :
    (multiL47Coloring Mach).SatisfiesColoringConstraints t
      (multiFwdColoring 𝕋 ℍ t) := by
  intro v
  have hcheck : multiL47Check Mach (vTypeOf t v) (multiFwdColoring 𝕋 ℍ t v)
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc0 v))
      (multiFwdColoring 𝕋 ℍ t (deBruijnSucc1 v)) :=
    ⟨multiFwd_transport 𝕋 ℍ t v, multiFwd_arrival 𝕋 ℍ Mach t K y h v,
      multiFwd_blankTrans 𝕋 ℍ t v, multiFwd_blankFinal 𝕋 ℍ Mach t K y h.1 v⟩
  exact (constraintBool_eq_false_iff _).mpr hcheck

/-- The forward coloring is consistent with the input `y` (Definition 4.3, condition (2)). -/
theorem multiFwd_consistentWithInput (Mach : MultiBHMachine Q k) [Fintype Q]
    (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t)
    (h3 : MultiCSPInitial K y Mach.qStart t 𝕋) :
    (multiL47Coloring Mach).ConsistentWithInput t K y
      (multiFwdColoring 𝕋 ℍ t) := by
  intro idx
  have hidx : idx.val < K := idx.isLt
  have hm8 : 2 * 2 ^ t + 1 + idx.val < 8 * 2 ^ t := by
    have : (0 : ℕ) < 2 ^ t := Nat.two_pow_pos t
    omega
  have hmpow : 2 * 2 ^ t + 1 + idx.val < 2 ^ (t + 3) := by
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  set w := natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + idx.val) with hwdef
  have hbf : bitField w 0 (t + 3) = 2 * 2 ^ t + 1 + idx.val :=
    bitField_natToDeBruijnBits_full (t + 3) _ hmpow
  have hown :
      (multiFwdColoring 𝕋 ℍ t
        (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + idx.val))).1.1 =
      𝕋 0 0 (2 * 2 ^ t + 1 + idx.val) := by
    show (multiOwnVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
    rw [Nat.zero_div]
    show 𝕋 0 (jOf t 0 w) (kOf t 0 w) = _
    rw [show jOf t 0 w = 0 from rfl,
      show kOf t 0 w = bitField w 0 (t + 3) from rfl, hbf]
  have hI := h3 ⟨2 * 2 ^ t + 1 + idx.val, hm8⟩
  have hsymbol : inputSymbol K y idx.val = some (y idx) := by
    unfold inputSymbol
    rw [dite_eq_left hidx]
  have hzero : multiTrackZero (k := k) = 0 := by
    apply Fin.ext
    rfl
  have hgt : 2 * 2 ^ t < 2 * 2 ^ t + 1 + idx.val := by omega
  have hne : 2 * 2 ^ t + 1 + idx.val ≠ 2 * 2 ^ t := by omega
  have hidxsub : 2 * 2 ^ t + 1 + idx.val - 2 * 2 ^ t - 1 = idx.val := by
    omega
  have hIval : (𝕋 0 0 (2 * 2 ^ t + 1 + idx.val)).I (0 : Fin k) =
      (some (y idx), none) := by
    have hI' := congrFun hI (multiTrackZero (k := k))
    rw [hzero] at hI'
    simpa [multiInitialConfig, hgt, hne, hidxsub, hsymbol] using hI'
  have hIval' : (𝕋 0 0 (2 * 2 ^ t + 1 + idx.val)).I
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ = (some (y idx), none) := by
    simpa [multiTrackZero] using hIval
  show multiL47Extract (multiFwdColoring 𝕋 ℍ t
      (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + idx.val))) = some (y idx)
  unfold multiL47Extract
  rw [hown, hIval']
  rfl

/-- Forward direction of the multi-tape Lemma 4.7: a satisfying CSP assignment yields a coloring
accepted in the strengthened sense `Accepts'`, including blanks after the input. -/
theorem multiCspSatisfies_to_multiAccepts' (Mach : MultiBHMachine Q k) [Fintype Q]
    (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t)
    (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
    (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5)
    (h : MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
      Mach K y t 𝕋 ℍ) :
    (multiL47Coloring Mach).Accepts' t K y := by
  refine ⟨multiFwdColoring 𝕋 ℍ t,
    multiFwd_satisfiesColoringConstraints 𝕋 ℍ Mach t K y h, ?_⟩
  refine ⟨multiFwd_consistentWithInput 𝕋 ℍ Mach t K y hK h.1, ?_⟩
  intro m hm hbound
  have hmpow : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by
    have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
    omega
  set w := natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + m) with hwdef
  have hbf : bitField w 0 (t + 3) = 2 * 2 ^ t + 1 + m :=
    bitField_natToDeBruijnBits_full (t + 3) _ hmpow
  have hown :
      (multiFwdColoring 𝕋 ℍ t
        (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))).1.1 =
      𝕋 0 0 (2 * 2 ^ t + 1 + m) := by
    show (multiOwnVal 𝕋 ℍ t (0 / (t + 3)) w).1 = _
    rw [Nat.zero_div]
    show 𝕋 0 (jOf t 0 w) (kOf t 0 w) = _
    rw [show jOf t 0 w = 0 from rfl,
      show kOf t 0 w = bitField w 0 (t + 3) from rfl, hbf]
  have hI := h.1 ⟨2 * 2 ^ t + 1 + m, hbound⟩
  have hzero : multiTrackZero (k := k) = 0 := by
    apply Fin.ext
    rfl
  have hgt : 2 * 2 ^ t < 2 * 2 ^ t + 1 + m := by omega
  have hne : 2 * 2 ^ t + 1 + m ≠ 2 * 2 ^ t := by omega
  have hidxsub : 2 * 2 ^ t + 1 + m - 2 * 2 ^ t - 1 = m := by omega
  have hnone : inputSymbol K y m = none := by
    unfold inputSymbol
    rw [dite_eq_right (by omega)]
  have hIval : (𝕋 0 0 (2 * 2 ^ t + 1 + m)).I (0 : Fin k) =
      (none, none) := by
    have hI' := congrFun hI (multiTrackZero (k := k))
    rw [hzero] at hI'
    simpa [multiInitialConfig, hgt, hne, hidxsub, hnone] using hI'
  have hIval' : (𝕋 0 0 (2 * 2 ^ t + 1 + m)).I
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ = (none, none) := by
    simpa [multiTrackZero] using hIval
  show multiL47Extract (multiFwdColoring 𝕋 ℍ t
      (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none
  unfold multiL47Extract
  rw [hown, hIval']
  rfl

end Forward

/-! ## The reverse coloring -/

section Reverse

variable {Q : Type} {k : ℕ} [NeZero k]

/-- `𝕋_i(j, r)` read off a coloring: the triple in the own-value slot of the vertex `(j, r)` of
layer `(i,0)`. -/
def multiExtractT (t : ℕ)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k) :
    ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k :=
  fun i j r => (C (l47Vertex t i j r)).1.1

/-- `ℍ_i(j)` read off a coloring, at the cell `r = 0`. -/
def multiExtractH (t : ℕ)
    (C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k) :
    ℕ → ℕ → Fin k → Fin 5 × Fin 5 :=
  fun i j => (C (l47Vertex t i j 0)).1.2

lemma multiTransportCheck_at (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i i' : ℕ} (hi : i ≤ t) (hi' : i' < t + 3) (w : Fin (t + 3) → Bool) :
    multiTransportCheck (transportOf t i i' w) (C (layerFin t i i', w))
      (C (layerFin t i (i' + 1), w))
      (C (layerFin t i (i' + 1), flipBit w ⟨i', hi'⟩)) := by
  have h := (constraintBool_eq_false_iff _).mp (hsat ((layerFin t i i', w)))
  rw [deBruijnSucc0_layerFin hi hi', deBruijnSucc1_layerFin hi hi'] at h
  rw [← vTypeOf_transport_layerFin hi hi' w]
  exact h.1

lemma multiTransport_propagation (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) :
    ∀ i', i' ≤ t + 3 → ∀ (w : Fin (t + 3) → Bool) (x : Fin 8),
      multiSrcVal (decide (i' = 0)) (C (layerFin t i i', w)) x =
        (C (layerFin t i 0, mixBits w (t - i) (stageOf t i i') x.val)).1 := by
  intro i'
  induction i' with
  | zero =>
    intro _ w x
    rw [stageOf_zero, mixBits_zero]
    rfl
  | succ n ih =>
    intro hn w x
    have hnlt : n < t + 3 := by omega
    have hstep := multiTransportCheck_at Mach hsat hi hnlt w
    rw [show decide (n + 1 = 0) = false from rfl]
    show (C (layerFin t i (n + 1), w)).2.1 x = _
    unfold transportOf at hstep
    by_cases h1 : n < t - i
    · rw [dite_eq_left h1] at hstep
      rw [hstep.1 x, ih (by omega) w x,
        stageOf_of_lt (t := t) (i := i) (s := n) (by omega),
        stageOf_of_lt (t := t) (i := i) (s := n + 1) (by omega)]
    rw [dite_eq_right h1] at hstep
    by_cases h2 : n ≤ t - i + 2
    · rw [dite_eq_left h2] at hstep
      have hs : stageOf t i n = n - (t - i) := stageOf_of_mem (by omega) h2
      have hs' : stageOf t i (n + 1) = (n - (t - i)) + 1 := by
        have hp := stageOf_of_pos (t := t) (i := i) (s := n + 1) (by omega)
        omega
      have hidx : t - i + (n - (t - i)) = n := by omega
      rw [hs']
      by_cases hxb : (x : ℕ).testBit (n - (t - i)) = decide (bitAt w n = 1)
      · have hagree : mixBits w (t - i) ((n - (t - i)) + 1) x.val =
            mixBits w (t - i) (n - (t - i)) x.val := by
          refine mixBits_succ_of_agree w (t - i) (n - (t - i)) x.val (fun hq => ?_)
          rw [show (⟨t - i + (n - (t - i)), hq⟩ : Fin (t + 3)) = ⟨n, hnlt⟩
              from Fin.ext hidx, hxb, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        rw [hagree, (hstep x hxb).1, ih (by omega) w x, hs]
      · have hle := bitAt_le_one w n
        have hbf : bitAt (flipBit w ⟨n, hnlt⟩) n = 1 - bitAt w n :=
          bitAt_flipBit_self w ⟨n, hnlt⟩
        have hstep' := multiTransportCheck_at Mach hsat hi hnlt
          (flipBit w ⟨n, hnlt⟩)
        unfold transportOf at hstep'
        rw [dite_eq_right h1, dite_eq_left h2] at hstep'
        have hdec : decide (bitAt (flipBit w ⟨n, hnlt⟩) n = 1) =
            !decide (bitAt w n = 1) := by
          rw [hbf, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        have hxb' : (x : ℕ).testBit (n - (t - i)) =
            decide (bitAt (flipBit w ⟨n, hnlt⟩) n = 1) := by
          rw [hdec]
          cases hx2 : (x : ℕ).testBit (n - (t - i)) <;>
            cases hd : decide (bitAt w n = 1) <;> simp_all
        have hkey := (hstep' x hxb').2
        rw [flipBit_flipBit] at hkey
        have hq : (⟨t - i + (n - (t - i)), (by omega :
            t - i + (n - (t - i)) < t + 3)⟩ : Fin (t + 3)) = ⟨n, hnlt⟩ :=
          Fin.ext hidx
        have hdis : (x : ℕ).testBit (n - (t - i)) =
            !w ⟨t - i + (n - (t - i)), (by omega :
              t - i + (n - (t - i)) < t + 3)⟩ := by
          rw [hq, hxb', hdec, bitAt_of_lt w hnlt]
          cases hb : w ⟨n, hnlt⟩ <;> simp
        have hmix : mixBits (flipBit w ⟨n, hnlt⟩) (t - i) (n - (t - i)) x.val =
            mixBits w (t - i) ((n - (t - i)) + 1) x.val := by
          rw [mixBits_succ_of_disagree w (t - i) (n - (t - i)) x.val (by omega) hdis,
            mixBits_flipBit_outside w ⟨n, hnlt⟩ (t - i) (n - (t - i)) x.val
              (by simp; omega), hq]
        rw [hkey, ih (by omega) (flipBit w ⟨n, hnlt⟩) x, hs, hmix]
    · rw [dite_eq_right h2] at hstep
      rw [hstep x, ih (by omega) w x,
        stageOf_of_gt (t := t) (i := i) (s := n) (by omega),
        stageOf_of_gt (t := t) (i := i) (s := n + 1) (by omega)]

end Reverse

section MultiReverseItems

variable {Q : Type} {k : ℕ} [NeZero k]

lemma multiArrivalCheck_at (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t + 3) (w : Fin (t + 3) → Bool) :
    multiArrivalCheck Mach (arrivalOf t i 0 w) (C (layerFin t i 0, w)) := by
  have h := (constraintBool_eq_false_iff _).mp (hsat ((layerFin t i 0, w)))
  rw [← vTypeOf_arrival_layerFin hi w]
  exact h.2.1

lemma multiArrival_tuple (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {p : ℕ} (hp : p ≤ t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (C (layerFin t (p + 1) 0, w)).2.1 x =
      (C (layerFin t p 0, mixBits w (t - p) 3 x.val)).1 := by
  have h := multiTransport_propagation Mach hsat hp (t + 3) (le_refl _) w x
  rw [show decide (t + 3 = 0) = false from by simp,
    stageOf_of_gt (t := t) (i := p) (s := t + 3) (by omega)] at h
  rw [← layerFin_last t p]
  exact h

lemma multiArrival_tuple_vertex (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {p : ℕ} (hp : p ≤ t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    (C (layerFin t (p + 1) 0, w)).2.1 x =
      (C (l47Vertex t p (jOf t p w)
        (bitField w 0 (t - p) + 2 ^ (t - p) * x.val))).1 := by
  rw [multiArrival_tuple Mach hsat hp w x,
    ← l47Vertex_jOf_kOf hp (mixBits w (t - p) 3 x.val),
    jOf_mixBits, kOf_mixBits t p w x.val x.isLt]

lemma multiH_flip_invariant (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) (q : Fin (t + 3)) (hq : (q : ℕ) < t - i)
    (w : Fin (t + 3) → Bool) :
    ((C (layerFin t i 0, flipBit w q)).1).2 =
      ((C (layerFin t i 0, w)).1).2 := by
  have hstep := multiTransportCheck_at Mach hsat hi q.isLt w
  unfold transportOf at hstep
  rw [dite_eq_left hq,
    show (⟨(q : ℕ), q.isLt⟩ : Fin (t + 3)) = q from Fin.ext rfl] at hstep
  have h2 := hstep.2
  have hL := multiTransport_propagation Mach hsat hi ((q : ℕ) + 1) (by omega)
    (flipBit w q) 0
  have hR := multiTransport_propagation Mach hsat hi (q : ℕ) (by omega) w 0
  rw [show decide ((q : ℕ) + 1 = 0) = false from by simp,
    stageOf_of_lt (t := t) (i := i) (s := (q : ℕ) + 1) (by omega), mixBits_zero] at hL
  rw [stageOf_of_lt (t := t) (i := i) (s := (q : ℕ)) (by omega), mixBits_zero] at hR
  rw [← hL, ← hR]
  exact h2

lemma multiH_block_invariant (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) (w : Fin (t + 3) → Bool) (x : Fin 8) :
    ((C (layerFin t i 0, mixBits w (t - i) 3 x.val)).1).2 =
      ((C (layerFin t i 0, mixBits w (t - i) 3 0)).1).2 := by
  have harr := multiArrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega) w
  rw [arrivalOf_node (by omega) (by omega) w] at harr
  have h1 := harr.1 x
  rw [multiArrival_tuple Mach hsat (le_of_lt hi) w x,
    multiArrival_tuple Mach hsat (le_of_lt hi) w 0] at h1
  exact h1

lemma multiH_low_invariant (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i ≤ t) :
    ∀ m, m ≤ t - i → ∀ u u' : Fin (t + 3) → Bool,
      (∀ q : Fin (t + 3), m ≤ (q : ℕ) → u q = u' q) →
      ((C (layerFin t i 0, u)).1).2 = ((C (layerFin t i 0, u')).1).2 := by
  intro m
  induction m with
  | zero =>
    intro _ u u' hag
    rw [show u = u' from funext fun q => hag q (by omega)]
  | succ m ih =>
    intro hm u u' hag
    have hmk : m < t + 3 := by omega
    by_cases hb : u ⟨m, hmk⟩ = u' ⟨m, hmk⟩
    · refine ih (by omega) u u' (fun q hq => ?_)
      rcases Nat.lt_or_ge (q : ℕ) (m + 1) with h | h
      · rw [show q = ⟨m, hmk⟩ from Fin.ext (show (q : ℕ) = m from by omega)]
        exact hb
      · exact hag q h
    · have hflip : ∀ q : Fin (t + 3), m ≤ (q : ℕ) →
          flipBit u ⟨m, hmk⟩ q = u' q := by
        intro q hq
        rcases Nat.lt_or_ge (q : ℕ) (m + 1) with h | h
        · rw [show q = ⟨m, hmk⟩ from Fin.ext (show (q : ℕ) = m from by omega),
            show flipBit u ⟨m, hmk⟩ ⟨m, hmk⟩ = !(u ⟨m, hmk⟩) from
              Function.update_self _ _ _]
          cases hu : u ⟨m, hmk⟩ <;> cases hu' : u' ⟨m, hmk⟩ <;> simp_all
        · have hne : q ≠ ⟨m, hmk⟩ := by
            intro hc
            have := congrArg Fin.val hc
            simp only at this
            omega
          rw [show flipBit u ⟨m, hmk⟩ q = u q from Function.update_of_ne hne _ _]
          exact hag q h
      rw [← ih (by omega) (flipBit u ⟨m, hmk⟩) u' hflip,
        multiH_flip_invariant Mach hsat hi ⟨m, hmk⟩ (by simp; omega) u]

lemma multiH_eq_of_high_agree (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) (u u' : Fin (t + 3) → Bool)
    (hag : ∀ q : Fin (t + 3), t - i + 3 ≤ (q : ℕ) → u q = u' q) :
    ((C (layerFin t i 0, u)).1).2 = ((C (layerFin t i 0, u')).1).2 := by
  have hb : ∀ v : Fin (t + 3) → Bool,
      ((C (layerFin t i 0, v)).1).2 =
        ((C (layerFin t i 0, mixBits v (t - i) 3 0)).1).2 := by
    intro v
    have hx : bitField v (t - i) 3 < 8 := by
      have := bitField_lt v (t - i) 3
      omega
    have h := multiH_block_invariant Mach hsat hi v ⟨bitField v (t - i) 3, hx⟩
    rwa [show mixBits v (t - i) 3 ((⟨bitField v (t - i) 3, hx⟩ : Fin 8) : ℕ) = v from
      mixBits_self v (t - i) 3] at h
  rw [hb u, hb u']
  refine multiH_low_invariant Mach hsat (le_of_lt hi) (t - i) (le_refl _) _ _
    (fun q hq => ?_)
  by_cases hqq : (q : ℕ) < t - i + 3
  · rw [mixBits_apply_inside u (t - i) 3 0 q (by omega) (by omega),
      mixBits_apply_inside u' (t - i) 3 0 q (by omega) (by omega)]
  · rw [mixBits_apply_outside u (t - i) 3 0 q (by omega),
      mixBits_apply_outside u' (t - i) 3 0 q (by omega)]
    exact hag q (by omega)

lemma multiExtractH_eq (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) {j m : ℕ} (hm : m < 2 ^ (t - i + 3)) :
    ((C (l47Vertex t i j m)).1).2 = multiExtractH t C i j := by
  show ((C (layerFin t i 0,
      natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + m))).1).2 =
    ((C (layerFin t i 0,
      natToDeBruijnBits (t + 3) (j * 2 ^ (t - i + 3) + 0))).1).2
  refine multiH_eq_of_high_agree Mach hsat hi _ _ (fun q hq => ?_)
  have hd1 : (j * 2 ^ (t - i + 3) + m) / 2 ^ (t - i + 3) = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hm]
    omega
  have hd2 : (j * 2 ^ (t - i + 3) + 0) / 2 ^ (t - i + 3) = j := by
    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have e1 := Nat.testBit_div_two_pow (n := t - i + 3)
    (j * 2 ^ (t - i + 3) + m) ((q : ℕ) - (t - i + 3))
  have e2 := Nat.testBit_div_two_pow (n := t - i + 3)
    (j * 2 ^ (t - i + 3) + 0) ((q : ℕ) - (t - i + 3))
  rw [hd1, show (q : ℕ) - (t - i + 3) + (t - i + 3) = (q : ℕ) from by omega] at e1
  rw [hd2, show (q : ℕ) - (t - i + 3) + (t - i + 3) = (q : ℕ) from by omega] at e2
  show Nat.testBit (j * 2 ^ (t - i + 3) + m) (q : ℕ) =
    Nat.testBit (j * 2 ^ (t - i + 3) + 0) (q : ℕ)
  rw [← e1, ← e2]

end MultiReverseItems

section MultiReverseCSP

variable {Q : Type} {k : ℕ} [NeZero k]

lemma multiExtract_item7 (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C) :
    MultiCSPLeaves (multiPsi3 Mach.M) t (multiExtractT t C) := by
  intro j hj
  set w := natToDeBruijnBits (t + 3) (j * 2 ^ 3) with hwdef
  have harr := multiArrivalCheck_at Mach hsat (show t + 1 < t + 3 by omega) w
  rw [arrivalOf_leaf t w] at harr
  have hj3 : jOf t t w = j := by
    show bitField w (t - t + 3) t = j
    rw [Nat.sub_self, Nat.zero_add,
      bitField_natToDeBruijnBits (t + 3) _ 3 t (by omega),
      Nat.mul_div_cancel _ (Nat.two_pow_pos 3), Nat.mod_eq_of_lt hj]
  have hval : ∀ x : Fin 8,
      ((C (layerFin t (t + 1) 0, w)).2.1 x).1 =
        multiExtractT t C t j x.val := by
    intro x
    rw [multiArrival_tuple_vertex Mach hsat (le_refl t) w x, hj3, Nat.sub_self]
    show (C (l47Vertex t t j (bitField w 0 0 + 2 ^ 0 * x.val))).1.1 = _
    rw [bitField_zero, pow_zero, Nat.zero_add, Nat.one_mul]
    rfl
  rw [show (fun k : Fin 8 => multiExtractT t C t j (k : ℕ)) =
      (fun x : Fin 8 => ((C (layerFin t (t + 1) 0, w)).2.1 x).1) from
    funext fun x => (hval x).symm]
  exact harr

lemma multiExtract_item56 (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    {i : ℕ} (hi : i < t) {jv kv : ℕ} (hjv : jv < 2 ^ (i + 1))
    (hkv : kv < 2 ^ (t - i + 2)) :
    (∀ x : Fin 8, ((C (layerFin t (i + 1) 0, nodeBits t i jv kv)).2.1 x).1 =
        multiExtractT t C i (jv / 2)
          (kv % 2 ^ (t - i) + 2 ^ (t - i) * (x : ℕ))) ∧
      ((C (layerFin t (i + 1) 0, nodeBits t i jv kv)).2.1 0).2 =
        multiExtractH t C i (jv / 2) := by
  set w := nodeBits t i jv kv with hwdef
  obtain ⟨hjf, hkf, -, -⟩ := node_fields hi hkv hjv
  have hbound : ∀ x : Fin 8,
      kv % 2 ^ (t - i) + 2 ^ (t - i) * (x : ℕ) < 2 ^ (t - i + 3) := by
    intro x
    have h1 : kv % 2 ^ (t - i) < 2 ^ (t - i) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : (x : ℕ) ≤ 7 := by have := x.isLt; omega
    have h3 : 2 ^ (t - i) * (x : ℕ) ≤ 2 ^ (t - i) * 7 := by gcongr
    have h4 : (2 : ℕ) ^ (t - i + 3) = 2 ^ (t - i) * 8 := by
      rw [pow_add]
      ring
    omega
  constructor
  · intro x
    rw [multiArrival_tuple_vertex Mach hsat (le_of_lt hi) w x, hjf, hkf]
    rfl
  · rw [multiArrival_tuple_vertex Mach hsat (le_of_lt hi) w 0, hjf, hkf]
    exact multiExtractH_eq Mach hsat hi (hbound 0)

lemma multiExtract_item5 (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C) :
    MultiCSPRecursive multiPsi0 multiPsi1 t (multiExtractT t C) (multiExtractH t C) := by
  intro i hi j hj k hk
  have hpow2 : (2 : ℕ) ^ (t - i + 2) = 4 * 2 ^ (t - i) := by
    rw [pow_add]
    ring
  have hk2 : k < 2 ^ (t - i + 2) := by omega
  have hpowi : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
  have main : ∀ jv : ℕ, jv < 2 ^ (i + 1) → jv / 2 = j →
      ∀ cc : Fin 4, (cc : ℕ) = k / 2 ^ (t - i) →
      (∀ h : Fin 5, ((C (layerFin t (i + 1) 0, nodeBits t i jv k)).2.1
        (blockIdx cc h)).1 = multiExtractT t C i j
          (k + (h : ℕ) * 2 ^ (t - i))) ∧
        ((C (layerFin t (i + 1) 0, nodeBits t i jv k)).2.1 0).2 =
          multiExtractH t C i j ∧
        (C (layerFin t (i + 1) 0, nodeBits t i jv k)).1.1 =
          multiExtractT t C (i + 1) jv k := by
    intro jv hjv hjj cc hcc
    obtain ⟨h56a, h56b⟩ := multiExtract_item56 Mach hsat hi hjv hk2
    rw [hjj] at h56a h56b
    refine ⟨fun h => ?_, h56b, ?_⟩
    · rw [h56a (blockIdx cc h)]
      congr 1
      show k % 2 ^ (t - i) + 2 ^ (t - i) * ((cc : ℕ) + (h : ℕ)) =
        k + (h : ℕ) * 2 ^ (t - i)
      rw [hcc]
      have hmd : k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i)) = k :=
        Nat.mod_add_div k (2 ^ (t - i))
      calc
        k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i) + (h : ℕ)) =
            (k % 2 ^ (t - i) + 2 ^ (t - i) * (k / 2 ^ (t - i))) +
              (h : ℕ) * 2 ^ (t - i) := by ring
        _ = k + (h : ℕ) * 2 ^ (t - i) := by rw [hmd]
    · show _ = (C (l47Vertex t (i + 1) jv k)).1.1
      rw [l47Vertex_node hi]
  constructor
  · have harr := multiArrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
      (nodeBits t i (2 * j) k)
    rw [arrivalOf_node_succ hi] at harr
    obtain ⟨-, -, hb, hc⟩ := node_fields hi hk2 (show 2 * j < 2 ^ (i + 1) by omega)
    rw [show decide (bitAt (nodeBits t i (2 * j) k) (t - i + 2) = 1) = false from by
      rw [hb]
      simp [Nat.mul_mod_right]] at harr
    obtain ⟨m1, m2, m3⟩ := main (2 * j) (by omega) (by omega)
      ⟨bitField (nodeBits t i (2 * j) k) (t - i) 2, bitField_lt _ _ _⟩ hc
    have hps := harr.2.1
    rw [show (fun h : Fin 5 => ((C (layerFin t (i + 1) 0, nodeBits t i (2 * j) k)).2.1
        (blockIdx ⟨bitField (nodeBits t i (2 * j) k) (t - i) 2, bitField_lt _ _ _⟩ h)).1) =
        (fun h : Fin 5 => multiExtractT t C i j (k + (h : ℕ) * 2 ^ (t - i)))
        from funext m1, m2, m3] at hps
    exact hps
  · have harr := multiArrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
      (nodeBits t i (2 * j + 1) k)
    rw [arrivalOf_node_succ hi] at harr
    obtain ⟨-, -, hb, hc⟩ := node_fields hi hk2 (show 2 * j + 1 < 2 ^ (i + 1) by omega)
    rw [show decide (bitAt (nodeBits t i (2 * j + 1) k) (t - i + 2) = 1) = true from by
      rw [hb]
      simp] at harr
    obtain ⟨m1, m2, m3⟩ := main (2 * j + 1) (by omega) (by omega)
      ⟨bitField (nodeBits t i (2 * j + 1) k) (t - i) 2, bitField_lt _ _ _⟩ hc
    have hps := harr.2.1
    rw [show (fun h : Fin 5 => ((C (layerFin t (i + 1) 0, nodeBits t i (2 * j + 1) k)).2.1
        (blockIdx ⟨bitField (nodeBits t i (2 * j + 1) k) (t - i) 2, bitField_lt _ _ _⟩ h)).1) =
        (fun h : Fin 5 => multiExtractT t C i j (k + (h : ℕ) * 2 ^ (t - i)))
        from funext m1, m2, m3] at hps
    exact hps

lemma multiExtract_item6 (Mach : MultiBHMachine Q k) [Fintype Q] {t : ℕ}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C) :
    MultiCSPUnchanged multiPsi2 t (multiExtractT t C) (multiExtractH t C) := by
  intro i hi j hj r hr
  have hpos : 0 < 2 ^ (t - i) := Nat.two_pow_pos _
  have hpow2 : (2 : ℕ) ^ (t - i + 2) = 4 * 2 ^ (t - i) := by
    rw [pow_add]
    ring
  have hpowi : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
  have hmod : r % 2 ^ (t - i) < 2 ^ (t - i) := Nat.mod_lt _ hpos
  have hkv2 : r % 2 ^ (t - i) < 2 ^ (t - i + 2) := by omega
  have hjv : 2 * j < 2 ^ (i + 1) := by omega
  have hx8 : r / 2 ^ (t - i) < 8 := by
    refine Nat.div_lt_of_lt_mul ?_
    have h8 : (2 : ℕ) ^ (t - i) * 8 = 8 * 2 ^ (t - i) := by ring
    omega
  have harr := multiArrivalCheck_at Mach hsat (show i + 1 < t + 3 by omega)
    (nodeBits t i (2 * j) (r % 2 ^ (t - i)))
  rw [arrivalOf_node_succ hi] at harr
  obtain ⟨h56a, h56b⟩ := multiExtract_item56 Mach hsat hi hjv hkv2
  rw [show (2 * j) / 2 = j from by omega] at h56a h56b
  have h3 := harr.2.2 ⟨r / 2 ^ (t - i), hx8⟩
  rw [h56a ⟨r / 2 ^ (t - i), hx8⟩, h56b] at h3
  rw [show r % 2 ^ (t - i) % 2 ^ (t - i) +
      2 ^ (t - i) * ((⟨r / 2 ^ (t - i), hx8⟩ : Fin 8) : ℕ) = r from by
    rw [Nat.mod_eq_of_lt hmod]
    exact Nat.mod_add_div r (2 ^ (t - i))] at h3
  exact h3

lemma multiExtract_item34 (Mach : MultiBHMachine Q k) [Fintype Q]
    {t K : ℕ} {y : Fin K → Bool}
    {C : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → MultiL47Color Q k}
    (hsat : (multiL47Coloring Mach).SatisfiesColoringConstraints t C)
    (hcons : ∀ i : Fin K,
      multiL47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + (i : ℕ)))) =
        some (y i))
    (hblank : ∀ m : ℕ, K ≤ m → 2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
      multiL47Extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none) :
    MultiCSPInitial K y Mach.qStart t (multiExtractT t C) ∧
      MultiCSPAccepting Mach.qAccept t (multiExtractT t C) := by
  have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by ring
  have h2t : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
  have hpos : (0 : ℕ) < 2 ^ t := Nat.two_pow_pos t
  have hzero : multiTrackZero (k := k) = 0 := by
    apply Fin.ext
    rfl
  have root : ∀ n : ℕ, n < 8 * 2 ^ t →
      multiArrivalCheck Mach (ArrivalKind.root
        (rootPos t (natToDeBruijnBits (t + 3) n)))
        (C (l47Vertex t 0 0 n)) ∧
      bitField (natToDeBruijnBits (t + 3) n) 0 (t + 3) = n := by
    intro n hn
    refine ⟨?_, bitField_natToDeBruijnBits_full (t + 3) n (by omega)⟩
    have h := multiArrivalCheck_at Mach hsat (show 0 < t + 3 by omega)
      (natToDeBruijnBits (t + 3) n)
    rw [arrivalOf_root] at h
    rwa [l47Vertex_root t n]
  have hI : ∀ n : ℕ, ∀ hn : n < 8 * 2 ^ t,
      (multiExtractT t C 0 0 n).I =
        multiInitialConfig k K y Mach.qStart t ⟨n, hn⟩ := by
    intro n hn
    obtain ⟨harr, hbf⟩ := root n hn
    show (C (l47Vertex t 0 0 n)).1.1.I = _
    by_cases hp1 : n < 2 ^ (t + 1)
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 0 from by
        unfold rootPos
        rw [hbf, ite_eq_left hp1]] at harr
      funext track
      rw [harr.1 track]
      have hlt : ¬ 2 * 2 ^ t < n := by omega
      have hne : n ≠ 2 * 2 ^ t := by omega
      simp [multiInitialConfig, hlt, hne]
    by_cases hp2 : n = 2 ^ (t + 1)
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 1 from by
        unfold rootPos
        rw [hbf, ite_eq_right hp1, ite_eq_left hp2]] at harr
      funext track
      rw [harr.1 track]
      show (none, some Mach.qStart) =
        (if 2 * 2 ^ t < n then
            if (track : ℕ) = 0 then inputSymbol K y (n - 2 * 2 ^ t - 1) else none
          else none,
          if n = 2 * 2 ^ t then some Mach.qStart else none)
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [show rootPos t (natToDeBruijnBits (t + 3) n) = 2 from by
        unfold rootPos
        rw [hbf, ite_eq_right hp1, ite_eq_right hp2]] at harr
      have hgt : 2 * 2 ^ t < n := by omega
      have hne : n ≠ 2 * 2 ^ t := by omega
      funext track
      have hsnd := (harr.1 track).1
      by_cases htrack : track = multiTrackZero (k := k)
      · subst track
        have htrack0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ : Fin k) =
            multiTrackZero (k := k) := by
          rfl
        have hsnd0 : ((C (l47Vertex t 0 0 n)).1.1.I
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).2 = none := by
          simpa [multiTrackZero] using hsnd
        have hext : multiL47Extract (C (deBruijnVertexOfIndex t n)) =
            ((C (l47Vertex t 0 0 n)).1.1.I
              ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).1 := by
          show (if ((C (deBruijnVertexOfIndex t n)).1.1.I
              ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).2.isNone then
              ((C (deBruijnVertexOfIndex t n)).1.1.I
                ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).1 else none) = _
          rw [deBruijnVertexOfIndex_eq, ← l47Vertex_root t n, hsnd0]
          rfl
        have hidx : n = 2 * 2 ^ t + 1 + (n - 2 * 2 ^ t - 1) := by omega
        have hfst : ((C (l47Vertex t 0 0 n)).1.1.I
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩).1 =
            inputSymbol K y (n - 2 * 2 ^ t - 1) := by
          by_cases hm : n - 2 * 2 ^ t - 1 < K
          · have hc := hcons ⟨n - 2 * 2 ^ t - 1, hm⟩
            rw [← hidx, hext] at hc
            rw [hc]
            unfold inputSymbol
            rw [dite_eq_left hm]
          · have hc := hblank (n - 2 * 2 ^ t - 1) (by omega) (by omega)
            rw [← hidx, hext] at hc
            rw [hc]
            unfold inputSymbol
            rw [dite_eq_right hm]
        have hinit : multiInitialConfig k K y Mach.qStart t ⟨n, hn⟩
            (⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ : Fin k) =
            (inputSymbol K y (n - 2 * 2 ^ t - 1), none) := by
          simp [multiInitialConfig, hgt, hne]
        rw [← htrack0, hinit]
        exact Prod.ext hfst hsnd0
      · have hsymb := (harr.1 track).2 htrack
        have htrackval : (track : ℕ) ≠ 0 := by
          intro htrackval
          apply htrack
          apply Fin.ext
          exact htrackval
        have hinit : multiInitialConfig k K y Mach.qStart t ⟨n, hn⟩ track =
            (none, none) := by
          simp [multiInitialConfig, hgt, hne, htrackval]
        rw [hinit]
        exact Prod.ext hsymb hsnd
  refine ⟨fun r => hI r.val r.isLt, ?_⟩
  intro r j
  obtain ⟨harr, hbf⟩ := root r.val r.isLt
  by_cases hp1 : r.val < 2 ^ (t + 1)
  · rw [show rootPos t (natToDeBruijnBits (t + 3) r.val) = 0 from by
      unfold rootPos
      rw [hbf, ite_eq_left hp1]] at harr
    exact harr.2 j
  by_cases hp2 : r.val = 2 ^ (t + 1)
  · rw [show rootPos t (natToDeBruijnBits (t + 3) r.val) = 1 from by
      unfold rootPos
      rw [hbf, ite_eq_right hp1, ite_eq_left hp2]] at harr
    exact harr.2 j
  · rw [show rootPos t (natToDeBruijnBits (t + 3) r.val) = 2 from by
      unfold rootPos
      rw [hbf, ite_eq_right hp1, ite_eq_right hp2]] at harr
    exact harr.2 j

/-- Reverse direction of the multi-tape Lemma 4.7: an accepting coloring yields a satisfying CSP
assignment. -/
theorem multiAccepts'_to_multiCspSatisfies (Mach : MultiBHMachine Q k) [Fintype Q]
    (t K : ℕ) (y : Fin K → Bool)
    (h : (multiL47Coloring Mach).Accepts' t K y) :
    ∃ (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
      (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5),
      MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
        Mach K y t 𝕋 ℍ := by
  obtain ⟨C, hsat, hcons, hblank⟩ := h
  obtain ⟨h3, h4⟩ := multiExtract_item34 Mach hsat hcons hblank
  exact ⟨multiExtractT t C, multiExtractH t C, h3, h4,
    multiExtract_item5 Mach hsat, multiExtract_item6 Mach hsat,
    multiExtract_item7 Mach hsat⟩

/-- **Lemma 4.7, multi-tape form** (with the input condition of `ERRATA.md` E6): for `K < 2^t`,
the multi-tape CSP for `(y, t)` is satisfiable if and only if `multiL47Coloring Mach` accepts
`(y, t)` in the sense of `Accepts'`. -/
theorem multiLemma4_7 (Mach : MultiBHMachine Q k) [Fintype Q] (t K : ℕ)
    (y : Fin K → Bool) (hK : K < 2 ^ t) :
    (∃ (𝕋 : ℕ → ℕ → ℕ → MultiConfigTriple TapeAlphabet Q k)
        (ℍ : ℕ → ℕ → Fin k → Fin 5 × Fin 5),
        MultiCSPSatisfies multiPsi0 multiPsi1 multiPsi2 (multiPsi3 Mach.M)
          Mach K y t 𝕋 ℍ) ↔ (multiL47Coloring Mach).Accepts' t K y := by
  constructor
  · rintro ⟨𝕋, ℍ, h⟩
    exact multiCspSatisfies_to_multiAccepts' Mach t K y hK 𝕋 ℍ h
  · exact multiAccepts'_to_multiCspSatisfies Mach t K y

/-- For `K < 2^t`, `Mach` accepts `y` if and only if `multiL47Coloring Mach` accepts `(y, t)`. -/
theorem multiAccepts_iff_multiAccepts' (Mach : MultiBHMachine Q k) [Fintype Q]
    (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t) :
    Mach.Accepts K y t ↔ (multiL47Coloring Mach).Accepts' t K y :=
  (multiAccepts_iff_multiCspSatisfies Mach t K y).trans
    (multiLemma4_7 Mach t K y hK)

/-- **Theorem 6.2, multi-tape form** (with the repair of `ERRATA.md` E7): for every multi-tape
machine there are univariate algebraic CSPs `R t` such that, for `K < 2^t`, `Mach` accepts `y` if
and only if `R t` accepts `y`, with the field-dimension slack and the constraint-degree bound of
the single-tape `theorem6_2`. -/
theorem multiTheorem6_2 {Q : Type} {k : ℕ} [NeZero k]
    (Mach : MultiBHMachine Q k) [Fintype Q] :
    ∃ (d : ℕ) (R : (t : ℕ) → UniAlgCSP t d) (cBits : ℕ),
      (∀ (t K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        Mach.Accepts K y t ↔ (R t).Accepts' K hK.le y) ∧
      0 < cBits ∧
      (∀ t, (R t).h + cBits + 9 ≤ Module.finrank (R t).𝔹 (R t).𝔽) ∧
      (∀ (t : ℕ) (A : Polynomial (R t).𝔽), A.natDegree ≤ 2 ^ (R t).h →
        ((R t).constraintPolynomial A).natDegree ≤
          2 ^ ((R t).h + cBits + 6)) := by
  obtain ⟨d, R, cBits, hR, hcBits, hslack, hdegree⟩ :=
    exists_uniAlgCSP_of_coloring_proper (multiL47Coloring Mach)
  refine ⟨d, R, cBits, ?_, hcBits, hslack, hdegree⟩
  intro t K y hK
  exact (multiAccepts_iff_multiAccepts' Mach t K y hK).trans (hR t K y hK)

/-- **Theorem 6.4, multi-tape form** (with the repair of `ERRATA.md` E7): for every multi-tape
machine there are multivariate algebraic CSPs `R m t` of dimension `m + 1` such that, for
`m + 1 < t` and `K < 2^t`, `Mach` accepts `y` if and only if `R m t` accepts `y`. -/
theorem multiTheorem6_4 {Q : Type} {k : ℕ} [NeZero k]
    (Mach : MultiBHMachine Q k) [Fintype Q] :
    ∃ R : (m t : ℕ) → MultiAlgCSP (m + 1) t,
      ∀ (m t K : ℕ) (y : Fin K → Bool), m + 1 < t → ∀ hK : K < 2 ^ t,
        Mach.Accepts K y t ↔ (R m t).Accepts' K hK.le y := by
  obtain ⟨R, hR⟩ := exists_multiAlgCSP_of_coloring (multiL47Coloring Mach)
  refine ⟨R, fun m t K y hm hK => ?_⟩
  exact (multiAccepts_iff_multiAccepts' Mach t K y hK).trans (hR m t K y hm hK)

end MultiReverseCSP
end
end
end PCP.BGHSV05
