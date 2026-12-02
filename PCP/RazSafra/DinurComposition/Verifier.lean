import PCP.RazSafra.DinurComposition.ProofTable
import PCP.RazSafra.KFlat.Chart
import PCP.Dinur.VerifierFamily
import PCP.Dinur.ShortPCP.Seed

/-!
# Dinur-style composition with the Raz–Safra plane table: the composed verifier `W_RS97`

Composes a two-query verifier `V` (for example `PCP.Dinur.ConstraintGraph.familyVerifier`, whose
completeness and soundness are proved in `PCP.Dinur.VerifierFamily`) with the plane table of
Raz–Safra (RS97, "A Sub-Constant Error-Probability Low-Degree Test") built in
`PCP.RazSafra.DinurComposition.ProofTable`: the proof of `V` is low-degree encoded by
`honestProofTableRS97_spec`, and the composed verifier `W_RS97` reads `V`'s answers from plane
entries. This file builds `W_RS97` and proves `W_RS97.CompletenessOne`; soundness is in
`PCP.RazSafra.DinurComposition.Soundness`.

## Design

Fix a two-query verifier `V : QueryPCPVerifier Stmt proofSize answerBits 2 Rand`, a grid
`H : Finset (ZMod p)`, and a dimension `m ≥ 2` (so RS97 planes exist). The honest table is a
single oracle `RS97PlaneSet (ZMod p) m → MvPolynomial (Fin 2) (ZMod p)` over one field.

* **Table addressing.** The proof table is addressed by
  `RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p)`: one entry per `(plane, in-plane parameter)`
  pair, the evaluation of that plane's table entry at that parameter. This is a plain `Fintype`
  product, since the parameter space `Fin 2 → ZMod p` does not depend on the plane.
* **Randomness.** `Rand' := Rand × RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m`: `V`'s own
  random string, plus one independent random RS97 plane for each of `V`'s two query slots.
* **Four queries.** For each of `V`'s two query slots `i`, `W_RS97` reads:
  1. a **direct read**, at the designated plane `standardPlaneThrough` through the arithmetized
     grid point `x_i := E (V.query φ r i)`, at the in-plane parameter recovering `x_i`
     (`paramAt`); this read recovers `π (V.query φ r i)` and is fed to `V.acceptLocal`;
  2. a **self-consistency read**, at an independent random plane `Q_i` translated so that it also
     passes through `x_i` (`translatedThrough`), at the in-plane parameter recovering `x_i` on
     that plane.

  For the honest table both reads are evaluations of the same global polynomial at the same
  ambient point `x_i`, so they are equal (`eval_paramAt_honestPlaneSetTable`).

`W_RS97.acceptLocal` decodes the four table entries and checks: (a) `V.acceptLocal` on the two
decoded `Fin (2 ^ answerBits)` symbols (via `decodeFieldSymbolRS97`); (b) the two
self-consistency reads agree exactly with the corresponding direct reads.

`W_RS97.validProof φ T` says `T` is the honest serialization of some proof table `π` that `V`
accepts on every random string.

## Main results

* `dinurComposedVerifierRS97_completenessOne`: `W_RS97.CompletenessOne`. The direct reads decode
  to `π`'s symbols (`eval_dinurCompDesignatedAddr`), so `V.acceptLocal` holds because `π` is
  accepted by `V`, and the self-consistency reads agree with the direct reads
  (`eval_dinurCompSelfTestAddr_eq`).
* `dinurComposedVerifierRS97_completenessOne_familyVerifier`: the instance
  `V := PCP.Dinur.ConstraintGraph.familyVerifier Vtx G` for any `Vtx`/`G` with the `Fin 8`
  alphabet that `combpcpLemma83_tail_familyVerifier` supplies.

The table stores a value at every `(plane, parameter)` pair, so this composition does not
reduce proof size or alphabet; it is not an almost-linear-size construction.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open MvPolynomial

noncomputable section

/-! ## Decoding a field element back to a `V`-proof-table symbol

The honest table lives over `ZMod p`, so decoding reduces the natural-number representative of
the recovered `ZMod p` value mod `2 ^ answerBits`; compare `PCP.MRLowDegree.decodeFieldSymbol`,
which also has to undo an `algebraMap`. -/

section FieldDecode

variable {p : ℕ} [Fact p.Prime]

/-- Decode a `ZMod p`-valued table read back into a `V`-proof-table symbol
`Fin (2 ^ answerBits)`. -/
def decodeFieldSymbolRS97 (answerBits : ℕ) (y : ZMod p) : Fin (2 ^ answerBits) :=
  ⟨y.val % 2 ^ answerBits, Nat.mod_lt _ (by positivity)⟩

omit [Fact p.Prime] in
/-- **Round-trip correctness.** Decoding the `embedProofSymbol` encoding of a proof symbol
recovers that symbol exactly, provided the alphabet fits inside `ZMod p`
(`2 ^ answerBits ≤ p`). -/
theorem decodeFieldSymbolRS97_embedProofSymbol {answerBits : ℕ} (hp : 2 ^ answerBits ≤ p)
    (i : Fin (2 ^ answerBits)) :
    decodeFieldSymbolRS97 (p := p) answerBits (PCP.MRLowDegree.embedProofSymbol answerBits i) = i := by
  have hlt : i.val < p := lt_of_lt_of_le i.isLt hp
  apply Fin.ext
  show (PCP.MRLowDegree.embedProofSymbol (p := p) answerBits i : ZMod p).val % 2 ^ answerBits = i.val
  rw [PCP.MRLowDegree.embedProofSymbol_apply, ZMod.val_cast_of_lt hlt, Nat.mod_eq_of_lt i.isLt]

end FieldDecode

/-! ## Plane geometry: the parameter of a point on a plane

`RS97PlaneSet.chart` is chosen with `Classical.choose`, so the in-plane parameter of a given
ambient point on a plane's chart is not explicit; `paramAt` names it for any incident
`(plane, point)` pair. -/

section PlaneGeometry

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- The in-plane parameter of the ambient point `x` on the chosen chart of `P`, given that `x`
lies on `P`'s point set (chosen by `Classical.choose`; see `paramAt_spec`). -/
noncomputable def paramAt (P : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p)
    (hx : x ∈ P.1) : Fin 2 → ZMod p :=
  Classical.choose ((AffPlane.mem_points (P.chart : AffPlane (ZMod p) m) x).mp (by
    rw [P.chart_points]; exact hx))

theorem paramAt_spec (P : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p) (hx : x ∈ P.1) :
    (P.chart : AffPlane (ZMod p) m).pointAt (paramAt P x hx) = x :=
  Classical.choose_spec ((AffPlane.mem_points (P.chart : AffPlane (ZMod p) m) x).mp (by
    rw [P.chart_points]; exact hx))

/-- **Chart-independent evaluation.** A plane's honest table entry, evaluated at the parameter
of an ambient point `x` on that plane, equals the global polynomial's value at `x`. So two
different planes through the same `x` give the same value. -/
theorem eval_paramAt_honestPlaneSetTable (G : MvPolynomial (Fin m) (ZMod p))
    (P : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p) (hx : x ∈ P.1) :
    MvPolynomial.eval (paramAt P x hx) (honestPlaneSetTable G P) = MvPolynomial.eval x G := by
  unfold honestPlaneSetTable
  rw [eval_restrictToPlanePolynomial, paramAt_spec]

/-- The point `x` lies on the standard plane through it, as a member of the point set of
`standardPlaneThrough hm2 x`. -/
theorem mem_standardPlaneThrough (hm2 : 2 ≤ m) (x : Fin m → ZMod p) :
    x ∈ (standardPlaneThrough hm2 x).1 := by
  rw [← RS97PlaneSet.chart_points]
  exact mem_chart_points_standardPlaneThrough hm2 x

/-- A random plane `Q`, translated so its chart's base point is exactly `x`. -/
noncomputable def translatedThrough (Q : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p) :
    RS97PlaneSet (ZMod p) m :=
  Q.translate (x - (Q.chart : AffPlane (ZMod p) m).base)

/-- The translated plane passes through `x`. -/
theorem mem_translatedThrough (Q : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p) :
    x ∈ (translatedThrough Q x).1 := by
  have hbase : (Q.chart : AffPlane (ZMod p) m).base ∈ Q.1 := RS97KFlat.chart_base_mem_plane Q
  have hmem := (RS97PlaneSet.mem_translate_add_iff Q (x - (Q.chart : AffPlane (ZMod p) m).base)
    (Q.chart : AffPlane (ZMod p) m).base).mpr hbase
  have heq : (Q.chart : AffPlane (ZMod p) m).base +
      (x - (Q.chart : AffPlane (ZMod p) m).base) = x := by
    abel
  rwa [heq] at hmem

end PlaneGeometry

/-! ## The composed verifier's table addresses -/

section Addresses

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- The direct-decode address for the ambient point `x`: the designated plane through `x`, at the
parameter recovering `x`. -/
noncomputable def dinurCompDesignatedAddr (hm2 : 2 ≤ m) (x : Fin m → ZMod p) :
    RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p) :=
  ⟨standardPlaneThrough hm2 x, paramAt (standardPlaneThrough hm2 x) x (mem_standardPlaneThrough hm2 x)⟩

/-- The self-consistency address for the ambient point `x` and a random plane `Q`: `Q` translated
through `x`, at the parameter recovering `x`. -/
noncomputable def dinurCompSelfTestAddr (Q : RS97PlaneSet (ZMod p) m) (x : Fin m → ZMod p) :
    RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p) :=
  ⟨translatedThrough Q x, paramAt (translatedThrough Q x) x (mem_translatedThrough Q x)⟩

variable {proofSize answerBits : ℕ}

/-- **Direct-read correctness.** The designated address's honest table entry recovers `π`'s
field-embedded value at the arithmetized position `i` exactly. -/
theorem eval_dinurCompDesignatedAddr (hm2 : 2 ≤ m) (H : Finset (ZMod p))
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits)
    (i : Fin proofSize) :
    MvPolynomial.eval (dinurCompDesignatedAddr hm2
        (DHK.ReedMuller.LDE.GridPoint.val (E i))).2
      (honestProofTableRS97 H m E π
        (dinurCompDesignatedAddr hm2 (DHK.ReedMuller.LDE.GridPoint.val (E i))).1)
      = PCP.MRLowDegree.embedProofSymbol answerBits (π i) := by
  unfold honestProofTableRS97 dinurCompDesignatedAddr
  rw [eval_paramAt_honestPlaneSetTable]
  exact PCP.MRLowDegree.eval_proofTablePolynomial_eq H m E π i

/-- **Self-consistency.** For every plane `Q`, the honest table entry at the self-test address
agrees with the entry at the designated address of the same ambient point. -/
theorem eval_dinurCompSelfTestAddr_eq (hm2 : 2 ≤ m) (H : Finset (ZMod p))
    (E : Fin proofSize ↪ (Fin m → H)) (π : PCP.QueryProof proofSize answerBits)
    (Q : RS97PlaneSet (ZMod p) m) (i : Fin proofSize) :
    MvPolynomial.eval (dinurCompSelfTestAddr Q
        (DHK.ReedMuller.LDE.GridPoint.val (E i))).2
      (honestProofTableRS97 H m E π
        (dinurCompSelfTestAddr Q (DHK.ReedMuller.LDE.GridPoint.val (E i))).1)
      = MvPolynomial.eval (dinurCompDesignatedAddr hm2
          (DHK.ReedMuller.LDE.GridPoint.val (E i))).2
        (honestProofTableRS97 H m E π
          (dinurCompDesignatedAddr hm2 (DHK.ReedMuller.LDE.GridPoint.val (E i))).1) := by
  unfold honestProofTableRS97 dinurCompSelfTestAddr dinurCompDesignatedAddr
  rw [eval_paramAt_honestPlaneSetTable, eval_paramAt_honestPlaneSetTable]

end Addresses

/-! ## Finite serialization of the honest table -/

section Serialization

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

/-- `W_RS97`'s proof size: one table slot per `(plane, in-plane parameter)` pair. -/
def dinurCompProofSizeRS97 : ℕ :=
  Fintype.card (RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p))

/-- `W_RS97`'s answer alphabet: large enough to encode a single `ZMod p`-value. -/
def dinurCompAnswerBitsRS97 : ℕ :=
  PCP.Dinur.ConstraintGraph.verifierAnswerBits (ZMod p)

/-- The canonical address ↔ position equivalence. -/
noncomputable def dinurCompAddrEquivRS97 :
    (RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p)) ≃ Fin (dinurCompProofSizeRS97 p m) :=
  Fintype.equivFin _

variable {p m} {proofSize answerBits : ℕ}

/-- The raw table value at a given `(plane, parameter)` address, for the honest encoding of proof
table `π`. -/
noncomputable def compValuesRS97 (H : Finset (ZMod p)) (E : Fin proofSize ↪ (Fin m → H))
    (π : PCP.QueryProof proofSize answerBits) :
    (RS97PlaneSet (ZMod p) m × (Fin 2 → ZMod p)) → ZMod p :=
  fun Pst => MvPolynomial.eval Pst.2 (honestProofTableRS97 H m E π Pst.1)

/-- The honest serialized proof table for `W_RS97`. -/
noncomputable def honestSerializedProofRS97 (H : Finset (ZMod p)) (E : Fin proofSize ↪ (Fin m → H))
    (π : PCP.QueryProof proofSize answerBits) :
    PCP.QueryProof (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p) :=
  fun idx =>
    PCP.Dinur.ConstraintGraph.encodeSymbol
      (compValuesRS97 H E π ((dinurCompAddrEquivRS97 p m).symm idx))

end Serialization

/-! ## The composed verifier `W_RS97` -/

/-- A fixed grid embedding of `V`'s `proofSize` proof positions, reused for every proof table. -/
noncomputable def compERS97 {p : ℕ} [Fact p.Prime] {proofSize : ℕ} (H : Finset (ZMod p)) (m : ℕ)
    (hgrid : proofSize ≤ H.card ^ m) : Fin proofSize ↪ (Fin m → H) :=
  PCP.gridEmbeddingOfCardLe H m proofSize hgrid

/-- **`W_RS97`, the composed low-degree-test verifier.** Randomness is `V`'s own random string
together with one independent random RS97 plane per query slot; the proof table stores the honest
table's value at every `(plane, parameter)` pair. `acceptLocal` decodes the two direct reads back to
`V`'s alphabet and simulates `V.acceptLocal`, and separately checks that each self-test read agrees
with its corresponding direct read. -/
def dinurComposedVerifierRS97 (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*} [Fintype Rand]
    {proofSize answerBits : ℕ} (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand)
    (m : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m)
    (hp : 2 ^ answerBits ≤ p) :
    PCP.QueryPCPVerifier Stmt (dinurCompProofSizeRS97 p m) (dinurCompAnswerBitsRS97 p) 4
      (Rand × RS97PlaneSet (ZMod p) m × RS97PlaneSet (ZMod p) m) where
  query := fun φ RR i =>
    let r := RR.1
    let Q0 := RR.2.1
    let Q1 := RR.2.2
    let x0 := DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 0))
    let x1 := DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 1))
    match i with
    | 0 => (dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2 x0)
    | 1 => (dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2 x1)
    | 2 => (dinurCompAddrEquivRS97 p m) (dinurCompSelfTestAddr Q0 x0)
    | 3 => (dinurCompAddrEquivRS97 p m) (dinurCompSelfTestAddr Q1 x1)
  acceptLocal := fun φ RR answers =>
    let r := RR.1
    let y0 : ZMod p := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 0)
    let y1 : ZMod p := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 1)
    let y2 : ZMod p := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 2)
    let y3 : ZMod p := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 3)
    let sym0 : Fin (2 ^ answerBits) := decodeFieldSymbolRS97 answerBits y0
    let sym1 : Fin (2 ^ answerBits) := decodeFieldSymbolRS97 answerBits y1
    V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then sym0 else sym1) ∧ y2 = y0 ∧ y3 = y1
  validProof := fun φ T =>
    ∃ π : PCP.QueryProof proofSize answerBits, (∀ r, V.accepts φ π r) ∧
      T = honestSerializedProofRS97 H (compERS97 H m hgrid) π

/-! ## Completeness -/

/-- The `V`-query answer recovered from the honest table's direct read agrees exactly with `π`. -/
theorem dinurComposedVerifierRS97_localView_eq (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p)
    (π : PCP.QueryProof proofSize answerBits) (φ : Stmt) (r : Rand) (i : Fin 2) :
    decodeFieldSymbolRS97 (p := p) answerBits
        (PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProofRS97 H (compERS97 H m hgrid) π
            ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
              (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r i)))))))
      = π (V.query φ r i) := by
  unfold honestSerializedProofRS97
  rw [Equiv.symm_apply_apply, PCP.Dinur.ConstraintGraph.decode_encodeSymbol]
  show decodeFieldSymbolRS97 (p := p) answerBits
      (compValuesRS97 H (compERS97 H m hgrid) π
        (dinurCompDesignatedAddr hm2
          (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r i)))))
    = π (V.query φ r i)
  unfold compValuesRS97
  rw [eval_dinurCompDesignatedAddr hm2 H (compERS97 H m hgrid) π (V.query φ r i)]
  exact decodeFieldSymbolRS97_embedProofSymbol hp (π (V.query φ r i))

/-- The self-test read always agrees with the direct read, on the honest table, for every
random plane `Q`. -/
theorem dinurComposedVerifierRS97_selfTest_eq (p : ℕ) [Fact p.Prime] {proofSize answerBits : ℕ}
    (m : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m)
    (π : PCP.QueryProof proofSize answerBits) (Q : RS97PlaneSet (ZMod p) m)
    (x : Fin m → ZMod p) (hx : ∃ i : Fin proofSize,
      x = DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid i)) :
    PCP.Dinur.ConstraintGraph.decodeSymbol
        (honestSerializedProofRS97 H (compERS97 H m hgrid) π
          ((dinurCompAddrEquivRS97 p m) (dinurCompSelfTestAddr Q x))) =
      PCP.Dinur.ConstraintGraph.decodeSymbol
        (honestSerializedProofRS97 H (compERS97 H m hgrid) π
          ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2 x))) := by
  obtain ⟨i, rfl⟩ := hx
  unfold honestSerializedProofRS97
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    PCP.Dinur.ConstraintGraph.decode_encodeSymbol, PCP.Dinur.ConstraintGraph.decode_encodeSymbol]
  exact eval_dinurCompSelfTestAddr_eq hm2 H (compERS97 H m hgrid) π Q i

/-- **`W_RS97` has perfect completeness.** Whenever `T` is the honest serialization of a
`V`-accepting proof table, `W_RS97` accepts on every random string. -/
theorem dinurComposedVerifierRS97_completenessOne (p : ℕ) [Fact p.Prime] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hm2 : 2 ≤ m) (hp : 2 ^ answerBits ≤ p) :
    (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).CompletenessOne := by
  intro φ hvalid
  obtain ⟨T, π, hVaccept, hTeq⟩ := hvalid
  refine ⟨T, ?_⟩
  rintro ⟨r, Q0, Q1⟩
  subst hTeq
  show
    (dinurComposedVerifierRS97 p V m H hgrid hm2 hp).acceptLocal φ (r, Q0, Q1)
      ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).localView φ
        (honestSerializedProofRS97 H (compERS97 H m hgrid) π) (r, Q0, Q1))
  have hsym0 := dinurComposedVerifierRS97_localView_eq p V m H hgrid hm2 hp π φ r 0
  have hsym1 := dinurComposedVerifierRS97_localView_eq p V m H hgrid hm2 hp π φ r 1
  have hcore :
      V.acceptLocal φ r
        (fun i : Fin 2 => if i = 0 then π (V.query φ r 0) else π (V.query φ r 1)) := by
    have hview : (fun i : Fin 2 => if i = 0 then π (V.query φ r 0) else π (V.query φ r 1))
        = V.localView φ π r := by
      funext i
      fin_cases i <;> simp [PCP.QueryPCPVerifier.localView]
    rw [hview]
    exact hVaccept r
  have htest0 := dinurComposedVerifierRS97_selfTest_eq p m H hgrid hm2 π Q0
    (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 0))) ⟨V.query φ r 0, rfl⟩
  have htest1 := dinurComposedVerifierRS97_selfTest_eq p m H hgrid hm2 π Q1
    (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 1))) ⟨V.query φ r 1, rfl⟩
  show
    V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
        decodeFieldSymbolRS97 (p := p) answerBits
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProofRS97 H (compERS97 H m hgrid) π
              ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 0)))
      else
        decodeFieldSymbolRS97 (p := p) answerBits
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProofRS97 H (compERS97 H m hgrid) π
              ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 1)))) ∧
      PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProofRS97 H (compERS97 H m hgrid) π
            ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 2)) =
        PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProofRS97 H (compERS97 H m hgrid) π
            ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 0)) ∧
      PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProofRS97 H (compERS97 H m hgrid) π
            ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 3)) =
        PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProofRS97 H (compERS97 H m hgrid) π
            ((dinurComposedVerifierRS97 p V m H hgrid hm2 hp).query φ (r, Q0, Q1) 1)
    )
  refine ⟨?_, ?_, ?_⟩
  · show V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
        decodeFieldSymbolRS97 (p := p) answerBits
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProofRS97 H (compERS97 H m hgrid) π
              ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 0)))))))
      else
        decodeFieldSymbolRS97 (p := p) answerBits
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProofRS97 H (compERS97 H m hgrid) π
              ((dinurCompAddrEquivRS97 p m) (dinurCompDesignatedAddr hm2
                (DHK.ReedMuller.LDE.GridPoint.val (compERS97 H m hgrid (V.query φ r 1))))))))
    rw [hsym0, hsym1]
    exact hcore
  · exact htest0
  · exact htest1

/-- **Completeness of `W_RS97` for `familyVerifier`.** `combpcpLemma83_tail_familyVerifier`
supplies, for every input size `n`, a `Vtx : SizedThreeSAT n → Type` and
`G : ∀ φ, ConstraintGraph (Vtx φ) (Fin 8)` with `familyVerifier Vtx G` sound and perfectly
complete. This instantiates `dinurComposedVerifierRS97` at `V := familyVerifier Vtx G`, for any
`Vtx`/`G` with alphabet `Fin 8`, and applies `dinurComposedVerifierRS97_completenessOne`. -/

theorem dinurComposedVerifierRS97_completenessOne_familyVerifier
    (p : ℕ) [Fact p.Prime] {Stmt : Type} [Fintype Stmt] [DecidableEq Stmt]
    (Vtx : Stmt → Type) [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)]
    (G : ∀ φ : Stmt, PCP.Dinur.ConstraintGraph (Vtx φ) (Fin 8)) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : PCP.QueryPCPVerifier.uniformProofSize
      (PCP.Dinur.ConstraintGraph.familyProofLen Vtx) ≤ H.card ^ m) (hm2 : 2 ≤ m)
    (hp : 2 ^ PCP.Dinur.ConstraintGraph.verifierAnswerBits (Fin 8) ≤ p) :
    (dinurComposedVerifierRS97 p (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m H hgrid hm2
      hp).CompletenessOne :=
  dinurComposedVerifierRS97_completenessOne p (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m H
    hgrid hm2 hp

end

end
end PCP.RazSafra
