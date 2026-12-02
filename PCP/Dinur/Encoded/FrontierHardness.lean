import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant

/-! Dinur's graph and projection-game gap promises on Frontier-encoded bitstrings. -/

namespace PCP.Dinur

open Cslib.Complexity Cslib.PCP.Encoded Turing.MultiTapeTM

/-- Encode the two sides of a typed promise using the same injective encoding. -/
def encodePromise {α : Type} (enc : α ↪ List Bool) (P : PromiseProblem α) :
    PromiseProblem (List Bool) where
  yes := enc '' P.yes
  no := enc '' P.no
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    cases enc.injective he
    exact Set.disjoint_left.mp P.disjoint hx hy

theorem encodePromise_npHard {α : Type} {enc : α ↪ List Bool} {P : PromiseProblem α}
    (h : PromiseProblem.NPHard enc P) :
    PromiseProblem.NPHard encBits (encodePromise enc P) := by
  apply h.trans
  exact ⟨enc, ComputableInPolyTime.id'.encoding_comp,
    fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩

/-- Decode the unary endpoints and ordered edge list using Frontier's framed codecs. -/
def graphDecoder {C : Type} {enc : C ↪ List Bool} (D : Decoder enc) :
    Decoder (Graph.encoding enc) :=
  let edge : Decoder (Edge.encoding enc) :=
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary D)).map
      (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun e => (e.src, e.dst, e.constraint))
      (fun _ => rfl) (fun _ => rfl)
  (Decoder.pair Decoder.unary (Decoder.list edge)).map
    (fun p => ⟨p.1, p.2⟩) (fun g => (g.vertices, g.edges))
    (fun _ => rfl) (fun _ => rfl)

/-- A fixed finite constraint alphabet admits a decoder by finite lookup. -/
noncomputable def finiteConstraintDecoder {C : Type} [Finite C] [Nonempty C]
    (enc : C ↪ List Bool) : Decoder enc := by
  classical
  let fallback : C := Classical.choice inferInstance
  let decode : List Bool → C := fun w =>
    if h : w ∈ Set.range enc then Classical.choose h else fallback
  refine ⟨decode, ?_, ?_⟩
  · intro x
    have hx : enc x ∈ Set.range enc := ⟨x, rfl⟩
    exact enc.injective (by simpa only [decode, dite_eq_left hx] using Classical.choose_spec hx)
  · have hfinite : {w | decode w ≠ fallback}.Finite :=
      (Set.finite_range enc).subset fun w hw => by
        by_contra hn
        exact hw (dite_eq_right hn)
    obtain ⟨time, ht⟩ := computableInTimeAndSpace_of_exists_finite_ne
      (encIn := encBits) (encOut := enc) ⟨fallback, hfinite⟩
    obtain ⟨x, hx⟩ := Finite.exists_max (fun x => (enc x).length)
    exact ⟨0, 0,
      ⟨fun _ => time, fun _ => 0, DegreeBounded.const time, DegreeBounded.const 0, ht⟩,
      ⟨(enc x).length, fun w => by simpa using hx (decode w)⟩⟩

theorem encodePromise_reduces {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : PromiseProblem α} {Q : PromiseProblem β} (D : Decoder encA)
    (h : PromiseProblem.PolyTimeReducible encA encB P Q) :
    PromiseProblem.PolyTimeReducible encBits encBits
      (encodePromise encA P) (encodePromise encB Q) := by
  obtain ⟨f, hf, hy, hn⟩ := h
  refine ⟨fun w => encB (f (D.decode w)), (hf.comp D.computableInPolyTime).encoding_comp, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hy hx, congrArg (fun y => encB (f y)) (D.decode_enc x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hn hx, congrArg (fun y => encB (f y)) (D.decode_enc x).symm⟩

/-- The constant-gap binary CSP promise with Frontier's graph encoding. -/
noncomputable def frontierBinaryCSPGap : PromiseProblem (List Bool) :=
  encodePromise (Graph.encoding encConstraintTable)
    (GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61))

theorem frontierBinaryCSPGap_npHard : PromiseProblem.NPHard encBits frontierBinaryCSPGap :=
  encodePromise_npHard GapTwoCSP_npHard

/-- The perfect-completeness projection-game promise with Frontier's graph encoding. -/
noncomputable def frontierProjectionGameGap : PromiseProblem (List Bool) :=
  encodePromise (Graph.encoding (encPi (encPair encBool (encPi encBool))))
    (GapLabelCover ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
      (Bool × (Fin 6 → Bool)) 1 (1 - 1 / 2 ^ 62))

/-- The incidence reduction on Frontier's typed constraint graphs, with the same
encodings and gap thresholds as the two bitstring promises. -/
theorem frontierBinaryCSP_reduces_projectionGame :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (Graph.encoding (encPi (encPair encBool (encPi encBool))))
      (GapTwoCSP (Bool × (Fin 6 → Bool)) (1 - 1 / 2 ^ 61))
      (GapLabelCover ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
        (Bool × (Fin 6 → Bool)) 1 (1 - 1 / 2 ^ 62)) := by
  classical
  let A := Bool × (Fin 6 → Bool)
  let e := Fintype.equivFin (A × A)
  let pairs : List (A × A) := List.ofFn e.symm
  have hpairs (p : A × A) : p ∈ pairs :=
    List.mem_ofFn.mpr ⟨e p, e.symm_apply_apply p⟩
  have hab : (false, fun _ : Fin 6 => false) ≠ (true, fun _ : Fin 6 => false) :=
    fun h => Bool.noConfusion (congrArg Prod.fst h)
  rw [← show (1 + (1 - 1 / 2 ^ 61) : ℝ) / 2 = 1 - 1 / 2 ^ 62 by norm_num]
  exact polyTimeReducible_GapTwoCSP_GapLabelCover pairs hpairs
    (false, fun _ => false) (true, fun _ => false) hab
    (encPair encBool (encPi encBool)) (1 - 1 / 2 ^ 61)

theorem frontierProjectionGameGap_npHard :
    PromiseProblem.NPHard encBits frontierProjectionGameGap :=
  encodePromise_npHard (GapTwoCSP_npHard.trans frontierBinaryCSP_reduces_projectionGame)

theorem frontierBinaryCSPGap_reduces_projectionGameGap :
    PromiseProblem.PolyTimeReducible encBits encBits
      frontierBinaryCSPGap frontierProjectionGameGap :=
  encodePromise_reduces (graphDecoder (finiteConstraintDecoder encConstraintTable))
    frontierBinaryCSP_reduces_projectionGame

end PCP.Dinur
