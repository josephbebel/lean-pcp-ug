import Codes.Spielman.Recursive
import Codes.Spielman.Basic
import Codes.Spielman.SharedLocalCircuit

/-!
# Graph-wide Tanner check circuits

The circuit form of the check part of Definition 16 of Spielman, *Linear-time encodable and
decodable error-correcting codes*.  A shared local circuit is applied
to each ordered neighborhood of a right vertex through a wire circuit, and the resulting
right-vertex circuits are assembled in parallel (`tannerCheckCircuit`).  The output indices are
`Fin (checkLength * right)`; `parallelFixedOutput_evalOutputs_apply` records how the blocks are
ordered.
-/

namespace Codes.Spielman

noncomputable section

open SharedBinaryEncoderCircuit

/-- The parallel composition of `right` circuits with a common input and `checkLength` outputs each,
with the outputs concatenated in vertex order into `checkLength * right` outputs. -/
def parallelFixedOutput {inputs checkLength : ℕ} : {right : ℕ} →
    (Fin right → SharedBinaryEncoderCircuit inputs checkLength) →
      SharedBinaryEncoderCircuit inputs (checkLength * right)
  | 0, _ => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | right + 1, C =>
      castOutputs (Nat.mul_succ checkLength right).symm
        (parallel
          (parallelFixedOutput (fun v => C v.castSucc))
          (C (Fin.last right)))

theorem parallelFixedOutput_succ_evalOutputs
    {inputs checkLength right : ℕ}
    (C : Fin (right + 1) → SharedBinaryEncoderCircuit inputs checkLength)
    (x : Fin inputs → Bool) :
    (parallelFixedOutput C).evalOutputs x =
      fun j =>
        Fin.append
          ((parallelFixedOutput (fun v => C v.castSucc)).evalOutputs x)
          ((C (Fin.last right)).evalOutputs x)
          (Fin.cast (Nat.mul_succ checkLength right) j) := by
  simp only [parallelFixedOutput, castOutputs_evalOutputs,
    parallel_evalOutputs]

theorem parallelFixedOutput_size_le
    {inputs checkLength right : ℕ}
    (C : Fin right → SharedBinaryEncoderCircuit inputs checkLength)
    (B : ℕ) (hC : ∀ v, (C v).size ≤ B) :
    (parallelFixedOutput C).size ≤ right * B := by
  induction right with
  | zero => simp [parallelFixedOutput, wireCircuit_size]
  | succ right ih =>
      have htail := ih (fun v => C v.castSucc) (fun v => hC v.castSucc)
      have hlast := hC (Fin.last right)
      simp only [parallelFixedOutput, castOutputs_size, parallel_size]
      calc
        (parallelFixedOutput (fun v => C v.castSucc)).size +
              (C (Fin.last right)).size ≤ right * B + B :=
          Nat.add_le_add htail hlast
        _ = (right + 1) * B := by ring

/-- The output index of check bit `q` of vertex `v` in `parallelFixedOutput`.  The check block is
vertex-major: the `checkLength` outputs of vertex `v` occupy the interval starting at
`checkLength * v`. -/

def parallelFixedOutputIndex {checkLength right : ℕ}
    (v : Fin right) (q : Fin checkLength) : Fin (checkLength * right) :=
  ⟨checkLength * (v : ℕ) + (q : ℕ), by
    have hv : (v : ℕ) < right := v.isLt
    have hq : (q : ℕ) < checkLength := q.isLt
    have hcheck : 0 < checkLength := by omega
    have hstep : checkLength * (v : ℕ) + (q : ℕ) <
        checkLength * (v : ℕ) + checkLength := Nat.add_lt_add_left hq _
    have hvr : (v : ℕ) + 1 ≤ right := by omega
    have hmul : checkLength * (v : ℕ) + checkLength ≤ checkLength * right := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left checkLength hvr
    exact lt_of_lt_of_le hstep hmul⟩

theorem parallelFixedOutputIndex_pair_injective
    {checkLength right : ℕ} (hcheck : 0 < checkLength) :
    Function.Injective (fun p : Fin right × Fin checkLength =>
      parallelFixedOutputIndex p.1 p.2) := by
  intro a b h
  have hdiv := congrArg (fun z : Fin (checkLength * right) => z.val / checkLength) h
  have hmod := congrArg (fun z : Fin (checkLength * right) => z.val % checkLength) h
  have hdiv' : a.1.val = b.1.val := by
    simpa [parallelFixedOutputIndex, Nat.mul_add_div hcheck,
      Nat.div_eq_of_lt a.2.isLt, Nat.div_eq_of_lt b.2.isLt] using hdiv
  have hmod' : a.2.val = b.2.val := by
    simpa [parallelFixedOutputIndex, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] using hmod
  apply Prod.ext
  · exact Fin.ext hdiv'
  · exact Fin.ext hmod'

theorem parallelFixedOutput_evalOutputs_apply
    {inputs checkLength right : ℕ}
    (C : Fin right → SharedBinaryEncoderCircuit inputs checkLength)
    (x : Fin inputs → Bool) (v : Fin right) (q : Fin checkLength) :
    (parallelFixedOutput C).evalOutputs x (parallelFixedOutputIndex v q) =
      (C v).evalOutputs x q := by
  induction right with
  | zero => exact Fin.elim0 v
  | succ right ih =>
      rw [parallelFixedOutput_succ_evalOutputs]
      refine Fin.lastCases ?_ (fun v => ?_) v
      · have hidx : Fin.cast (Nat.mul_succ checkLength right)
              (parallelFixedOutputIndex (Fin.last right) q) =
            Fin.natAdd (checkLength * right) q := by
          ext
          rfl
        change Fin.append
            ((parallelFixedOutput (fun v => C v.castSucc)).evalOutputs x)
            ((C (Fin.last right)).evalOutputs x)
            (Fin.cast (Nat.mul_succ checkLength right)
              (parallelFixedOutputIndex (Fin.last right) q)) = _
        rw [hidx, Fin.append_right]
      · have hidx : Fin.cast (Nat.mul_succ checkLength right)
              (parallelFixedOutputIndex v.castSucc q) =
            Fin.castAdd checkLength (parallelFixedOutputIndex v q) := by
          ext
          rfl
        change Fin.append
            ((parallelFixedOutput (fun v => C v.castSucc)).evalOutputs x)
            ((C (Fin.last right)).evalOutputs x)
            (Fin.cast (Nat.mul_succ checkLength right)
              (parallelFixedOutputIndex v.castSucc q)) = _
        rw [hidx, Fin.append_left]
        exact ih (fun u => C u.castSucc) v

/-- The circuit computing the local checks at right vertex `v`: the local circuit `C` applied to
the message bits on the ordered neighborhood of `v`. -/
def tannerNeighborhoodCircuit
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) (v : Fin right) :
    SharedBinaryEncoderCircuit message checkLength :=
  compose (wireCircuit (G.neighborhood v)) C

theorem tannerNeighborhoodCircuit_evalOutputs
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength)
    (v : Fin right) (x : Fin message → Bool) :
    (tannerNeighborhoodCircuit G C v).evalOutputs x =
      C.evalOutputs (fun i => x (G.neighborhood v i)) := by
  simp [tannerNeighborhoodCircuit, compose_evalOutputs, wireCircuit_evalOutputs]

theorem tannerNeighborhoodCircuit_size
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) (v : Fin right) :
    (tannerNeighborhoodCircuit G C v).size = C.size := by
  simp [tannerNeighborhoodCircuit, compose_size, wireCircuit_size]

/-- The Tanner check circuit of `G` with local circuit `C`: the local check circuits of all right
vertices in parallel, with outputs indexed vertex-major. -/
def tannerCheckCircuit
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    SharedBinaryEncoderCircuit message (checkLength * right) :=
  parallelFixedOutput (tannerNeighborhoodCircuit G C)

theorem tannerCheckCircuit_size_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    (tannerCheckCircuit G C).size ≤ right * C.size := by
  apply parallelFixedOutput_size_le (tannerNeighborhoodCircuit G C) C.size
  intro v
  rw [tannerNeighborhoodCircuit_size]

/-- The error-reduction layer whose check word is computed by `tannerCheckCircuit G C`. -/
def tannerErrorReductionLayer
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    ErrorReductionLayer message (checkLength * right) where
  circuit := tannerCheckCircuit G C

theorem tannerErrorReductionLayer_size_le
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    (tannerErrorReductionLayer G C).circuit.size ≤ right * C.size := by
  exact tannerCheckCircuit_size_le G C

end
end Codes.Spielman
