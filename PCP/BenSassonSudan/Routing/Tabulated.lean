import PCP.BenSassonSudan.Routing.Benes

/-!
# Tabulated Linial--Tarsi routing

The functional Phase-1 iteration `LTState.next` of the Linial--Tarsi routing construction
recomputes earlier common columns whenever a later column queries its windows. The
definitions here store each stage as a table of its values on the whole Boolean cube
(in numeric input order) before advancing to the next stage, and assemble the column
stream `[A | W | Uᴿ | B]` from the stored tables. `TabulatedCorrect` shows that the
tables agree with the functional construction.
-/

namespace PCP.BenSassonSudan
section

section Tabulated

variable {k : ℕ} [NeZero k]

/-- The values of a word map in numeric input order. -/
def tableWindow (f : (Fin k → Bool) → (Fin k → Bool)) : List (Fin k → Bool) :=
  List.ofFn (fun i : Fin (2 ^ k) => f (wordOfNat k i.val))

/-- The values of a Boolean column in numeric input order. -/
def tableBoolWindow (f : (Fin k → Bool) → Bool) : List Bool :=
  List.ofFn (fun i : Fin (2 ^ k) => f (wordOfNat k i.val))

/-- Read a word-map table at the numeric address of `x`. -/
def tableWordAt (xs : List (Fin k → Bool)) (hlen : xs.length = 2 ^ k)
    (x : Fin k → Bool) : Fin k → Bool :=
  xs.get ⟨wnum x, by rw [hlen]; exact wnum_lt_two_pow x⟩

/-- Read a Boolean-column table at the numeric address of `x`. -/
def tableBoolAt (xs : List Bool) (x : Fin k → Bool) : Bool :=
  xs.getD (wnum x) false

omit [NeZero k] in
theorem tableWindow_length (f : (Fin k → Bool) → (Fin k → Bool)) :
    (tableWindow f).length = 2 ^ k := by
  simp [tableWindow]

omit [NeZero k] in
@[simp] theorem tableWindow_at (f : (Fin k → Bool) → (Fin k → Bool))
    (x : Fin k → Bool) :
    tableWordAt (tableWindow f) (tableWindow_length f) x = f x := by
  simp [tableWordAt, tableWindow, wordOfNat_wnum]

omit [NeZero k] in
theorem tableBoolWindow_length (f : (Fin k → Bool) → Bool) :
    (tableBoolWindow f).length = 2 ^ k := by
  simp [tableBoolWindow]

omit [NeZero k] in
@[simp] theorem tableBoolWindow_at (f : (Fin k → Bool) → Bool)
    (x : Fin k → Bool) :
    tableBoolAt (tableBoolWindow f) x = f x := by
  simp [tableBoolAt, tableBoolWindow, wordOfNat_wnum, wnum_lt_two_pow]

/-- A tabulated forward and backward window, together with columns already
computed by Phase 1. The proof fields certify that the lookup maps remain
bijective; they are erased from evaluation. -/
structure TabulatedLTState where
  fwd : List (Fin k → Bool)
  fwd_length : fwd.length = 2 ^ k
  bwd : List (Fin k → Bool)
  bwd_length : bwd.length = 2 ^ k
  columns : List (List Bool)
  hfwd : Function.Bijective (tableWordAt fwd fwd_length)
  hbwd : Function.Bijective (tableWordAt bwd bwd_length)

/-- The initial forward identity window and backward target window. -/
def tableInit (σ : Equiv.Perm (Fin k → Bool)) : TabulatedLTState (k := k) where
  fwd := tableWindow id
  fwd_length := tableWindow_length id
  bwd := tableWindow σ
  bwd_length := tableWindow_length σ
  columns := []
  hfwd := by
    change Function.Bijective (fun x => tableWordAt
      (tableWindow (fun y : Fin k → Bool => y))
      (tableWindow_length (fun y : Fin k → Bool => y)) x)
    have heq : tableWordAt (tableWindow (fun y : Fin k → Bool => y))
        (tableWindow_length (fun y : Fin k → Bool => y)) =
        (fun y : Fin k → Bool => y) := by
      funext x
      exact tableWindow_at (fun y => y) x
    rw [heq]
    exact Function.bijective_id
  hbwd := by
    change Function.Bijective (fun x => tableWordAt (tableWindow σ)
      (tableWindow_length σ) x)
    have heq : tableWordAt (tableWindow σ) (tableWindow_length σ) = σ := by
      funext x
      exact tableWindow_at σ x
    rw [heq]
    exact σ.bijective

/-- The common column (Linial--Tarsi Lemma 3.1, `commonColumn`) for the current pair of
tabulated windows. -/
def tableStepColumn (s : TabulatedLTState (k := k)) :
    (Fin k → Bool) → Bool := commonColumn s.hfwd s.hbwd

/-- The table of the forward window after one Phase-1 update: each word shifted, with the
common column written into the first coordinate. -/
def tableStepForward (s : TabulatedLTState (k := k)) : List (Fin k → Bool) :=
  tableWindow (fun x =>
    stepWord (tableWordAt s.fwd s.fwd_length x) (tableStepColumn s x))

/-- The table of the backward window after one Phase-1 update: each word shifted back, with
the common column written into the last coordinate. -/
def tableStepBackward (s : TabulatedLTState (k := k)) : List (Fin k → Bool) :=
  tableWindow (fun x =>
    unstepWord (tableWordAt s.bwd s.bwd_length x) (tableStepColumn s x))

/-- The stored Phase-1 columns extended by the table of the current common column. -/
def tableStepColumns (s : TabulatedLTState (k := k)) : List (List Bool) :=
  s.columns ++ [tableBoolWindow (tableStepColumn s)]

/-- One tabulated Phase-1 update. It records the common column for every word, then
snapshots the two extended windows before the next round. -/
def tableStep (s : TabulatedLTState (k := k)) : TabulatedLTState (k := k) :=
  let c := tableStepColumn s
  { fwd := tableStepForward s
    fwd_length := tableWindow_length _
    bwd := tableStepBackward s
    bwd_length := tableWindow_length _
    columns := tableStepColumns s
    hfwd := by
      have hc := commonColumn_spec s.hfwd s.hbwd
      change Function.Bijective (tableWordAt
        (tableWindow (fun x => stepWord (tableWordAt s.fwd s.fwd_length x) (c x)))
        (tableWindow_length _))
      have heq : tableWordAt
          (tableWindow (fun x => stepWord (tableWordAt s.fwd s.fwd_length x) (c x)))
          (tableWindow_length _) =
          (fun x => stepWord (tableWordAt s.fwd s.fwd_length x) (c x)) := by
        funext x
        exact tableWindow_at _ x
      rw [heq]
      exact hc.1
    hbwd := by
      have hc := commonColumn_spec s.hfwd s.hbwd
      change Function.Bijective (tableWordAt
        (tableWindow (fun x => unstepWord (tableWordAt s.bwd s.bwd_length x) (c x)))
        (tableWindow_length _))
      have heq : tableWordAt
          (tableWindow (fun x => unstepWord (tableWordAt s.bwd s.bwd_length x) (c x)))
          (tableWindow_length _) =
          (fun x => unstepWord (tableWordAt s.bwd s.bwd_length x) (c x)) := by
        funext x
        exact tableWindow_at _ x
      rw [heq]
      exact hc.2 }

/-- The first `i` Phase-1 columns and their resulting tabulated windows. -/
def tableIter (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    TabulatedLTState (k := k) := tableStep^[i] (tableInit σ)

/-- Read the `i`-th one-based Phase-1 column from a completed table state. -/
def tableColumnAt (s : TabulatedLTState (k := k)) (i : ℕ)
    (x : Fin k → Bool) : Bool :=
  tableBoolAt (s.columns.getD (i - 1) []) x

/-- The folded Phase-2 column computed from the stored Phase-1 columns. -/
def tabulatedW (s : TabulatedLTState (k := k)) (i : ℕ)
    (x : Fin k → Bool) : Bool :=
  if 2 * i ≤ k - 1 then tableColumnAt s i x
  else if i < k - 1 then
    xor (tableColumnAt s i x) (tableColumnAt s (k - 1 - i) x)
  else xor (tableColumnAt s i x) (x (firstBit : Fin k))

/-- The complete `[A | W | Uᴿ | B]` stream from the tabulated Phase-1 state. -/
def tabulatedLTCol (s : TabulatedLTState (k := k))
    (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) : (Fin k → Bool) → Bool :=
  fun x => if h : p < k then x ⟨k - 1 - p, by omega⟩
    else if h2 : p ≤ 2 * k - 2 then tabulatedW s (p - (k - 1)) x
    else if h3 : p ≤ 3 * k - 3 then tableColumnAt s (3 * k - 2 - p) x
    else σ x ⟨4 * k - 3 - p, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩

end Tabulated

end
end PCP.BenSassonSudan
