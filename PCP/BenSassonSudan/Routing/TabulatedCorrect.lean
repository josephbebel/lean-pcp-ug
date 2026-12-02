import PCP.BenSassonSudan.Routing.Tabulated

/-!
# Correctness of tabulated Linial--Tarsi routing

The tabulated loop of `PCP.BenSassonSudan.Routing.Tabulated` has the same forward and
backward windows as the functional Linial--Tarsi construction (`tableIter_toLT`), and its
column stream equals `ltCol` (`tabulatedLTCol_eq_ltCol`). Each pair of adjacent windows
determines a copy stage of the routing circuit; the resulting `3k - 2` stages route the
permutation `σ` (`tabulatedRouteSteps_correct`).
-/

namespace PCP.BenSassonSudan
section

section Correct

variable {k : ℕ} [NeZero k]

/-- Read the two tabulated maps as the semantic Linial--Tarsi state. -/
def TabulatedLTState.toLT (s : TabulatedLTState (k := k)) : LTState k where
  fwd := tableWordAt s.fwd s.fwd_length
  bwd := tableWordAt s.bwd s.bwd_length
  hfwd := s.hfwd
  hbwd := s.hbwd

theorem LTState.eq_of_maps (a b : LTState k)
    (hf : a.fwd = b.fwd) (hb : a.bwd = b.bwd) : a = b := by
  cases a with
  | mk af ab ahf ahb =>
    cases b with
    | mk bf bb bhf bhb =>
      dsimp at hf hb
      cases hf
      cases hb
      rfl

/-- The table initialization is the identity/target pair of Phase 1. -/
theorem tableInit_toLT (σ : Equiv.Perm (Fin k → Bool)) :
    (tableInit σ).toLT = ltInit σ := by
  apply LTState.eq_of_maps
  · funext x
    simp [TabulatedLTState.toLT, tableInit, ltInit]
  · funext x
    simp [TabulatedLTState.toLT, tableInit, ltInit]

/-- One table update is exactly one Linial--Tarsi update. -/
theorem tableStep_toLT (s : TabulatedLTState (k := k)) :
    (tableStep s).toLT = s.toLT.next := by
  apply LTState.eq_of_maps
  · funext x
    simp [TabulatedLTState.toLT, tableStep, tableStepForward, tableStepColumn,
      LTState.next, LTState.col]
  · funext x
    simp [TabulatedLTState.toLT, tableStep, tableStepBackward, tableStepColumn,
      LTState.next, LTState.col]

/-- The materialized loop has exactly the mathematical windows at every round. -/
theorem tableIter_toLT (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    (tableIter σ i).toLT = ltIter σ i := by
  induction i with
  | zero => exact tableInit_toLT σ
  | succ i ih =>
    rw [show tableIter σ (i + 1) = tableStep (tableIter σ i) from
      Function.iterate_succ_apply' _ _ _, tableStep_toLT, ih, ltIter_succ]

/-- The table loop stores the Phase-1 columns in chronological order. -/
theorem tableIter_columns (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    (tableIter σ i).columns =
      (List.range i).map (fun j => tableBoolWindow ((ltIter σ j).col)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show tableIter σ (i + 1) = tableStep (tableIter σ i) from
      Function.iterate_succ_apply' _ _ _]
    change (tableIter σ i).columns ++
      [tableBoolWindow ((tableIter σ i).toLT.col)] = _
    rw [congrArg LTState.col (tableIter_toLT σ i)]
    rw [ih]
    simp [List.range_succ, List.map_append]

/-- A stored row is the corresponding one-based Phase-1 column. -/
theorem tableColumnAt_ltU (σ : Equiv.Perm (Fin k → Bool))
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ k - 1) (x : Fin k → Bool) :
    tableColumnAt (tableIter σ (k - 1)) i x = ltU σ i x := by
  have hix : i - 1 < k - 1 := by omega
  simp [tableColumnAt, tableIter_columns, hix, ltU]

/-- The stored Phase-1 rows produce the paper's folded Phase-2 column. -/
theorem tabulatedW_eq_ltW (σ : Equiv.Perm (Fin k → Bool))
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ k - 1) (x : Fin k → Bool) :
    tabulatedW (tableIter σ (k - 1)) i x = ltW σ i x := by
  by_cases hsmall : 2 * i ≤ k - 1
  · simp only [tabulatedW, ltW, hsmall, ite_true,
      tableColumnAt_ltU σ i hi0 hi x]
  · by_cases hmid : i < k - 1
    · have hj0 : 0 < k - 1 - i := by omega
      have hj : k - 1 - i ≤ k - 1 := by omega
      simp only [tabulatedW, ltW, hsmall, ite_false, hmid, ite_true,
        tableColumnAt_ltU σ i hi0 hi x,
        tableColumnAt_ltU σ (k - 1 - i) hj0 hj x]
    · simp only [tabulatedW, ltW, hsmall, ite_false, hmid,
        tableColumnAt_ltU σ i hi0 hi x]

/-- The materialized Boolean stream is the paper's complete column stream. -/
theorem tabulatedLTCol_eq_ltCol (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) :
    tabulatedLTCol (tableIter σ (k - 1)) σ p = ltCol σ p := by
  funext x
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  by_cases hA : p < k
  · simp only [tabulatedLTCol, ltCol, hA, dite_true]
  · by_cases hW : p ≤ 2 * k - 2
    · have hi0 : 0 < p - (k - 1) := by omega
      have hi : p - (k - 1) ≤ k - 1 := by omega
      simp only [tabulatedLTCol, ltCol, hA, dite_false, hW, dite_true,
        tabulatedW_eq_ltW σ (p - (k - 1)) hi0 hi x]
    · by_cases hU : p ≤ 3 * k - 3
      · have hi0 : 0 < 3 * k - 2 - p := by omega
        have hi : 3 * k - 2 - p ≤ k - 1 := by omega
        simp only [tabulatedLTCol, ltCol, hA, dite_false, hW, hU,
          dite_true, tableColumnAt_ltU σ (3 * k - 2 - p) hi0 hi x]
      · simp only [tabulatedLTCol, ltCol, hA, dite_false, hW, hU]

/-- A shift-register step is the upper successor of its old word. -/
theorem stepWord_eq_upB (w : Fin k → Bool) (b : Bool) :
    stepWord w b = upB b w := by
  funext j
  by_cases hj : j = firstBit
  · subst j
    simp [stepWord_firstBit, upB]
  · rw [stepWord_apply_of_ne hj, cyclicShift_eq_previous _ hj]
    simp [upB, hj]

theorem dn_stepWord_lastBit (w : Fin k → Bool) (b : Bool) :
    dn (w (lastBit : Fin k)) (stepWord w b) = w := by
  rw [stepWord_eq_upB]
  exact dn_upB_self b w

/-- The circuit copy column selected by the previous and next windows. -/
def netStepOfWindowPair (V W : (Fin k → Bool) → (Fin k → Bool)) : NetStep k :=
  netStepCopy (fun v => (V (cubePreimage W v)) (lastBit : Fin k))

/-- One emitted column transports every signal through the window update. -/
theorem netStepOfWindowPair_apply (V W : (Fin k → Bool) → (Fin k → Bool))
    (hW : Function.Bijective W) (c : (Fin k → Bool) → Bool)
    (hstep : ∀ x, W x = stepWord (V x) (c x))
    (signal : (Fin k → Bool) → Bool) (x : Fin k → Bool) :
    (netStepOfWindowPair V W).apply signal (W x) = signal (V x) := by
  change (netStepCopy (fun v => (V (cubePreimage W v)) (lastBit : Fin k))).apply
    signal (W x) = signal (V x)
  rw [netStepCopy_apply]
  rw [cubePreimage_left W hW x, hstep, dn_stepWord_lastBit]

/-- Emit one copy column for each adjacent pair of tabulated windows. -/
def netStepsOfWindows (W : ℕ → (Fin k → Bool) → (Fin k → Bool))
    (m : ℕ) : List (NetStep k) :=
  (List.range m).map (fun t => netStepOfWindowPair (W t) (W (t + 1)))

theorem netStepsOfWindows_length (W : ℕ → (Fin k → Bool) → (Fin k → Bool))
    (m : ℕ) : (netStepsOfWindows W m).length = m := by
  simp [netStepsOfWindows]

/-- The emitted columns carry a signal from the first window to the last. -/
theorem netStepsOfWindows_run (W : ℕ → (Fin k → Bool) → (Fin k → Bool))
    (c : ℕ → (Fin k → Bool) → Bool) (m : ℕ)
    (hbij : ∀ t < m, Function.Bijective (W (t + 1)))
    (hstep : ∀ t < m, ∀ x, W (t + 1) x = stepWord (W t x) (c t x))
    (signal : (Fin k → Bool) → Bool) (x : Fin k → Bool) :
    runCircuit (netStepsOfWindows W m) signal (W m x) = signal (W 0 x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlist : netStepsOfWindows W (m + 1) =
        netStepsOfWindows W m ++ [netStepOfWindowPair (W m) (W (m + 1))] := by
      simp [netStepsOfWindows, List.range_succ]
    rw [hlist, runCircuit_concat]
    rw [netStepOfWindowPair_apply (W m) (W (m + 1))
      (hbij m (by omega)) (c m) (hstep m (by omega))
      (runCircuit (netStepsOfWindows W m) signal) x]
    exact ih (fun t ht => hbij t (by omega))
      (fun t ht => hstep t (by omega))

/-- The `3k - 2` copy stages emitted from the windows of the tabulated column stream. -/
def tabulatedRouteSteps (σ : Equiv.Perm (Fin k → Bool)) : List (NetStep k) :=
  netStepsOfWindows
    (fun t => windowAt (tabulatedLTCol (tableIter σ (k - 1)) σ) t)
    (3 * k - 2)

theorem tabulatedRouteSteps_length (σ : Equiv.Perm (Fin k → Bool)) :
    (tabulatedRouteSteps σ).length = 3 * k - 2 := by
  exact netStepsOfWindows_length _ _

/-- The emitted copy stages route `σ`: running them on any signal moves the value at `x` to
`σ x`. -/
theorem tabulatedRouteSteps_correct (σ : Equiv.Perm (Fin k → Bool))
    (signal : (Fin k → Bool) → Bool) (x : Fin k → Bool) :
    runCircuit (tabulatedRouteSteps σ) signal (σ x) = signal x := by
  let C := tabulatedLTCol (tableIter σ (k - 1)) σ
  let W := fun t => windowAt C t
  have hC : C = ltCol σ := by
    funext p
    exact tabulatedLTCol_eq_ltCol σ p
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h0 : W 0 = id := by
    funext y j
    have hjk : j.val < k := j.isLt
    change windowAt C 0 y j = y j
    rw [hC, windowAt_apply, ltCol_A σ (by omega)]
    exact congrArg y
      (Fin.ext (show k - 1 - (0 + (k - 1 - j.val)) = j.val from by omega))
  have hm : ∀ y, W (3 * k - 2) y = σ y := by
    intro y
    change windowAt C (3 * k - 2) y = σ y
    rw [hC]
    have h := congrFun (windowAt_ltCol_right σ (s := 3 * k - 2) (by omega)) y
    rw [show 3 * k - 2 - (2 * k - 1) = k - 1 from by omega] at h
    have hb : (⇑σ : (Fin k → Bool) → (Fin k → Bool)) =
        windowAt (ltUB σ) (k - 1 - 0) := ltIter_bwd σ 0 (by omega)
    rw [show k - 1 - 0 = k - 1 from by omega] at hb
    rw [h, ← hb]
  have hbij : ∀ t < 3 * k - 2, Function.Bijective (W (t + 1)) := by
    intro t ht
    change Function.Bijective (windowAt C (t + 1))
    rw [hC]
    by_cases h1 : t + 1 ≤ k - 1
    · exact bijective_windowAt_ltCol_left σ h1
    · by_cases h2 : t + 1 ≤ 2 * k - 2
      · exact bijective_windowAt_ltCol_mid σ (by omega) h2
      · exact bijective_windowAt_ltCol_right σ (by omega) (by omega)
  have hstep : ∀ t < 3 * k - 2, ∀ y,
      W (t + 1) y = stepWord (W t y) (C (t + k) y) := by
    intro t _ y
    exact windowAt_succ C t y
  change runCircuit (netStepsOfWindows W (3 * k - 2)) signal (σ x) = signal x
  rw [← hm x, netStepsOfWindows_run W (fun t => C (t + k)) (3 * k - 2)
    hbij hstep signal x, h0]
  rfl

end Correct

end
end PCP.BenSassonSudan
