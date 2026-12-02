import PCP.BGHSV05.Circuit.Presentation

/-!
# Conjunction of circuit-presented languages

`andCircuit` places two circuits behind disjoint input blocks and appends one AND gate to their
outputs, with `andCircuit_satByInput_iff` describing its value.
`CircuitPresentation.andDisjoint` uses it to present the conjunction of two circuit-presented pair
languages on consecutive input blocks, with gate count `g₁ + g₂ + 1`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Conjunction of two disjoint-input circuits -/

/-- Rename the variables a gate reads along a map `f` of variable indices. -/
def mapGate {m m' : ℕ} (f : Fin m → Fin m') : Gate m → Gate m'
  | .andGate j k => .andGate (f j) (f k)
  | .notGate j => .notGate (f j)

@[simp] theorem eval_mapGate {m m' : ℕ} (f : Fin m → Fin m') (g : Gate m)
    (vals : Fin m' → Bool) :
    (mapGate f g).eval vals = g.eval (fun i => vals (f i)) := by
  cases g <;> rfl

theorem mapGate_eq_andGate {m m' : ℕ} (f : Fin m → Fin m') {g : Gate m}
    {j k : Fin m'} (h : mapGate f g = .andGate j k) :
    ∃ a b : Fin m, g = .andGate a b ∧ j = f a ∧ k = f b := by
  cases g with
  | andGate a b =>
      simp only [mapGate, Gate.andGate.injEq] at h
      exact ⟨a, b, rfl, h.1.symm, h.2.symm⟩
  | notGate a => simp [mapGate] at h

/-- Where the variables of the left circuit go in the conjunction circuit, whose variables are the
`n₁` left inputs, the `n₂` right inputs, the `g₁` left gates, the `g₂` right gates and the final
`and` gate, in that order: input `v < n₁` stays at `v`, and gate `n₁ + j` goes to `n₁ + n₂ + j`. -/
def andLeftRef (n₁ n₂ g₁ g₂ : ℕ) : Fin (n₁ + g₁) → Fin (n₁ + n₂ + (g₁ + g₂ + 1)) :=
  fun v =>
    if h : (v : ℕ) < n₁ then
      ⟨v, by omega⟩
    else
      ⟨n₁ + n₂ + ((v : ℕ) - n₁), by omega⟩

/-- Where the variables of the right circuit go in the conjunction circuit (layout as in
`andLeftRef`): input `v < n₂` goes to `n₁ + v`, and gate `n₂ + j` goes to `n₁ + n₂ + g₁ + j`. -/
def andRightRef (n₁ n₂ g₁ g₂ : ℕ) : Fin (n₂ + g₂) → Fin (n₁ + n₂ + (g₁ + g₂ + 1)) :=
  fun v =>
    if h : (v : ℕ) < n₂ then
      ⟨n₁ + (v : ℕ), by omega⟩
    else
      ⟨n₁ + n₂ + g₁ + ((v : ℕ) - n₂), by omega⟩

@[simp] theorem andLeftRef_val_of_lt {n₁ n₂ g₁ g₂ : ℕ} {v : Fin (n₁ + g₁)}
    (h : (v : ℕ) < n₁) :
    (andLeftRef n₁ n₂ g₁ g₂ v : ℕ) = v := by
  simp [andLeftRef, h]

@[simp] theorem andLeftRef_val_of_ge {n₁ n₂ g₁ g₂ : ℕ} {v : Fin (n₁ + g₁)}
    (h : n₁ ≤ (v : ℕ)) :
    (andLeftRef n₁ n₂ g₁ g₂ v : ℕ) = n₁ + n₂ + ((v : ℕ) - n₁) := by
  simp [andLeftRef, Nat.not_lt.mpr h]

@[simp] theorem andRightRef_val_of_lt {n₁ n₂ g₁ g₂ : ℕ} {v : Fin (n₂ + g₂)}
    (h : (v : ℕ) < n₂) :
    (andRightRef n₁ n₂ g₁ g₂ v : ℕ) = n₁ + (v : ℕ) := by
  simp [andRightRef, h]

@[simp] theorem andRightRef_val_of_ge {n₁ n₂ g₁ g₂ : ℕ} {v : Fin (n₂ + g₂)}
    (h : n₂ ≤ (v : ℕ)) :
    (andRightRef n₁ n₂ g₁ g₂ v : ℕ) = n₁ + n₂ + g₁ + ((v : ℕ) - n₂) := by
  simp [andRightRef, Nat.not_lt.mpr h]

theorem andLeftRef_injective (n₁ n₂ g₁ g₂ : ℕ) :
    Function.Injective (andLeftRef n₁ n₂ g₁ g₂) := by
  intro a b hab
  apply Fin.ext
  by_cases ha : (a : ℕ) < n₁
  · by_cases hb : (b : ℕ) < n₁
    · simpa [andLeftRef, ha, hb] using congrArg Fin.val hab
    · have := congrArg Fin.val hab
      simp [andLeftRef, ha, hb] at this
      omega
  · by_cases hb : (b : ℕ) < n₁
    · have := congrArg Fin.val hab
      simp [andLeftRef, ha, hb] at this
      omega
    · have := congrArg Fin.val hab
      simp [andLeftRef, ha, hb] at this
      omega

theorem andRightRef_injective (n₁ n₂ g₁ g₂ : ℕ) :
    Function.Injective (andRightRef n₁ n₂ g₁ g₂) := by
  intro a b hab
  apply Fin.ext
  by_cases ha : (a : ℕ) < n₂
  · by_cases hb : (b : ℕ) < n₂
    · simpa [andRightRef, ha, hb] using congrArg Fin.val hab
    · have := congrArg Fin.val hab
      simp [andRightRef, ha, hb] at this
      omega
  · by_cases hb : (b : ℕ) < n₂
    · have := congrArg Fin.val hab
      simp [andRightRef, ha, hb] at this
      omega
    · have := congrArg Fin.val hab
      simp [andRightRef, ha, hb] at this
      omega

theorem andLeftRef_ne_andRightRef {n₁ n₂ g₁ g₂ : ℕ}
    (a : Fin (n₁ + g₁)) (b : Fin (n₂ + g₂)) :
    andLeftRef n₁ n₂ g₁ g₂ a ≠ andRightRef n₁ n₂ g₁ g₂ b := by
  intro hab
  have h := congrArg Fin.val hab
  by_cases ha : (a : ℕ) < n₁ <;> by_cases hb : (b : ℕ) < n₂
  · simp [andLeftRef, andRightRef, ha, hb] at h
    omega
  · simp [andLeftRef, andRightRef, ha, hb] at h
    omega
  · simp [andLeftRef, andRightRef, ha, hb] at h
    omega
  · simp [andLeftRef, andRightRef, ha, hb] at h
    omega

theorem andLeftRef_lt_gate {n₁ n₂ g₁ g₂ s : ℕ} {v : Fin (n₁ + g₁)}
    (_hs : s < g₁) (hv : (v : ℕ) < n₁ + s) :
    (andLeftRef n₁ n₂ g₁ g₂ v : ℕ) < n₁ + n₂ + s := by
  by_cases h : (v : ℕ) < n₁
  · simp [andLeftRef, h]
    omega
  · simp [andLeftRef, h]
    omega

theorem andRightRef_lt_gate {n₁ n₂ g₁ g₂ s : ℕ} {v : Fin (n₂ + g₂)}
    (_hs : s < g₂) (hv : (v : ℕ) < n₂ + s) :
    (andRightRef n₁ n₂ g₁ g₂ v : ℕ) < n₁ + n₂ + g₁ + s := by
  by_cases h : (v : ℕ) < n₂
  · simp [andRightRef, h]
    omega
  · simp [andRightRef, h]
    omega

theorem andLeftRef_lt_block {n₁ n₂ g₁ g₂ : ℕ} (v : Fin (n₁ + g₁)) :
    (andLeftRef n₁ n₂ g₁ g₂ v : ℕ) < n₁ + n₂ + g₁ := by
  by_cases h : (v : ℕ) < n₁
  · simp [andLeftRef, h]
    omega
  · simp [andLeftRef, h]
    omega

theorem andRightRef_lt_block {n₁ n₂ g₁ g₂ : ℕ} (v : Fin (n₂ + g₂)) :
    (andRightRef n₁ n₂ g₁ g₂ v : ℕ) < n₁ + n₂ + g₁ + g₂ := by
  by_cases h : (v : ℕ) < n₂
  · simp [andRightRef, h]
    omega
  · simp [andRightRef, h]
    omega

theorem mapGate_maxRef_lt {m m' bound : ℕ} {f : Fin m → Fin m'} {g : Gate m}
    (h : ∀ v : Fin m, (v : ℕ) ≤ g.maxRef → (f v : ℕ) < bound) :
    (mapGate f g).maxRef < bound := by
  cases g with
  | andGate j k =>
      simp only [mapGate, Gate.maxRef]
      exact max_lt (h j (le_max_left _ _)) (h k (le_max_right _ _))
  | notGate j =>
      simpa [mapGate, Gate.maxRef] using h j le_rfl

/-- Put two circuits behind disjoint input blocks and append one AND gate to their outputs. -/
def andCircuit {n₁ n₂ g₁ g₂ : ℕ} (C₁ : Circuit n₁) (C₂ : Circuit n₂)
    (h₁ : C₁.numVars = n₁ + g₁) (h₂ : C₂.numVars = n₂ + g₂) :
    Circuit (n₁ + n₂) where
  numVars := n₁ + n₂ + (g₁ + g₂ + 1)
  inputs_le := by omega
  gate := fun t =>
    if hleft : (t : ℕ) < g₁ then
      mapGate (andLeftRef n₁ n₂ g₁ g₂ ∘ Fin.cast h₁)
        (C₁.gate ⟨t, by omega⟩)
    else if hright : (t : ℕ) < g₁ + g₂ then
      mapGate (andRightRef n₁ n₂ g₁ g₂ ∘ Fin.cast h₂)
        (C₂.gate ⟨(t : ℕ) - g₁, by omega⟩)
    else
      .andGate
        (andLeftRef n₁ n₂ g₁ g₂ (Fin.cast h₁ C₁.output))
        (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ C₂.output))
  wf := by
    intro t
    split_ifs with hleft hright
    · apply mapGate_maxRef_lt
      intro v hv
      have hwf := C₁.wf ⟨t, by omega⟩
      have href : (Fin.cast h₁ v : ℕ) < n₁ + (t : ℕ) :=
        lt_of_le_of_lt hv hwf
      exact andLeftRef_lt_gate hleft href
    · apply mapGate_maxRef_lt
      intro v hv
      have hwf := C₂.wf ⟨(t : ℕ) - g₁, by omega⟩
      have href : (Fin.cast h₂ v : ℕ) < n₂ + ((t : ℕ) - g₁) :=
        lt_of_le_of_lt hv hwf
      have hs : (t : ℕ) - g₁ < g₂ := by omega
      have := andRightRef_lt_gate (n₁ := n₁) (g₁ := g₁) hs href
      change (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ v) : ℕ) <
        n₁ + n₂ + (t : ℕ)
      omega
    · simp only [Gate.maxRef]
      apply max_lt
      · have := andLeftRef_lt_block (n₂ := n₂) (g₂ := g₂) (Fin.cast h₁ C₁.output)
        omega
      · have := andRightRef_lt_block (n₁ := n₁) (g₁ := g₁) (Fin.cast h₂ C₂.output)
        omega
  andDistinct := by
    intro t j k he
    split_ifs at he with hleft hright
    · obtain ⟨a, b, hg, rfl, rfl⟩ := mapGate_eq_andGate _ he
      exact fun hab => C₁.andDistinct ⟨t, by omega⟩ a b hg
        (((andLeftRef_injective n₁ n₂ g₁ g₂).comp (Fin.cast_injective h₁)) hab)
    · obtain ⟨a, b, hg, rfl, rfl⟩ := mapGate_eq_andGate _ he
      exact fun hab => C₂.andDistinct ⟨(t : ℕ) - g₁, by omega⟩ a b hg
        (((andRightRef_injective n₁ n₂ g₁ g₂).comp (Fin.cast_injective h₂)) hab)
    · simp only [Gate.andGate.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact andLeftRef_ne_andRightRef _ _
  output :=
    ⟨n₁ + n₂ + g₁ + g₂, by omega⟩

@[simp] theorem andCircuit_numVars {n₁ n₂ g₁ g₂ : ℕ} (C₁ : Circuit n₁) (C₂ : Circuit n₂)
    (h₁ : C₁.numVars = n₁ + g₁) (h₂ : C₂.numVars = n₂ + g₂) :
    (andCircuit C₁ C₂ h₁ h₂).numVars = n₁ + n₂ + (g₁ + g₂ + 1) := rfl

theorem andCircuit_value_left {n₁ n₂ g₁ g₂ : ℕ} (C₁ : Circuit n₁) (C₂ : Circuit n₂)
    (h₁ : C₁.numVars = n₁ + g₁) (h₂ : C₂.numVars = n₂ + g₂)
    (inp : Fin (n₁ + n₂) → Bool) (v : Fin C₁.numVars) :
    (andCircuit C₁ C₂ h₁ h₂).value inp
        (andLeftRef n₁ n₂ g₁ g₂ (Fin.cast h₁ v)) =
      C₁.value (fun i => inp (Fin.castAdd n₂ i)) v := by
  induction v using Fin.strong_induction_on with
  | h v ih =>
      by_cases hv : (v : ℕ) < n₁
      · rw [Circuit.value_input (andCircuit C₁ C₂ h₁ h₂) inp
          (andLeftRef n₁ n₂ g₁ g₂ (Fin.cast h₁ v)) (by
            simp [andCircuit, andLeftRef, hv]
            omega)]
        rw [Circuit.value_input C₁ _ v hv]
        congr 1
        apply Fin.ext
        simp [andLeftRef, hv]
      · let s : ℕ := (v : ℕ) - n₁
        have hs : s < g₁ := by
          have := v.2
          omega
        let t₁ : Fin (C₁.numVars - n₁) := ⟨s, by rw [h₁]; omega⟩
        let t : Fin ((andCircuit C₁ C₂ h₁ h₂).numVars - (n₁ + n₂)) :=
          ⟨s, by simp [andCircuit]; omega⟩
        have hv₁ : (v : ℕ) = n₁ + (t₁ : ℕ) := by simp [t₁, s]; omega
        have hv' :
            (andLeftRef n₁ n₂ g₁ g₂ (Fin.cast h₁ v) : ℕ) =
              n₁ + n₂ + (t : ℕ) := by
          simp [t, s, andLeftRef, hv]
        rw [Circuit.value_gate _ inp t _ hv']
        rw [Circuit.value_gate C₁ (fun i => inp (Fin.castAdd n₂ i)) t₁ v hv₁]
        have hgate :
            (andCircuit C₁ C₂ h₁ h₂).gate t =
              mapGate (andLeftRef n₁ n₂ g₁ g₂ ∘ Fin.cast h₁) (C₁.gate t₁) := by
          simp [andCircuit, t, t₁, hs]
        rw [hgate]
        cases hg : C₁.gate t₁ with
        | andGate a b =>
            have hwf := C₁.wf t₁
            rw [hg] at hwf
            have ha : a < v := by
              apply Fin.mk_lt_mk.mpr
              exact lt_of_le_of_lt (le_max_left _ _) (hv₁ ▸ hwf)
            have hb : b < v := by
              apply Fin.mk_lt_mk.mpr
              exact lt_of_le_of_lt (le_max_right _ _) (hv₁ ▸ hwf)
            simp only [mapGate, Gate.eval, Function.comp_apply]
            rw [ih a ha, ih b hb]
        | notGate a =>
            have hwf := C₁.wf t₁
            rw [hg] at hwf
            have ha : a < v := by
              apply Fin.mk_lt_mk.mpr
              exact hv₁ ▸ hwf
            simp only [mapGate, Gate.eval, Function.comp_apply]
            rw [ih a ha]

theorem andCircuit_value_right {n₁ n₂ g₁ g₂ : ℕ} (C₁ : Circuit n₁) (C₂ : Circuit n₂)
    (h₁ : C₁.numVars = n₁ + g₁) (h₂ : C₂.numVars = n₂ + g₂)
    (inp : Fin (n₁ + n₂) → Bool) (v : Fin C₂.numVars) :
    (andCircuit C₁ C₂ h₁ h₂).value inp
        (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ v)) =
      C₂.value (fun i => inp (Fin.natAdd n₁ i)) v := by
  induction v using Fin.strong_induction_on with
  | h v ih =>
      by_cases hv : (v : ℕ) < n₂
      · rw [Circuit.value_input (andCircuit C₁ C₂ h₁ h₂) inp
          (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ v)) (by
            simp [andCircuit, andRightRef, hv])]
        rw [Circuit.value_input C₂ _ v hv]
        congr 1
        apply Fin.ext
        simp [andRightRef, hv]
      · let s : ℕ := (v : ℕ) - n₂
        have hs : s < g₂ := by
          have := v.2
          omega
        let t₂ : Fin (C₂.numVars - n₂) := ⟨s, by rw [h₂]; omega⟩
        let t : Fin ((andCircuit C₁ C₂ h₁ h₂).numVars - (n₁ + n₂)) :=
          ⟨g₁ + s, by simp [andCircuit]; omega⟩
        have hv₂ : (v : ℕ) = n₂ + (t₂ : ℕ) := by simp [t₂, s]; omega
        have hv' :
            (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ v) : ℕ) =
              n₁ + n₂ + (t : ℕ) := by
          simp [t, s, andRightRef, hv]
          omega
        rw [Circuit.value_gate _ inp t _ hv']
        rw [Circuit.value_gate C₂ (fun i => inp (Fin.natAdd n₁ i)) t₂ v hv₂]
        have hgate :
            (andCircuit C₁ C₂ h₁ h₂).gate t =
              mapGate (andRightRef n₁ n₂ g₁ g₂ ∘ Fin.cast h₂) (C₂.gate t₂) := by
          simp [andCircuit, t, t₂, hs]
        rw [hgate]
        cases hg : C₂.gate t₂ with
        | andGate a b =>
            have hwf := C₂.wf t₂
            rw [hg] at hwf
            have ha : a < v := by
              apply Fin.mk_lt_mk.mpr
              exact lt_of_le_of_lt (le_max_left _ _) (hv₂ ▸ hwf)
            have hb : b < v := by
              apply Fin.mk_lt_mk.mpr
              exact lt_of_le_of_lt (le_max_right _ _) (hv₂ ▸ hwf)
            simp only [mapGate, Gate.eval, Function.comp_apply]
            rw [ih a ha, ih b hb]
        | notGate a =>
            have hwf := C₂.wf t₂
            rw [hg] at hwf
            have ha : a < v := by
              apply Fin.mk_lt_mk.mpr
              exact hv₂ ▸ hwf
            simp only [mapGate, Gate.eval, Function.comp_apply]
            rw [ih a ha]

/-- The conjunction circuit accepts an input exactly when the left circuit accepts its first `n₁`
bits and the right circuit accepts its last `n₂` bits. -/
theorem andCircuit_satByInput_iff {n₁ n₂ g₁ g₂ : ℕ} (C₁ : Circuit n₁) (C₂ : Circuit n₂)
    (h₁ : C₁.numVars = n₁ + g₁) (h₂ : C₂.numVars = n₂ + g₂)
    (inp : Fin (n₁ + n₂) → Bool) :
    (andCircuit C₁ C₂ h₁ h₂).satByInput inp ↔
      C₁.satByInput (fun i => inp (Fin.castAdd n₂ i)) ∧
        C₂.satByInput (fun i => inp (Fin.natAdd n₁ i)) := by
  let t : Fin ((andCircuit C₁ C₂ h₁ h₂).numVars - (n₁ + n₂)) :=
    ⟨g₁ + g₂, by simp [andCircuit]⟩
  have hout : ((andCircuit C₁ C₂ h₁ h₂).output : ℕ) = n₁ + n₂ + (t : ℕ) := by
    simp [andCircuit, t]
    omega
  rw [Circuit.satByInput, Circuit.value_gate _ inp t _ hout]
  have hgate :
      (andCircuit C₁ C₂ h₁ h₂).gate t =
        .andGate
          (andLeftRef n₁ n₂ g₁ g₂ (Fin.cast h₁ C₁.output))
          (andRightRef n₁ n₂ g₁ g₂ (Fin.cast h₂ C₂.output)) := by
    simp [andCircuit, t]
  rw [hgate]
  simp only [Gate.eval, Bool.and_eq_true, Circuit.satByInput]
  rw [andCircuit_value_left, andCircuit_value_right]

/-- The conjunction of two circuit-presented pair languages, on disjoint consecutive input blocks
of lengths `n₁` and `n₂`, is circuit-presented with `g₁ + g₂ + 1` gates. -/
def CircuitPresentation.andDisjoint {X : Type} {n₁ n₂ g₁ g₂ : ℕ}
    {L₁ : PCP.BGHSV04.PairLanguage X n₁ 1} {L₂ : PCP.BGHSV04.PairLanguage X n₂ 1}
    (P₁ : CircuitPresentation X n₁ g₁ L₁) (P₂ : CircuitPresentation X n₂ g₂ L₂) :
    CircuitPresentation X (n₁ + n₂) (g₁ + g₂ + 1)
      (fun x y =>
        L₁ x (fun i => y (Fin.castAdd n₂ i)) ∧
          L₂ x (fun i => y (Fin.natAdd n₁ i))) where
  circuit := fun x => andCircuit (P₁.circuit x) (P₂.circuit x)
    (P₁.numVars_eq x) (P₂.numVars_eq x)
  numVars_eq := by
    intro x
    simp [andCircuit]
  decides := by
    intro x y
    rw [P₁.decides, P₂.decides]
    simpa only using
      (andCircuit_satByInput_iff (P₁.circuit x) (P₂.circuit x)
        (P₁.numVars_eq x) (P₂.numVars_eq x) (fun i => decide (y i = 1))).symm

end

end
end PCP.BGHSV05
