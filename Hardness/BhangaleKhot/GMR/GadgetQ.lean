import Hardness.BhangaleKhot.GMR.Core
import Hardness.BhangaleKhot.GMR.MaxAcyclic

/-!
# The GMR gadget with rational weights, and the map `masMult`

A polynomial-time map (`Complexity.FP`) must read the gadget of Lemma 5.2 of
Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08), so its weights must
be finitely presented. `GMRGadgetQ m η t` is `MaxAcyclic.GMRGadget m η t` with `ℚ`-valued `hw` and
`dw` (the properties are the same, read through the cast); `GMRGadgetQ.toReal` forgets to the real
gadget. The existence statement in this form is `GMRGadgetExistsQ`, proved in
`Hardness.BhangaleKhot.GMR.Gadget`.

**Why the rational form loses nothing.**  GMR08's gadgets are explicit finite objects: `H` is a
weighted DAG on `[m]` and `𝒟` a distribution on orderings `[m] → [m]`, both built from uniform
choices over finite sets, so all their weights are rational. The rational statement is therefore
what GMR08 Lemma 5.2 provides, and it implies the real one (`GMRGadgetExistsQ.toReal`).

The map: `masMult g ε P L Q = coreMult (consts g ε P L) Q`, where the constants are
* `K = m² · S^L` seeds per edge pair (`S = m^m (m+1)²` per-coordinate seeds), numbered by the
  explicit equivalence `eK : Fin K ≃ (Fin m × Fin m) × (Fin L → Seed m)` (no choice);
* the coordinate table `ztab`: at `(2r + s) L + j` the perturbed coordinate `x̃_j` (`s = 0`) or
  `ỹ_j` (`s = 1`) of seed `r`;
* `cnum r / cden r = hw(p) · ∏_i seedW(ω_i)` (`cQ`), the gadget part of the weight.
-/

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS BhangaleKhot.Poly BhangaleKhot.MaxAcyclic

open scoped BigOperators

/-! ## Rational gadgets -/

/-- **GMR08 Lemma 5.2 with rational weights.**  As `MaxAcyclic.GMRGadget`, with `hw`, `dw` in
`ℚ`; the real-valued properties are stated through the cast. -/
structure GMRGadgetQ (m : ℕ) (η : ℝ) (t : ℕ) where
  /-- Edge weights of `H` on ordered pairs. -/
  hw : Fin m × Fin m → ℚ
  hw_nonneg : ∀ p, 0 ≤ hw p
  hw_total : ∑ p, hw p = 1
  /-- `H` is acyclic. -/
  acyclic : ∃ r : Fin m → ℕ, ∀ p, 0 < hw p → r p.1 < r p.2
  /-- The distribution `𝒟` on orderings. -/
  dw : (Fin m → Fin m) → ℚ
  dw_nonneg : ∀ O, 0 ≤ dw O
  dw_total : ∑ O, dw O = 1
  /-- Property 1: uniform marginals. -/
  uniform : ∀ u i, ∑ O, dw O * (if O u = i then 1 else 0) = 1 / m
  /-- Property 2: every edge is oriented forwards with probability `≥ 1 - η`. -/
  forward : ∀ p, 0 < hw p → 1 - η ≤ ∑ O, (dw O : ℝ) * (if O p.1 < O p.2 then 1 else 0)
  /-- Property 3: `Val_t(H) ≤ ½ + η`. -/
  valT_le : WDigraph.valT ⟨fun p => (hw p : ℝ), Prod.fst, Prod.snd,
    fun p => by exact_mod_cast hw_nonneg p, by exact_mod_cast hw_total⟩ t ≤ 1 / 2 + η

namespace GMRGadgetQ

variable {m : ℕ} {η : ℝ} {t : ℕ}

/-- The real gadget of a rational one. -/
def toReal (g : GMRGadgetQ m η t) : GMRGadget m η t where
  hw p := g.hw p
  hw_nonneg p := by exact_mod_cast g.hw_nonneg p
  hw_total := by exact_mod_cast g.hw_total
  acyclic := by
    obtain ⟨r, hr⟩ := g.acyclic
    exact ⟨r, fun p hp => hr p (by exact_mod_cast hp)⟩
  dw O := g.dw O
  dw_nonneg O := by exact_mod_cast g.dw_nonneg O
  dw_total := by exact_mod_cast g.dw_total
  uniform u i := by
    have h := g.uniform u i
    have h' : ((∑ O, g.dw O * (if O u = i then 1 else 0) : ℚ) : ℝ) = ((1 / m : ℚ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [← h']; congr 1; funext O; split_ifs <;> simp
  forward p hp := g.forward p (by exact_mod_cast hp)
  valT_le := g.valT_le

@[simp] theorem toReal_hw (g : GMRGadgetQ m η t) (p : Fin m × Fin m) :
    g.toReal.hw p = (g.hw p : ℝ) := rfl

@[simp] theorem toReal_dw (g : GMRGadgetQ m η t) (O : Fin m → Fin m) :
    g.toReal.dw O = (g.dw O : ℝ) := rfl

theorem m_pos (g : GMRGadgetQ m η t) : 0 < m := Nat.pos_of_ne_zero g.toReal.m_ne_zero

end GMRGadgetQ

/-- **GMR08 Lemma 5.2, rational form**: for every `η > 0` and `t > 0`, for every sufficiently
large `m` a rational gadget `GMRGadgetQ m η t` exists. -/
def GMRGadgetExistsQ : Prop :=
  ∀ η : ℝ, 0 < η → ∀ t : ℕ, 0 < t → ∃ m₀ : ℕ, ∀ m ≥ m₀, Nonempty (GMRGadgetQ m η t)

/-- The rational form implies the real form. -/
theorem GMRGadgetExistsQ.toReal (h : GMRGadgetExistsQ) : GMRGadgetExists := by
  intro η hη t ht
  obtain ⟨m₀, hm₀⟩ := h η hη t ht
  exact ⟨m₀, fun m hm => let ⟨g⟩ := hm₀ m hm; ⟨g.toReal⟩⟩

/-! ## Rational seed weights -/

/-- The perturbation weight, in `ℚ`: `1 - ε` for `none` (the coordinate is kept) and `ε / m` for
each `some v` (the coordinate is replaced by `v`). -/
def noiseWQ (m : ℕ) (ε : ℚ) : Option (Fin m) → ℚ
  | none => 1 - ε
  | some _ => ε / m

/-- The weight of a per-coordinate seed, in `ℚ`. -/
def seedWQ {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ) (s : Seed m) : ℚ :=
  g.dw s.1 * noiseWQ m ε s.2.1 * noiseWQ m ε s.2.2

theorem noiseWQ_cast (m : ℕ) (ε : ℚ) (r : Option (Fin m)) :
    ((noiseWQ m ε r : ℚ) : ℝ) = noiseW m (ε : ℝ) r := by
  cases r <;> simp [noiseWQ, noiseW]

theorem seedWQ_cast {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ) (s : Seed m) :
    ((seedWQ g ε s : ℚ) : ℝ) = seedW g.toReal (ε : ℝ) s := by
  simp [seedWQ, seedW, noiseWQ_cast]

/-- The gadget part of the weight of a seed `(p, ω)`: `hw(p) · ∏_i seedW(ω_i)`. -/
def cQ {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ) {L : ℕ}
    (q : (Fin m × Fin m) × (Fin L → Seed m)) : ℚ :=
  g.hw q.1 * ∏ i, seedWQ g ε (q.2 i)

theorem cQ_cast {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) (ε : ℚ) {L : ℕ}
    (q : (Fin m × Fin m) × (Fin L → Seed m)) :
    ((cQ g ε q : ℚ) : ℝ) = g.toReal.hw q.1 * ∏ i, seedW g.toReal (ε : ℝ) (q.2 i) := by
  simp [cQ, seedWQ_cast]

theorem cQ_nonneg {m : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadgetQ m η t) {ε : ℚ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) {L : ℕ} (q : (Fin m × Fin m) × (Fin L → Seed m)) : 0 ≤ cQ g ε q := by
  have : (0 : ℝ) ≤ ((cQ g ε q : ℚ) : ℝ) := by
    rw [cQ_cast]
    exact mul_nonneg (g.toReal.hw_nonneg _) (Finset.prod_nonneg fun i _ =>
      seedW_nonneg g.toReal (by exact_mod_cast h0) (by exact_mod_cast h1) _)
  exact_mod_cast this

/-! ## Explicit numbering of the seeds -/

/-- `Option (Fin m) ≃ Fin (m + 1)`. -/
def optE (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) := (finSuccEquiv m).symm

/-- The number of per-coordinate seeds, `m^m (m+1)²`. -/
def seedS (m : ℕ) : ℕ := m ^ m * ((m + 1) * (m + 1))

/-- Numbering of the per-coordinate seeds. -/
def seedE (m : ℕ) : Seed m ≃ Fin (seedS m) :=
  (Equiv.prodCongr finFunctionFinEquiv
    ((Equiv.prodCongr (optE m) (optE m)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Numbering of the seed vectors `ω : Fin L → Seed m`. -/
def omegaE (m L : ℕ) : (Fin L → Seed m) ≃ Fin (seedS m ^ L) :=
  (Equiv.arrowCongr (Equiv.refl _) (seedE m)).trans finFunctionFinEquiv

/-- The number of seeds per edge pair, `m² · S^L`. -/
def Kof (m L : ℕ) : ℕ := m * m * seedS m ^ L

/-- **The explicit seed numbering** `Fin K ≃ (Fin m × Fin m) × (Fin L → Seed m)`. -/
def eK (m L : ℕ) : Fin (Kof m L) ≃ (Fin m × Fin m) × (Fin L → Seed m) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (omegaE m L).symm)

/-- **The coordinate table**: at `(2 r + s) L + j`, the perturbed coordinate `x̃_j` (`s = 0`) or
`ỹ_j` (`s = 1`) of seed `r`; `0` out of range. -/
def ztab (m L : ℕ) (x : ℕ) : ℕ :=
  if h : x / L / 2 < Kof m L ∧ x % L < L then
    if x / L % 2 = 0 then
      (MaxAcyclic.xOf (eK m L ⟨x / L / 2, h.1⟩).1 ((eK m L ⟨x / L / 2, h.1⟩).2 ⟨x % L, h.2⟩)).val
    else
      (MaxAcyclic.yOf (eK m L ⟨x / L / 2, h.1⟩).1 ((eK m L ⟨x / L / 2, h.1⟩).2 ⟨x % L, h.2⟩)).val
  else 0

theorem ztab_lt {m : ℕ} (hm : 0 < m) (L x : ℕ) : ztab m L x < m := by
  unfold ztab
  split
  · split <;> exact Fin.is_lt _
  · exact hm

theorem ztab_eq {m L : ℕ} (r : Fin (Kof m L)) (s : ℕ) (hs : s < 2) (j : Fin L) :
    ztab m L ((2 * r + s) * L + j) =
      if s = 0 then (MaxAcyclic.xOf (eK m L r).1 ((eK m L r).2 j)).val
      else (MaxAcyclic.yOf (eK m L r).1 ((eK m L r).2 j)).val := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) j.2
  have h1 : ((2 * r + s) * L + j) / L = 2 * r + s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : ((2 * r + s) * L + j) % L = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have h3 : (2 * (r : ℕ) + s) / 2 = r := by omega
  have h4 : (2 * (r : ℕ) + s) % 2 = s := by omega
  unfold ztab
  have hc : ((2 * r + s) * L + j) / L / 2 < Kof m L ∧ ((2 * r + s) * L + j) % L < L := by
    rw [h1, h2, h3]; exact ⟨r.2, j.2⟩
  rw [dif_pos hc]
  have e1 : (⟨((2 * r + s) * L + j) / L / 2, hc.1⟩ : Fin (Kof m L)) = r := by
    ext; simp only [h1, h3]
  have e2 : (⟨((2 * r + s) * L + j) % L, hc.2⟩ : Fin L) = j := by
    ext; simp only [h2]
  rw [e1, e2, h1, h4]

/-! ## The constants and the map -/

variable {m : ℕ} {η : ℝ} {t : ℕ}

/-- **The constants of the GMR map** for a rational gadget `g`, noise `ε`, precision factor `P`
and alphabet `L`. -/
def consts (g : GMRGadgetQ m η t) (ε : ℚ) (P L : ℕ) : Consts where
  m := m
  L := L
  K := Kof m L
  P := P
  zt := ztab m L
  cnum r := if h : r < Kof m L then (cQ g ε (eK m L ⟨r, h⟩)).num.toNat else 0
  cden r := if h : r < Kof m L then (cQ g ε (eK m L ⟨r, h⟩)).den else 1
  zt_lt := ztab_lt g.m_pos L

/-- **The GMR Max-Acyclic-Subgraph map on encoded games** (Bhangale–Khot §5, Figure 2): a
binary weighted tuple instance (`k = 2`, all offsets `0`) on `nB · m^L` vertices whose
constraints are the seeds `(e₁, e₂, (a,b), ω)`, oriented `(v₁, x̃ ∘ π₁) → (v₂, ỹ ∘ π₂)`, with the
pair weight rounded at precision `P · nC + 1`.  Computable from the encoding with no choice; see
`Hardness.BhangaleKhot.GMR.Core` for the numbering. -/
def masMult (g : GMRGadgetQ m η t) (ε : ℚ) (P L : ℕ) (Q : MultWeightedGame) :
    WeightedTupleInstance :=
  coreMult (consts g ε P L) Q

end Hardness.BhangaleKhot.Poly.Apps.MAS
