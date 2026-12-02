import PCP.BenSassonSudan.DeBruijn.FiniteField
import PCP.BenSassonSudan.Theorem9
import PCP.Verifier.ThreeSAT

/-!
# Parameters of the Ben-Sasson–Sudan reduction from sized 3SAT

This file instantiates the clausewise CNF-to-coloring reduction of Theorem 9 of Ben-Sasson–Sudan
over an explicitly chosen binary extension field `F = AdjoinRoot q`. The de Bruijn graph
dimensions `k = log₂(n+1) + 7` and `s = log₂(k+1) + 4` accommodate the `40n` layout of the
formula, and the field has at least `100` times as many elements as the coloring CSP's
vanishing set `H` and at most a constant times `(n + 1)(log₂(n + 1) + 8)` elements. The result
is the de Bruijn coloring CSP `deBruijnColoringCSP`, on which the Section 5 soundness proof of
`PCP.Dinur.BenSassonSudan.FixedRateSection5` runs.
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan
noncomputable section

open Cslib.Logic.PL

def sourceCNF (φ : Games.ThreeSAT) : CNF ℕ :=
  φ.clauses.map fun c =>
    [(c.lit1.var.val, c.lit1.polarity), (c.lit2.var.val, c.lit2.polarity),
      (c.lit3.var.val, c.lit3.polarity)]

theorem sourceCNF_satisfiable_iff (φ : Games.ThreeSAT) :
    (sourceCNF φ).Satisfiable ↔ Games.ThreeSAT.IsSatisfiable φ := by
  have hclause (a : ℕ → Bool) (c : Games.Clause φ.numVars) :
      Games.ThreeSAT.satisfiesClause (φ := φ) (fun i => a i.val) c ↔
        Clause.eval a [(c.lit1.var.val, c.lit1.polarity), (c.lit2.var.val, c.lit2.polarity),
          (c.lit3.var.val, c.lit3.polarity)] = true := by
    cases h₁ : c.lit1.polarity <;> cases h₂ : c.lit2.polarity <;> cases h₃ : c.lit3.polarity <;>
      simp [Games.ThreeSAT.satisfiesClause, Games.ThreeSAT.evalLiteral, h₁, h₂, h₃]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.val, fun c hc => (hclause a c).mpr ?_⟩
    exact (CNF.eval_eq_true_iff _ _).mp ha _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · rintro ⟨a, ha⟩
    let b (i : ℕ) := if h : i < φ.numVars then a ⟨i, h⟩ else false
    refine ⟨b, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (hclause b d).mp (by simpa [b] using ha d hd)

theorem sourceCNF_layout_le {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    cnfLayoutBound (sourceCNF φ.1) ≤ 40 * n := by
  have hm : (sourceCNF φ.1).maxVar ≤ φ.1.numVars := by
    apply Finset.sup_le
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with h | h | h
    · exact h.1.trans_le d.lit1.var.isLt.le
    · exact h.1.trans_le d.lit2.var.isLt.le
    · exact h.1.trans_le d.lit3.var.isLt.le
  have hl : ((sourceCNF φ.1).map List.length).sum = 3 * φ.1.clauses.length := by
    unfold sourceCNF
    induction φ.1.clauses with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
      omega
  have hs := φ.2
  have hc := List.length_pos_of_ne_nil φ.1.clauses_nonempty
  simp only [PCP.threeSATSize] at hs
  rw [cnfLayoutBound, hl]
  change 8 * ((sourceCNF φ.1).maxVar + 1 + (sourceCNF φ.1).length +
    3 * φ.1.clauses.length) ≤ _
  rw [show (sourceCNF φ.1).length = φ.1.clauses.length from List.length_map _]
  omega

/-- With `k = log₂(n+1) + 7`, `s = log₂(k+1) + 4` and `f = k + s + 8`: `0 < k`, `1 < s`, `3 ≤ f`,
`40 n ≤ 2^k`, `5k < 2^s - 1`, `s + k + 1 < f`, `100 · 2 · 2^k (2^s - 1) ≤ 2^f`,
`2^f ≤ 524288 (n+1)(k+1)` and `f ≤ 2 log₂(n+1) + 27`. -/
theorem _root_.PCP.BenSassonSudan.bss_source_dimensions (n : ℕ) :
    let k := Nat.log 2 (n + 1) + 7
    let s := Nat.log 2 (k + 1) + 4
    let f := k + s + 8
    0 < k ∧ 1 < s ∧ 3 ≤ f ∧
      40 * n ≤ 2 ^ k ∧ 5 * k < 2 ^ s - 1 ∧ s + k + 1 < f ∧
      100 * (2 * (2 ^ k * (2 ^ s - 1))) ≤ 2 ^ f ∧
      2 ^ f ≤ 524288 * (n + 1) * (k + 1) ∧
      f ≤ 2 * Nat.log 2 (n + 1) + 27 := by
  intro k s f
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
  have hnupper := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
  have hkupper := Nat.pow_log_le_self 2 (by omega : k + 1 ≠ 0)
  have hkpow : 2 ^ k = 128 * 2 ^ Nat.log 2 (n + 1) := by
    dsimp [k]
    rw [Nat.pow_add]
    ring
  have hspow : 2 ^ s = 16 * 2 ^ Nat.log 2 (k + 1) := by
    dsimp [s]
    rw [Nat.pow_add]
    ring
  have hfPow : 2 ^ f = 256 * 2 ^ k * 2 ^ s := by
    dsimp [f]
    rw [Nat.pow_add, Nat.pow_add]
    ring
  rw [Nat.pow_succ] at hn hk
  have hlog : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 _
  refine ⟨by dsimp [k]; omega, by dsimp [s]; omega, by dsimp [f, s]; omega,
    ?_, ?_, by dsimp [f]; omega, ?_, ?_, ?_⟩
  · rw [hkpow]
    omega
  · rw [hspow]
    omega
  · rw [hfPow]
    have h := Nat.sub_le (2 ^ s) 1
    nlinarith
  · have hku : 2 ^ k ≤ 128 * (n + 1) := by rw [hkpow]; omega
    have hsu : 2 ^ s ≤ 16 * (k + 1) := by rw [hspow]; omega
    have hp := Nat.mul_le_mul hku hsu
    rw [hfPow]
    nlinarith only [hp]
  · dsimp [f, s]
    dsimp [k] at hlog ⊢
    omega
/-- **Theorem 9 of Ben-Sasson–Sudan for sized 3SAT.** For a sized 3SAT formula `φ` there are
de Bruijn dimensions `k, s`, a primitive `S` and an irreducible monic `q` of degree
`3 ≤ f ≤ 2 log₂(n+1) + 27` (with `s + k + 1 < f`), and a coloring rule, such that the de Bruijn
coloring CSP over `F = AdjoinRoot q` accepts iff `φ` is satisfiable, its affine maps have
nonzero slope, `100 |H| ≤ |F|`, and `|F| = 2^f ≤ 524288 (n+1)(log₂(n+1) + 8)`. -/
theorem _root_.PCP.BenSassonSudan.exists_bss_sizedThreeSAT_source {n : ℕ} (φ : PCP.SizedThreeSAT n) :
    ∃ (k s : ℕ) (S q : Polynomial (ZMod 2))
      (hk : NeZero k) (hm : NeZero (2 ^ s - 1))
      (hqirr : Fact (Irreducible q)) (hF : Fintype (AdjoinRoot q)),
      let := hk
      let := hm
      let := hqirr
      let := hF
      PrimitivePolynomial s S ∧ 1 < s ∧ q.Monic ∧ s + k + 1 < q.natDegree ∧
      3 ≤ q.natDegree ∧ q.natDegree ≤ 2 * Nat.log 2 (n + 1) + 27 ∧
      Nonempty (Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q)) ∧
      ∃ allowedBool : DeBruijnColoringVertex s k → (Fin 3 → Bool) → Prop,
        let P := deBruijnColoringCSP S q (fieldRule q allowedBool)
        (P.Accepts ↔ PCP.sizedThreeSATSatisfiable φ) ∧
        (∀ i, (P.affine i).slope ≠ 0) ∧
        100 * P.H.card ≤ Fintype.card P.F ∧
        Fintype.card P.F = 2 ^ q.natDegree ∧
        Fintype.card P.F ≤
          524288 * (n + 1) * (Nat.log 2 (n + 1) + 8) := by
  classical
  let k := Nat.log 2 (n + 1) + 7
  let s := Nat.log 2 (k + 1) + 4
  let f := k + s + 8
  obtain ⟨hk, hs, hf, hlayout, hroute, hdegree, hslack, hsize, hbits⟩ :=
    bss_source_dimensions n
  change 0 < k at hk
  change 1 < s at hs
  change 3 ≤ f at hf
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2 ^ s - 1) := ⟨by change 5 * k < 2 ^ s - 1 at hroute; omega⟩
  obtain ⟨S, hprimitive⟩ := exists_primitivePolynomial s (by omega)
  obtain ⟨q, hq, hqdeg, hqirr⟩ := exists_irreduciblePolynomial f (by omega)
  let : Fact (Irreducible q) := ⟨hqirr⟩
  let basis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q) :=
    (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis
  let : Module.Finite (ZMod 2) (AdjoinRoot q) := Module.Finite.of_basis basis
  let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  let : Fintype (AdjoinRoot q) := Fintype.ofFinite _
  have hfinrank : Module.finrank (ZMod 2) (AdjoinRoot q) = q.natDegree := by
    have h := Module.finrank_eq_card_basis basis
    simp only [Fintype.card_fin] at h
    exact h
  have hcard : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot q), hfinrank]
    norm_num
  have hqdegree : s + k + 1 < q.natDegree := by rw [hqdeg]; exact hdegree
  obtain ⟨allowedBool, hiff⟩ := exists_deBruijnColoringRule_of_cnf
    (sourceCNF φ.1) s k
    ((sourceCNF_layout_le φ).trans hlayout)
    hroute
  refine ⟨k, s, S, q, inferInstance, inferInstance, inferInstance, inferInstance,
    hprimitive, hs, hq, hqdegree, ?_, ?_, ⟨basis⟩, allowedBool, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqdeg]
    exact hf
  · rw [hqdeg]
    exact hbits
  · rw [deBruijnColoringCSP_accepts_iff hprimitive hs hq hqdegree]
    exact (exists_fieldColoring_iff allowedBool _ _).trans
      (hiff.trans (sourceCNF_satisfiable_iff φ.1))
  · intro i
    exact deBruijnColoringAffineFamily_slope_ne_zero S q _ hq (by omega) i
  · rw [deBruijnColoringCSP_H]
    have hH := card_coloringCarrier_le
      (coloringEmbed (s := s) (k := k) S q) (coloringTranslate (s := s) (k := k) q)
    rw [card_deBruijnColoringVertex] at hH
    change 100 * _ ≤ Fintype.card (AdjoinRoot q)
    rw [hcard, hqdeg]
    exact (Nat.mul_le_mul_left 100 hH).trans hslack
  · exact hcard
  · change Fintype.card (AdjoinRoot q) ≤ _
    rw [hcard, hqdeg]
    exact hsize
end
end
end PCP.Dinur
