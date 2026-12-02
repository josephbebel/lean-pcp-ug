import PCP.MRTwoQuery.Theorem5.Endpoint

/-!
# Theorem 5: the query-verifier form

Converts the projection tests of `theorem5Polynomial_projectionTests` (the polynomial-size form of
Theorem 5 of Moshkovitz–Raz (MR), *Two Query PCP with Sub-Constant Error*) into the two-query
verifier model `PCP.QueryPCPVerifier`: `theorem5Polynomial_encodeGraph` encodes the vertices of a
finite projection graph as proof positions and its labels as `a`-bit answers, and
`theorem5Polynomial_queryVerifier` is the resulting low-error two-query projection PCP for sized
3SAT, with polynomial proof length, answer bits polynomial in `1/ε` and logarithmic randomness.
-/

namespace PCP.MRTwoQuery
section

/-- Encoding a finite projection graph with at most `M` vertices and labels of at most `2^a` values
as a two-query proof system: each edge queries two distinct positions of a table
`PCP.QueryProof M a` and accepts through a partial projection map. Every labeling has a table
accepting exactly the edges it satisfies, and every table either is rejected on every edge or
decodes to a labeling that satisfies all the edges the table makes accept. The alphabets may be
empty. -/
theorem theorem5Polynomial_encodeGraph
    {A B Edge LA LB : Type*} [Fintype A] [Fintype B] [Fintype LA] [Fintype LB]
    (G : PCP.ProjectionLabelCoverMultigraph A B Edge LA LB)
    (M a : ℕ) (hV : Fintype.card A + Fintype.card B ≤ M)
    (hA : Fintype.card LA ≤ 2 ^ a) (hB : Fintype.card LB ≤ 2 ^ a) :
    ∃ (query : Edge → Fin 2 → Fin M)
      (project : Edge → Fin (2 ^ a) → Option (Fin (2 ^ a))),
      (∀ e, query e 0 ≠ query e 1) ∧
      (∀ L : (A → LA) × (B → LB),
        ∃ π : PCP.QueryProof M a, ∀ e,
          project e (π (query e 0)) = some (π (query e 1)) ↔ G.SatisfiesEdge L e) ∧
      (∀ π : PCP.QueryProof M a,
        (∀ e, project e (π (query e 0)) ≠ some (π (query e 1))) ∨
        ∃ L : (A → LA) × (B → LB), ∀ e,
          project e (π (query e 0)) = some (π (query e 1)) → G.SatisfiesEdge L e) := by
  classical
  obtain ⟨v : (A ⊕ B) ↪ Fin M⟩ := Function.Embedding.nonempty_of_card_le
    (α := A ⊕ B) (β := Fin M) (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact hV)
  obtain ⟨encA : LA ↪ Fin (2 ^ a)⟩ := Function.Embedding.nonempty_of_card_le
    (α := LA) (β := Fin (2 ^ a)) (by
      simp only [Fintype.card_fin]
      exact hA)
  obtain ⟨encB : LB ↪ Fin (2 ^ a)⟩ := Function.Embedding.nonempty_of_card_le
    (α := LB) (β := Fin (2 ^ a)) (by
      simp only [Fintype.card_fin]
      exact hB)
  let query : Edge → Fin 2 → Fin M :=
    fun e => ![v (Sum.inl (G.left e)), v (Sum.inr (G.right e))]
  let project : Edge → Fin (2 ^ a) → Option (Fin (2 ^ a)) :=
    fun e s => (Function.partialInv encA s).bind (fun l => (G.project e l).map encB)
  have extract (π : PCP.QueryProof M a) (e : Edge)
      (h : project e (π (query e 0)) = some (π (query e 1))) :
      ∃ l r, Function.partialInv encA (π (query e 0)) = some l ∧
        G.project e l = some r ∧ encB r = π (query e 1) := by
    obtain ⟨l, hl, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hproject, hencode⟩ := Option.map_eq_some_iff.mp hr
    exact ⟨l, r, hl, hproject, hencode⟩
  refine ⟨query, project, ?_, ?_, ?_⟩
  · intro e h
    have heq : Sum.inl (G.left e) = Sum.inr (G.right e) := v.injective h
    cases heq
  · intro L
    let labels : A ⊕ B → Fin (2 ^ a) :=
      Sum.elim (fun x => encA (L.1 x)) (fun y => encB (L.2 y))
    let π : PCP.QueryProof M a :=
      Function.extend v labels (fun _ => ⟨0, Nat.two_pow_pos a⟩)
    have hπ (x : A ⊕ B) : π (v x) = labels x := v.injective.extend_apply _ _ x
    refine ⟨π, ?_⟩
    intro e
    change (Function.partialInv encA (π (v (Sum.inl (G.left e))))).bind
      (fun l => (G.project e l).map encB) =
        some (π (v (Sum.inr (G.right e)))) ↔ G.SatisfiesEdge L e
    rw [hπ, hπ]
    change (Function.partialInv encA (encA (L.1 (G.left e)))).bind
      (fun l => (G.project e l).map encB) =
        some (encB (L.2 (G.right e))) ↔ G.project e (L.1 (G.left e)) = some (L.2 (G.right e))
    rw [Function.partialInv_left encA.injective]
    simp only [Option.bind_some]
    constructor
    · intro h
      exact (Option.map_injective encB.injective) h
    · intro h
      rw [h]
      rfl
  · intro π
    by_cases hacc : ∃ e, project e (π (query e 0)) = some (π (query e 1))
    · obtain ⟨e0, he0⟩ := hacc
      obtain ⟨l0, r0, _, _, _⟩ := extract π e0 he0
      let L : (A → LA) × (B → LB) :=
        (fun x => (Function.partialInv encA (π (v (Sum.inl x)))).getD l0,
         fun y => (Function.partialInv encB (π (v (Sum.inr y)))).getD r0)
      refine Or.inr ⟨L, ?_⟩
      intro e he
      obtain ⟨l, r, hl, hproject, hencode⟩ := extract π e he
      have hr : Function.partialInv encB (π (query e 1)) = some r :=
        (encB.injective.isPartialInv r _).mpr hencode
      change G.project e ((Function.partialInv encA (π (query e 0))).getD l0) =
        some ((Function.partialInv encB (π (query e 1))).getD r0)
      simp [hl, hr, hproject]
    · exact Or.inl (fun e he => hacc ⟨e, he⟩)

/-- The low-error two-query projection PCP for sized 3SAT in the model `PCP.QueryPCPVerifier`: for
every `β > 0` there are randomness `R n ≤ Cr · log n`, proof length at most `K · n^p` (for
`n ≥ 2`) and answer bits at most `D·(1/ε)^q` such that for every `0 < ε ≤ min 1 (1/(log n)^β)`
there is a verifier with perfect completeness and soundness `ε`, whose acceptance is a projection
test on two distinct queries. -/
theorem theorem5Polynomial_queryVerifier (β : ℝ) (hβ : 0 < β) :
    ∃ (R length : ℕ → ℕ) (bits : ℝ → ℕ) (Cr K p D q : ℝ),
      0 < Cr ∧ 0 < K ∧ 0 < p ∧ 0 < D ∧ 0 < q ∧
      (∀ n, (R n : ℝ) ≤ Cr * PCP.logInputSize n) ∧
      (∀ n ≥ 2, (length n : ℝ) ≤ K * (n : ℝ) ^ p) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (bits ε : ℝ) ≤ D * (1 / ε) ^ q) ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ε ≤ 1 / (PCP.logInputSize n) ^ β →
        ∃ V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
            (length n) (bits ε) 2 (PCP.HarshaSudan.RandTape (R n)),
          (∀ φ, V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ) ∧
          V.CompletenessOne ∧ V.Soundness ε ∧
          ∃ project : PCP.SizedThreeSAT n → PCP.HarshaSudan.RandTape (R n) →
              Fin (2 ^ bits ε) → Option (Fin (2 ^ bits ε)),
            (∀ φ tape answers, V.acceptLocal φ tape answers ↔
              project φ tape (answers 0) = some (answers 1)) ∧
            (∀ φ tape, V.query φ tape 0 ≠ V.query φ tape 1) := by
  classical
  obtain ⟨R, Cr, K, p, D, q, hCr, hK, hp, hD, hq, hR, hsource⟩ :=
    theorem5Polynomial_projectionTests β hβ
  let length := fun n : ℕ => ⌈K * (n : ℝ) ^ p⌉₊
  let bits := fun ε : ℝ => ⌈D * (1 / ε) ^ q⌉₊ + 1
  refine ⟨R, length, bits, Cr, K + 1, p, D + 2, q,
    hCr, by positivity, hp, by positivity, hq, hR, ?_, ?_, ?_⟩
  · intro n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnp : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow hnR hp.le
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ K * (n : ℝ) ^ p)
    change (⌈K * (n : ℝ) ^ p⌉₊ : ℝ) ≤ (K + 1) * (n : ℝ) ^ p
    nlinarith only [hceil, hnp]
  · intro ε hε hε1
    have hx1 : (1 : ℝ) ≤ 1 / ε := by
      apply (le_div_iff₀ hε).mpr
      simp only [one_mul]
      exact hε1
    have hxq : 1 ≤ (1 / ε) ^ q := Real.one_le_rpow hx1 hq.le
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ D * (1 / ε) ^ q)
    change ((⌈D * (1 / ε) ^ q⌉₊ + 1 : ℕ) : ℝ) ≤ (D + 2) * (1 / ε) ^ q
    push_cast
    nlinarith only [hceil, hxq]
  · intro n ε hε hε1 hceiling
    choose I sample hgraph hleft hright _ hsound using hsource n ε hε hε1 hceiling
    have hencoding (φ : PCP.SizedThreeSAT n) :
        ∃ (query : (I φ).Edge → Fin 2 → Fin (length n))
          (project : (I φ).Edge → Fin (2 ^ bits ε) → Option (Fin (2 ^ bits ε))),
          (∀ e, query e 0 ≠ query e 1) ∧
          (∀ L : ((I φ).A → (I φ).SigmaA) × ((I φ).B → (I φ).SigmaB),
            ∃ π : PCP.QueryProof (length n) (bits ε), ∀ e,
              project e (π (query e 0)) = some (π (query e 1)) ↔
                (I φ).graph.SatisfiesEdge L e) ∧
          (∀ π : PCP.QueryProof (length n) (bits ε),
            (∀ e, project e (π (query e 0)) ≠ some (π (query e 1))) ∨
            ∃ L : ((I φ).A → (I φ).SigmaA) × ((I φ).B → (I φ).SigmaB), ∀ e,
              project e (π (query e 0)) = some (π (query e 1)) →
                (I φ).graph.SatisfiesEdge L e) := by
      let : Fintype (I φ).A := (I φ).fintypeA
      let : Fintype (I φ).B := (I φ).fintypeB
      let : Fintype (I φ).SigmaA := (I φ).fintypeSigmaA
      let : Fintype (I φ).SigmaB := (I φ).fintypeSigmaB
      have hV : Fintype.card (I φ).A + Fintype.card (I φ).B ≤ length n := by
        have hsum : ((Fintype.card (I φ).A + Fintype.card (I φ).B : ℕ) : ℝ) ≤
            K * (n : ℝ) ^ p := by
          have hle : Fintype.card (I φ).A + Fintype.card (I φ).B ≤
              Fintype.card (I φ).A + Fintype.card (I φ).B +
                @Fintype.card (I φ).Edge (I φ).fintypeEdge := by omega
          exact le_trans (by exact_mod_cast hle) (hgraph φ)
        exact_mod_cast hsum.trans (Nat.le_ceil _)
      have hbits : D * (1 / ε) ^ q ≤ (bits ε : ℝ) := by
        have h := Nat.le_ceil (D * (1 / ε) ^ q)
        dsimp [bits]
        push_cast
        linarith
      have hA : Fintype.card (I φ).SigmaA ≤ 2 ^ bits ε := by
        have h := (hleft φ).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbits)
        rw [Real.rpow_natCast] at h
        exact_mod_cast h
      have hB : Fintype.card (I φ).SigmaB ≤ 2 ^ bits ε := by
        have hc : Fintype.card (I φ).SigmaB ≤ ⌈D * (1 / ε) ^ q⌉₊ := by
          exact_mod_cast (hright φ).trans (Nat.le_ceil _)
        exact hc.trans ((Nat.le_succ _).trans (show bits ε < 2 ^ bits ε from Nat.lt_two_pow_self).le)
      exact theorem5Polynomial_encodeGraph (I φ).graph (length n) (bits ε) hV hA hB
    choose query project hdistinct hencode hdecode using hencoding
    let V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
        (length n) (bits ε) 2 (PCP.HarshaSudan.RandTape (R n)) :=
      { query := fun φ tape => query φ (sample φ tape)
        acceptLocal := fun φ tape answers =>
          project φ (sample φ tape) (answers 0) = some (answers 1)
        validProof := fun φ π => ∀ e,
          project φ e (π (query φ e 0)) = some (π (query φ e 1)) }
    have hvalid : ∀ φ, V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ := by
      intro φ
      constructor
      · rintro ⟨π, hπ⟩
        rcases hdecode φ π with hreject | ⟨L, hL⟩
        · obtain ⟨e⟩ := (I φ).graph.edge_nonempty
          exact False.elim (hreject e (hπ e))
        · by_contra hno
          let : Fintype (I φ).Edge := (I φ).fintypeEdge
          let : DecidableEq (I φ).SigmaB := (I φ).decEqSigmaB
          exact PCP.ProjectionLabelCoverMultigraph.not_valueAtMost_of_completelySatisfiable
            ⟨L, fun e => hL e (hπ e)⟩ (by linarith : ε / 2 < 1) ((I φ).soundness hno)
      · intro hsat
        obtain ⟨L, hL⟩ := (I φ).completeness hsat
        obtain ⟨π, hπ⟩ := hencode φ L
        exact ⟨π, fun e => (hπ e).mpr (hL e)⟩
    refine ⟨V, hvalid, ?_, ?_, (fun φ tape => project φ (sample φ tape)), ?_, ?_⟩
    · intro φ h
      obtain ⟨π, hπ⟩ := h
      exact ⟨π, fun tape => hπ (sample φ tape)⟩
    · intro φ hno π
      have hunsat : ¬ PCP.sizedThreeSATSatisfiable φ :=
        fun hsat => hno ((hvalid φ).mpr hsat)
      change Probability.eventProb (fun tape =>
        project φ (sample φ tape) (π (query φ (sample φ tape) 0)) =
          some (π (query φ (sample φ tape) 1))) ≤ ε
      rcases hdecode φ π with hreject | ⟨L, hL⟩
      · simp only [hreject, Probability.eventProb_false]
        exact hε.le
      · exact (Probability.eventProb_mono (fun tape h => hL (sample φ tape) h)).trans
          (hsound φ hunsat L)
    · intro φ tape answers
      rfl
    · intro φ tape
      exact hdistinct φ (sample φ tape)

end
end PCP.MRTwoQuery

