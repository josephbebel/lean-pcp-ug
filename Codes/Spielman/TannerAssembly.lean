import Codes.Spielman.TannerCircuit
import Codes.Spielman.StrongExpander

/-!
# Tanner encoder layers over explicit expanders

The explicit expanders are given over their own vertex and edge types and exist only for a dense
set of vertex counts, while the recursive encoder uses `Fin`-indexed message and check blocks of
exact widths.  This file passes from the first to the second.  For every large enough even width
`M = 2 * K` it selects an expander with at least `M` edges and at most `K / q` vertices
(`exists_dense_expander_for_half_layer`).  It labels vertices and edges by `Fin`, which gives an
ordered Tanner graph whose left vertices are the edges and whose right vertices are the vertices
of the expander (`expanderOrderedTannerGraph`).  Finally it builds the padded layer circuit
`paddedTannerCheckCircuit`: zero-extend the `M` message bits to one bit per edge, apply the
Tanner check circuit, and append zero bits up to width `K`.  The padding uses no gates.
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.TannerCode
open SharedBinaryEncoderCircuit

noncomputable section

/-! ## The edge count and finite reindexing -/

/-- Handshake identity: a `D`-regular graph on `n` vertices has `D * n / 2` edges. -/
theorem expanderEdgeCard
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) :
    Fintype.card X.E = D * n / 2 := by
  have h := RegularGraph.card_mul_eq_two_mul_card X.graph
  rw [X.card_V] at h
  have h' : D * n = 2 * Fintype.card X.E := by
    simpa [Nat.mul_comm] using h
  omega

/-- If `D`-regular expanders exist at a dense set of vertex counts and `4 * q < D`, then for every
large enough even width `M = 2 * K` there is such an expander on `n` vertices with at least `M`
edges and `q * n ≤ K`. -/
theorem exists_dense_expander_for_half_layer
    {D q : ℕ} {rho : ℝ}
    (hD : 0 < D) (hq : 0 < q) (h4q : 4 * q < D)
    (hsupply : DenseSizes (fun n =>
      Nonempty (ExpanderGraphAt D rho n))) :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ (n : ℕ) (X : ExpanderGraphAt D rho n),
        M ≤ Fintype.card X.E ∧ q * n ≤ K := by
  let eps : ℝ := ((D : ℝ) - 4 * q) / (8 * q)
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have h4qreal : 4 * (q : ℝ) < D := by exact_mod_cast h4q
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos (by linarith) (by positivity)
  let A : ℝ := (q : ℝ) * (1 + eps)
  have hA : 4 * A < D := by
    dsimp [A, eps]
    field_simp
    nlinarith [h4qreal]
  let gap : ℝ := 1 / 2 - 2 * A / D
  have hgap : 0 < gap := by
    dsimp [gap]
    rw [sub_pos]
    apply (div_lt_iff₀ hDreal).2
    nlinarith [hA]
  obtain ⟨n₁, hn₁⟩ := hsupply eps heps
  let M₀ : ℕ := max (D * n₁) (Nat.ceil (A / gap) + 1)
  refine ⟨M₀, ?_⟩
  intro M K hM hK
  have hM_D : D * n₁ ≤ M := le_trans (le_max_left _ _) hM
  let N : ℕ := Nat.ceil ((2 * (M : ℝ)) / D)
  have hNreal : (0 : ℝ) ≤ (2 * (M : ℝ)) / D := by positivity
  have hNupper : (N : ℝ) < 2 * (M : ℝ) / D + 1 := by
    exact Nat.ceil_lt_add_one hNreal
  have hNlower : 2 * (M : ℝ) / D ≤ (N : ℝ) := Nat.le_ceil _
  have hN₁real : (n₁ : ℝ) ≤ 2 * (M : ℝ) / D := by
    have hM_Dreal : (D : ℝ) * n₁ ≤ M := by exact_mod_cast hM_D
    apply (le_div_iff₀ hDreal).2
    nlinarith
  have hN₁ : n₁ ≤ N := by
    have : (n₁ : ℝ) ≤ (N : ℝ) := le_trans hN₁real hNlower
    exact_mod_cast this
  obtain ⟨n', hnN', hn'upper, ⟨X⟩⟩ := hn₁ N hN₁
  have hcard : Fintype.card X.E = D * n' / 2 := expanderEdgeCard X
  have hMN : M ≤ D * N / 2 := by
    have h2MN : 2 * M ≤ D * N := by
      have h2MNreal : (2 : ℝ) * M ≤ (N : ℝ) * D :=
        (div_le_iff₀ hDreal).mp hNlower
      have h2MNreal' : (2 : ℝ) * M ≤ D * N := by
        nlinarith [h2MNreal]
      exact_mod_cast h2MNreal'
    omega
  have hMcard : M ≤ Fintype.card X.E := by
    rw [hcard]
    have hDN : D * N ≤ D * n' := Nat.mul_le_mul_left D hnN'
    omega
  have hn'upper_real : (n' : ℝ) ≤ (1 + eps) * (N : ℝ) := by
    exact hn'upper
  have hA_M : A ≤ gap * (M : ℝ) := by
    have hceil : Nat.ceil (A / gap) ≤ M := by
      have h0 : Nat.ceil (A / gap) + 1 ≤ M :=
        le_trans (le_max_right _ _) hM
      omega
    have hceil_real : A / gap ≤ (Nat.ceil (A / gap) : ℝ) := Nat.le_ceil _
    have hMreal : (Nat.ceil (A / gap) : ℝ) ≤ M := by exact_mod_cast hceil
    have : A / gap ≤ (M : ℝ) := le_trans hceil_real hMreal
    simpa [mul_comm] using (div_le_iff₀ hgap).mp this
  have hn'bound : (q : ℝ) * n' ≤ (M : ℝ) / 2 := by
    have hstep : (q : ℝ) * n' ≤ A * (2 * (M : ℝ) / D + 1) := by
      calc
        (q : ℝ) * n' ≤ (q : ℝ) * ((1 + eps) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hn'upper_real (by positivity)
        _ = A * (N : ℝ) := by ring
        _ ≤ A * (2 * (M : ℝ) / D + 1) := by
          exact le_of_lt (mul_lt_mul_of_pos_left hNupper (by positivity))
    have hA_bound : A * (2 * (M : ℝ) / D + 1) ≤ (M : ℝ) / 2 := by
      have hident : A * (2 * (M : ℝ) / D + 1) =
          (2 * A / D) * M + A := by ring
      rw [hident]
      dsimp [gap] at hA_M
      nlinarith [hA_M]
    exact hstep.trans hA_bound
  have hn'bound_nat : q * n' ≤ K := by
    have hKreal : (K : ℝ) = (M : ℝ) / 2 := by
      have hKreal' : (2 : ℝ) * K = M := by exact_mod_cast hK
      linarith
    have hknreal : (q * n' : ℝ) ≤ K := by
      rw [hKreal]
      exact hn'bound
    exact_mod_cast hknreal
  exact ⟨n', X, hMcard, hn'bound_nat⟩

/-! ### Selecting the graph from a named family

The selector above is existential: it does not record which vertex count or which graph it uses.
The versions below take a family `graphAt m` of expanders on `c * m ^ 2` vertices and select only
the index `m`, so that the graph is a named function of the selected index.
-/

/-- The analogue of `exists_dense_expander_for_half_layer` for a family `graphAt m` of expanders on
`c * m ^ 2` vertices: for every large enough even width `M = 2 * K` some index `m ≥ 2` gives at
least `M` edges and `q * (c * m ^ 2) ≤ K`. -/
theorem exists_explicit_dense_expander_for_half_layer
    {D q c : ℕ} {rho : ℝ}
    (hD : 0 < D) (hq : 0 < q) (h4q : 4 * q < D) (hc : 0 < c)
    (graphAt : ∀ m : ℕ, 2 ≤ m → ExpanderGraphAt D rho (c * m ^ 2)) :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ m : ℕ, ∃ hm : 2 ≤ m,
        M ≤ Fintype.card (graphAt m hm).E ∧ q * (c * m ^ 2) ≤ K := by
  let eps : ℝ := ((D : ℝ) - 4 * q) / (8 * q)
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have h4qreal : 4 * (q : ℝ) < D := by exact_mod_cast h4q
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos (by linarith) (by positivity)
  let A : ℝ := (q : ℝ) * (1 + eps)
  have hA : 4 * A < D := by
    dsimp [A, eps]
    field_simp
    nlinarith [h4qreal]
  let gap : ℝ := 1 / 2 - 2 * A / D
  have hgap : 0 < gap := by
    dsimp [gap]
    rw [sub_pos]
    apply (div_lt_iff₀ hDreal).2
    nlinarith [hA]
  obtain ⟨n₁, hn₁⟩ := (denseSizes_const_mul_sq hc) eps heps
  let M₀ : ℕ := max (D * n₁) (Nat.ceil (A / gap) + 1)
  refine ⟨M₀, ?_⟩
  intro M K hM hK
  have hM_D : D * n₁ ≤ M := le_trans (le_max_left _ _) hM
  let N : ℕ := Nat.ceil ((2 * (M : ℝ)) / D)
  have hNreal : (0 : ℝ) ≤ (2 * (M : ℝ)) / D := by positivity
  have hNupper : (N : ℝ) < 2 * (M : ℝ) / D + 1 := by
    exact Nat.ceil_lt_add_one hNreal
  have hNlower : 2 * (M : ℝ) / D ≤ (N : ℝ) := Nat.le_ceil _
  have hN₁real : (n₁ : ℝ) ≤ 2 * (M : ℝ) / D := by
    have hM_Dreal : (D : ℝ) * n₁ ≤ M := by exact_mod_cast hM_D
    apply (le_div_iff₀ hDreal).2
    nlinarith
  have hN₁ : n₁ ≤ N := by
    have : (n₁ : ℝ) ≤ (N : ℝ) := le_trans hN₁real hNlower
    exact_mod_cast this
  obtain ⟨n', hnN', hn'upper, ⟨m, hm, rfl⟩⟩ := hn₁ N hN₁
  have hcard : Fintype.card (graphAt m hm).E = D * (c * m ^ 2) / 2 := by
    exact expanderEdgeCard (graphAt m hm)
  have hMN : M ≤ D * N / 2 := by
    have h2MN : 2 * M ≤ D * N := by
      have h2MNreal : (2 : ℝ) * M ≤ (N : ℝ) * D :=
        (div_le_iff₀ hDreal).mp hNlower
      have h2MNreal' : (2 : ℝ) * M ≤ D * N := by
        nlinarith [h2MNreal]
      exact_mod_cast h2MNreal'
    omega
  have hMcard : M ≤ Fintype.card (graphAt m hm).E := by
    rw [hcard]
    have hDN : D * N ≤ D * (c * m ^ 2) := Nat.mul_le_mul_left D hnN'
    omega
  have hn'upper_real : ((c * m ^ 2 : ℕ) : ℝ) ≤ (1 + eps) * (N : ℝ) := by
    exact hn'upper
  have hA_M : A ≤ gap * (M : ℝ) := by
    have hceil : Nat.ceil (A / gap) ≤ M := by
      have h0 : Nat.ceil (A / gap) + 1 ≤ M :=
        le_trans (le_max_right _ _) hM
      omega
    have hceil_real : A / gap ≤ (Nat.ceil (A / gap) : ℝ) := Nat.le_ceil _
    have hMreal : (Nat.ceil (A / gap) : ℝ) ≤ M := by exact_mod_cast hceil
    have : A / gap ≤ (M : ℝ) := le_trans hceil_real hMreal
    simpa [mul_comm] using (div_le_iff₀ hgap).mp this
  have hn'bound : (q : ℝ) * (c * m ^ 2 : ℕ) ≤ (M : ℝ) / 2 := by
    have hstep : (q : ℝ) * (c * m ^ 2 : ℕ) ≤ A * (2 * (M : ℝ) / D + 1) := by
      calc
        (q : ℝ) * (c * m ^ 2 : ℕ) ≤ (q : ℝ) * ((1 + eps) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hn'upper_real (by positivity)
        _ = A * (N : ℝ) := by ring
        _ ≤ A * (2 * (M : ℝ) / D + 1) := by
          exact le_of_lt (mul_lt_mul_of_pos_left hNupper (by positivity))
    have hA_bound : A * (2 * (M : ℝ) / D + 1) ≤ (M : ℝ) / 2 := by
      have hident : A * (2 * (M : ℝ) / D + 1) =
          (2 * A / D) * M + A := by ring
      rw [hident]
      dsimp [gap] at hA_M
      nlinarith [hA_M]
    exact hstep.trans hA_bound
  have hn'bound_nat : q * (c * m ^ 2) ≤ K := by
    have hKreal : (K : ℝ) = (M : ℝ) / 2 := by
      have hKreal' : (2 : ℝ) * K = M := by exact_mod_cast hK
      linarith
    have hknreal : ((q * (c * m ^ 2) : ℕ) : ℝ) ≤ (K : ℝ) := by
      rw [hKreal]
      simpa [Nat.cast_mul] using hn'bound
    exact_mod_cast hknreal
  exact ⟨m, hm, hMcard, hn'bound_nat⟩

theorem exists_explicit_dense_index_for_half_layer
    {D q c : ℕ} {rho : ℝ}
    (hD : 0 < D) (hq : 0 < q) (h4q : 4 * q < D) (hc : 0 < c)
    (graphAt : ∀ m : ℕ, 2 ≤ m → ExpanderGraphAt D rho (c * m ^ 2)) :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ m : ℕ, 2 ≤ m ∧ M ≤ D * (c * m ^ 2) / 2 ∧ q * (c * m ^ 2) ≤ K := by
  obtain ⟨M₀, hM₀⟩ := exists_explicit_dense_expander_for_half_layer
    hD hq h4q hc graphAt
  refine ⟨M₀, ?_⟩
  intro M K hM hK
  obtain ⟨m, hm, hMcard, hqK⟩ := hM₀ M K hM hK
  refine ⟨m, hm, ?_, hqK⟩
  rw [expanderEdgeCard (graphAt m hm)] at hMcard
  exact hMcard

/-- The vertex labelling `Fin n → X.V` read off `Fintype.equivFin`.

**Warning.**  `Fintype.equivFin` is `(Fintype.truncEquivFin _).out`, and `Trunc.out` is not just
noncomputable but *unspecified*: no lemma can say which bijection this is, so no fixed machine can
be proved to output the wiring read through it.  `Codes.Spielman.ExplicitEnumeration` supplies an
explicit labelling (`KeyEnumeration.vertexOfFin`), which enters through the graph-generic encoder
layer `paddedGraphTannerCheckCircuit` below. -/
def expanderVertexFin
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) : Fin n → X.V :=
  fun v => (Fintype.equivFin X.V).symm (Fin.cast X.card_V.symm v)

/-- The edge labelling `X.E → Fin M` read off `Fintype.equivFin`, given `Fintype.card X.E = M`. -/
def expanderEdgeFin
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) : X.E → Fin M :=
  fun e => Fin.cast hE (Fintype.equivFin X.E e)

/-- The ordered Tanner graph of an expander: right vertex `v` (a vertex of `X`) has as its ordered
neighborhood the labels of its `D` incident edges, in the order given by `X.graph.incident`. -/
def expanderOrderedTannerGraph
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) :
    OrderedTannerGraph (Fin M) (Fin n) D where
  neighborhood v i :=
    expanderEdgeFin X hE
      ((X.graph.incident (expanderVertexFin X v) i).1)

/-! ### The two labellings, carried as data

`expanderVertexFin` and `expanderEdgeFin` are bijections, and the Tanner wiring reads them and
nothing else about the labelling.  `ExpanderLabelling` is that pair of bijections *as data*, so a
construction may supply an explicitly enumerated pair instead of the `Fintype.equivFin`-derived one.
The `Fintype.equivFin` pair is `ExpanderLabelling.ofCard`, and every `expander…` form below is the
corresponding `labelled…` form at `ofCard`, by `rfl`. -/

/-- The `Fintype.equivFin`-derived vertex labelling, as an equivalence. -/
def expanderVertexEquiv
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) : Fin n ≃ X.V where
  toFun := expanderVertexFin X
  invFun v := Fin.cast X.card_V (Fintype.equivFin X.V v)
  left_inv i := by simp [expanderVertexFin]
  right_inv v := by simp [expanderVertexFin]

@[simp] theorem expanderVertexEquiv_apply
    {D n : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n) (v : Fin n) :
    expanderVertexEquiv X v = expanderVertexFin X v := rfl

/-- The `Fintype.equivFin`-derived edge labelling, as an equivalence. -/
def expanderEdgeEquiv
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) : X.E ≃ Fin M where
  toFun := expanderEdgeFin X hE
  invFun := fun i =>
    (Fintype.equivFin X.E).symm (Fin.cast hE.symm i)
  left_inv e := by
    simp [expanderEdgeFin]
  right_inv i := by
    simp [expanderEdgeFin]

theorem expanderEdgeEquiv_apply
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (e : X.E) :
    expanderEdgeEquiv X hE e = expanderEdgeFin X hE e := rfl

/-- Explicit `Fin`-labellings of the vertices and edges of an expander datum.  Carrying them as
data is what lets the Tanner wiring be emitted by a fixed machine: `Fintype.equivFin` is
`(Fintype.truncEquivFin _).out`, which no lemma can pin down. -/
structure ExpanderLabelling {D n : ℕ} {rho : ℝ}
    (X : ExpanderGraphAt D rho n) (M : ℕ) where
  /-- The vertex list, indexed by `Fin n`. -/
  vertexEquiv : Fin n ≃ X.V
  /-- The labelling of the edges by `Fin M`. -/
  edgeEquiv : X.E ≃ Fin M

/-- The unspecified labelling read off `Fintype.equivFin`. -/
def ExpanderLabelling.ofCard
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) : ExpanderLabelling X M where
  vertexEquiv := expanderVertexEquiv X
  edgeEquiv := expanderEdgeEquiv X hE

/-- The Tanner wiring read through a supplied labelling. -/
def labelledOrderedTannerGraph
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M) :
    OrderedTannerGraph (Fin M) (Fin n) D where
  neighborhood v i :=
    Lab.edgeEquiv ((X.graph.incident (Lab.vertexEquiv v) i).1)

theorem labelledOrderedTannerGraph_neighborhood
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M) (v : Fin n) (i : Fin D) :
    (labelledOrderedTannerGraph X Lab).neighborhood v i =
      Lab.edgeEquiv ((X.graph.incident (Lab.vertexEquiv v) i).1) := rfl

/-- The `Fintype.equivFin` wiring is the labelled wiring at `ExpanderLabelling.ofCard`. -/
theorem expanderOrderedTannerGraph_eq_labelled
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) :
    expanderOrderedTannerGraph X hE =
      labelledOrderedTannerGraph X (ExpanderLabelling.ofCard X hE) := rfl

theorem expanderOrderedTannerGraph_neighborhood
    {D n M : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (v : Fin n) (i : Fin D) :
    (expanderOrderedTannerGraph X hE).neighborhood v i =
      expanderEdgeFin X hE
        ((X.graph.incident (expanderVertexFin X v) i).1) := rfl

/-! ## The exact finite Tanner layer -/

/-- The Tanner check circuit of the expander `X` with local circuit `C`: one bit per edge in, and
`k` check bits per vertex out. -/
def expanderTannerCheckCircuit
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M)
    (C : SharedBinaryEncoderCircuit D k) :
    SharedBinaryEncoderCircuit M (k * n) :=
  tannerCheckCircuit (expanderOrderedTannerGraph X hE) C

theorem expanderTannerCheckCircuit_evalOutputs_apply
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (C : SharedBinaryEncoderCircuit D k)
    (x : Fin M → Bool) (v : Fin n) (q : Fin k) :
    (expanderTannerCheckCircuit X hE C).evalOutputs x
        (parallelFixedOutputIndex v q) =
      C.evalOutputs
        (fun i => x ((expanderOrderedTannerGraph X hE).neighborhood v i)) q := by
  change (parallelFixedOutput
      (tannerNeighborhoodCircuit (expanderOrderedTannerGraph X hE) C)).evalOutputs x
        (parallelFixedOutputIndex v q) = _
  rw [parallelFixedOutput_evalOutputs_apply]
  exact tannerNeighborhoodCircuit_evalOutputs
    (expanderOrderedTannerGraph X hE) C v x ▸ rfl

theorem expanderTannerCheckCircuit_size_le
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M)
    (C : SharedBinaryEncoderCircuit D k) :
    (expanderTannerCheckCircuit X hE C).size ≤ n * C.size := by
  simpa [expanderTannerCheckCircuit] using
    (tannerCheckCircuit_size_le (expanderOrderedTannerGraph X hE) C)

/-- The error-reduction layer whose check word is computed by
`expanderTannerCheckCircuit X hE C`. -/
def expanderTannerErrorReductionLayer
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M)
    (C : SharedBinaryEncoderCircuit D k) :
    ErrorReductionLayer M (k * n) where
  circuit := expanderTannerCheckCircuit X hE C

theorem expanderTannerErrorReductionLayer_size_le
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M)
    (C : SharedBinaryEncoderCircuit D k) :
    (expanderTannerErrorReductionLayer X hE C).circuit.size ≤ n * C.size := by
  simpa [expanderTannerErrorReductionLayer] using
    (expanderTannerCheckCircuit_size_le X hE C)

/-! ## Zero padding without introducing gates -/

/-- The gate-free circuit whose `outputs` output bits are all constantly `false`. -/
def constFalseVector (inputs : ℕ) : (outputs : ℕ) →
    SharedBinaryEncoderCircuit inputs outputs
  | 0 => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | outputs + 1 =>
      parallel (constFalseVector inputs outputs) (constFalseSharedCircuit inputs)

theorem constFalseVector_evalOutputs (inputs outputs : ℕ) (x : Fin inputs → Bool) :
    (constFalseVector inputs outputs).evalOutputs x = fun _ => false := by
  induction outputs with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ outputs ih =>
      rw [constFalseVector, parallel_evalOutputs]
      funext j
      induction j using Fin.addCases with
      | left j =>
          simpa [Fin.append_left] using congrFun ih j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          rw [Fin.append_right]
          exact congrFun (constFalseSharedCircuit_eval inputs x) 0

theorem constFalseVector_size (inputs outputs : ℕ) :
    (constFalseVector inputs outputs).size = 0 := by
  induction outputs with
  | zero => simp [constFalseVector, wireCircuit_size]
  | succ outputs ih =>
      simp [constFalseVector, parallel_size, ih, constFalseSharedCircuit_size]

/-- The gate-free circuit that copies its `inputs` bits and appends `outputs - inputs` zero bits. -/
def zeroExtendCircuit {inputs outputs : ℕ} (h : inputs ≤ outputs) :
    SharedBinaryEncoderCircuit inputs outputs :=
  castOutputs (Nat.add_sub_of_le h)
    (parallel (wireCircuit (fun i : Fin inputs => i))
      (constFalseVector inputs (outputs - inputs)))

theorem zeroExtendCircuit_size {inputs outputs : ℕ} (h : inputs ≤ outputs) :
    (zeroExtendCircuit h).size = 0 := by
  simp [zeroExtendCircuit, castOutputs_size, parallel_size, wireCircuit_size,
    constFalseVector_size]

theorem zeroExtendCircuit_evalOutputs_left {inputs outputs : ℕ} (h : inputs ≤ outputs)
    (x : Fin inputs → Bool) (i : Fin inputs) :
    (zeroExtendCircuit h).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le h) (Fin.castAdd (outputs - inputs) i)) = x i := by
  unfold zeroExtendCircuit
  rw [castOutputs_evalOutputs]
  change ((wireCircuit (fun i : Fin inputs => i)).parallel
      (constFalseVector inputs (outputs - inputs))).evalOutputs x
      (Fin.castAdd (outputs - inputs) i) = x i
  rw [parallel_evalOutputs, Fin.append_left]
  rw [wireCircuit_evalOutputs]

theorem zeroExtendCircuit_evalOutputs_right {inputs outputs : ℕ} (h : inputs ≤ outputs)
    (x : Fin inputs → Bool) (j : Fin (outputs - inputs)) :
    (zeroExtendCircuit h).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd inputs j)) = false := by
  unfold zeroExtendCircuit
  rw [castOutputs_evalOutputs]
  change ((wireCircuit (fun i : Fin inputs => i)).parallel
      (constFalseVector inputs (outputs - inputs))).evalOutputs x
      (Fin.natAdd inputs j) = false
  rw [parallel_evalOutputs, Fin.append_right]
  exact congrFun (constFalseVector_evalOutputs inputs (outputs - inputs) x) j

/-- Zero extension of a word: the first `inputs` bits are those of `x`, the rest are `false`. -/
def zeroExtendWord {inputs outputs : ℕ}
    (x : Fin inputs → Bool) : Fin outputs → Bool :=
  fun j => if hj : (j : ℕ) < inputs then x ⟨j, hj⟩ else false

theorem zeroExtendCircuit_evalOutputs {inputs outputs : ℕ} (h : inputs ≤ outputs)
    (x : Fin inputs → Bool) (j : Fin outputs) :
    (zeroExtendCircuit h).evalOutputs x j = zeroExtendWord x j := by
  classical
  by_cases hj : (j : ℕ) < inputs
  · let i : Fin inputs := ⟨j, hj⟩
    have hji : j = Fin.cast (Nat.add_sub_of_le h)
        (Fin.castAdd (outputs - inputs) i) := by
      ext
      rfl
    rw [hji, zeroExtendCircuit_evalOutputs_left]
    simp [zeroExtendWord, i, hj]
  · let j' : Fin (outputs - inputs) := ⟨(j : ℕ) - inputs, by omega⟩
    have hji : j = Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd inputs j') := by
      ext
      dsimp [j']
      omega
    rw [hji, zeroExtendCircuit_evalOutputs_right]
    simp [zeroExtendWord]

/-- The padded Tanner layer from `M` to `K` bits: zero-extend the message to the `M'` edges of `X`,
apply `expanderTannerCheckCircuit X hE C`, and append `K - k * n` zero bits.  Only the Tanner
check circuit contributes gates. -/
def paddedTannerCheckCircuit
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    SharedBinaryEncoderCircuit M K :=
  castOutputs (Nat.add_sub_of_le hOut)
    (parallel
      (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
      (constFalseVector M (K - k * n)))

theorem paddedTannerCheckCircuit_evalOutputs_graph
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (v : Fin n) (q : Fin k) :
    (paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut)
          (Fin.castAdd (K - k * n) (parallelFixedOutputIndex v q))) =
      C.evalOutputs
        (fun i => zeroExtendWord x
          ((expanderOrderedTannerGraph X hE).neighborhood v i)) q := by
  unfold paddedTannerCheckCircuit
  rw [castOutputs_evalOutputs]
  change (parallel
      (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
      (constFalseVector M (K - k * n))).evalOutputs x
      (Fin.castAdd (K - k * n) (parallelFixedOutputIndex v q)) = _
  rw [parallel_evalOutputs, Fin.append_left, compose_evalOutputs]
  rw [expanderTannerCheckCircuit_evalOutputs_apply]
  congr 1
  funext i
  exact zeroExtendCircuit_evalOutputs hIn x
    ((expanderOrderedTannerGraph X hE).neighborhood v i)

theorem paddedTannerCheckCircuit_evalOutputs_padding
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (j : Fin (K - k * n)) :
    (paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut) (Fin.natAdd (k * n) j)) = false := by
  unfold paddedTannerCheckCircuit
  rw [castOutputs_evalOutputs]
  change (parallel
      (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
      (constFalseVector M (K - k * n))).evalOutputs x
      (Fin.natAdd (k * n) j) = false
  rw [parallel_evalOutputs, Fin.append_right]
  exact congrFun (constFalseVector_evalOutputs M (K - k * n) x) j

theorem paddedTannerCheckCircuit_size_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    (paddedTannerCheckCircuit X hE hIn hOut C).size ≤ n * C.size := by
  simp only [paddedTannerCheckCircuit, castOutputs_size, parallel_size,
    compose_size, zeroExtendCircuit_size, constFalseVector_size, Nat.zero_add]
  exact expanderTannerCheckCircuit_size_le X hE C

/-! ## The encoder layer over an arbitrary ordered Tanner graph

`paddedTannerCheckCircuit` reads its `ExpanderGraphAt` only through the ordered Tanner graph
`expanderOrderedTannerGraph X hE`, i.e. through the wiring `neighborhood`.  Factoring that
dependence out is what lets the wiring be replaced by an explicitly enumerated one
(`Codes.Spielman.ExplicitEnumeration`) without changing any circuit-level statement: the
definitions below are the graph-generalized forms, and the `ExpanderGraphAt` forms above are their
instances at `expanderOrderedTannerGraph X hE`, by `rfl`. -/

/-- The padded Tanner layer from `M` to `K` bits over an arbitrary ordered Tanner graph `G` with
`M'` left and `n` right vertices: zero-extend, apply `tannerCheckCircuit G C`, and append
`K - k * n` zero bits. -/
def paddedGraphTannerCheckCircuit
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    SharedBinaryEncoderCircuit M K :=
  castOutputs (Nat.add_sub_of_le hOut)
    (parallel
      (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
      (constFalseVector M (K - k * n)))

/-- The `ExpanderGraphAt` layer is the graph layer at the wiring `expanderOrderedTannerGraph`. -/
theorem paddedTannerCheckCircuit_eq_paddedGraph
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    paddedTannerCheckCircuit X hE hIn hOut C =
      paddedGraphTannerCheckCircuit (expanderOrderedTannerGraph X hE) hIn hOut C := rfl

theorem tannerCheckCircuit_evalOutputs_apply
    {D n k M' : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M' → Bool) (v : Fin n) (q : Fin k) :
    (tannerCheckCircuit G C).evalOutputs x (parallelFixedOutputIndex v q) =
      C.evalOutputs (fun i => x (G.neighborhood v i)) q := by
  change (parallelFixedOutput (tannerNeighborhoodCircuit G C)).evalOutputs x
      (parallelFixedOutputIndex v q) = _
  rw [parallelFixedOutput_evalOutputs_apply]
  exact tannerNeighborhoodCircuit_evalOutputs G C v x ▸ rfl

theorem paddedGraphTannerCheckCircuit_evalOutputs_graph
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (v : Fin n) (q : Fin k) :
    (paddedGraphTannerCheckCircuit G hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut)
          (Fin.castAdd (K - k * n) (parallelFixedOutputIndex v q))) =
      C.evalOutputs (fun i => zeroExtendWord x (G.neighborhood v i)) q := by
  unfold paddedGraphTannerCheckCircuit
  rw [castOutputs_evalOutputs]
  change (parallel
      (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
      (constFalseVector M (K - k * n))).evalOutputs x
      (Fin.castAdd (K - k * n) (parallelFixedOutputIndex v q)) = _
  rw [parallel_evalOutputs, Fin.append_left, compose_evalOutputs]
  rw [tannerCheckCircuit_evalOutputs_apply]
  congr 1
  funext i
  exact zeroExtendCircuit_evalOutputs hIn x (G.neighborhood v i)

theorem paddedGraphTannerCheckCircuit_evalOutputs_padding
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (j : Fin (K - k * n)) :
    (paddedGraphTannerCheckCircuit G hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut) (Fin.natAdd (k * n) j)) = false := by
  unfold paddedGraphTannerCheckCircuit
  rw [castOutputs_evalOutputs]
  change (parallel
      (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
      (constFalseVector M (K - k * n))).evalOutputs x
      (Fin.natAdd (k * n) j) = false
  rw [parallel_evalOutputs, Fin.append_right]
  exact congrFun (constFalseVector_evalOutputs M (K - k * n) x) j

theorem paddedGraphTannerCheckCircuit_size_le
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    (paddedGraphTannerCheckCircuit G hIn hOut C).size ≤ n * C.size := by
  simp only [paddedGraphTannerCheckCircuit, castOutputs_size, parallel_size,
    compose_size, zeroExtendCircuit_size, constFalseVector_size, Nat.zero_add]
  exact tannerCheckCircuit_size_le G C

/-! ## The encoder layer at a supplied labelling

This is `paddedGraphTannerCheckCircuit` at the wiring of a supplied `ExpanderLabelling`.  The
`Fintype.equivFin` form `paddedTannerCheckCircuit` is its instance at
`ExpanderLabelling.ofCard`, by `rfl`. -/

/-- The padded Tanner layer `paddedGraphTannerCheckCircuit` over the wiring of the expander `X`
read through the labelling `Lab`. -/
def labelledTannerCheckCircuit
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    SharedBinaryEncoderCircuit M K :=
  paddedGraphTannerCheckCircuit (labelledOrderedTannerGraph X Lab) hIn hOut C

/-- The `Fintype.equivFin` layer is the labelled layer at `ExpanderLabelling.ofCard`. -/
theorem paddedTannerCheckCircuit_eq_labelled
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    paddedTannerCheckCircuit X hE hIn hOut C =
      labelledTannerCheckCircuit X (ExpanderLabelling.ofCard X hE) hIn hOut C := rfl

theorem labelledTannerCheckCircuit_evalOutputs_graph
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (v : Fin n) (q : Fin k) :
    (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut)
          (Fin.castAdd (K - k * n) (parallelFixedOutputIndex v q))) =
      C.evalOutputs
        (fun i => zeroExtendWord x
          ((labelledOrderedTannerGraph X Lab).neighborhood v i)) q :=
  paddedGraphTannerCheckCircuit_evalOutputs_graph _ hIn hOut C x v q

theorem labelledTannerCheckCircuit_evalOutputs_padding
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) (x : Fin M → Bool)
    (j : Fin (K - k * n)) :
    (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x
        (Fin.cast (Nat.add_sub_of_le hOut) (Fin.natAdd (k * n) j)) = false :=
  paddedGraphTannerCheckCircuit_evalOutputs_padding _ hIn hOut C x j

theorem labelledTannerCheckCircuit_size_le
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    (labelledTannerCheckCircuit X Lab hIn hOut C).size ≤ n * C.size :=
  paddedGraphTannerCheckCircuit_size_le _ hIn hOut C

end

end Codes.Spielman
