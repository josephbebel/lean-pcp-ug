import Games.FeigeKilian.McKayWormald.ReverseY2Y3.FixedD
import Games.FeigeKilian.McKayWormald.ReverseY3.NonDiagonalCarrier
import Games.FeigeKilian.McKayWormald.ReverseY3.CleanAggregate

/-!
# McKay--Wormald: the cell cases of the `Y₂`--`Y₃(P₁P₅)` and `Y₂`--`Y₃(P₄P₈)` profiles

The clean `Y₂` ∩ `Y₃(P₁P₅)` profile has one source support edge, one endpoint support edge, and
four local source-to-endpoint multiplicities. Throughout, `z₁ = z.1.1` and `z₂ = z.2.1` are the
two source vertices of an initial choice `z`, and `e = ((a₁, a₂), (b₁, b₂))` are the two endpoint
pairs. For each endpoint cell (non-diagonal, first-diagonal, second-diagonal, both-diagonal) this
file defines the residual carrier, the graph of required edges not already in `D`, and shows that
summing the profile over clean residual graphs gives the number of clean residual graphs
containing that carrier. The same is done for the `P₄P₈` case, which differs by swapping the
endpoint pairs. The cases are then assembled into the fixed-cell and fixed-`D` identities, and
the non-diagonal `P₁P₅` main-term aggregate is bounded by the source moments using the
prescribed-graph probability estimate and the geometric majorant of Lemma 3.4; the diagonal and
collision cases enter the Lemma 4.4 aggregate separately.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The non-diagonal `P₁P₅` residual carrier: the graph with the six edges `z₁z₂`, `a₁a₂`,
`z₁a₁`, `z₁b₁`, `z₂a₂`, `z₂b₂`, each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2) ⊔
  ((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.1.1) ⊔
  ((if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.2.1) ⊔
  ((if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.2.1 e.1.2) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2)))))

/-- An optional residual edge is contained in S exactly when its D/S support test holds. -/
lemma mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    {n : ℕ} (D S : SimpleGraph (Fin n)) (a b : Fin n) (hne : a ≠ b) :
    (∀ u v, (if D.Adj a b then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge a b).Adj u v → S.Adj u v) ↔
      D.Adj a b ∨ S.Adj a b := by
  by_cases hD : D.Adj a b
  · simp [hD]
  · simp only [hD, ite_false]
    constructor
    · intro h
      exact Or.inr (by
        apply h a b
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    · intro h
      rcases h with hD' | hS
      · exact hD' |>.elim
      · intro u v huv
        rw [SimpleGraph.edge_adj] at huv
        rcases huv.1 with huv | huv
        · rcases huv with ⟨rfl, rfl⟩
          exact hS
        · rcases huv with ⟨rfl, rfl⟩
          exact S.adj_comm _ _ |>.mp hS

/-- A graph `S` contains the non-diagonal `P₁P₅` carrier exactly when the six `D`/`S` support
tests of this case hold. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
      (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) := by
  rcases hneq with ⟨hab, hac, hza, hzc, hwb, hwd, _, _⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.1.1 e.1.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.1.1 hza
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.2.1 hzc
  have h5 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.1.2 hwb
  have h6 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.2.2 hwd
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hleft (hright (hright (hright h)))
    have h5' := hleft (hright (hright (hright (hright h))))
    have h6' := hright (hright (hright (hright (hright h))))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4', h5.mp h5', h6.mp h6'⟩
  · rintro ⟨h1', h2', h3', h4', h5', h6'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · apply hsup
          · exact h4.mpr h4'
          · apply hsup
            · exact h5.mpr h5'
            · exact h6.mpr h6'

/-- Non-diagonal local profiles vanish exactly when one of their two support tests vanishes. -/
lemma mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff
    {n : ℕ} {D S : SimpleGraph (Fin n)} {v a b : Fin n}
    (hab : a ≠ b) :
    mckayWormaldDSIncidenceTwoEndpointProfile D S v a b ≠ 0 ↔
      (D.Adj v a ∨ S.Adj v a) ∧ (D.Adj v b ∨ S.Adj v b) := by
  by_cases hDa : D.Adj v a <;>
    by_cases hSa : S.Adj v a <;>
    by_cases hDb : D.Adj v b <;>
    by_cases hSb : S.Adj v b <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, hDa, hSa, hDb, hSb]

lemma mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support
    {n : ℕ} {D S : SimpleGraph (Fin n)} {v a b : Fin n}
    (hab : a ≠ b)
    (hsupport :
      (D.Adj v a ∨ S.Adj v a) ∧ (D.Adj v b ∨ S.Adj v b)) :
    mckayWormaldDSIncidenceTwoEndpointProfile D S v a b =
      (if D.Adj v a then 2 else 1) * (if D.Adj v b then 2 else 1) := by
  rcases hsupport with ⟨hA, hB⟩
  by_cases hDa : D.Adj v a <;>
    by_cases hDb : D.Adj v b
  · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, hDa, hDb]
  · have hSb : S.Adj v b := hB.resolve_left hDb
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, hDa, hDb, hSb]
  · have hSa : S.Adj v a := hA.resolve_left hDa
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, hDa, hDb, hSa]
  · have hSa : S.Adj v a := hA.resolve_left hDa
    have hSb : S.Adj v b := hB.resolve_left hDb
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hab, hDa, hDb, hSa, hSb]

/-- A profile with its center at either endpoint is a zero boundary case. -/
lemma mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
    {n : ℕ} {D S : SimpleGraph (Fin n)} {v a b : Fin n}
    (h : v = a ∨ v = b) :
    mckayWormaldDSIncidenceTwoEndpointProfile D S v a b = 0 := by
  rcases h with h | h
  · subst a
    simp [mckayWormaldDSIncidenceTwoEndpointProfile]
  · subst b
    by_cases h' : a = v <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, h']

/-- The clean `P₁P₅` case has no support when its source pair is a loop. -/
lemma mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported_false_of_source_collision
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (h : z.1.1 = z.2.1) :
    ¬ mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
  simp [mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported, h]

/-- The clean `P₄P₈` case has no support when its source pair is a loop. -/
lemma mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported_false_of_source_collision
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (h : z.1.1 = z.2.1) :
    ¬ mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
  simp [mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported, h]

/-- The `P₁P₅` case has no support when its endpoint pair is a loop. -/
lemma mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported_false_of_first_endpoint_collision
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (h : e.1.1 = e.1.2) :
    ¬ mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
  simp [mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported, h]

/-- The `P₄P₈` case has no support when its endpoint pair is a loop. -/
lemma mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported_false_of_second_endpoint_collision
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (h : e.2.1 = e.2.2) :
    ¬ mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
  simp [mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported, h]

/-- A nonzero source-noncollision profile lies in exactly one of the four endpoint cells. -/
theorem mckayWormaldDSIncidenceTwoEndpointProfile_source_noncollision_cases
    {n d : ℕ}
    {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hsource : z.1.1 ≠ z.2.1)
    (hprofile :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
        mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0) :
    (z.1.1 ≠ z.2.1 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) ∨
      (e.2.1 = e.1.1 ∧ z.1.1 ≠ z.2.1 ∧
        e.1.2 ≠ e.2.2 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
        D.Adj z.1.1 e.1.1) ∨
      (e.2.2 = e.1.2 ∧ z.1.1 ≠ z.2.1 ∧
        e.1.1 ≠ e.2.1 ∧
        z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        D.Adj z.2.1 e.1.2) ∨
      (e.2.1 = e.1.1 ∧ e.2.2 = e.1.2 ∧ z.1.1 ≠ z.2.1 ∧
        D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2) := by
  have hprofile1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 ≠ 0 := by
    intro hzero
    apply hprofile
    simp [hzero]
  have hprofile2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0 := by
    intro hzero
    apply hprofile
    simp [hzero]
  have hza : z.1.1 ≠ e.1.1 := by
    intro h
    apply hprofile1
    exact
      mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
        (D := D) (S := S) (v := z.1.1) (a := e.1.1) (b := e.2.1) (Or.inl h)
  have hzc : z.1.1 ≠ e.2.1 := by
    intro h
    apply hprofile1
    exact
      mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
        (D := D) (S := S) (v := z.1.1) (a := e.1.1) (b := e.2.1) (Or.inr h)
  have hwb : z.2.1 ≠ e.1.2 := by
    intro h
    apply hprofile2
    exact
      mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
        (D := D) (S := S) (v := z.2.1) (a := e.1.2) (b := e.2.2) (Or.inl h)
  have hwd : z.2.1 ≠ e.2.2 := by
    intro h
    apply hprofile2
    exact
      mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
        (D := D) (S := S) (v := z.2.1) (a := e.1.2) (b := e.2.2) (Or.inr h)
  by_cases hdiag1 : e.2.1 = e.1.1
  · by_cases hdiag2 : e.2.2 = e.1.2
    · have hD1 : D.Adj z.1.1 e.1.1 := by
        by_contra hD
        apply hprofile1
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD]
      have hD2 : D.Adj z.2.1 e.1.2 := by
        by_contra hD
        apply hprofile2
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD]
      exact Or.inr (Or.inr (Or.inr ⟨hdiag1, hdiag2, hsource, hD1, hD2⟩))
    · exact Or.inr (Or.inl ⟨hdiag1, hsource, Ne.symm hdiag2, hwb, hwd, by
        by_contra hD
        apply hprofile1
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD]⟩)
  · by_cases hdiag2 : e.2.2 = e.1.2
    · exact Or.inr (Or.inr (Or.inl ⟨hdiag2, hsource, Ne.symm hdiag1, hza, hzc, by
        by_contra hD
        apply hprofile2
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD]⟩))
    · exact Or.inl ⟨hsource, hza, hzc, hwb, hwd, Ne.symm hdiag1, Ne.symm hdiag2⟩

lemma mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount_pow
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (if D.Adj z.1.1 e.1.1 then 2 else 1) *
        (if D.Adj z.1.1 e.2.1 then 2 else 1) *
        (if D.Adj z.2.1 e.1.2 then 2 else 1) *
        (if D.Adj z.2.1 e.2.2 then 2 else 1) =
      2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
  by_cases h1 : D.Adj z.1.1 e.1.1 <;>
    by_cases h2 : D.Adj z.1.1 e.2.1 <;>
    by_cases h3 : D.Adj z.2.1 e.1.2 <;>
    by_cases h4 : D.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount, h1, h2, h3, h4]

/-- The non-diagonal P1P5 profile is the optional-edge carrier indicator with its four local
double-link multiplicities. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hab, hac, hza, hzc, hwb, hwd, hacross, hbdcross⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 :=
    ⟨hab, hac, hza, hzc, hwb, hwd, hacross, hbdcross⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprof1support (h :
    mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 ≠ 0) :
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
        (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hacross).mp h
  have hprof2support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0) :
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hbdcross).mp h
  have hpow := mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue1 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hacross
        ⟨hsupport.2.2.1, hsupport.2.2.2.1⟩
    have hvalue2 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hbdcross
        ⟨hsupport.2.2.2.2.1, hsupport.2.2.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hvalue1, hvalue2]
    calc
      w * ((if D.Adj z.1.1 e.1.1 then 2 else 1) *
          (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
          ((if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) =
          w * (((if D.Adj z.1.1 e.1.1 then 2 else 1) *
            (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
            (if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) := by ring
      _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero1 :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 0
      · simp [hzero1]
      · by_cases hzero2 :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 0
        · simp [hzero2]
        · exfalso
          apply hC
          apply hcarrier.mpr
          rcases hbranch with ⟨hsource, hendpoint⟩
          have hs1 := hprof1support hzero1
          have hs2 := hprof2support hzero2
          exact ⟨hsource, hendpoint, hs1.1, hs1.2, hs2.1, hs2.2⟩
    · simp [hbranch]

/-- Summing the non-diagonal profile over clean residual graphs gives the prescribed-carrier
cardinality, with the four local double-link factors retained. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_profile_indicator
          D S.1 z e w hneq
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) := by
      rfl

/-- The non-diagonal profile aggregate has an exact prescribed-carrier form when the full
six-cell guard is retained. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sixCell_aggregate_sum_eq_prescribedGraph_card_sum
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1 z.2.1 e then
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                D S.1 z e then
              weight e *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2
            else 0
        else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          else 0 := by
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
      z.1.1 z.2.1 e
  · rw [ite_eq_left hcells, ite_eq_left hcells]
    have h14 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 4)
    have h03 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 3)
    have h10 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 0)
    have h12 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 2)
    have h43 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 3)
    have h45 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 5)
    have h02 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 2)
    have h35 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (3 : Fin 6) ≠ 5)
    exact
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
        D z e (weight e) (by
          simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using
            ⟨h14, h03, h10, h12, h43, h45, h02, h35⟩)
  · simp [hcells]

/-- The non-diagonal `P₁P₅` carrier has at most the six displayed residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_le_six
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card ≤ 6 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.1.1 e.1.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  let F : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let G : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.1.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hF : F.card ≤ 1 := by
    dsimp [F]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hG : G.card ≤ 1 := by
    dsimp [G]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hFG : (F ∪ G).card ≤ F.card + G.card := Finset.card_union_le _ _
  have hEFG : (E ∪ (F ∪ G)).card ≤ E.card + (F.card + G.card) := by
    calc
      (E ∪ (F ∪ G)).card ≤ E.card + (F ∪ G).card := Finset.card_union_le _ _
      _ ≤ E.card + (F.card + G.card) := Nat.add_le_add_left hFG _
  have hCEFG : (C ∪ (E ∪ (F ∪ G))).card ≤
      C.card + (E.card + (F.card + G.card)) := by
    calc
      (C ∪ (E ∪ (F ∪ G))).card ≤ C.card + (E ∪ (F ∪ G)).card :=
        Finset.card_union_le _ _
      _ ≤ C.card + (E.card + (F.card + G.card)) :=
        Nat.add_le_add_left hEFG _
  have hBCEFG : (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
      B.card + (C.card + (E.card + (F.card + G.card))) := by
    calc
      (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
          B.card + (C ∪ (E ∪ (F ∪ G))).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + (E.card + (F.card + G.card))) :=
        Nat.add_le_add_left hCEFG _
  change (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤ 6
  calc
    (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤
        A.card + (B ∪ (C ∪ (E ∪ (F ∪ G)))).card := Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + (E.card + (F.card + G.card)))) :=
      Nat.add_le_add_left hBCEFG _
    _ ≤ 6 := by omega

/-- The number of the two support edges `z₁z₂` and `a₁a₂` of the `P₁P₅` carrier that already
lie in `D` (`0`, `1` or `2`). -/
def mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  (if D.Adj z.1.1 z.2.1 then 1 else 0) +
    (if D.Adj e.1.1 e.1.2 then 1 else 0)

/-- On the full six-cell guard, the six optional P₁P₅ edges are distinct.  Thus the residual
carrier cardinality is the number of optional edges not already supplied by `D`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_eq_six_sub_support_and_sourceDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
      z.1.1 z.2.1 e) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card =
      6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
        mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
  let x : Fin 6 → Fin n :=
    (![e.1.1, z.1.1, e.2.1, e.1.2, z.2.1, e.2.2] : Fin 6 → Fin n)
  have hx : Function.Injective x := by
    simpa [x, mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using hcells
  have xNe {i j : Fin 6} (hij : i ≠ j) : x i ≠ x j := by
    intro h
    exact hij (hx h)
  have edgeNe {i j k l : Fin 6}
      (h₁ : i ≠ k ∨ j ≠ l) (h₂ : i ≠ l ∨ j ≠ k) :
      s(x i, x j) ≠ s(x k, x l) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hik, hjl⟩ | ⟨hil, hjk⟩
    · rcases h₁ with h₁ | h₁
      · exact h₁ (hx hik)
      · exact h₁ (hx hjl)
    · rcases h₂ with h₂ | h₂
      · exact h₂ (hx hil)
      · exact h₂ (hx hjk)
  have hABedge : s(z.1.1, z.2.1) ≠ s(e.1.1, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (4 : Fin 6))
        (k := (0 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hACedge : s(z.1.1, z.2.1) ≠ s(z.1.1, e.1.1) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (4 : Fin 6))
        (k := (1 : Fin 6)) (l := (0 : Fin 6)) (by decide) (by decide))
  have hAEedge : s(z.1.1, z.2.1) ≠ s(z.1.1, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (4 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hAFedge : s(z.1.1, z.2.1) ≠ s(z.2.1, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (4 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hAGedge : s(z.1.1, z.2.1) ≠ s(z.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (4 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hBCedge : s(e.1.1, e.1.2) ≠ s(z.1.1, e.1.1) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (1 : Fin 6)) (l := (0 : Fin 6)) (by decide) (by decide))
  have hBEedge : s(e.1.1, e.1.2) ≠ s(z.1.1, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hBFedge : s(e.1.1, e.1.2) ≠ s(z.2.1, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hBGedge : s(e.1.1, e.1.2) ≠ s(z.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hCEedge : s(z.1.1, e.1.1) ≠ s(z.1.1, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hCFedge : s(z.1.1, e.1.1) ≠ s(z.2.1, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hCGedge : s(z.1.1, e.1.1) ≠ s(z.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hEFedge : s(z.1.1, e.2.1) ≠ s(z.2.1, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (2 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hEGedge : s(z.1.1, e.2.1) ≠ s(z.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (2 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hFGedge : s(z.2.1, e.1.2) ≠ s(z.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (4 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have conditionalEdgeFinset_eq {p : Prop} (u v : Fin n) (huv : u ≠ v) :
      (if p then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge u v).edgeFinset =
        if p then ∅ else {s(u, v)} := by
    by_cases hp : p
    · ext q
      rw [SimpleGraph.mem_edgeFinset]
      simp [hp]
    · ext q
      rw [SimpleGraph.mem_edgeFinset]
      simp [hp, SimpleGraph.edgeSet_edge_of_ne huv]
  let A : Finset (Sym2 (Fin n)) :=
    if D.Adj z.1.1 z.2.1 then ∅ else {s(z.1.1, z.2.1)}
  let B : Finset (Sym2 (Fin n)) :=
    if D.Adj e.1.1 e.1.2 then ∅ else {s(e.1.1, e.1.2)}
  let C : Finset (Sym2 (Fin n)) :=
    if D.Adj z.1.1 e.1.1 then ∅ else {s(z.1.1, e.1.1)}
  let E : Finset (Sym2 (Fin n)) :=
    if D.Adj z.1.1 e.2.1 then ∅ else {s(z.1.1, e.2.1)}
  let F : Finset (Sym2 (Fin n)) :=
    if D.Adj z.2.1 e.1.2 then ∅ else {s(z.2.1, e.1.2)}
  let G : Finset (Sym2 (Fin n)) :=
    if D.Adj z.2.1 e.2.2 then ∅ else {s(z.2.1, e.2.2)}
  have hA :
      (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge z.1.1 z.2.1).edgeFinset = A := by
    dsimp [A]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide)))
  have hB :
      (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge e.1.1 e.1.2).edgeFinset = B := by
    dsimp [B]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide)))
  have hC :
      (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge z.1.1 e.1.1).edgeFinset = C := by
    dsimp [C]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide)))
  have hE :
      (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge z.1.1 e.2.1).edgeFinset = E := by
    dsimp [E]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide)))
  have hF :
      (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge z.2.1 e.1.2).edgeFinset = F := by
    dsimp [F]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide)))
  have hG :
      (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge z.2.1 e.2.2).edgeFinset = G := by
    dsimp [G]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide)))
  have hcarrier :
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset =
        A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G)))) := by
    rw [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier]
    simp only [SimpleGraph.edgeFinset_sup]
    rw [hA, hB, hC, hE, hF, hG]
  have optionalDisjoint (p q : Prop) (u v : Sym2 (Fin n)) (huv : u ≠ v) :
      Disjoint (if p then (∅ : Finset (Sym2 (Fin n))) else {u})
        (if q then (∅ : Finset (Sym2 (Fin n))) else {v}) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, huv]
  have hAB : Disjoint A B := by
    dsimp [A, B]
    exact optionalDisjoint (D.Adj z.1.1 z.2.1) (D.Adj e.1.1 e.1.2)
      s(z.1.1, z.2.1) s(e.1.1, e.1.2) hABedge
  have hAC : Disjoint A C := by
    dsimp [A, C]
    exact optionalDisjoint (D.Adj z.1.1 z.2.1) (D.Adj z.1.1 e.1.1)
      s(z.1.1, z.2.1) s(z.1.1, e.1.1) hACedge
  have hAE : Disjoint A E := by
    dsimp [A, E]
    exact optionalDisjoint (D.Adj z.1.1 z.2.1) (D.Adj z.1.1 e.2.1)
      s(z.1.1, z.2.1) s(z.1.1, e.2.1) hAEedge
  have hAF : Disjoint A F := by
    dsimp [A, F]
    exact optionalDisjoint (D.Adj z.1.1 z.2.1) (D.Adj z.2.1 e.1.2)
      s(z.1.1, z.2.1) s(z.2.1, e.1.2) hAFedge
  have hAG : Disjoint A G := by
    dsimp [A, G]
    exact optionalDisjoint (D.Adj z.1.1 z.2.1) (D.Adj z.2.1 e.2.2)
      s(z.1.1, z.2.1) s(z.2.1, e.2.2) hAGedge
  have hBC : Disjoint B C := by
    dsimp [B, C]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj z.1.1 e.1.1)
      s(e.1.1, e.1.2) s(z.1.1, e.1.1) hBCedge
  have hBE : Disjoint B E := by
    dsimp [B, E]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj z.1.1 e.2.1)
      s(e.1.1, e.1.2) s(z.1.1, e.2.1) hBEedge
  have hBF : Disjoint B F := by
    dsimp [B, F]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj z.2.1 e.1.2)
      s(e.1.1, e.1.2) s(z.2.1, e.1.2) hBFedge
  have hBG : Disjoint B G := by
    dsimp [B, G]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj z.2.1 e.2.2)
      s(e.1.1, e.1.2) s(z.2.1, e.2.2) hBGedge
  have hCE : Disjoint C E := by
    dsimp [C, E]
    exact optionalDisjoint (D.Adj z.1.1 e.1.1) (D.Adj z.1.1 e.2.1)
      s(z.1.1, e.1.1) s(z.1.1, e.2.1) hCEedge
  have hCF : Disjoint C F := by
    dsimp [C, F]
    exact optionalDisjoint (D.Adj z.1.1 e.1.1) (D.Adj z.2.1 e.1.2)
      s(z.1.1, e.1.1) s(z.2.1, e.1.2) hCFedge
  have hCG : Disjoint C G := by
    dsimp [C, G]
    exact optionalDisjoint (D.Adj z.1.1 e.1.1) (D.Adj z.2.1 e.2.2)
      s(z.1.1, e.1.1) s(z.2.1, e.2.2) hCGedge
  have hEF : Disjoint E F := by
    dsimp [E, F]
    exact optionalDisjoint (D.Adj z.1.1 e.2.1) (D.Adj z.2.1 e.1.2)
      s(z.1.1, e.2.1) s(z.2.1, e.1.2) hEFedge
  have hEG : Disjoint E G := by
    dsimp [E, G]
    exact optionalDisjoint (D.Adj z.1.1 e.2.1) (D.Adj z.2.1 e.2.2)
      s(z.1.1, e.2.1) s(z.2.1, e.2.2) hEGedge
  have hFG : Disjoint F G := by
    dsimp [F, G]
    exact optionalDisjoint (D.Adj z.2.1 e.1.2) (D.Adj z.2.1 e.2.2)
      s(z.2.1, e.1.2) s(z.2.1, e.2.2) hFGedge
  have hAall : Disjoint A (B ∪ (C ∪ (E ∪ (F ∪ G)))) :=
    (Finset.disjoint_union_right).2 ⟨hAB, (Finset.disjoint_union_right).2
      ⟨hAC, (Finset.disjoint_union_right).2
        ⟨hAE, (Finset.disjoint_union_right).2 ⟨hAF, hAG⟩⟩⟩⟩
  have hBall : Disjoint B (C ∪ (E ∪ (F ∪ G))) :=
    (Finset.disjoint_union_right).2 ⟨hBC, (Finset.disjoint_union_right).2
      ⟨hBE, (Finset.disjoint_union_right).2 ⟨hBF, hBG⟩⟩⟩
  have hCall : Disjoint C (E ∪ (F ∪ G)) :=
    (Finset.disjoint_union_right).2 ⟨hCE, (Finset.disjoint_union_right).2
      ⟨hCF, hCG⟩⟩
  have hEall : Disjoint E (F ∪ G) :=
    (Finset.disjoint_union_right).2 ⟨hEF, hEG⟩
  have hAcard : A.card = if D.Adj z.1.1 z.2.1 then 0 else 1 := by
    by_cases hp : D.Adj z.1.1 z.2.1 <;> simp [A, hp]
  have hBcard : B.card = if D.Adj e.1.1 e.1.2 then 0 else 1 := by
    by_cases hp : D.Adj e.1.1 e.1.2 <;> simp [B, hp]
  have hCcard : C.card = if D.Adj z.1.1 e.1.1 then 0 else 1 := by
    by_cases hp : D.Adj z.1.1 e.1.1 <;> simp [C, hp]
  have hEcard : E.card = if D.Adj z.1.1 e.2.1 then 0 else 1 := by
    by_cases hp : D.Adj z.1.1 e.2.1 <;> simp [E, hp]
  have hFcard : F.card = if D.Adj z.2.1 e.1.2 then 0 else 1 := by
    by_cases hp : D.Adj z.2.1 e.1.2 <;> simp [F, hp]
  have hGcard : G.card = if D.Adj z.2.1 e.2.2 then 0 else 1 := by
    by_cases hp : D.Adj z.2.1 e.2.2 <;> simp [G, hp]
  calc
    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card =
        (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card := by rw [hcarrier]
    _ = A.card + (B ∪ (C ∪ (E ∪ (F ∪ G)))).card :=
      Finset.card_union_of_disjoint hAall
    _ = A.card + (B.card + (C ∪ (E ∪ (F ∪ G))).card) := by
      rw [Finset.card_union_of_disjoint hBall]
    _ = A.card + (B.card + (C.card + (E ∪ (F ∪ G)).card)) := by
      rw [Finset.card_union_of_disjoint hCall]
    _ = A.card + (B.card + (C.card + (E.card + (F ∪ G).card))) := by
      rw [Finset.card_union_of_disjoint hEall]
    _ = A.card + (B.card + (C.card + (E.card + (F.card + G.card)))) := by
      rw [Finset.card_union_of_disjoint hFG]
    _ = 6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
        mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
      rw [hAcard, hBcard, hCcard, hEcard, hFcard, hGcard]
      by_cases hA' : D.Adj z.1.1 z.2.1 <;>
        by_cases hB' : D.Adj e.1.1 e.1.2 <;>
          by_cases hC' : D.Adj z.1.1 e.1.1 <;>
            by_cases hE' : D.Adj z.1.1 e.2.1 <;>
              by_cases hF' : D.Adj z.2.1 e.1.2 <;>
                by_cases hG' : D.Adj z.2.1 e.2.2 <;>
                  simp [hA', hB', hC', hE', hF', hG',
                    mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount,
                    mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount]

/-- Under the six-cell guard, the graph-class main term of the non-diagonal `P₁P₅` carrier has
the explicit factorial form whose exponent `6 - (support count) - (source double-link count)` is
the number of carrier edges; this is the denominator used in the numerical estimate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_mainTerm_eq_of_sixCellsDistinct
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
      z.1.1 z.2.1 e) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        (fun _ : Fin n => d) =
      (∏ v : Fin n,
        (Nat.descFactorial
          (d - 2 * D.degree v)
          ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).degree v) : ℝ)) /
        ((2 : ℝ) ^
            (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
              mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) *
          (Nat.descFactorial
            ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
            (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
              mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) : ℝ)) := by
  have hlink (a b : Fin n) :
      Disjoint D
        (if D.Adj a b then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge a b) := by
    by_cases h : D.Adj a b
    · simp [h]
    · rw [ite_eq_right h]
      exact (SimpleGraph.disjoint_edge D).2 h
  have hdisjoint :
      Disjoint D
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e) := by
    dsimp [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier]
    exact disjoint_sup_right.mpr ⟨
      hlink z.1.1 z.2.1,
      disjoint_sup_right.mpr ⟨
        hlink e.1.1 e.1.2,
        disjoint_sup_right.mpr ⟨
          hlink z.1.1 e.1.1,
          disjoint_sup_right.mpr ⟨
            hlink z.1.1 e.2.1,
            disjoint_sup_right.mpr ⟨
              hlink z.2.1 e.1.2,
              hlink z.2.1 e.2.2⟩⟩⟩⟩⟩
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq D
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)
      hdisjoint,
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_eq_six_sub_support_and_sourceDoubleLinkCount
      D z e hcells]

/-- The non-diagonal `P₄P₈` residual carrier: the graph with the six edges `z₁z₂`, `b₁b₂`,
`z₁a₁`, `z₁b₁`, `z₂a₂`, `z₂b₂`, each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2) ⊔
  ((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.1.1) ⊔
  ((if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.2.1) ⊔
  ((if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.2.1 e.1.2) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2)))))

/-- A graph `S` contains the non-diagonal `P₄P₈` carrier exactly when the six `D`/`S` support
tests of this case hold. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
      (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) := by
  rcases hneq with ⟨hab, hac, hza, hzc, hwb, hwd, _, _⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.2.1 e.2.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.1.1 hza
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.2.1 hzc
  have h5 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.1.2 hwb
  have h6 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.2.2 hwd
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hleft (hright (hright (hright h)))
    have h5' := hleft (hright (hright (hright (hright h))))
    have h6' := hright (hright (hright (hright (hright h))))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4', h5.mp h5', h6.mp h6'⟩
  · rintro ⟨h1', h2', h3', h4', h5', h6'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · apply hsup
          · exact h4.mpr h4'
          · apply hsup
            · exact h5.mpr h5'
            · exact h6.mpr h6'

/-- The non-diagonal P4P8 profile is the optional-edge carrier indicator with its four local
double-link multiplicities. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hab, hac, hza, hzc, hwb, hwd, hacross, hbdcross⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 :=
    ⟨hab, hac, hza, hzc, hwb, hwd, hacross, hbdcross⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprof1support (h :
    mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 ≠ 0) :
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
        (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hacross).mp h
  have hprof2support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0) :
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hbdcross).mp h
  have hpow := mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue1 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hacross
        ⟨hsupport.2.2.1, hsupport.2.2.2.1⟩
    have hvalue2 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hbdcross
        ⟨hsupport.2.2.2.2.1, hsupport.2.2.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hvalue1, hvalue2]
    calc
      w * ((if D.Adj z.1.1 e.1.1 then 2 else 1) *
          (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
          ((if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) =
          w * (((if D.Adj z.1.1 e.1.1 then 2 else 1) *
            (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
            (if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) := by ring
      _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero1 :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 0
      · simp [hzero1]
      · by_cases hzero2 :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 0
        · simp [hzero2]
        · exfalso
          apply hC
          apply hcarrier.mpr
          rcases hbranch with ⟨hsource, hendpoint⟩
          have hs1 := hprof1support hzero1
          have hs2 := hprof2support hzero2
          exact ⟨hsource, hendpoint, hs1.1, hs1.2, hs2.1, hs2.2⟩
    · simp [hbranch]

/-- Summing the non-diagonal P4P8 profile over clean residual graphs gives the prescribed-carrier
cardinality, with the four local double-link factors retained. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_profile_indicator
          D S.1 z e w hneq
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) := by
      rfl

/-- The non-diagonal `P₄P₈` carrier has at most the six displayed residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_edgeFinset_card_le_six
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e).edgeFinset.card ≤ 6 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.2.1 e.2.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  let F : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let G : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hF : F.card ≤ 1 := by
    dsimp [F]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hG : G.card ≤ 1 := by
    dsimp [G]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hFG : (F ∪ G).card ≤ F.card + G.card := Finset.card_union_le _ _
  have hEFG : (E ∪ (F ∪ G)).card ≤ E.card + (F.card + G.card) := by
    calc
      (E ∪ (F ∪ G)).card ≤ E.card + (F ∪ G).card := Finset.card_union_le _ _
      _ ≤ E.card + (F.card + G.card) := Nat.add_le_add_left hFG _
  have hCEFG : (C ∪ (E ∪ (F ∪ G))).card ≤
      C.card + (E.card + (F.card + G.card)) := by
    calc
      (C ∪ (E ∪ (F ∪ G))).card ≤ C.card + (E ∪ (F ∪ G)).card :=
        Finset.card_union_le _ _
      _ ≤ C.card + (E.card + (F.card + G.card)) :=
        Nat.add_le_add_left hEFG _
  have hBCEFG : (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
      B.card + (C.card + (E.card + (F.card + G.card))) := by
    calc
      (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
          B.card + (C ∪ (E ∪ (F ∪ G))).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + (E.card + (F.card + G.card))) :=
        Nat.add_le_add_left hCEFG _
  change (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤ 6
  calc
    (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤
        A.card + (B ∪ (C ∪ (E ∪ (F ∪ G)))).card := Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + (E.card + (F.card + G.card)))) :=
      Nat.add_le_add_left hBCEFG _
    _ ≤ 6 := by omega

/-- The first-diagonal `P₁P₅` residual carrier: the four edges `z₁z₂`, `a₁a₂`, `z₂a₂`, `z₂b₂`,
each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2) ⊔
  ((if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.2.1 e.1.2) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2)))

/-- The double-link exponent of the first-diagonal `P₁P₅` cell: `1` for the diagonal, plus one
for each of `z₂a₂`, `z₂b₂` that lies in `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  1 + (if D.Adj z.2.1 e.1.2 then 1 else 0) +
    (if D.Adj z.2.1 e.2.2 then 1 else 0)

/-- Containment in the first-diagonal carrier is exactly the four remaining D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
      (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) := by
  rcases hneq with ⟨hab, hac, hcd, hwb, hwd⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.1.1 e.1.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.1.2 hwb
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.2.2 hwd
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hright (hright (hright h))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4'⟩
  · rintro ⟨h1', h2', h3', h4'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · exact h4.mpr h4'

lemma mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount_pow
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    2 * (if D.Adj z.2.1 e.1.2 then 2 else 1) *
        (if D.Adj z.2.1 e.2.2 then 2 else 1) =
      2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e := by
  by_cases h1 : D.Adj z.2.1 e.1.2 <;>
    by_cases h2 : D.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount, h1, h2]

/-- The first-diagonal P1P5 profile is the four-edge carrier indicator. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1) :
    (if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hsource, hend, hcross, hza, hzb⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 :=
    ⟨hsource, hend, hcross, hza, hzb⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprofile1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hD]
  have hprof2support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0) :
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hcross).mp h
  have hpow := mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue2 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hcross
        ⟨hsupport.2.2.1, hsupport.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hprofile1, hvalue2]
    calc
      w * 2 * ((if D.Adj z.2.1 e.1.2 then 2 else 1) *
          (if D.Adj z.2.1 e.2.2 then 2 else 1)) =
          w * (2 * (if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) := by ring
      _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 0
      · simp [hzero]
      · exfalso
        apply hC
        apply hcarrier.mpr
        rcases hbranch with ⟨hsource', hend'⟩
        have hs := hprof2support hzero
        exact ⟨hsource', hend', hs.1, hs.2⟩
    · simp [hbranch]

/-- Summing the first-diagonal P1P5 profile over clean residual graphs gives its prescribed
four-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^
              mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e)) := by
      rfl

/-- The first-diagonal P1P5 carrier has at most four optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_edgeFinset_card_le_four
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e).edgeFinset.card ≤ 4 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.1.1 e.1.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.1.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hCE : (C ∪ E).card ≤ C.card + E.card := Finset.card_union_le _ _
  have hBCE : (B ∪ (C ∪ E)).card ≤ B.card + (C.card + E.card) := by
    calc
      (B ∪ (C ∪ E)).card ≤ B.card + (C ∪ E).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + E.card) := Nat.add_le_add_left hCE _
  change (A ∪ (B ∪ (C ∪ E))).card ≤ 4
  calc
    (A ∪ (B ∪ (C ∪ E))).card ≤ A.card + (B ∪ (C ∪ E)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + E.card)) := Nat.add_le_add_left hBCE _
    _ ≤ 4 := by omega

/-- The second-diagonal `P₁P₅` residual carrier: the four edges `z₁z₂`, `a₁a₂`, `z₁a₁`, `z₁b₁`,
each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2) ⊔
  ((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.1.1) ⊔
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1)))

/-- The double-link exponent of the second-diagonal `P₁P₅` cell: `1` for the diagonal, plus one
for each of `z₁a₁`, `z₁b₁` that lies in `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  1 + (if D.Adj z.1.1 e.1.1 then 1 else 0) +
    (if D.Adj z.1.1 e.2.1 then 1 else 0)

/-- Containment in the second-diagonal carrier is exactly the four remaining D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) := by
  rcases hneq with ⟨hab, hac, hcross, hza, hzc⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.1.1 e.1.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.1.1 hza
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.2.1 hzc
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hright (hright (hright h))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4'⟩
  · rintro ⟨h1', h2', h3', h4'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · exact h4.mpr h4'

lemma mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount_pow
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    2 * (if D.Adj z.1.1 e.1.1 then 2 else 1) *
        (if D.Adj z.1.1 e.2.1 then 2 else 1) =
      2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e := by
  by_cases h1 : D.Adj z.1.1 e.1.1 <;>
    by_cases h2 : D.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount, h1, h2]

/-- The second-diagonal P1P5 profile is the four-edge carrier indicator. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD : D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hsource, hend, hcross, hza, hzc⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 :=
    ⟨hsource, hend, hcross, hza, hzc⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprof1support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 ≠ 0) :
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
        (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hcross).mp h
  have hprofile2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hD]
  have hpow := mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue1 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hcross
        ⟨hsupport.2.2.1, hsupport.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hvalue1, hprofile2]
    calc
      w * ((if D.Adj z.1.1 e.1.1 then 2 else 1) *
          (if D.Adj z.1.1 e.2.1 then 2 else 1)) * 2 =
          w * (2 * (if D.Adj z.1.1 e.1.1 then 2 else 1) *
            (if D.Adj z.1.1 e.2.1 then 2 else 1)) := by ring
      _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 0
      · simp [hzero]
      · exfalso
        apply hC
        apply hcarrier.mpr
        rcases hbranch with ⟨hsource', hend'⟩
        have hs := hprof1support hzero
        exact ⟨hsource', hend', hs.1, hs.2⟩
    · simp [hbranch]

/-- Summing the second-diagonal P1P5 profile over clean residual graphs gives its prescribed
four-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD : D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^
              mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e)) := by
      rfl

/-- The second-diagonal P1P5 carrier has at most four optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_edgeFinset_card_le_four
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e).edgeFinset.card ≤ 4 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.1.1 e.1.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.1.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hCE : (C ∪ E).card ≤ C.card + E.card := Finset.card_union_le _ _
  have hBCE : (B ∪ (C ∪ E)).card ≤ B.card + (C.card + E.card) := by
    calc
      (B ∪ (C ∪ E)).card ≤ B.card + (C ∪ E).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + E.card) := Nat.add_le_add_left hCE _
  change (A ∪ (B ∪ (C ∪ E))).card ≤ 4
  calc
    (A ∪ (B ∪ (C ∪ E))).card ≤ A.card + (B ∪ (C ∪ E)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + E.card)) := Nat.add_le_add_left hBCE _
    _ ≤ 4 := by omega

/-- The first-diagonal `P₄P₈` residual carrier: the four edges `z₁z₂`, `b₁b₂`, `z₂a₂`, `z₂b₂`,
each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2) ⊔
  ((if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.2.1 e.1.2) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2)))

/-- The double-link exponent of the first-diagonal `P₄P₈` cell: `1` for the diagonal, plus one
for each of `z₂a₂`, `z₂b₂` that lies in `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  1 + (if D.Adj z.2.1 e.1.2 then 1 else 0) +
    (if D.Adj z.2.1 e.2.2 then 1 else 0)

/-- Containment in the first-diagonal carrier is exactly the four remaining D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
      (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) := by
  rcases hneq with ⟨hab, hac, hcd, hwb, hwd⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.2.1 e.2.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.1.2 hwb
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.2.1 e.2.2 hwd
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hright (hright (hright h))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4'⟩
  · rintro ⟨h1', h2', h3', h4'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · exact h4.mpr h4'

lemma mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount_pow
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    2 * (if D.Adj z.2.1 e.1.2 then 2 else 1) *
        (if D.Adj z.2.1 e.2.2 then 2 else 1) =
      2 ^ mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e := by
  by_cases h1 : D.Adj z.2.1 e.1.2 <;>
    by_cases h2 : D.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount, h1, h2]

/-- The first-diagonal P4P8 profile is the four-edge carrier indicator. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1) :
    (if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hsource, hend, hcross, hza, hzb⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 :=
    ⟨hsource, hend, hcross, hza, hzb⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprofile1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hD]
  have hprof2support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 ≠ 0) :
      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hcross).mp h
  have hpow := mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue2 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hcross
        ⟨hsupport.2.2.1, hsupport.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hprofile1, hvalue2]
    calc
      w * 2 * ((if D.Adj z.2.1 e.1.2 then 2 else 1) *
          (if D.Adj z.2.1 e.2.2 then 2 else 1)) =
          w * (2 * (if D.Adj z.2.1 e.1.2 then 2 else 1) *
            (if D.Adj z.2.1 e.2.2 then 2 else 1)) := by ring
      _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 0
      · simp [hzero]
      · exfalso
        apply hC
        apply hcarrier.mpr
        rcases hbranch with ⟨hsource', hend'⟩
        have hs := hprof2support hzero
        exact ⟨hsource', hend', hs.1, hs.2⟩
    · simp [hbranch]

/-- Summing the first-diagonal P4P8 profile over clean residual graphs gives its prescribed
four-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.2 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^
              mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e)) := by
      rfl

/-- The first-diagonal P4P8 carrier has at most four optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_edgeFinset_card_le_four
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e).edgeFinset.card ≤ 4 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.2.1 e.2.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hCE : (C ∪ E).card ≤ C.card + E.card := Finset.card_union_le _ _
  have hBCE : (B ∪ (C ∪ E)).card ≤ B.card + (C.card + E.card) := by
    calc
      (B ∪ (C ∪ E)).card ≤ B.card + (C ∪ E).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + E.card) := Nat.add_le_add_left hCE _
  change (A ∪ (B ∪ (C ∪ E))).card ≤ 4
  calc
    (A ∪ (B ∪ (C ∪ E))).card ≤ A.card + (B ∪ (C ∪ E)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + E.card)) := Nat.add_le_add_left hBCE _
    _ ≤ 4 := by omega

/-- The second-diagonal `P₄P₈` residual carrier: the four edges `z₁z₂`, `b₁b₂`, `z₁a₁`, `z₁b₁`,
each omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  ((if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2) ⊔
  ((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.1.1) ⊔
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1)))

/-- The double-link exponent of the second-diagonal `P₄P₈` cell: `1` for the diagonal, plus one
for each of `z₁a₁`, `z₁b₁` that lies in `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  1 + (if D.Adj z.1.1 e.1.1 then 1 else 0) +
    (if D.Adj z.1.1 e.2.1 then 1 else 0)

/-- Containment in the second-diagonal carrier is exactly the four remaining D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) := by
  rcases hneq with ⟨hab, hac, hcross, hza, hzc⟩
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have h1 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 z.2.1 hab
  have h2 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S e.2.1 e.2.2 hac
  have h3 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.1.1 hza
  have h4 := mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
    D S z.1.1 e.2.1 hzc
  constructor
  · intro h
    have h1' := hleft h
    have h2' := hleft (hright h)
    have h3' := hleft (hright (hright h))
    have h4' := hright (hright (hright h))
    exact ⟨h1.mp h1', h2.mp h2', h3.mp h3', h4.mp h4'⟩
  · rintro ⟨h1', h2', h3', h4'⟩
    apply hsup
    · exact h1.mpr h1'
    · apply hsup
      · exact h2.mpr h2'
      · apply hsup
        · exact h3.mpr h3'
        · exact h4.mpr h4'

lemma mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount_pow
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    2 * (if D.Adj z.1.1 e.1.1 then 2 else 1) *
        (if D.Adj z.1.1 e.2.1 then 2 else 1) =
      2 ^ mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e := by
  by_cases h1 : D.Adj z.1.1 e.1.1 <;>
    by_cases h2 : D.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount, h1, h2]

/-- The second-diagonal P4P8 profile is the four-edge carrier indicator. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD : D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        w * 2 ^ mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e
      else 0) := by
  rcases hneq with ⟨hsource, hend, hcross, hza, hzc⟩
  have hneq' :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 :=
    ⟨hsource, hend, hcross, hza, hzc⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) hneq'
  have hprof1support (h :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 ≠ 0) :
      (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
        (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) :=
    (mckayWormaldDSIncidenceTwoEndpointProfile_ne_zero_iff hcross).mp h
  have hprofile2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hD]
  have hpow := mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount_pow D z e
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2.1⟩
    have hvalue1 :=
      mckayWormaldDSIncidenceTwoEndpointProfile_value_of_support hcross
        ⟨hsupport.2.2.1, hsupport.2.2.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hvalue1, hprofile2]
    calc
      w * ((if D.Adj z.1.1 e.1.1 then 2 else 1) *
          (if D.Adj z.1.1 e.2.1 then 2 else 1)) * 2 =
          w * (2 * (if D.Adj z.1.1 e.1.1 then 2 else 1) *
            (if D.Adj z.1.1 e.2.1 then 2 else 1)) := by ring
      _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e := by
        rw [hpow]
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
    · rw [ite_eq_left hbranch]
      by_cases hzero :
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 0
      · simp [hzero]
      · exfalso
        apply hC
        apply hcarrier.mpr
        rcases hbranch with ⟨hsource', hend'⟩
        have hs := hprof1support hzero
        exact ⟨hsource', hend', hs.1, hs.2⟩
    · simp [hbranch]

/-- Summing the second-diagonal P4P8 profile over clean residual graphs gives its prescribed
four-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hneq :
      z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1.1 ≠ e.2.1 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD : D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^
              mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e *
          Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * 2 ^
          mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e)) := by
      rfl

/-- The second-diagonal P4P8 carrier has at most four optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_edgeFinset_card_le_four
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e).edgeFinset.card ≤ 4 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.2.1 e.2.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hCE : (C ∪ E).card ≤ C.card + E.card := Finset.card_union_le _ _
  have hBCE : (B ∪ (C ∪ E)).card ≤ B.card + (C.card + E.card) := by
    calc
      (B ∪ (C ∪ E)).card ≤ B.card + (C ∪ E).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + E.card) := Nat.add_le_add_left hCE _
  change (A ∪ (B ∪ (C ∪ E))).card ≤ 4
  calc
    (A ∪ (B ∪ (C ∪ E))).card ≤ A.card + (B ∪ (C ∪ E)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + E.card)) := Nat.add_le_add_left hBCE _
    _ ≤ 4 := by omega

/-- The both-diagonal `P₁P₅` residual carrier: the two edges `z₁z₂` and `a₁a₂`, each omitted
when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2)

/-- Containment in the doubly diagonal carrier is exactly its two D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq : z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) := by
  rcases hneq with ⟨hab, hac⟩
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have h1 :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
      D S z.1.1 z.2.1 hab
  have h2 :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
      D S e.1.1 e.1.2 hac
  constructor
  · intro h
    exact ⟨h1.mp (hleft h), h2.mp (hright h)⟩
  · rintro ⟨h1', h2'⟩
    apply hsup
    · exact h1.mpr h1'
    · exact h2.mpr h2'

/-- Both diagonal local profiles contribute two, leaving a factor of four. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hneq : z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2)
    (hD : D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        4 * w
      else 0) := by
  rcases heq with ⟨heq1, heq2⟩
  rcases hneq with ⟨hsource, hend⟩
  rcases hD with ⟨hD1, hD2⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) ⟨hsource, hend⟩
  have hprofile1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq1, hD1]
  have hprofile2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq2, hD2]
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hprofile1, hprofile2]
    ring
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
    · exfalso
      apply hC
      apply hcarrier.mpr
      exact hbranch
    · simp [hbranch]

/-- The doubly diagonal P1P5 sum folds to its two-edge prescribed-carrier fibre. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hneq : z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2)
    (hD : D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = 4 * w * Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e)) := by
      rfl

/-- The doubly diagonal P1P5 carrier has at most two optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_edgeFinset_card_le_two
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e).edgeFinset.card ≤ 2 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.1.1 e.1.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.1.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  change (A ∪ B).card ≤ 2
  calc
    (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The both-diagonal `P₄P₈` residual carrier: the two edges `z₁z₂` and `b₁b₂`, each omitted
when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 z.2.1) ⊔
  (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2)

/-- Containment in the doubly diagonal carrier is exactly its two D/S support tests. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_contains_iff
    {n d : ℕ} {D S : SimpleGraph (Fin n)}
    {z : mckayWormaldDSwitchingReverseInitialChoice n d}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hneq : z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v) ↔
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) := by
  rcases hneq with ⟨hab, hac⟩
  have hleft {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, A.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inl huv
  have hright {A B : SimpleGraph (Fin n)}
      (h : ∀ u v, (A ⊔ B).Adj u v → S.Adj u v) :
      ∀ u v, B.Adj u v → S.Adj u v := by
    intro u v huv
    apply h u v
    rw [SimpleGraph.sup_adj]
    exact Or.inr huv
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have h1 :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
      D S z.1.1 z.2.1 hab
  have h2 :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_optionalEdge_contains_iff
      D S e.2.1 e.2.2 hac
  constructor
  · intro h
    exact ⟨h1.mp (hleft h), h2.mp (hright h)⟩
  · rintro ⟨h1', h2'⟩
    apply hsup
    · exact h1.mpr h1'
    · exact h2.mpr h2'

/-- Both diagonal local profiles contribute two, leaving a factor of four. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_profile_indicator
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hneq : z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v then
        4 * w
      else 0) := by
  rcases heq with ⟨heq1, heq2⟩
  rcases hneq with ⟨hsource, hend⟩
  rcases hD with ⟨hD1, hD2⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_contains_iff
      (D := D) (S := S) (z := z) (e := e) ⟨hsource, hend⟩
  have hprofile1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq1, hD1]
  have hprofile2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq2, hD2]
  by_cases hC : ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e).Adj u v →
        S.Adj u v
  · have hsupport := hcarrier.mp hC
    have hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
      exact ⟨hsupport.1, hsupport.2⟩
    rw [ite_eq_left hC, ite_eq_left hbranch, hprofile1, hprofile2]
    ring
  · rw [ite_eq_right hC]
    by_cases hbranch :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
    · exfalso
      apply hC
      apply hcarrier.mpr
      exact hbranch
    · simp [hbranch]

/-- The doubly diagonal P4P8 sum folds to its two-edge prescribed-carrier fibre. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hneq : z.1.1 ≠ z.2.1 ∧ e.2.1 ≠ e.2.2)
    (hD : D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop := fun S =>
    ∀ u v,
      (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_profile_indicator
          D S.1 z e w heq hneq hD
    _ = 4 * w * Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e)) := by
      rfl

/-- The doubly diagonal P4P8 carrier has at most two optional residual edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_edgeFinset_card_le_two
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e).edgeFinset.card ≤ 2 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 z.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 z.2.1).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 z.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  change (A ∪ B).card ≤ 2
  calc
    (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The fixed-cell P1P5 profile sum partitions into the four endpoint cells. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_eq_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hsource : z.1.1 ≠ z.2.1)
    (hend : e.1.1 ≠ e.1.2)
    (hcross :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      if e.2.1 = e.1.1 then
        if e.2.2 = e.1.2 then
          if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
            4 * w *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e))
          else 0
        else
          if D.Adj z.1.1 e.1.1 then
            w * 2 ^
                mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e))
          else 0
      else
        if e.2.2 = e.1.2 then
          if D.Adj z.2.1 e.1.2 then
            w * 2 ^
                mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e))
          else 0
        else
          w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) := by
  rcases hcross with ⟨hza, hzc, hwb, hwd⟩
  have hsum_zero_of_first_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  have hsum_zero_of_second_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  by_cases hdiag1 : e.2.1 = e.1.1
  · by_cases hdiag2 : e.2.2 = e.1.2
    · by_cases hD1 : D.Adj z.1.1 e.1.1
      · by_cases hD2 : D.Adj z.2.1 e.1.2
        · simpa [hdiag1, hdiag2, hD1, hD2] using
            (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier_sum_eq_prescribedGraph_card
              D z e w ⟨hdiag1, hdiag2⟩ ⟨hsource, hend⟩ ⟨hD1, hD2⟩)
        · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0 := by
            intro S
            simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD2]
          simpa [hdiag1, hdiag2, hD1, hD2] using hsum_zero_of_second_profile hzero
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD1]
        simpa [hdiag1, hdiag2, hD1] using hsum_zero_of_first_profile hzero
    · by_cases hD1 : D.Adj z.1.1 e.1.1
      · simpa [hdiag1, hdiag2, hD1] using
          (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier_sum_eq_prescribedGraph_card
            D z e w hdiag1
              ⟨hsource, hend, Ne.symm hdiag2, hwb, hwd⟩ hD1)
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD1]
        simpa [hdiag1, hdiag2, hD1] using hsum_zero_of_first_profile hzero
  · by_cases hdiag2 : e.2.2 = e.1.2
    · by_cases hD2 : D.Adj z.2.1 e.1.2
      · simpa [hdiag1, hdiag2, hD2] using
          (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier_sum_eq_prescribedGraph_card
            D z e w hdiag2
              ⟨hsource, hend, Ne.symm hdiag1, hza, hzc⟩ hD2)
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD2]
        simpa [hdiag1, hdiag2, hD2] using hsum_zero_of_second_profile hzero
    · simpa [hdiag1, hdiag2] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
          D z e w
          ⟨hsource, hend, hza, hzc, hwb, hwd, Ne.symm hdiag1, Ne.symm hdiag2⟩)

/-- The fixed-cell P4P8 profile sum partitions into the four endpoint cells. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sum_eq_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hsource : z.1.1 ≠ z.2.1)
    (hend : e.2.1 ≠ e.2.2)
    (hcross :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      if e.2.1 = e.1.1 then
        if e.2.2 = e.1.2 then
          if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
            4 * w *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e))
          else 0
        else
          if D.Adj z.1.1 e.1.1 then
            w * 2 ^
                mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e))
          else 0
      else
        if e.2.2 = e.1.2 then
          if D.Adj z.2.1 e.1.2 then
            w * 2 ^
                mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e))
          else 0
        else
          w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) := by
  rcases hcross with ⟨hza, hzc, hwb, hwd⟩
  have hsum_zero_of_first_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  have hsum_zero_of_second_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  by_cases hdiag1 : e.2.1 = e.1.1
  · by_cases hdiag2 : e.2.2 = e.1.2
    · by_cases hD1 : D.Adj z.1.1 e.1.1
      · by_cases hD2 : D.Adj z.2.1 e.1.2
        · simpa [hdiag1, hdiag2, hD1, hD2] using
            (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier_sum_eq_prescribedGraph_card
              D z e w ⟨hdiag1, hdiag2⟩ ⟨hsource, hend⟩ ⟨hD1, hD2⟩)
        · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0 := by
            intro S
            simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD2]
          simpa [hdiag1, hdiag2, hD1, hD2] using hsum_zero_of_second_profile hzero
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD1]
        simpa [hdiag1, hdiag2, hD1] using hsum_zero_of_first_profile hzero
    · by_cases hD1 : D.Adj z.1.1 e.1.1
      · simpa [hdiag1, hdiag2, hD1] using
          (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier_sum_eq_prescribedGraph_card
            D z e w hdiag1
              ⟨hsource, hend, Ne.symm hdiag2, hwb, hwd⟩ hD1)
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag1, hD1]
        simpa [hdiag1, hdiag2, hD1] using hsum_zero_of_first_profile hzero
  · by_cases hdiag2 : e.2.2 = e.1.2
    · by_cases hD2 : D.Adj z.2.1 e.1.2
      · simpa [hdiag1, hdiag2, hD2] using
          (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier_sum_eq_prescribedGraph_card
            D z e w hdiag2
              ⟨hsource, hend, Ne.symm hdiag1, hza, hzc⟩ hD2)
      · have hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0 := by
          intro S
          simp [mckayWormaldDSIncidenceTwoEndpointProfile, hdiag2, hD2]
        simpa [hdiag1, hdiag2, hD2] using hsum_zero_of_second_profile hzero
    · simpa [hdiag1, hdiag2] using
        (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
          D z e w
          ⟨hsource, hend, hza, hzc, hwb, hwd, Ne.symm hdiag1, Ne.symm hdiag2⟩)

/-- The unconditional P1P5 fixed-cell identity makes the collision-zero cases explicit before
applying the four nonzero endpoint cells. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_eq_unconditional_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      if z.1.1 = z.2.1 then 0 else
        if e.1.1 = e.1.2 then 0 else
          if z.1.1 = e.1.1 then 0 else
            if z.1.1 = e.2.1 then 0 else
              if z.2.1 = e.1.2 then 0 else
                if z.2.1 = e.2.2 then 0 else
                  if e.2.1 = e.1.1 then
                    if e.2.2 = e.1.2 then
                      if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
                        4 * w *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier D z e))
                      else 0
                    else
                      if D.Adj z.1.1 e.1.1 then
                        w * 2 ^
                            mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount D z e *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier D z e))
                      else 0
                  else
                    if e.2.2 = e.1.2 then
                      if D.Adj z.2.1 e.1.2 then
                        w * 2 ^
                            mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount D z e *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier D z e))
                      else 0
                    else
                      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                        Fintype.card
                          (mckayWormaldCleanResidualGraphWithPrescribedGraph
                            (d := d) D
                            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) := by
  have hsum_zero_of_support_false
      (hfalse : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        ¬ mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
    · exact (hfalse S hs).elim
    · simp [hs]
  have hsum_zero_of_first_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  have hsum_zero_of_second_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  by_cases hsource : z.1.1 = z.2.1
  · have hsum := hsum_zero_of_support_false (fun S =>
      mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported_false_of_source_collision
        D S.1 z e hsource)
    simpa [hsource] using hsum
  · by_cases hend : e.1.1 = e.1.2
    · have hsum := hsum_zero_of_support_false (fun S =>
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported_false_of_first_endpoint_collision
          D S.1 z e hend)
      simpa [hsource, hend] using hsum
    · by_cases hza : z.1.1 = e.1.1
      · have hsum := hsum_zero_of_first_profile (fun S =>
          mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
            (Or.inl hza))
        simpa [hsource, hend, hza] using hsum
      · by_cases hzc : z.1.1 = e.2.1
        · have hsum := hsum_zero_of_first_profile (fun S =>
            mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
              (Or.inr hzc))
          simpa [hsource, hend, hza, hzc] using hsum
        · by_cases hwb : z.2.1 = e.1.2
          · have hsum := hsum_zero_of_second_profile (fun S =>
              mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
                (Or.inl hwb))
            simpa [hsource, hend, hza, hzc, hwb] using hsum
          · by_cases hwd : z.2.1 = e.2.2
            · have hsum := hsum_zero_of_second_profile (fun S =>
                mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
                  (Or.inr hwd))
              simpa [hsource, hend, hza, hzc, hwb, hwd] using hsum
            · simpa [hsource, hend, hza, hzc, hwb, hwd] using
                (mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_eq_cell_partition
                  D z e w hsource hend ⟨hza, hzc, hwb, hwd⟩)

/-- The unconditional P4P8 fixed-cell identity is the symmetric collision-complete form. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sum_eq_unconditional_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
        w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      if z.1.1 = z.2.1 then 0 else
        if e.2.1 = e.2.2 then 0 else
          if z.1.1 = e.1.1 then 0 else
            if z.1.1 = e.2.1 then 0 else
              if z.2.1 = e.1.2 then 0 else
                if z.2.1 = e.2.2 then 0 else
                  if e.2.1 = e.1.1 then
                    if e.2.2 = e.1.2 then
                      if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
                        4 * w *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier D z e))
                      else 0
                    else
                      if D.Adj z.1.1 e.1.1 then
                        w * 2 ^
                            mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount D z e *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier D z e))
                      else 0
                  else
                    if e.2.2 = e.1.2 then
                      if D.Adj z.2.1 e.1.2 then
                        w * 2 ^
                            mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount D z e *
                          Fintype.card
                            (mckayWormaldCleanResidualGraphWithPrescribedGraph
                              (d := d) D
                              (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier D z e))
                      else 0
                    else
                      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                        Fintype.card
                          (mckayWormaldCleanResidualGraphWithPrescribedGraph
                            (d := d) D
                            (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier D z e)) := by
  have hsum_zero_of_support_false
      (hfalse : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        ¬ mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e
    · exact (hfalse S hs).elim
    · simp [hs]
  have hsum_zero_of_first_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  have hsum_zero_of_second_profile
      (hzero : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2 = 0) :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
          w * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs :
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e
    · simp [hs, hzero S]
    · simp [hs]
  by_cases hsource : z.1.1 = z.2.1
  · have hsum := hsum_zero_of_support_false (fun S =>
      mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported_false_of_source_collision
        D S.1 z e hsource)
    simpa [hsource] using hsum
  · by_cases hend : e.2.1 = e.2.2
    · have hsum := hsum_zero_of_support_false (fun S =>
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported_false_of_second_endpoint_collision
          D S.1 z e hend)
      simpa [hsource, hend] using hsum
    · by_cases hza : z.1.1 = e.1.1
      · have hsum := hsum_zero_of_first_profile (fun S =>
          mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
            (Or.inl hza))
        simpa [hsource, hend, hza] using hsum
      · by_cases hzc : z.1.1 = e.2.1
        · have hsum := hsum_zero_of_first_profile (fun S =>
            mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
              (Or.inr hzc))
          simpa [hsource, hend, hza, hzc] using hsum
        · by_cases hwb : z.2.1 = e.1.2
          · have hsum := hsum_zero_of_second_profile (fun S =>
              mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
                (Or.inl hwb))
            simpa [hsource, hend, hza, hzc, hwb] using hsum
          · by_cases hwd : z.2.1 = e.2.2
            · have hsum := hsum_zero_of_second_profile (fun S =>
                mckayWormaldDSIncidenceTwoEndpointProfile_eq_zero_of_center_eq_endpoint
                  (Or.inr hwd))
              simpa [hsource, hend, hza, hzc, hwb, hwd] using hsum
            · simpa [hsource, hend, hza, hzc, hwb, hwd] using
                (mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sum_eq_cell_partition
                  D z e w hsource hend ⟨hza, hzc, hwb, hwd⟩)

/-- The fixed-`D` `P₁P₅` aggregate, by the sum reindexing of the paper: the sum over residual
graphs moves inside the `(z, e)` sums and the unconditional fixed-cell identity is applied
pointwise. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_profile_aggregate_sum_eq_unconditional_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S.1 z e then
            w e * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          (if z.1.1 = z.2.1 then 0 else
            if e.1.1 = e.1.2 then 0 else
              if z.1.1 = e.1.1 then 0 else
                if z.1.1 = e.2.1 then 0 else
                  if z.2.1 = e.1.2 then 0 else
                    if z.2.1 = e.2.2 then 0 else
                      if e.2.1 = e.1.1 then
                        if e.2.2 = e.1.2 then
                          if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
                            4 * w e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P1P5BothDiagonalResidualCarrier
                                    D z e))
                          else 0
                        else
                          if D.Adj z.1.1 e.1.1 then
                            w e * 2 ^
                                mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalDoubleLinkCount
                                  D z e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P1P5FirstDiagonalResidualCarrier
                                    D z e))
                          else 0
                      else
                        if e.2.2 = e.1.2 then
                          if D.Adj z.2.1 e.1.2 then
                            w e * 2 ^
                                mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalDoubleLinkCount
                                  D z e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P1P5SecondDiagonalResidualCarrier
                                    D z e))
                          else 0
                        else
                          w e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                            Fintype.card
                              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                (d := d) D
                                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                                  D z e)))
    := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  exact
    mckayWormaldDSwitchingReverseY2Y3P1P5_profile_sum_eq_unconditional_cell_partition
      D z e (w e)

/-- The fixed-`D` `P₄P₈` aggregate, by the same sum reindexing, with the second endpoint pair as
the loop guard and the corresponding four carrier cells. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_profile_aggregate_sum_eq_unconditional_cell_partition
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S.1 z e then
            w e * mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          (if z.1.1 = z.2.1 then 0 else
            if e.2.1 = e.2.2 then 0 else
              if z.1.1 = e.1.1 then 0 else
                if z.1.1 = e.2.1 then 0 else
                  if z.2.1 = e.1.2 then 0 else
                    if z.2.1 = e.2.2 then 0 else
                      if e.2.1 = e.1.1 then
                        if e.2.2 = e.1.2 then
                          if D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 then
                            4 * w e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P4P8BothDiagonalResidualCarrier
                                    D z e))
                          else 0
                        else
                          if D.Adj z.1.1 e.1.1 then
                            w e * 2 ^
                                mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalDoubleLinkCount
                                  D z e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P4P8FirstDiagonalResidualCarrier
                                    D z e))
                          else 0
                      else
                        if e.2.2 = e.1.2 then
                          if D.Adj z.2.1 e.1.2 then
                            w e * 2 ^
                                mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalDoubleLinkCount
                                  D z e *
                              Fintype.card
                                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                  (d := d) D
                                  (mckayWormaldDSwitchingReverseY2Y3P4P8SecondDiagonalResidualCarrier
                                    D z e))
                          else 0
                        else
                          w e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                            Fintype.card
                              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                                (d := d) D
                                (mckayWormaldDSwitchingReverseY2Y3P4P8NonDiagonalResidualCarrier
                                  D z e)))
    := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  exact
    mckayWormaldDSwitchingReverseY2Y3P4P8_profile_sum_eq_unconditional_cell_partition
      D z e (w e)

/-- The non-diagonal `P₁P₅` carrier is disjoint from the fixed double-link graph. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Disjoint D
      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e) := by
  have hlink (a b : Fin n) :
      Disjoint D
        (if D.Adj a b then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge a b) := by
    by_cases h : D.Adj a b
    · simp [h]
    · rw [ite_eq_right h]
      exact (SimpleGraph.disjoint_edge D).2 h
  dsimp [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier]
  exact disjoint_sup_right.mpr ⟨
    hlink z.1.1 z.2.1,
    disjoint_sup_right.mpr ⟨
      hlink e.1.1 e.1.2,
      disjoint_sup_right.mpr ⟨
        hlink z.1.1 e.1.1,
        disjoint_sup_right.mpr ⟨
          hlink z.1.1 e.2.1,
          disjoint_sup_right.mpr ⟨
            hlink z.2.1 e.1.2,
            hlink z.2.1 e.2.2⟩⟩⟩⟩⟩

/-- The six-edge non-diagonal `P₁P₅` carrier has controlled collision scale. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_collisionScale_le_eight_mul
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        (fun _ : Fin n => d) ≤
      8 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D)) := by
  have hscale :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
          6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    let G := mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e
    change mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
        6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 6 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z e
    let _ : DecidableRel (D ⊔ G).Adj := fun u v => Classical.propDecidable _
    have hdegree (v : Fin n) :
        (D ⊔ G).degree v ≤ D.degree v + G.degree v := by
      calc
        (D ⊔ G).degree v =
            ((D ⊔ G).neighborFinset v).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ = (D.neighborFinset v ∪ G.neighborFinset v).card := by
          rw [SimpleGraph.neighborFinset_sup]
        _ ≤ (D.neighborFinset v).card + (G.neighborFinset v).card :=
          Finset.card_union_le _ _
        _ = D.degree v + G.degree v := by
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree]
    have hGdegree (v : Fin n) : G.degree v ≤ 6 := by
      exact (G.degree_le_card_edgeFinset v).trans hG
    have hsupport :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) + 6 := by
      refine Finset.sup_le ?_
      intro v hv
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
      have hmax := mckayWormaldSupportDegree_le_maximum
        (mckayWormaldLoopedSimpleGraphSupport D) v
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hmax
      have hvdeg := hdegree v
      have hvGdeg := hGdegree v
      have hstep :
          (D ⊔ G).degree v + 2 ≤ D.degree v + 6 + 2 := by
        omega
      have hmax' :
          D.degree v + 6 + 2 ≤
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D) + 6 := by
        omega
      exact hstep.trans hmax'
    unfold mckayWormaldLoopUpperCollisionScale
    have hmul := Nat.mul_le_mul_left
      (mckayWormaldDegreeMaximum (fun _ : Fin n => d)) hsupport
    have hmul' :
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldLoopedSimpleGraphSupport D) +
            6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    have hbase := Nat.add_le_add_left hmul'
      (1 + mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2)
    simpa [Nat.add_assoc] using hbase
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hn : 0 < n := by
    by_contra hn
    have hnzero : n = 0 := by omega
    subst n
    simp [mckayWormaldDegreeMaximum] at hg
  let v0 : Fin n := ⟨0, hn⟩
  have hell' := mckayWormaldSupportDegree_le_maximum
    (mckayWormaldLoopedSimpleGraphSupport D) v0
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hell'
  have hell : 1 ≤ ell := by
    dsimp [ell]
    omega
  have hqgap : g + 1 ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hbase :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) =
        1 + g + q := by
    simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
    ring
  rw [hbase] at hscale
  have hscale' :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤ 1 + q + 7 * g := by
    omega
  have hresult :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤ 8 * q := by
    omega
  simpa [q, g, ell, Nat.mul_assoc] using hresult

/-- Global scale bounds imply the finite probability side conditions for the non-diagonal
`P₁P₅` carrier. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sideConditions_of_global_scales
    {n d M : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hH : 256 * mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M)
    (hq : 4096 *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
          (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M) :
    2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card) ≤ M ∧
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card ≤ M ∧
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (M : ℝ) ≤ 1 / 32 := by
  let G := mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  let gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d)
  have hG : G.edgeFinset.card ≤ 6 := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_le_six
        D z e
  have hgamma : gamma ≤ 8 * q := by
    have hscale :=
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_collisionScale_le_eight_mul
        D z e hg
    simpa [gamma, q, g, ell, G, Nat.mul_assoc] using hscale
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hH' : 256 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := hH
  have hq' : 4096 * q ≤ 2 * M := by
    simpa [q, g, ell] using hq
  have hSpos : 0 < 2 * M := by omega
  have hMpos : 0 < M := by omega
  have hprod : gamma * G.edgeFinset.card ≤ (8 * q) * 6 := by
    exact Nat.mul_le_mul hgamma hG
  have hmass : 2 *
      (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) + gamma +
        G.edgeFinset.card) ≤ M := by
    omega
  have hprod2 : 2 * gamma * G.edgeFinset.card ≤ 2 * ((8 * q) * 6) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hprod
  have hprodM : 2 * ((8 * q) * 6) ≤ M := by
    omega
  have hproduct : 2 * gamma * G.edgeFinset.card ≤ M := hprod2.trans hprodM
  have hnum : 32 * (gamma * G.edgeFinset.card) ≤ M := by
    nlinarith
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hnumreal : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ (M : ℝ) / 32 := by
    have hnum' : (32 : ℝ) * ((gamma * G.edgeFinset.card : ℕ) : ℝ) ≤
        (M : ℝ) := by
      exact_mod_cast hnum
    have hcast : ((gamma * G.edgeFinset.card : ℕ) : ℝ) =
        (gamma : ℝ) * (G.edgeFinset.card : ℝ) := by
      norm_num
    rw [hcast] at hnum'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, gamma] using hmass
  · simpa [G, gamma] using hproduct
  · apply (div_le_iff₀ hMreal).2
    nlinarith [hnumreal]

/-- The prescribed-graph probability estimate for the non-diagonal `P₁P₅` carrier `C`: under the
mass and smallness conditions, the fraction of clean residual graphs containing `C` equals the
graph-class main term times `1 + r` (or is `0`, when no clean residual graph contains `C`), with
`|r| ≤ 40 · (loop upper collision scale of D ⊔ C) · |E(C)| / M`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hmass :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2)
    (hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2)
    (hsmall :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) * (1 + r)
        else 0) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let G := mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e
  have hDG : Disjoint D G := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint D z e
  have hmass' :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hmass
  have hproduct' :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hproduct
  have hsmall' :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    simpa [G] using hsmall
  have hgamma_two :
      2 ≤ mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    omega
  by_cases hcleanG : 0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)
  · have hdelta :=
      mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) (fun _ : Fin n => d)
    have hendpoint :
        mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) +
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph G) +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) <
          (∑ _v : Fin n, d) / 2 := by
      rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
      omega
    have hsource :=
      mckayWormaldFixedD_sourceGraphClass_card_pos_of_prescribed_carrier
        (mckayWormaldFixedDClassIndex (d := d) D) D G
        (mckayWormaldFixedDClassIndex_loopCount (d := d) D)
        (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) D)
        (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) D)
        hDG hport hg hendpoint hcleanG
    have hmassProb :
        2 * (2 * D.edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) + G.edgeFinset.card) ≤
          (∑ _v : Fin n, d) / 2 := by
      simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq] using hmass'
    obtain ⟨r, hrEq, hrBound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        D G hDG hsource hM hmassProb hproduct' hport hg hsmall'
    refine ⟨r, ?_, hrBound⟩
    simpa [G, hcleanG] using hrEq
  · have hzero :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) = 0 :=
      Nat.eq_zero_of_not_pos hcleanG
    have hzero' :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) = 0 := by
      simpa [G] using hzero
    refine ⟨0, ?_, ?_⟩
    · simp [hzero']
    · rw [abs_zero]
      apply div_nonneg <;> positivity

/-- If each non-diagonal carrier probability is the graph-class main term times `1 + r z e`, then
the weighted six-cell carrier count divided by the number of clean residual graphs equals the
same weighted sum with each count replaced by main term times `1 + r z e`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_aggregate_insert_probability
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0)) :
    (((∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
            z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
            z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 then
          weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        else 0) : ℝ) /
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
              z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
              z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 then
            (weight e : ℝ) * (2 : ℝ) ^
                mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
  have hclean :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  field_simp [hclean]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases houter :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
        z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
  · by_cases hpos :
        0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
    · simp [houter, hpos]
      have hratio := (div_eq_iff hclean).mp (hr z e)
      rw [ite_eq_left hpos] at hratio
      rw [hratio]
      ring
    · have hzero :
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) = 0 :=
        Nat.eq_zero_of_not_pos hpos
      simp [houter, hzero]
  · simp [houter]

/-- The `P₁P₅` port-assignment count is at most the endpoint-fiber sum restricted by the full
six-cell clean-overlap guard, each admissible endpoint tuple contributing `(d-2)!² · d!^(n-2)`.
This guard is needed before the endpoint fibers are replaced by the McKay--Wormald profile
product; the weaker eight-inequality guard does not exclude the two cross-cell collisions. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_sixCellEndpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if
            mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
          else 0 := by
  have hexact :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_eq_endpointFiberSum
      (d := d) D S hdisjoint
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := hexact
    _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum
      intro x hx
      let E := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
          ¬ mckayWormaldDSwitchingReverseY1
            (mckayWormaldDSPortAssignmentPairing D S A) z}
      let F := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      have hEF : Fintype.card E ≤ Fintype.card F := by
        let f : E → F := fun A => ⟨A.1, A.2.1⟩
        exact Fintype.card_le_of_injective f (by
          intro A B hAB
          apply Subtype.ext
          exact congrArg (fun C : F => C.1) hAB)
      by_cases hs : mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x
      · have hcell : z.1.1 ≠ z.2.1 := by
          intro hcell
          rcases hs.1 with hD | hS
          · rw [← hcell] at hD
            exact D.irrefl hD
          · rw [← hcell] at hS
            exact S.irrefl hS
        by_cases hfirst : x.1.1 = x.1.2
        · have hzero :=
            mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
              D S z x hfirst
          have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
              D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
            simp [hfirst]
          rw [ite_eq_left hs, ite_eq_right htarget]
          simpa [F, hzero] using hEF
        · by_cases hsecond : x.2.1 = x.2.2
          · have hzero :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
                D S z x hsecond
            have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
                D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
              simp [hsecond]
            rw [ite_eq_left hs, ite_eq_right htarget]
            simpa [F, hzero] using hEF
          · by_cases hE : Fintype.card E = 0
            · rw [ite_eq_left hs]
              change Fintype.card E ≤ _
              by_cases htarget :
                  mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
              · rw [ite_eq_left htarget]
                simp [hE]
              · rw [ite_eq_right htarget]
                simp [hE]
            · have hEpos : 0 < Fintype.card E := Nat.pos_of_ne_zero hE
              obtain ⟨A⟩ := Fintype.card_pos_iff.mp hEpos
              have hcellbad :
                  ¬ mckayWormaldDSwitchingReverseCellBadChoice
                    (mckayWormaldDSPortAssignmentPairing D S A.1) z := by
                intro hbad
                exact A.2.2 (Or.inr hbad)
              have hcellsA :=
                mckayWormaldDSwitching_reverseInitialChoice_not_cellBadChoice
                  (mckayWormaldDSPortAssignmentPairing D S A.1) z hcellbad
              have hcellsA' :
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z
                      (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A.1 z)) := by
                simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct,
                  mckayWormaldDSwitchingSixCellsDistinct,
                  mckayWormaldDSwitchingCellMap,
                  mckayWormaldDSwitchingReverseLabelOfInitialChoice,
                  mckayWormaldDSPortAssignmentPairing,
                  mckayWormaldDSPortAssignmentMate,
                  mckayWormaldDSwitchingReverseY3PortEndpointCellTuple,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple] using hcellsA
              have hcells :
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                    (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x) := by
                rw [← A.2.1]
                exact hcellsA'
              have htarget :
                  mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x) :=
                ⟨hs, hfirst, hsecond, hcells⟩
              rw [ite_eq_left hs, ite_eq_left htarget]
              change Fintype.card E ≤ K
              calc
                Fintype.card E ≤ Fintype.card F := hEF
                _ = K := by
                  have hfactorial :=
                    mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
                      D S z x hprofile hcell hfirst hsecond
                  simpa [F, K] using hfactorial
      · have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
            D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
          intro h
          exact hs h.1
        rw [ite_eq_right hs, ite_eq_right htarget]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      rfl
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
            else 0 := by
      simp [K]

/-- The `P₁P₅` port-assignment count for `D` and `S` is at most the sum over supported
six-cell-distinct endpoint pairs of `(d-2)!² · d!^(n-2)` times the two endpoint profiles; the
full six-cell clean-overlap guard is kept. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_sixCellProfileAggregate
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if
            mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0 := by
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_sixCellEndpointFiberSum
          D S hprofile hdisjoint)
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              K *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      have hprofile' :=
        mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellWeightedNoncollision_eq_profile
          D S hdisjoint z
            (fun e =>
              if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
              then K else 0)
      calc
        (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
            then K else 0) =
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
              if
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                  (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
              then K else 0
            else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              by_cases hP :
                  mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
              · by_cases hQ :
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                      (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
                · simp [hP, hQ]
                · simp [hP, hQ]
              · have hPQ :
                    ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                      x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
                      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1
                        (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)) := by
                  intro h
                  exact hP ⟨h.1, h.2.1, h.2.2.1⟩
                simp [hP, hPQ]
        _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
              (if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
                then K else 0) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
              simpa using hprofile'
        _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              K *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
              apply Finset.sum_congr rfl
              intro e he
              by_cases hcell :
                  mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
              · by_cases hQ :
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
                · simp [hcell, hQ]
                · simp [hcell, hQ]
              · simp [hcell]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
            then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      rfl

set_option linter.constructorNameAsVariable false in
/-- A nonempty fixed double-link fibre supplies the profile and disjointness hypotheses needed
by the six-cell port-assignment bound; an empty fibre contributes zero. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_sixCellProfileAggregate_of_fiber
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  by_cases hfiber : Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S)
  · obtain ⟨p⟩ := hfiber
    have hdisjoint :=
      mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d := by
      intro r
      exact mckayWormaldDoubleLinkSingleLinkFiber_degree_profile i D S hiell hit p r
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card :=
      hcountClass.symm.trans hcountGraph.symm
    calc
      (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
          2 ^ D.edgeFinset.card =
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw
                  (mckayWormaldDSPortAssignmentPairing D S A) z} :=
        mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_eq_portAssignment
          hiell hidouble hit hdisjoint
      _ ≤ _ :=
        mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_sixCellProfileAggregate
          D S hprofile hdisjoint
  · have hsum :
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (hfiber ⟨p⟩).elim
    simpa only [hsum, zero_mul] using
      (Nat.zero_le
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0))

/-- The fixed-`D` `P₁P₅` port-assignment count (summed over clean residual graphs and port
assignments) is at most `(d-2)!² · d!^(n-2)` times the six-cell prescribed-carrier aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_total_portAssignment_card_le_sixCellPrescribedCarrierAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
            else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  have hpoint : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
      (∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
    intro S
    calc
      (∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                K *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
        simpa [K] using
          (mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_sixCellProfileAggregate
            D S.1 S.2.2 S.2.1)
      _ = K *
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hcell :
            mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
              D S.1 z e ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e
        · simp [hcell, Nat.mul_assoc]
        · simp [hcell]
  have hprofileSum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                  D S.1 z e ∧
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                    z.1.1 z.2.1 e then
              mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.2.1 e.1.2 e.2.2
            else 0) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0
            else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hguard :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1 z.2.1 e
    · rw [ite_eq_left hguard]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hsupport :
          mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
            D S.1 z e
      · simp [hguard, hsupport]
      · simp [hguard, hsupport]
    · rw [ite_eq_right hguard]
      apply Finset.sum_eq_zero
      intro S hS
      simp [hguard]
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_sixCell_aggregate_sum_eq_prescribedGraph_card_sum
      (d := d) D (fun _ => 1)
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          K *
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if
                  mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                      D S.1 z e ∧
                    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1 z.2.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      exact hpoint S
    _ = K *
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if
                mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e ∧
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                    z.1.1 z.2.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
      rw [Finset.mul_sum]
    _ = K *
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.2.1 e.1.2 e.2.2
                else 0
            else 0 := by
      rw [hprofileSum]
    _ = K *
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1 z.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
            else 0 := by
      simpa [K, Nat.one_mul] using congrArg (fun x => K * x) hcarrier

/-- The non-diagonal six-cell `P₁P₅` main-term summand: under the six-cell guard,
`2 ^ (source double-link count)` times the graph-class main term of the non-diagonal carrier (or
`0` if no clean residual graph contains it). -/
def mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℝ :=
  if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
    ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
      (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d)
      else 0)
  else 0

/-- The fixed-`D` non-diagonal `P₁P₅` main-term aggregate: the sum of
`mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand` over source choices and
endpoint pairs. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e

/-- Fixed-`D` `P₁P₅` aggregation with relative errors. If each prescribed-carrier probability
equals the graph-class main term times `1 + r z e` with `|r z e| ≤ B`, then the port-assignment
count divided by the number of clean residual graphs is at most `(d-2)!² · d!^(n-2)` times the
non-diagonal main-term aggregate times `1 + R`, for some `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_of_relativeError
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B) :
    let A : ℕ :=
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
    let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
    ∃ R : ℝ,
      ((A : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (K : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let A : ℕ :=
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
  let C : ℕ :=
    ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1 z.2.1 e then
          2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
        else 0
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let valid :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → Prop := fun x =>
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
        x.1.1.1 x.1.2.1 x.2 ∧
      0 < Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
            D x.1 x.2))
  let a :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x =>
    if valid x then
      ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
          D x.1 x.2 : ℕ) : ℝ) *
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D x.1 x.2))
          (fun _ : Fin n => d)
    else 0
  let r' :
      (mckayWormaldDSwitchingReverseInitialChoice n d ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x => r x.1 x.2
  have ha : ∀ x ∈ Finset.univ.filter valid, 0 ≤ a x := by
    intro x hx
    have hxvalid : valid x := (Finset.mem_filter.mp hx).2
    have hmain :
        0 ≤ mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D x.1 x.2))
          (fun _ : Fin n => d) := by
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
          D x.1 x.2)
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
          D x.1 x.2)
    dsimp [a]
    rw [ite_eq_left hxvalid]
    exact mul_nonneg (by positivity) hmain
  have hr' : ∀ x ∈ Finset.univ.filter valid, |r' x| ≤ B := by
    intro x hx
    simpa [r'] using hrBound x.1 x.2
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := a) (r := r') (B := B) ha hr' hB
  have hratio_insert :
      (((C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) : ℝ) /
                (Fintype.card
                  (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0 := by
    have hclean :
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard)
    dsimp [C]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_zero]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp [h]
      field_simp [hclean]
    · simp [h]
  have hsum_insert :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                        D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0) =
      ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · by_cases hclean :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, r', hcell, hclean, mul_assoc]
      · simp [hcell, hclean]
    · simp [hcell]
  have hsum_main :
      (∑ x ∈ Finset.univ.filter valid, a x) =
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    unfold
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · by_cases hclean :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp [valid, a, hcell, hclean]
      · simp [a, hcell, hclean]
    · simp [a, hcell]
  have hprob :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) : ℝ) /
                (Fintype.card
                  (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
                D z e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                    D z e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                        D z e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases h :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp [h, hr z e]
    · simp [h]
  have hratio :
      ((C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D * (1 + R) := by
    rw [hratio_insert, hprob]
    calc
      _ = ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := hsum_insert
      _ = (∑ x ∈ Finset.univ.filter valid, a x) * (1 + R) := hRsum
      _ = _ := by rw [hsum_main]
  have hcond :
      ((A : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
      (((K * C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast
      (by
        simpa [A, C, K] using
          (mckayWormaldDSwitchingReverseY2Y3P1P5_fixedD_total_portAssignment_card_le_sixCellPrescribedCarrierAggregate
            (d := d) D))
  refine ⟨R, ?_, hRbound⟩
  calc
    ((A : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
        (((K * C : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := hcond
    _ = (K : ℝ) *
          (((C : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
      rw [Nat.cast_mul]
      ring
    _ = (K : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D * (1 + R) := by
      rw [hratio]
      ring

/-- The part of the non-diagonal `P₁P₅` main-term aggregate whose support count
`mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount` equals `r ∈ {0, 1, 2}`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
    {n d : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3) : ℝ :=
  ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 then
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e
      else 0

/-- The exact `0/1/2` support-edge partition of the six-cell main-term aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_eq_supportDoubleLinkCount_sum
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate (d := d) D =
      ∑ r : Fin 3,
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
          (d := d) D r := by
  have hsplit (m : ℕ) (hm : m ≤ 2) (w : ℝ) :
      (∑ r : Fin 3, if m = r.1 then w else 0) = w := by
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with h0 | h12
    · subst m
      simp [Fin.sum_univ_succ]
    · rcases h12 with h1 | h2
      · subst m
        simp [Fin.sum_univ_succ]
      · subst m
        simp [Fin.sum_univ_succ]
  have hcount (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e ≤ 2 := by
    dsimp [mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount]
    split <;> split <;> omega
  unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
  calc
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            ∑ r : Fin 3,
              if mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 then
                mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e
              else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro e he
      rw [hsplit
        (mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e)
        (hcount z e)
        (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e)]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ r : Fin 3,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 then
                mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e
              else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]
    _ = ∑ r : Fin 3,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 then
                mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand D z e
              else 0 := by
      rw [Finset.sum_comm]

/-- The exact factorial quotient of the main term inside each support-edge stratum. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_eq_explicit
    {n d : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
        (d := d) D r =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e ∧
                0 < Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
              ((∏ v : Fin n,
                  (Nat.descFactorial
                    (d - 2 * D.degree v)
                    ((mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                      D z e).degree v) : ℝ)) /
                ((2 : ℝ) ^
                    (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                      mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) *
                  (Nat.descFactorial
                    ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
                    (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                      mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) : ℝ)))
          else 0 := by
  unfold
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hr :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1
  · by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · by_cases hcard : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
      · have hall :
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e ∧
              0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) :=
          ⟨hr, hcells, hcard⟩
        simp [hr, hall]
        rw [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_mainTerm_eq_of_sixCellsDistinct
          D z e hcells]
        rw [hr]
        simp
      · simp [hcard]
    · simp [hcells]
  · simp [hr]

/-- The fixed-`D` geometric majorant of Lemma 3.4 on each support stratum: the part of the
non-diagonal `P₁P₅` main-term aggregate with support count `r` is at most the sum of
`2 ^ (source double-link count) · (Γ/M) ^ (6 - support count - source double-link count)`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_le_geometric
    {n d Gamma : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
        (d := d) D r ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
              (((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^
                (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                  mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e))
          else 0 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  unfold
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
  apply Finset.sum_le_sum
  intro z hz
  apply Finset.sum_le_sum
  intro e he
  by_cases hr :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = r.1
  · by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · have hmass' := hmass z e hcells
      have hmain :=
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
          D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
            D z e)
          hM hmass' hGamma
      have hcard :=
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_eq_six_sub_support_and_sourceDoubleLinkCount
          D z e hcells
      rw [hcard] at hmain
      by_cases hfiber : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
      · have hweight :
            0 ≤ ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
              D z e : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hmain hweight
        simpa [hr, hcells, hfiber] using hmul
      · simp [hr, hcells, hfiber]
        positivity
    · simp [hr, hcells]
  · simp [hr]

/-- The source-link weight: `2` on edges of `D` and `x` otherwise. It is the weight used when
the `P₁P₅` denominator exponent is `6 - s`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight
    {n : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (u v : Fin n) : ℝ :=
  if D.Adj u v then 2 else x

/-- The row source moment converts source-link weights into the maximum-degree bound. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_rowAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g)
    (a : Fin n) :
    ∑ u : Fin n,
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u ≤
      (n : ℝ) * x + 2 * (g : ℝ) := by
  have hpoint (u : Fin n) :
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u ≤
        x + 2 * (if D.Adj a u then (1 : ℝ) else 0) := by
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
  calc
    ∑ u : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u ≤
        ∑ u : Fin n, (x + 2 * (if D.Adj a u then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hpoint u
    _ = (n : ℝ) * x + 2 * (D.degree a : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _u : Fin n, x) = (n : ℝ) * x := by simp
      rw [hconst, ← Finset.mul_sum, D.degree_eq_sum_if_adj]
    _ ≤ (n : ℝ) * x + 2 * (g : ℝ) := by
      have hdeg' : (D.degree a : ℝ) ≤ (g : ℝ) := by
        exact_mod_cast hdeg a
      nlinarith

/-- The unrestricted pair moment for one source cell. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_pairAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) ≤
      (n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
  have hsum (a : Fin n) :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_rowAggregate_le
      D x hx hdeg a
  have hsum_nonneg (a : Fin n) :
      0 ≤ ∑ u : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := by
    apply Finset.sum_nonneg
    intro u hu
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
  have hpair (a : Fin n) :
      (∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) ≤
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
    have hfactor :
        (∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) =
          (∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u) *
            (∑ v : Fin n,
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) := by
      calc
        _ = ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
              (∑ v : Fin n,
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
        _ = _ := by rw [Finset.sum_mul]
    rw [hfactor]
    have hmul := mul_self_le_mul_self (hsum_nonneg a) (hsum a)
    have hsum_eq :
        (∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) =
          ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := rfl
    rw [hsum_eq]
    simpa [pow_two] using hmul
  calc
    _ ≤ ∑ a : Fin n, ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact hpair a
    _ = _ := by simp

/-- The two independent source-cell pairs give the full four-source-cell moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_fullAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) ≤
      ((n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) =
        (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) *
          (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ w : Fin n, ∑ z : Fin n,
            (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) *
              (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) := by
        simp [mul_assoc]
      _ = _ := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
  rw [hfactor]
  have hpairSum :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_pairAggregate_le
      D x hx hdeg
  have hpairNonneg :
      0 ≤ ∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro v hv
    by_cases h₁ : D.Adj a u <;> by_cases h₂ : D.Adj a v
    all_goals
      simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h₁, h₂]
    all_goals nlinarith [sq_nonneg x]
  have hself := mul_self_le_mul_self hpairNonneg hpairSum
  have hsame :
      (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) =
      ∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v := rfl
  rw [hsame]
  simpa [pow_two] using hself

/-- A sum over initial choices of a function of the two source centers equals
`(d (d - 1))²` times the sum over pairs of centers: each center carries `d (d - 1)` ordered
port pairs. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_initialChoice_sum_eq_sourcePortMultiplicity_mul_center_sum
    {n d : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      f z.1.1 z.2.1) =
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (∑ a : Fin n, ∑ b : Fin n, f a b) := by
  let q : ℝ := Fintype.card (mckayWormaldDSwitchingOrderedPortPair d)
  have hcard : q = ((d * (d - 1) : ℕ) : ℝ) := by
    dsimp [q]
    rw [mckayWormaldDSwitchingOrderedPortPair_card]
  rw [← hcard]
  change
    (∑ z : ((Fin n × mckayWormaldDSwitchingOrderedPortPair d) ×
        (Fin n × mckayWormaldDSwitchingOrderedPortPair d)),
      f z.1.1 z.2.1) = _
  simp only [Fintype.sum_prod_type]
  simp [mul_comm]
  simp only [← Finset.sum_mul]
  change
    (∑ x : Fin n, q * ((∑ i : Fin n, f x i) * q)) =
      q ^ 2 * (∑ a : Fin n, ∑ b : Fin n, f a b)
  calc
    _ = ∑ x : Fin n, ((∑ i : Fin n, f x i) * q) * q := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x : Fin n, (∑ i : Fin n, f x i) * q) * q := by
      rw [Finset.sum_mul]
    _ = ((∑ x : Fin n, ∑ i : Fin n, f x i) * q) * q := by
      congr 1
      rw [Finset.sum_mul]
    _ = _ := by ring

/-- On the `s = 0` support stratum, the geometric weight is `x^2` times the four source-link
weights. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_zero_eq
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hsupport :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 0) :
    ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
          mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) =
      x ^ 2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2 := by
  rw [hsupport]
  by_cases h₁ : D.Adj z.1.1 e.1.1 <;>
    by_cases h₂ : D.Adj z.1.1 e.2.1 <;>
      by_cases h₃ : D.Adj z.2.1 e.1.2 <;>
        by_cases h₄ : D.Adj z.2.1 e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight,
            h₁, h₂, h₃, h₄] <;> ring

/-- The guarded `s = 0` source moment is bounded by the port-multiplicity-scaled unrestricted
four-source-cell moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_zero_guard_le
    {n d g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 0 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
            D z e : ℕ) : ℝ) *
            x ^ (6 -
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
              mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
        else 0) ≤
      x ^ 2 * ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hweight (u v : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x u v := by
    by_cases h : D.Adj u v
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
  have hproduct (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      0 ≤ x ^ 2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2 := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (sq_nonneg x)
            (hweight z.1.1 e.1.1))
          (hweight z.1.1 e.2.1))
        (hweight z.2.1 e.1.2))
      (hweight z.2.1 e.2.2)
  have hterm (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if
          mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 0 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
          D z e : ℕ) : ℝ) *
          x ^ (6 -
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
            mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
      else 0) ≤
        x ^ 2 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2 := by
    by_cases h :
        mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 0 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · have hid :=
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_zero_eq
          D x z e h.1
      simpa [h] using hid.le
    · simp [h]
      exact hproduct z e
  have hguard :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 0 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
              D z e : ℕ) : ℝ) *
              x ^ (6 -
                mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
          else 0) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            x ^ 2 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2 := by
    apply Finset.sum_le_sum
    intro z hz
    apply Finset.sum_le_sum
    intro e he
    exact hterm z e
  let f : Fin n → Fin n → ℝ := fun a b =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      x ^ 2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
  have hcenter :
      (∑ a : Fin n, ∑ b : Fin n, f a b) =
        x ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2) := by
    dsimp [f]
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            x ^ 2 *
              (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = ∑ a : Fin n, ∑ b : Fin n,
          x ^ 2 *
            (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mul_sum]
      _ = ∑ a : Fin n, x ^ 2 *
          (∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.mul_sum]
  have hcoords :
      (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2) =
        (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ w : Fin n, ∑ z : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_comm]
  have hfull :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_fullAggregate_le D x hx hdeg
  calc
    _ ≤ _ := hguard
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 * (∑ a : Fin n, ∑ b : Fin n, f a b) := by
      simpa [f] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5_initialChoice_sum_eq_sourcePortMultiplicity_mul_center_sum
          (fun a b => f a b))
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 * (x ^ 2 *
        (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2)) := by
      rw [hcenter]
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 * (x ^ 2 *
        (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ w : Fin n, ∑ z : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z)) := by
      rw [hcoords]
    _ ≤ _ := by
      have hq : 0 ≤ ((d * (d - 1) : ℕ) : ℝ) ^ 2 * x ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hfull hq
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- The `s = 0` support stratum of the non-diagonal `P₁P₅` main-term aggregate is at most
`(Γ/M)² · (d (d - 1))² · (n · (n Γ/M + 2g)²)²`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_zero_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
        (d := d) D (0 : Fin 3) ≤
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
            2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_le_geometric
      (d := d) D (0 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_zero_guard_le
      (d := d) D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- On the `s = 1` support stratum, exactly one of the source-center and endpoint edges is
present in `D`, so the geometric weight is `x` times the four source-link weights. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_one_eq
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hsupport :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 1) :
    ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
          mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) =
      x *
        (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2) := by
  rw [hsupport]
  by_cases h₁ : D.Adj z.1.1 e.1.1 <;>
    by_cases h₂ : D.Adj z.1.1 e.2.1 <;>
      by_cases h₃ : D.Adj z.2.1 e.1.2 <;>
        by_cases h₄ : D.Adj z.2.1 e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight,
            h₁, h₂, h₃, h₄] <;> ring

/-- Prescribing the source-center edge leaves the four source-link moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_sourceEdgeAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj a b then
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
        else 0) ≤
      2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  have hsum (a : Fin n) :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_rowAggregate_le
      D x hx hdeg a
  have hweight (a u : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := by
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
  have hpair (a : Fin n) :
      (∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) ≤
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
    have hfactor :
        (∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) =
          (∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u) *
            (∑ v : Fin n,
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) := by
      calc
        _ = ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
              (∑ v : Fin n,
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
        _ = _ := by rw [Finset.sum_mul]
    rw [hfactor]
    have hsum_nonneg :
        0 ≤ ∑ u : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := by
      apply Finset.sum_nonneg
      intro u hu
      exact hweight a u
    have hmul := mul_self_le_mul_self hsum_nonneg (hsum a)
    have hsum_eq :
        (∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) =
          ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := rfl
    rw [hsum_eq]
    simpa [pow_two] using hmul
  let F : Fin n → Fin n → ℝ := fun a b =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
  have hF_le (a b : Fin n) :
      F a b ≤ ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    dsimp [F]
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z := by
        rfl
      _ = (∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) *
          (∑ w : Fin n, ∑ z : Fin n,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) := by
        calc
          _ = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, ∑ z : Fin n,
              (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
                mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v) *
                (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b w *
                  mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b z) := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro v hv
            apply Finset.sum_congr rfl
            intro w hw
            apply Finset.sum_congr rfl
            intro z hz
            ring
          _ = _ := by
            rw [Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
    have hpair_nonneg (a : Fin n) :
        0 ≤ ∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a v := by
      apply Finset.sum_nonneg
      intro u hu
      apply Finset.sum_nonneg
      intro v hv
      exact mul_nonneg (hweight a u) (hweight a v)
    have hmul := mul_le_mul (hpair a) (hpair b) (hpair_nonneg b) (by positivity)
    simpa [pow_succ, pow_two, mul_assoc] using hmul
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
          else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if D.Adj a b then F a b else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : D.Adj a b
    · simp [h, F]
    · simp [h]
  have hbound :
      (∑ a : Fin n, ∑ b : Fin n, if D.Adj a b then F a b else 0) ≤
        ∑ a : Fin n, ∑ b : Fin n,
          if D.Adj a b then ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 else 0 := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    by_cases h : D.Adj a b
    · simpa [h] using hF_le a b
    · simp [h]
  have hadj :
      (∑ a : Fin n, ∑ b : Fin n, if D.Adj a b then (1 : ℝ) else 0) =
        2 * (D.edgeFinset.card : ℝ) := by
    have hrow (a : Fin n) :
        (∑ b : Fin n, if D.Adj a b then (1 : ℝ) else 0) = (D.degree a : ℝ) := by
      have hnat := D.degree_eq_sum_if_adj (R := ℕ) a
      exact_mod_cast hnat.symm
    calc
      _ = ∑ a : Fin n, (D.degree a : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hrow a
      _ = 2 * (D.edgeFinset.card : ℝ) := by
        exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have hscale :
      (∑ a : Fin n, ∑ b : Fin n,
        if D.Adj a b then ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 else 0) =
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n,
          (if D.Adj a b then (1 : ℝ) else 0) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases h : D.Adj a b <;> simp [h]
      _ = ∑ a : Fin n,
          (∑ b : Fin n, if D.Adj a b then (1 : ℝ) else 0) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul]
      _ = (∑ a : Fin n, ∑ b : Fin n,
          if D.Adj a b then (1 : ℝ) else 0) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        rw [Finset.sum_mul]
      _ = _ := by rw [hadj]
  rw [hfactor]
  exact hbound.trans_eq hscale

/-- Prescribing the endpoint edge gives the one-endpoint source moment, stated for the `P₁P₅`
source-link weight. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_endpointEdgeAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj e.1.1 e.1.2 then
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
        else 0) ≤
      2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  have hY3 :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_oneEndpointAggregate_le
      D x hx hdeg
  simpa [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight,
    mckayWormaldDSwitchingReverseY3CellSourceWeight] using hY3

/-- The exact `s = 1` stratum is bounded by the union of its two possible support edges. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_one_guard_le
    {n d g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 1 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
            D z e : ℕ) : ℝ) *
            x ^ (6 -
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
              mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
        else 0) ≤
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (4 * (D.edgeFinset.card : ℝ) * x *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) := by
  let P : Fin n → Fin n → (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun a b e =>
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
  have hweight (a u : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := by
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
  have hP_nonneg (a b : Fin n)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) : 0 ≤ P a b e := by
    dsimp [P]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (hweight a e.1.1) (hweight a e.2.1))
        (hweight b e.1.2))
      (hweight b e.2.2)
  have hterm (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if
          mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 1 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
          D z e : ℕ) : ℝ) *
          x ^ (6 -
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
            mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
      else 0) ≤
        (if D.Adj z.1.1 z.2.1 then x * P z.1.1 z.2.1 e else 0) +
          (if D.Adj e.1.1 e.1.2 then x * P z.1.1 z.2.1 e else 0) := by
    by_cases h :
        mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 1 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · have hid :=
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_one_eq
          D x z e h.1
      by_cases hs : D.Adj z.1.1 z.2.1
      · by_cases he : D.Adj e.1.1 e.1.2
        · have hbad : (1 : ℕ) = 2 := by
            simpa [mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount,
              hs, he] using h.1
          omega
        · simpa [h, hs, he, P] using hid.le
      · by_cases he : D.Adj e.1.1 e.1.2
        · simpa [h, hs, he, P] using hid.le
        · have hbad : (1 : ℕ) = 0 := by
            simpa [mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount,
              hs, he] using h.1
          omega
    · simp only [h]
      apply add_nonneg
      · by_cases hs : D.Adj z.1.1 z.2.1
        · simp [hs]
          exact mul_nonneg hx (hP_nonneg z.1.1 z.2.1 e)
        · simp [hs]
      · by_cases he : D.Adj e.1.1 e.1.2
        · simp [he]
          exact mul_nonneg hx (hP_nonneg z.1.1 z.2.1 e)
        · simp [he]
  have hguard :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 1 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
              D z e : ℕ) : ℝ) *
              x ^ (6 -
                mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
          else 0) ≤
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj z.1.1 z.2.1 then x * P z.1.1 z.2.1 e else 0) +
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj e.1.1 e.1.2 then x * P z.1.1 z.2.1 e else 0 := by
    calc
      _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            ((if D.Adj z.1.1 z.2.1 then x * P z.1.1 z.2.1 e else 0) +
              (if D.Adj e.1.1 e.1.2 then x * P z.1.1 z.2.1 e else 0)) := by
        apply Finset.sum_le_sum
        intro z hz
        apply Finset.sum_le_sum
        intro e he
        exact hterm z e
      _ = _ := by
        simp only [Finset.sum_add_distrib]
  have hsource_reindex :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj z.1.1 z.2.1 then x * P z.1.1 z.2.1 e else 0) =
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj a b then x * P a b e else 0) := by
    let f : Fin n → Fin n → ℝ := fun a b =>
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj a b then x * P a b e else 0
    simpa [f] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5_initialChoice_sum_eq_sourcePortMultiplicity_mul_center_sum
        (fun a b => f a b))
  have hendpoint_reindex :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj e.1.1 e.1.2 then x * P z.1.1 z.2.1 e else 0) =
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj e.1.1 e.1.2 then x * P a b e else 0) := by
    let f : Fin n → Fin n → ℝ := fun a b =>
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj e.1.1 e.1.2 then x * P a b e else 0
    simpa [f] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5_initialChoice_sum_eq_sourcePortMultiplicity_mul_center_sum
        (fun a b => f a b))
  have hsource_unscaled :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    simpa [P] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_sourceEdgeAggregate_le
        D x hx hdeg)
  have hendpoint_unscaled :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj e.1.1 e.1.2 then P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    simpa [P] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_endpointEdgeAggregate_le
        D x hx hdeg)
  have hsource_scaled :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then x * P a b e else 0) =
        x * (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj a b then P a b e else 0) := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n,
          x * (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj a b then P a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : D.Adj a b <;> simp [h]
      _ = ∑ a : Fin n, x *
          (∑ b : Fin n, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj a b then P a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.mul_sum]
  have hendpoint_scaled :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj e.1.1 e.1.2 then x * P a b e else 0) =
        x * (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then P a b e else 0) := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n,
          x * (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then P a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : D.Adj e.1.1 e.1.2 <;> simp [h]
      _ = ∑ a : Fin n, x *
          (∑ b : Fin n, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then P a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.mul_sum]
  have hsource_scaled_bound :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then x * P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) * x *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    rw [hsource_scaled]
    calc
      x * (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj a b then P a b e else 0) ≤
          x * (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hsource_unscaled hx
      _ = _ := by ring
  have hendpoint_scaled_bound :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj e.1.1 e.1.2 then x * P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) * x *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    rw [hendpoint_scaled]
    calc
      x * (∑ a : Fin n, ∑ b : Fin n,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then P a b e else 0) ≤
          x * (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hendpoint_unscaled hx
      _ = _ := by ring
  calc
    _ ≤ (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj z.1.1 z.2.1 then x * P z.1.1 z.2.1 e else 0) +
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then x * P z.1.1 z.2.1 e else 0 := hguard
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj a b then x * P a b e else 0) +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj e.1.1 e.1.2 then x * P a b e else 0) := by
      rw [hsource_reindex, hendpoint_reindex]
    _ ≤ ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) * x *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) * x *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hsource_scaled_bound (by positivity)
      · exact mul_le_mul_of_nonneg_left hendpoint_scaled_bound (by positivity)
    _ = _ := by ring

/-- The `s = 1` support stratum of the non-diagonal `P₁P₅` main-term aggregate is at most
`(d (d - 1))² · 4 |E(D)| · (Γ/M) · (n Γ/M + 2g)⁴`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_one_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
        (d := d) D (1 : Fin 3) ≤
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (4 * (D.edgeFinset.card : ℝ) *
          ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
          ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
            2 * (g : ℝ)) ^ 4) := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_le_geometric
      (d := d) D (1 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_one_guard_le
      (d := d) D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- On the `s = 2` support stratum, both support edges are present in `D`, so the geometric
weight is exactly the four source-link weights. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_two_eq
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hsupport :
      mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 2) :
    ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
          mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e) =
      (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.1.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.1.1 e.2.1 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.1.2 *
          mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x z.2.1 e.2.2) := by
  rw [hsupport]
  by_cases h₁ : D.Adj z.1.1 e.1.1 <;>
    by_cases h₂ : D.Adj z.1.1 e.2.1 <;>
      by_cases h₃ : D.Adj z.2.1 e.1.2 <;>
        by_cases h₄ : D.Adj z.2.1 e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount,
            mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight,
            h₁, h₂, h₃, h₄] <;> (ring_nf; try simp)

/-- The exact `s = 2` stratum is bounded by the source-support edge moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_two_guard_le
    {n d g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
            D z e : ℕ) : ℝ) *
            x ^ (6 -
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
              mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
        else 0) ≤
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) := by
  let P : Fin n → Fin n → (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun a b e =>
      mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x b e.2.2
  have hweight (a u : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight D x a u := by
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight, h, hx]
  have hP_nonneg (a b : Fin n)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) : 0 ≤ P a b e := by
    dsimp [P]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (hweight a e.1.1) (hweight a e.2.1))
        (hweight b e.1.2))
      (hweight b e.2.2)
  have hterm (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if
          mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 2 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
          D z e : ℕ) : ℝ) *
          x ^ (6 -
            mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
            mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
      else 0) ≤
        if D.Adj z.1.1 z.2.1 then P z.1.1 z.2.1 e else 0 := by
    by_cases h :
        mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 2 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · have hid :=
        mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_two_eq
          D x z e h.1
      by_cases hs : D.Adj z.1.1 z.2.1
      · simpa [h, hs, P] using hid.le
      · by_cases he : D.Adj e.1.1 e.1.2
        · have hbad : (2 : ℕ) = 1 := by
            simpa [mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount,
              hs, he] using h.1
          omega
        · have hbad : (2 : ℕ) = 0 := by
            simpa [mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount,
              hs, he] using h.1
          omega
    · simp only [h]
      by_cases hs : D.Adj z.1.1 z.2.1
      · simp [hs]
        exact hP_nonneg z.1.1 z.2.1 e
      · simp [hs]
  have hguard :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
              mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e = 2 ∧
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
              D z e : ℕ) : ℝ) *
              x ^ (6 -
                mckayWormaldDSwitchingReverseY2Y3P1P5SupportDoubleLinkCount D z e -
                mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e)
          else 0) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj z.1.1 z.2.1 then P z.1.1 z.2.1 e else 0 := by
    apply Finset.sum_le_sum
    intro z hz
    apply Finset.sum_le_sum
    intro e he
    exact hterm z e
  have hsource_reindex :
      (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj z.1.1 z.2.1 then P z.1.1 z.2.1 e else 0) =
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj a b then P a b e else 0) := by
    let f : Fin n → Fin n → ℝ := fun a b =>
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj a b then P a b e else 0
    simpa [f] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5_initialChoice_sum_eq_sourcePortMultiplicity_mul_center_sum
        (fun a b => f a b))
  have hsource_unscaled :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    simpa [P] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_sourceEdgeAggregate_le
        D x hx hdeg)
  have hsource_scaled_bound :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj a b then P a b e else 0) ≤
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    exact hsource_unscaled
  calc
    _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj z.1.1 z.2.1 then P z.1.1 z.2.1 e else 0 := hguard
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj a b then P a b e else 0) := by
      rw [hsource_reindex]
    _ ≤ ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) := by
      exact mul_le_mul_of_nonneg_left hsource_scaled_bound (by positivity)

/-- The `s = 2` support stratum of the non-diagonal `P₁P₅` main-term aggregate is at most
`(d (d - 1))² · 2 |E(D)| · (n Γ/M + 2g)⁴`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_two_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount
        (d := d) D (2 : Fin 3) ≤
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
            2 * (g : ℝ)) ^ 4) := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_le_geometric
      (d := d) D (2 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY2Y3P1P5CellSourceWeight_support_two_guard_le
      (d := d) D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- The non-diagonal `P₁P₅` main-term aggregate is at most the sum of the three support-stratum
bounds (`s = 0, 1, 2`), the three-stratum source moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_le_sourceMoments
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate (d := d) D ≤
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 2) ^ 2 +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (4 * (D.edgeFinset.card : ℝ) *
            ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4) +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4) := by
  have hzero :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_zero_le_sourceMoment
      (d := d) D hM hGamma hmass hdeg
  have hone :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_one_le_sourceMoment
      (d := d) D hM hGamma hmass hdeg
  have htwo :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregateBySupportDoubleLinkCount_support_two_le_sourceMoment
      (d := d) D hM hGamma hmass hdeg
  rw [mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_eq_supportDoubleLinkCount_sum]
  simpa [Fin.sum_univ_succ, add_assoc] using add_le_add hzero (add_le_add hone htwo)

/-- Fixed-`D` `P₁P₅` source-moment bound with relative errors: under `|r z e| ≤ B` and the mass
and degree conditions, the port-assignment count divided by the number of clean residual graphs
is at most `(d-2)!² · d!^(n-2)` times the three-stratum source moment times `1 + R`, for some
`|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_of_relativeError_le_sourceMoments
    {n d Gamma g : ℕ}
    (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
        (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    let A : ℕ :=
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
    let Q : ℝ :=
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
          ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) /
              (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (4 * (D.edgeFinset.card : ℝ) *
            ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
            ((n : ℝ) * ((Gamma : ℝ) /
              (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4) +
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          (2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) /
              (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4)
    ∃ R : ℝ,
      ((A : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) * Q *
          (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let A : ℕ :=
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ P : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S.1 P) z}
  let Q : ℝ :=
    ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 2) ^ 2 +
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (4 * (D.edgeFinset.card : ℝ) *
          ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
          ((n : ℝ) * ((Gamma : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4) +
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        (2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) + 2 * (g : ℝ)) ^ 4)
  rcases
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_of_relativeError
        D hcard r hr B hrBound hB with
    ⟨R, hmain, hRbound⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_le_sourceMoments
      D hM hGamma hmass hdeg
  have hcarrier_nonneg :
      0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
        (d := d) D := by
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
    apply Finset.sum_nonneg
    intro z hz
    apply Finset.sum_nonneg
    intro e he
    unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
    by_cases hcell :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · simp only [hcell, ↓reduceIte]
      by_cases hpositive :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
                D z e))
      · simp only [hpositive, ↓reduceIte]
        exact mul_nonneg (by positivity)
          (mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
            D
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e)
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_disjoint
              D z e))
      · simp [hpositive]
    · simp [hcell]
  have hleft :
      0 ≤ ((A : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
    positivity
  have hcoefficient :
      0 ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D :=
    mul_nonneg (by positivity) hcarrier_nonneg
  by_cases hcoefficient_zero :
      (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
          (d := d) D = 0
  · refine ⟨0, ?_, ?_⟩
    · have hleft_zero :
          ((A : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) = 0 := by
        apply le_antisymm
        · calc
            ((A : ℕ) : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
                (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
                  mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                    (d := d) D * (1 + R) := hmain
            _ = 0 := by rw [hcoefficient_zero]; simp
        · exact hleft
      rw [hleft_zero]
      positivity
    · simp only [abs_zero]
      exact hB
  · have hcoefficient_pos :
        0 < (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D := by
      rcases lt_or_eq_of_le hcoefficient with hpos | heq
      · exact hpos
      · exact False.elim (hcoefficient_zero heq.symm)
    have hfactor : 0 ≤ 1 + R := by
      by_contra hnot
      have hnegative : 1 + R < 0 := lt_of_not_ge hnot
      have hproduct_negative :
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
              mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
                (d := d) D * (1 + R) < 0 :=
        mul_neg_of_pos_of_neg hcoefficient_pos hnegative
      linarith
    refine ⟨R, ?_, hRbound⟩
    calc
      ((A : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
            mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
              (d := d) D * (1 + R) := hmain
      _ ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          Q * (1 + R) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcarrier (by positivity)) hfactor

/-- The six-cell part of the zero-error fixed-`D` main term is exactly the six-cell aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalFixedD_sixCellMainTerm_eq_cellMainTermAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if (z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
            z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
            z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e) then
          ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
            (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e)) then
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier D z e))
                (fun _ : Fin n => d)
            else 0)
        else 0) =
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate (d := d) D := by
  unfold mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
    mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermSummand
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
  · have h10 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide)
    have h02 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide)
    have h03 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide)
    have h14 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (4 : Fin 6)) (by decide)
    have h12 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide)
    have h43 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide)
    have h45 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide)
    have h35 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide)
    have houter :
        z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
          z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
          z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
          e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 := by
      simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using
        ⟨h14, h03, h10, h12, h43, h45, h02, h35⟩
    simp [houter, hcells]
  · simp [hcells]

/-- The eight-inequality non-diagonal guard leaves exactly seven possible collisions among the
six representative cells. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_nonDiagonalGuard_not_sixCellsDistinct_implies_collision
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (houter :
      z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
        z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
        z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hnot :
      ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e) :
    e.1.1 = z.2.1 ∨ e.1.1 = e.2.2 ∨
      z.1.1 = e.1.2 ∨ z.1.1 = e.2.2 ∨
      e.2.1 = e.1.2 ∨ e.2.1 = z.2.1 ∨ e.2.1 = e.2.2 := by
  by_contra hcoll
  push Not at hcoll
  apply hnot
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct]

/-- For a nonnegative weight `W`, the sum of `W` over pairs `(z, e)` satisfying the non-diagonal
guard but not the six-cell guard is at most the sum of `W` over the seven possible collisions,
counted separately; the joint `(z, e)` sum is kept. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_nonDiagonalCollisionAggregate_le_missingPairCollisionAggregate
    {n d : ℕ}
    (W : mckayWormaldDSwitchingReverseInitialChoice n d →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hW : ∀ z e, 0 ≤ W z e) :
    (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
          (z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
            z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
            z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
            ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e) then
          W z e
        else 0) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          ((if e.1.1 = z.2.1 then W z e else 0) +
          (if e.1.1 = e.2.2 then W z e else 0) +
          (if z.1.1 = e.1.2 then W z e else 0) +
          (if z.1.1 = e.2.2 then W z e else 0) +
          (if e.2.1 = e.1.2 then W z e else 0) +
          (if e.2.1 = z.2.1 then W z e else 0) +
          (if e.2.1 = e.2.2 then W z e else 0)) := by
  have hterm (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if
          (z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
            z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
            z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
            e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
            ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e) then
          W z e
        else 0) ≤
        ((if e.1.1 = z.2.1 then W z e else 0) +
        (if e.1.1 = e.2.2 then W z e else 0) +
        (if z.1.1 = e.1.2 then W z e else 0) +
        (if z.1.1 = e.2.2 then W z e else 0) +
        (if e.2.1 = e.1.2 then W z e else 0) +
        (if e.2.1 = z.2.1 then W z e else 0) +
        (if e.2.1 = e.2.2 then W z e else 0)) := by
    have hnonnegEq (a b : Fin n) :
        0 ≤ (if a = b then W z e else 0) := by
      by_cases h : a = b <;> simp [h, hW z e]
    by_cases hguard :
        z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
          z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
          z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
          e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
          ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e
    · rcases hguard with ⟨h01, h03, h10, h12, h43, h45, h02, h35, hnot⟩
      have hcollision :=
        mckayWormaldDSwitchingReverseY2Y3P1P5_nonDiagonalGuard_not_sixCellsDistinct_implies_collision
          z e ⟨h01, h03, h10, h12, h43, h45, h02, h35⟩ hnot
      have hleft :
          (if
              (z.1.1 ≠ z.2.1 ∧ e.1.1 ≠ e.1.2 ∧
                z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
                z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
                ¬ mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1 z.2.1 e) then W z e else 0) = W z e := by
        simp [h01, h03, h10, h12, h43, h45, h02, h35, hnot]
      rw [hleft]
      rcases hcollision with h | h | h | h | h | h | h
      all_goals
        rw [ite_eq_left h]
        have h0 := hnonnegEq e.1.1 z.2.1
        have h1 := hnonnegEq e.1.1 e.2.2
        have h2 := hnonnegEq z.1.1 e.1.2
        have h3 := hnonnegEq z.1.1 e.2.2
        have h4 := hnonnegEq e.2.1 e.1.2
        have h5 := hnonnegEq e.2.1 z.2.1
        have h6 := hnonnegEq e.2.1 e.2.2
        linarith
    · simp only [hguard, ite_false]
      have h0 := hnonnegEq e.1.1 z.2.1
      have h1 := hnonnegEq e.1.1 e.2.2
      have h2 := hnonnegEq z.1.1 e.1.2
      have h3 := hnonnegEq z.1.1 e.2.2
      have h4 := hnonnegEq e.2.1 e.1.2
      have h5 := hnonnegEq e.2.1 z.2.1
      have h6 := hnonnegEq e.2.1 e.2.2
      linarith
  apply Finset.sum_le_sum
  intro z hz
  apply Finset.sum_le_sum
  intro e he
  exact hterm z e

end
end
end Games.FeigeKilian
