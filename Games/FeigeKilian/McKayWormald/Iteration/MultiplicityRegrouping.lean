import Games.FeigeKilian.McKayWormald.Iteration.EdgeCountRegrouping

/-!
# McKay--Wormald: multiplicity-factor regrouping

This file regroups the denominator factors `μ_{H_l}(e) + 1` of the mixed switching chain, keeping
the occurrence type (a loop vertex or an unordered non-loop cell) explicit. Each occurrence
raises the multiplicity of its own cell by one and leaves the others unchanged
(`mckayWormaldPrescribedEdgeMultigraph_cellMultiplicity_unit`); hence along the canonical list
of `J` the product is `∏ f, μ_{H+J}(f)^[μ_J(f)]` over all cells `f`
(`mckayWormaldMultiplicityFactorProduct_canonical_eq_cell_descFactorial`), the multiplicity
product in the denominators of McKay's Theorems 3.3 and 3.6.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

noncomputable instance mckayWormaldPrescribedEdgeFintype (n : ℕ) :
    Fintype (mckayWormaldPrescribedEdge n) := by
  unfold mckayWormaldPrescribedEdge
  infer_instance

/-- The cell of a prescribed occurrence as an ordered pair: `(i, i)` for a loop, and `(u, v)` with
`u < v` for a non-loop cell. -/
def mckayWormaldPrescribedEdgeCellEndpoints {n : ℕ}
    (e : mckayWormaldPrescribedEdge n) : Fin n × Fin n :=
  match e with
  | Sum.inl i => (i, i)
  | Sum.inr e => (e.1.1, e.1.2)

/-- The multiplicity in `H` of the cell of a prescribed occurrence. -/
def mckayWormaldPrescribedEdgeCellMultiplicity {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (e : mckayWormaldPrescribedEdge n) : ℕ :=
  H.multiplicity (mckayWormaldPrescribedEdgeCellEndpoints e).1
    (mckayWormaldPrescribedEdgeCellEndpoints e).2

theorem mckayWormaldPrescribedEdgeMultigraph_cellMultiplicity_unit {n : ℕ}
    (e f : mckayWormaldPrescribedEdge n) :
    mckayWormaldPrescribedEdgeCellMultiplicity
        (mckayWormaldPrescribedEdgeMultigraph e) f =
      if e = f then 1 else 0 := by
  cases e with
  | inl i =>
      cases f with
      | inl j =>
          by_cases h : j = i
          · subst j
            simp [mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints,
              mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge]
            rfl
          · have h' : i ≠ j := by
              intro hij
              exact h hij.symm
            simp [mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints,
              mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge, h]
            intro hsum
            cases hsum
            exact h' rfl
      | inr q =>
          simp [mckayWormaldPrescribedEdgeCellMultiplicity,
            mckayWormaldPrescribedEdgeCellEndpoints,
            mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge]
          intro h1 h2
          exact (ne_of_lt q.2) (h1.trans h2.symm)
  | inr p =>
      cases f with
      | inl i =>
          simp [mckayWormaldPrescribedEdgeCellMultiplicity,
            mckayWormaldPrescribedEdgeCellEndpoints,
            mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge]
          constructor
          · intro h1 h2
            exact (ne_of_lt p.2) (h1.symm.trans h2)
          · intro h1 h2
            exact (ne_of_lt p.2) (h2.symm.trans h1)
      | inr q =>
          by_cases hpq : p = q
          · subst q
            simp [mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints,
              mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge]
            rfl
          · have hne : ¬ ((q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) ∨
                (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1)) := by
              intro h
              rcases h with h | h
              · apply hpq
                apply Subtype.ext
                apply Prod.ext
                · exact h.1.symm
                · exact h.2.symm
              · have hqp : q.1.2 < q.1.1 := by
                  simpa [h.1, h.2] using p.2
                exact (lt_asymm q.2 hqp)
            have hsum : ¬
                (Sum.inr p : mckayWormaldPrescribedEdge n) = Sum.inr q := by
              intro h
              cases h
              exact hpq rfl
            simp [mckayWormaldPrescribedEdgeCellMultiplicity,
              mckayWormaldPrescribedEdgeCellEndpoints,
              mckayWormaldPrescribedEdgeMultigraph, closeSwitchingSingleEdge,
              hne]
            exact hsum

theorem mckayWormaldEdgeFold_cellMultiplicity_count {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n))
    (f : mckayWormaldPrescribedEdge n) :
    mckayWormaldPrescribedEdgeCellMultiplicity
        (mckayWormaldEdgeFold H l) f =
      mckayWormaldPrescribedEdgeCellMultiplicity H f + l.count f := by
  induction l generalizing H with
  | nil =>
      simp [mckayWormaldEdgeFold, mckayWormaldPrescribedEdgeCellMultiplicity]
  | cons e es ih =>
      change mckayWormaldPrescribedEdgeCellMultiplicity
          (mckayWormaldEdgeFold
            (mckayWormaldMultigraphAdd H
              (mckayWormaldPrescribedEdgeMultigraph e)) es) f = _
      rw [ih]
      rw [List.count_cons]
      simp only [beq_iff_eq]
      simp only [mckayWormaldPrescribedEdgeCellMultiplicity,
        mckayWormaldMultigraphAdd]
      have hunit :
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity
              (mckayWormaldPrescribedEdgeCellEndpoints f).1
              (mckayWormaldPrescribedEdgeCellEndpoints f).2 =
            if e = f then 1 else 0 := by
        simpa [mckayWormaldPrescribedEdgeCellMultiplicity] using
          mckayWormaldPrescribedEdgeMultigraph_cellMultiplicity_unit e f
      rw [hunit]
      omega

/-- The product of the multiplicity factors `μ_{H_l}(e) + 1` over the suffix list, where `H_l` is
`H` with the occurrences of `pre` and those of the suffix already passed added. -/
def mckayWormaldMultiplicityFactorProduct {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (pre : List (mckayWormaldPrescribedEdge n)) :
    List (mckayWormaldPrescribedEdge n) → ℕ
  | [] => 1
  | e :: es =>
      (mckayWormaldPrescribedEdgeCellMultiplicity
        (mckayWormaldEdgeFold H pre) e + 1) *
        mckayWormaldMultiplicityFactorProduct H (pre ++ [e]) es

theorem mckayWormaldMultiplicityFactorProduct_eq_cell_descFactorial {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (pre es : List (mckayWormaldPrescribedEdge n)) :
    mckayWormaldMultiplicityFactorProduct H pre es =
      ∏ f : mckayWormaldPrescribedEdge n,
        (mckayWormaldPrescribedEdgeCellMultiplicity
          (mckayWormaldEdgeFold H (pre ++ es)) f).descFactorial
          (es.count f) := by
  induction es generalizing pre with
  | nil =>
      simp [mckayWormaldMultiplicityFactorProduct]
  | cons e es ih =>
      rw [mckayWormaldMultiplicityFactorProduct, ih]
      have happend :
          pre ++ [e] ++ es = pre ++ (e :: es) := by
        simp [List.append_assoc]
      rw [happend]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton e _ (by simp)]
      conv_rhs =>
        rw [Finset.prod_eq_mul_prod_sdiff_singleton e _ (by simp)]
      have hfinal :
          mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H (pre ++ e :: es)) e =
            mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H pre) e + (es.count e + 1) := by
        have hpre := mckayWormaldEdgeFold_cellMultiplicity_count H pre e
        have hfull :=
          mckayWormaldEdgeFold_cellMultiplicity_count H (pre ++ (e :: es)) e
        calc
          mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H (pre ++ e :: es)) e =
              mckayWormaldPrescribedEdgeCellMultiplicity H e +
                (pre ++ (e :: es)).count e := hfull
          _ = (mckayWormaldPrescribedEdgeCellMultiplicity H e + pre.count e) +
                (e :: es).count e := by
                rw [List.count_append]
                ac_rfl
          _ = mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H pre) e + (es.count e + 1) := by
                rw [← hpre]
                simp only [List.count_cons, beq_iff_eq, ite_true]
      have hfactor :
          (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H pre) e + 1) *
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
              (es.count e) =
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
              ((e :: es).count e) := by
        rw [List.count_cons]
        simp only [beq_iff_eq, ite_true]
        rw [Nat.descFactorial_succ]
        have hsub :
            mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H (pre ++ e :: es)) e - es.count e =
              mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H pre) e + 1 := by
          rw [hfinal]
          omega
        rw [hsub]
      calc
        (mckayWormaldPrescribedEdgeCellMultiplicity
            (mckayWormaldEdgeFold H pre) e + 1) *
            ((mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
                (es.count e) *
              ∏ x ∈ Finset.univ \ {e},
                (mckayWormaldPrescribedEdgeCellMultiplicity
                  (mckayWormaldEdgeFold H (pre ++ e :: es)) x).descFactorial
                  (es.count x)) =
          ((mckayWormaldPrescribedEdgeCellMultiplicity
            (mckayWormaldEdgeFold H pre) e + 1) *
            (mckayWormaldPrescribedEdgeCellMultiplicity
              (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
                (es.count e)) *
              ∏ x ∈ Finset.univ \ {e},
                (mckayWormaldPrescribedEdgeCellMultiplicity
                  (mckayWormaldEdgeFold H (pre ++ e :: es)) x).descFactorial
                  (es.count x) := by
            ac_rfl
        _ =
          (mckayWormaldPrescribedEdgeCellMultiplicity
            (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
              ((e :: es).count e) *
            ∏ x ∈ Finset.univ \ {e},
              (mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H (pre ++ e :: es)) x).descFactorial
                (es.count x) := by
            rw [hfactor]
        _ =
          (mckayWormaldPrescribedEdgeCellMultiplicity
            (mckayWormaldEdgeFold H (pre ++ e :: es)) e).descFactorial
              ((e :: es).count e) *
            ∏ x ∈ Finset.univ \ {e},
              (mckayWormaldPrescribedEdgeCellMultiplicity
                (mckayWormaldEdgeFold H (pre ++ e :: es)) x).descFactorial
                ((e :: es).count x) := by
            congr 1
            apply Finset.prod_congr rfl
            intro x hx
            have hxe : x ≠ e := by
              have hx' := (Finset.mem_sdiff.mp hx).2
              intro h
              exact hx' (by simp [h])
            have hex : e ≠ x := hxe.symm
            simp [hex]

theorem mckayWormaldCanonicalRawEdgeList_loop_count {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) (i : Fin n) :
    List.count (mckayWormaldRawLoopOccurrence i)
        (mckayWormaldCanonicalRawEdgeList J) =
      J.multiplicity i i := by
  unfold mckayWormaldCanonicalRawEdgeList
  rw [List.count_append]
  rw [List.count_flatMap, List.count_flatMap]
  simp [Function.comp_def, List.count_replicate, beq_iff_eq]
  have hloop :
      (∑ x : Fin n,
        if mckayWormaldRawLoopOccurrence x = mckayWormaldRawLoopOccurrence i
        then J.multiplicity x x else 0) = J.multiplicity i i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      rw [ite_eq_right]
      intro h
      apply hbi
      cases h
      rfl
    · simp
  have hnonloop :
      (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
        if mckayWormaldRawNonloopOccurrence x =
            mckayWormaldRawLoopOccurrence i
        then J.multiplicity x.1.1 x.1.2 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [ite_eq_right]
    intro h
    cases h
  rw [hloop, hnonloop]
  simp

theorem mckayWormaldCanonicalRawEdgeList_nonloop_count {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n))
    (q : {uv : Fin n × Fin n // uv.1 < uv.2}) :
    List.count (mckayWormaldRawNonloopOccurrence q)
        (mckayWormaldCanonicalRawEdgeList J) =
      J.multiplicity q.1.1 q.1.2 := by
  unfold mckayWormaldCanonicalRawEdgeList
  rw [List.count_append]
  rw [List.count_flatMap, List.count_flatMap]
  simp [Function.comp_def, List.count_replicate, beq_iff_eq]
  have hloop :
      (∑ x : Fin n,
        if mckayWormaldRawLoopOccurrence x =
            mckayWormaldRawNonloopOccurrence q
        then J.multiplicity x x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [ite_eq_right]
    intro h
    cases h
  have hnonloop :
      (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
        if mckayWormaldRawNonloopOccurrence x =
            mckayWormaldRawNonloopOccurrence q
        then J.multiplicity x.1.1 x.1.2 else 0) =
      J.multiplicity q.1.1 q.1.2 := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro b hb hne
      rw [ite_eq_right]
      intro h
      apply hne
      cases h
      rfl
    · simp
  rw [hloop, hnonloop]
  simp

theorem mckayWormaldRawToPrescribed_injective {n : ℕ} :
    Function.Injective (@mckayWormaldRawToPrescribed n) := by
  intro a b h
  cases a with
  | inl i =>
      cases b with
      | inl j =>
          cases h
          rfl
      | inr q =>
          cases h
  | inr p =>
      cases b with
      | inl i =>
          cases h
      | inr q =>
          change
            (Sum.inr (⟨p.1, p.2⟩ :
              {uv : Fin n × Fin n // uv.1 < uv.2}) :
              mckayWormaldPrescribedEdge n) =
            Sum.inr (⟨q.1, q.2⟩ :
              {uv : Fin n × Fin n // uv.1 < uv.2}) at h
          have hpq : p = q := by
            apply Subtype.ext
            exact congrArg Subtype.val (Sum.inr.inj h)
          exact congrArg Sum.inr hpq

theorem mckayWormaldCanonicalEdgeList_count {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n))
    (e : mckayWormaldPrescribedEdge n) :
    List.count e (mckayWormaldCanonicalEdgeList J) =
      mckayWormaldPrescribedEdgeCellMultiplicity J e := by
  cases e with
  | inl i =>
      unfold mckayWormaldCanonicalEdgeList
      have hi := List.count_map_of_injective
        (mckayWormaldCanonicalRawEdgeList J)
        mckayWormaldRawToPrescribed mckayWormaldRawToPrescribed_injective
        (mckayWormaldRawLoopOccurrence i)
      have hmap :
          mckayWormaldRawToPrescribed (mckayWormaldRawLoopOccurrence i) =
            (Sum.inl i : mckayWormaldPrescribedEdge n) := by
        rfl
      rw [hmap] at hi
      rw [hi]
      simp [mckayWormaldPrescribedEdgeCellMultiplicity,
        mckayWormaldPrescribedEdgeCellEndpoints]
      exact mckayWormaldCanonicalRawEdgeList_loop_count J i
  | inr q =>
      unfold mckayWormaldCanonicalEdgeList
      let qr : {uv : Fin n × Fin n // uv.1 < uv.2} := ⟨q.1, q.2⟩
      have hraw := List.count_map_of_injective
        (mckayWormaldCanonicalRawEdgeList J)
        mckayWormaldRawToPrescribed mckayWormaldRawToPrescribed_injective
        (mckayWormaldRawNonloopOccurrence qr)
      have hmap :
          mckayWormaldRawToPrescribed (mckayWormaldRawNonloopOccurrence qr) =
            (Sum.inr q : mckayWormaldPrescribedEdge n) := by
        apply congrArg Sum.inr
        apply Subtype.ext
        rfl
      rw [hmap] at hraw
      rw [hraw]
      simp [mckayWormaldPrescribedEdgeCellMultiplicity,
        mckayWormaldPrescribedEdgeCellEndpoints]
      exact mckayWormaldCanonicalRawEdgeList_nonloop_count J qr

/-- Along the canonical list of `J`, the multiplicity product is `∏ f, μ_{H+J}(f)^[μ_J(f)]`, the
product over all cells `f` of the falling factorials of McKay's Theorems 3.3 and 3.6. -/
theorem mckayWormaldMultiplicityFactorProduct_canonical_eq_cell_descFactorial
    {n : ℕ} (H J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldMultiplicityFactorProduct H []
        (mckayWormaldCanonicalEdgeList J) =
      ∏ f : mckayWormaldPrescribedEdge n,
        (mckayWormaldPrescribedEdgeCellMultiplicity
          (mckayWormaldMultigraphAdd H J) f).descFactorial
          (mckayWormaldPrescribedEdgeCellMultiplicity J f) := by
  rw [mckayWormaldMultiplicityFactorProduct_eq_cell_descFactorial]
  simp only [List.nil_append]
  rw [mckayWormaldEdgeFold_canonical_eq_add]
  apply Finset.prod_congr rfl
  intro f hf
  rw [mckayWormaldCanonicalEdgeList_count]

end
end
end Games.FeigeKilian
