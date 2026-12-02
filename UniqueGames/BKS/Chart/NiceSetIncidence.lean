import Boolean.FiniteGroup.Cayley
import Grassmann.Graph.Hyperplane
import UniqueGames.AffinePatch.ProjectionCore
import UniqueGames.BKS.GrassmannTest.ChartIncidence
import UniqueGames.BKS.Chart.NiceSets
import Grassmann.Counting.GrCard

/-!
# Scratch: direct complement count for chart incidence

This unimported scratch module preserves the direct-complement proof route
superseded by `UniqueGames.BKS.GrassmannTest.IntervalDensity`.  Its compiled first theorem proves
the sharp constant-factor Grassmannian count; the subsequent interval proof
still has local dependent-subtype elaboration failures and is retained only
for possible future salvage.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Grassmann UniqueGames.DKKMS

open scoped BigOperators

/-- The binary Grassmannian has at most four times as many `p`-spaces as there
are graphs of linear maps from a `p`-space to a `d`-space.  The proof counts a
subspace together with a spanning coordinate tuple, injects those pairs into
all ambient tuples, and uses `spanFraction_ge_quarter` for the spanning-tuple
factor. -/
theorem grCard_le_four_mul_two_pow (p d : ℕ) :
    grCard (p + d) p ≤ 4 * 2 ^ (p * d) := by
  let V := Fin (p + d) → F2
  let E := Fin p → F2
  let SpanningTuple :=
    {v : Fin p → E // Submodule.span F2 (Set.range v) = ⊤}
  let basis (L : GrVertex p V) : Module.Basis (Fin p) F2 L :=
    Module.finBasisOfFinrankEq F2 L L.2
  let encode : GrVertex p V × SpanningTuple → (Fin p → V) :=
    fun x i => ((basis x.1).equivFun.symm (x.2.1 i) : V)
  have hspan (L : GrVertex p V) (v : SpanningTuple) :
      Submodule.span F2 (Set.range (encode (L, v))) = (L : Submodule F2 V) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      exact ((basis L).equivFun.symm (v.1 i)).2
    · intro x hx
      let xL : L.1 := ⟨x, hx⟩
      let φ : E →ₗ[F2] V := L.1.subtype.comp (basis L).equivFun.symm.toLinearMap
      have hxcoord : (basis L).equivFun xL ∈
          Submodule.span F2 (Set.range v.1) := by
        rw [v.2]
        exact Submodule.mem_top
      have hxmap : φ ((basis L).equivFun xL) ∈
          Submodule.map φ (Submodule.span F2 (Set.range v.1)) :=
        ⟨(basis L).equivFun xL, hxcoord, rfl⟩
      have hmaple : Submodule.map φ (Submodule.span F2 (Set.range v.1)) ≤
          Submodule.span F2 (Set.range (encode (L, v))) := by
        rw [Submodule.map_span]
        apply Submodule.span_mono
        rintro y ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      have := hmaple hxmap
      have hφx : φ ((basis L).equivFun xL) = x := by
        change (((basis L).equivFun.symm ((basis L).equivFun xL) : L.1) : V) = x
        rw [LinearEquiv.symm_apply_apply]
      rw [hφx] at this
      simpa [φ, encode] using this
  have hencode : Function.Injective encode := by
    rintro ⟨L, v⟩ ⟨K, w⟩ h
    have hLKval : (L : Submodule F2 V) = (K : Submodule F2 V) := by
      rw [← hspan L v, h, hspan K w]
    have hLK : L = K := Subtype.ext hLKval
    subst K
    have hv : v = w := by
      apply Subtype.ext
      funext i
      have hi := congrFun h i
      change (((basis L).equivFun.symm (v.1 i) : L.1) : V) =
        (((basis L).equivFun.symm (w.1 i) : L.1) : V) at hi
      have hiL : (basis L).equivFun.symm (v.1 i) =
          (basis L).equivFun.symm (w.1 i) := Subtype.ext hi
      exact (basis L).equivFun.symm.injective hiL
    subst w
    rfl
  have hcard := Nat.card_le_card_of_injective encode hencode
  have hcardV : Nat.card (Fin p → V) = 2 ^ ((p + d) * p) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    simp [V, Fintype.card_fin, pow_mul]
  have hcardGr : Nat.card (GrVertex p V) = grCard (p + d) p := by
    exact card_grVertex_eq_grCard (V := V) (by simp [V])
  have hcardSpan :
      Nat.card SpanningTuple =
        (Finset.univ.filter
          (fun v : Fin p → E => Submodule.span F2 (Set.range v) = ⊤)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hspanQuarter :
      (1 : ℝ) / 4 ≤ UniqueGames.ProjectionCore.spanFraction E p :=
    UniqueGames.ProjectionCore.spanFraction_ge_quarter E (by simp [E])
  have hspanCardReal :
      ((2 ^ (p * p) : ℕ) : ℝ) ≤ 4 * (Nat.card SpanningTuple : ℝ) := by
    rw [UniqueGames.ProjectionCore.spanFraction, ← hcardSpan] at hspanQuarter
    have hcardE : (Fintype.card E : ℝ) ^ p = ((2 ^ (p * p) : ℕ) : ℝ) := by
      simp [E, Fintype.card_fin, ← pow_mul]
    rw [hcardE] at hspanQuarter
    have hpowpos : (0 : ℝ) < ((2 ^ (p * p) : ℕ) : ℝ) := by positivity
    calc
      ((2 ^ (p * p) : ℕ) : ℝ)
          = 4 * (((1 : ℝ) / 4) * ((2 ^ (p * p) : ℕ) : ℝ)) := by ring
      _ ≤ 4 * ((Nat.card SpanningTuple : ℝ) /
          ((2 ^ (p * p) : ℕ) : ℝ) * ((2 ^ (p * p) : ℕ) : ℝ)) := by
        gcongr
      _ = 4 * (Nat.card SpanningTuple : ℝ) := by
        field_simp
  have hspanCard : 2 ^ (p * p) ≤ 4 * Nat.card SpanningTuple := by
    exact_mod_cast hspanCardReal
  have hcard' : grCard (p + d) p * Nat.card SpanningTuple ≤
      2 ^ ((p + d) * p) := by
    simpa only [Nat.card_prod, hcardGr, hcardV] using hcard
  have hmul : grCard (p + d) p * 2 ^ (p * p) ≤
      4 * 2 ^ ((p + d) * p) := by
    calc
      grCard (p + d) p * 2 ^ (p * p)
          ≤ grCard (p + d) p * (4 * Nat.card SpanningTuple) :=
            Nat.mul_le_mul_left _ hspanCard
      _ = 4 * (grCard (p + d) p * Nat.card SpanningTuple) := by ring
      _ ≤ 4 * 2 ^ ((p + d) * p) := Nat.mul_le_mul_left 4 hcard'
  have hexp : (p + d) * p = p * p + p * d := by ring
  have hmul' : grCard (p + d) p * 2 ^ (p * p) ≤
      (4 * 2 ^ (p * d)) * 2 ^ (p * p) := by
    calc
      grCard (p + d) p * 2 ^ (p * p) ≤
          4 * 2 ^ ((p + d) * p) := hmul
      _ = (4 * 2 ^ (p * d)) * 2 ^ (p * p) := by
        rw [hexp, pow_add]
        ring
  exact Nat.le_of_mul_le_mul_right hmul' (by positivity)

/-- **Decoder-side chart incidence.**  If a UniqueGames.BKS nice set is nonempty, then the
complete Grassmann interval cut out by its transported left and right
constraints has at most four times as many vertices as the nice set has
matrices.  Equivalently, at least one quarter of that interval lies in the
graph chart. -/
theorem card_grSlice_le_four_mul_card_niceCarrier {ell m : ℕ}
    (T : NiceSet ell m) (hT : Nonempty T.Carrier) :
    (grSlice ell (leftConstraintSpan T.left)
      (rightConstraintKernel T.right)).card ≤ 4 * Nat.card T.Carrier := by
  let A := leftConstraintSpan T.left
  let B := rightConstraintKernel T.right
  let M0 : T.Carrier := Classical.choice hT
  have hM0 : T.Holds M0.1 := M0.2
  let L0 : GrVertex ell (ChartAmbient ell m) := graphVertex M0.1
  have hM0interval := (NiceSet.Holds_iff T M0.1).mp hM0
  have hL0B : (L0 : Submodule F2 (ChartAmbient ell m)) ≤ B := by
    change graphSubmodule M0.1 ≤ B
    simpa [B] using hM0interval.1
  have hAL0 : A ≤ (L0 : Submodule F2 (ChartAmbient ell m)) := by
    change A ≤ graphSubmodule M0.1
    simpa [A] using hM0interval.2
  have hAB : A ≤ B := hAL0.trans hL0B
  let vertical : Submodule F2 (ChartAmbient ell m) :=
    LinearMap.ker (LinearMap.fst F2 (Fin ell → F2) (Fin m → F2))
  let K : Submodule F2 (ChartAmbient ell m) := B ⊓ vertical
  have hL0K : (L0 : Submodule F2 (ChartAmbient ell m)) ⊓ K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxL0, hxK⟩
    rcases hxL0 with ⟨y, hy⟩
    have hxfst : x.1 = 0 := by
      have := hxK.2
      simpa [vertical] using this
    have hyzero : y = 0 := by
      apply_fun Prod.fst at hy
      simpa [graphMap, hxfst] using hy
    subst y
    simpa using hy.symm
  have hL0supK : (L0 : Submodule F2 (ChartAmbient ell m)) ⊔ K = B := by
    apply le_antisymm
    · exact sup_le hL0B inf_le_left
    · intro x hxB
      let y : Fin ell → F2 := x.1
      let l : ChartAmbient ell m := graphMap M0.1 y
      have hlL0 : l ∈ (L0 : Submodule F2 (ChartAmbient ell m)) := ⟨y, rfl⟩
      have hlB : l ∈ B := hL0B hlL0
      have hxlK : x + l ∈ K := by
        refine ⟨B.add_mem hxB hlB, ?_⟩
        change x.1 + l.1 = 0
        simpa [l, y, graphMap] using add_self_eq_zero_of_f2 x.1
      have hlSup : l ∈ (L0 : Submodule F2 (ChartAmbient ell m)) ⊔ K :=
        (le_sup_left : (L0 : Submodule F2 (ChartAmbient ell m)) ≤
          (L0 : Submodule F2 (ChartAmbient ell m)) ⊔ K) hlL0
      have hxlSup : x + l ∈ (L0 : Submodule F2 (ChartAmbient ell m)) ⊔ K :=
        (le_sup_right : K ≤ (L0 : Submodule F2 (ChartAmbient ell m)) ⊔ K) hxlK
      have := Submodule.add_mem _ hxlSup hlSup
      simpa [add_assoc, add_self_eq_zero_of_f2] using this
  have hAfin : Module.finrank F2 A ≤ ell := by
    calc
      Module.finrank F2 A ≤ Module.finrank F2 L0.1 := Submodule.finrank_mono hAL0
      _ = ell := L0.2
  have hBell : ell ≤ Module.finrank F2 B := by
    calc
      ell = Module.finrank F2 L0.1 := L0.2.symm
      _ ≤ Module.finrank F2 B := Submodule.finrank_mono hL0B
  let a := Module.finrank F2 A
  let p := ell - a
  let d := Module.finrank F2 B - ell
  have hBdim : Module.finrank F2 B = ell + d := by
    omega
  have hKdim : Module.finrank F2 K = d := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (L0 : Submodule F2 (ChartAmbient ell m)) K
    rw [hL0supK, hL0K, finrank_bot, add_zero, L0.2, hBdim] at hdim
    omega
  let A0 : Submodule F2 L0.1 := Submodule.comap L0.1.subtype A
  have hA0dim : Module.finrank F2 A0 = a := by
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hAL0)
  have hQuotdim : Module.finrank F2 (L0.1 ⧸ A0) = p := by
    have hdim := A0.finrank_quotient_add_finrank
    have hL0dim : Module.finrank F2 L0.1 = ell := L0.2
    rw [hA0dim, hL0dim] at hdim
    omega
  let DSpace := (L0.1 ⧸ A0) →ₗ[F2] K
  let graphMapOf (D : DSpace) : L0.1 →ₗ[F2] ChartAmbient ell m :=
    L0.1.subtype + K.subtype.comp (D.comp A0.mkQ)
  have hgraphMapOf_apply (D : DSpace) (x : L0.1) :
      graphMapOf D x = (x : ChartAmbient ell m) + (D (A0.mkQ x) : K) := rfl
  have hgraphMapOf_injective (D : DSpace) : Function.Injective (graphMapOf D) := by
    intro x y hxy
    have hfst := congrArg Prod.fst hxy
    simp only [hgraphMapOf_apply] at hfst
    have hKfst (z : K) : (z.1 : ChartAmbient ell m).1 = 0 := by
      have := z.2.2
      simpa [vertical] using this
    simp only [Prod.fst_add] at hfst
    rw [hKfst, hKfst, add_zero, add_zero] at hfst
    apply (fullProjectionEquiv (L := L0) (by
      simpa [L0] using fullProjection_graphVertex M0.1)).injective
    simpa [fullProjectionEquiv_apply] using hfst
  let graphVertexOf (D : DSpace) : GrVertex ell (ChartAmbient ell m) :=
    ⟨LinearMap.range (graphMapOf D), by
      rw [← LinearEquiv.finrank_eq
        (LinearEquiv.ofInjective (graphMapOf D) (hgraphMapOf_injective D)), L0.2]⟩
  have hgraphVertexOf_le (D : DSpace) :
      (graphVertexOf D : Submodule F2 (ChartAmbient ell m)) ≤ B := by
    rintro _ ⟨x, rfl⟩
    rw [hgraphMapOf_apply]
    exact B.add_mem (hL0B x.2)
      ((inf_le_left : K ≤ B) (D (A0.mkQ x)).2)
  have hA_le_graphVertexOf (D : DSpace) :
      A ≤ (graphVertexOf D : Submodule F2 (ChartAmbient ell m)) := by
    intro x hxA
    let x0 : L0.1 := ⟨x, hAL0 hxA⟩
    have hxA0 : x0 ∈ A0 := hxA
    refine ⟨x0, ?_⟩
    rw [hgraphMapOf_apply]
    have hq : A0.mkQ x0 = 0 := (Submodule.Quotient.mk_eq_zero A0).mpr hxA0
    rw [hq, map_zero]
    simp [x0]
  have hgraphVertexOf_full (D : DSpace) : FullProjection (graphVertexOf D) := by
    rw [FullProjection]
    apply top_unique
    intro x _
    let x0 : L0.1 := (fullProjectionEquiv (L := L0) (by
      simpa [L0] using fullProjection_graphVertex M0.1)).symm x
    refine ⟨graphMapOf D x0, ⟨x0, rfl⟩, ?_⟩
    change ((graphMapOf D x0).1 : Fin ell → F2) = x
    rw [hgraphMapOf_apply]
    have hKfst : ((D (A0.mkQ x0) : K) : ChartAmbient ell m).1 = 0 := by
      have := (D (A0.mkQ x0)).2.2
      simpa [vertical] using this
    rw [Prod.fst_add, hKfst, add_zero]
    calc
      (x0.1 : ChartAmbient ell m).1 =
          fullProjectionEquiv (L := L0) (by
            simpa [L0] using fullProjection_graphVertex M0.1) x0 := by
        rw [fullProjectionEquiv_apply]
      _ = x := LinearEquiv.apply_symm_apply _ x
  have hgraphVertexOf_injective : Function.Injective graphVertexOf := by
    intro D E hDE
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := A0.mkQ_surjective q
    have hxmem : graphMapOf D x ∈
        (graphVertexOf E : Submodule F2 (ChartAmbient ell m)) := by
      rw [← hDE]
      exact ⟨x, rfl⟩
    rcases hxmem with ⟨y, hy⟩
    have hfst := congrArg Prod.fst hy
    simp only [hgraphMapOf_apply] at hfst
    have hKfst (z : K) : (z.1 : ChartAmbient ell m).1 = 0 := by
      have := z.2.2
      simpa [vertical] using this
    simp only [Prod.fst_add] at hfst
    rw [hKfst, hKfst, add_zero, add_zero] at hfst
    have hxy : x = y := by
      apply (fullProjectionEquiv (L := L0) (by
        simpa [L0] using fullProjection_graphVertex M0.1)).injective
      simpa [fullProjectionEquiv_apply] using hfst.symm
    subst y
    have htail := congrArg Prod.snd hy
    simp only [hgraphMapOf_apply] at htail
    apply Subtype.ext
    exact Prod.ext ((hKfst _).trans (hKfst _).symm) (add_left_cancel htail).symm
  let encode : DSpace → T.Carrier := fun D =>
    ⟨chartMatrix (hgraphVertexOf_full D), by
      rw [NiceSet.Holds_iff]
      have hchart : graphSubmodule (chartMatrix (hgraphVertexOf_full D)) =
          (graphVertexOf D : Submodule F2 (ChartAmbient ell m)) :=
        congrArg Subtype.val (graphVertex_chartMatrix (hgraphVertexOf_full D))
      rw [hchart]
      exact ⟨hgraphVertexOf_le D, hA_le_graphVertexOf D⟩⟩
  have hencode : Function.Injective encode := by
    intro D E hDE
    apply hgraphVertexOf_injective
    have hmatrix := congrArg Subtype.val hDE
    have hvertices := congrArg graphVertex hmatrix
    calc
      graphVertexOf D = graphVertex (chartMatrix (hgraphVertexOf_full D)) :=
        (graphVertex_chartMatrix (hgraphVertexOf_full D)).symm
      _ = graphVertex (chartMatrix (hgraphVertexOf_full E)) := by
        simpa [encode] using hvertices
      _ = graphVertexOf E := graphVertex_chartMatrix (hgraphVertexOf_full E)
  have hcardEncode : Nat.card DSpace ≤ Nat.card T.Carrier :=
    Nat.card_le_card_of_injective encode hencode
  have hcardD : Nat.card DSpace = 2 ^ (p * d) := by
    let b := Module.finBasis F2 (L0.1 ⧸ A0)
    let e : DSpace ≃ (Fin (Module.finrank F2 (L0.1 ⧸ A0)) → K) :=
      (b.constr F2 (M' := K)).toEquiv.symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Grassmann.card_eq_two_pow_finrank, hQuotdim, hKdim, ← pow_mul]
    rw [Nat.mul_comm d p]
  have hcardSlice :
      (grSlice ell A B).card = grCard (p + d) p := by
    have hcard := card_zoom_eq_grCard (ell := ell) (q := a) hAB rfl hAfin
    have htotal : Module.finrank F2 B - a = p + d := by omega
    simpa [zoom_eq_grSlice, p, a, htotal] using hcard
  rw [show leftConstraintSpan T.left = A from rfl,
    show rightConstraintKernel T.right = B from rfl, hcardSlice]
  calc
    grCard (p + d) p ≤ 4 * 2 ^ (p * d) := grCard_le_four_mul_two_pow p d
    _ = 4 * Nat.card DSpace := by rw [hcardD]
    _ ≤ 4 * Nat.card T.Carrier := Nat.mul_le_mul_left 4 hcardEncode

end UniqueGames.BKS
