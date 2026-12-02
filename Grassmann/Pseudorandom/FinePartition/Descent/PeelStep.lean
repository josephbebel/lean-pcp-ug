import Grassmann.Pseudorandom.FinePartition.Matched.Basis

/-!
# Lemma A.3: the single peel step

The direct-sum step iterated in the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006, Appendix A), in the product model
`P × Q`.  A block of graph vectors in `W` is *`P`-fresh* (resp. *`Q`-fresh*) when its first
(resp. second) coordinates are independent and span a subspace disjoint from the surviving
subspace `S`; peeling it gives `W = Span(block) ⊕ W'`.  The two versions are
`step_isInternalDirectSum` (`P`-fresh, graph vectors `p_i + σ(q)` as in the family A₈ of basis
(19)) and `stepSymm_isInternalDirectSum` (`Q`-fresh, graph vectors `q_j + σ(p)` as in the blocks
`B_k` of the family A₉).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

/-!
## The graph-lift / direct-sum step

The proof of Lemma A.3 builds its `Δ`/`Ω` normal form iteratively.
Each iteration peels off a block of graph vectors
`p_{t+1}+σ_{t+1}(q), …, p_d+σ_d(q) ∈ W` whose fresh `P`-coordinates are
independent and disjoint from the surviving `P`-subspace `S`, and shows that

  `W = W' ⊕ Span(graph vectors)`,    where `W' = W ⊓ (S ×ˢ Q)`.

This section proves that step as a direct-sum lemma in the product model `P × Q`.
-/

section LemmaA3Step

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]
variable {κ : Type x}

/--
The span of a graph family whose fresh `P`-coordinates are independent and
disjoint from `S` is disjoint from `W' = W ⊓ (S ×ˢ ⊤)` (anything in `W'` has its
first coordinate in `S`).
-/
theorem step_disjoint
    (S : Submodule K P) (gv : κ → P × Q)
    (hp_li : LinearIndependent K (fun k => (gv k).1))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).1))) S) :
    Disjoint (Submodule.span K (Set.range gv)) (S.prod (⊤ : Submodule K Q)) := by
  -- First projection is injective on `Span gv` (fresh coordinates independent).
  have hproj : LinearIndependent K ((LinearMap.fst K P Q) ∘ gv) := by
    have hfun : (LinearMap.fst K P Q) ∘ gv = fun k => (gv k).1 := by funext k; rfl
    rw [hfun]; exact hp_li
  have hker : Disjoint (Submodule.span K (Set.range gv))
      (LinearMap.ker (LinearMap.fst K P Q)) := Submodule.range_ker_disjoint hproj
  rw [disjoint_iff_inf_le]
  intro v hv
  obtain ⟨hvspan, hvprod⟩ := hv
  -- `v.1 ∈ Span(fresh) ⊓ S = ⊥`.
  have hv1span : v.1 ∈ Submodule.span K (Set.range (fun k => (gv k).1)) := by
    have hmap : (Submodule.span K (Set.range gv)).map (LinearMap.fst K P Q) =
        Submodule.span K (Set.range (fun k => (gv k).1)) := by
      rw [Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
    rw [← hmap]; exact ⟨v, hvspan, rfl⟩
  have hv1S : v.1 ∈ S := hvprod.1
  have hv1zero : v.1 = 0 := by
    rw [disjoint_iff_inf_le] at hdis
    have : v.1 ∈ (⊥ : Submodule K P) := hdis ⟨hv1span, hv1S⟩
    simpa using this
  have hvker : v ∈ LinearMap.ker (LinearMap.fst K P Q) := by
    simp [LinearMap.mem_ker, hv1zero]
  rw [disjoint_iff_inf_le] at hker
  exact hker ⟨hvspan, hvker⟩

/--
The graph family `gv` together with `W' = W ⊓ (S ×ˢ ⊤)` spans `W`, provided every
member of `W` has its first coordinate in `S ⊔ Span(fresh P-coordinates)` and
`gv k ∈ W`.
-/
theorem step_sup_eq
    (S : Submodule K P) (Wfull : Submodule K (P × Q)) (gv : κ → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hfst_cover : ∀ w ∈ Wfull,
      (w.1) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).1))) :
    Submodule.span K (Set.range gv) ⊔
        (Wfull ⊓ (S.prod (⊤ : Submodule K Q))) = Wfull ⊓
      (Submodule.span K (Set.range gv) ⊔ (S.prod (⊤ : Submodule K Q))) := by
  apply le_antisymm
  · apply sup_le
    · refine le_inf ?_ le_sup_left
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hgvW k
    · exact inf_le_inf (le_refl _) le_sup_right
  · rintro w ⟨hwW, hwSup⟩
    -- Cover `w.1` by `S` and `Span p`, lift the `Span p`-part to a graph element.
    have hcover := hfst_cover w hwW
    rw [Submodule.mem_sup] at hcover
    obtain ⟨s, hsS, p, hp, hsp⟩ := hcover
    -- `p ∈ Span (fst gv)`, so it lifts to `g ∈ Span gv` with first coordinate `p`.
    have hlift : ∃ g ∈ Submodule.span K (Set.range gv), g.1 = p := by
      have : p ∈ (Submodule.span K (Set.range gv)).map (LinearMap.fst K P Q) := by
        rw [Submodule.map_span]
        have : Submodule.span K ((LinearMap.fst K P Q) '' Set.range gv) =
            Submodule.span K (Set.range (fun k => (gv k).1)) := by
          congr 1
          ext z
          constructor
          · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
        rw [this]; exact hp
      obtain ⟨g, hg, hg1⟩ := this
      exact ⟨g, hg, hg1⟩
    obtain ⟨g, hgspan, hg1⟩ := hlift
    -- `w - g` has first coordinate `w.1 - p = s ∈ S`, and lies in `Wfull`.
    have hwgW : w - g ∈ Wfull :=
      Wfull.sub_mem hwW (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hgvW k) hgspan)
    have hwg_fst : (w - g).1 ∈ S := by
      have : (w - g).1 = s := by
        simp only [Prod.fst_sub, hg1]
        rw [← hsp]; abel
      rw [this]; exact hsS
    have hwgW' : w - g ∈ Wfull ⊓ (S.prod (⊤ : Submodule K Q)) :=
      ⟨hwgW, hwg_fst, trivial⟩
    have : w = g + (w - g) := by abel
    rw [this]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left hgspan) (Submodule.mem_sup_right hwgW')

/--
**Iteration step of Lemma A.3.**  Let `gv` be graph vectors `p_{t+1}+σ_{t+1}(q), …` in `Wfull`
whose fresh `P`-coordinates are independent and span a subspace disjoint from `S`, and suppose
every `w ∈ Wfull` has `w.1 ∈ S ⊔ Span(fresh P-coordinates)`.  Then with
`W' = Wfull ⊓ (S ×ˢ ⊤)`, `Span(gv)` and `W'` are disjoint and their join is `Wfull`, i.e.
`Wfull = Span(gv) ⊕ W'`.
-/
theorem step_isInternalDirectSum
    (S : Submodule K P) (Wfull : Submodule K (P × Q)) (gv : κ → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hp_li : LinearIndependent K (fun k => (gv k).1))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).1))) S)
    (hfst_cover : ∀ w ∈ Wfull,
      (w.1) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).1))) :
    Disjoint (Submodule.span K (Set.range gv))
        (Wfull ⊓ (S.prod (⊤ : Submodule K Q))) ∧
      Submodule.span K (Set.range gv) ⊔
          (Wfull ⊓ (S.prod (⊤ : Submodule K Q))) = Wfull := by
  refine ⟨?_, ?_⟩
  · -- Disjointness: `W' ≤ S ×ˢ ⊤`, and `Span gv` is disjoint from `S ×ˢ ⊤`.
    exact Disjoint.mono_right inf_le_right
      (step_disjoint (Q := Q) S gv hp_li hdis)
  · -- Join: the `sup_eq` step plus the fact that the join lies in `Wfull`.
    rw [step_sup_eq S Wfull gv hgvW hfst_cover]
    apply le_antisymm inf_le_left
    refine le_inf (le_refl _) ?_
    -- `Wfull ≤ Span gv ⊔ (S ×ˢ ⊤)`, via the graph-lift of the first coordinate.
    intro w hwW
    have hcover := hfst_cover w hwW
    rw [Submodule.mem_sup] at hcover
    obtain ⟨s, hsS, p, hp, hsp⟩ := hcover
    have hlift : ∃ g ∈ Submodule.span K (Set.range gv), g.1 = p := by
      have hpmem : p ∈ (Submodule.span K (Set.range gv)).map (LinearMap.fst K P Q) := by
        rw [Submodule.map_span]
        have hset : Submodule.span K ((LinearMap.fst K P Q) '' Set.range gv) =
            Submodule.span K (Set.range (fun k => (gv k).1)) := by
          congr 1
          ext z
          constructor
          · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
        rw [hset]; exact hp
      obtain ⟨g, hg, hg1⟩ := hpmem
      exact ⟨g, hg, hg1⟩
    obtain ⟨g, hgspan, hg1⟩ := hlift
    have hwg_fst : (w - g).1 ∈ S := by
      have heq : (w - g).1 = s := by
        simp only [Prod.fst_sub, hg1]; rw [← hsp]; abel
      rw [heq]; exact hsS
    have hwgprod : w - g ∈ S.prod (⊤ : Submodule K Q) := ⟨hwg_fst, trivial⟩
    have hsplit : w = g + (w - g) := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hgspan)
      (Submodule.mem_sup_right hwgprod)

end LemmaA3Step

/-!
## The symmetric (`Q`-fresh) step: the blocks `B_s`

The proof of Lemma A.3 alternates the roles of `P` and `Q`: after the
`Δ`-blocks are peeled (`step_isInternalDirectSum`), the blocks
`B_s = {q_j + σ(p_{Δ[s+1:m]})}` (which make up the family A₉ of (19)) are peeled by
the mirror of the previous section, with fresh `Q`-coordinates and residual in
`⊤ ×ˢ S`.  This section is the `Q`-fresh version of section `LemmaA3Step`.
-/

section LemmaA3StepSymm

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]
variable {κ : Type x}

/--
Symmetric (`Q`-fresh) form of `step_disjoint`: the span of a graph
family whose fresh `Q`-coordinates are independent and disjoint from `S` is
disjoint from `W' = W ⊓ (⊤ ×ˢ S)`.
-/
theorem stepSymm_disjoint
    (S : Submodule K Q) (gv : κ → P × Q)
    (hq_li : LinearIndependent K (fun k => (gv k).2))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).2))) S) :
    Disjoint (Submodule.span K (Set.range gv)) ((⊤ : Submodule K P).prod S) := by
  have hproj : LinearIndependent K ((LinearMap.snd K P Q) ∘ gv) := by
    have hfun : (LinearMap.snd K P Q) ∘ gv = fun k => (gv k).2 := by funext k; rfl
    rw [hfun]; exact hq_li
  have hker : Disjoint (Submodule.span K (Set.range gv))
      (LinearMap.ker (LinearMap.snd K P Q)) := Submodule.range_ker_disjoint hproj
  rw [disjoint_iff_inf_le]
  intro v hv
  obtain ⟨hvspan, hvprod⟩ := hv
  have hv2span : v.2 ∈ Submodule.span K (Set.range (fun k => (gv k).2)) := by
    have hmap : (Submodule.span K (Set.range gv)).map (LinearMap.snd K P Q) =
        Submodule.span K (Set.range (fun k => (gv k).2)) := by
      rw [Submodule.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
    rw [← hmap]; exact ⟨v, hvspan, rfl⟩
  have hv2S : v.2 ∈ S := hvprod.2
  have hv2zero : v.2 = 0 := by
    rw [disjoint_iff_inf_le] at hdis
    have : v.2 ∈ (⊥ : Submodule K Q) := hdis ⟨hv2span, hv2S⟩
    simpa using this
  have hvker : v ∈ LinearMap.ker (LinearMap.snd K P Q) := by
    simp [LinearMap.mem_ker, hv2zero]
  rw [disjoint_iff_inf_le] at hker
  exact hker ⟨hvspan, hvker⟩

/--
Symmetric (`Q`-fresh) form of `step_sup_eq`.
-/
theorem stepSymm_sup_eq
    (S : Submodule K Q) (Wfull : Submodule K (P × Q)) (gv : κ → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hsnd_cover : ∀ w ∈ Wfull,
      (w.2) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).2))) :
    Submodule.span K (Set.range gv) ⊔
        (Wfull ⊓ ((⊤ : Submodule K P).prod S)) = Wfull ⊓
      (Submodule.span K (Set.range gv) ⊔ ((⊤ : Submodule K P).prod S)) := by
  apply le_antisymm
  · apply sup_le
    · refine le_inf ?_ le_sup_left
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hgvW k
    · exact inf_le_inf (le_refl _) le_sup_right
  · rintro w ⟨hwW, _hwSup⟩
    have hcover := hsnd_cover w hwW
    rw [Submodule.mem_sup] at hcover
    obtain ⟨s, hsS, q, hq, hsq⟩ := hcover
    have hlift : ∃ g ∈ Submodule.span K (Set.range gv), g.2 = q := by
      have : q ∈ (Submodule.span K (Set.range gv)).map (LinearMap.snd K P Q) := by
        rw [Submodule.map_span]
        have hset : Submodule.span K ((LinearMap.snd K P Q) '' Set.range gv) =
            Submodule.span K (Set.range (fun k => (gv k).2)) := by
          congr 1
          ext z
          constructor
          · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
        rw [hset]; exact hq
      obtain ⟨g, hg, hg2⟩ := this
      exact ⟨g, hg, hg2⟩
    obtain ⟨g, hgspan, hg2⟩ := hlift
    have hwgW : w - g ∈ Wfull :=
      Wfull.sub_mem hwW (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hgvW k) hgspan)
    have hwg_snd : (w - g).2 ∈ S := by
      have : (w - g).2 = s := by
        simp only [Prod.snd_sub, hg2]
        rw [← hsq]; abel
      rw [this]; exact hsS
    have hwgW' : w - g ∈ Wfull ⊓ ((⊤ : Submodule K P).prod S) :=
      ⟨hwgW, trivial, hwg_snd⟩
    have : w = g + (w - g) := by abel
    rw [this]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left hgspan) (Submodule.mem_sup_right hwgW')

/--
**Symmetric (`Q`-fresh) iteration step of Lemma A.3.**  Mirror of
`step_isInternalDirectSum`: if `gv` are `B_s` graph vectors `q_j + σ(p)` in `Wfull` whose fresh
`Q`-coordinates are independent and span a subspace disjoint from `S`, and every `w ∈ Wfull` has
`w.2 ∈ S ⊔ Span(fresh Q-coordinates)`, then with `W' = Wfull ⊓ (⊤ ×ˢ S)`,
`Wfull = Span(gv) ⊕ W'` as an internal direct sum.
-/
theorem stepSymm_isInternalDirectSum
    (S : Submodule K Q) (Wfull : Submodule K (P × Q)) (gv : κ → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hq_li : LinearIndependent K (fun k => (gv k).2))
    (hdis : Disjoint (Submodule.span K (Set.range (fun k => (gv k).2))) S)
    (hsnd_cover : ∀ w ∈ Wfull,
      (w.2) ∈ S ⊔ Submodule.span K (Set.range (fun k => (gv k).2))) :
    Disjoint (Submodule.span K (Set.range gv))
        (Wfull ⊓ ((⊤ : Submodule K P).prod S)) ∧
      Submodule.span K (Set.range gv) ⊔
          (Wfull ⊓ ((⊤ : Submodule K P).prod S)) = Wfull := by
  refine ⟨?_, ?_⟩
  · exact Disjoint.mono_right inf_le_right
      (stepSymm_disjoint (P := P) S gv hq_li hdis)
  · rw [stepSymm_sup_eq S Wfull gv hgvW hsnd_cover]
    apply le_antisymm inf_le_left
    refine le_inf (le_refl _) ?_
    intro w hwW
    have hcover := hsnd_cover w hwW
    rw [Submodule.mem_sup] at hcover
    obtain ⟨s, hsS, q, hq, hsq⟩ := hcover
    have hlift : ∃ g ∈ Submodule.span K (Set.range gv), g.2 = q := by
      have hqmem : q ∈ (Submodule.span K (Set.range gv)).map (LinearMap.snd K P Q) := by
        rw [Submodule.map_span]
        have hset : Submodule.span K ((LinearMap.snd K P Q) '' Set.range gv) =
            Submodule.span K (Set.range (fun k => (gv k).2)) := by
          congr 1
          ext z
          constructor
          · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩; exact ⟨gv k, ⟨k, rfl⟩, rfl⟩
        rw [hset]; exact hq
      obtain ⟨g, hg, hg2⟩ := hqmem
      exact ⟨g, hg, hg2⟩
    obtain ⟨g, hgspan, hg2⟩ := hlift
    have hwg_snd : (w - g).2 ∈ S := by
      have heq : (w - g).2 = s := by
        simp only [Prod.snd_sub, hg2]; rw [← hsq]; abel
      rw [heq]; exact hsS
    have hwgprod : w - g ∈ (⊤ : Submodule K P).prod S := ⟨trivial, hwg_snd⟩
    have hsplit : w = g + (w - g) := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hgspan)
      (Submodule.mem_sup_right hwgprod)

end LemmaA3StepSymm

end FinePartition
end Grassmann.Pseudorandom
