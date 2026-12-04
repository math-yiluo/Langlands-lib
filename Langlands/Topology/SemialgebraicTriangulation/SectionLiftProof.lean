import Langlands.Topology.SemialgebraicTriangulation.SectionLift
import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Injective
import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Surjective

/-! # Lifting a triangulation through ordered continuous sections: the proof

This file proves `Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement`.

The hypotheses on the sections are bundled as section data `D`. The map
`D.liftMap` from the realization of the lifted complex `D.liftComplex` to `|L| × ℝ` is
continuous and injective, maps every open simplex of the lifted complex into one cell
(`SectionData.sign_liftMap_eq`), and its image contains every point between the first and
the last section (`SectionData.exists_liftMap_eq`). A compact union of cells lies between
the first and the last section (`SectionData.mem_Icc_of_mem`), and a closed union of cells
contains the closed simplex of every face of the lifted complex whose open simplex it
meets (`SectionData.mem_sFaces`). The faces whose closed simplices are mapped into `S`
therefore form a subcomplex whose realization, relabelled by a finite ordinal, maps
continuously and bijectively onto `S`; compactness makes this map a homeomorphism. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open AbstractSimplicialComplex

namespace SectionLift

namespace SectionData

variable {m : ℕ} (D : SectionData m)

/-- The hypothesis that `S` is a union of cells over the open simplices of `L`. -/
def IsCellUnion (S : Set (D.L.FiniteRealization × ℝ)) : Prop :=
  ∀ τ ∈ D.L, ∀ x y : D.L.FiniteRealization, positiveCoordinates x.1 = τ →
    positiveCoordinates y.1 = τ → ∀ s t : ℝ,
      (∀ j, SignType.sign (s - D.ζ τ j x) = SignType.sign (t - D.ζ τ j y)) →
      ((x, s) ∈ S ↔ (y, t) ∈ S)

variable {D}

/-- A compact union of cells lies over the open simplices carrying at least one section,
between the first and the last section. -/
theorem mem_Icc_of_mem {S : Set (D.L.FiniteRealization × ℝ)} (hS : IsCompact S)
    (hcell : D.IsCellUnion S) {x : D.L.FiniteRealization} {t : ℝ} (hxt : (x, t) ∈ S) :
    0 < D.l (positiveCoordinates x.1) ∧
      t ∈ Set.Icc (D.Z (positiveCoordinates x.1) 0 x)
        (D.Z (positiveCoordinates x.1) (D.l (positiveCoordinates x.1) - 1) x) := by
  set ρ := positiveCoordinates x.1 with hρdef
  have hρ : ρ ∈ D.L := x.2.2.2
  have hx : x ∈ openSimplex D.L ρ := hρdef.symm
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hmove : ∀ t' : ℝ,
      (∀ j, SignType.sign (t - D.ζ ρ j x) = SignType.sign (t' - D.ζ ρ j x)) → |t'| ≤ B := by
    intro t' h
    have := hB _ ((hcell ρ hρ x x hρdef.symm hρdef.symm t t' h).1 hxt)
    rwa [Real.norm_eq_abs] at this
  by_cases hn : 0 < D.l ρ
  swap
  · exfalso
    have h1 := hmove (B + 1) fun j => absurd j.2 (by omega)
    have h2 := le_abs_self (B + 1)
    linarith
  refine ⟨hn, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := hmove (min t (-B - 1)) fun j => by
      have hj : D.ζ ρ ⟨0, hn⟩ x ≤ D.ζ ρ j x :=
        (D.mono ρ hρ x hx).monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
      rw [D.Z_of_lt hn] at hlt
      have h3 := min_le_left t (-B - 1)
      rw [sign_neg (by linarith), sign_neg (by linarith)]
    have h2 := neg_abs_le (min t (-B - 1))
    have h3 := min_le_right t (-B - 1)
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have hl : D.l ρ - 1 < D.l ρ := by omega
    have h1 := hmove (max t (B + 1)) fun j => by
      have hj : D.ζ ρ j x ≤ D.ζ ρ ⟨D.l ρ - 1, hl⟩ x :=
        (D.mono ρ hρ x hx).monotone (Fin.le_iff_val_le_val.2 (by have := j.2; simp; omega))
      rw [D.Z_of_lt hl] at hlt
      have h3 := le_max_left t (B + 1)
      rw [sign_pos (by linarith), sign_pos (by linarith)]
    have h2 := le_abs_self (max t (B + 1))
    have h3 := le_max_right t (B + 1)
    linarith

/-- If a union of cells contains the image of a point of the lifted complex, it contains
the image of every point with the same support. -/
theorem liftMap_mem_of_cell {S : Set (D.L.FiniteRealization × ℝ)} (hcell : D.IsCellUnion S)
    {μ μ' : D.liftComplex.FiniteRealization}
    (hs : positiveCoordinates μ.1 = positiveCoordinates μ'.1) (h : D.liftMap μ ∈ S) :
    D.liftMap μ' ∈ S := by
  obtain ⟨hρ', hsign⟩ := D.sign_liftMap_eq hs
  have hρ : positiveCoordinates (D.projVec μ.1) ∈ D.L := (D.proj μ).2.2.2
  exact (hcell _ hρ (D.liftMap μ).1 (D.liftMap μ').1 rfl hρ' (D.liftMap μ).2
    (D.liftMap μ').2 hsign).1 h

variable (D)

/-- The faces of the lifted complex whose closed simplices are mapped into `S`. -/
def sFaces (S : Set (D.L.FiniteRealization × ℝ)) : Set (Finset D.LiftVertex) :=
  {σ | σ ∈ D.liftComplex ∧ ∀ μ : D.liftComplex.FiniteRealization,
    positiveCoordinates μ.1 ⊆ σ → D.liftMap μ ∈ S}

theorem sFaces_lower (S : Set (D.L.FiniteRealization × ℝ)) :
    ∀ σ ∈ D.sFaces S, ∀ σ', σ' ⊆ σ → σ'.Nonempty → σ' ∈ D.sFaces S :=
  fun _ hσ _ hσ' hne => ⟨D.liftComplex.isRelLowerSet_faces.mem_of_le hσ.1 hσ' hne,
    fun μ hμ => hσ.2 μ (hμ.trans hσ')⟩

theorem sFaces_nonempty (S : Set (D.L.FiniteRealization × ℝ)) :
    ∀ σ ∈ D.sFaces S, σ.Nonempty :=
  fun _ hσ => (D.liftComplex.isRelLowerSet_faces hσ.1).1

variable {D}

/-- If a closed union of cells contains the image of a point of the lifted complex, it
contains the image of the closed simplex of its support. -/
theorem mem_sFaces {S : Set (D.L.FiniteRealization × ℝ)} (hSc : IsClosed S)
    (hcell : D.IsCellUnion S) (μ : D.liftComplex.FiniteRealization) (h : D.liftMap μ ∈ S) :
    positiveCoordinates μ.1 ∈ D.sFaces S := by
  refine ⟨μ.2.2.2, fun μ' hμ' => ?_⟩
  have hcl : μ' ∈ closure (openSimplex D.liftComplex (positiveCoordinates μ.1)) :=
    mem_closure_openSimplex D.liftComplex μ.2.2.2 μ' hμ'
  have hsub : openSimplex D.liftComplex (positiveCoordinates μ.1) ⊆ D.liftMap ⁻¹' S :=
    fun μ'' hμ'' => liftMap_mem_of_cell hcell (Eq.symm hμ'') h
  exact closure_minimal hsub (hSc.preimage D.continuous_liftMap) hcl

/-- The statement in terms of section data: a compact union of cells is homeomorphic to
the realization of a finite simplicial complex on a finite ordinal, each open simplex of
which is mapped into one cell. -/
theorem exists_triangulation {S : Set (D.L.FiniteRealization × ℝ)} (hS : IsCompact S)
    (hcell : D.IsCellUnion S) :
    ∃ (N : ℕ) (K : AbstractSimplicialComplex (Fin N)) (h : K.FiniteRealization ≃ₜ S),
      ∀ σ ∈ K, ∃ τ : Finset (Fin m), ∀ y y' : K.FiniteRealization,
        positiveCoordinates y.1 = σ → positiveCoordinates y'.1 = σ →
        positiveCoordinates (h y).1.1.1 = τ ∧
        ∀ j : Fin (D.l τ), SignType.sign ((h y).1.2 - D.ζ τ j (h y).1.1) =
          SignType.sign ((h y').1.2 - D.ζ τ j (h y').1.1) := by
  have hSc : IsClosed S := hS.isClosed
  obtain ⟨N, K, g, hgc, hgi, hgmem, hgsurj, hgsupp⟩ :=
    exists_relabel (D.sFaces S) (D.sFaces_lower S) (D.sFaces_nonempty S)
  let ι : K.FiniteRealization → D.liftComplex.FiniteRealization := fun y =>
    ⟨g y, (hgmem y).1, (hgmem y).2.1, (hgmem y).2.2.1⟩
  have hιc : Continuous ι := hgc.subtype_mk _
  have hιS : ∀ y, D.liftMap (ι y) ∈ S := fun y => (hgmem y).2.2.2 (ι y) subset_rfl
  let φ : K.FiniteRealization → S := fun y => ⟨D.liftMap (ι y), hιS y⟩
  have hφc : Continuous φ := (D.continuous_liftMap.comp hιc).subtype_mk _
  have hφi : Function.Injective φ := fun y y' hyy' =>
    hgi (congrArg Subtype.val (D.liftMap_injective (congrArg Subtype.val hyy')))
  have hφs : Function.Surjective φ := by
    rintro ⟨⟨x, t⟩, hxt⟩
    obtain ⟨hn, ht⟩ := mem_Icc_of_mem hS hcell hxt
    obtain ⟨μ, hμ⟩ := D.exists_liftMap_eq x hn ht
    have hμS : D.liftMap μ ∈ S := hμ ▸ hxt
    obtain ⟨y, hy⟩ := hgsurj μ.1 μ.2.1 μ.2.2.1 (mem_sFaces hSc hcell μ hμS)
    have hιy : ι y = μ := Subtype.ext hy
    refine ⟨y, Subtype.ext ?_⟩
    change D.liftMap (ι y) = (x, t)
    rw [hιy, hμ]
  let h : K.FiniteRealization ≃ₜ S :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩)
  have hh : ∀ y, (h y).1 = D.liftMap (ι y) := fun _ => rfl
  refine ⟨N, K, h, fun σ hσ => ?_⟩
  obtain ⟨y₀, hy₀⟩ := openSimplex_nonempty K hσ
  refine ⟨positiveCoordinates (D.projVec (g y₀)), fun y y' hy hy' => ?_⟩
  have key : ∀ z : K.FiniteRealization, positiveCoordinates z.1 = σ →
      positiveCoordinates (D.projVec (ι z).1) = positiveCoordinates (D.projVec (ι y₀).1) ∧
        ∀ i : Fin (D.l (positiveCoordinates (D.projVec (ι y₀).1))),
          SignType.sign ((D.liftMap (ι y₀)).2 -
              D.ζ (positiveCoordinates (D.projVec (ι y₀).1)) i (D.liftMap (ι y₀)).1) =
            SignType.sign ((D.liftMap (ι z)).2 -
              D.ζ (positiveCoordinates (D.projVec (ι y₀).1)) i (D.liftMap (ι z)).1) :=
    fun z hz => D.sign_liftMap_eq (hgsupp y₀ z ((show positiveCoordinates y₀.1 = σ from hy₀).trans
      hz.symm))
  rw [hh y, hh y']
  exact ⟨(key y hy).1, fun j => ((key y hy).2 j).symm.trans ((key y' hy').2 j)⟩

end SectionData

end SectionLift

open SectionLift in
/-- Lifting a triangulation through ordered continuous sections: a compact union of graphs
and bands of strictly ordered sections over the open simplices of a finite simplicial complex
is homeomorphic to the realization of a finite simplicial complex, each open simplex of which
is mapped into one graph or band. -/
theorem sectionLiftTriangulation : SectionLiftTriangulationStatement := by
  intro m L l ζ S hcont hmono hrestr hsep hS hcell
  let D : SectionData m :=
    { L := L
      l := l
      ζ := ζ
      cont := hcont
      mono := hmono
      restrict := hrestr
      sep := fun τ hτ j k hjk => by
        obtain ⟨v, hv, H⟩ := hsep τ hτ j k hjk
        exact ⟨v, hv, H _ (vertexPoint_val L v)⟩ }
  exact D.exists_triangulation (S := S) hS hcell

end Langlands.Topology.SemialgebraicTriangulation
