import Langlands.TraceFormula.Ordinary.SplitProduct

/-! # Uniform scalar orbits at maximal standard parabolics -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5600

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

/-- The maximal standard parabolic indexed by all simple roots except `α`. -/
def omitRoot (α : Δ) : Idx := ⟨Δ \ {α.val}, Set.sdiff_subset⟩

/-- For each simple root, only a one-variable orbit bound at the corresponding
maximal parabolic is imposed. The section and the finite-dimensional space can
depend on the root but must work for all forms and all base points. -/
def MaximalRootOrbits (A : Set (H → ℂ)) : Prop :=
  ∀ α : Δ, ∃ d, IsRootSection fam α d ∧
    FiniteScalarAlong fam (omitRoot fam α) A (torusPoint fam ∘ d)

variable {fam} {Q : Langlands.Global.StandardIndex F G fam.i fam.ν}
  {A : Set (AdelicGroupPoints F G → ℂ)}
  {α : simpleRelativeRoots fam.i fam.ν} {d : ℝ → intrinsicSubgroup F fam.T}

omit [NumberField F] in
theorem omitRoot_lt_top (α : simpleRelativeRoots fam.i fam.ν) : omitRoot fam α < fam.top := by
  refine lt_of_le_not_ge (fam.le_top _) (fun h => ?_)
  exact (show α.val ∈ (omitRoot fam α).val from h α.property).2 rfl

theorem IsRootSection.along (hd : IsRootSection fam α d)
    (h : FiniteScalarOrbits fam Q (omitRoot fam α) A) :
    FiniteScalarAlong fam Q A (torusPoint fam ∘ d) := by
  have hh (r : ℝ) (β) (hβ : β ∈ (omitRoot fam α).val) :
      characterLog F fam.T.toGrp (d r) β = 0 := by
    let β' : Δ := ⟨β, hβ.1⟩
    have hne : β' ≠ α := fun he => hβ.2 (congrArg Subtype.val he)
    exact (hd r β').trans (ite_eq_right hne)
  choose a ha using fun r => exists_splitPoint_of_log_zero (omitRoot fam α) (d r) (hh r)
  have he : torusPoint fam ∘ d = splitPoint fam (omitRoot fam α) ∘ a :=
    funext fun r => (ha r).symm
  rw [he]
  exact FiniteScalarAlong.comp h a

theorem maximalRootOrbits_of_lists
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f)
    (h : ∀ α : Δ, ∃ b p, OrbitListAt fam (omitRoot fam α) A b p) :
    MaximalRootOrbits fam A := by
  intro α
  obtain ⟨d, hd⟩ := exists_rootSection fam α
  obtain ⟨b, p, hα⟩ := h α
  exact ⟨d, hd, hd.along (hα.finiteScalarOrbits le_rfl ha)⟩

theorem MaximalRootOrbits.maximal {b p : ℕ} (h : MaximalRootOrbits fam A)
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f)
    (ht : OrbitListAt fam fam.top A b p) (α : Δ) :
    ∃ k n, OrbitListAt fam (omitRoot fam α) A k n := by
  obtain ⟨d, hd, hα⟩ := h α
  have he : fam.top.val = insert α.val (omitRoot fam α).val := by
    change Δ = insert α.val (Δ \ {α.val})
    exact (Set.insert_sdiff_self_of_mem α.property).symm
  apply (finiteScalarOrbits_iff_orbitListAt ha).mp
  exact FiniteScalarOrbits.of_rootSection he (ht.finiteScalarOrbits (fam.le_top _) ha) hd hα

/-- Starting with the full group and the maximal parabolics, add one simple
root at a time to the Levi index in the descending induction. -/
theorem orbitLists_of_maximal {b p : ℕ}
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f)
    (ht : OrbitListAt fam fam.top A b p)
    (hm : ∀ α : Δ, ∃ k n, OrbitListAt fam (omitRoot fam α) A k n)
    (Q : Idx) : ∃ k n, OrbitListAt fam Q A k n := by
  have : Finite Idx := (Set.Finite.finite_subsets fam.finite_simpleRoots).to_subtype
  apply wellFounded_gt.induction Q
  intro J ih
  rcases (fam.le_top J).eq_or_lt with hJ | hJ
  · rw [hJ]
    exact ⟨b, p, ht⟩
  obtain ⟨a, haΔ, haJ⟩ := Set.not_subset.mp (show ¬ fam.top.val ⊆ J.val from hJ.not_ge)
  let α : Δ := ⟨a, haΔ⟩
  let R : Idx := ⟨insert a J.val, Set.insert_subset haΔ J.property⟩
  have hJR : J < R := lt_of_le_not_ge (Set.subset_insert a J.val)
    (fun h => haJ (h (Set.mem_insert a J.val)))
  have hJP : J ≤ omitRoot fam α := by
    intro β hβ
    exact ⟨J.property hβ, fun he => haJ ((show β = a from he) ▸ hβ)⟩
  obtain ⟨_, _, hr⟩ := ih R hJR
  obtain ⟨_, _, hp⟩ := hm α
  obtain ⟨d, hd⟩ := exists_rootSection fam α
  apply (finiteScalarOrbits_iff_orbitListAt ha).mp
  exact FiniteScalarOrbits.of_rootSection (R := R) rfl (hr.finiteScalarOrbits hJR.le ha) hd
    (hd.along (hp.finiteScalarOrbits hJP ha))

theorem MaximalRootOrbits.uniform {b p : ℕ} (h : MaximalRootOrbits fam A)
    (ha : ∀ φ ∈ A, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f)
    (ht : OrbitListAt fam fam.top A b p) : ∃ k n, ∀ J : Idx, OrbitListAt fam J A k n :=
  uniform_orbitLists (orbitLists_of_maximal ha ht (h.maximal ha ht))

variable (fam) (D : InductionData F G) {m : ℕ} (X : Fin m → smoothModel F D.d)

theorem ellipticForms_evaluated (U : OpenSubgroup Hf) (L : ℝ) :
    ∀ φ ∈ ellipticForms fam D X U L, ∃ f : ContinuousRationalFunctions F G, φ = evaluate F G f := by
  intro φ hφ
  obtain ⟨_, f, _, _, he, _⟩ := hφ.2.2
  exact ⟨f.val, he⟩

theorem properOrbitLists_iff_maximalRootOrbits : ProperOrbitLists fam D X ↔
    ∀ (U : OpenSubgroup Hf), IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
      MaximalRootOrbits fam (ellipticForms fam D X U L) := by
  constructor
  · intro h U hU L hL
    exact maximalRootOrbits_of_lists (ellipticForms_evaluated fam D X U L)
      (fun α => h U hU L hL _ (omitRoot_lt_top α))
  · intro h U hU L hL J _
    obtain ⟨k, n, hk⟩ := (h U hU L hL).uniform (ellipticForms_evaluated fam D X U L)
      (orbitListAt_top fam D X U L)
    exact ⟨k, n, hk J⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (hG : IsConnectedReductive G)

theorem residualConstantTerms_of_maximalRootOrbits
    (h : ∀ D : InductionData F G, IsParabolicIwasawaCompact F G
      (Standard.parabolicScheme i ν ∅) (Standard.parabolicHom i ν ∅) D.K →
      ∀ {n : ℕ} (Y : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
        AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) Y J →
        ∀ (U : OpenSubgroup Hf), IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
          let P := StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν
          MaximalRootOrbits P (ellipticForms P D Y U L)) : ResidualConstantTerms hG := by
  apply residualConstantTerms_of_properOrbitLists hi hν hG
  intro D hD n Y J hY
  exact (properOrbitLists_iff_maximalRootOrbits _ D Y).mpr (h D hD Y J hY)

end Langlands.TraceFormula.Ordinary
