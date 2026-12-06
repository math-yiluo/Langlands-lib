module

public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpReduction
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LocalBirationalExtensions
public import StacksFrontier.AlgebraicGeometry.SemistableReduction.HigherDirectImageBoundedness
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
public import StacksFrontier.AlgebraicGeometry.Morphisms.ModificationProperties
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveOverAmpleBase
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Projectivity: elementary consequences of the H-form of Tag 0BCL -/

/-! ### The hypothesis standing for Tag 02NS -/

/-! ### Propositions for Tags 0AXF (1), 02KH, 0AB7 and Step 4 of Tag 0BG0 -/

open GlueingNearPoint in
/-- **The first conclusion of [Stacks, Tag 0AXF], as a proposition.**  For two modifications
`f : X ⟶ Spec(A)` and `g ≫ f : X' ⟶ Spec(A)` of the spectrum of a two-dimensional normal local
Nagata domain, with `X` and `X'` normal, the Leray sequence
`0 ⟶ H¹(X, 𝒪_X) ⟶ H¹(X', 𝒪_{X'}) ⟶ H⁰(X, R¹g_*𝒪_{X'}) ⟶ 0`
is exact.  Only the two consequences the source's proof uses are asked for: the first map is
injective, and if it is also surjective then `R¹g_*𝒪_{X'}` has no global sections.

Both follow from the exactness of that one sequence, so this is a weakening of the tag's first
conclusion, not a strengthening.  The tag's second and third conclusions are available here, as
`topologicalKrullDim_supp_rightDerived_one_pushforward_le_zero` and
`nonempty_generatingSections_rightDerived_one_pushforward` in the namespace
`AlgebraicGeometry.SemistableReduction.TwoModifications`; this proposition is proved, for a
two-dimensional base, as `AlgebraicGeometry.lerayFirstCohomologyExact_of_ringKrullDim_eq_two`. -/
public def LerayFirstCohomologyExact (A : Type u) [CommRing A] [IsDomain A] : Prop :=
  ∀ ⦃X X' : Scheme.{u}⦄ (f : X ⟶ Spec (.of A)) (g : X' ⟶ X), IsNormal X → IsNormal X' →
    IsModification f → IsModification (g ≫ f) →
      ∃ φ : firstCohomologyAsBaseModule X f →ₗ[A] firstCohomologyAsBaseModule X' (g ≫ f),
        Function.Injective φ ∧ (Function.Surjective φ →
          Subsingleton (((Scheme.Modules.pushforward g).rightDerived 1).obj
            (SheafOfModules.unit X'.ringCatSheaf)).sections)

/-- **[Stacks, Tag 02KH], flat base change for the first higher direct image, as a
proposition.**  If `g : X' ⟶ X` is proper and `Y` is its base change along the flat morphism
`Spec 𝒪_{X, x} ⟶ X`, then the vanishing of `R¹g_*𝒪_{X'}` forces the vanishing of
`H¹(Y, 𝒪_Y)`: flat base change identifies the stalk of `R¹g_*𝒪_{X'}` at `x` with
`H¹(Y, 𝒪_Y)`, the base `Spec 𝒪_{X, x}` being affine.

It is proved as `AlgebraicGeometry.flatBaseChangeFirstCohomologyVanishing`. -/
public def FlatBaseChangeFirstCohomologyVanishing : Prop :=
  ∀ ⦃X X' Y : Scheme.{u}⦄ (x : X) (g : X' ⟶ X) (p : Y ⟶ Spec (X.presheaf.stalk x))
    (q : Y ⟶ X'), IsPullback q p g (X.fromSpecStalk x) → IsProper g →
      IsZero (((Scheme.Modules.pushforward g).rightDerived 1).obj
        (SheafOfModules.unit X'.ringCatSheaf)) →
      IsZeroFirstStructureSheafCohomology Y

open GlueingNearPoint in
/-- **A normal modification of a two-dimensional normal local ring is an isomorphism over the
punctured spectrum, as a proposition.**  The punctured spectrum of such a ring is a
one-dimensional normal scheme, over which a proper birational morphism is an isomorphism by
[Stacks, Tag 0AB7] together with
`AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal`.  It is proved, for a
base of dimension at most two, as `AlgebraicGeometry.normalModificationIsIsoAwayFromClosedPoint`.

This is the isomorphism half of the hypothesis
`AlgebraicGeometry.ModificationIsFinitePresentationAway` of
`AlgebraicGeometry.definesRationalSingularity_stalk`, quantified over the base.  Its
finite-presentation half is not part of this proposition: a modification is of finite type over
the Noetherian base `Spec 𝒪_{X, x}`, hence of finite presentation, and that is proved below. -/
public def NormalModificationIsIsoAwayFromClosedPoint (A : Type u) [CommRing A]
    [IsDomain A] : Prop :=
  ∀ ⦃X : Scheme.{u}⦄ (f : X ⟶ Spec (.of A)), IsNormal X → IsModification f →
    ∀ (x : X) (hx : IsClosed ({x} : Set X)) (hint : IsIntegral (Spec (X.presheaf.stalk x))),
      letI := hint
      ∀ ⦃Y : Scheme.{u}⦄ (p : Y ⟶ Spec (X.presheaf.stalk x)), IsNormal Y → IsModification p →
        IsIso ((Over.pullback ((X.fromSpecStalk x) ⁻¹ᵁ puncturedOpen hx).ι).obj (Over.mk p)).hom

/-! ### Two elementary lemmas -/

/-- An injective map of modules of finite length onto a module of no greater length is
surjective. -/
public theorem surjective_of_injective_of_length_le {R : Type u} [Ring R] {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (φ : M →ₗ[R] N)
    (hφ : Function.Injective φ) (hfin : Module.length R M ≠ ⊤)
    (hle : Module.length R N ≤ Module.length R M) : Function.Surjective φ := by
  have hEq := Module.length_eq_add_of_exact φ (LinearMap.range φ).mkQ hφ
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range φ)
  have hzero : Module.length R (N ⧸ LinearMap.range φ) = 0 := by
    have h := hle
    rw [hEq] at h
    exact le_antisymm ((ENat.add_le_add_iff_left hfin).mp
      (show Module.length R M + Module.length R (N ⧸ LinearMap.range φ) ≤
        Module.length R M + 0 by simpa only [add_zero] using h)) zero_le
  have hss : Subsingleton (N ⧸ LinearMap.range φ) := Module.length_eq_zero_iff.mp hzero
  intro y
  have hy : (LinearMap.range φ).mkQ y = 0 := hss.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp hy

/-- A quasi-coherent module generated by global sections with no global sections is zero. -/
public theorem isZero_of_generatingSections_of_subsingleton_sections {X : Scheme.{u}}
    {M : SheafOfModules.{u} X.ringCatSheaf} (G : M.GeneratingSections)
    [Subsingleton M.sections] : IsZero M := by
  apply IsZero.of_epi_eq_zero G.π
  apply M.freeHomEquiv.injective
  funext i
  exact Subsingleton.elim _ _

/-- The situation of [Stacks, Tag 0AX8] attached to a modification of the spectrum of a
two-dimensional Noetherian normal local domain: the special fibre of a modification is a
Noetherian space, so its irreducible components are finite in number and can be enumerated. -/
public def vanishingSituationOfModification (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsNormalDomain A] (hdim : ringKrullDim A = 2) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (hf : IsModification f) : VanishingSituation.{u} :=
  letI := hf.isProper
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  letI : NoetherianSpace (f.fiber (IsLocalRing.closedPoint A)) :=
    (f.fiberHomeo _).isEmbedding.noetherianSpace
  letI : Fintype {Z : Set (f.fiber (IsLocalRing.closedPoint A)) //
      Z ∈ irreducibleComponents (f.fiber (IsLocalRing.closedPoint A))} :=
    (NoetherianSpace.finite_irreducibleComponents
      (α := f.fiber (IsLocalRing.closedPoint A))).fintype
  { A := A
    dimension_two := hdim
    X := X
    f := f
    modification := hf
    numberOfComponents := Fintype.card _
    components := (Fintype.equivFin _).symm }

/-! ### Tag 0B4P -/

end

end AlgebraicGeometry
