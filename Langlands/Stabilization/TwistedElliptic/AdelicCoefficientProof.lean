import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Lie.AffineCoordinates

/-! # Discreteness of the adelic coefficient actions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology
open scoped TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace AdelicCoefficient

/-- An orbit map is locally constant once an open set containing the identity
fixes the point. -/
theorem isLocallyConstant_orbit {Γ X : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [MulOneClass X] (α : Γ →* Monoid.End X) (x : X)
    {H : Set Γ} (hH : IsOpen H) (h1 : (1 : Γ) ∈ H) (hx : ∀ σ ∈ H, α σ x = x) :
    IsLocallyConstant fun σ => α σ x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ₀
  have hc : ContinuousAt (fun τ : Γ => σ₀⁻¹ * τ) σ₀ :=
    (continuous_const.mul continuous_id).continuousAt
  have hmem : H ∈ 𝓝 (σ₀⁻¹ * σ₀) := by
    rw [inv_mul_cancel]
    exact hH.mem_nhds h1
  filter_upwards [hc.preimage_mem_nhds hmem] with τ hτ
  have hτ' : τ = σ₀ * (σ₀⁻¹ * τ) := by group
  change α τ x = α σ₀ x
  rw [hτ', map_mul, Monoid.End.coe_mul, Function.comp_apply, hx _ hτ]

/-- Every element of `F̄ ⊗ 𝔸_F` is fixed by the Galois elements fixing a finite
set of algebraic numbers. -/
theorem exists_finset_sigma {F : Type u} [Field F] [NumberField F] (y : GeomAdeles F) :
    ∃ S : Finset (AlgebraicClosure F),
      ∀ σ : Gal F, (∀ a ∈ S, σ a = a) → Adelic.sigma σ y = y := by
  classical
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨{a}, fun σ hσ => ?_⟩
    change σ a ⊗ₜ[F] b = a ⊗ₜ[F] b
    rw [hσ a (Finset.mem_singleton_self a)]
  | add y z hy hz =>
    obtain ⟨S, hS⟩ := hy
    obtain ⟨T, hT⟩ := hz
    refine ⟨S ∪ T, fun σ hσ => ?_⟩
    rw [map_add, hS σ (fun a ha => hσ a (Finset.mem_union_left _ ha)),
      hT σ (fun a ha => hσ a (Finset.mem_union_right _ ha))]

/-- A finitely generated coordinate algebra for an affine group scheme of finite type. -/
theorem coordinateAlgebra_finiteType {F : Type u} [Field F]
    (T : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] :
    Algebra.FiniteType F (Lie.coordinateAlgebra T) := by
  have hw : (Lie.coordinateIso T).hom.left ≫ T.X.hom =
      ((algSpec (CommRingCat.of F)).obj (op (Lie.coordinateAlgebra T))).hom :=
    Over.w (Lie.coordinateIso T).hom
  have h : LocallyOfFiniteType ((Lie.coordinateIso T).hom.left ≫ T.X.hom) := inferInstance
  have h' : LocallyOfFiniteType
      ((algSpec (CommRingCat.of F)).obj (op (Lie.coordinateAlgebra T))).hom := hw ▸ h
  have h'' : (algebraMap F (Lie.coordinateAlgebra T)).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap F (Lie.coordinateAlgebra T)))).mp h'
  exact RingHom.finiteType_algebraMap.mp h''

/-- A geometric adelic point of an affine group scheme of finite type is fixed
by an open subgroup of the Galois group. -/
theorem exists_open_fix {F : Type u} [Field F] [NumberField F]
    (T : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    (x : Lie.AffinePoints T (GeomAdeles F)) :
    ∃ H : Subgroup (Gal F), IsOpen (H : Set (Gal F)) ∧
      ∀ σ ∈ H, Adelic.action T σ x = x := by
  classical
  have hft := coordinateAlgebra_finiteType T
  obtain ⟨s, hs⟩ := hft.out
  let φ := Lie.pointCoordinates T x
  choose S hS using fun y : GeomAdeles F => exists_finset_sigma y
  let U : Finset (AlgebraicClosure F) := s.biUnion fun g => S (φ g)
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (U : Set (AlgebraicClosure F))
  have hE : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun σ hσ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  apply (Lie.pointCoordinates T).injective
  change Lie.pointCoordinates T (Lie.affineMap T (Adelic.sigma σ) x) = φ
  rw [Lie.pointCoordinates_naturality]
  refine AlgHom.ext_of_adjoin_eq_top hs fun g hg => ?_
  change Adelic.sigma σ (φ g) = φ g
  refine hS (φ g) σ fun a ha => hσ a ?_
  apply IntermediateField.subset_adjoin
  exact Finset.mem_biUnion.2 ⟨g, hg, ha⟩

/-- Galois orbit maps on the geometric adelic points of a torus are locally constant. -/
theorem isLocallyConstant_points {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (x : Adelic.Points T (GeomAdeles F)) :
    IsLocallyConstant fun σ => Adelic.action T.toGrp σ x := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  obtain ⟨H, hH, hx⟩ := exists_open_fix T.toGrp x
  exact isLocallyConstant_orbit _ x hH H.one_mem hx

/-- Galois orbit maps on the adelic classes of a torus are locally constant. -/
theorem isLocallyConstant_classes {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (x : Adelic.Classes T) :
    IsLocallyConstant fun σ => Adelic.classAction T σ x := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  induction x using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨H, hH, hx⟩ := exists_open_fix T.toGrp x
    refine isLocallyConstant_orbit _ _ hH H.one_mem fun σ hσ => ?_
    change Adelic.proj T (Adelic.action T.toGrp σ x) = Adelic.proj T x
    rw [hx σ hσ]

end AdelicCoefficient

open AdelicCoefficient

/-- The Galois orbit maps on all terms of the geometric adelic and adelic-class
complexes of three tori, and of the ambient complex of a torus resolution, are
locally constant. -/
theorem adelicCoefficient : AdelicCoefficientStatement.{u} := by
  intro F _ _
  refine ⟨fun D => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, fun R => ⟨?_, ?_, ?_⟩⟩
  · exact isLocallyConstant_points D.A D.torusA
  · exact isLocallyConstant_points D.B D.torusB
  · exact isLocallyConstant_points D.C D.torusC
  · exact isLocallyConstant_classes D.A D.torusA
  · exact isLocallyConstant_classes D.B D.torusB
  · exact isLocallyConstant_classes D.C D.torusC
  · exact fun x => IsLocallyConstant.of_constant _ fun _ _ =>
      Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · exact isLocallyConstant_points R.Tsc R.maxTsc.1
  · exact isLocallyConstant_points R.T R.maxT.1

end Langlands.Stabilization.TwistedElliptic
