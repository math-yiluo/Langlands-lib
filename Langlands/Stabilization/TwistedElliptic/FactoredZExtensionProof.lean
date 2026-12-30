import Langlands.Stabilization.TwistedElliptic.FactoredZExtension
import Langlands.GroupScheme.ZExtensionExistenceProof
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.Rational.LeviAmbientTransport
import Langlands.GroupScheme.Rational.PolynomialNormImage
import Langlands.GroupScheme.Reductive.ReductiveSimpleFactorDecompositionReduction
import Langlands.GroupScheme.Reductive.SimpleFactorPresentation
import Langlands.GroupScheme.Torus.BoundedExponentSubgroup
import Langlands.GroupScheme.Torus.FiniteImage
import Langlands.GroupScheme.Torus.Multiplication
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Mathlib.NumberTheory.NumberField.Basic

/-! # Factoring a central isogeny through a z-extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k]
  {G H C D : GroupScheme (Spec (CommRingCat.of k))}
  {B R : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Multiplication by a positive integer on a torus is a central isogeny,
including when the characteristic divides the integer. -/
private theorem torus_power_isCentralIsogeny (hB : IsTorus B.toGrp) {n : ℕ} (hn : 0 < n) :
    IsCentralIsogeny (multiplication B.toGrp (n : ℤ)) := by
  let f := multiplication B.toGrp (n : ℤ)
  have hBr := hB.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom B.toGrp.X.hom := hBr.isAffineHom
  have : Smooth B.toGrp.X.hom := hBr.smooth
  have : IsSeparated B.toGrp.X.hom := inferInstance
  have : IsFinite (GroupScheme.kernel f).X.hom := by
    refine hB.isRelativeTorus.isMultiplicativeType.isFinite_closedSubgroup_of_uniformPower
      (kernelι f) (inferInstanceAs (IsClosedImmersion (kernelι f).hom.hom.left)) n hn ?_
    intro T x
    have hx := (mem_range_kernelι_iff f (x ≫ (kernelι f).hom.hom)).mp
      (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
    change (x ≫ (kernelι f).hom.hom) ≫ (multiplication B.toGrp (n : ℤ)).hom.hom = 1 at hx
    rw [points_multiplication, zpow_natCast] at hx
    apply (cancel_mono (kernelι f).hom.hom).mp
    rw [MonObj.pow_comp, MonObj.one_comp]
    exact hx
  have hfs := hB.flat_and_surjective_multiplication (n := (n : ℤ)) (by exact_mod_cast hn.ne')
  have : Flat f.hom.hom.left := hfs.1
  have : Surjective f.hom.hom.left := hfs.2
  have : IsFinite f.hom.hom.left := isFinite_of_finite_kernel f
  have : IsLocallyNoetherian B.toGrp.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian B.toGrp.X.hom
  change IsCentralIsogeny f
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, ?_⟩
  intro U x V a y
  exact mul_comm _ _

/-- The schematic image of a central torus under a flat surjection is a closed
central torus. Keep the surjective torus map for the isogeny section. -/
private theorem central_torus_image (hG : IsConnectedReductive G)
    (p : H ⟶ G) [Flat p.hom.hom.left] [Surjective p.hom.hom.left]
    (i : R.toGrp ⟶ H) (hi : IsCentral i) (hR : IsTorus R.toGrp) :
    ∃ (B : CommGroupScheme (Spec (CommRingCat.of k))) (j : B.toGrp ⟶ G) (q : R.toGrp ⟶ B.toGrp),
      IsTorus B.toGrp ∧ IsClosedSubgroup j ∧ IsCentral j ∧
      Surjective q.hom.hom.left ∧ q ≫ j = i ≫ p := by
  have hRr := hR.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom R.toGrp.X.hom := hRr.isAffineHom
  have : Smooth R.toGrp.X.hom := hRr.smooth
  have : ConnectedSpace R.toGrp.X.left := hRr.connectedSpace
  have : GeometricallyIntegral R.toGrp.X.hom :=
    smoothConnectedAffineGeometry.1 k R.toGrp inferInstance inferInstance inferInstance
  let f := i ≫ p
  have hB := hR.isTorus_schematicImage f
  let B : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { SchematicImage.image f with comm := hB.isCommMonObj }
  have := HomImage.flat_projection f
  have := HomImage.surjective_projection f
  refine ⟨B, SchematicImage.inclusion f, SchematicImage.projection f, hB,
    HomImage.isClosedSubgroup_inclusion f, ?_, inferInstance, SchematicImage.projection_inclusion f⟩
  apply IsCentral.of_flat_surjective_precomp (SchematicImage.projection f)
  rw [SchematicImage.projection_inclusion]
  exact hi.comp_flat_surjective p

/-- Multiplication by the image torus and the derived group is a central
isogeny. Surjectivity descends from the product in the source. -/
private theorem image_product_isCentralIsogeny (hG : IsConnectedReductive G)
    (p : H ⟶ G) [Surjective p.hom.hom.left]
    (i : R.toGrp ⟶ H) (c : C ⟶ H)
    (hs : Function.Surjective (subgroupProductMap i c).left)
    (j : B.toGrp ⟶ G) (hj : IsCentral j) (hj' : IsClosedSubgroup j)
    (d : D ⟶ G) (hd : IsDerivedSubgroup d)
    (q : R.toGrp ⟶ B.toGrp) (g : C ⟶ D) (hq : q ≫ j = i ≫ p) (hg : g ≫ d = c ≫ p) :
    IsCentralIsogeny (commutingSubgroupMultiplicationHom j d (hj.commute_values d)) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : Mono d.hom.hom := hd.isRepresentedBy.1
  have hsurj : Surjective (subgroupMultiplication j d).left := by
    apply surjective_subgroupMultiplication_of_factors j d (i ≫ p) (c ≫ p) q g hq hg
    rw [subgroupMultiplication_postcomp, Over.comp_left]
    intro x
    obtain ⟨y, rfl⟩ := (inferInstance : Surjective p.hom.hom.left).surj x
    obtain ⟨w, hw⟩ := hs y
    exact ⟨w, by rw [Scheme.Hom.comp_apply, show (subgroupMultiplication i c).left w = y from hw]⟩
  exact isCentralIsogeny_commutingSubgroupMultiplicationHom_of_finite_kernel
    j d hj' hd.1 (hj.commute_values d) hsurj
    (kernel_commutingSubgroupMultiplicationHom_isFinite_of_right_finiteCenter
      j d (hj.commute_values d) hj' (derivedSubgroupSemisimple k G D d hG hd).hasFiniteCenter)

/-- The separate lifts on the central and derived factors give the claimed
factorization on their product. -/
private theorem lift_product (p : H ⟶ G) (i : R.toGrp ⟶ H) (hi : IsCentral i)
    (c : C ⟶ H) (hC : IsSimplyConnected C) (j : B.toGrp ⟶ G) (hj : IsCentral j)
    (d : D ⟶ G) (hm : IsCentralIsogeny (commutingSubgroupMultiplicationHom j d
      (hj.commute_values d)))
    (f : B.toGrp ⟶ B.toGrp) (hf : IsCentralIsogeny f) (g : C ⟶ D) (hg : IsCentralIsogeny g)
    (s : B.toGrp ⟶ R.toGrp) (hs : (s ≫ i) ≫ p = f ≫ j) (hc : c ≫ p = g ≫ d) :
    ∃ (m : B.toGrp ⊗ C ⟶ G) (r : B.toGrp ⊗ C ⟶ H), IsCentralIsogeny m ∧ r ≫ p = m := by
  have hgen := ReductiveSimpleFactorDecomposition.tensor_center_mul_derived
    (Z := B.toGrp) (fun _ x y => mul_comm x y) (semisimplePerfect k C hC.isSemisimple)
  have hfg := SimpleFactor.IsCentralIsogeny.tensorHom hf hg
  have hcomp := ReductiveSimpleFactorDecomposition.isCentralIsogeny_comp_of_center_mul_derived
    hgen hfg hm
  refine ⟨_, commutingSubgroupMultiplicationHom (s ≫ i) c ((hi.comp s).commute_values c),
    hcomp, ?_⟩
  apply Grp.hom_ext
  change subgroupMultiplication (s ≫ i) c ≫ p.hom.hom =
    (f.hom.hom ⊗ₘ g.hom.hom) ≫ subgroupMultiplication j d
  rw [← subgroupMultiplication_postcomp, hs, hc]
  simp only [subgroupMultiplication, MonObj.comp_mul, tensorHom_fst_assoc,
    tensorHom_snd_assoc, Grp.comp_hom_hom]

/-- Every z-extension admits a factorization of a central isogeny. -/
theorem zExtensionFactorization : ZExtensionFactorizationStatement.{u} := by
  intro k _ G z
  have hG := z.isZExtension.target_reductive
  have hH := z.isZExtension.source_reductive
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : Flat z.p.hom.hom.left := z.isZExtension.quotient.1
  have : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  have hp : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, z.isZExtension.quotient.2.2.2]
    exact (isCentral_iff_range_le_center z.i).mp z.isZExtension.central
  obtain ⟨C, c, hc, hC⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability k G
  let g := hc.map hd z.p
  have hg : IsCentralIsogeny g := hc.isCentralIsogeny_map hd z.p hH hG hp
  have hgd : g ≫ d = c ≫ z.p := hc.map_comp hd z.p
  obtain ⟨R, i, _, _, hR, _, hi, hsurj⟩ := reductiveCentralTorusSurjectivity k z.H C c hH hc
  obtain ⟨B, j, q, hB, hj', hj, hq, hqj⟩ := central_torus_image hG z.p i hi hR
  have hm := image_product_isCentralIsogeny hG z.p i c hsurj j hj hj' d hd q g hqj hgd
  obtain ⟨n, hn, s, hs⟩ := torusSurjectionIsogenySection k R B hR hB q hq
  have hsi : (s ≫ i) ≫ z.p = multiplication B.toGrp (n : ℤ) ≫ j := by
    rw [Category.assoc, ← hqj, ← Category.assoc, hs]
  obtain ⟨m, r, h, hr⟩ := lift_product z.p i hi c hC j hj d hm _
    (torus_power_isCentralIsogeny hB hn) g hg s hsi hgd.symm
  exact ⟨B.toGrp ⊗ C, m, r, h, hr⟩

/-- A connected reductive number field group has a z-extension through which
a central isogeny factors. -/
theorem exists_factored_zExtension {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) :
    ∃ (z : ZExtension G) (A : GroupScheme (Spec (CommRingCat.of F))) (m : A ⟶ G) (r : A ⟶ z.H),
      IsCentralIsogeny m ∧ r ≫ z.p = m := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  exact ⟨z, zExtensionFactorization z⟩

end Langlands.Stabilization.TwistedElliptic.HasseFinite
