import Langlands.Stabilization.TwistedElliptic.GeometricQuotientLift
import Langlands.Stabilization.TwistedElliptic.InnerImageCorrection
import Langlands.Stabilization.TwistedElliptic.CriterionHasse
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.Reductive.ConnectedFibreLocusFibres
import Langlands.Global.AdelicOpenImage

/-! # Lifting cocenter points and rational orbits -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

open GroupScheme Global Adelic InnerAbCore AdelicGroupPoints

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F]
  {D B H : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ B} {p : B ⟶ H}

omit [NumberField F] in
theorem kernel_iff (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ B.X) :
    (∃ y : U ⟶ D.X, y ≫ i.hom.hom = x) ↔ x ≫ p.hom.hom = 1 := by
  rw [← SubgroupFunctor.mem_range, ← hp.2.2.2, mem_range_kernelι_iff]

theorem wide_lift (hi : IsClosedSubgroup i)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hD : IsConnectedReductive D) (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    Function.Surjective (wideMap p) := by
  have := hB.isAffineHom
  have := hB.smooth
  have := hH.isAffineHom
  have := hH.smooth
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact p.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have : Smooth p.hom.hom.left := hp.smooth_of_smooth_kernel hrep hD.smooth
  have : Surjective p.hom.hom.left := hp.2.1
  have hk := hD.of_iso (hp.kernelIso hrep).symm
  have : GeometricallyConnected (kernel p).X.hom := by
    have := hk.smooth
    have := hk.isAffineHom
    exact (ConnectedFibreLocus.geometricallyConnected_iff_connectedSpace (kernel p)).mpr
      hk.connectedSpace
  have : GeometricallyConnected p.hom.hom.left :=
    geometricallyConnected_of_geometricallyConnected_kernel p
  exact fun x => CosetChart.lift_geometric p.hom.hom 1 x

omit [NumberField F] in
theorem geom_lift (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    Function.Surjective (GaloisH1.onPoints p) := by
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact p.hom.hom.left := inferInstance
  have := hp.2.1
  have := hp.2.2.1
  exact affinePointsTarget_surjective_of_isAlgClosed (AlgebraicClosure F) p

omit [NumberField F] in
theorem idCover (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hB : IsConnectedReductive B) : IsSimplyConnectedDerivedCover i (𝟙 D) := by
  refine ⟨hB, hi, hD.isSemisimple, hD, isCentralIsogeny_id _, ?_⟩
  intro A f hA hf
  have := hD.central_isogeny_isIso A f hA hf
  exact ⟨inv f, IsIso.inv_hom_id f, fun a ha => (cancel_mono f).mp (by rw [ha, IsIso.inv_hom_id])⟩

theorem wideMap_extend (p : B ⟶ H) (x : AdelicGroupPoints F B) :
    wideMap p (extend B x) = extend H (AdelicGroupPoints.map F B H p x) :=
  Category.assoc _ x p.hom.hom

theorem extend_rational (r : RationalGroupPoints F B) :
    diagonal B (Lie.affineMap B (Algebra.ofId F (AlgebraicClosure F)) r) =
      extend B (rational F B r) := by
  change Lie.affineMap B (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] GeomAdeles F)
      (Lie.affineMap B (Algebra.ofId F (AlgebraicClosure F)) r) =
    Lie.affineMap B (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)
      (Lie.affineMap B (Algebra.ofId F 𝔸[F]) r)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  exact congrArg (fun f => Lie.affineMap B f r) (Subsingleton.elim _ _)

theorem rational_iff (hB : IsConnectedReductive B) (x : AdelicGroupPoints F B) :
    x ∈ rationalSubgroup F B ↔ extend B x ∈ (diagonal B).range := by
  have := hB.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, extend_rational r⟩
  · rintro ⟨g, hg⟩
    exact Elliptic.exists_affineMap_ofId_eq_of_includeRight B
      (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F) x g hg.symm

theorem wide_kernel_iff (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (x : WidePoints B) : (∃ y : WidePoints D, wideMap i y = x) ↔ wideMap p x = 1 :=
  kernel_iff hp x

theorem wide_kernel (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (y : WidePoints D) : wideMap p (wideMap i y) = 1 :=
  (wide_kernel_iff hp _).mp ⟨y, rfl⟩

theorem orbit_lc (hB : IsConnectedReductive B) (x : WidePoints B) :
    IsLocallyConstant (fun σ => action B σ x) := by
  have := hB.isAffineHom
  have := hB.smooth
  obtain ⟨U, hu, hf⟩ := AdelicCoefficient.exists_open_fix B x
  exact AdelicCoefficient.isLocallyConstant_orbit _ x hu U.one_mem hf

theorem factor (hi : IsDerivedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (y : AdelicGroupPoints F H) :
    ∃ g : AdelicGroupPoints F B, y * (AdelicGroupPoints.map F B H p g)⁻¹ ∈ rationalSubgroup F H := by
  obtain ⟨x, hx⟩ := wide_lift hi.1 hp hD.isSemisimple.isConnectedReductive hB hH (extend H y)
  have : Mono i.hom.hom := hi.1.mono_overHom
  have hl (σ : Gal F) : ∃ t : WidePoints D, wideMap i t = x * (action B σ x)⁻¹ := by
    apply (wide_kernel_iff hp _).mpr
    rw [map_mul, map_inv, wideMap_action, hx, action_extend, mul_inv_cancel]
  choose m hm using hl
  have hloc : IsLocallyConstant m := by
    refine IsLocallyConstant.desc m (wideMap i) ?_ (InnerAbCore.wideMap_injective i)
    have he : wideMap i ∘ m = (fun a : WidePoints B => x * a⁻¹) ∘
        (fun σ => action B σ x) := funext hm
    rw [he]
    exact (orbit_lc hB x).comp _
  have hcross (σ τ : Gal F) : m (σ * τ) = m σ * action D σ (m τ) := by
    apply InnerAbCore.wideMap_injective i
    rw [map_mul, wideMap_action, hm, hm, hm, map_mul (action B σ), map_inv, map_mul (action B)]
    change x * (action B σ (action B τ x))⁻¹ = _
    group
  obtain ⟨v, a, g, he, _⟩ := InnerImage.correction (idCover hi hD hB) m hloc hcross x
    (by rw [Category.id_comp]; exact hm)
  rw [Category.id_comp] at he
  have he' := congrArg (wideMap p) he
  rw [map_mul, wide_kernel hp, one_mul, hx, map_mul, InnerAbCore.wideMap_diagonal,
    wideMap_extend] at he'
  refine ⟨g, (rational_iff hH _).mpr ⟨GaloisH1.onPoints p a, ?_⟩⟩
  rw [map_mul, map_inv, he', mul_inv_cancel_right]

theorem rational_comap (hi : IsClosedSubgroup i)
    (hD : IsConnectedReductive D) (hB : IsConnectedReductive B)
    (t : AdelicGroupPoints F D) (ht : AdelicGroupPoints.map F D B i t ∈ rationalSubgroup F B) :
    t ∈ rationalSubgroup F D := by
  apply (rational_iff hD _).mpr
  apply RationalGeometric.diagonal_of_map hi
  rw [wideMap_extend]
  exact (rational_iff hB _).mp ht

theorem rational_lift (hi : IsClosedSubgroup i) (hD : IsSimplyConnected D)
    (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (g : AdelicGroupPoints F B)
    (hg : AdelicGroupPoints.map F B H p g ∈ rationalSubgroup F H) :
    ∃ b ∈ rationalSubgroup F B, AdelicGroupPoints.map F B H p b = AdelicGroupPoints.map F B H p g := by
  obtain ⟨a, ha⟩ := (rational_iff hH _).mp hg
  obtain ⟨b, hb⟩ := geom_lift hp hB hH a
  have hk : wideMap p (diagonal B b * (extend B g)⁻¹) = 1 := by
    rw [map_mul, map_inv, InnerAbCore.wideMap_diagonal, hb, ha, wideMap_extend, mul_inv_cancel]
  obtain ⟨t, ht⟩ := (wide_kernel_iff hp _).mpr hk
  have hd (σ : Gal F) : t * (action D σ t)⁻¹ ∈ (diagonal D).range := by
    apply RationalGeometric.diagonal_of_map hi
    rw [map_mul, map_inv, wideMap_action, ht, map_mul, map_inv, action_extend, action_diagonal]
    refine ⟨b * (Lie.affineMap B σ.toAlgHom b)⁻¹, ?_⟩
    rw [map_mul, map_inv]
    group
  obtain ⟨c, d, rfl⟩ := simplyConnected_diagonal_mul_extend hD t hd
  refine ⟨AdelicGroupPoints.map F D B i d * g, ?_, ?_⟩
  · rw [map_mul, InnerAbCore.wideMap_diagonal, wideMap_extend] at ht
    refine (rational_iff hB _).mpr ⟨(GaloisH1.onPoints i c)⁻¹ * b, ?_⟩
    rw [map_mul, map_inv, map_mul, mul_inv_eq_iff_eq_mul.mp ht.symm]
    group
  · have hi' : AdelicGroupPoints.map F B H p (AdelicGroupPoints.map F D B i d) = 1 :=
      (kernel_iff hp _).mp ⟨d, rfl⟩
    rw [map_mul, hi', one_mul]

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
