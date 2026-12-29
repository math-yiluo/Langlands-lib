import Langlands.Stabilization.TwistedElliptic.ShaLocal
import Langlands.Stabilization.TwistedElliptic.AdelicSection
import Langlands.Shimura.PEL.HarrisKottwitzAdelicTransporterPoints
import Langlands.GroupScheme.Rational.NumberFieldTorsorHasseReduction
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation

/-! # The adelic localization kernel and the torsor Hasse kernel -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.ShaOne

open GroupScheme Global Endoscopy Adelic GroupScheme.GaloisCocycle
open GroupScheme.NumberFieldHasseKernelGaloisLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private abbrev testMap {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op

omit [NumberField F] in
private theorem testMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra F A] [Algebra F B] [Algebra F C] (f : A →ₐ[F] B) (g : B →ₐ[F] C) :
    testMap g ≫ testMap f = testMap (g.comp f) :=
  (CategoryTheory.Functor.map_comp _ (CommAlgCat.ofHom g).op (CommAlgCat.ofHom f).op).symm

private theorem coboundary_of_point (ξ : Cocycle G (cover F (AlgebraicClosure F)))
    {X : Over (Spec (CommRingCat.of F))} [ModObj G.X X]
    (hX : IsIso (ModObj.leftSMul G.X X))
    (u : cover F (AlgebraicClosure F) ⟶ X)
    (hu : ∀ {Z : Over (Spec (CommRingCat.of F))} (a c : Z ⟶ cover F (AlgebraicClosure F)),
      ξ.toFun a c • (c ≫ u) = a ≫ u) (x : NumberFieldAdelePoints F X) :
    ∃ g : Lie.AffinePoints G (GeomAdeles F), ∀ σ : Gal F,
      diagonal G (value ξ σ) = g * (action G σ g)⁻¹ := by
  let a := testMap (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)
  let b := testMap (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)
  let g := torsorDiff hX (b ≫ x) (a ≫ u)
  refine ⟨g, fun σ => ?_⟩
  let s := testMap (sigma σ)
  have ha : s ≫ a = a ≫ arrow F _ σ := by
    change testMap (sigma σ) ≫ testMap _ = testMap _ ≫ testMap σ.toAlgHom
    rw [testMap_comp, testMap_comp, sigma, Algebra.TensorProduct.map_comp_includeLeft]
  have hb : s ≫ b = b := by
    dsimp only [s, b]
    rw [testMap_comp, sigma, Algebra.TensorProduct.map_comp_includeRight]
    rfl
  apply eq_mul_inv_iff_mul_eq.mpr
  change (a ≫ ξ.toFun (𝟙 _) (arrow F _ σ)) * (s ≫ g) = g
  rw [← ξ.naturality, Category.comp_id, ← ha]
  apply eq_torsorDiff hX
  have hg : (s ≫ g) • (b ≫ x) = (s ≫ a) ≫ u := by
    have h := congrArg (s ≫ ·) (torsorDiff_smul hX (b ≫ x) (a ≫ u))
    rw [ModObj.comp_smul, ← Category.assoc s b, hb, ← Category.assoc s a] at h
    exact h
  rw [mul_smul, hg, hu]

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

theorem coboundary_of_locallyTrivial (ξ : Cocycle G (cover F (AlgebraicClosure F)))
    (hξ : ξ.LocallyTrivial) :
    ∃ g : Lie.AffinePoints G (GeomAdeles F), ∀ σ : Gal F,
      diagonal G (value ξ σ) = g * (action G σ g)⁻¹ := by
  let U := cover F (AlgebraicClosure F)
  obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let : Surjective U.hom := hs
  let : Flat U.hom := hf
  let : QuasiCompact U.hom := hqc
  let : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure F))))
  let X := CocycleTorsor.torsor ξ
  let : ModObj G.X X := CocycleTorsor.modObj ξ
  have hX : IsIso (ModObj.leftSMul G.X X) := CocycleTorsor.isIso_leftSMul ξ
  let u := CocycleTorsor.point ξ
  have hu {Z : Over (Spec (CommRingCat.of F))} (a c : Z ⟶ U) :
      ξ.toFun a c • (c ≫ u) = a ≫ u := CocycleTorsor.toFun_smul_point ξ a c
  let : IsAffine X.left := inferInstanceAs (IsAffine (CocycleTorsor.torsor ξ).left)
  let : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  let : GeometricallyConnected G.X.hom := G.geometricallyConnected_of_connected
  let : GeometricallyConnected X.hom :=
    AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul G X
      (CocycleTorsor.surjective_hom ξ) hX
  have hx : Nonempty (NumberFieldAdelePoints F X) := by
    apply Global.nonempty_numberFieldAdelePoints_of_local
    intro v
    let b := algebraBaseMap F (placeCompletion F v)
    let V := (Over.pullback b).obj U
    let : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
    let : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
    let : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (pullback.snd U.hom b))
    obtain ⟨x,hx⟩ := ξ.exists_point_of_baseChange_isTrivial u (fun a c => hu a c) b V
      ((Over.mapPullbackAdj b).counit.app U) (hξ v)
    exact ⟨Over.homMk x hx⟩
  exact coboundary_of_point ξ hX u (fun a c => hu a c) hx.some

theorem toHasse_surjective : Function.Surjective (toHasse (G := G)) := by
  intro a
  obtain ⟨⟨ξ, hξ⟩⟩ := a
  obtain ⟨E, _, _, ν, -, hc⟩ := exists_level ξ hξ
  let ζ := ν.refine (coverMap F E (AlgebraicClosure F))
  let z : GaloisZ1 G := ⟨TwistedConjugacy.schemeValues ζ, isLocallyConstant_value_refine E ν⟩
  obtain ⟨g,hg⟩ := coboundary_of_locallyTrivial ζ (Cocycle.LocallyTrivial.of_cohomologous hc hξ)
  refine ⟨⟨Quotient.mk _ z, z, g, rfl, hg⟩, ?_⟩
  apply (numberFieldHasseKernelGalois F G).1
  rw [galoisClass_toHasse]
  exact (galoisClass_mk_of_cohomologous ξ hξ ζ hc).symm

/-- The locally constant classes killed over the geometric adeles are exactly
the everywhere locally trivial torsor classes of a smooth connected affine group. -/
def hasseEquiv : ShaOne G ≃ NumberFieldHasseKernel F G :=
  Equiv.ofBijective toHasse ⟨toHasse.injective, toHasse_surjective⟩

theorem galoisClass_hasseEquiv (c : ShaOne G) :
    NumberFieldHasseKernel.galoisClass G (hasseEquiv c) = GaloisH1.forget c.val :=
  galoisClass_toHasse c

theorem card_eq_hasse : Nat.card (ShaOne G) = Nat.card (NumberFieldHasseKernel F G) :=
  Nat.card_congr hasseEquiv

end Langlands.Stabilization.TwistedElliptic.ShaOne
