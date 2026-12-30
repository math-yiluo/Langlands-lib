import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof

/-! # The inner comparison on algebras of geometric coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic GeometricTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D)

local notation "K" => AlgebraicClosure F

variable {S T : Type u} [CommRing S] [Algebra F S] [Algebra (AlgebraicClosure F) S] [IsScalarTower F (AlgebraicClosure F) S]
  [CommRing T] [Algebra F T] [Algebra (AlgebraicClosure F) T] [IsScalarTower F (AlgebraicClosure F) T]

/-- Transport over the algebraic closure followed by conjugation by the
image of the given geometric adelic representative. -/
def transportAt (x : WidePoints P.H) (ψ : GeomAdeles F →ₐ[K] S) :
    Lie.AffinePoints Y.B S ≃* Lie.AffinePoints P.H S :=
  (transport Y.e S).trans (MulAut.conj (Lie.affineMap P.H (ψ.restrictScalars F) x))

theorem transportAt_apply (x : WidePoints P.H) (ψ : GeomAdeles F →ₐ[K] S)
    (g : Lie.AffinePoints Y.B S) :
    Y.transportAt x ψ g = Lie.affineMap P.H (ψ.restrictScalars F) x * transport Y.e S g *
      (Lie.affineMap P.H (ψ.restrictScalars F) x)⁻¹ := rfl

omit [NumberField F] in
private theorem affineBaseChange_symm_twist (σ : Gal F) (B : GroupScheme (Spec (CommRingCat.of F)))
    (g : Lie.AffinePoints B T) :
    (Lie.affineBaseChangeEquiv F K B (Lie.GaloisTestAlgebra σ T)).symm g =
      Lie.galoisTestPoint F K σ T B ((Lie.affineBaseChangeEquiv F K B T).symm g) := by
  apply (Lie.affineBaseChangeEquiv F K B (Lie.GaloisTestAlgebra σ T)).injective
  rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_galoisTestPoint,
    MulEquiv.apply_symm_apply]

private theorem affineMap_wideConst {H : GroupScheme (Spec (CommRingCat.of F))}
    (φ : GeomAdeles F →ₐ[K] T) (m : rationalPoints (overClosure H)) :
    Lie.affineMap H (φ.restrictScalars F) (wideConst (H := H) m) =
      Lie.affineBaseChangeEquiv F K H T ((overClosure H).constantPoint m _) := by
  rw [wideConst, ← Lie.affineBaseChangeEquiv_naturality, Lie.affineMap_apply,
    constantPoint_naturality]

omit [NumberField F] in
private theorem transport_eq {B H : GroupScheme (Spec (CommRingCat.of F))}
    (e : overClosure B ≅ overClosure H) (A : Type u) [CommRing A] [Algebra F A]
    [Algebra K A] [IsScalarTower F K A] (g : Lie.AffinePoints B A) :
    transport e A g = Lie.affineBaseChangeEquiv F K H A
      ((Lie.affineBaseChangeEquiv F K B A).symm g ≫ e.hom.hom.hom) := rfl

local notation "bc% " G:max => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

omit [NumberField F] in
private theorem transport_twist_morphism {B H : GroupScheme (Spec (CommRingCat.of F))}
    (f f' : bc% B ⟶ bc% H) (σ : Gal F)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K))) (y : U ⟶ (bc% B).X),
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) H U (y ≫ f'.hom.hom) =
      descentPoint (algebraBaseMap F K)
        (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) B U y ≫ f.hom.hom)
    (g : Lie.AffinePoints (bc% B) T) :
    Lie.affineBaseChangeEquiv F K H (Lie.GaloisTestAlgebra σ T)
      (Lie.galoisTestPoint F K σ T B g ≫ f.hom.hom) =
      Lie.affineBaseChangeEquiv F K H T (g ≫ f'.hom.hom) := by
  rw [← galoisTestPoint_comp_of_descentPoint F K σ f f' hf,
    Lie.affineBaseChangeEquiv_galoisTestPoint]

omit [NumberField F] in
private theorem descent_of_eq {B H : GroupScheme (Spec (CommRingCat.of F))}
    (f f' : bc% B ⟶ bc% H) (σ : Gal F)
    (he : descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) f = f') :
    ∀ (U : Over (Spec (CommRingCat.of K))) (y : U ⟶ (bc% B).X),
      descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) H U (y ≫ f'.hom.hom) =
      descentPoint (algebraBaseMap F K)
        (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) B U y ≫ f.hom.hom := by
  subst f'
  exact descentPoint_comp_galoisConj σ f

private theorem transport_inner_eq {B H : GroupScheme (Spec (CommRingCat.of F))}
    (e : overClosure B ≅ overClosure H) (g : Lie.AffinePoints B T)
    (φ : GeomAdeles F →ₐ[K] T) (m : rationalPoints (overClosure H)) :
    Lie.affineBaseChangeEquiv F K H T ((Lie.affineBaseChangeEquiv F K B T).symm g ≫
      (e.hom ≫ ((overClosure H).innerIso m).hom).hom.hom) =
      Lie.affineMap H (φ.restrictScalars F) (wideConst (H := H) m) * transport e T g *
        (Lie.affineMap H (φ.restrictScalars F) (wideConst (H := H) m))⁻¹ := by
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    map_mul, map_mul, map_inv, affineMap_wideConst, transport_eq]

private theorem transport_twist (σ : Gal F) (g : Lie.AffinePoints Y.B T)
    (φ : GeomAdeles F →ₐ[K] T) :
    transport Y.e (Lie.GaloisTestAlgebra σ T) g =
      (Lie.affineMap P.H (φ.restrictScalars F) (wideMap P.j (diagonal L.group (D.u σ))))⁻¹ *
        transport Y.e T g *
        Lie.affineMap P.H (φ.restrictScalars F) (wideMap P.j (diagonal L.group (D.u σ))) := by
  have hd := descent_of_eq _ _ σ (galoisConj_inner Y σ)
  rw [transport_eq, affineBaseChange_symm_twist, transport_twist_morphism _ _ σ hd,
    transport_inner_eq _ _ φ, wideConst_inner, map_inv, inv_inv]

private theorem transport_semilinear (σ : Gal F) (φ : GeomAdeles F →ₐ[K] T)
    (u : S →ₐ[F] T) (hu : ∀ a : K, u (algebraMap K S a) = algebraMap K T (σ a))
    (g : Lie.AffinePoints Y.B S) :
    Lie.affineMap P.H u (transport Y.e S g) =
      (Lie.affineMap P.H (φ.restrictScalars F) (wideMap P.j (diagonal L.group (D.u σ))))⁻¹ *
        transport Y.e T (Lie.affineMap Y.B u g) *
        Lie.affineMap P.H (φ.restrictScalars F) (wideMap P.j (diagonal L.group (D.u σ))) := by
  let f : S →ₐ[K] Lie.GaloisTestAlgebra σ T := { u.toRingHom with commutes' := hu }
  exact (transport_natural Y.e f g).symm.trans (Y.transport_twist σ (Lie.affineMap Y.B u g) φ)

/-- Semilinear change of coefficients acts on the comparison by the
specialized discrepancy. -/
theorem transportAt_map (x : WidePoints P.H) (σ : Gal F) (ψ : GeomAdeles F →ₐ[K] S)
    (φ : GeomAdeles F →ₐ[K] T) (u : S →ₐ[F] T)
    (hu : u.comp (ψ.restrictScalars F) = (φ.restrictScalars F).comp (sigma σ))
    (g : Lie.AffinePoints Y.B S) :
    Y.transportAt x φ (Lie.affineMap Y.B u g) =
      Lie.affineMap P.H (φ.restrictScalars F) (P.discrepancy D x σ) *
        Lie.affineMap P.H u (Y.transportAt x ψ g) *
        (Lie.affineMap P.H (φ.restrictScalars F) (P.discrepancy D x σ))⁻¹ := by
  have hs (a : K) : u (algebraMap K S a) = algebraMap K T (σ a) := by
    rw [← ψ.commutes, ← φ.commutes]
    exact DFunLike.congr_fun hu (algebraMap K (GeomAdeles F) a)
  have hx : Lie.affineMap P.H u (Lie.affineMap P.H (ψ.restrictScalars F) x) =
      Lie.affineMap P.H (φ.restrictScalars F) (action P.H σ x) := by
    rw [← Lie.affineMap_comp, hu, Lie.affineMap_comp]
    rfl
  rw [transportAt_apply, transportAt_apply, discrepancy]
  simp only [map_mul, map_inv, hx, Y.transport_semilinear σ φ u hs]
  group

omit [Algebra (AlgebraicClosure F) T] [IsScalarTower F (AlgebraicClosure F) T] in
/-- Admissibility implies that the discrepancy normalizes the stable
group after every evaluation, including on points with nilpotent coefficients. -/
theorem discrepancy_mem_normalizer {x : WidePoints P.H} (hx : P.Admissible D x)
    (σ : Gal F) (v : GeomAdeles F →ₐ[F] T) :
    Lie.affineMap P.H v (P.discrepancy D x σ) ∈
      Subgroup.normalizer ((P.I.affinePointsTarget P.i (CommAlgCat.of F T)).range : Set _) := by
  obtain ⟨b, _, _, hb, hd⟩ := hx
  obtain ⟨y, hy⟩ := hd σ
  have he : P.discrepancy D x σ = P.constantPoint (b σ) * wideMap P.i y := by
    rw [hy, mul_inv_cancel_left]
  rw [he, map_mul]
  apply Subgroup.mul_mem
  · apply Subgroup.centralizer_le_normalizer
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    exact ((enlargementCentre P).2.2 _ (hb σ) _
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom v).op) g hg).symm.eq
  · apply Subgroup.le_normalizer
    refine ⟨Lie.affineMap P.I v y, ?_⟩
    rw [affinePointsTarget_apply, Lie.affineMap_apply, Category.assoc]
    rfl

/-- With an admissible representative, an evaluation after a semilinear
coefficient map tests membership in the same stable subgroup. -/
theorem transportAt_map_mem_iff {x : WidePoints P.H} (hx : P.Admissible D x)
    (σ : Gal F) (ψ : GeomAdeles F →ₐ[K] S) (φ : GeomAdeles F →ₐ[K] T) (u : S →ₐ[F] T)
    (hu : u.comp (ψ.restrictScalars F) = (φ.restrictScalars F).comp (sigma σ))
    (g : Lie.AffinePoints Y.B S) :
    Lie.affineMap P.H u (Y.transportAt x ψ g) ∈
      (P.I.affinePointsTarget P.i (CommAlgCat.of F T)).range ↔
    Y.transportAt x φ (Lie.affineMap Y.B u g) ∈
      (P.I.affinePointsTarget P.i (CommAlgCat.of F T)).range := by
  rw [Y.transportAt_map x σ ψ φ u hu]
  exact Subgroup.mem_normalizer_iff.mp (discrepancy_mem_normalizer hx σ (φ.restrictScalars F)) _

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
