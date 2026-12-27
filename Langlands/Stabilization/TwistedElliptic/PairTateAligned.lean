import Langlands.Stabilization.TwistedElliptic.PairTateOrbit
import Langlands.Stabilization.TwistedElliptic.PairTateImage
import Langlands.Stabilization.TwistedElliptic.PairTateElliptic

/-! # The degree-one comparison for an aligned elliptic pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TorusClass Elliptic Elliptic.AdelicLocalization

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F]

namespace TorusClass

variable {S T U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {f : S.toGrp ⟶ T.toGrp} {g : U.toGrp ⟶ V.toGrp}
  (b : S.toGrp ≅ U.toGrp) (c : T.toGrp ≅ V.toGrp)

omit [NumberField F] in
theorem cocharacterMap_inv_square (h : f ≫ c.hom = b.hom ≫ g) (x : Adelic.X U) :
    cocharacterMap c.inv (cocharacterMap g x) = cocharacterMap f (cocharacterMap b.inv x) := by
  have he : g ≫ c.inv = b.inv ≫ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, c.hom_inv_id, Category.comp_id]
  rw [← cocharacterMap_comp, he, cocharacterMap_comp]

variable {M : Type u} [AddCommGroup M] {ρ : Representation ℤ (Gal F) M}

/-- Transport a cokernel presentation across a commutative square of torus isomorphisms. -/
def LatticePresentation.transport (P : LatticePresentation f ρ)
    (h : f ≫ c.hom = b.hom ≫ g) : LatticePresentation g ρ where
  proj := P.proj.comp (cocharacterMap c.inv)
  onto z := by
    obtain ⟨y, rfl⟩ := P.onto z
    refine ⟨cocharacterMap c.hom y, ?_⟩
    change P.proj (cocharacterMap c.inv (cocharacterMap c.hom y)) = _
    rw [← cocharacterMap_comp, c.hom_inv_id, cocharacterMap_id]
  exact_iff x := by
    change P.proj (cocharacterMap c.inv x) = 0 ↔ _
    rw [P.exact_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨cocharacterMap b.hom y, ?_⟩
      rw [← cocharacterMap_comp, ← h, cocharacterMap_comp, hy, ← cocharacterMap_comp,
        c.inv_hom_id, cocharacterMap_id]
    · rintro ⟨y, rfl⟩
      exact ⟨cocharacterMap b.inv y, (cocharacterMap_inv_square b c h y).symm⟩

end TorusClass

namespace MatrixPairing.NormMark

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic RelativeCentre Coefficient

variable {L : QuasiSplitChart F} {W : Type u} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {A : EllipticEndoscopy L} {P : MatrixPairing A.E.torus A.M.group U} (h : P.NormMark)

/-- The signed projection with codomain restricted to the relative characters. -/
def relativeProjection : Representation.IntertwiningMap
    (geometricAction F A.E.torus.R.V) (relative P.globalData).toRepresentation where
  toLinearMap := A.E.torus.imageProjection.toLinearMap.codRestrict (characters P.globalData)
    (fun x => h.range_eq ▸ LinearMap.mem_range_self A.E.torus.imageProjection.toLinearMap x)
  isIntertwining' σ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (A.E.torus.imageProjection.isIntertwining' σ) x

/-- Integral Galois presentation of the relative character module. -/
def relativePresentation : LatticePresentation (A.E.torus.R.r ≫ A.E.torus.R.v)
    (relative P.globalData).toRepresentation where
  proj := h.relativeProjection
  onto z := by
    have hz : z.val ∈ characters P.globalData := z.property
    rw [← h.range_eq] at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  exact_iff x := by
    rw [← A.E.torus.imageProjection_eq_zero_iff P.matrixTwist.twist_finite]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩

theorem relativePresentation_v (x : Adelic.X A.E.torus.R.T) :
    h.relativePresentation.proj (cocharacterMap A.E.torus.R.v x) =
      difference P.globalData (A.E.torus.ambientPresentation.proj x) :=
  Subtype.ext (P.imageProjection_v x)

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} {X : SpecialData D} (a : A.E.torus.Alignment X)

/-- The two integral presentations transported to the resolution of the special point. -/
def latticeSquare : LatticeSquare X.R P.globalData := by
  have he : (A.E.torus.R.r ≫ A.E.torus.R.v) ≫ a.quotient.hom =
      a.sc.hom ≫ X.R.r ≫ X.R.v := by
    rw [Category.assoc, a.overQuotient, ← Category.assoc, a.square, Category.assoc]
  refine A.D.elliptic.latticeSquare a.sc a.quotient he
    (A.E.torus.ambientPresentation.transport a.sc a.torus a.square)
    (h.relativePresentation.transport a.sc a.quotient he) ?_
  intro x
  change h.relativePresentation.proj
    (cocharacterMap a.quotient.inv (cocharacterMap X.R.v x)) =
    difference P.globalData (A.E.torus.ambientPresentation.proj (cocharacterMap a.torus.inv x))
  rw [cocharacterMap_inv_square a.torus a.quotient a.overQuotient, h.relativePresentation_v]

attribute [local instance] connectedComponent_normal

/-- The central projection image and degree-one cokernel have the same cardinality
via a type equivalence. -/
def comparison (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual) :
    (CentralDifference.projection U).range ≃ X.R.DegreeOneCokernel :=
  (h.latticeSquare a).comparison hB hU

end MatrixPairing.NormMark

end Langlands.Stabilization.TwistedElliptic
