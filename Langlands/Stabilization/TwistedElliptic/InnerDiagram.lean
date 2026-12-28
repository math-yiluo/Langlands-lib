import Langlands.Stabilization.TwistedElliptic.InnerTorus
import Langlands.Stabilization.TwistedElliptic.PairTateAligned
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof

/-! # The component diagram at an aligned rational elliptic point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing.NormMark

open GroupScheme TorusClass Elliptic GeometricRoot MarkedCharacters Global Centralizer
  Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Coefficient RelativeCentre

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {A : EllipticEndoscopy L} {P : MatrixPairing A.E.torus A.M.group U} (h : P.NormMark)
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {hG : IsConnectedReductive G}
  {D : TwistedInnerForm θ L} {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  (a : A.E.torus.InnerTorusAlignment D R)

/-- The integral square on the resolution of the rational point. -/
def innerSquare : LatticeSquare R P.globalData := by
  have he : (A.E.torus.R.r ≫ A.E.torus.R.v) ≫ a.quotient.hom =
      a.sc.hom ≫ R.r ≫ R.v := by
    rw [Category.assoc, a.overQuotient, ← Category.assoc, a.square, Category.assoc]
  refine A.D.elliptic.latticeSquare a.sc a.quotient he
    (A.E.torus.ambientPresentation.transport a.sc a.torus a.square)
    (h.relativePresentation.transport a.sc a.quotient he) ?_
  intro x
  change h.relativePresentation.proj
    (cocharacterMap a.quotient.inv (cocharacterMap R.v x)) =
    difference P.globalData (A.E.torus.ambientPresentation.proj (cocharacterMap a.torus.inv x))
  rw [cocharacterMap_inv_square a.torus a.quotient a.overQuotient, h.relativePresentation_v]

attribute [local instance] connectedComponent_normal

variable (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
  (hx : Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)
  (hm : SplitMeasureStatement.{0}) (M : EllipticMeasures hG θ) (hr : SplitRegular θ)

/-- The two rows of the component comparison use the same resolution `R`. -/
def innerIndices : RestrictionIndices p R U (CentralComponents (fixedG B)) :=
  let S := P.pairing D hG hx
  let r := P.formRestrictionOfKernels D hG hx p R a.kernelCharacters a.kernelCharacters_restrict
  restrictionIndicesOfPeriods P.globalData hB hU S.lattice S.lattice_adjoint
    splitCentreStatement hm M hr p R (h.torusPeriods hB hU r) (h.splitPeriods hB hU r)
    ((h.innerSquare a).comparison hB hU)

/-- The boundary identifies the integral restriction cokernel with the kernel
on central components independently of any choice of measures. -/
def innerBoundary :
    (rationalCharacters (stable hG θ p.val) ⧸ (restrictCoinvariants hG θ p.val).range) ≃+
      (CentralDifference.projection U).ker :=
  let r := P.formRestrictionOfKernels D hG hx p R a.kernelCharacters a.kernelCharacters_restrict
  let E := h.torusPeriods hB hU r
  (AddMonoidHom.ofInjective (E.boundary_injective P.globalData hB hU)).trans
    (AddEquiv.addSubgroupCongr (E.exactness P.globalData hB hU))

include h a hB hU hx hm M hr in
theorem hasDiagram_of_innerAlignment : HasDiagram hG θ U :=
  ⟨p, R, CentralComponents (fixedG B), inferInstance, ⟨h.innerIndices a hB hU hx hm M hr⟩⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing.NormMark
