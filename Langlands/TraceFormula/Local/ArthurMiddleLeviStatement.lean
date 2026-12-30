import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.BruhatTits.Parabolic.QuotientCompactStatement
import Langlands.GroupScheme.Dynamic.ClosedSubgroup

/-! # The Levi subgroup in the middle quotient of twisted descent -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- The neutral Levi centralizer is a cocharacter centralizer inside the
neutral ambient centralizer. Its parabolic and unipotent radical are the
intersections with the original parabolic and radical. -/
def ArthurMiddleLeviStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M} (L : LeviCoordinates θ τ) {s : rationalPoints M}
    (A : SemisimpleModel τ s) (B : SemisimpleModel θ (L.chart.j s))
    (j : identityComponent A.Z ⟶ identityComponent B.Z),
    letI : IsAffine (identityComponent B.Z).X.left :=
      isAffine_of_isAffineHom (identityComponent B.Z).X.hom
    letI : TopologicalSpace (rationalPoints (identityComponent B.Z)) :=
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F (identityComponent B.Z).X
    let k := identityComponentι B.Z ≫ B.i
    j ≫ k = identityComponentι A.Z ≫ A.i ≫ L.levi ≫ L.incl →
    IsClosedSubgroup j ∧
      ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ identityComponent B.Z,
        (Dynamic.centralizer χ).IsRepresentedBy j ∧
        Dynamic.parabolic χ = (SubgroupFunctor.range L.incl).comap k ∧
        Dynamic.unipotent χ = (SubgroupFunctor.range (L.radical ≫ L.incl)).comap k ∧
        CompactSpace (Induction.LeftQuotient (Dynamic.parabolic χ).rationalPoints)

end Langlands.TraceFormula.Local
