import Langlands.Stabilization.TwistedElliptic.ClosureTestIso
import Langlands.Stabilization.TwistedElliptic.GeometricCoverSquare
import Langlands.Stabilization.TwistedElliptic.RationalInnerComparison
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.RationalTestAction

/-! # Geometric comparisons for a rational alignment -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment

open GroupScheme Adelic Global GaloisH1 Centralizer TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    {w : Geom L.group} (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Geometric isomorphisms realizing the alignment and extending it to the covers. -/
structure GeometricMaps where
  subgroup : overClosure I ≅ overClosure M.I
  square : subgroup.hom ≫ (B).map M.i = (B).map i ≫ (transport D (onPoints M.i A.k * w)).hom
  covers : GeometricCovers T R (transport D (onPoints M.i A.k * w)) subgroup

private theorem adjusted (g : Geom G) :
    geomIso (transport D (onPoints M.i A.k * w)) g =
      onPoints M.i A.k * (w * geomIso D.groupIso g * w⁻¹) * (onPoints M.i A.k)⁻¹ := by
  rw [geomIso_transport]
  group

theorem geometricMaps (hi : InnerComparison i q (transport D w)) : Nonempty A.GeometricMaps := by
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨f, hf, _⟩ := hi.subgroupIso T.closed M
  let a := f ≪≫ (overClosure M.I).innerIso ((geomEquiv M.I).symm A.k)
  have ha : a.hom ≫ (B).map M.i = (B).map i ≫ (transport D (onPoints M.i A.k * w)).hom := by
    apply closure_square_of_points
    intro x
    unfold a
    rw [adjusted A, geomIso_trans, geomIso_innerIso, map_mul, map_mul,
      map_inv, InnerComparison.square hf, geomIso_transport]
  obtain ⟨E⟩ := GeometricCovers.exists_of_square T R ha
  exact ⟨a, ha, E⟩

namespace GeometricMaps

variable {A} (N : A.GeometricMaps)

private theorem squareT (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹)) :
    A.t.hom ≫ (B).map R.t = (B).map T.t ≫ (transport D (onPoints M.i A.k * w)).hom := by
  have : Smooth T.T.toGrp.X.hom := T.maxT.1.smooth
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  apply closure_square_of_points
  intro x
  rw [adjusted A, A.ambient]

private theorem squareV (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹)) :
    A.t.hom ≫ (B).map R.v = (B).map T.v ≫ A.c.hom := by
  have : Smooth T.T.toGrp.X.hom := T.maxT.1.smooth
  have : IsAffineHom R.V.toGrp.X.hom := R.torusV.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact closure_square_of_points A.c A.t A.quotient

theorem squareTsc : A.b.hom ≫ (B).map R.tsc = (B).map T.tsc ≫ N.covers.ambient.hom := by
  have : Smooth T.Tsc.toGrp.X.hom := T.maxTsc.1.smooth
  have : IsAffineHom R.T.toGrp.X.hom := R.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact N.covers.onT (squareT A) (closure_square_of_points A.t A.b A.cover)

theorem squareSsc : A.a.hom ≫ (B).map R.s = (B).map T.s ≫ N.covers.stable.hom := by
  have : Smooth T.Ssc.toGrp.X.hom := T.maxSsc.1.smooth
  have : IsAffineHom R.Tsc.toGrp.X.hom := R.maxTsc.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact N.covers.onS N.squareTsc (closure_square_of_points A.b A.a A.stable)

/-- Evaluate the compatible geometric maps on every test over the geometric adeles. -/
def tests (hG : IsConnectedReductive G) : A.TestMaps D w where
  group := ofClosure (transport D (onPoints M.i A.k * w))
  subgroup := (ofClosure_square _ _ N.square).identifies
  torus := ofClosure A.t
  quotient := ofClosure A.c
  ambient := ofClosure N.covers.ambient
  stable := ofClosure N.covers.stable
  squareT := ofClosure_square _ _ (squareT A)
  squareV := ofClosure_square _ _ (squareV A)
  squareG := ofClosure_square _ _ N.covers.squareG
  squareI := ofClosure_square _ _ N.covers.square
  onS s := by rw [(ofClosure_square _ _ N.squareSsc).wide, ofClosure_wide]
  onT t := by rw [(ofClosure_square _ _ N.squareTsc).wide, ofClosure_wide]
  onV := ofClosure_wide _
  translate _ u a := transport_forget D _ u a
  gal σ _ p a := transport_gal D _ hG σ p a

end GeometricMaps

end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment
