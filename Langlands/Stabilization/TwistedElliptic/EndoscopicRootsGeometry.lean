import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots
import Langlands.Stabilization.TwistedElliptic.RootOrbitSystem
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumUniquenessProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.Stabilization.Elliptic.DualRealization.Pinning

/-! # The geometric root datum of an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

theorem geom_split : IsSplitTorus (geometric T.R.T).toGrp :=
  Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure T.R.T T.R.maxT.1

theorem geom_maximal :
    IsMaximalTorus (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) := by
  have := L.quasiSplit.isConnectedReductive.smooth
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  exact (maximalTorusBaseChange F (AlgebraicClosure F) L.group T.R.T T.R.t T.R.maxT.1
    T.R.maxT.2.1).mp T.R.maxT

theorem isAffineHom_group : IsAffineHom L.group.X.hom :=
  L.quasiSplit.isConnectedReductive.isAffineHom

theorem isAffineHom_overClosure : IsAffineHom (overClosure L.group).X.hom := by
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  change IsAffineHom (Limits.pullback.snd L.group.X.hom (toAlgebraicClosure F))
  infer_instance

/-- The base change of the twist of the torus, as an automorphism of the geometric torus. -/
def twistGeom : geometric T.R.T ≅ geometric T.R.T :=
  (CommGroupScheme.baseChange (toAlgebraicClosure F)).mapIso
    (CommGroupScheme.isoOfGroupIso T.twistT)

theorem twistGeom_inv : T.twistGeom.inv = geomTorusMap T.twistT.inv := rfl

theorem twistGeom_hom : T.twistGeom.hom = geomTorusMap T.twistT.hom := rfl

/-- The base change of the inclusion of the torus intertwines the two twists. -/
theorem tbar_twist : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t ≫
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist).hom =
      CommGroupScheme.groupHom T.twistGeom.hom ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t := by
  change (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t ≫
    (GroupScheme.baseChange (toAlgebraicClosure F)).map L.twist.hom =
    (GroupScheme.baseChange (toAlgebraicClosure F)).map T.twistT.hom ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t
  rw [← Functor.map_comp, ← Functor.map_comp, T.restricts]

/-- The geometric root datum, with the permutation of its indices induced by the twist. -/
theorem exists_geomRootDatum :
    letI := isAffineHom_overClosure (L := L)
    ∃ (J : Type u) (_ : Finite J) (P : RootDatum J (Ch T.R.T) (Adelic.X T.R.T)) (σ : J ≃ J),
      IsRootDatumOf (T := geometric T.R.T)
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) P ∧ P.IsReduced ∧
      pairs L.quasiSplit.isConnectedReductive T.R.t = Set.range (fun a => (P.root a, P.coroot a)) ∧
      (∀ j, P.root (σ j) = geomTorusMap T.twistT.inv ≫ P.root j) ∧
      (∀ j, P.coroot (σ j) = P.coroot j ≫ geomTorusMap T.twistT.hom) := by
  let := isAffineHom_overClosure (L := L)
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence (AlgebraicClosure F) _ (QuasiSplitChart.reductiveClosure L)
    (geometric T.R.T) T.geom_split _ T.geom_maximal
  have hpairs : pairs L.quasiSplit.isConnectedReductive T.R.t =
      Set.range (fun a => (P.root a, P.coroot a)) := by
    ext p
    constructor
    · rintro ⟨J', hJ', P', hP', a', rfl⟩
      obtain ⟨e, he1, he2⟩ := rootDatumUniqueness (AlgebraicClosure F) _ (QuasiSplitChart.reductiveClosure L)
        (geometric T.R.T) T.geom_split _ T.geom_maximal J J' P P' hP hP'
      refine ⟨e.symm a', ?_⟩
      have h1 := congrFun he1 (e.symm a')
      have h2 := congrFun he2 (e.symm a')
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
      change (P.root _, P.coroot _) = _
      rw [← h1, ← h2]
    · rintro ⟨a, rfl⟩
      exact ⟨J, hJ, P, hP, a, rfl⟩
  have hsq := T.tbar_twist
  have hQ := hP.torusTransport T.twistGeom
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist) hsq
  obtain ⟨e, he1, he2⟩ := rootDatumUniqueness (AlgebraicClosure F) _ (QuasiSplitChart.reductiveClosure L)
    (geometric T.R.T) T.geom_split _ T.geom_maximal J J P _ hP hQ
  refine ⟨J, hJ, P, e.symm, hP, hred, hpairs, fun j => ?_, fun j => ?_⟩
  · have h1 := congrFun he1 (e.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, torusTransportRootDatum_root] at h1
    rw [← h1]
    rfl
  · have h2 := congrFun he2 (e.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, torusTransportRootDatum_coroot] at h2
    rw [← h2]
    rfl

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
