import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Rational.PolynomialHomCentralDescent
import Langlands.GroupScheme.Reductive.RootDatumExistenceIndependent
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Centrality on geometric points of a maximal torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

private theorem globalUnit_one_iff {R : CommRingCat.{u}} (x : Γ(Spec R, ⊤)ˣ) :
    Units.map (Scheme.ΓSpecIso R).hom.hom.toMonoidHom x = 1 ↔ x = 1 := by
  constructor
  · intro h
    apply Units.ext
    have hv := congrArg (fun a : Rˣ => (Scheme.ΓSpecIso R).inv.hom (a : R)) h
    simpa using hv
  · rintro rfl
    exact map_one _

private theorem characterValue_one_iff {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (t : Lie.AffinePoints T.toGrp k) (χ : characterLattice T) :
    Lie.characterValue χ t = 1 ↔
      characterLattice.pointCharacters T _ t (.ofAdd χ) = 1 :=
  globalUnit_one_iff (R := CommRingCat.of k) (characterLattice.pointCharacters T _ t (.ofAdd χ))

private theorem central_iff_overClosure {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
    (y : Adelic.Points S (AlgebraicClosure F)) :
    IsCentralPoint (onPoints i y) ↔
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp
        (AlgebraicClosure F)).symm y ≫
          ((GroupScheme.baseChange (toAlgebraicClosure F)).map i).hom.hom) ∈
        (center (overClosure G)).carrier ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (op (CommAlgCat.of (AlgebraicClosure F) (AlgebraicClosure F)))) := by
  let t := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)).symm y
  let g := t ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map i).hom.hom
  have he : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (AlgebraicClosure F) g =
      onPoints i y :=
    (Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) i t).trans
      (congrArg (fun z => z ≫ i.hom.hom) (Equiv.apply_symm_apply _ y))
  rw [← he]
  exact ⟨PolynomialPoint.mem_center_of_affineBaseChangeEquiv F (AlgebraicClosure F) G,
    PolynomialPoint.affineBaseChangeEquiv_mem_center F (AlgebraicClosure F) G⟩

/-- The absolute roots test membership of a torus point in the functorial centre. -/
theorem centralRootKernel : CentralRootKernelStatement.{u} := by
  intro F _ G hG S i hi y
  let := hG.isAffineHom
  let := hG.smooth
  let j : (geometric S).toGrp ⟶ overClosure G :=
    (GroupScheme.baseChange (toAlgebraicClosure F)).map i
  have hj : IsMaximalTorus j :=
    (maximalTorusBaseChange F (AlgebraicClosure F) G S i hi.1 hi.2.1).mp hi
  have hs := toriAreSplit_of_isSepClosed (AlgebraicClosure F) _ hj.1
  have hg : IsConnectedReductive (overClosure G) := hG.baseChange_toAlgebraicClosure
  let := hg.isAffineHom
  have : Mono j.hom.hom := by
    have : IsClosedImmersion j.hom.hom.left := hj.2.1
    exact Over.mono_of_mono_left _
  let t : Lie.AffinePoints (geometric S).toGrp (AlgebraicClosure F) :=
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)).symm y
  rw [central_iff_overClosure, splitRootKernelCenter _ _ (geometric S) j hg hs hj]
  constructor
  · rintro ⟨z, hz, hχ⟩ p ⟨J, _, P, hP, a, rfl⟩
    have he : z = t := (cancel_mono j.hom.hom).mp hz
    subst z
    apply (characterValue_one_iff (T := geometric S) t (P.root a)).mpr
    apply hχ
    exact hP.2.1 ▸ Set.mem_range_self a
  · intro h
    obtain ⟨J, hJ, P, hP, _⟩ := rootDatumExistenceIndependent _ _ hg (geometric S) hs j hj
    refine ⟨t, rfl, ?_⟩
    intro χ hχ
    rw [← hP.2.1] at hχ
    obtain ⟨a, rfl⟩ := hχ
    apply (characterValue_one_iff (T := geometric S) t (P.root a)).mp
    exact h (P.root a, P.coroot a) ⟨J, hJ, P, hP, a, rfl⟩

end Langlands.Stabilization.TwistedElliptic
