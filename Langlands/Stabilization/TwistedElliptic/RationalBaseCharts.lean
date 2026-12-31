import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.InnerLocalModel
import Langlands.Stabilization.TwistedElliptic.InnerTangentTransport
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # Matched charts at a rational stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic TraceDensity GeometricTransport GeneralLinear.DualNumber

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D}
  {A : GroupScheme (Spec (CommRingCat.of F))} {a : A ⟶ Y.B} {w : Geom L.group}

local notation "Fbar" => AlgebraicClosure F
local notation "𝒦" => CommAlgCat.of F (AlgebraicClosure F)

section Tangent

private local instance (priority := high) additiveKernel {k E : Type u}
    [CommRing k] [CommRing E] [Algebra k E] (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : AddCommMonoid (Additive (lieKernel J E)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

variable (V : Type u) [Field V] [Algebra F V] [IsAffineHom A.X.hom]

local notation "b" => algebraBaseMap F V
local notation "Aᵥ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F V)) A

private local instance affineLocal : IsAffineHom (Aᵥ).X.hom := by
  change IsAffineHom (Limits.pullback.snd A.X.hom b)
  infer_instance

/-- On restricting to the rational stabilizer the two representations are
matched by the isomorphism of the stabilizers over the algebraic closure. -/
private theorem base_differentials (h : Y.BaseIdentification w a) (hA : IsConnectedReductive A) :
    Y.CompatibleDifferentials ((GroupScheme.baseChange b).map a) := by
  let E := AlgebraicClosure V
  have : IsScalarTower F V E := inferInstance
  let j : Fbar →ₐ[F] E := IsAlgClosed.lift
  let : Algebra Fbar E := j.toRingHom.toAlgebra
  have : IsScalarTower F Fbar E := IsScalarTower.of_algebraMap_eq
    (R := F) (S := Fbar) (A := E) fun t => (j.commutes t).symm
  have := P.connected.isAffineHom
  have : IsAffineHom (overClosure A).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd A.X.hom (toAlgebraicClosure F)))
  have : IsAffineHom (overClosure P.I).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd P.I.X.hom (toAlgebraicClosure F)))
  obtain ⟨f, hf, _⟩ := h.2
  let s := Lie.kernelBaseChangeLinearEquiv F V A E
  let t := Lie.kernelBaseChangeLinearEquiv F Fbar A E
  let r := Lie.kernelBaseChangeLinearEquiv F Fbar P.I E
  let l := (t.symm.trans (Lie.targetEquiv f E)).trans r
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, s.trans l, ?_⟩
  intro n ρ τ hm
  obtain ⟨_, _, C, hC⟩ := hm
  let Z := τ.affineMatrix 𝒦 (GaloisH1.onPoints P.j w)
  have hZ (g : Geom A) : (Z * C) * (ρ.restrict a).affineMatrix 𝒦 g * (Z * C)⁻¹ =
      (τ.restrict P.i).affineMatrix 𝒦 (geomIso f g) := by
    change Z * C * ρ.affineMatrix 𝒦 (GaloisH1.onPoints a g) * (Z * C)⁻¹ =
      τ.affineMatrix 𝒦 (GaloisH1.onPoints P.i (geomIso f g))
    rw [hf, map_mul, map_mul, map_inv, ← hC, mul_inv_rev]
    simp only [Z, mul_assoc]
  obtain ⟨B, hB⟩ := intertwine_algebra hA f (ρ.restrict a) (τ.restrict P.i) (Z * C) hZ
    (DualNumber E)
  refine ⟨matrixReduction (Fin n) E B, fun X => ?_⟩
  have hρ : (ρ.pullAlong b).restrict ((GroupScheme.baseChange b).map a) =
      (ρ.restrict a).pullAlong b := by
    simp only [MatrixRepresentation.restrict, MatrixRepresentation.pullAlong,
      MatrixRepresentation.baseChange, Functor.map_comp, Category.assoc]
  rw [hρ, MatrixRepresentation.kernelDifferential_pullAlong]
  have ht := hB (s X).toMul.val
  change B * (ρ.restrict a).affineMatrix (CommAlgCat.of F (DualNumber E)) (s X).toMul.val * B⁻¹ =
    (τ.restrict P.i).affineMatrix (CommAlgCat.of F (DualNumber E)) (l (s X)).toMul.val at ht
  rw [MatrixRepresentation.affineMatrix_lieKernel, MatrixRepresentation.affineMatrix_lieKernel,
    conjugate_matrixUnit] at ht
  have hm' := congrArg coefficients ht
  rw [coefficients_matrixUnit, coefficients_matrixUnit] at hm'
  exact hm'

end Tangent

/-- The adelic image and the geometric isomorphism suffice for local charts
at the rational base, without a descent condition on the representative. -/
theorem BaseIdentification.localChartsAt (h : Y.BaseIdentification w a)
    (hA : IsConnectedReductive A) (ha : IsClosedSubgroup a) (p : Place F) :
    Y.LocalChartsAt (P.constantPoint w) p := by
  let := (placeCompletion.isField F p).toField
  let := hA.isAffineHom
  let := hA.smooth
  let := P.reductive.isAffineHom
  let := P.connected.isAffineHom
  let := Y.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  let V := placeCompletion F p
  let b := algebraBaseMap F V
  let J := (GroupScheme.baseChange b).obj A
  have : IsAffineHom J.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd A.X.hom b))
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have hJ : Smooth J.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd A.X.hom b))
  obtain ⟨f, hf⟩ := atOnly_image p a ha
  obtain ⟨g, hg⟩ := atOnly_image p P.i P.closedI
  let i := (GroupScheme.baseChange b).map a
  let r := (AdelicGroupPoints.atPlace F Y.B p).toMonoidHom
  let s := (AdelicGroupPoints.atPlace F P.H p).toMonoidHom
  have hf' (x : Lie.AffinePoints J V) : r (f x).val = modelMap V i x := by
    refine (hf x).trans ?_
    exact (Lie.affineBaseChangeEquiv_target F V a x).symm
  have hc := base_differentials V h hA
  unfold LocalChartsAt
  rw [h.1]
  have hcomp : letI := chartNorm p; CompleteSpace (placeCompletion F p) := by
    let := chartNorm p
    let := (chartField_at p).1
    infer_instance
  cases p with
  | inl v =>
    let := chartNorm (F := F) (.inl v)
    let : CompleteSpace (placeCompletion F (.inl v)) := hcomp
    exact Y.common_of_compatible (K := placeCompletion F (.inl v)) i hJ hc r s f g hf' hg
  | inr v =>
    let := chartNorm (F := F) (.inr v)
    let : CompleteSpace (placeCompletion F (.inr v)) := hcomp
    exact Y.common_of_compatible (K := placeCompletion F (.inr v)) i hJ hc r s f g hf' hg

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
