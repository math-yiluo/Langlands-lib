import Langlands.Stabilization.TwistedElliptic.InnerLocalCharts
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonRegular
import Langlands.Stabilization.TwistedElliptic.TraceDensityLocalModel
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Local trace charts from an embedded smooth model of the stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic TraceDensity LocalModularCharacter

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D)

private local instance (priority := high) additiveKernel {k E : Type u}
    [CommRing k] [CommRing E] [Algebra k E] (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] : AddCommMonoid (Additive (lieKernel J E)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

/-- The differentials of all matched representations are conjugate on
one and the same identification of the two Lie kernels. -/
def CompatibleDifferentials {K : Type u} [CommRing K] [Algebra F K]
    {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom]
    (i : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj Y.B) : Prop :=
  letI := P.connected.isAffineHom
  ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower F K E)
    (e : Additive (lieKernel J E) ≃ₗ[E] Additive (lieKernel P.I E)),
    ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
      Y.Matched ρ τ → ∃ A : (Matrix (Fin n) (Fin n) E)ˣ, ∀ X,
        A.val * ((ρ.pullAlong (algebraBaseMap F K)).restrict i).kernelDifferential E X *
          (A⁻¹).val = (τ.restrict P.i).kernelDifferential E (e X)

section Field

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
  {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom] [IsAffine J.X.left]
  {S : Subgroup (AdelicGroupPoints F Y.B)} {T : Subgroup (AdelicGroupPoints F P.H)}

local notation "b" => algebraBaseMap F K
local notation "Iₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) P.I

omit [CompleteSpace K] in
private theorem matrix_laws {H : GroupScheme (Spec (CommRingCat.of F))}
    {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (r : AdelicGroupPoints F H →* Lie.AffinePoints H K) :
    (ρ.affineMatrix (CommAlgCat.of F K) (r 1)).val = 1 ∧
    ∀ x y, (ρ.affineMatrix (CommAlgCat.of F K) (r (x * y))).val =
      (ρ.affineMatrix (CommAlgCat.of F K) (r x)).val *
      (ρ.affineMatrix (CommAlgCat.of F K) (r y)).val := by
  constructor
  · rw [map_one, map_one, Units.val_one]
  · intro x y
    rw [map_mul, map_mul, Units.val_mul]

theorem common_of_compatible (i : J ⟶ (GroupScheme.baseChange b).obj Y.B)
    (hj : Smooth J.X.hom) (hc : Y.CompatibleDifferentials i)
    (r : AdelicGroupPoints F Y.B →* Lie.AffinePoints Y.B K)
    (s : AdelicGroupPoints F P.H →* Lie.AffinePoints P.H K)
    (f : Lie.AffinePoints J K ≃ₜ* S) (g : Lie.AffinePoints (Iₖ) K ≃ₜ* T)
    (hf : ∀ x, r (f x).val = modelMap K i x)
    (hg : ∀ x, s (g x).val = P.I.affinePointsTarget P.i (CommAlgCat.of F K)
      (Lie.affineBaseChangeEquiv F K P.I K x)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra K E) (_ : Nontrivial E)
      (d : ℕ) (a : (Fin d → K) → S) (c : (Fin d → K) → T) (Q : Matrix (Fin d) (Fin d) E),
      ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
        Y.Matched ρ τ → HasCommonCharts a c Q
          (fun x => (ρ.affineMatrix (CommAlgCat.of F K) (r x)).val)
          (fun x => (τ.affineMatrix (CommAlgCat.of F K) (s x)).val) := by
  let := P.connected.isAffineHom
  let := P.connected.smooth
  have : IsAffineHom (Iₖ).X.hom := by
    change IsAffineHom (Limits.pullback.snd P.I.X.hom b)
    infer_instance
  have : IsAffine (Iₖ).X.left := isAffine_of_isAffineHom (Iₖ).X.hom
  have hI : Smooth (Iₖ).X.hom := by
    change Smooth (Limits.pullback.snd P.I.X.hom b)
    infer_instance
  obtain ⟨E, _, _, _, _, e, he⟩ := hc
  let u := Lie.kernelBaseChangeLinearEquiv F K P.I E
  let v := e.trans u.symm
  obtain ⟨d, a, c, Q, h⟩ := exists_common_regular hj hI f g v
  refine ⟨E, inferInstance, inferInstance, inferInstance, d, a, c, Q, ?_⟩
  intro n ρ τ hρτ
  obtain ⟨A, hA⟩ := he hρτ
  let σ := (ρ.pullAlong b).restrict i
  let π := τ.restrict P.i
  have hp : IsClosedSubgroup π := P.closedI.comp hρτ.2.1
  refine h (ρ := σ) (τ := π.pullAlong b) ?_ ?_
    (tangentTrace_pullAlong_nondegenerate π K P.connected hp) A ?_
  · refine ⟨(matrix_laws ρ r).1, (matrix_laws ρ r).2, fun x => ?_⟩
    dsimp only
    rw [hf, modelMap_matrix]
  · refine ⟨(matrix_laws τ s).1, (matrix_laws τ s).2, fun x => ?_⟩
    dsimp only
    rw [hg, MatrixRepresentation.affineMatrix_pullAlong]
    exact congrArg Units.val (τ.affineMatrix_restrict P.i _ _).symm
  · intro X
    rw [MatrixRepresentation.kernelDifferential_pullAlong]
    exact (hA X).trans (congrArg (π.kernelDifferential E) (u.apply_symm_apply (e X)).symm)

end Field

/-- A smooth closed local model with compatible Lie kernels supplies
the charts for all matched representations simultaneously. -/
theorem localChartsAt_of_model (x : WidePoints P.H) (p : Place F)
    {J : GroupScheme (Spec (CommRingCat.of (placeCompletion F p)))} [IsAffineHom J.X.hom]
    (i : J ⟶ (GroupScheme.baseChange (algebraBaseMap F (placeCompletion F p))).obj Y.B)
    (hj : Smooth J.X.hom) (hi : IsClosedSubgroup i)
    (hr : (modelMap (placeCompletion F p) i).range = Y.localStabilizer x p)
    (hc : Y.CompatibleDifferentials i) : Y.LocalChartsAt x p := by
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  let := Y.reductive.isAffineHom
  let := P.reductive.isAffineHom
  let := P.connected.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  obtain ⟨f, hf⟩ := (Y.stabilizer_isPlacewise x).atOnly_of_model p i hi hr
  obtain ⟨g, hg⟩ := atOnly_image p P.i P.closedI
  let r := (AdelicGroupPoints.atPlace F Y.B p).toMonoidHom
  let s := (AdelicGroupPoints.atPlace F P.H p).toMonoidHom
  have hcomp : letI := chartNorm p; CompleteSpace (placeCompletion F p) := by
    let := chartNorm p
    let := (chartField_at p).1
    infer_instance
  cases p with
  | inl w =>
    let := chartNorm (F := F) (.inl w)
    let : CompleteSpace (placeCompletion F (.inl w)) := hcomp
    exact Y.common_of_compatible (K := placeCompletion F (.inl w)) i hj hc r s f g hf hg
  | inr v =>
    let := chartNorm (F := F) (.inr v)
    let : CompleteSpace (placeCompletion F (.inr v)) := hcomp
    exact Y.common_of_compatible (K := placeCompletion F (.inr v)) i hj hc r s f g hf hg

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
