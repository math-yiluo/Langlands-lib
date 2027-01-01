import Langlands.Stabilization.TwistedElliptic.SpecialProjectionTangent

/-! # Local stabilizer models with tangent recovery -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity GeometricTransport GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000

namespace Enlargement.Inner

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D)
  {x : WidePoints P.H} (p : Place F)

local notation "K" => AlgebraicClosure F
local notation "V" => placeCompletion F p

private local instance (priority := high) modelPointsTopology {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [t : TopologicalSpace A] (B : GroupScheme (Spec (CommRingCat.of R))) :
    TopologicalSpace (Lie.AffinePoints B A) :=
  @GroupScheme.affinePointsTopologicalSpace _ B (CommAlgCat.of R A) t

/-- A local group with an identification on the subgroup supported at the
chosen place and a tangent recovery over a further field. -/
def HasTangentModel (x : WidePoints P.H) : Prop :=
  letI := P.connected.isAffineHom
  ∃ (J : GroupScheme (Spec (CommRingCat.of V))) (_ : IsAffineHom J.X.hom)
    (j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F V)).obj Y.B)
    (e : Lie.AffinePoints J V ≃ₜ* atOnly (Y.stabilizer x) p),
    Smooth J.X.hom ∧ (∀ u, AdelicGroupPoints.atPlace F Y.B p (e u).val = modelMap V j u) ∧
      ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : Algebra V E) (_ : IsScalarTower F V E)
        (_ : Algebra K E) (_ : IsScalarTower F K E), Nonempty (Y.TangentRecovery j E)

private theorem hasTangentModel_over (E : Type u) [Field E] [Algebra V E]
    [IsAlgClosed E] [Algebra.IsAlgebraic V E] [Algebra F E] [IsScalarTower F V E]
    (hx : P.Admissible D x) : Y.HasTangentModel p x := by
  let := (placeCompletion.isField F p).toField
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap F V).injective
  have : IsGalois V E := isGalois_iff.mpr ⟨inferInstance, ⟨fun _ => IsAlgClosed.splits _⟩⟩
  let a : K →ₐ[F] E := IsAlgClosed.lift
  let : Algebra K E := a.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun t => (a.commutes t).symm
  let B := baseChanged F V Y.B
  let z := Lie.affineMap P.H ((localTest p E).restrictScalars F) x
  let i := comparisonInclusion V Y.e z P.i
  let b := Lie.affineBaseChangeEquiv F V Y.B E
  have hm (g : Lie.AffinePoints B E) : g ∈ pointImage i ↔ b g ∈ Y.testStabilizer p E x :=
    mem_comparisonInclusion V Y.e z P.i g
  have hs (σ : E ≃ₐ[V] E) (g : Lie.AffinePoints B E) (hg : g ∈ pointImage i) :
      Lie.affineMap B σ.toAlgHom g ∈ pointImage i := by
    apply (hm _).mpr
    unfold b B
    rw [Lie.affineBaseChangeEquiv_naturality]
    exact Y.testStabilizer_galois p E hx σ ((hm _).mp hg)
  have := Y.reductive.isAffineHom
  have := P.connected.smooth
  have : IsAffineHom B.X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd Y.B.X.hom (algebraBaseMap F V)))
  have : Smooth (baseChanged F E P.I).X.hom := inferInstanceAs
    (Smooth (Limits.pullback.snd P.I.X.hom (algebraBaseMap F E)))
  obtain ⟨J, j, r, ha, hj, hc, hr, hpoint⟩ := exists_descent_of_pointImage
    (comparisonInclusion_closed V Y.e z P.closedI) hs
  have : IsAffine J.X.left := ha
  have : IsAffineHom J.X.hom := isAffineHom_of_isAffine _
  have := P.connected.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨l, w, hl⟩ := recovery_differential Y.e z P.i j r hr
  suffices h : (modelMap V j).range = Y.localStabilizer x p by
    obtain ⟨e, he⟩ := (Y.stabilizer_isPlacewise x).atOnly_of_model p j hc h
    exact ⟨J, inferInstance, j, e, hj, he, E, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, l, w, hl⟩
  let v := Lie.affineBaseChangeEquiv F V Y.B V
  ext g
  obtain ⟨y, rfl⟩ := v.surjective g
  have hv : v y ∈ (modelMap V j).range ↔
      y ∈ (J.affinePointsTarget j (CommAlgCat.of V V)).range := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, v.injective ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, congrArg v ht⟩
  rw [hv, hpoint, hm, Y.mem_localStabilizer_iff_test p E hx]
  have he : b (Lie.affineMap B (Algebra.ofId V E) y) =
      Lie.affineMap Y.B (IsScalarTower.toAlgHom F V E) (v y) :=
    Lie.affineBaseChangeEquiv_naturality F V Y.B (Algebra.ofId V E) y
  rw [he]


theorem hasTangentModel (hx : P.Admissible D x) : Y.HasTangentModel p x := by
  let := (placeCompletion.isField F p).toField
  exact Y.hasTangentModel_over p (AlgebraicClosure V) hx

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
