import Langlands.Stabilization.TwistedElliptic.InnerLocalTest
import Langlands.Stabilization.TwistedElliptic.InnerGeometricInclusion
import Langlands.Stabilization.TwistedElliptic.InnerLocalModel

/-! # Local stabilizer models by descent and common comparison charts -/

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

/-- A smooth closed subgroup of the ambient group over the completion,
with the prescribed point image and common differential comparison. -/
def HasLocalModel (x : WidePoints P.H) : Prop :=
  ∃ (J : GroupScheme (Spec (CommRingCat.of V))) (_ : IsAffineHom J.X.hom)
    (j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F V)).obj Y.B),
    Smooth J.X.hom ∧ IsClosedSubgroup j ∧ (modelMap V j).range = Y.localStabilizer x p ∧
    Y.CompatibleDifferentials j

private theorem compatible_of_recovery {k E : Type u} [Field k] [Field E]
    [Algebra F k] [Algebra F E] [Algebra k E] [IsScalarTower F k E]
    [Algebra K E] [IsScalarTower F K E]
    {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
    (j : J ⟶ baseChanged F k Y.B) (r : baseChanged k E J ≅ baseChanged F E P.I)
    (z : Lie.AffinePoints P.H E)
    (hr : (GroupScheme.baseChange (algebraBaseMap k E)).map j =
      r.hom ≫ comparisonInclusion k Y.e z P.i) : Y.CompatibleDifferentials j := by
  have := P.connected.isAffineHom
  obtain ⟨l, w, hl⟩ := recovery_differential Y.e z P.i j r hr
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, l, ?_⟩
  intro n ρ τ hm
  obtain ⟨_, _, A, hA⟩ := hm
  obtain ⟨C, hC⟩ := intertwine_tangent Y.reductive Y.e ρ τ A hA j P.i w
  exact ⟨C, fun X => hC X.toMul (l X).toMul (hl X)⟩

private theorem hasLocalModel_over (E : Type u) [Field E] [Algebra V E]
    [IsAlgClosed E] [Algebra.IsAlgebraic V E] [Algebra F E] [IsScalarTower F V E]
    (hx : P.Admissible D x) : Y.HasLocalModel p x := by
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
  refine ⟨J, inferInstance, j, hj, hc, ?_, Y.compatible_of_recovery j r z hr⟩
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

/-- Descend the inverse image of the stable subgroup under the evaluated
inner comparison at a place. -/
theorem hasLocalModel (hx : P.Admissible D x) : Y.HasLocalModel p x := by
  let := (placeCompletion.isField F p).toField
  exact Y.hasLocalModel_over p (AlgebraicClosure V) hx

/-- The local charts exist at every place of every admissible representative. -/
theorem localChartsAt (hx : P.Admissible D x) : Y.LocalChartsAt x p := by
  obtain ⟨J, ha, j, hj, hc, hpoint, hd⟩ := Y.hasLocalModel p hx
  exact Y.localChartsAt_of_model x p j hj hc hpoint hd

end Enlargement.Inner

/-- Once the connected normalization and the comparison away from finitely
many places are available, the local conditions follow from admissibility. -/
theorem specialTransport_of_outsideMap (htam : ConnectedTamagawaStatement.{u})
    (hout : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
      (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
      {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
      ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
        ∃ s e, Y.OutsideMap x s e) :
    SpecialTransportStatement.{u} := by
  apply specialTransport_of_localCharts htam
  intro F _ _ G hG θ L D q M R P hq Y x hx
  exact ⟨fun p => Y.localChartsAt p hx, hout hG D P hq Y x hx⟩

end Langlands.Stabilization.TwistedElliptic
