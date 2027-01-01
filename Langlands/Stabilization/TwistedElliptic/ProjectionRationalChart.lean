import Langlands.Stabilization.TwistedElliptic.ProjectionKernelParameters

/-! # The rational projected chart and its reference dimension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {F : Type u} [Field F] {K : Type u} [NontriviallyNormedField K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : U.toGrp ⟶ G} {p : G ⟶ H}
  [IsAffineHom G.X.hom] {k d r n m : ℕ}

local instance (priority := high) frameKernel {R : Type u} [Field R]
    {J : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom J.X.hom]
    {L : Type u} [CommRing L] [Algebra R L] : AddCommMonoid (Additive (lieKernel J L)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup J)).toAddCommMonoid

variable [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom]
  (c : RegularParameters (F := K) ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K r)

/-- The coordinates of a changed frame on the original group over the extension field. -/
def RegularParameters.rationalFrame (L : (Fin d → K) ≃ₗ[K] (Fin r → K)) :
    (Fin d → K) ≃ₗ[K] Additive (lieKernel G K) := by
  let w := L.trans c.tangent
  exact w.trans (Lie.kernelBaseChangeLinearEquiv F K G K)

variable [CharZero F] [CompleteSpace K]
  [IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.left]
  [IsAffineHom H.X.hom] {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {S : Subgroup B} {T : Subgroup C}
  {f : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K ≃ₜ* S}
  {M : B → Matrix (Fin n) (Fin n) K} {P : B → Matrix (Fin m) (Fin m) K}
  {N : C → Matrix (Fin m) (Fin m) K}

section Projected

variable [IsAffineHom U.toGrp.X.hom] [IsAffine U.toGrp.X.left]
  {ρ : MatrixRepresentation G (Fin n)} {τ : MatrixRepresentation H (Fin m)}
  (u : RegularParameters U.toGrp K k)
  (hm : Realizes f M (ρ.pullAlong (algebraBaseMap F K)))
  (hp : Realizes f P ((τ.restrict p).pullAlong (algebraBaseMap F K)))
  {q : S →* T} {s : (Fin k → K) → S}
  (a : ProjectionChartPair (c.chartOf (ρ.pullAlong (algebraBaseMap F K)) f M hm.2.2)
    (c.chartOf ((τ.restrict p).pullAlong (algebraBaseMap F K)) f P hp.2.2) N q s
    (u.matrixDerivative (ρ.restrict i)) d)

include c u hm hp a in
theorem RegularParameters.projected_gram (h : CentralSequence i p) (hU : IsTorus U.toGrp)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ) :
    a.image.RegularGram ∧ Nonempty (Module.Basis (Fin d) K (Additive (lieKernel H K))) := by
  unfold Chart.RegularGram
  rw [← Chart.gramOf_tangent]
  refine h.quotient_gram hU hG hH u.tangent (c.rationalFrame a.coord) ?_ τ
    (tangentTrace_nondegenerate τ K hH hτ) _ ?_
  · intro x
    apply Lie.kernelDifferential_injective ρ hρ.mono_overHom
    have e := c.pair_kernel hm hp a x
    rw [MatrixRepresentation.kernelDifferential_pullAlong, u.matrixDerivative_apply] at e
    exact e.trans (ρ.tangentMatrix_restrict i (u.tangent x).toMul)
  · intro j
    rw [c.pair_image hm hp a j, MatrixRepresentation.kernelDifferential_pullAlong]
    rfl

end Projected

omit [IsAffineHom H.X.hom] [CharZero F] [CompleteSpace K]
  [IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.left] in
theorem pullAlong_injective {ρ : MatrixRepresentation G (Fin n)} (hρ : IsClosedSubgroup ρ)
    (E : Type u) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E] :
    Function.Injective ((ρ.pullAlong (algebraBaseMap F K)).kernelDifferential E) := by
  intro x y h
  rw [MatrixRepresentation.kernelDifferential_pullAlong,
      MatrixRepresentation.kernelDifferential_pullAlong] at h
  exact (Lie.kernelBaseChangeLinearEquiv F K G E).injective
    (Lie.kernelDifferential_injective ρ hρ.mono_overHom h)

theorem exists_reference_chart {ρ : MatrixRepresentation G (Fin n)}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (e : overClosure H ≅ overClosure G)
    (hρ : IsClosedSubgroup ρ) (hm : Realizes f M (ρ.pullAlong (algebraBaseMap F K)))
    (a : Module.Basis (Fin d) K (Additive (lieKernel H K))) :
    ∃ t : Chart S M d, t.RegularGram := by
  have := hG.smooth
  have h : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  obtain ⟨l, ⟨z⟩⟩ := exists_regularParameters ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K h
  have he : d = l := dim_of_geometric hH hG e a
    (z.basis.map (Lie.kernelBaseChangeLinearEquiv F K G K))
  subst l
  exact ⟨_, hm.gram_ne_zero z (tangentTrace_pullAlong_nondegenerate ρ K hG hρ)⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity
