import Langlands.TraceFormula.Local.ArthurRadicalDescentStatement
import Langlands.TraceFormula.Local.ArthurRadicalJacobianStatement

/-! # Displacement in twisted Arthur descent -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w

set_option maxHeartbeats 2200000 in
/-- After displacement of the radical coordinate only the scalar and the
weight depend on the perturbation. The test and the orbit variables are fixed. -/
def ArthurDisplacedDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T), X.HasAdjointWeights →
    ∀ {p : rationalPoints M} (J : X.A.Jordan p) (Q : ArthurCorrection J R a)
      (C : PointCentralizer τ p),
    (∀ β ∈ Q.roots, ∃ c : ℝ, restrictedRoot a (Q.coroot β) = c • restrictedRoot a β) →
    ∀ {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure] (m : OrbitMeasure dg (X.stabilizer C)),
    let Z := X.stabilizer C
    let H := X.stabilizer (PointCentralizer.ofSemisimple J.levi)
    let K := neutralPoints J.ambient.i
    let P := X.A.parabolic X.A.base
    let U := P.chart.U.subgroupOf K
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    l.NeBot ∧
    ∃ (n : ℕ) (α : Fin n → ↥((restrictedRoots a R).erase 0)) (q : a → ℝ),
      n + Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential τ J.s)) =
        Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point J.s))) ∧
      (∀ ξ, projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) ξ =
        q ξ • ξ) ∧
      ∃ (zh : Z ≤ H) (dh : Measure H) (m₁ : OrbitMeasure dh (Z.subgroupOf H)),
        dh.IsHaarMeasure ∧ dh.IsMulRightInvariant ∧
        MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) m₁.dh m.dh ∧
        (∃ A : LeftQuotient (Z.subgroupOf H) → H,
          Measurable A ∧ Function.RightInverse A (leftQuotientMap _)) ∧
        IsClosed (U : Set K) ∧
        ∀ (dn : Measure U) [dn.IsHaarMeasure] (ω : rationalPoints G →* ℂˣ),
        Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
        ∃ (N : ℕ) (Y : Fin N → rationalPoints G) (mass : Fin N → ℝ),
        (∀ i, 0 < mass i) ∧
        let S : Submodule F (Additive (lieKernel P.U F)) :=
          LinearMap.ker ((LinearMap.id : Module.End F (Additive (lieKernel P.U F))) -
            Lie.targetMapLinear (P.action J.s).hom F)
        ∀ᶠ t in l,
          let B := Lie.targetMapLinear (P.action (X.cen t * p)).inv F
          ∃ (hB : ∀ x ∈ S, B x ∈ S) (g : H → U → U),
            let D := (LocalField.residueNormalizedAbsoluteValue F
              (LinearMap.det ((LinearMap.id : S →ₗ[F] S) - (B.restrict hB : S →ₗ[F] S)))).toNNReal
            0 < D ∧ Measurable (Function.uncurry g) ∧
            (∀ (h : H) (x z : U),
              let b := i (X.cen t) * (h.val⁻¹ * u₀ * h.val)
              g h x = z ↔ z.val.val⁻¹ * b * z.val.val = b * x.val.val) ∧
            ∀ A : LeftQuotient (Z.subgroupOf H) → H,
              Measurable A → Function.RightInverse A (leftQuotientMap _) →
              let d := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
                (∏ k, (1 - (eval (X.χ (α k)) t : F))))
              let b := perturbationBase a F X.χ t
              let c := fun L : leviSpaces R a =>
                let U := R.filter fun β => restrictedRoot L.val β = 0
                let r := Module.finrank ℝ a - Module.finrank ℝ L.val
                ∑ B ∈ ((restrictedRoots a U).erase 0).powersetCard r,
                  (gramVolume (fun ξ : B => (ξ : a)) : ℂ) *
                    ∏ ξ ∈ B, ((q ξ * Real.log (b ξ) / 2 : ℝ) : ℂ)
              let W := fun v x y =>
                let n := g (A v) x
                (ω (n.val.val * y) : ℂ) *
                  ∑ L : leviSpaces R a, c L * (X.weight L (n.val.val * y) : ℂ)
              let V := fun v (x : U) y => if Z ≤ ω.ker then
                  (ω (A v).val : ℂ) * f ((rationalTwist θ).conj y
                    (((A v).val⁻¹ * u₀ * (A v).val * x.val.val) * X.A.point J.s))
                else 0
              (∀ j, Integrable (fun z => W z.1 z.2 (Y j) * V z.1 z.2 (Y j)) (m₁.ν.prod dn)) ∧
              X.arthurSum J Q C m ω f t = ((d / (D : ℝ) : ℝ) : ℂ) *
                sqrtDiscriminant θ (X.A.point J.s) * ∑ j, (mass j : ℂ) *
                  ∫ z, W z.1 z.2 (Y j) * V z.1 z.2 (Y j) ∂m₁.ν.prod dn

end Langlands.TraceFormula.Local
