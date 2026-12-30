import Langlands.TraceFormula.Local.ArthurPositionStatement

/-! # A finite outer sum for twisted Arthur descent -/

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

set_option maxHeartbeats 1900000 in
/-- Reduce the outer orbit in Arthur descent to a fixed finite list of
representatives, with integrable slices on the two remaining quotients. -/
def ArthurFiniteDescentStatement : Prop :=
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
    let i := (X.A.parabolic X.A.base).chart.i
    let u₀ := i (rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u)
    let l := 𝓝[offRootWalls R a F X.χ] (1 : Torus F T)
    l.NeBot ∧
    ∃ (n : ℕ) (α : Fin n → ↥((restrictedRoots a R).erase 0)) (q : a → ℝ),
      n + Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential τ J.s)) =
        Module.finrank F (LinearMap.ker (LinearMap.id - adjointDifferential θ (X.A.point J.s))) ∧
      (∀ ξ, projectedRho a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β) ξ =
        q ξ • ξ) ∧
      ∃ (zh : Z ≤ H) (hk : H ≤ K) (dh : Measure H) (m₃ : OrbitMeasure dg K)
        (m₁ : OrbitMeasure dh (Z.subgroupOf H)) (m₂ : OrbitMeasure m₃.dh (H.subgroupOf K)),
        dh.IsHaarMeasure ∧ dh.IsMulRightInvariant ∧
        MeasurePreserving (Subgroup.subgroupOfEquivOfLe zh) m₁.dh m.dh ∧
        MeasurePreserving (Subgroup.subgroupOfEquivOfLe hk) m₂.dh dh ∧
        (∃ A : LeftQuotient (Z.subgroupOf H) → H,
          Measurable A ∧ Function.RightInverse A (leftQuotientMap _)) ∧
        (∃ B : LeftQuotient (H.subgroupOf K) → K,
          Measurable B ∧ Function.RightInverse B (leftQuotientMap _)) ∧
        ∀ ω : rationalPoints G →* ℂˣ,
        Continuous (fun g => (ω g : ℂ)) → ∀ f : SchwartzBruhat (rationalPoints G),
        ∃ (N : ℕ) (Y : Fin N → rationalPoints G) (mass : Fin N → ℝ),
        (∀ i, 0 < mass i) ∧
        ∀ᶠ t in l, ∀ (A : LeftQuotient (Z.subgroupOf H) → H)
          (B : LeftQuotient (H.subgroupOf K) → K),
          Measurable A → Function.RightInverse A (leftQuotientMap _) →
          Measurable B → Function.RightInverse B (leftQuotientMap _) →
          let d := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (∏ k, (1 - (eval (X.χ (α k)) t : F))))
          let b := perturbationBase a F X.χ t
          let c := fun L : leviSpaces R a =>
            let U := R.filter fun β => restrictedRoot L.val β = 0
            let r := Module.finrank ℝ a - Module.finrank ℝ L.val
            ∑ B ∈ ((restrictedRoots a U).erase 0).powersetCard r,
              (gramVolume (fun ξ : B => (ξ : a)) : ℂ) *
                ∏ ξ ∈ B, ((q ξ * Real.log (b ξ) / 2 : ℝ) : ℂ)
          let W := fun x y => (ω ((B x).val * y) : ℂ) *
            ∑ L : leviSpaces R a, c L * (X.weight L ((B x).val * y) : ℂ)
          let V := fun v x y => if Z ≤ ω.ker then
              (ω (A v).val : ℂ) * f ((rationalTwist θ).conj y
                (((B x).val⁻¹ * (i (X.cen t) * ((A v).val⁻¹ * u₀ * (A v).val)) * (B x).val) *
                  X.A.point J.s))
            else 0
          (∀ j x, Integrable (fun v => V v x (Y j)) m₁.ν) ∧
          (∀ j, Integrable (fun z => W z.1 (Y j) * V z.2 z.1 (Y j)) (m₂.ν.prod m₁.ν)) ∧
          X.arthurSum J Q C m ω f t = (d : ℂ) * sqrtDiscriminant θ (X.A.point J.s) *
            ∑ j, (mass j : ℂ) * ∫ x, W x (Y j) * (∫ v, V v x (Y j) ∂m₁.ν) ∂m₂.ν

end Langlands.TraceFormula.Local
