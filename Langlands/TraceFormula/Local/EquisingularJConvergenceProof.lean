import Langlands.TraceFormula.Local.EquisingularJConvergenceStatement
import Langlands.TraceFormula.Local.EquisingularJBoundsProof
import Langlands.TraceFormula.Local.TwistedOrbitModulusProof
import Langlands.Representation.Hecke.TestFunction

/-! # Reduction of all analytic laws to ordinary orbital mass -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal Pointwise

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

namespace EquisingularJConvergence

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}

theorem map_unipotent (i : M ⟶ G) {z : rationalPoints M} (hz : IsUnipotentRational z) :
    IsUnipotentRational (rationalPoints.map i z) := by
  intro r ρ
  have hρ : (MatrixRepresentation.rationalMatrix (i ≫ ρ)) z = ρ.rationalMatrix (rationalPoints.map i z) := by
    rw [MatrixRepresentation.rationalMatrix_apply, MatrixRepresentation.rationalMatrix_apply,
      Grp.comp_hom_hom, ← Category.assoc]
    rfl
  rw [← hρ]
  exact hz _ (i ≫ ρ)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G}

/-- The full Levi with zero height space in arbitrary index and height universes. -/
def whole (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (K : OpenSubgroup (rationalPoints G)) (hc : IsCompact (K : Set (rationalPoints G))) :
    ParabolicHeights θ θ (ULift.{v} Unit) (ULift.{w} (Fin 0) → ℝ) where
  base := ⟨()⟩
  parabolic := fun _ => fullLevi hG θ hθ K.toSubgroup hc
  sameLevi := fun _ => rfl
  sameSpace := fun _ => rfl
  sameCompact := fun _ => rfl
  openCompact := K.isOpen
  factor := fun _ g => ⟨g, 1, 1, by change g = g * 1 * 1; simp⟩
  project := 0
  height := fun _ _ => 0
  height_eq := fun _ _ _ _ => rfl

variable {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [LocallyOfFiniteType G.X.hom] in
theorem density_one [Subsingleton V] (D : ParabolicHeights θ θ I V) (dV : Measure V)
    [dV.IsAddHaarMeasure] (hV : dV Set.univ = 1) {p : rationalPoints G}
    (C : PointCentralizer θ (D.point p)) (hs : D.EquisingularAt C)
    (f : SchwartzBruhat (rationalPoints G)) (x : rationalPoints G) :
    D.centralizerDensity dV C hs 1 f (leftQuotientMap _ x) = f ((rationalTwist θ).conj x (D.point p)) := by
  have hu : convexHull ℝ (Set.range (fun i => -D.height i x)) = Set.univ :=
    Set.eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y (-D.height D.base x)]
      exact subset_convexHull ℝ _ (Set.mem_range_self D.base)
  have hw : D.centralizerWeight dV C hs (leftQuotientMap _ x) = 1 := by
    change arthurWeight dV (fun i => -D.height i x) = 1
    rw [arthurWeight, hu, measureReal_def, hV, ENNReal.toReal_one]
  have hk : neutralPoints C.i ≤ (1 : rationalPoints G →* ℂˣ).ker := fun _ _ => rfl
  rw [ParabolicHeights.centralizerDensity, hw, weightedOrbit, dite_eq_left hk]
  change (1 : ℂ) * f ((rationalTwist θ).conj x (D.point p)) * ((1 : ℝ) : ℂ) = _
  simp

end EquisingularJConvergence

open EquisingularJConvergence

set_option maxHeartbeats 1400000 in
/-- The only ordinary orbital mass condition needed for the equisingular laws is
also a consequence of their special case with the whole group as Levi. -/
theorem equisingularJConvergence : EquisingularJConvergenceStatement.{u,v,w} := by
  constructor
  · intro laws F _ _ _ _ _ G _ _ _ hG θ hθ s A z hz hu p hp C dg _ m S hS
    obtain ⟨K, hc, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints G)).mp (BruhatTits.rationalPoint_isLocallyProfinite F G)).2 Set.univ
        (by exact Filter.univ_mem)
    let D := whole.{u,v,w} hG hθ K hc
    obtain ⟨y, rfl⟩ := hz
    let J : D.Jordan p := {
      s := s
      levi := A
      ambient := A
      j := 𝟙 (identityComponent A.Z)
      commutes := by
        change 𝟙 _ ≫ identityComponentι A.Z ≫ A.i = identityComponentι A.Z ≫ A.i ≫ 𝟙 G ≫ 𝟙 G
        simp
      u := y
      unipotent := hu
      jordan := hp }
    have hs : D.EquisingularAt (p := p) C := by
      refine ⟨identityComponentι C.Z ≫ C.i, ?_⟩
      change (identityComponentι C.Z ≫ C.i) ≫ 𝟙 G ≫ 𝟙 G = _
      simp
    have hV : (volume : Measure (ULift.{w} (Fin 0) → ℝ)) Set.univ = 1 := by
      rw [volume_pi]
      exact Measure.pi_empty_univ _
    have hSK : IsCompact (S * (K : Set (rationalPoints G))) := hS.mul hc
    let f := Hecke.TestFunction.characteristic ⟨hSK.isClosed, K.isOpen.mul_left⟩ hSK
    have hf : ∀ x ∈ S, f x = 1 := by
      intro x hx
      have hxK : x ∈ S * (K : Set (rationalPoints G)) := ⟨x, hx, 1, K.one_mem, mul_one x⟩
      exact Set.indicator_of_mem hxK (fun _ => (1 : ℂ))
    have hint := (laws D volume J C hs m 1 continuous_const).1 f
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono ?_) (hint.measure_norm_ge_lt_top (by norm_num : (0:ℝ) < 1))
    intro q hq
    induction q using Quotient.inductionOn with
    | h x =>
      change 1 ≤ ‖D.centralizerDensity volume C hs 1 f (leftQuotientMap _ x)‖
      rw [density_one D volume hV C hs f x, hf ((rationalTwist θ).conj x (D.point p)) hq,
        norm_one]
  · intro mass F _ _ _ _ _ G M _ _ _ _ _ θ τ I _ V _ _ _ _ _ D dV _ p J C hs dg _ m ω hω
    let L := D.parabolic D.base
    let i := L.levi ≫ L.incl
    let z := rationalPoints.map (identityComponentι J.levi.Z ≫ J.levi.i) J.u
    have hz : rationalPoints.map i z ∈ neutralPoints J.ambient.i := by
      refine ⟨rationalPoints.map J.j J.u, ?_⟩
      have e := congrArg (fun f => rationalPoints.map f J.u) J.commutes
      simpa [z, i, L, rationalPoints.map_apply, Category.assoc] using e
    have hp : D.point p = rationalPoints.map i z * D.point J.s := by
      change L.chart.j p = _ * L.chart.j J.s
      conv_lhs => rw [show p = z * J.s from J.jordan]
      rw [L.origin, L.origin, map_mul, mul_assoc, L.points z]
    obtain ⟨-, hscale, hvan, hbound⟩ := equisingularJBounds D dV J C hs m ω hω
    have fin := mass L.reductive L.finiteOrder J.ambient hz (map_unipotent i J.unipotent) hp C m
    have h := hbound (by
      by_cases hk : neutralPoints C.i ≤ ω.ker
      · refine Or.inr (Or.inr (fun S hS => ⟨fin S hS, ?_⟩))
        exact (twistedOrbitModulus L.reductive L.finiteOrder C ω hk hω).2 S hS
      · refine Or.inr (Or.inl (fun f => ?_))
        rw [weightedOrbit, dite_eq_right hk]
        exact integrable_zero _ _ _)
    exact ⟨h.1, h.2.1, h.2.2, hscale, hvan⟩

end Langlands.TraceFormula.Local
