import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.Endoscopy.Weighted.LieClassChangeProof

/-! # Local weighted orbital integrals at semisimple equisingular points -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A nonempty finite family of rational parabolics with the same twisted Levi
and compact open subgroup. The projected logarithmic height is specified on
every Iwasawa decomposition. The intended index set consists of all parabolic
spaces for that Levi and `V` is the relative real space. -/
structure ParabolicHeights (θ : G ≅ G) (τ : M ≅ M) (I : Type v) [Finite I] (V : Type w)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  base : I
  parabolic : I → LeviCoordinates θ τ
  sameLevi : ∀ i, (parabolic i).chart.i = (parabolic base).chart.i
  sameSpace : ∀ i, (parabolic i).chart.j = (parabolic base).chart.j
  sameCompact : ∀ i, (parabolic i).chart.K = (parabolic base).chart.K
  openCompact : IsOpen ((parabolic base).chart.K : Set (rationalPoints G))
  factor : ∀ i g, ∃ (m : rationalPoints M) (n : (parabolic i).chart.U)
    (k : (parabolic i).chart.K), g = (parabolic i).chart.i m * n.val * k.val
  project : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V
  height : I → rationalPoints G → V
  height_eq : ∀ i (m : rationalPoints M) (n : (parabolic i).chart.U)
    (k : (parabolic i).chart.K),
    height i ((parabolic i).chart.i m * n.val * k.val) = project (localHeight M m).toAdd

namespace ParabolicHeights

variable (D : ParabolicHeights θ τ I V)

/-- The ambient point in the common left chart of the twisted Levi. -/
def point (p : rationalPoints M) : rationalPoints G := (D.parabolic D.base).chart.j p

/-- The connected centralizer factors through the Levi as a group scheme. -/
def Equisingular {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) : Prop :=
  ∃ j : identityComponent S.Z ⟶ M, j ≫ (D.parabolic D.base).levi ≫
    (D.parabolic D.base).incl = identityComponentι S.Z ≫ S.i

set_option maxHeartbeats 480000 in
/-- Hull volume on the connected-centralizer quotient. Left translation by
an element of the Levi moves all the vertices by the same vector. -/
def orbitWeight (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S) :
    LeftQuotient (neutralPoints S.i) → ℝ :=
  descend _ (fun g => arthurWeight dV (fun i => -D.height i g)) (by
    intro h g
    obtain ⟨j, hj⟩ := hs
    obtain ⟨z, hz⟩ := h.property
    let m := rationalPoints.map j z
    have hm : (D.parabolic D.base).chart.i m = h.val := by
      rw [(D.parabolic D.base).points, ← hz, ← hj]
      rfl
    have ht : (fun i => -D.height i (h.val * g)) =
        fun i => -D.project (localHeight M m).toAdd + -D.height i g := by
      funext i
      obtain ⟨a, n, k, rfl⟩ := D.factor i g
      rw [← hm, ← D.sameLevi i, ← mul_assoc, ← mul_assoc, ← map_mul,
        D.height_eq, D.height_eq]
      simp [map_mul]
      exact add_comm _ _
    rw [ht, arthurWeight_add_const])

/-- The character-weighted restriction times the geometric weight. The
restriction is zero if the character is nontrivial on the neutral points. -/
def density (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G))
    (q : LeftQuotient (neutralPoints S.i)) : ℂ :=
  weightedOrbit (rationalTwist θ) (D.point p)
    (schemeCentralizer G θ (D.point p) S.Z S.i S.represents).2.1 ω f q *
    (D.orbitWeight dV S hs q : ℂ)

/-- The semisimple equisingular formula with the square root of the absolute
discriminant and no component index. Convergence is a separate assertion. -/
def semisimpleJ [IsAffineHom G.X.hom] (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
    {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  sqrtDiscriminant θ (D.point p) * ∫ q, D.density dV S hs ω f q ∂m.ν

end ParabolicHeights

end Langlands.TraceFormula.Local
