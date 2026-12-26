import Langlands.TraceFormula.Local.Equisingular
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Local weighted orbital integrals at equisingular points

The integral of Mœglin–Waldspurger II.1.2, first case, for an arbitrary
equisingular point `γ = uη` of a twisted Levi space over a nonarchimedean
local field. The full twisted centralizer of the point is represented
without a semisimplicity condition, and the discriminant is that of the
semisimple part of the Jordan decomposition. -/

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

section Centralizer

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A smooth affine model of the full twisted centralizer of an arbitrary
rational point, without a semisimplicity condition. -/
structure PointCentralizer (θ : G ≅ G) (p : rationalPoints G) where
  Z : GroupScheme (Spec (CommRingCat.of F))
  [smooth : Smooth Z.X.hom]
  [affine : IsAffineHom Z.X.hom]
  i : Z ⟶ G
  represents : (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i

attribute [instance] PointCentralizer.smooth PointCentralizer.affine

/-- The centralizer model underlying a semisimple model. -/
def PointCentralizer.ofSemisimple {θ : G ≅ G} {p : rationalPoints G}
    (S : SemisimpleModel θ p) : PointCentralizer θ p where
  Z := S.Z
  i := S.i
  represents := S.represents

/-- Unipotence of a rational point: `ρ(u) - 1` is nilpotent in every finite
dimensional algebraic matrix representation `ρ`. -/
def IsUnipotentRational (u : rationalPoints G) : Prop :=
  ∀ (r : ℕ) (ρ : MatrixRepresentation G (Fin r)),
    IsNilpotent ((ρ.rationalMatrix u : Matrix (Fin r) (Fin r) F) - 1)

theorem isUnipotentRational_one : IsUnipotentRational (1 : rationalPoints G) := by
  intro r ρ
  rw [map_one, Units.val_one, sub_self]
  exact IsNilpotent.zero

end Centralizer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace ParabolicHeights

variable (D : ParabolicHeights θ τ I V)

/-- The Jordan decomposition `p = u s` of a rational point of the twisted Levi
in its left chart. The point `s` is semisimple in the Levi and its image is
semisimple in the ambient space; `u` is a unipotent rational point of the
neutral Levi centralizer of `s`, and `j` is the inclusion of the neutral
Levi centralizer of `s` in its neutral ambient centralizer. -/
structure Jordan (p : rationalPoints M) where
  s : rationalPoints M
  levi : SemisimpleModel τ s
  ambient : SemisimpleModel θ (D.point s)
  j : identityComponent levi.Z ⟶ identityComponent ambient.Z
  commutes : j ≫ identityComponentι ambient.Z ≫ ambient.i =
    identityComponentι levi.Z ≫ levi.i ≫ (D.parabolic D.base).levi ≫ (D.parabolic D.base).incl
  u : rationalPoints (identityComponent levi.Z)
  unipotent : IsUnipotentRational (rationalPoints.map (identityComponentι levi.Z ≫ levi.i) u)
  jordan : p = rationalPoints.map (identityComponentι levi.Z ≫ levi.i) u * s

/-- The Jordan decomposition of a semisimple point, with trivial unipotent part. -/
def Jordan.ofSemisimple {p : rationalPoints M} (levi : SemisimpleModel τ p)
    (ambient : SemisimpleModel θ (D.point p))
    (j : identityComponent levi.Z ⟶ identityComponent ambient.Z)
    (commutes : j ≫ identityComponentι ambient.Z ≫ ambient.i =
      identityComponentι levi.Z ≫ levi.i ≫ (D.parabolic D.base).levi ≫
        (D.parabolic D.base).incl) : D.Jordan p where
  s := p
  levi := levi
  ambient := ambient
  j := j
  commutes := commutes
  u := 1
  unipotent := by rw [map_one]; exact isUnipotentRational_one
  jordan := by rw [map_one, one_mul]

/-- The connected full twisted centralizer of the ambient point factors through
the Levi. For a semisimple model this is `ParabolicHeights.Equisingular`. -/
def EquisingularAt {p : rationalPoints M} (C : PointCentralizer θ (D.point p)) : Prop :=
  ∃ j : identityComponent C.Z ⟶ M, j ≫ (D.parabolic D.base).levi ≫
    (D.parabolic D.base).incl = identityComponentι C.Z ≫ C.i

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [MeasurableSpace V]
  [BorelSpace V] in
/-- Left translation by a rational Levi point translates every projected height by
the projected logarithmic height of that point. -/
theorem height_levi_mul (i : I) (m : rationalPoints M) (g : rationalPoints G) :
    D.height i ((D.parabolic D.base).chart.i m * g) =
      D.project (localHeight M m).toAdd + D.height i g := by
  obtain ⟨a, n, k, rfl⟩ := D.factor i g
  rw [← D.sameLevi i, ← mul_assoc, ← mul_assoc, ← map_mul, D.height_eq, D.height_eq]
  simp [map_mul]

/-- Hull volume on the quotient by the neutral full centralizer of an
equisingular point. -/
def centralizerWeight (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (C : PointCentralizer θ (D.point p)) (hs : D.EquisingularAt C) :
    LeftQuotient (neutralPoints C.i) → ℝ :=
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
      rw [← hm, D.height_levi_mul, neg_add]
    rw [ht, arthurWeight_add_const])

/-- The character-weighted orbit times the hull volume. The orbit is zero if the
character is nontrivial on the neutral centralizer. -/
def centralizerDensity (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (C : PointCentralizer θ (D.point p)) (hs : D.EquisingularAt C)
    (ω : rationalPoints G →* ℂˣ) (f : rationalPoints G → ℂ)
    (q : LeftQuotient (neutralPoints C.i)) : ℂ :=
  weightedOrbit (rationalTwist θ) (D.point p)
    (schemeCentralizer G θ (D.point p) C.Z C.i C.represents).2.1 ω f q *
    (D.centralizerWeight dV C hs q : ℂ)

/-- MW II.1.2, first case: the weighted orbital integral at an equisingular point
`p = u s`. The factor is the square root of the discriminant of the semisimple part
and the integral is over the quotient by the neutral full centralizer of `p`. -/
def equisingularJ [IsAffineHom G.X.hom] (dV : Measure V) [dV.IsAddHaarMeasure]
    {p : rationalPoints M} (J : D.Jordan p) (C : PointCentralizer θ (D.point p))
    (hs : D.EquisingularAt C) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (neutralPoints C.i))
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  sqrtDiscriminant θ (D.point J.s) * ∫ q, D.centralizerDensity dV C hs ω f q ∂m.ν

omit [LocallyOfFiniteType M.X.hom] in
/-- On semisimple points the equisingular integral is `semisimpleJ`. -/
theorem semisimpleJ_eq_equisingularJ [IsAffineHom G.X.hom] (dV : Measure V)
    [dV.IsAddHaarMeasure] {p : rationalPoints M} (S : SemisimpleModel θ (D.point p))
    (hs : D.Equisingular S) (J : D.Jordan p) (hJ : J.s = p)
    {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) :
    D.semisimpleJ dV S hs m ω f =
      D.equisingularJ dV J (PointCentralizer.ofSemisimple S) hs m ω f := by
  unfold equisingularJ
  rw [hJ]
  rfl

end ParabolicHeights

end Langlands.TraceFormula.Local
