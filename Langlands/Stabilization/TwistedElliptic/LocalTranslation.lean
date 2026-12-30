import Langlands.Stabilization.TwistedElliptic.TranslatedDatum

/-! # Restriction of the ambient class and of a matrix translation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F} {W : Type*} {V : Type*} [Group W] [Group V]
  {p : W →* Gal(AlgebraicClosure F/F)}

/-- Changing the Weil group leaves the Galois model and its torus embeddings unchanged. -/
def MatrixRealization.weilPullback {G : GroupScheme (Spec (CommRingCat.of F))}
    {B : MatrixLGroup W} (R : MatrixRealization p G B.group) (i : V →* W) :
    MatrixRealization (p.comp i) G (B.weilPullback i).group where
  extension := R.extension
  connected := R.connected
  model := R.model
  dual_eq := R.dual_eq.trans (dual_weilPullback B i).symm
  outer x hx := by
    obtain ⟨g,hg,he⟩ := R.outer (x.1,i x.2) hx
    refine ⟨g,hg,fun y hy => he y ?_⟩
    exact (dual_weilPullback B i).le hy

variable [TopologicalSpace W] [TopologicalSpace V]

namespace TorusDual

variable (p) {R U : CommGroupScheme (Spec (CommRingCat.of F))} (f : R.toGrp ⟶ U.toGrp)
  (i : V →ₜ* W)

/-- Restrict a continuous total cocycle by precomposition on the Weil coordinate. -/
def localCycle : cycles p f →* cycles (p.comp i.toMonoidHom) f where
  toFun z := ⟨(z.val.1 ∘ i,z.val.2), fun x => (z.property.1 x).comp i.continuous,
    fun w v => by
      change z.val.1 (i (w*v)) = z.val.1 (i w) * action U (p (i w)) (z.val.1 (i v))
      rw [map_mul]
      exact z.property.2.1 (i w) (i v), fun w => z.property.2.2 (i w)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem localCycle_boundary (z : cycles p f) (t : Points U)
    (h : z.val = (weilComplex p f).boundary t) :
    (localCycle p f i z).val = (weilComplex (p.comp i.toMonoidHom) f).boundary t := by
  change (z.val.1 ∘ i,z.val.2) = _
  rw [h]
  rfl

/-- Restrict degree one along a continuous homomorphism of Weil groups. -/
def localClass : H1 p f →* H1 (p.comp i.toMonoidHom) f :=
  QuotientGroup.lift (boundaries p f) ((classOf _ f).comp (localCycle p f i)) (by
    intro z hz
    have he : classOf p f z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    obtain ⟨t,ht⟩ := (classOf_eq_one p f _).mp he
    exact (classOf_eq_one _ f _).mpr ⟨t,localCycle_boundary p f i z t ht⟩)

theorem localClass_mk (z : cycles p f) :
    localClass p f i (classOf p f z) = classOf _ f (localCycle p f i z) := rfl

variable (T : EndoscopicTorus L)

theorem localClass_ambient (c : H1 p (T.R.r ≫ T.R.v)) :
    localClass p T.R.r i (ambientClass p T c) =
    ambientClass (p.comp i.toMonoidHom) T (localClass p (T.R.r ≫ T.R.v) i c) := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective c
  rfl

variable {p T} {z : cycles p (T.R.r ≫ T.R.v)}

/-- Keep the lift of the vertex and restrict the full Weil lifts. -/
def FullLift.localize (M : FullLift p T z) (i : V →ₜ* W) :
    FullLift (p.comp i.toMonoidHom) T (localCycle p (T.R.r ≫ T.R.v) i z) :=
  ⟨M.d,M.u ∘ i,M.vertex,fun v => M.weil (i v)⟩

end TorusDual

namespace MatrixPairing

open private translated_left from Langlands.Stabilization.TwistedElliptic.TranslatedDatum
open private symm from Langlands.Stabilization.TwistedElliptic.MatrixClasses
open private translated_left from Langlands.Stabilization.TwistedElliptic.TranslatedDatum

variable [NumberField F] {A : EllipticEndoscopy L} {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (N : FullLift P.projection A.E.torus z')
  (i : V →ₜ* W)

local notation "T₀" => A.E.torus
local notation "f₀" => A.E.torus.R.r ≫ A.E.torus.R.v
local notation "π₀" => P.projection.comp i.toMonoidHom
local notation "B₀" => B.toMatrixLGroup.weilPullback i.toMonoidHom

/-- Compare central cocycles locally without requiring a matrix model for the local endoscopic group. -/
theorem local_compare_iff :
    Cohomologous B₀ (P.translatedCocycle M ∘ i) (P.translatedCocycle N ∘ i) ↔
      localClass P.projection (T₀).R.r i (ambientClass P.projection T₀ (classOf P.projection f₀ z)) =
      localClass P.projection (T₀).R.r i (ambientClass P.projection T₀ (classOf P.projection f₀ z')) := by
  let R := P.ambient.weilPullback (B := B.toMatrixLGroup) i.toMonoidHom
  have hc : Continuous π₀ := P.continuous.comp i.continuous
  have hs : ∀ v, ∃ g, (g,v) ∈ (B₀).group :=
    fun v => ⟨P.normalLift (i v),U.le (P.normalLift_spec (i v)).1⟩
  rw [localClass_ambient,localClass_ambient,localClass_mk,localClass_mk,
    ← R.cohomologous_matrixFactor_iff (B := B₀) T₀ (M.localize i) (N.localize i) hc hs]
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨t,ht,fun x hx => ?_⟩
    have h := he x hx
    simp only [Function.comp_apply] at h
    rw [translated_left P N,translated_left P M,mul_assoc] at h
    exact mul_left_cancel h
  · rintro ⟨t,ht,he⟩
    refine ⟨t,ht,fun x hx => ?_⟩
    have h : P.ambient.matrixFactor (B := B.toMatrixLGroup) T₀ N (i x.2) =
        P.ambient.matrixFactor (B := B.toMatrixLGroup) T₀ M (i x.2) *
        (t * (x.1 * t⁻¹ * x.1⁻¹)) := he x hx
    simp only [Function.comp_apply]
    rw [translated_left P N,translated_left P M,mul_assoc,h]

theorem local_central_iff :
    Cohomologous B₀ (b ∘ i) (P.translatedCocycle M ∘ i) ↔
      localClass P.projection (T₀).R.r i (ambientClass P.projection T₀ (classOf P.projection f₀ z)) = 1 := by
  have e := P.local_compare_iff (unitLift P.projection T₀) M i
  rw [P.translatedCocycle_unit,map_one,map_one,map_one,eq_comm] at e
  rw [← e]
  exact ⟨MatrixClasses.trans (symm (U.cohomologous.weilPullback i)),
    MatrixClasses.trans (U.cohomologous.weilPullback i)⟩

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
