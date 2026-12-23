import Langlands.TraceFormula.GeometricKernel.FixedShift
import Langlands.Global.AdelicNormalizerConjugation
import Langlands.Global.AdelicRelativePositiveLog

/-! # Characters on positive coroot directions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Global.PositiveRealTorus

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)

local notation "L" => cocharacterFunctionalEquiv hT
local notation "H" => characterLog F T.toGrp

/-- Positive torus point with prescribed real cocharacter. -/
def cocharacterPoint (X : V T) : AdelicGroupPoints F T.toGrp :=
  (exists_characterLog_eq hT (L X)).choose

local notation "p" => cocharacterPoint hT

theorem cocharacterPoint_mem (X : V T) : p X ∈ intrinsicSubgroup F T :=
  (exists_characterLog_eq hT (L X)).choose_spec.1

theorem characterLog_cocharacterPoint (X : V T) : H (p X) = L X :=
  (exists_characterLog_eq hT (L X)).choose_spec.2

theorem cocharacterPoint_add (X Y : V T) : p (X+Y) = p X * p Y := by
  apply eq_of_characterLog_eq hT (cocharacterPoint_mem hT _)
    ((intrinsicSubgroup F T).mul_mem (cocharacterPoint_mem hT _) (cocharacterPoint_mem hT _))
  rw [characterLog_mul, characterLog_cocharacterPoint, characterLog_cocharacterPoint,
    characterLog_cocharacterPoint, map_add]

theorem cocharacterPoint_zero : p 0 = 1 := by
  apply eq_of_characterLog_eq hT (cocharacterPoint_mem hT _) (intrinsicSubgroup F T).one_mem
  rw [characterLog_cocharacterPoint, map_zero, characterLog_one]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] (D : RelativeRootReflectionData i)

/-- The reflection representative acts by negation on its real coroot line. -/
theorem cocharacterPoint_reflection (α : relativeRoots i) (r : ℝ) :
    AdelicGroupPoints.map F T.toGrp T.toGrp
      (CommGroupScheme.groupHom (normalizingAut i (D.representative α)).inv)
        (p (r • D.realCoroot α)) = p (-(r • D.realCoroot α)) := by
  apply eq_of_characterLog_eq hT _ (cocharacterPoint_mem hT _)
  · rw [characterLog_map, characterLog_cocharacterPoint, characterLog_cocharacterPoint]
    apply AddMonoidHom.ext
    intro χ
    change cocharacterFunctional (r • D.realCoroot α) (weylAction i (D.representative α) χ) =
      cocharacterFunctional (-(r • D.realCoroot α)) χ
    rw [D.action, cocharacterFunctional_apply, cocharacterFunctional_apply, map_neg,
      map_smul, map_smul, D.pair_tmul_realCoroot, D.pair_tmul_realCoroot]
    simp only [smul_eq_mul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      D.pair_self, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · exact map_intrinsicSubgroup_le F T T _ ⟨_,cocharacterPoint_mem hT _,rfl⟩

variable {C : Type*} [CommGroup C] (ω : AdelicGroupPoints F G →* C)

local notation "m" => AdelicGroupPoints.map F T.toGrp G i

/-- A character of the ambient group kills every positive coroot point.
Use the reflection at half the given parameter. -/
theorem character_cocharacterPoint_coroot (α : relativeRoots i) (r : ℝ) :
    ω (m (p (r • D.realCoroot α))) = 1 := by
  let X := (r/2) • D.realCoroot α
  have h := congrArg ω (map_mul_rational_basePointEquiv
    (isNormalizingPoint_normalizingAut i (D.representative α)) (p X))
  rw [show AdelicGroupPoints.map F T.toGrp T.toGrp
      (CommGroupScheme.groupHom (normalizingAut i (D.representative α)).inv) (p X) =
      p (-X) from cocharacterPoint_reflection hT D α (r/2), map_mul, map_mul ω, mul_comm] at h
  have he : ω (m (p X)) = ω (m (p (-X))) := mul_left_cancel h
  have hc : ω (m (p (-X))) * ω (m (p X)) = 1 := by
    rw [← map_mul, ← map_mul, ← cocharacterPoint_add,
      neg_add_cancel, cocharacterPoint_zero, map_one, map_one]
  rw [← he] at hc
  rw [show r • D.realCoroot α = X + X by unfold X; rw [← add_smul]; ring_nf,
    cocharacterPoint_add, map_mul, map_mul]
  exact hc

/-- Triviality extends to the full real span, with no continuity condition. -/
theorem character_cocharacterPoint {X : V T} (hX : X ∈ D.realCorootSpan) :
    ω (m (p X)) = 1 := by
  have h : ∀ r : ℝ, ω (m (p (r • X))) = 1 := by
    unfold RelativeRootReflectionData.realCorootSpan at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α,rfl⟩ := hx
      exact character_cocharacterPoint_coroot hT D ω α
    | zero => simp only [smul_zero, cocharacterPoint_zero, map_one, implies_true]
    | add x y _ _ hx hy =>
      intro r
      rw [smul_add, cocharacterPoint_add, map_mul, map_mul, hx, hy, one_mul]
    | smul a x _ hx =>
      intro r
      rw [smul_smul]
      exact hx _
  simpa only [one_smul] using h 1

end Langlands.Global.PositiveRealTorus

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

theorem character_relativeSplitAdelicPoint {C : Type*} [CommGroup C]
    (ω : AdelicGroupPoints F G →* C) (x : fam.relativeSimpleRoots J → ℝ) :
    ω (fam.relativeSplitAdelicPoint J x) = 1 := by
  let hT := fam.maximalSplit.isSplitSubtorus.1
  obtain ⟨t,ht,hl⟩ := fam.exists_torusPoint_relativeSplitAdelicPoint J x
  have he : t.val = cocharacterPoint hT (fam.relativeSplitVector J x) :=
    eq_of_characterLog_eq hT t.property (cocharacterPoint_mem hT _)
      (hl.trans (characterLog_cocharacterPoint hT _).symm)
  rw [ht, he]
  exact character_cocharacterPoint hT fam.coroots ω (fam.relativeSplitVector_mem J x).2

end Langlands.Global.StandardParabolicFamily

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme Global TwistedParabolic GeometricKernel GeometricKernel.Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

theorem character_fixedShift {C : Type*} [CommGroup C] (ω : AdelicGroupPoints F G →* C)
    (J : Index b.perm) (y : Relative b.perm J) : ω (D.fixedShift b J y) = 1 :=
  (StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal D.ν D.generic
    ).character_relativeSplitAdelicPoint (connectedIndex b J) ω (D.splitSection b J y)

end Langlands.TraceFormula.Ordinary.Truncation.Data
