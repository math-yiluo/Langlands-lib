import Langlands.TraceFormula.Ordinary.RationalTorusProfiles
import Langlands.TraceFormula.Ordinary.InducedCentre
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoTorus
import Langlands.TraceFormula.Ordinary.MeasuredGLTwoProjection
import Langlands.TraceFormula.Ordinary.MainRadius

/-! # Fixed compact profiles for the ordinary GL₂ exchange -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe w

namespace AtZero

variable {G : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData ℚ G} {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints ℚ G) (AdelicGroupPoints.rationalSubgroup ℚ G)
      (MulEquiv.refl (AdelicGroupPoints ℚ G))}
    {C : StandardTermsGeometry D (MulEquiv.refl (AdelicGroupPoints ℚ G)) 1 1 levi}
    (R : AtZero C) (i : Σ l, RegularClass (levi l))

local notation "pr" => canonicalNormOneProjection D.hG
local notation "T" => R.properTerm i

private theorem finite_full {M : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {X : InducingParabolic D M} {Γ : Subgroup (AdelicGroupPoints ℚ G)}
    (B : X.RealizedAction 1 Γ)
    (ρ : Representation ℂ (normOneSubgroup ℚ G) X.Space)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ha : ∀ g x, ρ g x = B.ρ g.val x)
    (hM : IsSplitTorus M)
    (K : Subgroup (InfiniteAdelicGroupPoints ℚ G))
    (hK : D.K.comap (ofInfinite ℚ G).toMonoidHom = K)
    (J : OpenSubgroup (FiniteAdelicGroupPoints ℚ G))
    (hJ : IsCompact (J : Set (FiniteAdelicGroupPoints ℚ G)))
    (E : Submodule ℂ (K → ℂ)) (hE : FiniteDimensional ℂ E) :
    FiniteDimensional ℂ (profileAtLevel (ρ.comp pr)
      (fun g => hρ (pr g)) K J E) := by
  subst K
  have he : ρ.comp pr = characterTwist B.ρ 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    refine (ha (pr g) x).trans ?_
    rw [characterTwist_apply, MonoidHom.one_apply, Circle.coe_one, one_smul]
    exact normOneInduced_projection B g x
  have h (ρ : Representation ℂ (AdelicGroupPoints ℚ G) X.Space)
      (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (eq : ρ = characterTwist B.ρ 1) :
      FiniteDimensional ℂ (profileAtLevel ρ hρ (D.K.comap (ofInfinite ℚ G).toMonoidHom) J E) := by
    subst ρ
    exact SectionProfiles.finite_torus J B hM hJ E
  exact h (ρ.comp pr) (fun g => hρ (pr g)) he

/-- A proper term induced from a split torus over the rationals has finite
profiles for every spectral selection, with the inducing infinite compact. -/
theorem proper_finiteProfiles (hM : IsSplitTorus (C.M i.1)) (B : TestCompacts ℚ G)
    (hK : D.K.comap (ofInfinite ℚ G).toMonoidHom = B.K)
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup ℚ G))) :
    (T).FiniteProfiles D.hG s B := by
  intro b
  have hf := finite_full (R.source i.1) (T).ρ (T).isometry (R.action i) hM B.K hK b.level
    (B.compact_finite.of_isClosed_subset b.level.isClosed b.le) b.coeff b.finite
  have aux {U W : Submodule ℂ (T).E} (h : U ≤ W) (hw : FiniteDimensional ℂ W) :
      FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le h
  unfold TraceTerm.profileSpace
  exact aux inf_le_right hf

end AtZero

namespace MeasuredGLTwo

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicBlockEisensteinGeometry
open CentralFibre

/-- The orthogonal compact at infinity and the integral finite compact on
the actual scheme point groups of rational GL₂. -/
def standardCompacts : TestCompacts ℚ GLTwo.G where
  K := generalLinearStandardInfiniteCompact ℚ 2
  compact := (generalLinearStandardInfiniteCompact_isMaximalCompact ℚ 2).1
  Kf := standardFiniteCompactPoints ℚ 2
  compact_finite := standardFiniteCompactPoints_isCompact ℚ 2

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "N" => normOneSubgroup ℚ GLTwo.G

theorem compact_eq : (borels hF).D.K.comap (ofInfinite ℚ GLTwo.G).toMonoidHom =
    standardCompacts.K := by
  rw [(borels hF).compact]
  exact standardCompactPoints_comap_ofInfinite ℚ 2

/-- All selected profiles of the exchange term are finite. Only the infinite
factor of the test compacts is prescribed. -/
theorem proper_finiteProfiles (B : TestCompacts ℚ GLTwo.G) (hK : standardCompacts.K = B.K)
    (s : Set (UnitaryClass.{0,0} N)) (i : (D₀).Pair) :
    ((D₀).terms.properTerm i).FiniteProfiles (borels hF).D.hG s B := by
  rw [index_eq hF e hA hC frame i]
  exact (D₀).terms.proper_finiteProfiles j₀ (isSplitTorus hF e) B ((compact_eq hF).trans hK) s

variable (D : DiscreteComponent.{0} ℚ GLTwo.G) (hd : D.data = data hF e hA hC frame)
    (hK : standardCompacts.K = D.A.D.K) (t : ℝ)
    (hm : (mainTerm D.data.induction.hG).FiniteProfiles D.data.induction.hG (D.data.atRadius t) D.A.D)

include hd hK hm

theorem finiteProfiles_of_main : D.FiniteProfiles t := by
  apply D.finiteProfiles_of_proper t hm
  rw [hd]
  exact proper_finiteProfiles hF e hA hC frame D.A.D hK ((D₀).atRadius t)

/-- Once the main term has finite profiles, both traces in the ordinary
two-term formula are justified on any lift of the extended test. -/
theorem discreteAt_of_main (L : D.A.Level) (f : L.space) (g : D.A.D.normOne)
    (hl : D.A.project g = extend L.V D.A.Z L.K D.A.ζ f.val) :
    D.discreteAt t L f = D.projectTerm t g (mainTerm (borels hF).D.hG) +
      1 / 4 * D.projectTerm t g ((D₀).terms.properTerm j₀) := by
  have he := D.estimated_of_finiteProfiles t (finiteProfiles_of_main hF e hA hC frame D hd hK t hm)
  exact discreteAt_lift hF e hA hC frame D hd t L f (he _) g (he g) hl

end MeasuredGLTwo
end Langlands.TraceFormula.Ordinary
