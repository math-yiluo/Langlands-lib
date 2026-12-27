import Langlands.TraceFormula.TwistedDiscrete.RankOneHeightCriterion

/-! # The elliptic eigenvalue before fixing the split height -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν

variable {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "ct" => constantTerm F i ν ∅
set_option quotPrecheck false in
local notation "B" => (𝓕).bot

section Slice
variable {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) (Y : Fin n → smoothModel F d)

/-- Identity minus the sum of squares on the archimedean slices of a smooth
adelic function. No invariance of the function is required. -/
def sliceEllipticAction {φ : A → ℂ} (hφ : IsAdelicSmoothFunction F G φ) : A → ℂ :=
  adelicSliceOperatorValue hφ (plotSmoothEnvelopingAction F G hs hc (ellipticElement hs Y))

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] in
/-- On a smooth rational function this is the actual enveloping action. -/
theorem sliceEllipticAction_evaluate (f : S)
    (hf : IsAdelicSmoothFunction F G (evaluate F G f.val)) :
    sliceEllipticAction hs hc Y hf =
      evaluate F G (actualAdelicEnvelopingAction F G hs (ellipticElement hs Y) f).val := by
  funext g
  have he := finitePlotSmoothSlice_envelopingAction F G hs hc (ellipticElement hs Y) (finite F G g) f
  change (plotSmoothEnvelopingAction F G hs hc (ellipticElement hs Y)
    (finitePlotSmoothSlice F G (finite F G g) f)).val (infinite F G g) = _
  rw [← he, finitePlotSmoothSlice_apply, pair_projections, actualAdelicEnvelopingAction_eq F G hs hc]

/-- Taking the constant term at a smaller parabolic preserves the eigenvalue
when the original function is regular on the larger parabolic quotient. -/
theorem sliceEllipticAction_constantTerm (fam : StandardParabolicFamily F G)
    {P Q : StandardIndex F G fam.i fam.ν} (hQP : Q ≤ P)
    {φ : A → ℂ} (hφ : IsAdelicSmoothFunction F G φ)
    (hiφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p P) (fam.iU P) (fam.l P)) φ)
    (hct : IsAdelicSmoothFunction F G (fam.constantTerm Q φ))
    {s : ℂ} (he : sliceEllipticAction hs hc Y hφ = s • φ) :
    sliceEllipticAction hs hc Y hct = s • fam.constantTerm Q φ := by
  obtain ⟨L, hL, hl⟩ := hφ.2.2
  have hreg : fam.IsRegularOn P L φ := ⟨hφ.1, hφ.2.1, hiφ, hl⟩
  obtain ⟨u, hu, hact, hact'⟩ := fam.constantTerm_envelopingAction hs hQP hL hc
    (ellipticElement hs Y) φ hreg
  have hsu : u = s • φ := by
    funext g
    have h := congrArg (fun z : InfinitePlotSmoothFunctions F G => z.val (infinite F G g))
      (hact (finite F G g))
    change sliceEllipticAction hs hc Y hφ g = u (pair F G (infinite F G g) (finite F G g)) at h
    rw [he, pair_projections] at h
    exact h.symm
  have hcts : fam.constantTerm Q u = s • fam.constantTerm Q φ := by
    rw [hsu]
    funext g
    simp only [StandardParabolicFamily.constantTerm, subgroupConstantTerm, Pi.smul_apply, integral_smul]
  funext g
  have hu' : functionInfiniteSlice F G (fam.constantTerm Q u) (finite F G g) ∈
      InfinitePlotSmoothFunctions F G := by
    rw [hcts]
    exact (InfinitePlotSmoothFunctions F G).smul_mem s (hct.2.1 _)
  have h := congrArg (fun z : InfinitePlotSmoothFunctions F G => z.val (infinite F G g))
    (hact' (finite F G g) (hct.2.1 _) hu')
  change sliceEllipticAction hs hc Y hct g = fam.constantTerm Q u
    (pair F G (infinite F G g) (finite F G g)) at h
  rwa [hcts, pair_projections] at h

end Slice

omit [Mono i.hom.hom.left] in
/-- Before fixing the height, the minimal constant term satisfies the same
elliptic equation as the eigenrow. -/
theorem RepresentsEigenrow.constantTerm_elliptic {x : E} {s : ℝ} {f : S}
    (hf : RepresentsEigenrow 𝓓 X U x s f) :
    sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc (Z ∘ X)
      (hf.constantTerm_automorphic (hi := hi) (hν := hν)).2.1 =
        (s : ℂ) • ct (evaluate F G f.val) := by
  let φ := evaluate F G f.val
  have htop := ((𝓕).isAutomorphicOn_top_iff 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
    (𝓓.K.comap (ofInfinite F G).toMonoidHom) φ).mpr hf.1
  have hcomp : (𝓕).iU B ≫ (𝓕).p B = Standard.unipotentHom i ν ∅ :=
    Standard.unipotentToParabolic_comp i ν ∅
  have heq : (𝓕).constantTerm B φ = ct φ :=
    congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) φ
  have hφ : sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc (Z ∘ X) hf.1.2.1 = (s : ℂ) • φ := by
    rw [sliceEllipticAction_evaluate, hf.2.2.2.2]
    rfl
  have hct : IsAdelicSmoothFunction F G ((𝓕).constantTerm B φ) :=
    heq.symm ▸ (hf.constantTerm_automorphic (hi := hi) (hν := hν)).2.1
  have h := sliceEllipticAction_constantTerm 𝓓.hsmooth 𝓓.hcalc (Z ∘ X) (𝓕)
    (P := (𝓕).top) (Q := B) (Set.empty_subset _) hf.1.2.1 htop.1 hct hφ
  generalize (𝓕).constantTerm B φ = ψ at heq hct h
  subst ψ
  exact h

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
