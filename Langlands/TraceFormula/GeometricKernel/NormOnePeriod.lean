import Langlands.TraceFormula.GeometricKernel.RelativeAverage
import Langlands.TraceFormula.GeometricKernel.BoundednessProof
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.ArthurNormOneTruncation

/-! # A vanishing criterion for periods over ordinary parabolic cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors RepresentationGrowth
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "X" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G

/-- The periodization of a parabolic-invariant function evaluated on the
norm-one rational quotient. The parabolic here need not be twist-stable. -/
def normOnePeriod (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (Q : Set (characterLattice T)) (W : A → ℂ) (q : X) : ℂ :=
  periodize Γ (parabolic i ν Q) W q.out.val

attribute [local instance] RadicalDecayProof.isClosed_radical

variable [IsAffine G.X.left]

include hG hi hν in
set_option maxHeartbeats 1100000 in
/-- A bound by arbitrary inverse powers of the adelic height is enough
on any set meeting every active parabolic orbit. If the radical average
vanishes, so does the integral of the periodization. -/
theorem integral_normOnePeriod_zero {Q : Set (characterLattice T)}
    (hQ : Q ⊆ simpleRelativeRoots i ν) {W : A → ℂ} (hm : Measurable W)
    (hinv : ∀ a ∈ parabolic i ν Q, ∀ x, W (a * x) = W x)
    (S : Set A) (hs : ∀ y, W y ≠ 0 → ∃ a ∈ parabolic i ν Q, a * y ∈ S)
    (hdec : ∀ (N : ℕ) (ρ : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup ρ →
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, x ∈ H → ‖W x‖ * adelicHeight F G ρ x ^ m ≤ B)
    (hz : ∀ x : H, constantTerm F i ν Q W x.val = 0) :
    Integrable (normOnePeriod i ν Q W) μ ∧ ∫ q, normOnePeriod i ν Q W q ∂μ = 0 := by
  have := RadicalDecayProof.compactSpace_radical i ν hG hi hν hQ
  refine integrable_periodize_normOne_and_integral_eq_zero (radical i ν Q)
    (unipotentPoints_le_normOne hG hi hν hQ) (parabolic i ν Q) (parabolic_le_rational i ν Q)
    ⟨fun w hw => lattice_mem_parabolic i ν Q ⟨w,hw⟩, ?_⟩
    (fun _ ha _ hn => parabolic_conj_mem_unipotent i ν Q ha hn) hm hinv
    (isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG) ?_ hz
  · intro a ha w hw
    obtain ⟨r,hr⟩ := parabolic_conj_lattice i ν Q ha ⟨w,hw⟩
    exact ⟨r.val,r.property,hr⟩
  obtain ⟨_, σ, hσ⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  let hsm := hG.smoothDimension_spec
  obtain ⟨N, ρ, hN, hclosed, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup σ hσ hsm
    (adelicDifferentialCommutator_of_smooth F G hsm)
  obtain ⟨m,M,-,hsum⟩ := cosetBound_enorm F G ρ hN hclosed
  obtain ⟨B,hB,hbound⟩ := hdec N ρ hN hclosed m
  let P := (parabolic i ν Q).subgroupOf Γ
  refine ⟨ENNReal.ofReal (M * B), ENNReal.ofReal_ne_top, fun q =>
    ⟨q.out,Quotient.out_eq q,hsum P q.out.val (fun c => W (c.out.val * q.out.val)) B hB ?_⟩⟩
  intro c hc
  obtain ⟨a,ha,hy⟩ := hs _ hc
  let t : Γ := ⟨a,parabolic_le_rational i ν Q ha⟩
  let r := t * c.out
  have he : r.val * q.out.val = a * (c.out.val * q.out.val) := mul_assoc _ _ _
  have hn : r.val * q.out.val ∈ H :=
    Subgroup.mul_mem _ (rationalSubgroup_le_normOneSubgroup F G r.property) q.out.property
  refine ⟨r,(LeftCosetSpace.mk_subgroup_mul P ⟨t,ha⟩ c.out).trans (Quotient.out_eq c),?_⟩
  have hb := hbound _ (he.symm ▸ hy : r.val * q.out.val ∈ S) hn
  rw [show W (r.val * q.out.val) = _ from (congrArg W he).trans (hinv a ha _)] at hb
  exact hb

end Langlands.TraceFormula.GeometricKernel.Adelic
