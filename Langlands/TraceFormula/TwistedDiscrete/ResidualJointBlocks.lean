import Langlands.TraceFormula.TwistedDiscrete.ResidualSummands
import Langlands.Global.AdelicL2FiniteVectorAtLevel
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Global.AdelicL2FiniteSumStatement

/-! # Joint irreducible and elliptic blocks of compact-finite residual vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Analysis Langlands.FiniteVectors Langlands.Archimedean
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.CompactIwasawa Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {J : Finset (Fin n)}
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)

/-- A finite-dimensional smooth subspace stable under the elliptic operator
is spanned by eigenrows that still belong to that subspace. -/
theorem finite_eigenblock_span {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {π : M →* (V →L[ℂ] V)}
    {ρ : Representation ℂ H Y} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (j : V →ₗᵢ[ℂ] Y)
    (hj : ∀ (a : M) (x : V), j (π a x) = ρ (ofInfinite F G a) (j x))
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hw : W ≤ smoothDomain hs π)
    (ht : ∀ y ∈ W, ellipticVector hs X π y ∈ W) :
    W.map j.toLinearMap ≤ ⨆ s, W.map j.toLinearMap ⊓ smoothEigenblock hs X ρ s := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let L (x : W) : W := ⟨ellipticVector hs X π x, ht x x.property⟩
  have hL (x y : W) : ⟪L x, y⟫_ℂ = ⟪x, L y⟫_ℂ := by
    change inner ℂ (ellipticVector hs X π (x : V)) (y : V) =
      inner ℂ (x : V) (ellipticVector hs X π (y : V))
    rw [← j.inner_map_map, ← j.inner_map_map (x : V),
      ← (ellipticValue_row X hρ j hj (hw x.property) (j y)).2]
    let ℓ := (innerSL ℂ (j x)).comp j.toContinuousLinearMap
    have he : twistedOrbit ρ 1 (j x) (j y) = fun a => ℓ (π a y) := by
      funext a
      simp only [twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul, ← hj]
      rfl
    rw [he]
    exact ellipticValue_moving X ℓ (hw y.property)
  let T : W →ₗ[ℂ] W := {
    toFun := L
    map_add' := fun x y => ext_inner_left ℂ fun v => by
      rw [← hL, inner_add_right, hL v x, hL v y, inner_add_right]
    map_smul' := fun a x => ext_inner_left ℂ fun v => by
      rw [← hL, inner_smul_right, hL, RingHom.id_apply, inner_smul_right] }
  have hT : T.IsSymmetric := hL
  have htop := Submodule.orthogonal_eq_bot_iff.mp hT.orthogonalComplement_iSup_eigenspaces_eq_bot
  let p := j.toLinearMap.comp W.subtype
  have hm : (⨆ s : ℂ, Module.End.eigenspace T s).map p ≤
      ⨆ s, W.map j.toLinearMap ⊓ smoothEigenblock hs X ρ s := by
    rw [Submodule.map_iSup]
    refine iSup_le fun s => le_iSup_of_le (star s) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, x.property, rfl⟩, ?_⟩
    have hx' : ellipticVector hs X π (x : V) = s • x.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    change SmoothEigenrow hs X ρ (j x) (star s)
    have he := ellipticValue_row X hρ j hj (hw x.property)
    refine ⟨fun v => (he v).1, fun v => ?_⟩
    rw [(he v).2, hx', map_smul, inner_smul_left]
    rfl
  rw [htop] at hm
  rintro _ ⟨x, hx, rfl⟩
  exact hm ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩

variable (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "U₀" => FiniteAdelicGroupPoints F G
local notation "K∞" => K.comap ιi

/-- The level and elliptic eigenvalue are imposed together with membership
in the specified summand and compact finiteness. -/
def jointFiniteBlock (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (K : Subgroup H) (U : OpenSubgroup U₀) (W : Submodule ℂ E) (s : ℂ) : Submodule ℂ E :=
  (W ⊓ canonicalL2FiniteSubmodule hG K) ⊓ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U s

/-- Decompose a single compact-finite vector in an irreducible summand by
diagonalizing inside its compact orbit span. -/
theorem finite_mem_joint (hK : IsMaximalCompactSubgroup F G K) (hX : AdaptedFrame hs K∞ X J)
    {W : Submodule ℂ E} (hW : IsIrreducibleSubrepresentation π₀ W)
    {x : E} (hx : x ∈ W) (hxK : IsCanonicalL2FiniteVector hG K x)
    (hxU : ∀ u ∈ U, π₀ (ofFinite F G u) x = x) :
    x ∈ ⨆ s, jointFiniteBlock hG hs X K U W s := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let R := canonicalL2BoundedRightAction hG
  have hρ := norm_canonicalL2RightAction hG
  have hW' : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R) W := hW
  let : CompleteSpace W := hW.1.completeSpace_coe
  let π := invariantSubmoduleRepresentation R W (fun g v => hW'.2.2.1 g v v.property)
  have hirr : IsTopologicallyIrreducible π := irreducible_invariantSubmodule R W hW'
  have hu : ∀ g y z, ⟪π g y, π g z⟫_ℂ = ⟪y, z⟫_ℂ :=
    fun g y z => inner_map_map_of_norm hρ g y.val z.val
  let σ := ((π₀).comp ιi).comp (K∞).subtype
  let B := orbitSpan σ x
  have : FiniteDimensional ℂ B := hxK.1
  have hfix : B ≤ fixedIn π₀ W (finiteLevel U : Set H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change π₀ (ofInfinite F G k.val) x ∈ fixedIn π₀ W (finiteLevel U : Set H)
    refine ⟨hW.2.2.1 _ x hx, ?_⟩
    rintro _ ⟨u, hu', rfl⟩
    change π₀ (ofFinite F G u) (π₀ (ofInfinite F G k.val) x) = _
    rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F G k.val u).eq,
      map_mul, Module.End.mul_apply, hxU u hu']
  have hf {y : E} (hy : y ∈ B) : IsCanonicalL2FiniteVector hG K y := by
    refine ⟨?_, U.toSubgroup, U.isOpen, fun u hu' => (hfix hy).2 _ ⟨u, hu', rfl⟩⟩
    have : Module.Finite ℂ (orbitSubrepresentation σ x).toSubmodule := hxK.1
    exact isFiniteVector_of_mem σ (orbitSubrepresentation σ x) hy
  let C := B.comap W.subtype
  let q : C →ₗ[ℂ] B := (W.subtype.comp C.subtype).codRestrict _ (fun y => y.property)
  have : FiniteDimensional ℂ C := FiniteDimensional.of_injective q fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) e))
  have hw : C ≤ smoothDomain hs (π.comp ιi) := by
    intro y hy
    exact isSmoothVector_invariantSubmodule (R.comp ιi) W (fun _ v => hW'.2.2.1 _ v v.property)
      y (adelicL2FiniteVectorSmoothness F G hG d hs K hK W hW y y.property (hf hy))
  have hk : ∀ k ∈ K∞, ∀ y ∈ C, π (ιi k) y ∈ C := fun k hk y hy =>
    (orbitSubrepresentation σ x).apply_mem_toSubmodule ⟨k, hk⟩ hy
  have ht := hX.normOne_stable hG hK.isMaximalCompact_comap_ofInfinite.1 π hu hirr C hw hk
  have hm := finite_eigenblock_span hρ W.subtypeₗᵢ (π := π.comp ιi) (fun _ _ => rfl) C hw ht
  have hx' : x ∈ C.map W.subtype := ⟨⟨x, hx⟩, self_mem_orbitSpan σ x, rfl⟩
  refine (show _ ≤ ⨆ s, jointFiniteBlock hG hs X K U W s from iSup_le ?_) (hm hx')
  refine fun s => le_iSup_of_le s ?_
  rintro _ ⟨⟨y, hy, rfl⟩, he⟩
  exact ⟨⟨y.property, (mem_canonicalL2FiniteSubmodule hG K _).mpr (hf hy)⟩,
    ⟨⟨le_discretePart π₀ hW y.property, (hfix hy).2⟩, he⟩⟩

local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG

/-- A spanning orthonormal family of compact-finite residual eigenrows,
respecting any given orthogonal decomposition into irreducibles. -/
theorem exists_jointFiniteBasis (hK : IsMaximalCompactSubgroup F G K) (hX : AdaptedFrame hs K∞ X J)
    (hU : IsCompact (U : Set U₀)) (B : Set (Submodule ℂ E))
    (hB : ∀ W ∈ B, IsIrreducibleSubrepresentation π₀ W)
    (ho : B.Pairwise (fun W W' => W ⟂ W')) (hd : (sSup B).topologicalClosure = residualPart hG) :
    ∃ (I : Type) (e : I → E) (s : I → ℝ) (p : I → B), Orthonormal ℂ e ∧
      fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
      ∀ j, 1 ≤ s j ∧ e j ∈ jointFiniteBlock hG hs X K U (p j).val (s j) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology E := UniformSpace.secondCountable_of_separable _
  have hρ := norm_canonicalL2RightAction hG
  let W (i : B) := i.val
  let V (a : B × ℂ) := jointFiniteBlock hG hs X K U (W a.1) a.2
  have hw (i : B) : IsIrreducibleSubrepresentation π₀ (W i) := hB _ i.property
  have hwo : Pairwise fun i j => W i ⟂ W j := fun i j hij =>
    ho i.property j.property (fun e => hij (Subtype.ext e))
  have hv : Pairwise fun a b => V a ⟂ V b := by
    intro a b hab
    by_cases hij : a.1 = b.1
    · have hne : a.2 ≠ b.2 := fun he => hab (Prod.ext hij he)
      exact (discreteEigenblock_orthogonal (hs := hs) (X := normOneTangent hs hG ∘ X) (U := U)
        hρ hne).mono inf_le_right inf_le_right
    exact (hwo hij).mono (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left)
  obtain ⟨I, e, q, he, hm, hspan⟩ := orthonormal_of_orthogonal_submodules V hv
  refine ⟨I, e, fun j => (q j).2.re, fun j => (q j).1, he, ?_, ?_⟩
  · have : ∀ i, CompleteSpace (W i) := fun i => (hw i).1.completeSpace_coe
    intro x hx
    have hxW : x ∈ (⨆ i, W i).topologicalClosure := by
      rw [show (⨆ i, W i) = sSup B from (sSup_eq_iSup' B).symm, hd]
      exact ⟨hx.1.1, hx.2⟩
    apply hspan
    have hsum := hasSum_projections_of_mem W hwo hxW
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
    refine Filter.Eventually.of_forall fun t => ?_
    apply Submodule.sum_mem
    intro i _
    have hf (u : U₀) (hu : u ∈ U) : π₀ (ofFinite F G u) ((W i).starProjection x) =
        (W i).starProjection x := by
      rw [← starProjection_map_comm π₀ hρ (hw i).2.2.1, hx.1.2 (ofFinite F G u) ⟨u, hu, rfl⟩]
    have hc := mem_closure_canonicalFiniteVectors_atLevel hG K hK.1 U.toSubgroup
      U.isOpen hU (W i) (hw i).1 (hw i).2.2.1 _ ((W i).starProjection_apply_mem x) hf
    refine closure_mono ?_ hc
    rintro y ⟨hy, hyK, hyU⟩
    have hy' := finite_mem_joint hG hK hX (U := U) (hw i) hy hyK hyU
    exact (show (⨆ s, jointFiniteBlock hG hs X K U (W i) s) ≤ ⨆ a, V a from
      iSup_le fun s => le_iSup V (i, s)) hy'
  · intro j
    have hy : SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e j) (q j).2 := (hm j).2.2
    refine ⟨hy.one_le_re _ _ hρ (he.norm_eq_one j), ?_⟩
    rw [Complex.conj_eq_iff_re.mp (hy.real hρ (he.ne_zero j))]
    exact hm j

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
