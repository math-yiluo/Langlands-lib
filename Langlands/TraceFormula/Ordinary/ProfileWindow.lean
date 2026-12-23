import Langlands.TraceFormula.Ordinary.MainRadius

/-! # Separation of an entire compact profile by bounded discrete eigenrows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace
open TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}

/-- Algebraic sum of the discrete eigenblocks at one finite level in a bounded disk. -/
def boundedRows (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ (AdelicGroupPoints F G) E)
    (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) (L : ℝ) : Submodule ℂ E :=
  ⨆ s : {s : ℂ // ‖s‖ ≤ L}, discreteEigenblock hs X ρ U s.val

variable [LocallyOfFiniteType G.X.hom]

namespace TraceTerm

variable (hG : IsConnectedReductive G) (T : TraceTerm.{0,0} (normOneSubgroup F G))
  (D : TestCompacts F G) (b : D.ordinary.Bound) (C : ArchCartanFrame F G hs) (t : ℝ)
  (ρ : Representation ℂ (AdelicGroupPoints F G) T.E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hp : ∀ g x, T.ρ (canonicalNormOneProjection hG g) x = ρ g x)
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

local notation "Ad" => AdelicGroupPoints F G
local notation "InfAd" => InfiniteAdelicGroupPoints F G
local notation "inc" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "π∞" => archimedeanAction ρ hρ inc
local notation "pr" => canonicalNormOneProjection hG
local notation "X₀" => normOneTangent hs hG ∘ Y

include hp in
private theorem copy_pairing {x : T.E} (hx : x ∈ selectedSpan (T.parts (radiusSet hG C t)))
    (hne : x ≠ 0) : ∃ ν, infinitesimalRadius F G hs C ν = t ∧
      ∃ V ∈ infinitesimalCopies ν ρ hρ, ∃ z ∈ V, ⟪x, z⟫_ℂ ≠ 0 := by
  by_contra! h
  have horth : selectedSpan (T.parts (radiusSet hG C t)) ≤ (ℂ ∙ x)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    refine iSup_le fun i => ?_
    obtain ⟨ν, hi, ht⟩ := i.property
    have hle : i.val.val ≤ selectedSpan (T.parts {π | π.HasInfinitesimal hG ν}) :=
      (le_iSup (fun j : T.parts {π | π.HasInfinitesimal hG ν} => j.val.val)
        ⟨i.val, hi⟩).trans (Submodule.le_topologicalClosure _)
    refine (hle.trans (T.infinitesimal_le hG ν ρ hρ hp)).trans ?_
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hs
    let := smoothLieGroup F G hs
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) InfAd :=
      LieGroup.of_le (n := ∞) (by simp)
    change selectedSubspace 𝓘(ℝ, smoothModel F d) ρ hρ inc ν ⊥ ⊥ 1 ≤ _
    rw [selectedSubspace_eq]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    refine sSup_le fun V hV z hz => ?_
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h ν ht V hV z hz)
  exact inner_self_ne_zero.mpr hne (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (horth hx))

include hp hρ in
private theorem projected_row {s : ℂ} {y : T.E} (hy : y ∈ smoothDomain hs π∞)
    (hn : ‖y‖ = 1) (he : ellipticVector hs Y π∞ y = s • y) :
    SmoothEigenrow hs X₀ ρ y s ∧ star s = s ∧ 1 ≤ s.re := by
  have heq : (boundedAction ρ hρ).comp (normOneEnd hG) = boundedAction ρ hρ := by
    apply MonoidHom.ext
    intro g
    apply ContinuousLinearMap.ext
    intro x
    change ρ (pr g).val x = ρ g x
    rw [← hp, canonicalNormOneProjection_coe, hp]
  have hproj := ellipticVector_normOne hs hG Y (boundedAction ρ hρ) y hy
  rw [heq] at hproj
  have hrow : SmoothEigenrow hs X₀ ρ y (star s) := by
    have hr := ellipticValue_row (X₀) hρ (LinearIsometry.id) (π := π∞) (fun _ _ => rfl) hy
    refine ⟨fun v => (hr v).1, fun v => ?_⟩
    have hrv : ellipticValue hs X₀ (twistedOrbit ρ 1 y v) =
        ⟪ellipticVector hs X₀ π∞ y, v⟫_ℂ := (hr v).2
    have hxy : ellipticVector hs X₀ π∞ y = s • y := hproj.trans he
    rw [hrv, hxy, inner_smul_left]
    rfl
  have hne : y ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have hstar : star s = s := (hrow.real hρ hne).symm.trans (star_star s)
  rw [hstar] at hrow
  exact ⟨hrow, hstar, hrow.one_le_re hs X₀ hρ hn⟩

include hp hρ in
/-- For the whole profile, a single bounded range of eigenvalues separates
vectors. There is no hypothesis on the number of characters or copies. -/
theorem profileSpace_separated (hY : AdaptedFrame hs D.K Y J) (hB : HasRadiusCasimir C Y J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ T.profileSpace hG (radiusSet hG C t) D b, x ≠ 0 →
      ∃ y ∈ boundedRows hs X₀ ρ b.level L, ⟪y, x⟫_ℂ ≠ 0 := by
  have hc (x : T.E) : Continuous fun g : InfAd => π∞ g x := by
    have hpr : Continuous pr := (intrinsicNormOneDecomposition F G hG).symm.continuous.snd
    convert (T.continuous x).comp (hpr.comp (ofInfinite F G).continuous) using 1
    exact funext fun g => (hp _ _).symm
  obtain ⟨A, hA⟩ := hB.lower_bound hY t
  let B : Submodule ℂ (D.K → ℂ) := b.coeff
  let _ : FiniteDimensional ℂ B := b.finite
  obtain ⟨L, hL, hbound⟩ := hY.exists_ellipticBound.{0} B A
  refine ⟨L, hL, ?_⟩
  intro x hx hx0
  obtain ⟨ν, ht, V, hV, z, hz, hz'⟩ := T.copy_pairing hG C t ρ hρ hp hx.1 hx0
  have hirr : IsIrreducibleSubrepresentation ρ V := hV.1
  have : CompleteSpace V := hirr.1.completeSpace_coe
  let w := V.starProjection x
  have hw : w ≠ 0 := by
    intro h
    have hh := V.starProjection_inner_eq_zero x z hz
    rw [show V.starProjection x = 0 from h, sub_zero] at hh
    exact hz' hh
  have hx' : x ∈ profileAtLevel ρ hρ D.K b.level B := by
    have he : ρ = T.ρ.comp pr := by
      ext g u
      exact (hp g u).symm
    subst ρ
    exact hx.2
  obtain ⟨hfix, hcoeff⟩ := (mem_profileAtLevel ρ hρ D.K b.level B w).mp
    (starProjection_mem_profileAtLevel ρ hρ D.K b.level B V hirr.2.2.1 x hx')
  let Z := fixedIn ρ V (NormalizedDiscrete.finiteLevel b.level : Set Ad)
  have hcl : IsClosed (Z : Set T.E) := isClosed_fixedIn ρ (inner_map_map_of_norm hρ) hirr.1 _
  have : CompleteSpace Z := hcl.completeSpace_coe
  have hwz : w ∈ Z := by
    refine ⟨V.starProjection_apply_mem _, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hfix k hk
  have hi (g : InfAd) (u : T.E) (hu : u ∈ Z) : π∞ g u ∈ Z := by
    refine ⟨hirr.2.2.1 _ u hu.1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    change ρ (ofFinite F G k) (ρ (ofInfinite F G g) u) = ρ (ofInfinite F G g) u
    rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F G g k).eq,
      map_mul, Module.End.mul_apply]
    exact congrArg (ρ (ofInfinite F G g)) (hu.2 _ ⟨k, hk, rfl⟩)
  let a := hY.signedValue ν
  have hact : SignedAction hs Y J π∞ Z a := by
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hs
    let := smoothLieGroup F G hs
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) InfAd :=
      LieGroup.of_le (n := ∞) (by simp)
    exact fun u hu => hV.2.2.1 ⟨signedSquares hs Y J, hY.2.2⟩ u hu.1
  obtain ⟨s, y, hy, hsm, he, hny, hpair⟩ := hY.exists_detectingEigenvector hρ hG
    D.compact hc Z hi hact w hwz hw
  have hq := compactSquares_eq_of_signed (J := J) π∞ y hsm a s he (hact ⟨y, hsm⟩ hy)
  have hcoef : (fun k : D.K => ⟪π∞ (k.val)⁻¹ y, w⟫_ℂ) ∈ B := by
    convert hcoeff (innerSL ℂ y) using 1
    funext k
    change ⟪ρ (ofInfinite F G (k.val)⁻¹) y, w⟫_ℂ = ⟪y, ρ (ofInfinite F G k.val) w⟫_ℂ
    rw [← inner_map_map_of_norm hρ (ofInfinite F G k.val) (ρ _ _),
      ← Module.End.mul_apply, ← map_mul, map_inv, mul_inv_cancel, map_one, Module.End.one_apply]
  obtain ⟨hrow, hre, hpos⟩ := T.projected_row hG ρ hρ hp hsm hny he
  have hsL := hbound π∞ w y a s hsm hcoef hpair hq (hA ν ht) hre hpos
  have hsub := (le_isotypicPart hρ hirr).trans (isotypicPart_le_discretePart hρ _)
  have hmem : y ∈ discreteEigenblock hs X₀ ρ b.level s := ⟨⟨hsub hy.1, hy.2⟩, hrow⟩
  refine ⟨y, (le_iSup (fun r : {s : ℂ // ‖s‖ ≤ L} =>
    discreteEigenblock hs X₀ ρ b.level r.val) ⟨s, hsL⟩) hmem, ?_⟩
  change ⟪y, V.starProjection x⟫_ℂ ≠ 0 at hpair
  rwa [← V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy.1] at hpair

include hp hρ in
theorem finiteProfiles_of_boundedRows (hY : AdaptedFrame hs D.K Y J)
    (hB : HasRadiusCasimir C Y J)
    (hf : ∀ U : OpenSubgroup (FiniteAdelicGroupPoints F G),
      IsCompact (U : Set (FiniteAdelicGroupPoints F G)) →
      ∀ L : ℝ, 1 ≤ L → FiniteDimensional ℂ (boundedRows hs X₀ ρ U L)) :
    T.FiniteProfiles hG (radiusSet hG C t) D := by
  intro b
  obtain ⟨L, hL, hsep⟩ := T.profileSpace_separated hG D b C t ρ hρ hp hY hB
  let W := boundedRows hs X₀ ρ b.level L
  have : FiniteDimensional ℂ W := hf b.level
    (D.compact_finite.of_isClosed_subset b.level.isClosed b.le) L hL
  let P := T.profileSpace hG (radiusSet hG C t) D b
  let j : P →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp P.subtype
  apply FiniteDimensional.of_injective j
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  apply Subtype.ext
  change x.val = 0
  by_contra hne
  obtain ⟨y, hy, hpair⟩ := hsep x.val x.property hne
  have horth : x.val ∈ Wᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx
  exact hpair ((W.mem_orthogonal _).mp horth y hy)

end TraceTerm

end Langlands.TraceFormula.Ordinary
