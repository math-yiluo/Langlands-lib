import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorels
import Langlands.Global.GeneralLinearBlockWeylConjugation
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.GroupScheme.GeneralLinearRelativeDimension
import Langlands.GroupScheme.Dynamic.GeneralLinearDecomposition
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization

/-! # The two Borels of the rational split group of degree two: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry

namespace GLTwoBorelsProof

local notation "R" => CommRingCat.of ℚ
local notation "wt" => blockShapeWeight GLTwo.blocks
local notation "P₀" => blockParabolicScheme (Fin 2) R wt
local notation "U₀" => blockUnipotentScheme (Fin 2) R wt
local notation "p₀" => blockParabolicHom (Fin 2) R wt
local notation "mG" => blockLeviHom (Fin 2) R wt
local notation "uG" => blockUnipotentHom (Fin 2) R wt
local notation "l₀" => blockLeviInclusion ℚ GLTwo.blocks
local notation "iU₀" => blockUnipotentInclusion ℚ GLTwo.blocks
local notation "π₀" => blockLimitHom (Fin 2) R wt

/-! ### The weights of the singleton blocks -/

theorem wt_zero : wt 0 = 0 := by
  have h := blockShapeWeight_index GLTwo.blocks (0 : Fin 2) (0 : Fin 1)
  rw [Langlands.Shahidi.twoBlocks_index_first] at h
  exact h

theorem wt_one : wt 1 = -1 := by
  have h := blockShapeWeight_index GLTwo.blocks (1 : Fin 2) (0 : Fin 1)
  rw [Langlands.Shahidi.twoBlocks_index_second] at h
  exact h

/-! ### The induction data -/

/-- The standard data on the rational general linear group of degree two. -/
def inductionData : InductionData ℚ GLTwo.G where
  hG := isConnectedReductive_generalLinear ℚ (Fin 2)
  K := standardCompactPoints ℚ 2
  hmax := standardCompactPoints_isMaximalCompact ℚ 2
  N := 2
  rho := 𝟙 GLTwo.G
  hrho := IsClosedSubgroup.of_iso (Iso.refl GLTwo.G)
  d := Nat.card (Fin 2 × Fin 2)
  hsmooth := smoothOfRelativeDimensionStatement (Fin 2) R
  hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth ℚ GLTwo.G
    (smoothOfRelativeDimensionStatement (Fin 2) R)

/-! ### The exchange of the two diagonal entries -/

/-- The permutation whose inverse is the transposition of the two coordinates. -/
abbrev τ : Equiv.Perm (Fin 2) := (Equiv.swap (0 : Fin 2) 1).symm

theorem wt_τ (i j : Fin 2) : wt (τ i) = wt (τ j) ↔ wt i = wt j := by
  fin_cases i <;> fin_cases j <;> simp [wt_zero, wt_one]

/-- The swap of the two diagonal entries, as an automorphism of the diagonal Levi. -/
def swapLevi : GLTwo.M ≅ GLTwo.M := blockLeviIsoOfPermutation R wt_τ

theorem swapLevi_hom_comp : swapLevi.hom ≫ mG = mG ≫ (GLTwo.G.innerIso GLTwo.w).inv :=
  blockLeviIsoOfPermutation_hom_comp R wt_τ

theorem isWeylConjugation_swapLevi :
    IsWeylConjugation p₀ l₀ p₀ l₀ GLTwo.w swapLevi.hom :=
  isWeylConjugation_of_blockPermutation ℚ GLTwo.blocks GLTwo.blocks wt_τ

/-! ### The upper Borel and its Levi projection -/

theorem l₀_eq : l₀ = blockLeviToParabolic (Fin 2) R wt :=
  (isRepresentedBy_blockParabolic (Fin 2) R wt).hom_ext (by
    rw [blockLeviInclusion_comp, blockLeviToParabolic_comp])

theorem hπ₀ : l₀ ≫ π₀ = 𝟙 GLTwo.M := by
  rw [l₀_eq]
  exact blockLeviToParabolic_comp_blockLimitHom (Fin 2) R wt

instance closedP₀ : IsClosedImmersion (p₀).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin 2) R wt

instance affineP₀ : IsAffine (P₀).X.left := blockParabolic_isAffine ℚ GLTwo.blocks

instance affineU₀ : IsAffine (U₀).X.left :=
  let : IsAffineHom (U₀).X.hom := (isClosedSubgroup_blockUnipotentHom (Fin 2) R wt).isAffineHom
  isAffine_of_isAffineHom (U₀).X.hom

instance closedU₀ : IsClosedImmersion (iU₀ ≫ p₀).hom.hom.left := by
  rw [blockUnipotentInclusion_comp]
  exact isClosedSubgroup_blockUnipotentHom (Fin 2) R wt

/-- The chosen split component and root presentation of the upper Borel. -/
abbrev r₀ := (blockRootData ℚ GLTwo.blocks).root

theorem hUR₀ : LeviSubgroup.IsGeometricUnipotentRadical iU₀ :=
  blockUnipotentInclusion_isLeviGeometricUnipotentRadical ℚ GLTwo.blocks

/-! ### Assembling an inducing parabolic -/

theorem exists_cutoff (n : ℕ) : ∃ β : (Fin n → ℝ) → ℝ,
    Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b.normed volume, b.continuous_normed, b.hasCompactSupport_normed,
    b.nonneg_normed, b.integral_normed⟩

theorem factor_mono {P : GroupScheme (Spec R)} {A : CommGroupScheme (Spec R)}
    {p : P ⟶ GLTwo.G} {l : GLTwo.M ⟶ P} {a : A.toGrp ⟶ GLTwo.M}
    (r : ParabolicRootPresentation p l a) :
    Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
  have hcomp : Mono ((CommGroupScheme.groupHom r.data.f).hom.hom.left ≫
      r.data.i.hom.hom.left) := by
    change Mono (CommGroupScheme.groupHom r.data.f ≫ r.data.i).hom.hom.left
    rw [r.isCompatible.factor_comp]
    have := r.isCompatible.splitComponent.isCentralSplitTorus.1.mono
    have := r.isCompatible.levi.isClosedSubgroup.mono
    have := r.isCompatible.parabolic.isClosedSubgroup.mono
    change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  exact mono_of_mono (CommGroupScheme.groupHom r.data.f).hom.hom.left r.data.i.hom.hom.left

/-- An inducing parabolic with Levi `GLTwo.M` from a presented parabolic, with the
Iwasawa-compatible measure and the cutoff chosen. -/
def mkInducing {P U : GroupScheme (Spec R)} {A : CommGroupScheme (Spec R)}
    [IsAffine P.X.left] [IsAffine U.X.left]
    (p : P ⟶ GLTwo.G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
    [IsClosedImmersion (iU ≫ p).hom.hom.left] (l : GLTwo.M ⟶ P) (π : P ⟶ GLTwo.M)
    (hπ : l ≫ π = 𝟙 GLTwo.M) (hUR : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (a : A.toGrp ⟶ GLTwo.M) (r : ParabolicRootPresentation p l a)
    (hK : IsIwasawaCompact p inductionData.K) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter ℚ P) :
    InducingParabolic inductionData GLTwo.M :=
  haveI : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.2.mono
  haveI : Fintype (relativeWeylGroup r.data.i) := @Fintype.ofFinite _
    (inductionData.hG.finite_relativeWeylGroup _ r.isCompatible.maximalSplit)
  haveI : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := factor_mono r
  haveI : LocallyOfFiniteType P.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
  have hμ := iwasawaCompatibleMeasureExistence ℚ GLTwo.G P GLTwo.M U A p iU l a r
    inductionData.hG hUR inductionData.K hK inductionData.hmax
  { P := P, U := U, A := A, p := p, iU := iU, l := l, π := π, hπ := hπ, hUR := hUR
    hMul := r.isIso_subgroupMultiplication inductionData.hG hUR
    a := a, r := r
    hA := r.isCompatible.splitComponent.isCentralSplitTorus.1.1
    hT := r.isCompatible.maximalSplit.isSplitSubtorus.1
    hK := hK
    μM := hμ.choose
    haar := hμ.choose_spec.1
    hμM := hμ.choose_spec.2
    n := n, e := e
    β := (exists_cutoff n).choose
    hβ := (exists_cutoff n).choose_spec }

/-- A real coordinate chart on the characters of the upper Borel. -/
def chart₀ : (Fin (Module.finrank ℝ (RealCharacterParameter ℚ P₀)) → ℝ) ≃ₗ[ℝ]
    RealCharacterParameter ℚ P₀ := by
  have := (r₀.rationalCharacters_free_finite inductionData.hG).2
  let : FiniteDimensional ℝ (RealCharacterParameter ℚ P₀) := Module.Finite.base_change ℤ ℝ _
  let : Module.Free ℝ (RealCharacterParameter ℚ P₀) :=
    Module.Free.of_divisionRing ℝ (RealCharacterParameter ℚ P₀)
  exact (Module.finBasis ℝ (RealCharacterParameter ℚ P₀)).equivFun.symm

/-! ### The two Borels -/

local notation "Ad" => GLTwo.G.innerIso GLTwo.w

/-- The upper Borel. -/
def X : InducingParabolic inductionData GLTwo.M :=
  mkInducing p₀ iU₀ l₀ π₀ hπ₀ hUR₀ (blockRootData ℚ GLTwo.blocks).a r₀
    (isIwasawaCompact_blockParabolic ℚ GLTwo.blocks) chart₀

instance closedY : IsClosedImmersion (p₀ ≫ (Ad).hom).hom.hom.left :=
  IsClosedSubgroup.comp_iso (closedP₀ : IsClosedSubgroup p₀) Ad

instance closedUY : IsClosedImmersion (iU₀ ≫ p₀ ≫ (Ad).hom).hom.hom.left := by
  rw [← Category.assoc]
  exact IsClosedSubgroup.comp_iso (closedU₀ : IsClosedSubgroup (iU₀ ≫ p₀)) Ad

theorem hK_Y : IsIwasawaCompact (p₀ ≫ (Ad).hom) inductionData.K :=
  IsIwasawaCompact.of_comp_innerIso GLTwo.w⁻¹ (by
    rw [innerIso_inv_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact isIwasawaCompact_blockParabolic ℚ GLTwo.blocks)

/-- The lower Borel: the conjugate of the upper Borel by the permutation matrix, with the
Levi inclusion twisted by the exchange of the diagonal entries. -/
def Y : InducingParabolic inductionData GLTwo.M :=
  mkInducing (p₀ ≫ (Ad).hom) iU₀ (swapLevi.hom ≫ l₀) (π₀ ≫ swapLevi.inv)
    (by rw [Category.assoc, reassoc_of% hπ₀, Iso.hom_inv_id]) hUR₀
    ((blockRootData ℚ GLTwo.blocks).a ≫ swapLevi.inv) ((r₀.compAmbientIso Ad).leviIsoComp swapLevi) hK_Y chart₀

/-! ### Compatibility of the two Borels -/

theorem realWeylParameter_comp_left {P : GroupScheme (Spec R)} (l : GLTwo.M ⟶ P)
    (s : GLTwo.M ⟶ GLTwo.M) (π : P ⟶ GLTwo.M) :
    realWeylParameter (s ≫ l) (𝟙 GLTwo.M) π = realWeylParameter (F := ℚ) l s π := by
  unfold realWeylParameter
  rw [Category.id_comp]

theorem compatible : Y.Compatible X where
  levi := by
    show (swapLevi.hom ≫ l₀) ≫ p₀ ≫ (Ad).hom = l₀ ≫ p₀
    rw [Category.assoc, reassoc_of% (blockLeviInclusion_comp ℚ GLTwo.blocks),
      reassoc_of% swapLevi_hom_comp, Iso.inv_hom_id, Category.comp_id,
      blockLeviInclusion_comp ℚ GLTwo.blocks]
  charts := by
    show MeasurePreserving (fun x => chart₀.symm
      (realWeylParameter (swapLevi.hom ≫ l₀) (𝟙 GLTwo.M) π₀ (chart₀ x))) volume volume
    rw [realWeylParameter_comp_left]
    exact measurePreserving_realWeylParameter r₀ hπ₀ isWeylConjugation_swapLevi chart₀

/-! ### The ordinary exchange -/

/-- Conjugation by the permutation matrix carries the upper Borel onto the lower one. -/
def ordinary : GLTwo.Exchange X Y (Ad) where
  parabolic := Iso.refl P₀
  radical := Iso.refl U₀
  levi := swapLevi.symm
  embedding := by
    show p₀ ≫ (Ad).hom = 𝟙 _ ≫ p₀ ≫ (Ad).hom
    rw [Category.id_comp]
  onRadical := by
    show iU₀ ≫ 𝟙 _ = 𝟙 _ ≫ iU₀
    rw [Category.id_comp, Category.comp_id]
  onLevi := by
    show l₀ ≫ 𝟙 _ = swapLevi.symm.hom ≫ swapLevi.hom ≫ l₀
    rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Category.comp_id]
  projection := by
    show π₀ ≫ swapLevi.symm.hom = 𝟙 _ ≫ π₀ ≫ swapLevi.inv
    rw [Iso.symm_hom, Category.id_comp]
  charts := by
    show MeasurePreserving (fun x => chart₀.symm
      (realWeylParameter l₀ swapLevi.symm.inv (π₀ ≫ swapLevi.inv) (chart₀ x))) volume volume
    have h : realWeylParameter l₀ swapLevi.symm.inv (π₀ ≫ swapLevi.inv) =
        realWeylParameter (F := ℚ) l₀ (𝟙 GLTwo.M) π₀ := by
      unfold realWeylParameter
      simp only [Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
    rw [h, realWeylParameter_id r₀ hπ₀]
    simp only [LinearMap.id_apply, LinearEquiv.symm_apply_apply]
    exact MeasurePreserving.id volume

/-! ### The pinned automorphism on the upper Borel -/

theorem isPinned_θ : Langlands.Endoscopy.Truncation.IsPinned GLTwo.θ :=
  Langlands.Endoscopy.Truncation.isPinned_pinnedIso R 2

theorem θ_inv : GLTwo.θ.inv = GLTwo.θ.hom :=
  Iso.inv_ext isPinned_θ.square

theorem inv_val {A : Type} [CommRing A] (g : GL (Fin 2) A) :
    (g⁻¹).val = Ring.inverse g.val.det • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]

theorem rev_one : (1 : Fin 2).rev = 0 := rfl

theorem comap_θ {F : SubgroupFunctor GLTwo.G}
    (h : ∀ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X), x ∈ F.carrier T →
      x ≫ GLTwo.θ.hom.hom.hom ∈ F.carrier T) :
    F.comap GLTwo.θ.inv = F := by
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  rw [SubgroupFunctor.mem_comap, θ_inv]
  refine ⟨fun hx => ?_, h T x⟩
  have := h T _ hx
  rwa [Category.assoc, ← Grp.comp_hom_hom, isPinned_θ.square, Grp.id_hom_hom,
    Category.comp_id] at this

theorem rep_θ {H : GroupScheme (Spec R)} {i : H ⟶ GLTwo.G} {F : SubgroupFunctor GLTwo.G}
    (hi : F.IsRepresentedBy i)
    (h : ∀ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X), x ∈ F.carrier T →
      x ≫ GLTwo.θ.hom.hom.hom ∈ F.carrier T) :
    F.IsRepresentedBy (i ≫ GLTwo.θ.hom) := by
  have := hi.comp_iso GLTwo.θ
  rwa [comap_θ h] at this

/-- The restriction of the pinned automorphism to a represented subgroup that it preserves. -/
def restrictθ {H : GroupScheme (Spec R)} {i : H ⟶ GLTwo.G} {F : SubgroupFunctor GLTwo.G}
    (hi : F.IsRepresentedBy i)
    (h : ∀ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X), x ∈ F.carrier T →
      x ≫ GLTwo.θ.hom.hom.hom ∈ F.carrier T) : H ≅ H :=
  (rep_θ hi h).isoOfIsRepresentedBy hi

theorem restrictθ_hom_comp {H : GroupScheme (Spec R)} {i : H ⟶ GLTwo.G}
    {F : SubgroupFunctor GLTwo.G} (hi : F.IsRepresentedBy i)
    (h : ∀ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X), x ∈ F.carrier T →
      x ≫ GLTwo.θ.hom.hom.hom ∈ F.carrier T) :
    (restrictθ hi h).hom ≫ i = i ≫ GLTwo.θ.hom :=
  (rep_θ hi h).isoOfIsRepresentedBy_hom_comp hi

theorem pinned_offDiag {A : Type} [CommRing A] (g : GL (Fin 2) A) (i j : Fin 2) (hij : i ≠ j)
    (h : g.val i j = 0) : (-1) ^ i.val * (g⁻¹).val j.rev i.rev * (-1) ^ j.val = 0 := by
  rw [inv_val]
  fin_cases i <;> fin_cases j <;> simp_all [rev_one]

theorem pinned_diag {A : Type} [CommRing A] (g : GL (Fin 2) A) (i : Fin 2)
    (h00 : g.val 0 0 = 1) (h11 : g.val 1 1 = 1) (h10 : g.val 1 0 = 0) :
    (-1) ^ i.val * (g⁻¹).val i.rev i.rev * (-1) ^ i.val = 1 := by
  rw [inv_val]
  fin_cases i <;> simp [rev_one, Matrix.det_fin_two, h00, h11, h10]

theorem mem_parabolic_θ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X)
    (hx : x ∈ (blockParabolic (Fin 2) R wt).carrier T) :
    x ≫ GLTwo.θ.hom.hom.hom ∈ (blockParabolic (Fin 2) R wt).carrier T := by
  rw [mem_blockParabolic] at hx ⊢
  intro i j hij
  rw [isPinned_θ.entry]
  exact pinned_offDiag _ i j (fun h => by subst h; exact lt_irrefl _ hij) (hx i j hij)

theorem mem_levi_θ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X)
    (hx : x ∈ (blockLevi (Fin 2) R wt).carrier T) :
    x ≫ GLTwo.θ.hom.hom.hom ∈ (blockLevi (Fin 2) R wt).carrier T := by
  rw [mem_blockLevi] at hx ⊢
  intro i j hij
  rw [isPinned_θ.entry]
  exact pinned_offDiag _ i j (fun h => hij (h ▸ rfl)) (hx i j hij)

theorem mem_unipotent_θ (T : Over (Spec R)) (x : T ⟶ GLTwo.G.X)
    (hx : x ∈ (blockUnipotent (Fin 2) R wt).carrier T) :
    x ≫ GLTwo.θ.hom.hom.hom ∈ (blockUnipotent (Fin 2) R wt).carrier T := by
  rw [mem_blockUnipotent] at hx ⊢
  have h10 := hx 1 0 (by simp [wt_zero, wt_one])
  have h00 := hx 0 0 le_rfl
  have h11 := hx 1 1 le_rfl
  rw [Matrix.one_apply_eq] at h00 h11
  rw [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h10
  intro i j hij
  rw [isPinned_θ.entry]
  by_cases hij' : i = j
  · subst hij'
    rw [Matrix.one_apply_eq]
    exact pinned_diag _ i h00 h11 h10
  · rw [Matrix.one_apply_ne hij']
    have h := hx i j hij
    rw [Matrix.one_apply_ne hij'] at h
    exact pinned_offDiag _ i j hij' h

/-- The pinned automorphism on the upper Borel. -/
def θB : P₀ ≅ P₀ := restrictθ (isRepresentedBy_blockParabolic (Fin 2) R wt) mem_parabolic_θ

/-- The pinned automorphism on the upper unipotent radical. -/
def θU : U₀ ≅ U₀ := restrictθ (isRepresentedBy_blockUnipotent (Fin 2) R wt) mem_unipotent_θ

/-- The pinned automorphism on the diagonal Levi. -/
def θM : GLTwo.M ≅ GLTwo.M := restrictθ (isRepresentedBy_blockLevi (Fin 2) R wt) mem_levi_θ

theorem θB_comp : θB.hom ≫ p₀ = p₀ ≫ GLTwo.θ.hom := restrictθ_hom_comp _ _

theorem θU_comp : θU.hom ≫ uG = uG ≫ GLTwo.θ.hom := restrictθ_hom_comp _ _

theorem θM_comp : θM.hom ≫ mG = mG ≫ GLTwo.θ.hom := restrictθ_hom_comp _ _

theorem onRadical_θ : iU₀ ≫ θB.hom = θU.hom ≫ iU₀ :=
  (isRepresentedBy_blockParabolic (Fin 2) R wt).hom_ext (by
    simp only [Category.assoc, θB_comp, reassoc_of% (blockUnipotentInclusion_comp ℚ GLTwo.blocks),
      blockUnipotentInclusion_comp ℚ GLTwo.blocks, θU_comp])

theorem onLevi_θ : l₀ ≫ θB.hom = θM.hom ≫ l₀ :=
  (isRepresentedBy_blockParabolic (Fin 2) R wt).hom_ext (by
    simp only [Category.assoc, θB_comp, reassoc_of% (blockLeviInclusion_comp ℚ GLTwo.blocks),
      blockLeviInclusion_comp ℚ GLTwo.blocks, θM_comp])

theorem θM_sq : θM.hom ≫ θM.hom = 𝟙 GLTwo.M :=
  (isRepresentedBy_blockLevi (Fin 2) R wt).hom_ext (by
    rw [Category.assoc, θM_comp, reassoc_of% θM_comp, isPinned_θ.square, Category.comp_id,
      Category.id_comp])

theorem θM_inv_sq : θM.inv ≫ θM.inv = 𝟙 GLTwo.M := by
  rw [Iso.inv_ext θM_sq, θM_sq]

theorem blockLeviProjection_apply {A : Type} [CommRing A]
    (g : blockParabolicSubgroup A wt) (i j : Fin 2) :
    (blockLeviProjection A wt g).val i j = if wt i = wt j then g.val.val i j else 0 := rfl

theorem pinned_blockLeviProjection {A : Type} [CommRing A] (g : blockParabolicSubgroup A wt)
    (i j : Fin 2) :
    (-1) ^ i.val * ((blockLeviProjection A wt g)⁻¹).val j.rev i.rev * (-1) ^ j.val =
      if wt i = wt j then (-1) ^ i.val * ((g.val)⁻¹).val j.rev i.rev * (-1) ^ j.val else 0 := by
  have h10 : g.val.val 1 0 = 0 := by
    have hg := g.2
    rw [mem_blockParabolicSubgroup] at hg
    exact hg 1 0 (by simp [wt_zero, wt_one])
  rw [inv_val, inv_val]
  fin_cases i <;> fin_cases j <;>
    simp [blockLeviProjection_apply, wt_zero, wt_one, rev_one, Matrix.det_fin_two, h10]

theorem π₀_θ : π₀ ≫ θM.hom = θB.hom ≫ π₀ := by
  apply (isRepresentedBy_blockLevi (Fin 2) R wt).hom_ext
  apply hom_ext_points
  intro T y
  have hθB : (y ≫ θB.hom.hom.hom) ≫ (p₀).hom.hom = (y ≫ (p₀).hom.hom) ≫ GLTwo.θ.hom.hom.hom := by
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, θB_comp]
  rw [Category.assoc, θM_comp]
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  apply (pointsEquiv (Fin 2) R T).injective
  apply Units.ext
  ext i j
  rw [isPinned_θ.entry, pointsEquiv_blockLimitHom, pointsEquiv_blockLimitHom,
    blockLeviProjection_apply]
  dsimp only
  rw [hθB, isPinned_θ.entry]
  exact pinned_blockLeviProjection _ i j

/-! ### The pinned exchange -/

theorem measurePreserving_of_pow_eq_one {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] V) (L : V →ₗ[ℝ] V) {m : ℕ} (hm : 0 < m) (hLm : L ^ m = 1) :
    MeasurePreserving (fun x => e.symm (L (e x))) volume volume := by
  set τ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap with hτ
  have hτpow : ∀ k : ℕ, τ ^ k = e.symm.toLinearMap ∘ₗ (L ^ k) ∘ₗ e.toLinearMap := by
    intro k
    induction k with
    | zero =>
      refine LinearMap.ext fun x => ?_
      simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      refine LinearMap.ext fun x => ?_
      simp [τ, Module.End.mul_apply]
  have hτm : τ ^ m = 1 := by
    rw [hτpow, hLm]
    refine LinearMap.ext fun x => ?_
    simp
  have hdet : |LinearMap.det τ| = 1 := by
    have h1 : LinearMap.det τ ^ m = 1 := by rw [← map_pow, hτm, map_one]
    have h2 : |LinearMap.det τ| ^ m = 1 := by rw [← abs_pow, h1, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm.ne').mp h2
  have hdet0 : LinearMap.det τ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨(LinearMap.continuous_of_finiteDimensional τ).measurable, ?_⟩
  change Measure.map τ volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem pinnedParameter_sq : realWeylParameter (F := ℚ) l₀ θM.inv π₀ ^ 2 = 1 := by
  rw [sq, Module.End.mul_eq_comp, realWeylParameter_comp hπ₀, θM_inv_sq,
    realWeylParameter_id r₀ hπ₀]
  rfl

/-- The pinned automorphism followed by conjugation by the permutation matrix carries the
upper Borel onto the lower one. -/
def pinned : GLTwo.Exchange X Y (GLTwo.θ ≪≫ Ad) where
  parabolic := θB
  radical := θU
  levi := θM ≪≫ swapLevi.symm
  embedding := by
    show p₀ ≫ (GLTwo.θ ≪≫ Ad).hom = θB.hom ≫ p₀ ≫ (Ad).hom
    rw [Iso.trans_hom, reassoc_of% θB_comp]
  onRadical := onRadical_θ
  onLevi := by
    show l₀ ≫ θB.hom = (θM ≪≫ swapLevi.symm).hom ≫ swapLevi.hom ≫ l₀
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, onLevi_θ]
  projection := by
    show π₀ ≫ (θM ≪≫ swapLevi.symm).hom = θB.hom ≫ π₀ ≫ swapLevi.inv
    rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% π₀_θ]
  charts := by
    show MeasurePreserving (fun x => chart₀.symm (realWeylParameter l₀
      (θM ≪≫ swapLevi.symm).inv (π₀ ≫ swapLevi.inv) (chart₀ x))) volume volume
    have h : realWeylParameter l₀ (θM ≪≫ swapLevi.symm).inv (π₀ ≫ swapLevi.inv) =
        realWeylParameter (F := ℚ) l₀ θM.inv π₀ := by
      unfold realWeylParameter
      simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rw [h]
    exact measurePreserving_of_pow_eq_one chart₀ _ two_pos pinnedParameter_sq

end GLTwoBorelsProof

open GLTwoBorelsProof in
/-- The upper and lower Borels of the rational general linear group of degree two exist
with both exchanges. -/
theorem glTwoBorels : GLTwoBorelsStatement :=
  ⟨{ D := inductionData
     compact := rfl
     X := X
     Y := Y
     upper := Iso.refl _
     upperMap := (Category.id_comp _).symm
     diagonal := blockLeviInclusion_comp ℚ GLTwo.blocks
     compatible := compatible
     ordinary := ordinary
     pinned := pinned }⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
