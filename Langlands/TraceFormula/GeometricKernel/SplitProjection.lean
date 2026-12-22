import Langlands.TraceFormula.GeometricKernel.SplitGamma

/-! # Fixed and complementary coordinates for the relative split factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
local notation "R" => roots b.perm
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "X" => fun J => (StandardParabolicFamily.relativeSimpleRoots fam₀ (j₀ J) → ℝ)
local notation "v₀" => splitHeight D b
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
open GroupScheme.ArthurRelative
local notation "Δ" => simpleRelativeRoots D.i D.ν
local notation "E" => fun J => b.fixedRelative D.reflections (R J) Δ
local notation "Y" => Relative b.perm

/-- From ordinary coroot coordinates to twisted orbit-weight coordinates. -/
def splitProjection (J : Index b.perm) : X J →ₗ[ℝ] Y J :=
  (L₀ J).comp (v₀ J)

local notation "p₀" => splitProjection D b

private theorem common_span : corootSubspace D.reflections Δ = (fam₀).coroots.realCorootSpan := by
  have hs := standardLeviRealDecomposition F G D.reductive D.torus D.i D.maximal D.ν D.generic
    D.reflections
  obtain ⟨I,hI⟩ := exists_isWeylInvariantInnerProduct D.reductive D.maximal
  exact hs.2.2.1.trans ((fam₀).coroots.realCorootSpan_eq_annihilator D.maximal.isSplitSubtorus.1
    (isCompl_relativeRootSpanReal D.reductive D.maximal) I hI).symm

/-- The relative split chart takes values in the usual relative space
also for the reflection data of the truncation datum. -/
theorem splitHeight_mem (J : Index b.perm) (u : X J) :
    v₀ J u ∈ relativeSpace D.reflections (R J) Δ := by
  have h := (fam₀).relativeSplitVector_mem (j₀ J) u
  exact ⟨h.1, D.common_span.ge h.2⟩

theorem splitHeight_injective (J : Index b.perm) : Function.Injective (v₀ J) := by
  intro x y h
  funext a
  exact ((fam₀).relativeSplitVector_weight (j₀ J) x a).symm.trans
    ((congrArg (fun t => (fam₀).weightCoordinate (j₀ J) t a) h).trans
      ((fam₀).relativeSplitVector_weight (j₀ J) y a))

/-- Choose the unique fixed relative vector with the given orbit weights. -/
def fixedLift (J : Index b.perm) : Y J ≃ₗ[ℝ] E J :=
  (LinearEquiv.ofBijective ((L₀ J).domRestrict (E J))
    (bijective_ker D.reductive D.maximal D.generic D.reflections b J).1).symm

private def coordinates (fam : StandardParabolicFamily F G) (J : Global.StandardIndex F G fam.i fam.ν) :
    V fam.T →ₗ[ℝ] (fam.relativeSimpleRoots J → ℝ) :=
  LinearMap.pi fun a => ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν
    fam.coroots (simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Set (characterLattice fam.T)) a.val

/-- Lift orbit weights to ordinary coordinates along the fixed subspace. -/
def splitSection (J : Index b.perm) : Y J →ₗ[ℝ] X J :=
  let w : V D.torus →ₗ[ℝ] X J := coordinates fam₀ (j₀ J)
  w.comp ((E J).subtype.comp (D.fixedLift b J).toLinearMap)

local notation "s₀" => splitSection D b

theorem splitHeight_section (J : Index b.perm) (y : Y J) :
    v₀ J (s₀ J y) = (D.fixedLift b J y).val := by
  have hx := (D.fixedLift b J y).property.1
  exact (fam₀).relativeSplitVector_weightCoordinate (j₀ J) («Y» := (D.fixedLift b J y).val)
    ⟨hx.1, D.common_span.le hx.2⟩

theorem splitProjection_section (J : Index b.perm) (y : Y J) : p₀ J (s₀ J y) = y := by
  change L₀ J (v₀ J (s₀ J y)) = y
  rw [D.splitHeight_section]
  exact (D.fixedLift b J).symm_apply_apply y

theorem splitProjection_surjective (J : Index b.perm) : Function.Surjective (p₀ J) :=
  fun y => ⟨s₀ J y, D.splitProjection_section b J y⟩

theorem splitProjection_bijective_of_fixed (h : b.fixedTorus = ⊤) (J : Index b.perm) :
    Function.Bijective (p₀ J) := by
  refine ⟨?_, D.splitProjection_surjective b J⟩
  intro x y he
  have hf (u : X J) : v₀ J u ∈ E J := ⟨D.splitHeight_mem b J u, by rw [h]; exact Submodule.mem_top⟩
  have hxy : (⟨v₀ J x, hf x⟩ : E J) = ⟨v₀ J y, hf y⟩ := (D.fixedLift b J).symm.injective he
  have hval := congrArg Subtype.val hxy
  exact D.splitHeight_injective b J hval

theorem splitProjection_bijective (b : BasedAction D.i D.ν (Iso.refl G)) (J : Index b.perm) :
    Function.Bijective (D.splitProjection b J) :=
  D.splitProjection_bijective_of_fixed b (ProjectionProof.identity b).2 J

/-- Product of the fixed section and the kernel, in ordinary split coordinates. -/
def splitEquiv (J : Index b.perm) : (Y J × LinearMap.ker (p₀ J)) ≃ₗ[ℝ] X J where
  toFun q := s₀ J q.1 + q.2.val
  invFun u := (p₀ J u, ⟨u - s₀ J (p₀ J u), by
    rw [LinearMap.mem_ker, map_sub, D.splitProjection_section, sub_self]⟩)
  left_inv := by
    rintro ⟨y, v⟩
    have hv := LinearMap.mem_ker.mp v.property
    apply Prod.ext
    · simp only [map_add, D.splitProjection_section, hv, add_zero]
    · apply Subtype.ext
      simp only [map_add, D.splitProjection_section, hv, add_zero, add_sub_cancel_left]
  right_inv := by
    intro u
    change s₀ J (p₀ J u) + (u - s₀ J (p₀ J u)) = u
    abel
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' := by
    intro c q
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Submodule.coe_smul_of_tower,
      smul_add]

theorem splitProjection_equiv (J : Index b.perm) (q : Y J × LinearMap.ker (p₀ J)) :
    p₀ J (D.splitEquiv b J q) = q.1 := by
  change p₀ J (s₀ J q.1 + q.2.val) = _
  rw [map_add, D.splitProjection_section, LinearMap.mem_ker.mp q.2.property, add_zero]

/-- Only the translated first coordinate enters the cutoff. -/
theorem splitGamma_equiv (J : Index b.perm) (t : V D.torus) (z : A)
    (q : Y J × LinearMap.ker (p₀ J)) (k : D.K) :
    D.splitGamma b J t z (D.splitEquiv b J q) k = D.splitGamma b J 0 z (s₀ J (q.1 - L₀ J t)) k := by
  have he : L₀ J (v₀ J (D.splitEquiv b J q) - t) = L₀ J (v₀ J (s₀ J (q.1 - L₀ J t)) - 0) := by
    rw [sub_zero, map_sub]
    change p₀ J (D.splitEquiv b J q) - L₀ J t = p₀ J (s₀ J (q.1 - L₀ J t))
    rw [D.splitProjection_equiv, D.splitProjection_section]
  apply gamma_congr _ _ _ _ _ _ he
  rw [map_sub, map_sub _ (v₀ J (s₀ J (q.1 - L₀ J t)) - 0), he]

end Langlands.TraceFormula.Ordinary.Truncation.Data
