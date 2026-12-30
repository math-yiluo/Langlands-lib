import Langlands.Stabilization.TwistedElliptic.KernelLevel

/-! # Comparing finitely many adelic-class cycles at a common level -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped TensorProduct MonoidalCategory NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.KernelLevel

open GroupScheme Global ClassFieldTheory.Global Adelic GroupScheme.TorusPointsTensorGalois

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

include hT in
private theorem eventually_value {I : Type*} (z : I → Classes T) (hz : (Set.range z).Finite) :
    ∃ L : Level F, ∀ E : Level F, L ≤ E → ∀ [NumberField E] (h : Split T E) (i : I),
      ∃ t, value E.toIntermediateField h t = z i := by
  classical
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := locallyOfFiniteType_of_isTorus hT
  obtain ⟨L,_,hl⟩ := exists_levelClass_finset T ⊥ hz.toFinset
  refine ⟨L,fun E hLE _ h i => ?_⟩
  obtain ⟨p,hp⟩ := hl (z i) (hz.mem_toFinset.mpr ⟨i,rfl⟩)
  let q := Lie.affineMap T.toGrp (Algebra.TensorProduct.map
    (IntermediateField.inclusion (show L.toIntermediateField ≤ E.toIntermediateField from hLE))
    (AlgHom.id F 𝔸[F])) p
  obtain ⟨x,hx⟩ := levelClass_mem_range_tensorValue T E.toIntermediateField h q
  exact ⟨x, (congrArg Additive.toMul hx).trans ((levelClass_inclusion T hLE p).trans hp)⟩

variable (D : ThreeTori F) (E : IntermediateField F (AlgebraicClosure F))
  [NumberField E] [IsGalois F E] [FiniteDimensional F E] (hA : Split D.A E) (hB : Split D.B E)
  (a : cocycles₂ (relativeIdeleClassRepresentation F E))
  (ha : Tate.IsTateClass (relativeIdeleClassRepresentation F E) (H2π _ a))

/-- A common finite quotient for the first two cochains of a cycle. -/
structure Model (y : D.classes.cycles) where
  d : Gal(E/F) × Gal(E/F) → tensor D.A E
  w : Gal(E/F) → tensor D.B E
  hd : ∀ σ τ, value E hA (d (res E σ, res E τ)) = y.val.1 (σ,τ)
  hw : ∀ σ, value E hB (w (res E σ)) = y.val.2.1 σ

omit [NumberField E] [IsGalois F E] [FiniteDimensional F E] in
theorem eventually_model (y : D.classes.cycles) :
    ∃ L : Level F, ∀ K : Level F, L ≤ K → ∀ [NumberField K] (h : Split D.A K) (k : Split D.B K),
      Nonempty (Model D K.toIntermediateField h k y) := by
  classical
  have hy : D.classes.IsCycle y.val := y.property
  obtain ⟨L₁,h₁⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂ F
    (AlgebraicClosure F) hy.1
  obtain ⟨L₂,h₂⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F
    (AlgebraicClosure F) hy.2.1
  obtain ⟨L₃,h₃⟩ := eventually_value D.A D.torusA y.val.1 hy.1.range_finite
  obtain ⟨L₄,h₄⟩ := eventually_value D.B D.torusB y.val.2.1 hy.2.1.range_finite
  refine ⟨(L₁ ⊔ L₂) ⊔ (L₃ ⊔ L₄), fun K hK _ h k => ?_⟩
  obtain ⟨h12,h34⟩ := sup_le_iff.mp hK
  obtain ⟨h1,h2⟩ := sup_le_iff.mp h12
  obtain ⟨h3,h4⟩ := sup_le_iff.mp h34
  choose s hs using res_surj K.toIntermediateField
  choose d hd using h₃ K h3 h
  choose w hw using h₄ K h4 k
  refine ⟨⟨fun p => d (s p.1, s p.2), fun g => w (s g), fun σ τ => ?_,fun σ => ?_⟩⟩
  · refine (hd _).trans ?_
    exact GaloisCohomology.Local.eq_of_restrictNormal_eq h₁ K.toIntermediateField
      (IntermediateField.fixingSubgroup_le h1) (hs _) (hs _)
  · refine (hw _).trans ?_
    exact eq_of_restrictNormalHom_eq L₂.toIntermediateField K.toIntermediateField h2 h₂ (hs _)

variable {D E hA hB}

omit [FiniteDimensional F E] in
theorem Model.cocycle {y : D.classes.cycles} (p : Model D E hA hB y) :
    p.d ∈ cocycles₂ (tensor D.A E) := by
  rw [mem_cocycles₂_iff]
  intro g h j
  obtain ⟨σ,rfl⟩ := res_surj E g
  obtain ⟨τ,rfl⟩ := res_surj E h
  obtain ⟨υ,rfl⟩ := res_surj E j
  apply value_inj E hA D.torusA
  rw [value_add, value_add, value_act, ← map_mul (res E) σ τ, ← map_mul (res E) τ υ, p.hd, p.hd, p.hd, p.hd]
  exact (y.property.2.2.1 σ τ υ).symm

omit [FiniteDimensional F E] in
theorem Model.middle {y : D.classes.cycles} (p : Model D E hA hB y) (g h : Gal(E/F)) :
    (tensor D.B E).ρ g (p.w h) - p.w (g*h) + p.w g = (push D.f E).hom (p.d (g,h)) := by
  obtain ⟨σ,rfl⟩ := res_surj E g
  obtain ⟨τ,rfl⟩ := res_surj E h
  apply value_inj E hB D.torusB
  rw [value_add, value_sub, value_act, value_push D.f E hA hB, ← map_mul (res E) σ τ, p.hw, p.hw, p.hw, p.hd]
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]
  exact y.property.2.2.2.1 σ τ

abbrev Model.Form {y : D.classes.cycles} (p : Model D E hA hB y) :=
  KernelTensor.Form (relativeIdeleClassRepresentation F E) (latticeRepresentation F E D.A)
    (latticeRepresentation F E D.B) (post D.f E) a p.d p.w

include ha in
theorem Model.exists_form {y : D.classes.cycles} (p : Model D E hA hB y) :
    Nonempty (p.Form a) := by
  have := latticeRepresentation_free F E D.A hA
  have := latticeRepresentation_free F E D.B hB
  have := NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E D.B hB
  exact KernelTensor.exists_form _ _ _ (post D.f E) a ha p.d p.w p.cocycle p.middle

omit [NumberField E] [IsGalois F E] [FiniteDimensional F E] in
/-- A finite list of cycles admits a common splitting level. -/
theorem common_level {I : Type*} [Fintype I] (y : I → D.classes.cycles) :
    ∃ K : Level F, ∃ (h : Split D.A K) (k : Split D.B K), ∀ [NumberField K] (i : I),
      Nonempty (Model D K.toIntermediateField h k (y i)) := by
  classical
  choose L hL using fun i => eventually_model D (y i)
  obtain ⟨A,hA⟩ := exists_finiteGalois_isSplitTorus D.A D.torusA
  obtain ⟨B,hB⟩ := exists_finiteGalois_isSplitTorus D.B D.torusB
  let K := (A ⊔ B) ⊔ Finset.univ.sup L
  refine ⟨K,hA K (le_sup_of_le_left le_sup_left), hB K (le_sup_of_le_left le_sup_right),
    fun [_] i => hL i K ?_ (hA K (le_sup_of_le_left le_sup_left)) (hB K (le_sup_of_le_left le_sup_right))⟩
  exact le_sup_of_le_right (Finset.le_sup (f := L) (Finset.mem_univ i))

end Langlands.Stabilization.TwistedElliptic.KernelLevel
