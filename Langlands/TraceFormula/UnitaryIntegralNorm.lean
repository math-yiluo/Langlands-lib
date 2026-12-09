import Langlands.Algebra.ModuleFiniteUnitNorm
import Langlands.TraceFormula.UnitaryIntegralCoset
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent

/-!
# Integral norms in centralizers of unitary elements

Let `O` be a complete noetherian local subring of a field `F` with finite residue field, `σ` an
involution of `M_n(F)` that preserves `M_n(O)` and acts on the scalars of `O` by a ring
automorphism `c` with `τ - c(τ)` a unit for some `τ ∈ O`. For `γ ∈ U ∩ GL_n(O)` with separable
characteristic polynomial over `O`, the integral centralizer `M_n(O) ∩ Z(γ)` is a commutative
finite `O`-algebra on which `σ` acts by a ring involution, so every `σ`-fixed unit of it is a
norm `σ(w) w` (`exists_norm_of_mem_twistedCentralizer`). This discharges the norm hypothesis of
`isTwistedCosetCondition_unitaryIntegral`
(`isTwistedCosetCondition_unitaryIntegral_of_isUnit_sub`). See `UnitaryIntegralNorm.md`.
-/

namespace Langlands.TraceFormula

open Langlands.Shimura Langlands.GeneralLinearGroup Langlands.Algebra IsLocalRing

variable {F : Type*} [Field F] {n : ℕ}

section Centralizer

/-- The integral centralizer `M_n(O) ∩ Z(γ)` of a matrix `γ`, as a subring of `M_n(F)`. -/
def integralCentralizer (O : Subring F) (γ : Matrix (Fin n) (Fin n) F) :
    Subring (Matrix (Fin n) (Fin n) F) :=
  O.matrix ⊓ Subring.centralizer {γ}

variable {O : Subring F} {γ : Matrix (Fin n) (Fin n) F}

theorem mem_integralCentralizer {x : Matrix (Fin n) (Fin n) F} :
    x ∈ integralCentralizer O γ ↔ (∀ i j, x i j ∈ O) ∧ γ * x = x * γ := by
  change x ∈ O.matrix ∧ x ∈ Subring.centralizer {γ} ↔ _
  rw [Subring.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact Iff.rfl

/-- If the characteristic polynomial of `γ` is separable, any two elements of the integral
centralizer of `γ` commute. -/
theorem commute_of_mem_integralCentralizer (hγ : γ.charpoly.Separable)
    {x y : Matrix (Fin n) (Fin n) F} (hx : x ∈ integralCentralizer O γ)
    (hy : y ∈ integralCentralizer O γ) : Commute x y :=
  KottwitzLocal.commute_of_separable_charpoly hγ (mem_integralCentralizer.1 hx).2
    (mem_integralCentralizer.1 hy).2

variable (O) in
/-- The commutative ring structure on the integral centralizer of a matrix with separable
characteristic polynomial. -/
abbrev integralCentralizerCommRing (hγ : γ.charpoly.Separable) :
    CommRing (integralCentralizer O γ) :=
  { (inferInstance : Ring (integralCentralizer O γ)) with
    mul_comm := fun x y => Subtype.ext (commute_of_mem_integralCentralizer hγ x.2 y.2).eq }

variable (O γ) in
/-- The scalar matrices `a • 1` with `a ∈ O`, as a ring homomorphism into the integral
centralizer of `γ`. -/
def integralCentralizerScalar : O →+* integralCentralizer O γ :=
  ((Matrix.scalar (Fin n)).comp O.subtype).codRestrict _ fun a => by
    refine mem_integralCentralizer.2 ⟨fun i j => ?_,
      (Matrix.scalar_commute _ (fun _ => Commute.all _ _) γ).symm.eq⟩
    rw [RingHom.comp_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact a.2
    · exact O.zero_mem

theorem integralCentralizerScalar_apply (a : O) :
    (integralCentralizerScalar O γ a : Matrix (Fin n) (Fin n) F) =
      Matrix.scalar (Fin n) (a : F) :=
  rfl

variable (O) in
/-- Over a noetherian `O`, the integral centralizer of `γ` is a finite `O`-module, the
`O`-algebra structure being given by the scalar matrices. -/
theorem moduleFinite_integralCentralizer [IsNoetherianRing O] (hγ : γ.charpoly.Separable) :
    letI := integralCentralizerCommRing O hγ
    letI := (integralCentralizerScalar O γ).toAlgebra
    Module.Finite O (integralCentralizer O γ) := by
  let _ := integralCentralizerCommRing O hγ
  let _ := (integralCentralizerScalar O γ).toAlgebra
  let f : integralCentralizer O γ →ₗ[O] (Fin n → Fin n → O) :=
    { toFun := fun x i j => ⟨(x : Matrix (Fin n) (Fin n) F) i j,
        (mem_integralCentralizer.1 x.2).1 i j⟩
      map_add' := fun x y => by
        funext i j
        exact Subtype.ext rfl
      map_smul' := fun a x => by
        funext i j
        apply Subtype.ext
        change ((integralCentralizerScalar O γ a : Matrix (Fin n) (Fin n) F) *
          (x : Matrix (Fin n) (Fin n) F)) i j = (a : F) * (x : Matrix (Fin n) (Fin n) F) i j
        rw [integralCentralizerScalar_apply, Matrix.scalar_apply, Matrix.diagonal_mul] }
  refine Module.Finite.of_injective f fun x y h => Subtype.ext (Matrix.ext fun i j => ?_)
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

end Centralizer

section Involution

variable {k : Type*} [CommRing k] [Algebra k F] {σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) F)}
  {O : Subring F} {γ : Matrix (Fin n) (Fin n) F}

/-- If `σ` preserves `M_n(O)` and `γ σ(γ) = 1`, then `σ` maps the integral centralizer of `γ`
to itself. -/
theorem map_mem_integralCentralizer
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (hγσ : γ * σ γ = 1) {x : Matrix (Fin n) (Fin n) F} (hx : x ∈ integralCentralizer O γ) :
    σ x ∈ integralCentralizer O γ := by
  obtain ⟨hxO, hxγ⟩ := mem_integralCentralizer.1 hx
  refine mem_integralCentralizer.2 ⟨hσO x hxO, ?_⟩
  have h1 : σ γ * γ = 1 := mul_eq_one_comm.1 hγσ
  have h := congrArg σ hxγ
  rw [σ.apply_mul, σ.apply_mul] at h
  calc γ * σ x = γ * σ x * (σ γ * γ) := by rw [h1, mul_one]
    _ = γ * (σ x * σ γ) * γ := by simp only [mul_assoc]
    _ = γ * (σ γ * σ x) * γ := by rw [h]
    _ = γ * σ γ * σ x * γ := by simp only [mul_assoc]
    _ = σ x * γ := by rw [hγσ, one_mul]

/-- The involution `σ` restricted to the integral centralizer of a unitary `γ` with separable
characteristic polynomial; it is multiplicative there because the centralizer is commutative. -/
def integralCentralizerInvolution (hγ : γ.charpoly.Separable)
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (hγσ : γ * σ γ = 1) : integralCentralizer O γ ≃+* integralCentralizer O γ where
  toFun x := ⟨σ x, map_mem_integralCentralizer hσO hγσ x.2⟩
  invFun x := ⟨σ x, map_mem_integralCentralizer hσO hγσ x.2⟩
  left_inv x := Subtype.ext (σ.apply_apply _)
  right_inv x := Subtype.ext (σ.apply_apply _)
  map_mul' x y := Subtype.ext <| by
    change σ ((x : Matrix (Fin n) (Fin n) F) * y) = σ x * σ y
    rw [σ.apply_mul]
    exact (commute_of_mem_integralCentralizer hγ (map_mem_integralCentralizer hσO hγσ y.2)
      (map_mem_integralCentralizer hσO hγσ x.2)).eq
  map_add' x y := Subtype.ext (σ.apply_add _ _)

theorem integralCentralizerInvolution_apply (hγ : γ.charpoly.Separable)
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (hγσ : γ * σ γ = 1) (x : integralCentralizer O γ) :
    (integralCentralizerInvolution hγ hσO hγσ x : Matrix (Fin n) (Fin n) F) = σ x :=
  rfl

/-- **Norms of integral centralizer units.** Let `O` be a complete noetherian local ring with
finite residue field, `σ` an involution of `M_n(F)` preserving `M_n(O)` that acts on the scalars of
`O` through a ring automorphism `c`, and `τ ∈ O` with `τ - c(τ)` a unit. If `γ σ(γ) = 1` and the
characteristic polynomial of `γ` is separable, every `σ`-fixed unit of `M_n(O) ∩ Z(γ)` is a norm
`σ(w) w` of a unit. -/
theorem isUnitNormSurjective_integralCentralizer [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hγ : γ.charpoly.Separable)
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (hγσ : γ * σ γ = 1) (c : O ≃+* O)
    (hc : ∀ a : O, σ (Matrix.scalar (Fin n) (a : F)) = Matrix.scalar (Fin n) (c a : F))
    {τ : O} (hτ : IsUnit (τ - c τ)) :
    letI := integralCentralizerCommRing O hγ
    IsUnitNormSurjective (integralCentralizerInvolution hγ hσO hγσ) := by
  let _ := integralCentralizerCommRing O hγ
  let _ := (integralCentralizerScalar O γ).toAlgebra
  have := moduleFinite_integralCentralizer O hγ
  set s := integralCentralizerInvolution hγ hσO hγσ
  have hsc : ∀ a : O, s (algebraMap O _ a) = algebraMap O _ (c a) := fun a => Subtype.ext (hc a)
  refine isUnitNormSurjective_of_moduleFinite (O := O) s
    (fun x => Subtype.ext (σ.apply_apply _)) ?_ (τ := algebraMap O _ τ) ?_
  · refine map_mem_map_of_map_algebraMap_mem s fun a ha => ?_
    rw [hsc]
    apply algebraMap_mem_extendedMaximalIdeal
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    rwa [isUnit_map_iff]
  · rw [hsc, ← map_sub]
    exact hτ.map _

end Involution

section Unitary

variable {k : Type*} [CommRing k] [Algebra k F] {σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) F)}
  {O : Subring F}

/-- If `σ` preserves `M_n(O)`, then `σ` maps `GL_n(O)` to itself. -/
theorem units_mem_integralSubgroup_of_map_mem
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    {g : Matrix.GeneralLinearGroup (Fin n) F} (hg : g ∈ integralSubgroup (Fin n) O) :
    σ.units g ∈ integralSubgroup (Fin n) O := by
  rw [mem_integralSubgroup] at hg ⊢
  refine ⟨hσO _ hg.1, ?_⟩
  rw [← σ.units_inv]
  exact hσO _ hg.2

/-- An element of `GL_n(F)` centralizing `γ` commutes with `γ` as a matrix. -/
theorem mul_eq_mul_of_mem_twistedCentralizer {γ v : Matrix.GeneralLinearGroup (Fin n) F}
    (hv : v ∈ twistedCentralizer (MonoidHom.id _) γ) :
    (γ : Matrix (Fin n) (Fin n) F) * v = v * γ := by
  rw [mem_twistedCentralizer, MonoidHom.id_apply] at hv
  have h : γ * v = v * γ := by
    calc γ * v = v * (v⁻¹ * γ * v) := by group
      _ = v * γ := by rw [hv]
  exact congrArg Units.val h

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)]

/-- **The norm hypothesis of the unitary integral coset condition.** Let `γ ∈ U ∩ GL_n(O)` have
separable characteristic polynomial over `O`, let `σ` preserve `M_n(O)` and act on the scalars of
`O` by a ring automorphism `c` with `τ - c(τ)` a unit for some `τ ∈ O`. Then every `σ`-fixed
`u ∈ Z(γ) ∩ GL_n(O)` is `σ(w) w` for some `w ∈ Z(γ) ∩ GL_n(O)`. -/
theorem exists_norm_of_mem_twistedCentralizer {γ : σ.unitary}
    (hγ : (γ : Matrix.GeneralLinearGroup (Fin n) F) ∈ integralSubgroup (Fin n) O)
    (hs : (integralMatrixOf O ((γ : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) hγ.1).charpoly.Separable)
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (c : O ≃+* O)
    (hc : ∀ a : O, σ (Matrix.scalar (Fin n) (a : F)) = Matrix.scalar (Fin n) (c a : F))
    {τ : O} (hτ : IsUnit (τ - c τ)) :
    ∀ u ∈ twistedCentralizer (MonoidHom.id _) (γ : Matrix.GeneralLinearGroup (Fin n) F),
      u ∈ integralSubgroup (Fin n) O → σ.units u = u →
      ∃ w ∈ twistedCentralizer (MonoidHom.id _) (γ : Matrix.GeneralLinearGroup (Fin n) F),
        w ∈ integralSubgroup (Fin n) O ∧ u = σ.units w * w := by
  intro u huZ huK hfix
  set g : Matrix (Fin n) (Fin n) F := ((γ : Matrix.GeneralLinearGroup (Fin n) F) :
    Matrix (Fin n) (Fin n) F) with hg
  have hsF : g.charpoly.Separable := by
    rw [← integralMatrixOf_map O g hγ.1, Matrix.charpoly_map]
    exact hs.map
  have hγσ : g * σ g = 1 := (σ.mem_unitary_iff _).1 γ.2
  let _ := integralCentralizerCommRing O hsF
  have huB : (u : Matrix (Fin n) (Fin n) F) ∈ integralCentralizer O g :=
    mem_integralCentralizer.2 ⟨huK.1, mul_eq_mul_of_mem_twistedCentralizer huZ⟩
  have huB' : ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) ∈
      integralCentralizer O g :=
    mem_integralCentralizer.2 ⟨huK.2, mul_eq_mul_of_mem_twistedCentralizer (inv_mem huZ)⟩
  let uB : (integralCentralizer O g)ˣ :=
    ⟨⟨u, huB⟩, ⟨_, huB'⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  obtain ⟨w, hw⟩ := isUnitNormSurjective_integralCentralizer hsF hσO hγσ c hc hτ uB
    (Subtype.ext (congrArg Units.val hfix))
  let w' : Matrix.GeneralLinearGroup (Fin n) F :=
    ⟨((w : integralCentralizer O g) : Matrix (Fin n) (Fin n) F),
      (((w⁻¹ : (integralCentralizer O g)ˣ) : integralCentralizer O g) :
        Matrix (Fin n) (Fin n) F),
      congrArg Subtype.val w.mul_inv, congrArg Subtype.val w.inv_mul⟩
  have hwγ : (γ : Matrix.GeneralLinearGroup (Fin n) F) * w' = w' * γ :=
    Units.ext (mem_integralCentralizer.1 (w : integralCentralizer O g).2).2
  refine ⟨w', ?_, ⟨(mem_integralCentralizer.1 (w : integralCentralizer O g).2).1,
    (mem_integralCentralizer.1 ((w⁻¹ : (integralCentralizer O g)ˣ) :
      integralCentralizer O g).2).1⟩, Units.ext (congrArg Subtype.val hw)⟩
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, hwγ, ← mul_assoc, inv_mul_cancel,
    one_mul]

/-- **The unitary integral coset condition at unramified places.** Let `γ ∈ U ∩ GL_n(O)` have
separable characteristic polynomial over `O`, and let `σ` preserve `M_n(O)` and act on the scalars
of `O` by a ring automorphism `c` with `τ - c(τ)` a unit for some `τ ∈ O`. Then every `x ∈ U` with
`x⁻¹ γ x ∈ U ∩ GL_n(O)` is `c' k` with `c' ∈ U_γ` and `k ∈ U ∩ GL_n(O)`. -/
theorem isTwistedCosetCondition_unitaryIntegral_of_isUnit_sub {γ : σ.unitary}
    (hγ : (γ : Matrix.GeneralLinearGroup (Fin n) F) ∈ integralSubgroup (Fin n) O)
    (hs : (integralMatrixOf O ((γ : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) hγ.1).charpoly.Separable)
    (hσO : ∀ x : Matrix (Fin n) (Fin n) F, (∀ i j, x i j ∈ O) → ∀ i j, σ x i j ∈ O)
    (c : O ≃+* O)
    (hc : ∀ a : O, σ (Matrix.scalar (Fin n) (a : F)) = Matrix.scalar (Fin n) (c a : F))
    {τ : O} (hτ : IsUnit (τ - c τ)) :
    IsTwistedCosetCondition (MonoidHom.id σ.unitary) γ
      (unitaryIntegralSubgroup σ O : Set σ.unitary) :=
  isTwistedCosetCondition_unitaryIntegral O hγ hs
    (fun _ hg => units_mem_integralSubgroup_of_map_mem hσO hg)
    (exists_norm_of_mem_twistedCentralizer hγ hs hσO c hc hτ)

end Unitary

end Langlands.TraceFormula
