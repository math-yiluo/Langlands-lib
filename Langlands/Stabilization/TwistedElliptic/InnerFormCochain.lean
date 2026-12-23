import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.LocalGroupIsoRefinement
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.Endoscopy.Weighted.LieGeometricAdjoint
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # The cochains of a quasi-split twisted inner form

Labesse III.2.1. A connected reductive group `G` over `F` has a quasi-split
inner form `H` with an isomorphism `e` over the algebraic closure and a locally
constant cochain `u` with `e(σ g) = u σ · σ(e g) · (u σ)⁻¹`
(`exists_closure_cochain`). Given moreover an automorphism `ψ` of `H` and a
point `r` with `e ∘ θ = Int(r) ∘ ψ ∘ e`, the cochain
`z σ = u σ · σ(r) · ψ(u σ)⁻¹ · r⁻¹` is central with coboundary
`∂u · ψ(∂u)⁻¹`, and the chart map `p ↦ e(p) · r` satisfies the descent
equation; `nonempty_twistedInnerForm_of_pinned` assembles a
`TwistedInnerForm` from these data.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

namespace InnerFormCochain

/-! ### Group theory -/

section Algebra

theorem commute_of_conj_eq {M : Type*} [Group M] {a b : M}
    (h : ∀ x, a * x * a⁻¹ = b * x * b⁻¹) (x : M) : Commute (a * b⁻¹) x := by
  have h1 := h (b⁻¹ * x * b)
  have e : b * (b⁻¹ * x * b) * b⁻¹ = x := by group
  rw [e] at h1
  show a * b⁻¹ * x = x * (a * b⁻¹)
  calc a * b⁻¹ * x = a * (b⁻¹ * x * b) * a⁻¹ * (a * b⁻¹) := by group
    _ = x * (a * b⁻¹) := by rw [h1]

variable {Γ A B : Type*} [Group Γ] [Group A] [Group B]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]
  (E : A ≃* B) (Θ : A ≃* A) (P : B ≃* B) (u : Γ → B) (r : B)

theorem commute_smul {σ : Γ} {c : B} (hc : ∀ x, Commute c x) (x : B) :
    Commute (σ • c) x := by
  obtain ⟨y, rfl⟩ : ∃ y, σ • y = x := ⟨σ⁻¹ • x, smul_inv_smul σ x⟩
  show σ • c * σ • y = σ • y * σ • c
  rw [← smul_mul', ← smul_mul', (hc y).eq]

theorem commute_map {c : B} (hc : ∀ x, Commute c x) (x : B) : Commute (P c) x := by
  obtain ⟨y, rfl⟩ := P.surjective x
  show P c * P y = P y * P c
  rw [← map_mul, ← map_mul, (hc y).eq]

variable (hE : ∀ σ g, E (σ • g) = u σ * (σ • E g) * (u σ)⁻¹)

include hE in
theorem defect_commute (σ τ : Γ) (x : B) :
    Commute (u σ * (σ • u τ) * (u (σ * τ))⁻¹) x := by
  apply commute_of_conj_eq
  intro y
  obtain ⟨g, rfl⟩ : ∃ g, (σ * τ) • E g = y :=
    ⟨E.symm ((σ * τ)⁻¹ • y), by rw [MulEquiv.apply_symm_apply, smul_inv_smul]⟩
  have h1 := hE (σ * τ) g
  have h2 : E ((σ * τ) • g) =
      u σ * (σ • u τ) * ((σ * τ) • E g) * (u σ * (σ • u τ))⁻¹ := by
    rw [mul_smul, hE, hE, smul_mul', smul_mul', smul_inv', ← mul_smul]
    group
  rw [h1] at h2
  exact h2.symm

variable (hΘ : ∀ (σ : Γ) g, σ • Θ g = Θ (σ • g)) (hP : ∀ (σ : Γ) b, σ • P b = P (σ • b))
  (hc : ∀ g, E (Θ g) = r * P (E g) * r⁻¹)

/-- The central cochain `z σ = u σ σ(r) ψ(u σ)⁻¹ r⁻¹`. -/
def zeta (σ : Γ) : B := u σ * (σ • r) * (P (u σ))⁻¹ * r⁻¹

include hE hΘ hP hc in
theorem zeta_commute (σ : Γ) (x : B) : Commute (zeta P u r σ) x := by
  have : zeta P u r σ = (u σ * (σ • r)) * (r * P (u σ))⁻¹ := by
    unfold zeta
    group
  rw [this]
  apply commute_of_conj_eq
  intro y
  obtain ⟨g, rfl⟩ : ∃ g, P (σ • E g) = y :=
    ⟨E.symm (σ⁻¹ • P.symm y), by rw [MulEquiv.apply_symm_apply, smul_inv_smul,
      MulEquiv.apply_symm_apply]⟩
  have h1 : E (Θ (σ • g)) = (r * P (u σ)) * P (σ • E g) * (r * P (u σ))⁻¹ := by
    rw [hc, hE, map_mul, map_mul, map_inv]
    group
  have h2 : E (Θ (σ • g)) = (u σ * (σ • r)) * P (σ • E g) * (u σ * (σ • r))⁻¹ := by
    rw [← hΘ, hE, hc, smul_mul', smul_mul', smul_inv', hP]
    group
  exact h2.symm.trans h1

include hE hΘ hP hc in
theorem zeta_defect (σ τ : Γ) :
    zeta P u r σ * (σ • zeta P u r τ) * (zeta P u r (σ * τ))⁻¹ =
      (u σ * (σ • u τ) * (u (σ * τ))⁻¹) * (P (u σ * (σ • u τ) * (u (σ * τ))⁻¹))⁻¹ := by
  have hz := zeta_commute E Θ P u r hE hΘ hP hc
  have hd := defect_commute E u hE σ τ
  have hPd := commute_map P hd
  have hsz := commute_smul (σ := σ) (hz τ)
  set d := u σ * (σ • u τ) * (u (σ * τ))⁻¹ with hd_def
  have hsmul : σ • zeta P u r τ =
      (σ • u τ) * ((σ * τ) • r) * (P (σ • u τ))⁻¹ * (σ • r)⁻¹ := by
    unfold zeta
    rw [smul_mul', smul_mul', smul_mul', smul_inv', smul_inv', hP, mul_smul]
  -- move the central factor `σ • z τ` inside `z σ`
  have step0 : ∀ w : B, (∀ x, Commute w x) →
      zeta P u r σ * w = u σ * w * ((σ • r) * (P (u σ))⁻¹ * r⁻¹) := by
    intro w hw
    unfold zeta
    calc u σ * (σ • r) * (P (u σ))⁻¹ * r⁻¹ * w
        = u σ * (((σ • r) * (P (u σ))⁻¹ * r⁻¹) * w) := by group
      _ = u σ * (w * ((σ • r) * (P (u σ))⁻¹ * r⁻¹)) := by
          rw [← (hw ((σ • r) * (P (u σ))⁻¹ * r⁻¹)).eq]
      _ = _ := by group
  have step1 := step0 _ hsz
  have hd' : (u (σ * τ))⁻¹ * d * u (σ * τ) = d := by
    rw [mul_assoc, (hd _).eq, inv_mul_cancel_left]
  have hPdef : (P d)⁻¹ = (P (σ • u τ))⁻¹ * (P (u σ))⁻¹ * P (u (σ * τ)) := by
    rw [← hd', hd_def]
    simp only [map_mul, map_inv]
    group
  have hud : u σ * (σ • u τ) = d * u (σ * τ) := by rw [hd_def]; group
  rw [step1, hsmul]
  unfold zeta
  calc u σ * ((σ • u τ) * ((σ * τ) • r) * (P (σ • u τ))⁻¹ * (σ • r)⁻¹) *
        ((σ • r) * (P (u σ))⁻¹ * r⁻¹) *
        (u (σ * τ) * ((σ * τ) • r) * (P (u (σ * τ)))⁻¹ * r⁻¹)⁻¹
      = (u σ * (σ • u τ)) * (((σ * τ) • r) *
          ((P (σ • u τ))⁻¹ * (P (u σ))⁻¹ * P (u (σ * τ))) *
          ((σ * τ) • r)⁻¹) * (u (σ * τ))⁻¹ := by group
    _ = (u σ * (σ • u τ)) * (((σ * τ) • r) * (P d)⁻¹ * ((σ * τ) • r)⁻¹) *
          (u (σ * τ))⁻¹ := by rw [← hPdef]
    _ = (u σ * (σ • u τ)) * ((P d)⁻¹ * ((σ * τ) • r) * ((σ * τ) • r)⁻¹) *
          (u (σ * τ))⁻¹ := by rw [((hPd _).inv_left).eq]
    _ = (u σ * (σ • u τ)) * ((u (σ * τ))⁻¹ * (P d)⁻¹) := by
          rw [mul_inv_cancel_right, mul_assoc, ((hPd _).inv_left).eq]
    _ = d * (P d)⁻¹ := by rw [hd_def]; group

include hE hΘ hP hc in
theorem zeta_descent (σ : Γ) (p : A) :
    E (σ • p) * r = (zeta P u r σ)⁻¹ * ((u σ)⁻¹⁻¹ * (σ • (E p * r)) * P (u σ)⁻¹) := by
  have hz := zeta_commute E Θ P u r hE hΘ hP hc σ
  have hzi : (zeta P u r σ)⁻¹ = (u σ)⁻¹ * r * P (u σ) * (σ • r)⁻¹ := by
    have h1 : (zeta P u r σ)⁻¹ = (u σ)⁻¹ * (zeta P u r σ)⁻¹ * u σ := by
      rw [mul_assoc, ((hz _).inv_left).eq]
      group
    rw [h1]
    unfold zeta
    group
  rw [hE, smul_mul', map_inv]
  calc u σ * (σ • E p) * (u σ)⁻¹ * r
      = u σ * (σ • E p) * ((u σ)⁻¹ * r * P (u σ) * (σ • r)⁻¹) *
          ((σ • r) * (P (u σ))⁻¹) := by group
    _ = u σ * (σ • E p) * (zeta P u r σ)⁻¹ * ((σ • r) * (P (u σ))⁻¹) := by
          rw [← hzi]
    _ = (zeta P u r σ)⁻¹ * (u σ * (σ • E p)) * ((σ • r) * (P (u σ))⁻¹) := by
          rw [((hz _).inv_left).eq]
    _ = _ := by group

end Algebra

/-! ### Galois continuity -/

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

theorem isLocallyConstant_of_fixing {X : Type*} (f : Gal F → X)
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (hf : ∀ σ τ, τ ∈ E.fixingSubgroup → f (σ * τ) = f σ) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ₀
  have hopen : IsOpen ((fun σ => σ₀⁻¹ * σ) ⁻¹' (E.fixingSubgroup : Set (Gal F))) :=
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  have hmem : σ₀ ∈ (fun σ => σ₀⁻¹ * σ) ⁻¹' (E.fixingSubgroup : Set (Gal F)) := by
    simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact one_mem _
  filter_upwards [hopen.mem_nhds hmem] with σ hσ
  have h := hf σ₀ (σ₀⁻¹ * σ) hσ
  rwa [mul_inv_cancel_left] at h

theorem isLocallyConstant_smul [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (g : Geom G) :
    IsLocallyConstant (fun σ : Gal F => σ • g) := by
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F (AlgebraicClosure F)
    (fun _ : PUnit.{u + 1} => GaloisPoint.coordinates F G (AlgebraicClosure F) g)
  apply isLocallyConstant_of_fixing _ E
  intro σ τ hτ
  show (σ * τ) • g = σ • g
  rw [mul_smul]
  congr 1
  apply (GaloisPoint.coordinates F G (AlgebraicClosure F)).injective
  ext a
  exact (GaloisPoint.coordinates_conjugate F (AlgebraicClosure F) G τ g a).trans
    (DFunLike.congr_fun (hfix τ hτ PUnit.unit) a)

/-! ### Centrality -/

theorem isCentralPoint_of_commute (hH : IsConnectedReductive H) {z : Geom H}
    (hz : ∀ g, Commute z g) : IsCentralPoint z := by
  let M := overClosure H
  have hM : IsConnectedReductive M :=
    connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) H hH
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : Smooth M.X.hom := hM.smooth
  have : ConnectedSpace M.X.left := hM.connectedSpace
  have := CharacterLatticeProof.isDomain_coord M
  have : Algebra.FiniteType (AlgebraicClosure F) (Lie.coordinateAlgebra M) :=
    Lie.coordinateAlgebraFiniteType M
  have hc : (geomEquiv H).symm z ∈ Subgroup.center (rationalPoints M) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply (geomEquiv H).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact (hz _).eq.symm
  have hs := RationalCenterComparisonProof.center_le_schemeCenterPoints M
    (fun d hd => BorelFieldExtension.exists_algHom_ne_zero (K := AlgebraicClosure F)
      (R := Lie.coordinateAlgebra M) hd) hc
  change _ ∈ (center M).carrier _ at hs
  rw [center_baseChange, SubgroupFunctor.mem_baseChange] at hs
  have hz' : z = (Over.isoMk (Iso.refl _) (by simp) :
      Over.mk (toAlgebraicClosure F) ≅
        (Over.map (toAlgebraicClosure F)).obj (Over.mk (𝟙 _))).hom ≫
      baseChangePointsEquiv (toAlgebraicClosure F) H (Over.mk (𝟙 _))
        ((geomEquiv H).symm z) := by
    conv_lhs => rw [← (geomEquiv H).apply_symm_apply z]
    rfl
  rw [hz']
  exact (center H).comp_mem _ hs

/-! ### The cochain of a quasi-split inner form -/

theorem geomIso_symm_apply (e : overClosure G ≅ overClosure H) (g : Geom H) :
    geomIso e.symm g = (geomIso e).symm g := by
  apply (geomIso e).injective
  rw [MulEquiv.apply_symm_apply, ← InnerFormTransport.geomIso_trans, Iso.symm_self_id]
  simp only [geomIso, MulEquiv.trans_apply]
  rw [← (geomEquiv H).apply_symm_apply g]
  rw [MulEquiv.symm_apply_apply]
  congr 1

theorem geomIso_toBaseChangeIso (e : LocalGroupIso G H (ringTest F (AlgebraicClosure F)))
    (g : Geom G) : geomIso e.toBaseChangeIso g = e.toFun (𝟙 _) g := by
  let T : Over (ringTest F (AlgebraicClosure F)).left := Over.mk (𝟙 _)
  let κ : ringTest F (AlgebraicClosure F) ⟶
      (Over.map (ringTest F (AlgebraicClosure F)).hom).obj T :=
    (Over.isoMk (Iso.refl _) (by simp) : ringTest F (AlgebraicClosure F) ≅ _).hom
  have hG : ∀ y : rationalPoints (overClosure G),
      geomEquiv G y = κ ≫ baseChangePointsEquiv _ G T y := fun y => rfl
  have hH : ∀ y : rationalPoints (overClosure H),
      geomEquiv H y = κ ≫ baseChangePointsEquiv _ H T y := fun y => rfl
  obtain ⟨x, rfl⟩ := (geomEquiv G).surjective g
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [hH, hG]
  change κ ≫ baseChangePointsEquiv _ H T (x ≫ e.toBaseChangeIso.hom.hom.hom) = _
  have hκ : κ ≫ LocalGroupIso.baseChangeTestPoint T = 𝟙 _ := by
    ext1
    exact Category.id_comp _
  have h2 := e.naturality κ (LocalGroupIso.baseChangeTestPoint T)
    (baseChangePointsEquiv _ G T x)
  rw [hκ] at h2
  exact (congrArg (κ ≫ ·) (LocalGroupIso.toBaseChangeIso_hom_points e T x)).trans h2.symm

theorem smul_eq_comp (σ : Gal F) (g : Geom G) :
    σ • g = ringTestMap F σ.toAlgHom ≫ g := rfl

variable (Q : QuasiSplitInnerForm G)

theorem exists_lift (w : ringTest F (AlgebraicClosure F) ⟶ Q.adjoint.X) :
    ∃ v : ringTest F (AlgebraicClosure F) ⟶ Q.model.X, v ≫ Q.quotient.hom.hom = w := by
  have := Q.isAdjointQuotient.surjective
  have := Q.isAdjointQuotient.locallyOfFinitePresentation
  obtain ⟨a, ha⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective
    (K := AlgebraicClosure F) Q.quotient.hom.hom.left w.left
  refine ⟨Over.homMk a ?_, ?_⟩
  · have h1 := Over.w Q.quotient.hom.hom
    have h2 := Over.w w
    have h3 := congrArg (· ≫ Q.adjoint.X.hom) ha
    simp only [Category.assoc] at h3
    rw [h1] at h3
    exact h3.trans h2
  · ext1
    exact ha

/-- The geometric point of the splitting field given by an embedding. -/
def embPoint (φ : Q.carrier →ₐ[F] AlgebraicClosure F) :
    ringTest F (AlgebraicClosure F) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F Q.carrier))) :=
  ringTestMap F φ

theorem ringTestMap_comp_embPoint (σ : Gal F) (φ : Q.carrier →ₐ[F] AlgebraicClosure F) :
    ringTestMap F σ.toAlgHom ≫ embPoint Q φ = embPoint Q (σ.toAlgHom.comp φ) :=
  (ringTestMap_comp F φ σ.toAlgHom).symm

/-- The base change of the local isomorphism along an embedding of the
splitting field. -/
def closureIso (j : Q.carrier →ₐ[F] AlgebraicClosure F) : overClosure Q.model ≅ overClosure G :=
  (Q.localIso.refine (embPoint Q j)).toBaseChangeIso

theorem geomIso_closureIso (j : Q.carrier →ₐ[F] AlgebraicClosure F) (g : Geom Q.model) :
    geomIso (closureIso Q j) g = Q.localIso.toFun (embPoint Q j) g := by
  rw [closureIso, geomIso_toBaseChangeIso]
  change Q.localIso.toFun (𝟙 _ ≫ embPoint Q j) g = _
  rw [Category.id_comp]

/-- A lift of the adjoint discrepancy between two embeddings. -/
def liftCochain (j φ : Q.carrier →ₐ[F] AlgebraicClosure F) :
    ringTest F (AlgebraicClosure F) ⟶ Q.model.X :=
  (exists_lift Q (Q.cocycle.toFun (embPoint Q j) (embPoint Q φ))).choose

theorem liftCochain_spec (j φ : Q.carrier →ₐ[F] AlgebraicClosure F) :
    liftCochain Q j φ ≫ Q.quotient.hom.hom = Q.cocycle.toFun (embPoint Q j) (embPoint Q φ) :=
  (exists_lift Q _).choose_spec

theorem comp_localIso (j : Q.carrier →ₐ[F] AlgebraicClosure F) (σ : Gal F)
    (h : ringTest F (AlgebraicClosure F) ⟶ Q.model.X) :
    ringTestMap F σ.toAlgHom ≫ Q.localIso.toFun (embPoint Q j) h =
      Q.localIso.toFun (embPoint Q j) (liftCochain Q j (σ.toAlgHom.comp j) *
        (ringTestMap F σ.toAlgHom ≫ h) * (liftCochain Q j (σ.toAlgHom.comp j))⁻¹) := by
  have h1 := Q.localIso.naturality (ringTestMap F σ.toAlgHom) (embPoint Q j) h
  rw [ringTestMap_comp_embPoint] at h1
  have h2 := Q.hasDiscrepancy (embPoint Q j) (embPoint Q (σ.toAlgHom.comp j))
    (ringTestMap F σ.toAlgHom ≫ h)
  rw [← liftCochain_spec, IsAdjointQuotient.innerAction_act_lift] at h2
  exact h1.symm.trans h2.symm

theorem exists_closure_cochain (hG : IsConnectedReductive G) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsQuasiSplit H)
      (e : overClosure G ≅ overClosure H) (u : Gal F → Geom H), IsLocallyConstant u ∧
      ∀ σ g, geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹ := by
  obtain ⟨Q⟩ := quasiSplitInnerFormExistence F G hG
  let j : Q.carrier →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  refine ⟨Q.model, Q.isQuasiSplit, (closureIso Q j).symm,
    fun σ => liftCochain Q j (σ.toAlgHom.comp j), ?_, ?_⟩
  · have : Algebra.FiniteType F Q.carrier := inferInstance
    obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F (AlgebraicClosure F)
      (fun _ : PUnit.{u + 1} => j)
    apply isLocallyConstant_of_fixing _ E
    intro σ τ hτ
    show liftCochain Q j ((σ * τ).toAlgHom.comp j) = liftCochain Q j (σ.toAlgHom.comp j)
    congr 1
    ext x
    exact congrArg σ (DFunLike.congr_fun (hfix τ hτ PUnit.unit) x)
  · intro σ g
    obtain ⟨h', rfl⟩ := (geomIso (closureIso Q j)).surjective g
    rw [geomIso_symm_apply, geomIso_symm_apply, MulEquiv.symm_apply_apply]
    apply (geomIso (closureIso Q j)).injective
    rw [MulEquiv.apply_symm_apply, geomIso_closureIso, geomIso_closureIso]
    exact comp_localIso Q j σ h'

/-! ### Assembly of the inner form -/

theorem geomIso_compatible {θ : G ≅ G} {ψ : H ≅ H} (e : overClosure G ≅ overClosure H)
    (r : Geom H)
    (hc : (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ ≪≫ e =
      e ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso ψ ≪≫
        (overClosure H).innerIso ((geomEquiv H).symm r)) (g : Geom G) :
    geomIso e (geomAut θ g) = r * geomAut ψ (geomIso e g) * r⁻¹ := by
  have h := congrArg (fun e => geomIso e g) hc
  simp only [InnerFormTransport.geomIso_trans, InnerFormTransport.geomIso_innerIso] at h
  exact h

theorem nonempty_twistedInnerForm_of_pinned (hH : IsQuasiSplit H) (θ : G ≅ G)
    (e : overClosure G ≅ overClosure H) (u : Gal F → Geom H) (hu_cont : IsLocallyConstant u)
    (hu : ∀ σ g, geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹)
    (ψ : H ≅ H) (r : Geom H)
    (hψ : letI := hH.isConnectedReductive.isAffineHom
      ∃ d : GaloisCompatiblePinningData F (AlgebraicClosure F) H,
        ∃ i : d.pinning.Iso d.pinning,
          i.groupIso = (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso ψ)
    (hc : (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ ≪≫ e =
      e ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso ψ ≪≫
        (overClosure H).innerIso ((geomEquiv H).symm r)) :
    Nonempty (TwistedInnerForm θ ⟨H, hH, ψ, hψ⟩) := by
  have hc' := geomIso_compatible e r hc
  have hΘ : ∀ (σ : Gal F) g, σ • geomAut θ g = geomAut θ (σ • g) :=
    InnerFormTransport.smul_geomAut θ
  have hP : ∀ (σ : Gal F) b, σ • geomAut ψ b = geomAut ψ (σ • b) :=
    InnerFormTransport.smul_geomAut ψ
  have hzc := zeta_commute (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc'
  have hR := hH.isConnectedReductive
  have : IsAffineHom H.X.hom := hR.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := hR.smooth
  have hz_cont : IsLocallyConstant (zeta (geomAut ψ) u r) := by
    have h1 : IsLocallyConstant (fun σ : Gal F => u σ * (σ • r)) :=
      hu_cont.comp₂ (isLocallyConstant_smul r) (· * ·)
    have h2 : IsLocallyConstant (fun σ : Gal F => (geomAut ψ (u σ))⁻¹) :=
      hu_cont.comp (fun x => (geomAut ψ x)⁻¹)
    have h3 := h1.comp₂ h2 (· * ·)
    exact h3.comp₂ (IsLocallyConstant.const r⁻¹) (· * ·)
  exact ⟨{
    groupIso := e
    origin := r
    compatible := hc
    u := u
    z := zeta (geomAut ψ) u r
    u_cont := hu_cont
    z_cont := hz_cont
    z_central := fun σ => isCentralPoint_of_commute hR (hzc σ)
    defect_central := fun σ τ => isCentralPoint_of_commute hR
      (defect_commute (geomIso e) u hu σ τ)
    defect_eq := fun σ τ =>
      zeta_defect (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ τ
    group_descent := hu
    space_descent := fun σ p =>
      zeta_descent (geomIso e) (geomAut θ) (geomAut ψ) u r hu hΘ hP hc' σ p }⟩

end InnerFormCochain

end Langlands.Stabilization.TwistedElliptic
