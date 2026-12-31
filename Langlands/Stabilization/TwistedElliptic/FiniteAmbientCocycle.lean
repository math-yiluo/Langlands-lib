import Langlands.Global.AdelicGroupProduct
import Langlands.Stabilization.TwistedElliptic.CriterionInnerHasse
import Langlands.Stabilization.TwistedElliptic.CriterionCrossedRealization
import Langlands.Stabilization.TwistedElliptic.SpecialInfiniteEndpoint
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Realization of finite cocycles on a simply connected inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

namespace FiniteCocycle

set_option backward.isDefEq.respectTransparency false

open Elliptic

variable (G) in
private abbrev ArchPoints := Lie.AffinePoints G (AlgebraicClosure F ⊗[F] InfiniteAdeles F)

variable (G) in
private abbrev diag : Geom G →* ArchPoints G := Lie.affineMap G Algebra.TensorProduct.includeLeft

variable (G) in
private abbrev act := TensorGaloisPoint.conjugate F (AlgebraicClosure F) (InfiniteAdeles F) G

variable (G) in
private abbrev extPt := TensorGaloisPoint.extend F (AlgebraicClosure F) (InfiniteAdeles F) G

set_option maxHeartbeats 1000000 in
/-- A geometric coboundary on the infinite summand splits by the Hasse principle. -/
private theorem split_arch (hG : IsSimplyConnected G) (g : ArchPoints G)
    (hg : ∀ σ : Gal F, g * (act G σ g)⁻¹ ∈ (diag G).range) :
    ∃ (x : Geom G) (y : Lie.AffinePoints G (InfiniteAdeles F)), g = diag G x * extPt G y := by
  classical
  have hred := hG.isSemisimple.isConnectedReductive
  have := hred.isAffineHom
  have := hred.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hinj : Function.Injective (diag G) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (algebraMap F (InfiniteAdeles F)).injective)
  obtain ⟨E, hfin, hgal, g₀, hg₀⟩ := exists_levelMap_eq (A := InfiniteAdeles F) G g
  choose c hc using fun σ => MonoidHom.mem_range.mp (hg σ)
  have hcoc := map_mul_of_includeLeft_eq G g c hinj hc
  have hE := eq_one_of_mem_fixingSubgroup G g c hinj hc E g₀ hg₀
  let b := GaloisCocycleFiniteRecovery.value G c hcoc E hE
  have hb := GaloisCocycleFiniteRecovery.value_mul G c hcoc E hE
  have hb₀ := affineMap_includeLeft_value G g c hc hcoc E hE g₀ hg₀
  have hloc : (GaloisCocycle.ofValues b hb).LocallyTrivial := by
    refine Cocycle.RealLocallyTrivial.locallyTrivial_of_isSimplyConnected (fun w _ => ?_) hG
    let : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    exact isTrivial_baseChange_ofValues G b hb g₀ hb₀ (Kv := w.Completion)
      (Pi.evalAlgHom F (fun v : NumberField.InfinitePlace F => v.Completion) w)
  have ht := numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
    numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel F G hG E
    (GaloisCocycle.ofValues b hb) hloc
  obtain ⟨f, hf⟩ := (GaloisCocycle.isTrivial_iff _).mp ht
  obtain ⟨y, hy⟩ := exists_extend_of_coboundary G b g₀ hb₀ f fun σ => by
    rw [← hf σ, GaloisCocycle.value_ofValues]
  refine ⟨Lie.affineMap G E.val f, y, ?_⟩
  rw [← hg₀, hy, map_mul, affineMap_levelMap_includeLeft, affineMap_levelMap_extend]

private abbrev fstAlg (F : Type u) [Field F] [NumberField F] : 𝔸[F] →ₐ[F] InfiniteAdeles F :=
  AlgHom.fst F (InfiniteAdeles F) (FiniteAdeles F)

variable (G) in
private def toArch : WidePoints G →* ArchPoints G :=
  Lie.affineMap G (TensorGaloisPoint.tensorMap F (AlgebraicClosure F) (fstAlg F))

private theorem proj_action (σ : Gal F) (x : WidePoints G) :
    toArch G (action G σ x) = act G σ (toArch G x) :=
  TensorGaloisPoint.conjugate_naturality F (AlgebraicClosure F) G (fstAlg F) σ x

private theorem proj_diagonal (x : Geom G) : toArch G (diagonal G x) = diag G x := by
  unfold toArch Adelic.diagonal diag TensorGaloisPoint.tensorMap
  rw [← Lie.affineMap_comp, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]

private theorem proj_extend [IsAffine G.X.left] (y : AdelicGroupPoints F G) :
    toArch G (extend G y) = extPt G (AdelicGroupPoints.infinite F G y) :=
  TensorGaloisPoint.extend_naturality F (AlgebraicClosure F) G (fstAlg F) y

section Evaluation

open scoped Classical
open CocharacterDatum

private def evalArch (w : NumberField.InfinitePlace F) :
    AlgebraicClosure F ⊗[F] InfiniteAdeles F →ₐ[F] AlgebraicClosure F ⊗[F] w.Completion :=
  (Pi.evalAlgHom F (fun v : NumberField.InfinitePlace F => AlgebraicClosure F ⊗[F] v.Completion) w).comp
    (Algebra.TensorProduct.piRight F F (AlgebraicClosure F)
      (fun v : NumberField.InfinitePlace F => v.Completion)).toAlgHom

private theorem eval_proj (w : NumberField.InfinitePlace F) (x : WidePoints G) :
    Lie.affineMap G (evalArch w) (toArch G x) = atInfinity G w x := by
  unfold toArch atInfinity
  rw [← Lie.affineMap_comp]
  apply congrArg (fun f : GeomAdeles F →ₐ[F] AlgebraicClosure F ⊗[F] w.Completion =>
    Lie.affineMap G f x)
  apply AlgHom.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Equality on all the infinite factors detects equality on their finite product. -/
private theorem proj_eq_one [IsAffine G.X.left] (x : WidePoints G) :
    toArch G x = 1 ↔ ∀ w, atInfinity G w x = 1 := by
  constructor
  · intro hx w
    rw [← eval_proj, hx, map_one]
  intro hx
  apply coord_injective
  ext c
  apply (Algebra.TensorProduct.piRight F F (AlgebraicClosure F)
    (fun v : NumberField.InfinitePlace F => v.Completion)).injective
  funext w
  have h : Lie.affineMap G (evalArch w) (toArch G x) = Lie.affineMap G (evalArch w) 1 := by
    rw [eval_proj, hx w, map_one]
  have h' := congrArg coord h
  rw [coord_affineMap, coord_affineMap] at h'
  exact congrArg (fun φ => φ.hom c) h'

end Evaluation

set_option maxHeartbeats 1000000 in
/-- Remove the geometric discrepancy given by crossed realization while keeping
all infinite components of the trivializing cochain equal to the identity. -/
private theorem trivialize (hG : IsSimplyConnected G) (m : Gal F → WidePoints G)
    (hm : IsLocallyConstant m) (hc : ∀ σ τ, m (σ * τ) = m σ * action G σ (m τ))
    (hinf : ∀ w σ, atInfinity G w (m σ) = 1) :
    ∃ V : WidePoints G, (∀ w, atInfinity G w V = 1) ∧ ∀ σ, m σ = V * (action G σ V)⁻¹ := by
  have := hG.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hm₁ (σ : Gal F) : toArch G (m σ) = 1 := (proj_eq_one _).mpr fun w => hinf w σ
  obtain ⟨v, hv⟩ := crossedRealization G hG m hm hc
  choose c hc' using fun σ => MonoidHom.mem_range.mp (hv σ)
  have he (σ : Gal F) : diag G (c σ) = toArch G v * (act G σ (toArch G v))⁻¹ := by
    rw [← proj_diagonal, hc', map_mul, map_mul, hm₁, mul_one, map_inv, proj_action]
  obtain ⟨x, y, hxy⟩ := split_arch hG (toArch G v) fun σ => ⟨c σ, he σ⟩
  let b := diagonal G x * extend G (AdelicGroupPoints.ofInfinite F G y)
  have hb : toArch G b = toArch G v := by
    unfold b
    rw [map_mul, proj_diagonal, proj_extend, AdelicGroupPoints.infinite_ofInfinite, hxy]
  refine ⟨v⁻¹ * b, (proj_eq_one _).mp ?_, fun σ => ?_⟩
  · rw [map_mul, map_inv, hb, inv_mul_cancel]
  have hbσ : b * (action G σ b)⁻¹ = diagonal G (x * (σ • x)⁻¹) := by
    unfold b
    rw [map_mul (action G σ), action_diagonal_smul, action_extend, map_mul (diagonal G), map_inv]
    group
  have heq : c σ = x * (σ • x)⁻¹ := by
    have hinj : Function.Injective (diag G) :=
      CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
        (S := F) (algebraMap F (InfiniteAdeles F)).injective)
    apply hinj
    rw [he, ← proj_diagonal, ← hbσ, map_mul, map_inv, proj_action, hb]
  have h : b * (action G σ b)⁻¹ = v * m σ * (action G σ v)⁻¹ := by
    rw [hbσ, ← heq, hc']
  rw [map_mul (action G σ), map_inv, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc b, h]
  group

/-- Chart isomorphisms preserve equality after specializing the adelic factor. -/
private theorem chart_eq (e : overClosure G ≅ overClosure H) (w : NumberField.InfinitePlace F)
    (a b : WidePoints G) (h : atInfinity G w a = atInfinity G w b) :
    atInfinity H w (HasseChart.wideIso e a) = atInfinity H w (HasseChart.wideIso e b) := by
  let E := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  let f := Adelic.infiniteProjection w
  have h' : Lie.affineMap (overClosure G) f (E.symm a) =
      Lie.affineMap (overClosure G) f (E.symm b) := by
    apply (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G
      (AlgebraicClosure F ⊗[F] w.Completion)).injective
    unfold E
    rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_naturality,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact h
  have he (x : WidePoints G) : Lie.affineMap (overClosure H) f (E.symm x ≫ e.hom.hom.hom) =
      Lie.affineMap (overClosure G) f (E.symm x) ≫ e.hom.hom.hom :=
    (Category.assoc _ (E.symm x) e.hom.hom.hom).symm
  unfold atInfinity
  rw [HasseChart.wideIso_apply, HasseChart.wideIso_apply,
    ← Lie.affineBaseChangeEquiv_naturality, ← Lie.affineBaseChangeEquiv_naturality]
  exact congrArg (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H
    (AlgebraicClosure F ⊗[F] w.Completion))
    ((he a).trans ((congrArg (· ≫ e.hom.hom.hom) h').trans (he b).symm))

private theorem chart_one (e : overClosure G ≅ overClosure H) (w : NumberField.InfinitePlace F)
    (a : WidePoints G) (h : atInfinity G w a = 1) :
    atInfinity H w (HasseChart.wideIso e a) = 1 := by
  have h' := chart_eq e w a 1 (h.trans (map_one _).symm)
  rwa [map_one, map_one] at h'

private theorem transfer (hG : IsSimplyConnected G) (e : overClosure G ≅ overClosure H)
    (U : Gal F → Geom H)
    (he : ∀ σ x, HasseChart.wideIso e (action G σ x) = diagonal H (U σ) *
      action H σ (HasseChart.wideIso e x) * (diagonal H (U σ))⁻¹)
    (m : Gal F → WidePoints H) (hm : IsLocallyConstant m)
    (hmul : ∀ σ τ, m (σ * τ) = m σ * (diagonal H (U σ) * action H σ (m τ) * (diagonal H (U σ))⁻¹))
    (hinf : ∀ w σ, atInfinity H w (m σ) = 1) :
    ∃ V : WidePoints H, (∀ w, atInfinity H w V = 1) ∧
      ∀ σ, m σ = V * (diagonal H (U σ) * action H σ V * (diagonal H (U σ))⁻¹)⁻¹ := by
  let n := (HasseChart.wideIso e).symm ∘ m
  have hn (σ : Gal F) : HasseChart.wideIso e (n σ) = m σ := MulEquiv.apply_symm_apply _ _
  have hc (σ τ : Gal F) : n (σ * τ) = n σ * action G σ (n τ) := by
    apply (HasseChart.wideIso e).injective
    rw [hn, map_mul, hn, he, hn, hmul]
  have hi (w : NumberField.InfinitePlace F) (σ : Gal F) : atInfinity G w (n σ) = 1 :=
    chart_one e.symm w (m σ) (hinf w σ)
  obtain ⟨V, hV, h⟩ := trivialize hG n (hm.comp (HasseChart.wideIso e).symm) hc hi
  refine ⟨HasseChart.wideIso e V, fun w => chart_one e w V (hV w), fun σ => ?_⟩
  rw [← hn σ, h σ, map_mul, map_inv, he]

end FiniteCocycle

open GaloisH1

variable {K : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)

/-- A crossed homomorphism for the inner action on the simply connected cover
which is trivial at infinity is the coboundary of a point trivial at infinity. -/
theorem TwistedInnerForm.inner_finite_coboundary {d : K ⟶ L.group} {p : H ⟶ K}
    (hc : IsSimplyConnectedDerivedCover d p) (U : Gal F → Geom H)
    (hu : ∀ σ, ∃ z : Geom L.group, IsCentralPoint z ∧ D.u σ = onPoints (p ≫ d) (U σ) * z)
    (m : Gal F → WidePoints H) (hm : IsLocallyConstant m)
    (hmul : ∀ σ τ, m (σ * τ) = m σ * (diagonal H (U σ) * action H σ (m τ) * (diagonal H (U σ))⁻¹))
    (hinf : ∀ w σ, atInfinity H w (m σ) = 1) :
    ∃ V : WidePoints H, (∀ w, atInfinity H w V = 1) ∧
      ∀ σ, m σ = V * (diagonal H (U σ) * action H σ V * (diagonal H (U σ))⁻¹)⁻¹ := by
  obtain ⟨J, C, i, r, hr⟩ := simplyConnectedDerivedCoverExistence F G D.reductive_of_chart
  obtain ⟨e, he⟩ := HasseChart.lift_iso hr hc D.groupIso
  have hC := hr.isSimplyConnectedCover.isSimplyConnected
  have : IsFinite p.hom.hom.left := hc.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion d.hom.hom.left := hc.isDerivedSubgroup.1
  have : IsFinite (p ≫ d).hom.hom.left := by
    change IsFinite (p.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  refine FiniteCocycle.transfer hC e U (fun σ => HasseChart.wideIso_action e σ (U σ) ?_)
    m hm hmul hinf
  apply HasseChart.galConj_eq e hC.isSemisimple.isConnectedReductive hc.isConnectedReductive (p ≫ d)
  intro x
  obtain ⟨z, hz, hσ⟩ := hu σ
  rw [onPoints_smul, InnerComparison.square he, InnerComparison.square he,
    onPoints_smul, D.group_descent, hσ]
  have hz' := InnerFormTransport.commute_of_isCentralPoint hz
    (σ • geomIso D.groupIso (onPoints (r ≫ i) x))
  rw [mul_assoc _ z, hz'.eq]
  group

end Langlands.Stabilization.TwistedElliptic
