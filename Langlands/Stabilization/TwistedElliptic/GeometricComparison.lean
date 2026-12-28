import Langlands.Stabilization.TwistedElliptic.GeometricAdelicEvaluation
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsNorm
import Langlands.GroupScheme.CentralIsogeny.CommutingLifts
import Langlands.GroupScheme.Reductive.FiniteKernelOfTorusRestriction
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Comparing geometric morphisms through finite kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.GeometricEvaluation

open GroupScheme Adelic TorusResolution GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}

/-- A morphism into a finite kernel that is trivial at the unit is trivial everywhere. -/
theorem pointed_cancel (hG : IsConnectedReductive G) (q : H ⟶ J)
    (hq : IsFinite (kernel q).X.hom) (a b : G.X ⟶ H.X)
    (h1 : η[G.X] ≫ a = η[G.X] ≫ b) (h : a ≫ q.hom.hom = b ≫ q.hom.hom) : a = b := by
  have hc : (a * b⁻¹) ≫ q.hom.hom = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, h, mul_inv_cancel]
  let d := (kernelPointsEquiv q G.X).symm ⟨a * b⁻¹, hc⟩
  have hd : d ≫ (kernelι q).hom.hom = a * b⁻¹ :=
    congrArg Subtype.val ((kernelPointsEquiv q G.X).apply_symm_apply _)
  have hd1 : η[G.X] ≫ d = η[(kernel q).X] := by
    apply (cancel_mono (kernelι q).hom.hom).mp
    rw [Category.assoc, hd, IsMonHom.one_hom (kernelι q).hom.hom, MonObj.comp_mul,
      GrpObj.comp_inv, h1, mul_inv_cancel, MonObj.one_eq_one]
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have hdone := finiteTargetOverHom_eq_one G (kernel q) d hd1
  apply mul_inv_eq_one.mp
  rw [← hd, hdone, MonObj.one_comp]

local notation "K" => AlgebraicClosure F
local notation "BC" => GroupScheme.baseChange (toAlgebraicClosure F)

lemma torus_geom (h : IsTorus G) : IsConnectedReductive (overClosure G) :=
  (h.baseChange («K» := K)).isConnectedReductive_of_fieldSplitting

lemma finite_of_injective {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S.toGrp ⟶ T.toGrp) (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (hi : Function.Injective fun z : Adelic.X S => z ≫ geomTorusMap q) :
    IsFinite (kernel ((BC).map q)).X.hom := by
  have := (torus_geom hT).isAffineHom
  apply kernel_isFinite_of_cocharacter_injective_algClosed (torus_geom hS)
  intro z hz
  refine congrArg CommGroupScheme.groupHom (show (Additive.ofMul z : Adelic.X S) = 0 from ?_)
  apply hi
  change Additive.ofMul (z ≫ (BC).map q) = (0 : Adelic.X S) ≫ geomTorusMap q
  rw [hz, Limits.zero_comp]
  rfl

lemma finite_r {L : QuasiSplitChart F} (I : PreIndex L) :
    IsFinite (kernel ((BC).map I.T.R.r)).X.hom :=
  finite_of_injective _ I.T.R.maxTsc.1 I.T.R.maxT.1 I.T.r_injective

lemma finite_pre {L : QuasiSplitChart F} (I : PreIndex L) :
    IsFinite (kernel ((BC).map (I.P.i ≫ I.T.j))).X.hom := by
  apply finite_of_injective _ I.P.torus I.T.R.maxTsc.1
  intro x y h
  apply I.P.injective
  apply I.T.j_comp_injective
  change (x ≫ geomTorusMap I.P.i) ≫ geomTorusMap I.T.j =
    (y ≫ geomTorusMap I.P.i) ≫ geomTorusMap I.T.j
  rw [Category.assoc, Category.assoc, geomTorusMap, geomTorusMap, ← Functor.map_comp]
  exact h

variable [NumberField F]

/-- The two point functions are evaluations of a single geometric morphism. -/
def Represents (g : Geom G → Geom H) (w : WidePoints G → WidePoints H) : Prop :=
  ∃ f : (overClosure G).X ⟶ (overClosure H).X,
    (∀ x, eval K f x = g x) ∧ ∀ x, eval (GeomAdeles F) f x = w x

namespace Represents

variable {g g' : Geom G → Geom H} {w w' : WidePoints G → WidePoints H}

lemma hom (f : overClosure G ⟶ overClosure H) : Represents (atGeom f) (atWide f) :=
  ⟨f.hom.hom, eval_atGeom f, eval_atWide f⟩

lemma iso (f : overClosure G ≅ overClosure H) : Represents (geomIso f) (atWide f.hom) :=
  hom f.hom

lemma base (f : G ⟶ H) : Represents (onPoints f) (wideMap f) :=
  ⟨((BC).map f).hom.hom, eval_baseChange K f, eval_baseChange (GeomAdeles F) f⟩

lemma one : Represents (fun _ : Geom G => (1 : Geom H)) (fun _ => 1) :=
  ⟨1, eval_one K, eval_one (GeomAdeles F)⟩

lemma comp {g₁ : Geom H → Geom J} {w₁ : WidePoints H → WidePoints J}
    (h₁ : Represents g₁ w₁) (h : Represents g w) :
    Represents (fun z => g₁ (g z)) (fun z => w₁ (w z)) := by
  obtain ⟨a, ha, ka⟩ := h
  obtain ⟨b, hb, kb⟩ := h₁
  exact ⟨a ≫ b, fun x => by rw [eval_comp, ha, hb], fun x => by rw [eval_comp, ka, kb]⟩

lemma mul (h : Represents g w) (h' : Represents g' w') :
    Represents (fun z => g z * g' z) (fun z => w z * w' z) := by
  obtain ⟨a, ha, ka⟩ := h
  obtain ⟨b, hb, kb⟩ := h'
  exact ⟨a * b, fun x => by rw [eval_mul, ha, hb], fun x => by rw [eval_mul, ka, kb]⟩

lemma inv (h : Represents g w) : Represents (fun z => (g z)⁻¹) (fun z => (w z)⁻¹) := by
  obtain ⟨a, ha, ka⟩ := h
  exact ⟨a⁻¹, fun x => by rw [eval_inv, ha], fun x => by rw [eval_inv, ka]⟩

lemma div (h : Represents g w) (h' : Represents g' w') :
    Represents (fun z => g z / g' z) (fun z => w z / w' z) := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

lemma conj (σ : Gal F) (f : overClosure G ⟶ overClosure H) :
    Represents (fun z => σ • atGeom f (σ⁻¹ • z))
      (fun z => action H σ (atWide f (action G σ⁻¹ z))) := by
  refine ⟨(conjugate σ f).hom.hom, fun x => ?_, fun x => ?_⟩
  · simpa only [smul_inv_smul, eval_atGeom] using eval_conjugate_geom σ f (σ⁻¹ • x)
  · have hx : action G σ (action G σ⁻¹ x) = x := by
      change (action G σ * action G σ⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← hx, eval_conjugate_wide, hx, eval_atWide]

theorem wide_eq (h : Represents g w) (h' : Represents g' w') (hG : IsTorus G)
    (hH : IsConnectedReductive (overClosure H)) (he : ∀ x, g x = g' x) : ∀ x, w x = w' x := by
  obtain ⟨a, ha, ka⟩ := h
  obtain ⟨b, hb, kb⟩ := h'
  have := (torus_geom hG).smooth
  have := hH.isAffineHom
  have hab : a = b := GeometricEvaluation.ext fun x => (ha x).trans ((he x).trans (hb x).symm)
  subst b
  exact fun x => (ka x).symm.trans (kb x)

theorem cancel (h : Represents g w) (h' : Represents g' w') (hG : IsTorus G)
    (hJ : IsConnectedReductive (overClosure J)) (q : H ⟶ J)
    (hq : IsFinite (kernel ((BC).map q)).X.hom) (h1 : g 1 = g' 1)
    (he : ∀ x, onPoints q (g x) = onPoints q (g' x)) :
    (∀ x, g x = g' x) ∧ ∀ x, w x = w' x := by
  obtain ⟨a, ha, ka⟩ := h
  obtain ⟨b, hb, kb⟩ := h'
  have := (torus_geom hG).smooth
  have := hJ.isAffineHom
  have he₁ := (ha 1).trans (h1.trans (hb 1).symm)
  rw [eval_geom, eval_geom, map_one] at he₁
  have he₂ := (geomEquiv H).injective he₁
  have he₃ : η[(overClosure G).X] ≫ a = η[(overClosure G).X] ≫ b := by
    let t : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
      Over.homMk _ (Category.comp_id _)
    have ht := congrArg (fun y => t ≫ y) he₂
    simpa only [← Category.assoc, MonObj.comp_one, MonObj.one_eq_one] using ht
  have hab : a = b := by
    apply pointed_cancel (torus_geom hG) ((BC).map q) hq a b he₃
    apply GeometricEvaluation.ext (G := G) (H := J)
    intro x
    rw [eval_comp, eval_comp, ha, hb, eval_baseChange, eval_baseChange]
    exact he x
  subst b
  exact ⟨fun x => (ha x).symm.trans (hb x), fun x => (ka x).symm.trans (kb x)⟩

end Represents
end Langlands.Stabilization.TwistedElliptic.GeometricEvaluation
