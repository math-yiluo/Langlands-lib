import Langlands.Stabilization.TwistedElliptic.StableNormalizerCorrection
import Langlands.Stabilization.TwistedElliptic.ToralConjugate
import Langlands.Stabilization.TwistedElliptic.ToralDifference
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact

/-! # Corrections for inner comparisons of torus resolutions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution WeylPoints GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace InnerCorrection

private theorem lc_choice {X Y Z : Type*} [TopologicalSpace X] {f : X → Y}
    (hf : IsLocallyConstant f) (P : Y → Z → Prop) (h : ∀ x, ∃ z, P (f x) z) :
    ∃ g : X → Z, IsLocallyConstant g ∧ ∀ x, P (f x) (g x) := by
  have hp (y : Set.range f) : ∃ z, P y.val z := by
    obtain ⟨_, x, rfl⟩ := y
    exact h x
  choose k hk using hp
  have hl : IsLocallyConstant (fun x => (⟨f x, x, rfl⟩ : Set.range f)) := by
    rw [IsLocallyConstant.iff_eventually_eq] at hf ⊢
    intro x
    filter_upwards [hf x] with y hy using Subtype.ext hy
  exact ⟨_, hl.comp k, fun x => hk ⟨f x, x, rfl⟩⟩

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q}

/-- Extend commutation with geometric stable points to all tests, as in
`StableModel.mem_centralizer_of_centerJ`. Only commutation is needed. -/
private theorem centralizes_stable (M : StableModel L q)
    {b : Geom L.group} (hb : ∀ y ∈ L.I q, Commute b y) :
    b ∈ (SubgroupFunctor.range M.i).centralizer.carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))) := by
  let K := AlgebraicClosure F
  let I := overClosure M.I
  let H := overClosure L.group
  let i : I ⟶ H := (GroupScheme.baseChange (toAlgebraicClosure F)).map M.i
  let c := (geomEquiv L.group).symm b
  have : Smooth I.X.hom := inferInstanceAs
    (Smooth (Limits.pullback.snd M.I.X.hom (toAlgebraicClosure F)))
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K I.X.left I.X.hom
  have : IsAffineHom H.X.hom := L.reductiveClosure.isAffineHom
  have he : H.constantPoint c I.X * i.hom.hom = i.hom.hom * H.constantPoint c I.X := by
    apply hom_ext_rationalPoints
    intro t
    simp only [MonObj.comp_mul, constantPoint_naturality, constantPoint_self]
    have ht : t ≫ i.hom.hom ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier _ := by
      rw [← M.geometric]
      exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
    have hI : geomEquiv L.group (t ≫ i.hom.hom) ∈ L.I q := ⟨_, ht, rfl⟩
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, show geomEquiv L.group c = b from MulEquiv.apply_symm_apply _ _]
    exact (hb _ hI).eq
  intro U f g hg
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  let V : Over (Spec (CommRingCat.of K)) := Over.mk f.left
  let W := (Over.map (toAlgebraicClosure F)).obj V
  let e : W ⟶ U := Over.homMk (𝟙 U.left) ((Category.id_comp U.hom).trans (Over.w f).symm)
  let t := (baseChangePointsEquiv (toAlgebraicClosure F) M.I V).symm (e ≫ y)
  have ht := congrArg (fun a => t ≫ a) he
  simp only [MonObj.comp_mul] at ht
  rw [H.constantPoint_naturality c t] at ht
  have hc : baseChangePointsEquiv (toAlgebraicClosure F) L.group V (H.constantPoint c V) =
      e ≫ f ≫ b := by
    conv_rhs => rw [← (geomEquiv L.group).apply_symm_apply b]
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    simp only [geomEquiv, Over.comp_left, constantPoint, Over.homMk_left, e,
      GaloisPointComparison.baseChangeCoeffEquiv_left]
    rfl
  have h := congrArg (baseChangePointsEquiv (toAlgebraicClosure F) L.group V) ht
  simp only [map_mul, hc, i, baseChangePointsEquiv_comp, t, MulEquiv.apply_symm_apply,
    Category.assoc] at h
  rw [← MonObj.comp_mul, ← MonObj.comp_mul] at h
  unfold Commute SemiconjBy
  apply Over.OverMorphism.ext
  apply (cancel_epi (𝟙 U.left)).mp
  exact congrArg CommaMorphism.left h

private theorem toral (R : TorusResolution M.i) {b : Geom L.group}
    (hb : ∀ y ∈ L.I q, Commute b y) (x : Geom R.T.toGrp) : Commute b (onPoints R.t x) := by
  have hm : b ∈ (SubgroupFunctor.range R.t).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))) := by
    rw [R.centralizes]
    exact fun U p y hy => centralizes_stable M hb U p y hy.1
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hm
  exact (Commute.all a x).map (onPoints R.t)

private theorem conjugate_eq {B : Type*} [Group B] {c d x y : B}
    (h : y = d * x * d⁻¹) : Commute (c * d⁻¹) y ↔ y = c * x * c⁻¹ := by
  have he : c * d⁻¹ * y * (c * d⁻¹)⁻¹ = c * x * c⁻¹ := by rw [h]; group
  rw [← he, commute_iff_eq]
  exact mul_inv_eq_iff_eq_mul.symm.trans eq_comm

variable {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {T : TorusResolution i}

section

variable {R : TorusResolution M.i}
  {e : overClosure G ≅ overClosure L.group} (A : T.Alignment R (geomIso e))

include A in
/-- Replace the ambient conjugator by the stable one on the chosen torus. -/
private theorem stable_action (H : InnerComparison i q e) (σ : Gal F) {c : Geom L.group}
    (hc : ∀ g : Geom G, g ∈ (onPoints i).range →
      geomIso e (σ • g) = c * (σ • geomIso e g) * c⁻¹) (x : Geom T.T.toGrp) :
    geomIso e (σ • onPoints T.t x) = c * (σ • geomIso e (onPoints T.t x)) * c⁻¹ := by
  obtain ⟨d, _, hd⟩ := H.2.2.1
  obtain ⟨f, hf, _⟩ := H.subgroupIso T.closed M
  have hb : ∀ y ∈ L.I q, Commute (c * (d σ)⁻¹) y := by
    intro y hy
    obtain ⟨z, rfl⟩ := InnerComparison.lift_mem M hy
    obtain ⟨w, rfl⟩ := (geomIso f).surjective z
    rw [InnerComparison.square hf]
    have he : onPoints i w = σ • onPoints i (σ⁻¹ • w) := by
      rw [onPoints_smul, smul_inv_smul]
    rw [he]
    exact (conjugate_eq (c := c) (hd σ _)).mpr (hc _ ⟨_, rfl⟩)
  have hk : onPoints M.i A.k ∈ L.I q := by
    rw [← M.range_onPoints]
    exact ⟨A.k, rfl⟩
  have ht := toral R hb (geomIso A.t (σ • x))
  rw [A.ambient, onPoints_smul] at ht
  have h := ((hb _ hk).inv_right.mul_right ht).mul_right (hb _ hk)
  apply (conjugate_eq (c := c) (hd σ _)).mp
  rw [← mul_assoc (onPoints M.i A.k)⁻¹, ← mul_assoc (onPoints M.i A.k)⁻¹,
    inv_mul_cancel, one_mul, inv_mul_cancel_right] at h
  exact h

private theorem normalizers (H : InnerComparison i q e) :
    ∃ n : Gal F → Geom L.group, IsLocallyConstant n ∧ (∀ σ, n σ ∈ L.I q) ∧
      ∀ σ x, onPoints R.t (σ • geomIso A.t x) =
        n σ * onPoints R.t (geomIso A.t (σ • x)) * (n σ)⁻¹ := by
  obtain ⟨c, hl, hm, hc⟩ := H.2.2.2
  let k := onPoints M.i A.k
  have hk : k ∈ L.I q := by rw [← M.range_onPoints]; exact ⟨A.k, rfl⟩
  refine ⟨fun σ => (σ • k) * (c σ)⁻¹ * k⁻¹,
    ((L.lc_conjugator k).mul hl.inv).mul (IsLocallyConstant.const _),
    fun σ => mul_mem (mul_mem (M.smul_mem σ hk) (inv_mem (hm σ))) (inv_mem hk), ?_⟩
  intro σ x
  rw [onPoints_smul, A.ambient, A.ambient, onPoints_smul, stable_action A H σ (hc σ),
    smul_mul', smul_mul', smul_inv']
  unfold k
  group

end

variable {H J : GroupScheme (Spec (CommRingCat.of F))} [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {j : J ⟶ H} {R : TorusResolution j} {e : overClosure G ≅ overClosure H}
  (A : T.Alignment R (geomIso e))

private theorem first_corrections (P₀ : AdelicPair R)
    (n : Gal F → Geom H) (hl : IsLocallyConstant n)
    (hm : ∀ σ, ∃ k, onPoints j k = n σ)
    (ha : ∀ σ x, onPoints R.t (σ • geomIso A.t x) =
      n σ * onPoints R.t (geomIso A.t (σ • x)) * (n σ)⁻¹) :
    ∃ (Z : Gal F → (overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp))
      (V : Gal F → (overClosure T.V.toGrp ⟶ overClosure R.Tsc.toGrp)),
      IsLocallyConstant Z ∧ IsLocallyConstant V ∧
      (∀ σ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom (Z σ) x = 1) ∧
      ∀ (σ : Gal F) x, σ • geomIso A.t x / geomIso A.t (σ • x) =
        onPoints R.r (onPoints R.f (atGeom (Z σ) (σ • x)) * atGeom (V σ) (σ • onPoints T.v x)) := by
  let P (k : Geom H) (p : (overClosure R.T.toGrp ⟶ overClosure R.Ssc.toGrp) ×
      (overClosure R.V.toGrp ⟶ overClosure R.Tsc.toGrp)) :=
    (∀ x, onPoints R.v x = 1 → IsCentralPoint (onPoints R.t x) → atGeom p.1 x = 1) ∧
    ∀ x, k * onPoints R.t x * k⁻¹ * (onPoints R.t x)⁻¹ =
      onPoints R.t (onPoints R.r (onPoints R.f (atGeom p.1 x) * atGeom p.2 (onPoints R.v x)))
  have hp (σ : Gal F) : ∃ p, P (n σ) p := by
    have hn (y : Geom R.T.toGrp) : ∃ z, onPoints R.t z = n σ * onPoints R.t y * (n σ)⁻¹ := by
      obtain ⟨x, rfl⟩ := (geomIso A.t).surjective y
      exact ⟨σ • geomIso A.t (σ⁻¹ • x), by simpa only [smul_inv_smul] using ha σ (σ⁻¹ • x)⟩
    obtain ⟨a, he⟩ := hm σ
    rw [← he] at hn ⊢
    obtain ⟨Z, K, h⟩ := NormalizerLift.correction P₀ a hn
    exact ⟨(Z, K), h⟩
  obtain ⟨p, hlp, hp⟩ := lc_choice hl P hp
  refine ⟨fun σ => A.t.hom ≫ (p σ).1, fun σ => A.c.hom ≫ (p σ).2,
    hlp.comp (fun a => A.t.hom ≫ a.1), hlp.comp (fun a => A.c.hom ≫ a.2), ?_, ?_⟩
  · intro σ x hx hc
    rw [atGeom_comp', ← geomIso_eq_atGeom]
    exact (hp σ).1 _ (by rw [A.quotient, hx, map_one]) ((A.central_iff x).mpr hc)
  · intro σ x
    have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
    apply StableIndexCount.onPoints_injective R.t
    rw [map_div, div_eq_mul_inv, ha, (hp σ).2, A.quotient, onPoints_smul,
      atGeom_comp', atGeom_comp', ← geomIso_eq_atGeom, ← geomIso_eq_atGeom]

variable (Z : Gal F → (overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp))
  (V : Gal F → (overClosure T.V.toGrp ⟶ overClosure R.Tsc.toGrp))

private def difference (σ τ : Gal F) := Z (σ * τ) / (conjugate σ (Z τ) * Z σ)

private def boundary (σ τ : Gal F) := conjugate σ (V τ) * V σ / V (σ * τ)

private theorem lc_difference (hl : IsLocallyConstant Z) :
    IsLocallyConstant (fun p : Gal F × Gal F => difference Z p.1 p.2) := by
  have hc : IsLocallyConstant (fun p : Gal F × Gal F => conjugate p.1 (Z p.2)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h₁ : IsLocallyConstant (fun y : Gal F × Gal F => conjugate y.1 (Z p.2)) :=
      (lc_conjugate T.maxT.1 R.maxSsc.1 (Z p.2)).comp_continuous continuous_fst
    have h₂ : IsLocallyConstant (fun y : Gal F × Gal F => Z y.2) :=
      hl.comp_continuous continuous_snd
    filter_upwards [h₁.eventually_eq p, h₂.eventually_eq p] with y hy hz
    exact (congrArg (conjugate y.1) hz).trans hy
  exact (hl.comp_continuous (continuous_fst.mul continuous_snd)).div
    (hc.mul (hl.comp_continuous continuous_fst))

omit [NumberField F] in
private theorem difference_central
    (hc : ∀ σ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom (Z σ) x = 1)
    (σ τ : Gal F) (x : Geom T.T.toGrp) (hx : onPoints T.v x = 1)
    (hz : IsCentralPoint (onPoints T.t x)) : atGeom (difference Z σ τ) x = 1 := by
  have hz' : IsCentralPoint (onPoints T.t (σ⁻¹ • x)) := by
    rw [onPoints_smul]
    exact InnerFormCochain.isCentralPoint_of_commute T.coverG.isConnectedReductive
      (InnerFormCochain.commute_smul (InnerFormTransport.commute_of_isCentralPoint hz))
  have ha := atGeom_conjugate σ (Z τ) (σ⁻¹ • x)
  rw [smul_inv_smul, hc _ _ (by rw [onPoints_smul, hx, smul_one]) hz', smul_one] at ha
  rw [difference, atGeom_div, atGeom_mul, ha, hc _ _ hx hz, hc _ _ hx hz, one_mul, div_one]

omit [NumberField F] in
/-- Applying the discrepancy twice gives an identity after the ambient covering
map. Take roots in the source torus to remove its bounded-exponent kernel. -/
private theorem difference_image (h : ∀ (σ : Gal F) x, σ • geomIso A.t x / geomIso A.t (σ • x) =
    onPoints R.r (onPoints R.f (atGeom (Z σ) (σ • x)) * atGeom (V σ) (σ • onPoints T.v x)))
    (σ τ : Gal F) (x : Geom T.T.toGrp) :
    onPoints R.f (atGeom (difference Z σ τ) x) = atGeom (boundary V σ τ) (onPoints T.v x) := by
  have ha (a : Gal F) (y : Geom T.T.toGrp) := div_eq_iff_eq_mul'.mp (h a y)
  have he (y : Geom T.T.toGrp) :
      onPoints R.r (onPoints R.f (atGeom (difference Z σ τ) y) /
        atGeom (boundary V σ τ) (onPoints T.v y)) = 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, (σ * τ) • w = y := ⟨(σ * τ)⁻¹ • y, smul_inv_smul _ _⟩
    have hh := ha (σ * τ) w
    rw [mul_smul, ha τ, smul_mul', ha σ] at hh
    simp only [map_mul, ← onPoints_smul, smul_mul', ← mul_smul] at hh
    rw [onPoints_smul]
    simp only [difference, boundary, atGeom_div, atGeom_mul, mul_smul, atGeom_conjugate]
    simp only [map_mul, map_div, ← onPoints_smul, ← mul_smul]
    apply Additive.ofMul.injective
    replace hh := congrArg Additive.ofMul hh
    simp only [ofMul_mul, ofMul_div, ofMul_one] at hh ⊢
    convert sub_eq_zero.mpr hh.symm using 1
    abel
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_r_eq_one R
  obtain ⟨y, rfl⟩ := geom_divisible T.maxT.1 hn x
  have hy := hk _ (he y)
  rw [div_pow, div_eq_one] at hy
  simpa only [atGeom, map_pow] using hy

private theorem complete_correction
    (hdiv : ∀ {m : ℕ}, 0 < m → ∀ x : Geom R.T.toGrp, onPoints R.v x = 1 →
      ∃ y : Geom R.T.toGrp, onPoints R.v y = 1 ∧ IsCentralPoint (onPoints R.t (x / y ^ m)))
    (hlZ : IsLocallyConstant Z) (hlV : IsLocallyConstant V)
    (hc : ∀ σ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom (Z σ) x = 1)
    (h : ∀ (σ : Gal F) x, σ • geomIso A.t x / geomIso A.t (σ • x) =
      onPoints R.r (onPoints R.f (atGeom (Z σ) (σ • x)) * atGeom (V σ) (σ • onPoints T.v x))) :
    Nonempty A.Correction := by
  let P (D : overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp)
      (w : overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp) :=
    (GroupScheme.baseChange (toAlgebraicClosure F)).map T.v ≫ w = D
  have hp (p : Gal F × Gal F) : ∃ w, P (difference Z p.1 p.2) w := by
    apply A.factor_difference_of_divisible hdiv _ (difference_central Z hc p.1 p.2)
    intro x hx
    rw [difference_image A Z V h, hx]
    simp only [atGeom, map_one]
  obtain ⟨w, hlw, hw⟩ := lc_choice (lc_difference Z hlZ) P hp
  refine ⟨⟨Z, V, fun σ τ => w (σ, τ), hlZ, hlV, hlw, hc, h, ?_⟩⟩
  intro σ τ x
  obtain ⟨y, hy⟩ := (T.geometricExact (AlgebraicClosure F)).1 x
  change onPoints T.v y = x at hy
  have he := difference_image A Z V h σ τ ((σ * τ) • y)
  have he' : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.v ≫ w (σ, τ) =
      difference Z σ τ := hw (σ, τ)
  rw [← he', atGeom_comp', ← onPoints_eq_atGeom, onPoints_smul, hy] at he
  simpa only [boundary, atGeom_div, atGeom_mul, mul_smul, atGeom_conjugate] using he

/-- A locally constant family of subgroup normalizers realizing the Galois
discrepancy gives a correction, provided the target admits an adelic pair
and its toral kernel is divisible modulo the ambient centre. -/
theorem correction_of_normalizers (P₀ : AdelicPair R)
    (n : Gal F → Geom H) (hl : IsLocallyConstant n)
    (hm : ∀ σ, ∃ k, onPoints j k = n σ)
    (ha : ∀ σ x, onPoints R.t (σ • geomIso A.t x) =
      n σ * onPoints R.t (geomIso A.t (σ • x)) * (n σ)⁻¹)
    (hdiv : ∀ {m : ℕ}, 0 < m → ∀ x : Geom R.T.toGrp, onPoints R.v x = 1 →
      ∃ y : Geom R.T.toGrp, onPoints R.v y = 1 ∧ IsCentralPoint (onPoints R.t (x / y ^ m))) :
    Nonempty A.Correction := by
  obtain ⟨Z, V, hlZ, hlV, hc, h⟩ := first_corrections A P₀ n hl hm ha
  exact complete_correction A Z V hdiv hlZ hlV hc h

end InnerCorrection

/-- Galois corrections exist for every alignment of an inner comparison. -/
theorem innerCorrection : InnerCorrectionStatement.{u} := by
  intro F _ _ G I _ _ _ i L q M e H T R A
  obtain ⟨n, hl, hm, ha⟩ := InnerCorrection.normalizers A H
  obtain ⟨P⟩ := enlargement_nonempty M R R.coverI.isConnectedReductive
    (stableModelGeneration M).1 (stableModelGeneration M).2
  exact InnerCorrection.correction_of_normalizers A P.toAdelicPair n hl
    (fun σ => InnerComparison.lift_mem M (hm σ)) ha (fun hn => R.ker_divisible_mod_center hn)

end Langlands.Stabilization.TwistedElliptic
