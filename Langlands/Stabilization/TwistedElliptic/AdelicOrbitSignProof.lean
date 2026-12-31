import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometry
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.AdelicFactors
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity

/-! # The orbital sign on an enlarged adelic orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison Endoscopy.SimultaneousTransfer
open GaloisH1 EllipticTransport

universe u

namespace OrbitalSign

section Field

variable {K : Type u} [Field K] [CharZero K] {G H : GroupScheme (Spec (CommRingCat.of K))}

omit [CharZero K] in
/-- A central factor disappears under conjugation. -/
theorem conj_stable (j : G ⟶ H) (hj : Function.Injective (onPoints j))
    (x : Geom G) (h : rationalPoints H) (w : Geom H)
    (hw : ∀ t : Geom H, Commute w t) (he : geometricPoint h = w * onPoints j x)
    (σ : Gal K) (t : Geom G) :
    (σ • x) * t * (σ • x)⁻¹ = x * t * x⁻¹ := by
  have key (t : Geom G) : onPoints j (x * t * x⁻¹) =
      geometricPoint h * onPoints j t * (geometricPoint h)⁻¹ := by
    rw [he, map_mul, map_mul, map_inv, mul_inv_rev, mul_assoc w,
      mul_assoc w, ← mul_assoc (onPoints j x * onPoints j t),
      ← mul_assoc w, (hw _).eq, mul_inv_cancel_right]
  have ha : σ • geometricPoint h = geometricPoint h :=
    GaloisPoint.conjugate_extend _ _ _ σ _
  apply hj
  have aux := congrArg (σ • ·) (key (σ⁻¹ • t))
  rw [key t]
  rw [← onPoints_smul, smul_mul', smul_mul', smul_inv', smul_inv_smul,
    smul_mul', smul_mul', smul_inv', ha, ← onPoints_smul, smul_inv_smul] at aux
  exact aux

/-- Conjugation and its inverse descend together. -/
theorem exists_conj_iso (hG : IsConnectedReductive G) (x : Geom G)
    (hx : ∀ (σ : Gal K) (t : Geom G), (σ • x) * t * (σ • x)⁻¹ = x * t * x⁻¹) :
    ∃ e : G ≅ G, ∀ t : Geom G, onPoints e.hom t = x * t * x⁻¹ := by
  have := hG.isAffineHom
  have := hG.smooth
  have hid (s : Geom G) : onPoints (𝟙 G) s = s := by
    change s ≫ 𝟙 G.X = s
    rw [Category.comp_id]
  obtain ⟨f, hf⟩ := exists_conj_descent (𝟙 G) x (fun σ s => hx σ _)
  obtain ⟨g, hg⟩ := exists_conj_descent (𝟙 G) x⁻¹ (by
    intro σ t
    rw [smul_inv', inv_inv, inv_inv, hid]
    have hm := hx σ (x⁻¹ * t * x)
    calc
      _ = (σ • x)⁻¹ * (x * (x⁻¹ * t * x) * x⁻¹) * (σ • x) := by group
      _ = _ := by rw [← hm]; group)
  simp only [hid] at hf hg
  have hfg : f ≫ g = 𝟙 G := by
    apply hom_ext_geom
    intro s
    rw [onPoints_comp, hg, hf, hid]
    group
  have hgf : g ≫ f = 𝟙 G := by
    apply hom_ext_geom
    intro s
    rw [onPoints_comp, hf, hg, hid]
    group
  exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

/-- A geometric transporter whose conjugation descends identifies the neutral
centralizers over the ground field. -/
theorem neutral_iso_of_transport (hG : IsConnectedReductive G) (a : G ≅ G)
    {p q : rationalPoints G} {x : Geom G} (he : endpoint a p x = geometricPoint q)
    (hx : ∀ (σ : Gal K) (t : Geom G), (σ • x) * t * (σ • x)⁻¹ = x * t * x⁻¹) :
    Nonempty (neutral a p hG ≅ neutral a q hG) := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨e, h⟩ := exists_conj_iso hG x hx
  have hi : e.hom ≫ (adjointAt a p).hom = (adjointAt a q).hom ≫ e.hom := by
    apply hom_ext_geom
    intro t
    rw [onPoints_comp, onPoints_comp, h, h]
    change G.affinePointsTarget (adjointAt a p).hom _ _ =
      x * G.affinePointsTarget (adjointAt a q).hom _ t * x⁻¹
    rw [adjoint_points, adjoint_points, ← he, endpoint]
    simp only [map_mul, map_inv]
    group
  have hr := (full hG a p).represents.comp_iso e.symm
  rw [fixed_comap_inv e.symm (adjointAt a p).hom (adjointAt a q).hom hi] at hr
  exact ⟨IdentityComponent.mapIso (hr.isoOfIsRepresentedBy (full hG a q).represents)⟩

theorem signs_of_transport (hG : IsConnectedReductive G) (a : G ≅ G)
    {p q : rationalPoints G} {x : Geom G} (he : endpoint a p x = geometricPoint q)
    (hx : ∀ (σ : Gal K) (t : Geom G), (σ • x) * t * (σ • x)⁻¹ = x * t * x⁻¹) :
    (∀ e, HasFiniteSign a p e → HasFiniteSign a q e) ∧
      (∀ φ e, HasRealSign a p φ e → HasRealSign a q φ e) := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨i⟩ := neutral_iso_of_transport hG a he hx
  constructor
  · intro e h
    obtain ⟨_, hp, hn, _⟩ := id h
    have hn' := hn.of_iso i.symm
    obtain ⟨m⟩ := quasiSplitInnerFormExistence K _ hn'
    have h' : HasFiniteSign a q (kottwitzRankSign m) :=
      ⟨hG, quasiSemisimple a he hp, hn', m, rfl⟩
    rwa [HasFiniteSign.eq_of_iso quasiSplitInnerFormModelUnique h h' (fun _ _ => ⟨i⟩)]
  · intro φ e h
    obtain ⟨_, hp, hn, _⟩ := id h
    have hn' := hn.of_iso i.symm
    obtain ⟨m⟩ := quasiSplitInnerFormExistence K _ hn'
    have hex : ∃ e', HasRealSign a q φ e' :=
      ⟨_, hG, quasiSemisimple a he hp, hn', m, m.isQuasiSplit.isConnectedReductive.isAffineHom, rfl⟩
    obtain ⟨e', h'⟩ := hex
    rwa [HasRealSign.eq_of_iso quasiSplitInnerFormModelUnique h h' (fun _ _ => ⟨i⟩)]

end Field

open Adelic AdelicPair

variable {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i} (P : AdelicPair R)

section Geometric

variable {L : Type u} [Field L] [Algebra F L] [IsAlgClosed L]
local notation "U" => Functor.obj (algSpec (CommRingCat.of F)) (Opposite.op (CommAlgCat.of F L))

omit [NumberField F] in
/-- Over an algebraically closed field the local product has a section at each point. -/
theorem geom_product (y : U ⟶ P.H.X) :
    ∃ (w : U ⟶ P.H.X) (t : U ⟶ G.X), w ∈ (SubgroupFunctor.range P.z).carrier U ∧
      y = w * (t ≫ P.j.hom.hom) := by
  obtain ⟨V, b, _, hs, hl, w, g, hw, he⟩ := P.local_product U y
  obtain ⟨s, heq⟩ := Langlands.exists_point_lift_of_locallyOfFiniteType_surjective
    (K := L) b.left (𝟙 _)
  let s' : (U).left ⟶ V.left := s
  have heq' : s' ≫ b.left = 𝟙 _ := heq
  let r : U ⟶ V := Over.homMk s' (by rw [← Over.w b, ← Category.assoc, heq', Category.id_comp])
  have hr : r ≫ b = 𝟙 U := Over.OverMorphism.ext heq'
  refine ⟨r ≫ w, r ≫ g, (SubgroupFunctor.range P.z).comp_mem r hw, ?_⟩
  rw [Category.assoc, ← MonObj.comp_mul, ← he, ← Category.assoc, hr, Category.id_comp]

set_option maxHeartbeats 600000 in
/-- Comparing sections of two cosets after geometric specialization. -/
theorem geom_transport (a : G ≅ G) (p : rationalPoints G)
    (u : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
    (x : WidePoints P.H) (g g' : AdelicGroupPoints F P.H)
    {c c' : AdelicCoset i} {δ δ' : AdelicGroupPoints F G}
    (hc : P.Presents c (x * extend P.H g)) (hc' : P.Presents c' (x * extend P.H g'))
    (hd : c.HasEndpoint a p δ) (hd' : c'.HasEndpoint a p δ') :
    let v := u ≫ scalarExtension F
    ∃ (w : U ⟶ P.H.X) (t : U ⟶ G.X), w ∈ (SubgroupFunctor.range P.z).carrier U ∧
      v ≫ (g⁻¹ * g') = w * (t ≫ P.j.hom.hom) ∧
      v ≫ δ' = t⁻¹ * (v ≫ δ) * (t ≫ a.hom.hom.hom) := by
  intro v
  obtain ⟨w, t, hw, ht⟩ := geom_product P (v ≫ (g⁻¹ * g'))
  obtain ⟨z, y, hz, hy⟩ := geom_product P ((u ≫ x) * (v ≫ g))
  refine ⟨w, t, hw, ht, ?_⟩
  have hpull (k : AdelicGroupPoints F P.H) :
      u ≫ (x * extend P.H k) = (u ≫ x) * (v ≫ k) := by
    rw [MonObj.comp_mul]
    change _ * (u ≫ scalarExtension F ≫ k) = _
    rw [← Category.assoc]
  have h1 : y ∈ c.sections U v := by
    rw [hc U u, hpull, hy, mul_inv_rev, mul_inv_cancel_left]
    exact (SubgroupFunctor.range P.a).carrier U |>.inv_mem (P.contains U hz)
  have h2 : y * t ∈ c'.sections U v := by
    have hk : (u ≫ x) * (v ≫ g') = z * w * ((y * t) ≫ P.j.hom.hom) := by
      have hcomm := commute_of_mem_center (P.central U hw) (y ≫ P.j.hom.hom)
      rw [MonObj.comp_mul, GrpObj.comp_inv] at ht
      rw [MonObj.mul_comp, mul_assoc z, ← mul_assoc w, hcomm.eq, mul_assoc,
        ← ht, ← mul_assoc z, ← hy]
      group
    rw [hc' U u, hpull, hk, mul_inv_rev, mul_inv_cancel_left]
    exact ((SubgroupFunctor.range P.a).carrier U).inv_mem
      (((SubgroupFunctor.range P.a).carrier U).mul_mem (P.contains U hz) (P.contains U hw))
  rw [hd' U v _ h2, hd U v _ h1, mul_inv_rev, MonObj.mul_comp]
  group

end Geometric

section Projection

variable {K : Type u} [Field K] [Algebra F K] [CharZero K]
local notation "L" => AlgebraicClosure K

omit [CharZero K] in
/-- Evaluating an adelic point over the algebraic closure of a coefficient
field is the geometric point of its projection to that field. -/
theorem projected_geom (φ : 𝔸[F] →ₐ[F] K) (δ : AdelicGroupPoints F G) :
    affinePointsBaseChangeMulEquiv F K L G
      (Lie.affineMap G ((IsScalarTower.toAlgHom F K L).comp φ) δ) =
    geometricPoint ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)) := by
  rw [Lie.affineMap_comp]
  generalize Lie.affineMap G φ δ = y
  obtain ⟨q, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective y
  rw [MulEquiv.symm_apply_apply]
  apply (affinePointsBaseChangeMulEquiv F K L G).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Over.OverMorphism.ext
  rw [affinePointsBaseChangeMulEquiv_symm_left]
  change baseMap K L ≫ (baseChangeCoeffEquiv F K G q).left =
    (baseMap K L ≫ (rationalCoeffEquiv K _ q).left) ≫ _
  rw [baseChangeCoeffEquiv_left, rationalCoeffEquiv_left]
  exact (Category.assoc (baseMap K L) q.left (Limits.pullback.fst G.X.hom (baseMap F K))).symm

set_option maxHeartbeats 1000000 in
/-- The signs for the two projections agree whenever a sign is defined at the first. -/
theorem projected_signs (hG : IsConnectedReductive G) (a : G ≅ G) (p : rationalPoints G)
    (x : WidePoints P.H) (g g' : AdelicGroupPoints F P.H)
    {c c' : AdelicCoset i} {δ δ' : AdelicGroupPoints F G}
    (hc : P.Presents c (x * extend P.H g)) (hc' : P.Presents c' (x * extend P.H g'))
    (hd : c.HasEndpoint a p δ) (hd' : c'.HasEndpoint a p δ') (φ : 𝔸[F] →ₐ[F] K) :
    let b := (GroupScheme.baseChange (baseMap F K)).mapIso a
    let y := (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)
    let y' := (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ')
    (∀ e, HasFiniteSign b y e → HasFiniteSign b y' e) ∧
      (∀ r e, HasRealSign b y r e → HasRealSign b y' r e) := by
  intro b y y'
  let ψ := (IsScalarTower.toAlgHom F K L).comp φ
  let emb : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let τ : GeomAdeles F →ₐ[F] L := Algebra.TensorProduct.lift emb ψ (fun _ _ => mul_comm _ _)
  have hτ : τ.comp (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F) = ψ := by
    ext z
    change emb 1 * ψ z = ψ z
    rw [map_one, one_mul]
  let u := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom τ).op
  have hu : u ≫ scalarExtension F = (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom ψ).op := by
    rw [← hτ, scalarExtension, ← Functor.map_comp]
    rfl
  obtain ⟨w, t, hw, ht, he⟩ := geom_transport P a p u x g g' hc hc' hd hd'
  rw [hu] at ht he
  let E := affinePointsBaseChangeMulEquiv F K L G
  let D := affinePointsBaseChangeMulEquiv F K L P.H
  let j := (GroupScheme.baseChange (baseMap F K)).map P.j
  have hgeo : endpoint b y (E t) = geometricPoint y' := by
    have h := congrArg E he
    change E (Lie.affineMap G ψ δ') =
      E (t⁻¹ * Lie.affineMap G ψ δ * (t ≫ a.hom.hom.hom)) at h
    rw [map_mul, map_mul, map_inv] at h
    change E (Lie.affineMap G ψ δ') =
      (E t)⁻¹ * E (Lie.affineMap G ψ δ) * E (t ≫ a.hom.hom.hom) at h
    unfold E ψ at h
    rw [projected_geom, projected_geom, affinePointsBaseChangeMulEquiv_comp a.hom] at h
    exact h.symm
  refine signs_of_transport (hG.baseChange_fieldPoint (baseMap F K)) b hgeo ?_
  have hj : IsClosedSubgroup j := P.closedJ.baseChange (baseMap F K)
  refine conj_stable j (closed_inj j hj) (E t)
    ((baseChangeCoeffEquiv F K P.H).symm (Lie.affineMap P.H φ (g⁻¹ * g'))) (D w) ?_ ?_
  · intro s
    obtain ⟨r, rfl⟩ := D.surjective s
    exact (commute_of_mem_center (P.central _ hw) r).map D.toMonoidHom
  · rw [← projected_geom, Lie.affineMap_apply, ht, map_mul,
      affinePointsBaseChangeMulEquiv_comp P.j]
    rfl

end Projection

set_option maxHeartbeats 800000 in
/-- The very same local signs witness the product at the second endpoint. -/
theorem hasSign_of_orbit (hG : IsConnectedReductive G) (a : G ≅ G) (p : rationalPoints G)
    (x : WidePoints P.H) (g g' : AdelicGroupPoints F P.H)
    {c c' : AdelicCoset i} {δ δ' : AdelicGroupPoints F G}
    (hc : P.Presents c (x * extend P.H g)) (hc' : P.Presents c' (x * extend P.H g'))
    (hd : c.HasEndpoint a p δ) (hd' : c'.HasEndpoint a p δ') (e : ℤˣ) :
    HasSign a δ e → HasSign a δ' e := by
  rintro ⟨f, r, hf, hr, hs, he⟩
  refine ⟨f, r, ?_, ?_, hs, he⟩
  · intro v
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    exact (projected_signs (K := FiniteCompletion F v) P hG a p x g g' hc hc' hd hd'
      (adeleProjection F (.inr v))).1 _ (hf v)
  · intro w
    let : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    exact (projected_signs (K := w.val.Completion) P hG a p x g g' hc hc' hd hd'
      (adeleProjection F (.inl w.val))).2 _ _ (hr w)

end OrbitalSign

open OrbitalSign

/-- The defining predicates for the chosen sign coincide along an enlarged orbit. -/
theorem adelicOrbitSign : AdelicOrbitSignStatement.{u} := by
  intro F _ _ G hG θ p _ R P _ x g g' c c' δ δ' hc hc' hd hd'
  have h : HasSign θ δ = HasSign θ δ' := by
    funext e
    exact propext ⟨hasSign_of_orbit P hG θ p x.val g g' hc hc' hd hd' e,
      hasSign_of_orbit P hG θ p x.val g' g hc' hc hd' hd e⟩
  unfold value
  rw [h]

end Langlands.Stabilization.TwistedElliptic
