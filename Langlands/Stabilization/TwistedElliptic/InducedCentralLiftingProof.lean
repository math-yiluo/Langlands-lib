import Langlands.Stabilization.TwistedElliptic.InducedCentralLifting
import Langlands.Stabilization.TwistedElliptic.InducedTorusVanishingProof
import Langlands.Stabilization.TwistedElliptic.CentralBoundary
import Langlands.Stabilization.TwistedElliptic.CocenterShaLift
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof

/-! # Correcting geometric adelic lifts by an induced torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints Adelic GaloisH1 InnerAbCore CocenterIntegration

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace CentralSequence.Induced

variable {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))} {k : K.toGrp ⟶ B} {π : B ⟶ H}
    (hK : IsInducedTorus K) (h : CentralSequence k π)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)

private theorem defect {G : Type*} [Group G] (d e f r s t : G)
    (he : Commute e r) (hf : Commute f (r * s))
    (hm : d * r * (e * s) = f * t) (ht : Commute f t) : d * e * f⁻¹ = t * (r * s)⁻¹ := by
  have h' : d * e * (r * s) = t * f := by
    rw [← ht.eq, ← hm, mul_assoc, mul_assoc d, ← mul_assoc e, he.eq, mul_assoc]
  apply mul_right_cancel (b := r * s)
  rw [mul_assoc, hf.inv_left.eq, ← mul_assoc, h', mul_inv_cancel_right, inv_mul_cancel_right]

private theorem wide_comm (a : WidePoints K.toGrp) (b : WidePoints B) (hk : CentralSequence k π) :
    Commute (wideMap k a) b :=
  commute_of_mem_center (hk.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)) b

include hK h hB hH

/-- Lift a geometric adelic trivialization together with its exact diagonal boundary. -/
private theorem lift (z : GaloisZ1 H) (y : WidePoints H)
    (hy : ∀ σ : Gal F, diagonal H (z.val.val σ) = y * (action H σ y)⁻¹) :
    ∃ (c : GaloisZ1 B) (w : WidePoints B), wideMap π w = y ∧
      (∀ σ, onPoints π (c.val.val σ) = z.val.val σ) ∧
      ∀ σ, diagonal B (c.val.val σ) = w * (action B σ w)⁻¹ := by
  have := h.1.mono_overHom
  obtain ⟨x, hx⟩ := wide_lift h.1 h.2.2 hK.isTorus.isConnectedReductive_of_fieldSplitting hB hH y
  choose s hs using geom_lift h.2.2 hB hH
  let b := s ∘ z.val.val
  have hb := z.property.comp s
  have hl (σ : Gal F) : ∃ t : WidePoints K.toGrp,
      wideMap k t = x * (action B σ x)⁻¹ * (diagonal B (b σ))⁻¹ := by
    apply (wide_kernel_iff h.2.2 _).mpr
    rw [map_mul, map_mul, map_inv, map_inv, wideMap_action, InnerAbCore.wideMap_diagonal,
      hx, show onPoints π (b σ) = z.val.val σ from hs _, hy, mul_inv_cancel]
  choose m hm using hl
  have hm' (σ : Gal F) : wideMap k (m σ) * diagonal B (b σ) = x * (action B σ x)⁻¹ := by
    rw [hm, inv_mul_cancel_right]
  have hloc : IsLocallyConstant m := by
    refine IsLocallyConstant.desc m (wideMap k) ?_ (InnerAbCore.wideMap_injective k)
    have he : wideMap k ∘ m = fun σ => x * (action B σ x)⁻¹ * (diagonal B (b σ))⁻¹ := funext hm
    rw [he]
    exact ((IsLocallyConstant.const x).mul (orbit_lc hB x).inv).mul (hb.comp (diagonal B)).inv
  have hcross (σ τ : Gal F) : proj K (m (σ * τ)) = proj K (m σ) * classAction K σ (proj K (m τ)) := by
    have hd : m σ * action K.toGrp σ (m τ) * (m (σ * τ))⁻¹ ∈ (diagonal K.toGrp).range := by
      apply RationalGeometric.diagonal_of_map h.1
      refine ⟨b (σ * τ) * (b σ * σ • b τ)⁻¹, ?_⟩
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, map_mul]
      symm
      refine defect _ _ _ _ _ _ (wide_comm _ _ h) (wide_comm _ _ h) ?_ (wide_comm _ _ h)
      rw [hm', hm', wideMap_action, ← action_diagonal', ← map_mul (action B σ), hm',
        map_mul (action B σ), map_inv, map_mul (action B)]
      change x * (action B σ x)⁻¹ * (action B σ x * (action B σ (action B τ x))⁻¹) =
        x * (action B σ (action B τ x))⁻¹
      group
    have hq : proj K (m σ * action K.toGrp σ (m τ) * (m (σ * τ))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hd
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at hq
    exact hq.symm
  obtain ⟨u, hu⟩ := (inducedTorusVanishing K hK).2 (proj K ∘ m) (hloc.comp _) hcross
  obtain ⟨v, hv⟩ : ∃ v, proj K v = u := QuotientGroup.mk'_surjective _ _
  let w := (wideMap k v)⁻¹ * x
  have hw : wideMap π w = y := by
    unfold w
    rw [map_mul, map_inv, wide_kernel h.2.2, hx, inv_one, one_mul]
  have hdiag (σ : Gal F) : w * (action B σ w)⁻¹ ∈ (diagonal B).range := by
    have hd : v⁻¹ * m σ * action K.toGrp σ v ∈ (diagonal K.toGrp).range := by
      apply (QuotientGroup.eq_one_iff _).mp
      change proj K (v⁻¹ * m σ * action K.toGrp σ v) = 1
      rw [map_mul, map_mul, map_inv]
      change (proj K v)⁻¹ * (proj K ∘ m) σ * classAction K σ (proj K v) = 1
      rw [hv, hu]; group
    obtain ⟨a, ha⟩ := hd
    refine ⟨onPoints k a * b σ, ?_⟩
    rw [map_mul, ← InnerAbCore.wideMap_diagonal, ha, map_mul, map_mul, map_inv,
      mul_assoc _ (wideMap k (action K.toGrp σ v)), (wide_comm _ _ h).eq,
      ← mul_assoc, mul_assoc _ _ (diagonal B (b σ)), hm', wideMap_action]
    unfold w
    rw [map_mul, map_inv]; group
  choose c hc using fun σ => MonoidHom.mem_range.mp (hdiag σ)
  have hlc : IsLocallyConstant c := by
    refine IsLocallyConstant.desc c (diagonal B) ?_ (diagonal_inj hB)
    have he : diagonal B ∘ c = fun σ => w * (action B σ w)⁻¹ := funext hc
    rw [he]
    exact (IsLocallyConstant.const w).mul (orbit_lc hB w).inv
  let t : GaloisZ1 B := ⟨⟨c, Elliptic.map_mul_of_includeLeft_eq B w c (diagonal_inj hB) hc⟩, hlc⟩
  refine ⟨t, w, hw, fun σ => ?_, hc⟩
  change onPoints π (c σ) = z.val.val σ
  apply diagonal_inj hH
  rw [← InnerAbCore.wideMap_diagonal, hc, map_mul, map_inv, wideMap_action, hw, hy]

omit hB hH in
private theorem compare (z t : GaloisZ1 B)
    (he : ∀ σ, onPoints π (z.val.val σ) = onPoints π (t.val.val σ)) :
    ∃ a : Geom K.toGrp, ∀ σ : Gal F,
      z.val.val σ = onPoints k a * t.val.val σ * (σ • onPoints k a)⁻¹ := by
  have hc (a : Geom K.toGrp) (b : Geom B) : Commute (onPoints k a) b :=
    commute_of_mem_center (h.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)) b
  have hl (σ : Gal F) : ∃ a : Geom K.toGrp, onPoints k a = z.val.val σ * (t.val.val σ)⁻¹ := by
    apply (h.point_kernel _).mp
    change onPoints π _ = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  choose m hm using hl
  have hloc : IsLocallyConstant m := by
    refine IsLocallyConstant.desc m (onPoints k) ?_ (Boundary.injective h)
    have e : onPoints k ∘ m = fun σ => z.val.val σ * (t.val.val σ)⁻¹ := funext hm
    rw [e]
    exact z.property.mul t.property.inv
  have hm' (σ) : onPoints k (m σ) * t.val.val σ = z.val.val σ := by
    rw [hm, inv_mul_cancel_right]
  have hcross (σ τ : Gal F) : m (σ * τ) = m σ * σ • m τ := by
    apply Boundary.injective h
    apply mul_right_cancel (b := t.val.val (σ * τ))
    rw [hm', z.val.property, t.val.property, map_mul, mul_assoc, ← mul_assoc (onPoints k (σ • m τ)),
      (hc (σ • m τ) (t.val.val σ)).eq, mul_assoc (t.val.val σ), onPoints_smul,
      ← smul_mul', hm', ← mul_assoc, hm']
  obtain ⟨a, ha⟩ := (inducedTorusVanishing K hK).1 m hloc hcross
  refine ⟨a, fun σ => ?_⟩
  rw [← hm', ha, map_mul, map_inv, mul_assoc, (hc _ _).inv_left.eq, onPoints_smul, mul_assoc]

private theorem sha_bijective : Function.Bijective (CovolumeIso.shaMap π) := by
  constructor
  · intro c d e
    obtain ⟨z, x, hz, _⟩ := c.property
    obtain ⟨t, y, ht, _⟩ := d.property
    have he : GaloisH1.map π c.val = GaloisH1.map π d.val := congrArg Subtype.val e
    rw [← hz, ← ht] at he
    obtain ⟨r, hr⟩ := Quotient.exact he
    obtain ⟨b, hb⟩ := Boundary.surjective h r
    have := hB.isAffineHom
    have := hB.smooth
    have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
    have lc : IsLocallyConstant (fun σ : Gal F => σ • b) :=
      GaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) B b
    let z' : GaloisZ1 B := ⟨⟨fun σ => b⁻¹ * z.val.val σ * σ • b, by
      intro σ τ
      dsimp only
      rw [z.val.property, smul_mul', smul_mul', smul_inv', mul_smul]
      group⟩, ((IsLocallyConstant.const b⁻¹).mul z.property).mul lc⟩
    obtain ⟨a, ha⟩ := compare hK h z' t (by
      intro σ
      change onPoints π (b⁻¹ * z.val.val σ * σ • b) = _
      rw [map_mul, map_mul, map_inv, onPoints_smul, hb]
      exact (hr σ).symm)
    apply Subtype.ext
    rw [← hz, ← ht]
    refine Quotient.sound ⟨b * onPoints k a, fun σ => ?_⟩
    change t.val.val σ = (b * onPoints k a)⁻¹ * z.val.val σ * σ • (b * onPoints k a)
    rw [smul_mul']
    calc
      _ = (onPoints k a)⁻¹ * (onPoints k a * t.val.val σ * (σ • onPoints k a)⁻¹) *
            σ • onPoints k a := by group
      _ = _ := by rw [← ha]; change (onPoints k a)⁻¹ * (b⁻¹ * z.val.val σ * σ • b) * _ = _; group
  · intro c
    obtain ⟨z, y, hz, hy⟩ := c.property
    obtain ⟨t, w, _, ht, hw⟩ := lift hK h hB hH z y hy
    refine ⟨⟨Quotient.mk _ t, t, w, rfl, hw⟩, Subtype.ext ?_⟩
    change (Quotient.mk _ (push π t) : GaloisH1 H) = c.val
    rw [← hz]
    exact congrArg (Quotient.mk _) (Subtype.ext (Subtype.ext (funext ht)))

private theorem surjective : Function.Surjective (AdelicGroupPoints.map F B H π) := by
  intro y
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  let trivial (G : GroupScheme (Spec (CommRingCat.of F))) : GaloisZ1 G :=
    ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩
  obtain ⟨t, w, hw, ht, hd⟩ := lift hK h hB hH (trivial H) (extend H y) (by
    intro σ
    change diagonal H 1 = _
    rw [map_one, action_extend, mul_inv_cancel])
  obtain ⟨a, ha⟩ := compare hK h t (trivial B) (by
    intro σ
    change onPoints π (t.val.val σ) = onPoints π 1
    rw [map_one]
    exact ht σ)
  let b := diagonal B (onPoints k a)
  have hf (σ : Gal F) : action B σ (b⁻¹ * w) = b⁻¹ * w := by
    have he := hd σ
    rw [ha, show (trivial B).val.val σ = 1 from rfl, mul_one, map_mul, map_inv,
      ← action_diagonal'] at he
    change b * (action B σ b)⁻¹ = w * (action B σ w)⁻¹ at he
    rw [map_mul, map_inv]
    calc
      _ = b⁻¹ * (b * (action B σ b)⁻¹) * action B σ w := by group
      _ = _ := by rw [he]; group
  obtain ⟨x, hx⟩ := exists_extend_of_fixed _ hf
  refine ⟨x, extend_injective H ?_⟩
  rw [← Boundary.wideMap_extend, hx, map_mul, map_inv, hw]
  unfold b
  rw [InnerAbCore.wideMap_diagonal, Boundary.geom_zero h, map_one, inv_one, one_mul]

end CentralSequence.Induced

theorem inducedCentralLifting : InducedCentralLiftingStatement.{u} := by
  intro F _ _ B H K k π hK h hB hH
  refine ⟨CentralSequence.Induced.surjective hK h hB hH, le_antisymm
    (CentralSequence.rational_le π) ?_, CentralSequence.Induced.sha_bijective hK h hB hH⟩
  rintro _ ⟨r, rfl⟩
  have hk : IsCentral k := fun _ x => h.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  obtain ⟨b, hb⟩ := inducedTorusQuotientPointSurjectivity F F K B H k π hK h.1 hk hB hH h.2.2 r
  refine ⟨rational F B b, ⟨b, rfl⟩, ?_⟩
  exact (DFunLike.congr_fun (rational_naturality F B π) b).symm.trans
    (congrArg (rational F H) hb)

end Langlands.Stabilization.TwistedElliptic
