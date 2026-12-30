import Langlands.Stabilization.TwistedElliptic.MWLocal
import Langlands.Stabilization.TwistedElliptic.MWPositive
import Langlands.Stabilization.TwistedElliptic.MWAssociation
import Langlands.Stabilization.TwistedElliptic.AmbientToriProof
import Langlands.Stabilization.TwistedElliptic.PreservedPairTransportProof
import Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof
import Langlands.Stabilization.TwistedElliptic.EllipticResolutionProof

/-! # The Mœglin–Waldspurger parameter of a geometric L-pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer InnerFormTransport PrenormTransport Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

namespace MW.Association

open private fixed_mem_of_pair from Langlands.Stabilization.TwistedElliptic.EllipticResolutionProof
open private mem_closure_iff from Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
open private full_iff from Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
open private translate_descent from Langlands.Stabilization.TwistedElliptic.SpecialToralTransportProof

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {D : TwistedInnerForm θ L} {A : Frame L}
  {q r n m x y : Geom L.group} {w v : MulAut A.T.Target} {a b : A.T.Target}

local notation "E" => geomEquiv L.group
local notation "C" => geomChart L.twist

private theorem conn_le (q : Geom L.group) : L.connectedPoints q ≤ L.I q := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z, (stableCentralizer L.reductiveClosure L.twistClosure
    ((E).symm q)).2.2.2.2.2.1 hz, rfl⟩

/-- The fixed points in the preserved torus belong to Labesse's stable centralizer. -/
private theorem torus_stable (hq : q ∈ A.T.incl.range) (hn : n ∈ A.T.incl.range)
    (hf : (C).conj n q = q) : n ∈ L.I q := by
  obtain ⟨P,hP⟩ := A.T.exists_preserved_pair hq
  rw [← mem_closure_iff A.T, hP] at hn
  let h := L.reductiveClosure
  let p := (E).symm q
  let B := full h L.twistClosure p
  refine ⟨(E).symm n, ?_, (E).apply_symm_apply n⟩
  apply fixed_mem_of_pair h (L.actionAt q) P.pair P.preservesBorel P.preservesTorus
    (SubgroupFunctor.range (stableι h L.twistClosure p))
    (stable_le_full h L.twistClosure p) ?_ ?_ _ hn ?_
  · intro U z hz
    exact twistedCenter_le_stable h L.twistClosure p U
      ⟨hz.1, (mem_fixed_iff_of_mem_center L.twistClosure p hz.1).mpr hz.2⟩
  · intro χ hχ
    have hl := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hχ
    obtain ⟨f,hf',-⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus B.group
      isSplitTorus_gm (B.represents.liftOfLE _ hl)
    refine le_trans (SubgroupFunctor.range_le_of_factor f ?_) (neutral_le_stable h L.twistClosure p)
    rw [← Category.assoc, hf', B.represents.liftOfLE_comp]
  · have hf' := (full_iff L q ((E).symm n)).mpr (by rw [MulEquiv.apply_symm_apply]; exact hf)
    rw [(full L.reductiveClosure L.twistClosure _).represents.2] at hf'
    exact hf'

omit [NumberField F] in
private theorem carry_mul (hn : A.T.Carries A.T n w) (hm : A.T.Carries A.T m v) :
    A.T.Carries A.T (n * m) (w * v) := hm.trans hn

omit [NumberField F] in
private theorem carry_inv (hn : A.T.Carries A.T n w) : A.T.Carries A.T n⁻¹ w⁻¹ := hn.symm

omit [NumberField F] in
/-- A twisted transporter has the same effect on coinvariants as its fixed lift. -/
private theorem on_coord (hn : A.T.Carries A.T n w) (hq : A.T.Represents q a)
    (hr : A.T.Represents r b) (he : (C).conj n⁻¹ q = r) : w a = b := by
  obtain ⟨l,hl,hf⟩ := A.lifts w ⟨n,hn⟩
  obtain ⟨t,ht⟩ := Frame.diff_mem_torus hn hl
  obtain ⟨u,hu,ha⟩ := hl.represents hq
  obtain ⟨s,hs,hb⟩ := hr
  rw [← ha, ← hb, A.T.conorm_eq_iff A.geometric]
  refine ⟨t, ?_⟩
  rw [ht,hu,hs,← he]
  change (l * n⁻¹)⁻¹ * (l * q * l⁻¹) * geomAut L.twist (l * n⁻¹) =
    n⁻¹⁻¹ * q * geomAut L.twist n⁻¹
  rw [map_mul,hf]; group

/-- Split off the fixed central factor of a stable correction. -/
private theorem split_stable (hx : x ∈ L.I q) :
    ∃ z ∈ L.I q, (∀ g, Commute z g) ∧ z⁻¹ * x ∈ L.connectedPoints q := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨z,hz,d,hd,rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure ((E).symm q) u).mp hu
  have hd' : E d ∈ L.connectedPoints q := ⟨d,hd,rfl⟩
  refine ⟨E z, ?_, ?_, ?_⟩
  · have h : E (z * d) ∈ L.I q := ⟨_,hu,rfl⟩
    rw [map_mul] at h
    exact ((L.I q).mul_mem_cancel_right (conn_le q hd')).mp h
  · intro g
    obtain ⟨b,rfl⟩ := (E).surjective g
    exact (commute_of_mem_center hz.1 b).map E
  · change (E z)⁻¹ * E (z * d) ∈ _
    rw [map_mul,inv_mul_cancel_left]; exact hd'

open MW.Frame Endoscopy

omit [NumberField F] in
private theorem central_carries (A : Frame L) (hx : ∀ g, Commute x g) :
    A.T.Carries A.T x 1 := by
  constructor
  · intro a
    exact ⟨a, by rw [(hx _).eq,mul_inv_cancel_right],
      by rw [(hx _).eq,mul_inv_cancel_right], rfl⟩
  · intro a
    exact ⟨a, by rw [(hx _).inv_left.eq,mul_inv_cancel_right],
      by rw [(hx _).inv_left.eq,mul_inv_cancel_right], rfl⟩

private theorem remove_center (hn : A.T.Carries A.T n w) (h : n * x⁻¹ ∈ L.I q) :
    ∃ m, A.T.Carries A.T m w ∧ m * x⁻¹ ∈ L.connectedPoints q := by
  obtain ⟨z,_,hz,hd⟩ := split_stable h
  have ht := carry_mul (carry_inv (central_carries A hz)) hn
  rw [inv_one,one_mul] at ht
  exact ⟨_,ht,by rw [mul_assoc]; exact hd⟩

private theorem local_of_stable (hn : A.T.Carries A.T n w) (h : n ∈ L.I q) :
    w ∈ A.localWeyl q := by
  obtain ⟨m,hm,hd⟩ := remove_center (x := 1) hn (by simpa using h)
  exact ⟨m, by simpa using hd, hm⟩

variable (H : A.Geometry)

include H in
private theorem identifies (he : (C).conj n⁻¹ q = r) : Identifies L n q r :=
  H.conjugation (z := 1) (Subgroup.one_mem _) (he.trans (one_mul r).symm)

include H in
/-- First align the tori, then align the Borels. Both corrections can be taken
in the target neutral component. -/
private theorem correct (hq : q ∈ A.T.incl.range) (hr : r ∈ A.T.incl.range)
    (hx : (C).conj x⁻¹ q = r) :
    ∃ n w, A.T.Carries A.T n w ∧ (C).conj n⁻¹ q = r ∧ A.Preserves n q ∧
      n * x⁻¹ ∈ L.connectedPoints r := by
  obtain ⟨g,hg,u,hu⟩ := AmbientTori.carries_conjugate A.geometric A.geometric q r x⁻¹ hq hr hx
  obtain ⟨m,hm,hd⟩ := remove_center (q := r) (x := x) hu (by
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_right]; exact (L.I r).inv_mem hg)
  have hm' : (C).conj m⁻¹ q = r := by
    rw [show m⁻¹ = x⁻¹ * (m * x⁻¹)⁻¹ by group, TwistedSpace.conj_mul,hx,H.fixed hd]
  obtain ⟨t,ht,v,hv,hb⟩ := H.adjust hq hr hm (identifies H hm')
  refine ⟨t * m,v * u,carry_mul hv hm, ?_,hb,?_⟩
  · rw [mul_inv_rev,TwistedSpace.conj_mul,hm',H.fixed ht]
  · rw [mul_assoc]; exact mul_mem ht hd

include H in
private theorem central_conn {z : Geom L.group} (hz : IsCentralPoint z) :
    L.connectedPoints (z * q) = L.connectedPoints q := by
  have hi : Identifies L 1 (z * q) q := H.conjugation hz (by
    rw [inv_one]; exact ((C).centralizer _).one_mem)
  exact Subgroup.ext fun g => by simpa using (hi g).symm

omit [NumberField F] in
private theorem translated_coord (D : TwistedInnerForm θ L) (hq : A.T.Represents q a) (σ : Gal F) :
    A.T.Represents (D.z σ * q) (A.T.centralTwist D σ * a) := by
  obtain ⟨t,rfl,rfl⟩ := hq
  obtain ⟨s,hs,hc⟩ := A.T.centralTwist_represents D A.geometric σ
  exact ⟨s * t,by rw [map_mul,hs],by rw [map_mul,hc]⟩

include H in
private theorem descent_step {f : Gal F → Geom L.group} (hq : A.T.Represents q a)
    (hf : D.Descent q f) (σ : Gal F) :
    ∃ w : MulAut A.T.Target, A.Aligned (σ • q) q w ∧ w (σ • a) = A.T.centralTwist D σ * a ∧
      ∃ n, A.T.Carries A.T n w ∧ A.Based n σ q (D.z σ * q) ∧
        n * (f σ)⁻¹ ∈ L.connectedPoints q := by
  have he : (C).conj (f σ)⁻¹ (σ • q) = D.z σ * q := by
    rw [hf σ]
    change (f σ)⁻¹⁻¹ * (D.z σ * ((f σ)⁻¹ * q * geomAut L.twist (f σ))) *
      geomAut L.twist (f σ)⁻¹ = _
    rw [inv_inv,← mul_assoc,← (commute_of_isCentralPoint (D.z_central σ) (f σ)).eq,map_inv]
    group
  have hr := translated_coord D hq σ
  obtain ⟨n,w,hn,he',hb,hd⟩ := correct H (mem_of_represents (hq.galois σ))
    (mem_of_represents hr) he
  rw [central_conn H (D.z_central σ)] at hd
  exact ⟨w,⟨n,hn,H.conjugation (D.z_central σ) he',hb⟩, on_coord hn (hq.galois σ) hr he',
    n,hn,⟨he',fun g hg => (hb _ ((H.galois σ q g).mpr hg)).trans (A.rational σ g)⟩,hd⟩

/-- The cochain in the coordinates obtained by left transport by `x`. -/
private def cochain (X : LPair D) (x : Geom L.group) (σ : Gal F) : Geom L.group :=
  x * X.a σ * (σ • x)⁻¹

private theorem cochain_defect (X : LPair D) (x : Geom L.group) (σ τ : Gal F) :
    IsCentralPoint (defect (cochain X x) σ τ) := by
  have he : defect (cochain X x) σ τ = x * defect X.a σ τ * x⁻¹ := by
    simp only [defect,cochain,smul_mul',smul_inv',mul_smul]
    group
  rw [he,X.defect_eq,← (commute_of_isCentralPoint (D.defect_central σ τ) x).eq,
    mul_inv_cancel_right]
  exact D.defect_central σ τ

private theorem cochain_locallyConstant (X : LPair D) (x : Geom L.group) :
    IsLocallyConstant (cochain X x) := by
  have hL := L.quasiSplit.isConnectedReductive
  let := hL.smooth
  let := hL.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [X.continuous.eventually_eq σ,
    (StableIndexCount.smul_locallyConstant L.group x).eventually_eq σ] with τ he hg
  change τ • x = σ • x at hg
  rw [cochain,cochain,he,hg]

variable {f : Gal F → Geom L.group} {ω : Gal F → MulAut A.T.Target}

include H in
private theorem weyl_locallyConstant (hq : q ∈ A.T.incl.range) (hf : IsLocallyConstant f)
    (ha : ∀ σ, A.Aligned (σ • q) q (ω σ))
    (hn : ∀ σ, ∃ n, A.T.Carries A.T n (ω σ) ∧ n * (f σ)⁻¹ ∈ L.connectedPoints q) :
    IsLocallyConstant ω := by
  have hL := L.quasiSplit.isConnectedReductive
  let := hL.smooth
  let := hL.isAffineHom
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [hf.eventually_eq σ,
    (StableIndexCount.smul_locallyConstant L.group q).eventually_eq σ] with τ he hg
  change τ • q = σ • q at hg
  have ht := ha τ
  rw [hg] at ht
  apply (ha σ).unique ht H hq
  obtain ⟨n,hc,hd⟩ := hn σ
  obtain ⟨m,hc',hd'⟩ := hn τ
  rw [he] at hd'
  refine ⟨_,?_,carry_mul hc' (carry_inv hc)⟩
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] using
    mul_mem hd' (inv_mem hd)

include H in
/-- The defect of the corrected lifts differs from that of the cochain by an
element of the connected centralizer. The latter defect acts trivially. -/
private theorem weyl_cocycle (hq : q ∈ A.T.incl.range)
    (hf : ∀ σ τ, IsCentralPoint (defect f σ τ)) (ha : ∀ σ, A.Aligned (σ • q) q (ω σ))
    (hn : ∀ σ, ∃ n, A.T.Carries A.T n (ω σ) ∧ Identifies L n (σ • q) q ∧
      n * (f σ)⁻¹ ∈ L.connectedPoints q) (σ τ : Gal F) :
    ω (σ * τ) = ω σ * A.T.gal σ * ω τ * (A.T.gal σ)⁻¹ := by
  have h := ((ha τ).galois H σ).trans (ha σ)
  rw [← mul_smul] at h
  rw [mul_assoc (ω σ),mul_assoc (ω σ)]
  symm
  apply (ha (σ * τ)).unique h H hq
  obtain ⟨n,hc,hi,hd⟩ := hn σ
  obtain ⟨m,hc',_,hd'⟩ := hn τ
  obtain ⟨l,hl,_,hd''⟩ := hn (σ * τ)
  have hz := commute_of_isCentralPoint (hf σ τ)
  have ht := carry_mul (carry_mul (carry_mul hc (hc'.galois_conj σ)) (carry_inv hl))
    (carry_inv (central_carries A hz))
  rw [inv_one,mul_one] at ht
  refine ⟨_,?_,ht⟩
  have hu := (hi _).mpr ((H.galois σ q _).mpr hd')
  rw [mul_assoc _ l⁻¹, ← (hz l⁻¹).inv_left.eq]
  have hrot : (defect f σ τ)⁻¹ = (f (σ * τ))⁻¹ * (defect f σ τ)⁻¹ * f (σ * τ) := by
    rw [(hz (f (σ * τ))⁻¹).inv_left.eq.symm, mul_assoc, inv_mul_cancel, mul_one]
  rw [hrot]
  convert mul_mem (mul_mem hu hd) (inv_mem hd'') using 1
  simp only [defect,smul_mul',smul_inv']
  group

include H in
private theorem exists_parameter (D : TwistedInnerForm θ L) (X : LPair D) :
    ∃ p : Parameter A D, Associated X p := by
  obtain ⟨P⟩ := X.quasiSemisimple
  obtain ⟨y,hy,_⟩ := PreservedPairTransport.conjugate P A.P
  let x := y⁻¹
  let q := (C).conj x⁻¹ X.point
  have hq : q ∈ A.T.incl.range := by
    rw [A.torus]; dsimp only [q,x]; rw [inv_inv]; exact hy
  obtain ⟨t,ht⟩ := hq
  have hr : A.T.Represents q (A.T.conorm t) := ⟨t,ht,rfl⟩
  have hf : D.Descent q (cochain X x) := by
    have ht' := translate_descent X x⁻¹
    simp only [inv_inv, smul_inv'] at ht'
    exact ht'
  choose c hc using descent_step H hr hf
  have ha := fun σ => (hc σ).1
  have hl : IsLocallyConstant c := by
    apply weyl_locallyConstant H (mem_of_represents hr) (cochain_locallyConstant X x) ha
    intro σ
    obtain ⟨n,hn,_,hd⟩ := (hc σ).2.2
    exact ⟨n,hn,hd⟩
  have he := weyl_cocycle H (mem_of_represents hr) (cochain_defect X x) ha (by
    intro σ
    obtain ⟨n,hn,hb,hd⟩ := (hc σ).2.2
    exact ⟨n,hn,H.conjugation (D.z_central σ) hb.1,hd⟩)
  let p : Raw A D := ⟨_,c,fun σ => (ha σ).weyl,hl,he,fun σ => (hc σ).2.1⟩
  exact ⟨⟨p,(Raw.positive_iff (p := p) H hr).mpr ha⟩,x,hr,fun σ => (hc σ).2.2⟩

variable {t k s : Geom L.group} {g : Gal F → Geom L.group}

/-- Labesse measures the discrepancy at the original source. After moving both
points, take the inverse and measure it at the new target. -/
private theorem change_discrepancy (X Y : LPair D) (x y : Geom L.group)
    (hs : x⁻¹ * t⁻¹ * y = s) (he : (C).conj (x⁻¹ * t⁻¹) X.point = (C).conj y⁻¹ Y.point)
    (σ : Gal F) :
    t * cochain X x σ * (cochain Y y σ * (σ • t))⁻¹ ∈ L.I ((C).conj y⁻¹ Y.point) ↔
      s * Y.a σ * (σ • s)⁻¹ * (X.a σ)⁻¹ ∈ L.I X.point := by
  rw [← he,I_conj,← hs,← (L.I X.point).inv_mem_iff]
  simp only [cochain,smul_mul',smul_inv']
  group

private theorem equivalent_iff (X Y : LPair D) (x y : Geom L.group) :
    X.Equivalent Y ↔ ∃ t, (C).conj t⁻¹ ((C).conj x⁻¹ X.point) = (C).conj y⁻¹ Y.point ∧
      ∀ σ, t * cochain X x σ * (cochain Y y σ * (σ • t))⁻¹ ∈ L.I ((C).conj y⁻¹ Y.point) := by
  simp only [← TwistedSpace.conj_mul]
  constructor
  · rintro ⟨s,hs,hd⟩
    let t := y * s⁻¹ * x⁻¹
    have ht : x⁻¹ * t⁻¹ * y = s := by dsimp only [t]; group
    have he : (C).conj (x⁻¹ * t⁻¹) X.point = (C).conj y⁻¹ Y.point := by
      rw [← hs, ← TwistedSpace.conj_mul, ← ht, mul_inv_cancel_right]
    exact ⟨t,he,fun σ => (change_discrepancy X Y x y ht he σ).mpr (hd σ)⟩
  · rintro ⟨t,he,hd⟩
    refine ⟨x⁻¹ * t⁻¹ * y,?_,fun σ => (change_discrepancy X Y x y rfl he σ).mp (hd σ)⟩
    rw [TwistedSpace.conj_mul,he,← TwistedSpace.conj_mul,inv_mul_cancel]
    exact ((C).centralizer _).one_mem

include H in
/-- Replacing the two descent operators and the transporter by their corrected
lifts does not change membership of the discrepancy in the stable centralizer. -/
private theorem corrected_iff (σ : Gal F) (he : (C).conj k⁻¹ q = r)
    (hk : k * t⁻¹ ∈ L.connectedPoints r) (hn : n * (f σ)⁻¹ ∈ L.connectedPoints q)
    (hm : m * (g σ)⁻¹ ∈ L.connectedPoints r) (hi : Identifies L m (σ • r) r) :
    k * n * (m * (σ • k))⁻¹ ∈ L.I r ↔ t * f σ * (g σ * (σ • t))⁻¹ ∈ L.I r := by
  have h1 := conn_le r ((identifies H he _).mpr hn)
  have h2 := conn_le r hk
  have h3 := conn_le r (inv_mem hm)
  have h4 := conn_le r ((hi _).mpr ((H.galois σ r _).mpr (inv_mem hk)))
  rw [show k * n * (m * (σ • k))⁻¹ =
    k * (n * (f σ)⁻¹) * k⁻¹ * (k * t⁻¹) * (t * f σ * (g σ * (σ • t))⁻¹) *
    (m * (g σ)⁻¹)⁻¹ * (m * (σ • (k * t⁻¹)⁻¹) * m⁻¹) by
      simp only [smul_mul',smul_inv']; group,
    (L.I r).mul_mem_cancel_right h4,(L.I r).mul_mem_cancel_right h3,
    (L.I r).mul_mem_cancel_left (mul_mem h1 h2)]

omit [NumberField F] in
private theorem conj_central {z : Geom L.group} (hz : IsCentralPoint z) (n q : Geom L.group) :
    (C).conj n (z * q) = z * (C).conj n q := by
  change n⁻¹ * (z * q) * geomAut L.twist n = z * (n⁻¹ * q * geomAut L.twist n)
  rw [← mul_assoc,← (commute_of_isCentralPoint hz n⁻¹).eq,mul_assoc z,mul_assoc z]

omit [NumberField F] in
/-- The two composites carry the same point to the same central translate. -/
private theorem discrepancy_fixed (σ : Gal F) {z : Geom L.group} (hz : IsCentralPoint z)
    (he : (C).conj k⁻¹ q = r) (hn : (C).conj n⁻¹ (σ • q) = z * q)
    (hm : (C).conj m⁻¹ (σ • r) = z * r) :
    (C).conj (k * n * (m * (σ • k))⁻¹) r = r := by
  have hg : (C).conj (σ • k)⁻¹ (σ • q) = σ • r := by
    rw [← he]
    change (σ • k)⁻¹⁻¹ * (σ • q) * geomAut L.twist (σ • k)⁻¹ =
      σ • (k⁻¹⁻¹ * q * geomAut L.twist k⁻¹)
    rw [smul_mul',smul_mul',smul_geomAut,smul_inv',smul_inv']
  have h1 : (C).conj (k * n)⁻¹ (σ • q) = z * r := by
    rw [mul_inv_rev,TwistedSpace.conj_mul,hn,conj_central hz,he]
  have h2 : (C).conj (m * (σ • k))⁻¹ (σ • q) = z * r := by
    rw [mul_inv_rev,TwistedSpace.conj_mul,hg,hm]
  apply mul_left_cancel (a := z)
  rw [← conj_central hz,← h1,← TwistedSpace.conj_mul,inv_mul_cancel_left,h2,h1]

variable {p p' : Parameter A D}

include H in
private theorem intertwines (σ : Gal F) (hq : A.T.Represents q p.val.mu)
    (hr : A.T.Represents r p'.val.mu) (hw : A.Aligned q r w)
    (hk : A.T.Carries A.T k w) (hn : A.T.Carries A.T n (p.val.ω σ))
    (hm : A.T.Carries A.T m (p'.val.ω σ)) (hd : k * n * (m * (σ • k))⁻¹ ∈ L.I r) :
    w * p.val.action σ = p'.val.action σ * w := by
  have ha := ((Raw.positive_iff H hq).mp p.property σ).trans hw
  have hb := (hw.galois H σ).trans ((Raw.positive_iff H hr).mp p'.property σ)
  have hc := carry_mul (carry_mul hk hn) (carry_inv (carry_mul hm (hk.galois_conj σ)))
  have he := hb.unique ha H (mem_of_represents hr) (local_of_stable hc hd)
  change w * (p.val.ω σ * A.T.gal σ) = p'.val.ω σ * A.T.gal σ * w
  rw [← mul_assoc,he]; group

private theorem stable_of_intertwines (σ : Gal F) (hr : A.T.Represents r p'.val.mu)
    (he : (C).conj k⁻¹ q = r) (hk : A.T.Carries A.T k w)
    (hn : A.T.Carries A.T n (p.val.ω σ)) (hb : A.Based n σ q (D.z σ * q))
    (hm : A.T.Carries A.T m (p'.val.ω σ)) (hb' : A.Based m σ r (D.z σ * r))
    (hw : w * p.val.action σ = p'.val.action σ * w) :
    k * n * (m * (σ • k))⁻¹ ∈ L.I r := by
  apply torus_stable (mem_of_represents hr) _ (discrepancy_fixed σ (D.z_central σ) he hb.1 hb'.1)
  have h : w * p.val.ω σ = p'.val.ω σ * (A.T.gal σ * w * (A.T.gal σ)⁻¹) := by
    change w * (p.val.ω σ * A.T.gal σ) = p'.val.ω σ * A.T.gal σ * w at hw
    rw [← mul_assoc,← mul_assoc,← hw]; group
  have hc := carry_mul (carry_mul hk hn) (carry_inv (carry_mul hm (hk.galois_conj σ)))
  rw [h,mul_inv_cancel] at hc
  exact (A.faithful.2 _).mp hc

include H in
private theorem comparison (X Y : LPair D) (p p' : Parameter A D)
    (hx : Associated X p) (hy : Associated Y p') : X.Equivalent Y ↔ p.val.Conjugate p'.val := by
  obtain ⟨x,hq,hf⟩ := hx
  obtain ⟨y,hr,hg⟩ := hy
  rw [equivalent_iff X Y x y]
  constructor
  · rintro ⟨t,ht,hd⟩
    obtain ⟨k,w,hk,he,hb,hkt⟩ := correct H (mem_of_represents hq) (mem_of_represents hr) ht
    have hw : A.Aligned ((C).conj x⁻¹ X.point) ((C).conj y⁻¹ Y.point) w := ⟨k,hk,identifies H he,hb⟩
    refine ⟨w,hw.weyl,on_coord hk hq hr he,fun σ => ?_⟩
    obtain ⟨n,hn,_,hfn⟩ := hf σ
    obtain ⟨m,hm,hbm,hgm⟩ := hg σ
    apply intertwines H σ hq hr hw hk hn hm
    exact (corrected_iff (f := cochain X x) (g := cochain Y y) H σ he hkt hfn hgm
      (H.conjugation (D.z_central σ) hbm.1)).mpr (hd σ)
  · rintro ⟨w,hw,hμ,ha⟩
    obtain ⟨k,hk,he⟩ := A.lift hq hr hw hμ
    refine ⟨k,he,fun σ => ?_⟩
    obtain ⟨n,hn,hbn,hfn⟩ := hf σ
    obtain ⟨m,hm,hbm,hgm⟩ := hg σ
    apply (corrected_iff (f := cochain X x) (g := cochain Y y) (t := k) H σ he
      (by rw [mul_inv_cancel]; exact Subgroup.one_mem _) hfn hgm
        (H.conjugation (D.z_central σ) hbm.1)).mp
    exact stable_of_intertwines σ hr he hk hn hbn hm hbm (ha σ)

include H in
private theorem of_geometry (D : TwistedInnerForm θ L) :
    (∀ X : LPair D, ∃ p : Parameter A D, Associated X p) ∧
    ∀ (X Y : LPair D) (p r : Parameter A D), Associated X p → Associated Y r →
      (X.Equivalent Y ↔ p.val.Conjugate r.val) :=
  ⟨exists_parameter H D,comparison H⟩

end MW.Association

/-! ## The association and its equivalence criterion -/

theorem mwAssociation : MWAssociationStatement.{u} := by
  intro F _ _ L G θ A D
  exact MW.Association.of_geometry (MW.Local.geometry A) D

end Langlands.Stabilization.TwistedElliptic
