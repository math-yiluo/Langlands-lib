import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # The endoscopic group and the central form attached to a twisted space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L) (κ : T.DualPoint)

/-- A quasi-split realization with the actual quotient torus as maximal torus. -/
structure Realization where
  group : GroupScheme (Spec (CommRingCat.of F))
  quasiSplit : IsQuasiSplit group
  i : T.coinv.toGrp ⟶ group
  maximal : IsMaximalTorus i
  roots : GeometricRoot.pairs quasiSplit.isConnectedReductive i = T.endoPairs κ
  central : ∀ x : T.Points, IsCentralPoint (T.incl x) → IsCentralPoint (onPoints i (T.conorm x))

/-- Compare the unmarked groups by an isomorphism preserving the image of the centre. -/
def Comparable (H K : T.Realization κ) : Prop :=
  ∃ e : H.group ≅ K.group, ∀ x : T.Points, IsCentralPoint (T.incl x) →
    onPoints e.hom (onPoints H.i (T.conorm x)) = onPoints K.i (T.conorm x)

end EndoscopicTorus

/-- Realization of the endoscopic group in Labesse IV.3. -/
def EndoscopicSpaceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)
    (κ : T.DualPoint), T.Geometric → T.OrbitProperties → T.SystemProperties κ →
    Nonempty (T.Realization κ) ∧ ∀ H K : T.Realization κ, T.Comparable κ H K

variable [NumberField F]

namespace EndoscopicPair

variable (E : EndoscopicPair L)

/-- Test the character against the normalized graph, without choosing a splitting field. -/
def Induces (κ : E.torus.DualPoint) : Prop :=
  ∀ ν c, Adelic.TateImage E.torus.Usc ν c →
    κ.val (ofAdd ν) = Circle.toUnits (E.character (E.torus.fromFixed c))

set_option maxHeartbeats 900000 in
theorem induces_iff (h : GeometricCharacterStatement.{u}) (hE : E.Elliptic)
    (κ : E.torus.DualPoint) : E.Induces κ ↔ κ = E.kappaBar h hE := by
  constructor
  · intro hk
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    let c := E.torus.tateEquiv h hE (Adelic.coinvariant E.torus.Usc x)
    have hc : Adelic.TateImage E.torus.Usc x.toAdd c :=
      (E.torus.tateEquiv_iff h hE x.toAdd c).mp rfl
    exact (hk _ _ hc).trans (E.torus.restrictCharacter_apply h hE E.character hc).symm
  · rintro rfl ν c hc
    exact E.torus.restrictCharacter_apply h hE E.character hc

/-- The group attached to an elliptic pair, with its torus marking. -/
structure Attachment where
  elliptic : E.Elliptic
  geometric : E.torus.Geometric
  κ : E.torus.DualPoint
  induces : E.Induces κ
  H : E.torus.Realization κ

theorem attachment_exists (ht : EndoscopicPairStatement.{u}) (hc : GeometricCharacterStatement.{u})
    (hr : EndoscopicRootsStatement.{u}) (hs : EndoscopicSpaceStatement.{u})
    (hE : E.Elliptic) : Nonempty E.Attachment := by
  have hg := (ht L).2.1 E.torus
  obtain ⟨ho,hk⟩ := hr E.torus
  let κ := E.kappaBar hc hE
  obtain ⟨H⟩ := (hs E.torus κ hg ho (hk κ)).1
  exact ⟨⟨hE, hg, κ, (E.induces_iff hc hE κ).mpr rfl, H⟩⟩

namespace Attachment

variable {E} (M : E.Attachment) {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} (D : TwistedInnerForm θ L)

abbrev group := M.H.group

abbrev reductive := M.H.quasiSplit.isConnectedReductive

/-- Geometric trivialization of the central form. -/
def space : TwistedSpace (Geom M.group) (Geom M.group) := TwistedSpace.ofAut (.refl _)

def incl : E.torus.Target →* Geom M.group := onPoints M.H.i

theorem incl_injective : Function.Injective M.incl := by
  have := M.H.maximal.2.1.mono_overHom
  exact StableIndexCount.onPoints_injective M.H.i

theorem incl_smul (σ : Gal F) (x : E.torus.Target) : M.incl (σ • x) = σ • M.incl x :=
  onPoints_smul M.H.i σ x

/-- The central cocycle `[z]` in the endoscopic group. -/
def z (σ : Gal F) : Geom M.group := M.incl (E.torus.centralTwist D σ)

theorem z_central (σ : Gal F) : IsCentralPoint (M.z D σ) := by
  obtain ⟨x,hx,he⟩ := E.torus.centralTwist_represents D M.geometric σ
  unfold z
  rw [← he]
  exact M.H.central x (hx.symm ▸ D.z_central σ)

theorem z_cont : IsLocallyConstant (M.z D) := (E.torus.centralTwist_cont D).comp M.incl

theorem z_cocycle (σ τ : Gal F) : M.z D (σ * τ) = M.z D σ * (σ • M.z D τ) := by
  unfold z
  rw [E.torus.centralTwist_cocycle D M.geometric, map_mul, M.incl_smul]

theorem z_one : M.z D 1 = 1 := by
  have h := M.z_cocycle D 1 1
  rw [one_mul, one_smul] at h
  exact mul_left_cancel (show M.z D 1 * M.z D 1 = M.z D 1 * 1 by rw [mul_one]; exact h.symm)

/-- Galois descent on the space in the trivialization `φ_H`. -/
def descend (σ : Gal F) (p : Geom M.group) := (M.z D σ)⁻¹ * (σ • p)

theorem descend_one (p : Geom M.group) : M.descend D 1 p = p := by
  rw [descend, M.z_one, inv_one, one_mul, one_smul]

theorem descend_mul (σ τ : Gal F) (p : Geom M.group) :
    M.descend D (σ * τ) p = M.descend D σ (M.descend D τ p) := by
  have he := (commute_of_mem_center (M.z_central D σ) (σ • M.z D τ)).eq
  unfold descend
  rw [M.z_cocycle, he, mul_inv_rev, mul_smul, smul_mul', smul_inv', mul_assoc]

theorem descend_cont (p : Geom M.group) : IsLocallyConstant (fun σ => M.descend D σ p) := by
  have := M.reductive.smooth
  have := M.reductive.isAffineHom
  exact (M.z_cont D).inv.mul (StableIndexCount.smul_locallyConstant M.group p)

/-- The action on each side of the bitorsor descends with the original group. -/
theorem descend_left (σ : Gal F) (g p : Geom M.group) :
    M.descend D σ (M.space.left g p) = M.space.left (σ • g) (M.descend D σ p) := by
  change (M.z D σ)⁻¹ * (σ • (g * p)) = (σ • g) * ((M.z D σ)⁻¹ * (σ • p))
  rw [smul_mul', ← mul_assoc, ← mul_assoc,
    (commute_of_mem_center (M.z_central D σ) (σ • g)).inv_left.eq]

theorem descend_right (σ : Gal F) (p g : Geom M.group) :
    M.descend D σ (M.space.right p g) = M.space.right (M.descend D σ p) (σ • g) := by
  change (M.z D σ)⁻¹ * (σ • (p * g)) = (M.z D σ)⁻¹ * (σ • p) * (σ • g)
  rw [smul_mul', mul_assoc]

theorem descend_conj (σ : Gal F) (g p : Geom M.group) :
    M.descend D σ (M.space.conj g p) = M.space.conj (σ • g) (M.descend D σ p) := by
  rw [TwistedSpace.conj, M.descend_right, M.descend_left, smul_inv']
  rfl

/-- Rational points in the central form. The set may be empty. -/
def Rational (p : Geom M.group) : Prop := ∀ σ, M.descend D σ p = p

abbrev FPoints := {p : Geom M.group // M.Rational D p}

theorem rational_incl (x : E.torus.Target) : M.Rational D (M.incl x) ↔ E.torus.Rational D x := by
  apply forall_congr'
  intro σ
  rw [descend, z, ← M.incl_smul, ← map_inv, ← map_mul, M.incl_injective.eq_iff]

/-- Conorm in the marked torus, as an equality of geometric coordinates. -/
def Conorm (q : Geom L.group) (p : M.FPoints D) : Prop :=
  ∃ c : E.torus.Target, E.torus.Represents q c ∧ M.incl c = p.val

/-- A special prenorm followed by the toral conorm. -/
def Norm (δ : rationalPoints G) (p : M.FPoints D) : Prop :=
  ∃ q, D.SpecialPrenorm δ q ∧ M.Conorm D q p

theorem conorm_unique {q : Geom L.group} {p p' : M.FPoints D}
    (hp : M.Conorm D q p) (hp' : M.Conorm D q p') : p = p' := by
  obtain ⟨c,hc,he⟩ := hp
  obtain ⟨c',hc',he'⟩ := hp'
  exact Subtype.ext (he.symm.trans ((congrArg M.incl
    (E.torus.represents_unique M.geometric hc hc')).trans he'))

theorem conorm_exists (ht : EndoscopicPairStatement.{u}) (hG : IsConnectedReductive G)
    (X : SpecialData D) (hx : X.point ∈ E.torus.incl.range) : ∃! p, M.Conorm D X.point p := by
  obtain ⟨x,hx⟩ := hx
  have hc : E.torus.Represents X.point (E.torus.conorm x) := ⟨x,hx,rfl⟩
  have hr := E.torus.rational_of_special ht hG X hc
  let p : M.FPoints D := ⟨_, (M.rational_incl D _).mpr hr⟩
  have hp : M.Conorm D X.point p := ⟨_,hc,rfl⟩
  exact ⟨p,hp,fun _ h => M.conorm_unique D h hp⟩

variable {E' : EndoscopicPair L} (N : E'.Attachment)

/-- Isomorphisms of the groups respecting the two central cocycles. -/
def PreservesTwist (e : M.group ≅ N.group) : Prop :=
  ∀ σ, onPoints e.hom (M.z D σ) = N.z D σ

theorem transport_descend (e : M.group ≅ N.group) (he : M.PreservesTwist D N e)
    (σ : Gal F) (p : Geom M.group) :
    onPoints e.hom (M.descend D σ p) = N.descend D σ (onPoints e.hom p) := by
  rw [descend, descend, map_mul, map_inv, he, onPoints_smul]

theorem transport_rational (e : M.group ≅ N.group) (he : M.PreservesTwist D N e)
    (p : Geom M.group) : N.Rational D (onPoints e.hom p) ↔ M.Rational D p := by
  have hi : Function.Injective (onPoints e.hom) := by
    intro x y hxy
    have h := congrArg (onPoints e.inv) hxy
    rw [← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp, e.hom_inv_id] at h
    change x ≫ 𝟙 _ = y ≫ 𝟙 _ at h
    simpa using h
  apply forall_congr'
  intro σ
  rw [← M.transport_descend D N e he, hi.eq_iff]

/-- Changing the quasi-split realization gives isomorphic central forms. -/
theorem compare (P : E.Attachment) (hc : GeometricCharacterStatement.{u})
    (hr : EndoscopicRootsStatement.{u}) (hs : EndoscopicSpaceStatement.{u}) :
    ∃ e : M.group ≅ P.group, M.PreservesTwist D P e := by
  obtain ⟨hP,hg,κ,hκ,K⟩ := P
  have hk : κ = M.κ := ((E.induces_iff hc M.elliptic κ).mp hκ).trans
    ((E.induces_iff hc M.elliptic M.κ).mp M.induces).symm
  subst κ
  obtain ⟨ho,hk⟩ := hr E.torus
  obtain ⟨e,he⟩ := (hs E.torus M.κ M.geometric ho (hk M.κ)).2 M.H K
  refine ⟨e, fun σ => ?_⟩
  obtain ⟨x,hx,hc⟩ := E.torus.centralTwist_represents D M.geometric σ
  change onPoints e.hom (onPoints M.H.i (E.torus.centralTwist D σ)) =
    onPoints K.i (E.torus.centralTwist D σ)
  rw [← hc]
  exact he x (hx.symm ▸ D.z_central σ)

end Attachment
end EndoscopicPair

end Langlands.Stabilization.TwistedElliptic
