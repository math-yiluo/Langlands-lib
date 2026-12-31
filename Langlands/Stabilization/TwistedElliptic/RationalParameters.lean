import Langlands.Stabilization.TwistedElliptic.MWPrenormRealizationProof
import Langlands.Stabilization.TwistedElliptic.RationalBlocksProof
import Langlands.Stabilization.TwistedElliptic.RationalExpansionProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormComparisonProof

/-! # Rational elliptic summands over an ordinary MW parameter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace MW

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  (D : TwistedInnerForm θ L) (A : Frame L)

/-- The ordinary parameter of a rational elliptic point, including singular points. -/
def ellipticLabel (p : EllipticPoint hG θ) : Stab A D :=
  parameter mwAssociation A (prenormExistence hG θ L D p.val p.property.1).choose

theorem ellipticLabel_eq (p : EllipticPoint hG θ) (X : LPair D) (hx : X.IsPrenorm p.val) :
    ellipticLabel D A p = parameter mwAssociation A X := by
  apply (parameter_eq _ _ _ _).mpr
  have he := (prenormExistence hG θ L D p.val p.property.1).choose_spec
  have hp := (((prenorm L).2 hG θ D).2 p.val p.val _ _ he he).mpr
    ((parameter_eq mwAssociation A _ _).mp rfl)
  exact (((prenorm L).2 hG θ D).2 p.val p.val _ _ he hx).mp hp

theorem ellipticLabel_eq_iff (p q : EllipticPoint hG θ) :
    ellipticLabel D A p = ellipticLabel D A q ↔ StablyConjugate hG θ p.val q.val :=
  (parameter_eq mwAssociation A _ _).trans
    ((((prenorm L).2 hG θ D).2 p.val q.val _ _
      (prenormExistence hG θ L D p.val p.property.1).choose_spec
      (prenormExistence hG θ L D q.val q.property.1).choose_spec).symm)

theorem ellipticLabel_special_iff {p q : EllipticPoint hG θ}
    (h : ellipticLabel D A p = ellipticLabel D A q) (x : Geom L.group) :
    D.SpecialPrenorm p.val x ↔ D.SpecialPrenorm q.val x :=
  ⟨D.specialPrenorm_of_stablyConjugate hG ((ellipticLabel_eq_iff D A p q).mp h),
   D.specialPrenorm_of_stablyConjugate hG ((ellipticLabel_eq_iff D A q p).mp h.symm)⟩

variable {Γ S : Set (EllipticPoint hG θ)}

theorem ellipticLabel_injective (hS : IsSigma hG θ S) :
    Function.Injective (fun p : S => ellipticLabel D A p.val) := by
  intro p q e
  exact (hS p.val).unique ((ellipticLabel_eq_iff D A p.val p.val).mp rfl)
    ((ellipticLabel_eq_iff D A p.val q.val).mp e)

/-- All rational representatives over a given parameter. -/
abbrev RationalFibre (Γ : Set (EllipticPoint hG θ)) (t : Stab A D) :=
  {q : Γ // ellipticLabel D A q.val = t}

variable {r : GroupedClasses hG θ S → Γ}

/-- Restrict the cohomological class map to the kernel for a single stable
representative. -/
def onKernel (hr : IsClassMap hG θ r) (p : S) (k : RationalKernel hG θ p.val.val) :
    RationalFibre D A Γ (ellipticLabel D A p.val) :=
  ⟨r ⟨p,k⟩, ((ellipticLabel_eq_iff D A _ _).mpr (hr.stable ⟨p,k⟩)).symm⟩

theorem onKernel_card (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S)
    (hr : IsClassMap hG θ r) (p : S) (q : RationalFibre D A Γ (ellipticLabel D A p.val)) :
    Nat.card {k // onKernel D A hr p k = q} = j hG θ q.val.val.val := by
  let e : {k // onKernel D A hr p k = q} → {z // r z = q.val} :=
    fun k => ⟨⟨p,k.val⟩, congrArg Subtype.val k.property⟩
  refine (Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)).trans
    (RationalBlocks.fiber_card hΓ hS hr q.val)
  · intro k l h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
  · rintro ⟨⟨p',k⟩,he⟩
    have h := (ellipticLabel_eq_iff D A _ _).mpr (hr.stable ⟨p',k⟩)
    rw [he] at h
    have ep : p' = p := ellipticLabel_injective D A hS (h.trans q.property)
    subst p'
    exact ⟨⟨k, Subtype.ext he⟩, rfl⟩

variable (M : EllipticMeasures hG θ) (ω : Character G) (f : Test G)

/-- The rational orbital terms in the fibre, with the measures and component
denominators of the rational expansion. -/
def rationalValue (Γ : Set (EllipticPoint hG θ)) (t : Stab A D) : ℂ :=
  ∑' q : RationalFibre D A Γ t, M.term ω f q.val.val

/-- For every choice of representatives the kernel block at `p` gives exactly
the rational sum over the ordinary parameter of `p`. -/
theorem rationalValue_eq_block (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S) (hr : IsClassMap hG θ r)
    (hw : TrivialOnRational ω) (hf : IsTest hG f) (p : S) :
    rationalValue D A M ω f Γ (ellipticLabel D A p.val) = M.rationalBlock r ω f p := by
  have H := ((rationalExpansion hG θ hθ hs).2.2 M Γ hΓ ω f hw hf).2.2.1
  have hx := hasSum_div_multiplicity (onKernel D A hr p)
    (fun q => j hG θ q.val.val.val) (fun q => RationalBlocks.j_pos q.val.val.val)
    (onKernel_card D A hΓ hS hr p)
    (H.subtype {q : Γ | ellipticLabel D A q.val = ellipticLabel D A p.val})
  have hb := (rationalBlocks hG θ hθ hs M Γ S hΓ hS r hr ω f hw hf).2.1
  refine HasSum.unique ?_ (RationalBlocks.hasSum_block M ω f r hb p)
  refine hx.congr_fun fun k => ?_
  exact M.stableTerm_eq_div r ω f ⟨p,k⟩ (RationalBlocks.tildeIota_eq hr _)

theorem hasSum_rationalValue (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    HasSum (rationalValue D A M ω f Γ) (∑' q : Γ, M.term ω f q.val) :=
  ((rationalExpansion hG θ hθ hs).2.2 M Γ hΓ ω f hw hf).2.2.1.hasSum.tsum_fiberwise
    (fun q : Γ => ellipticLabel D A q.val)

end MW
end Langlands.Stabilization.TwistedElliptic
