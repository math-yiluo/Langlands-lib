import Langlands.Stabilization.TwistedElliptic.PeriodRestriction
import Langlands.Stabilization.TwistedElliptic.ResolutionCover
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Extension of characters at elliptic markings by saturation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic GeometricRoot MarkedCharacters Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

theorem geometricRestriction_twist (φ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.geometricRestriction (φ.comp T.twistX.toLinearMap) = T.geometricRestriction φ := by
  symm
  rw [← sub_eq_zero, ← map_sub, T.geometricRestriction_zero, T.integralClass_zero]
  refine ⟨φ.comp (cocharacterMap T.image).toLinearMap, ?_⟩
  ext x
  change φ (cocharacterMap T.image (cocharacterMap T.R.v x)) = φ x - φ (T.twistX x)
  rw [T.image_v, map_sub]

/-- On the characters of the full kernel the twist sum acts by its length. -/
theorem geometricRestriction_twistSum (φ : Module.Dual ℤ (Adelic.X T.R.T)) (n : ℕ) :
    T.geometricRestriction (φ.comp (T.twistSum n)) = n • T.geometricRestriction φ := by
  have hp (k : ℕ) : T.geometricRestriction (φ.comp (T.twistX ^ k).toLinearMap) =
      T.geometricRestriction φ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      exact (T.geometricRestriction_twist (φ.comp (T.twistX ^ k).toLinearMap)).trans ih
  induction n with
  | zero => simp [twistSum]
  | succ n ih =>
    rw [twistSum, Finset.sum_range_succ, LinearMap.comp_add, map_add, hp, succ_nsmul, ← ih]
    rfl

end EndoscopicTorus

namespace TorusResolution.ProductCover

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R : TorusResolution i} (C : R.ProductCover)

omit [NumberField F] in
include C in
/-- The restriction image is saturated, even for a disconnected toral subgroup. -/
theorem mem_range_of_nsmul {n : ℕ} (hn : 0 < n) (χ : rationalCharacters R.toralPart.toGrp)
    (hχ : n • χ ∈ (characterRestrict R.toralPartι).range) :
    χ ∈ (characterRestrict R.toralPartι).range := by
  have ht := R.maxSsc.1.isConnectedReductive_of_fieldSplitting
  let _ := ht.isAffineHom
  let _ := ht.smooth
  let _ := ht.connectedSpace
  let _ := (rationalCharacters_free_finite R.Ssc.toGrp).1
  rw [C.mem_range_iff, map_nsmul] at hχ
  rw [C.mem_range_iff]
  have hz : (n : ℤ) • characterRestrict R.derivedTorus χ = 0 := by simpa using hχ
  exact (smul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

end TorusResolution.ProductCover

namespace MatrixPairing

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)
  (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G)
  (hx : Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)

include P hx in
/-- A twist period times any rational character of the marked kernel comes
from an ambient character. -/
theorem nsmul_fixedPart (n : ℕ) (hn : A.E.torus.twistX ^ n = 1)
    (ξ : rationalCharacters A.E.torus.fixedPart.toGrp) :
    ∃ χ : rationalCharacters G, n • ξ = characterRestrict
      (CommGroupScheme.groupHom A.E.torus.fixedPartι ≫ A.E.torus.R.t) (innerEquiv D hG χ) := by
  obtain ⟨φ,rfl⟩ := P.restrictFixedForm_surjective D hG hx ξ
  obtain ⟨χ,hχ⟩ := P.twistSum_ambient D hG hx n hn φ.val φ.property.1
  refine ⟨χ, ?_⟩
  rw [← P.restrictFixedForm_split D hG hx]
  apply A.E.torus.fixedPartCharacters.injective
  apply Subtype.ext
  rw [map_nsmul]
  change n • (A.E.torus.fixedPartCharacters (P.restrictFixedForm φ)).val = _
  rw [P.restrictFixedForm_val, P.restrictFixedForm_val, ← A.E.torus.geometricRestriction_twistSum, hχ]
  rfl

variable (p : EllipticPoint hG θ) (R : Kappa.Resolution p)
  (e : rationalCharacters A.E.torus.fixedPart.toGrp ≃+ rationalCharacters R.toralPart.toGrp)
  (he : ∀ χ, e (characterRestrict (CommGroupScheme.groupHom A.E.torus.fixedPartι ≫
    A.E.torus.R.t) (innerEquiv D hG χ)) =
      characterRestrict R.toralPartι (characterRestrict (stableι hG θ p.val) χ))

include P hx e he in
theorem bijective_toralPart : Function.Bijective (characterRestrict R.toralPartι) := by
  let C := resolutionCover hG θ p.val R
  refine ⟨C.injective, ?_⟩
  intro ψ
  obtain ⟨ξ,rfl⟩ := e.surjective ψ
  obtain ⟨n,hn,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp P.matrixTwist.twist_finite
  obtain ⟨χ,hχ⟩ := P.nsmul_fixedPart D hG hx n hp ξ
  apply C.mem_range_of_nsmul hn (e ξ)
  rw [← map_nsmul, hχ, he]
  exact ⟨_,rfl⟩

/-- The elliptic period restriction from a compatible comparison at the
level of the two toral kernels. -/
def formRestrictionOfKernels : P.FormRestriction (P.pairing D hG hx) p :=
  let f := AddEquiv.ofBijective (characterRestrict R.toralPartι)
    (P.bijective_toralPart D hG hx p R e he)
  P.formRestrictionOfEquiv D hG hx p (e.trans f.symm) fun χ => by
    rw [AddEquiv.trans_apply, he]
    exact f.symm_apply_apply _

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
