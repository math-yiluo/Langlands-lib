import Langlands.Stabilization.TwistedElliptic.AdelicReductiveFiber
import Langlands.Stabilization.TwistedElliptic.SpecialAdelicCentralizer
import Langlands.Stabilization.TwistedElliptic.OrbitalSignExistence

/-! # Almost everywhere triviality of the finite signs of special endpoints -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisPointComparison OrbitalSign

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace SpecialEndpoint

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {δ : AdelicGroupPoints F G} {x : WidePoints P.H}
  [IsAffineHom G.X.hom]
  {N : GroupScheme (Spec (CommRingCat.of 𝔸[F]))}
  {i : N ⟶ (fixed θ (U := adelicSpec F) δ).group}
  [GeometricallyConnected N.X.hom]

/-- Every field fibre of the relative identity component is the ordinary
neutral twisted centralizer of the projected point. -/
theorem fiber_neutral (hG : IsConnectedReductive G) (hx : P.IsTransporter D δ x)
    (hi : IsRelativeIdentityComponent _ i) {K : Type u} [Field K] [Algebra F K] [CharZero K]
    (φ : 𝔸[F] →ₐ[F] K) :
    Nonempty ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj N ≅
      neutral ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ))
        (hG.baseChange_fieldPoint (baseMap F K))) := by
  let b := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let a : Over.mk (baseMap F K) ⟶ adelicSpec F :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom φ).op
  let C := fixed θ (U := adelicSpec F) δ
  have : IsAffineHom ((GroupScheme.baseChange (adelicSpec F).hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom _ hG.isAffineHom
  have ha : IsAffineHom C.group.X.hom := C.closed.isAffineHom
  have : IsAffineHom ((GroupScheme.baseChange b).obj C.group).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ b ha
  have : Smooth ((GroupScheme.baseChange b).obj C.group).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) _ b (affineNeutral_fixed hG hx).1
  have : GeometricallyConnected ((GroupScheme.baseChange b).obj N).X.hom :=
    MorphismProperty.pullback_snd (P := @GeometricallyConnected) N.X.hom b inferInstance
  obtain ⟨e⟩ := fixed_baseChange θ a δ
  obtain ⟨f⟩ := fixed_field (θ := θ) hG (Lie.affineMap G φ δ)
  exact ⟨(hi.baseChange b).identityComponentIso ≪≫ IdentityComponent.mapIso (e ≪≫ f)⟩

/-- Reductivity on all geometric fibres, including those away from the given
completion maps, follows from the field-valued quasi-semisimplicity criterion. -/
theorem reductive_neutral (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hx : P.IsTransporter D δ x) (hi : IsRelativeIdentityComponent _ i)
    (hs : Smooth N.X.hom) : IsReductive N := by
  refine ⟨hs, (affineNeutral_fixed hG hx).2 hi, ?_⟩
  intro s
  let A := Spec (CommRingCat.of 𝔸[F])
  let K := AlgebraicClosure (A.residueField s)
  let b := GroupScheme.geometricPoint A s
  let f : 𝔸[F] →+* K := (Spec.preimage b).hom
  let : Algebra F K := (f.comp (algebraMap F 𝔸[F])).toAlgebra
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let φ : 𝔸[F] →ₐ[F] K := ⟨f, fun _ => rfl⟩
  have he : Spec.map (CommRingCat.ofHom φ.toRingHom) = b := Spec.map_preimage b
  obtain ⟨e⟩ := fiber_neutral hG hx hi φ
  rw [he] at e
  have hr := neutralReductive (hG.baseChange_fieldPoint (baseMap F K)) _ _
    (projected_quasiSemisimple hG hq hx φ)
  exact (hr.of_iso e).isPseudoReductive

end SpecialEndpoint

open SpecialEndpoint

/-- The nonarchimedean signs of every special adelic endpoint are trivial
outside a finite set of places. -/
theorem specialSignSupport : SpecialSignSupportStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq _ _ hD a
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  have ht := (((hD.2.2 a).2 x hx).1 (P.endpoint D a)).mpr rfl
  let := hG.isAffineHom
  let C := fixed θ (U := adelicSpec F) (P.endpoint D a)
  obtain ⟨N, i, hi, hs, _⟩ := RelativeIdentityComponent.smoothStructure.1 _ C.group
    (affineNeutral_fixed hG ht).1
  have hn := reductive_neutral hG hq ht hi hs
  apply eventually_cofinite.mp
  filter_upwards [Adelic.eventually_isQuasiSplit N hn] with v hv
  let : CharZero (FiniteCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
  obtain ⟨e⟩ := fiber_neutral (K := FiniteCompletion F v) hG ht hi (adeleProjection F (.inr v))
  have hqs := IsQuasiSplit.of_iso e.symm hv
  have hp := projected_quasiSemisimple (K := FiniteCompletion F v) hG hq ht
    (adeleProjection F (.inr v))
  obtain ⟨Q⟩ := quasiSplitInnerFormExistence _ _ hqs.isConnectedReductive
  exact ⟨hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v)), hp,
    hqs.isConnectedReductive, Q, (kottwitzRankSign_of_quasiSplit Q hqs).symm⟩

end Langlands.Stabilization.TwistedElliptic
