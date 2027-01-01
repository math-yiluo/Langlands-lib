import Langlands.Stabilization.TwistedElliptic.ProjectionIntertwining
import Langlands.Stabilization.TwistedElliptic.ProjectionRationalChart

/-! # Constructing simultaneous charts over a common local field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {K : Type u} [NontriviallyNormedField K] {n m : ℕ}
  {B D B' D' : Type v} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D]
  [Group B'] [TopologicalSpace B'] [Group D'] [TopologicalSpace D']
  {S : Subgroup B} {T : Subgroup D} {S' : Subgroup B'} {T' R : Subgroup D'}

/-- Product and quotient charts in two projections sharing the same kernel parameters,
with a third reference chart of the quotient dimension. -/
structure CommonProjectionCharts {W : Type*} [Group W] [TopologicalSpace W]
    (i : W →* S) (j : W →* T) (p : S →* S') (q : T →* T') (R : Subgroup D')
    (M : B → Matrix (Fin n) (Fin n) K) (N : D → Matrix (Fin n) (Fin n) K)
    (M' : B' → Matrix (Fin m) (Fin m) K) (N' : D' → Matrix (Fin m) (Fin m) K) where
  k : ℕ
  d : ℕ
  kernel : (Fin k → K) → W
  origin : kernel 0 = 1
  regular : OpenOnBall kernel
  lift : (Fin d → K) → S
  sectionI : (Fin d → K) → T
  total : Chart S M (k + d)
  stable : Chart T N (k + d)
  quotient : Chart S' M' d
  reference : Chart R N' d
  image : Chart T' N' d
  total_eq : ∀ v, total.param v = i (kernel (splitParameters K k d v).1) *
    lift (splitParameters K k d v).2
  stable_eq : ∀ v, stable.param v = j (kernel (splitParameters K k d v).1) *
    sectionI (splitParameters K k d v).2
  quotient_eq : ∀ v, quotient.param v = p (lift v)
  image_eq : ∀ v, image.param v = q (sectionI v)
  stable_det : stable.RegularGram
  reference_det : reference.RegularGram
  image_det : image.RegularGram
  changeBasis : ∃ (E : Type u) (_ : CommRing E) (_ : Algebra K E) (_ : Nontrivial E)
    (A : Matrix (Fin k) (Fin d) E) (L : Matrix (Fin d) (Fin d) E),
    IsUnit L.det ∧ RelatedBy (kernelBlock A L) total.tangent stable.tangent ∧
      RelatedBy L quotient.tangent image.tangent

variable {F : Type u} [Field F] [CharZero F] [Algebra F K] [CompleteSpace K]
  {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J.X.hom] [IsAffine J.X.left]
  {G H I : GroupScheme (Spec (CommRingCat.of F))} {U : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom I.X.hom]
  [IsAffineHom U.toGrp.X.hom] [IsAffine U.toGrp.X.left]
  {l : U.toGrp ⟶ G} {π : G ⟶ H}
  [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom]
  [IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.left]
  [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj I).X.hom]
  [IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj I).X.left]
  {E : Type u} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
  {X Y X' Y' : Type*} [Group X] [Group Y] [Group X'] [Group Y']
  {i : Lie.AffinePoints U.toGrp K →* X} {j : Lie.AffinePoints U.toGrp K →* X'}
  {p : X →* Y} {q : X' →* Y'} {s : S →* X} {t : T →* X'} {s' : S' →* Y} {t' : T' →* Y'}
  [IsTopologicalGroup B] [IsTopologicalGroup D]
  {M : B → Matrix (Fin n) (Fin n) K} {N : D → Matrix (Fin n) (Fin n) K}
  {M' : B' → Matrix (Fin m) (Fin m) K} {N' : D' → Matrix (Fin m) (Fin m) K}
  {P : B → Matrix (Fin m) (Fin m) K} {Q : D → Matrix (Fin m) (Fin m) K}
  {f : Lie.AffinePoints J K ≃ₜ* S}
  {g : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) K ≃ₜ* T}
  {w : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj I) K ≃ₜ* R}
  {ρ : MatrixRepresentation J (Fin n)} {σ : MatrixRepresentation J (Fin m)}
  {τ : MatrixRepresentation G (Fin n)} {δ : MatrixRepresentation H (Fin m)}
  {ξ : MatrixRepresentation U.toGrp (Fin n)} {ν : MatrixRepresentation I (Fin m)}

theorem exists_commonProjectionCharts (a : RestrictedProjection i p s s')
    (z : RestrictedProjection j q t t') (hJ : Smooth J.X.hom) (h : CentralSequence l π)
    (hU : IsTorus U.toGrp) (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hI : IsConnectedReductive I) (e : overClosure H ≅ overClosure I)
    (hξ : IsClosedSubgroup ξ) (hτ : IsClosedSubgroup τ) (hδ : IsClosedSubgroup δ)
    (hν : IsClosedSubgroup ν) (hm : Realizes f M ρ) (hp : Realizes f P σ)
    (hn : Realizes g N (τ.pullAlong (algebraBaseMap F K)))
    (hq : Realizes g Q ((δ.restrict π).pullAlong (algebraBaseMap F K)))
    (hr : Realizes w N' (ν.pullAlong (algebraBaseMap F K)))
    (ha : ∀ x, M (a.incl x).val = (ξ.affineMatrix (CommAlgCat.of F K) x).val)
    (hz : ∀ x, N (z.incl x).val = ((τ.restrict l).affineMatrix (CommAlgCat.of F K) x).val)
    (ha' : ∀ x : S, P x.val = M' (a.proj x).val)
    (hz' : ∀ x : T, Q x.val = N' (z.proj x).val)
    (v : ProjectionIntertwining E ρ (τ.pullAlong (algebraBaseMap F K)) σ
      ((δ.restrict π).pullAlong (algebraBaseMap F K)) ξ (τ.restrict l)) :
    Nonempty (CommonProjectionCharts a.incl z.incl a.proj z.proj R M N M' N') := by
  have := hG.smooth
  have hG' : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  have hU' := hU.isConnectedReductive_of_fieldSplitting.smooth
  obtain ⟨k, ⟨u⟩⟩ := exists_regularParameters U.toGrp K hU'
  obtain ⟨r, ⟨c⟩⟩ := exists_regularParameters J K hJ
  obtain ⟨r', ⟨y⟩⟩ := exists_regularParameters _ K hG'
  have er := c.dim_eq y v.equiv
  subst r'
  have hτ' := tangentTrace_pullAlong_nondegenerate τ K hG hτ
  have hc := v.source_gram c y hm hn hτ'
  have hy := hn.gram_ne_zero y hτ'
  obtain ⟨d, ⟨A⟩⟩ := u.exists_projectionPair ξ a _ (c.chartOf σ f P hp.2.2)
    hξ.mono_overHom ha hc hm.1 hm.2.1 rfl ha'
  obtain ⟨d', ⟨Z⟩⟩ := u.exists_projectionPair (τ.restrict l) z _
    (y.chartOf _ g Q hq.2.2) (h.1.comp hτ).mono_overHom hz hy hn.1 hn.2.1 rfl hz'
  have ed : d = d' := Nat.add_left_cancel (A.dim.trans Z.dim.symm)
  subst d'
  obtain ⟨himg, ⟨b⟩⟩ := y.projected_gram u hn hq Z h hU hG hH hτ hδ
  obtain ⟨ref, href⟩ := exists_reference_chart hI hH e hν hr b
  obtain ⟨L, W, hW, h₁, h₂⟩ := v.block c y hm hn u hp hq A Z (pullAlong_injective hτ E)
  exact ⟨k, d, u.param, u.origin, ⟨u.radius, u.positive, u.chart⟩, A.lift, Z.lift,
    A.total, Z.total, A.image, ref, Z.image, A.total_eq, Z.total_eq, A.image_eq, Z.image_eq,
    y.gram_frame Z.coord hn Z.total Z.total_deriv hτ', href, himg,
    E, inferInstance, inferInstance, inferInstance, L, W, hW, h₁, h₂⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity
