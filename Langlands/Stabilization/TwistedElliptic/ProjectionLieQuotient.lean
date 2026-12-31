import Langlands.Stabilization.TwistedElliptic.SpecialProjectionCharts
import Langlands.Stabilization.TwistedElliptic.ProjectionFrame
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.GroupScheme.Rational.CrossTorusLieTransport

/-! # Transverse tangent bases for a central projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Linear

variable {K U V W : Type*} [Field K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W] {k d : ℕ}

/-- Restrict a linear projection to the last `d` coordinates of a frame. -/
def TraceDensity.transverseProjection (k d : ℕ) (p : V →ₗ[K] W)
    (t : (Fin (k + d) → K) ≃ₗ[K] V) : (Fin d → K) →ₗ[K] W :=
  (p.comp ((splitParameters K k d).symm.trans t).toLinearMap).comp
    (LinearMap.inr K (Fin k → K) (Fin d → K))

/-- Project the transverse part of a linear coordinate system whose first
coordinates parametrize the whole kernel. -/
theorem TraceDensity.exists_transverse_equiv (i : U →ₗ[K] V) (p : V →ₗ[K] W)
    (s : (Fin k → K) ≃ₗ[K] U) (t : (Fin (k + d) → K) ≃ₗ[K] V)
    (hex : ∀ v, p v = 0 ↔ ∃ u, i u = v) (hp : Function.Surjective p)
    (ht : ∀ a, t ((splitParameters K k d).symm (a, 0)) = i (s a)) :
    ∃ e : (Fin d → K) ≃ₗ[K] W, ∀ v, p (t v) = e (splitParameters K k d v).2 := by
  let f := (splitParameters K k d).symm.trans t
  let L := transverseProjection k d p t
  have h (v) : p (t v) = L (splitParameters K k d v).2 := by
    let x := splitParameters K k d v
    have hx : t v = f (x.1, 0) + f (0, x.2) := by
      rw [← map_add]
      simp [f, x]
    rw [hx, map_add, (hex (f (x.1, 0))).mpr ⟨s x.1, (ht _).symm⟩, zero_add]
    rfl
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨u, hu⟩ := (hex (f (0, v))).mp hv
    obtain ⟨a, rfl⟩ := s.surjective u
    have he : f (a, 0) = f (0, v) := (ht a).trans hu
    exact (congrArg Prod.snd (f.injective he)).symm
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨v, rfl⟩ := hp w
    obtain ⟨v, rfl⟩ := t.surjective v
    exact ⟨_, (h v).symm⟩
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs⟩, h⟩

end Linear

variable {F : Type u} [Field F] {K : Type u} [NontriviallyNormedField K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of F))} {i : U.toGrp ⟶ G} {p : G ⟶ H}

local instance (priority := high) quotientAdditiveKernel {A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom A.X.hom] {R : Type u} [CommRing R] [Algebra F R] :
    AddCommMonoid (Additive (lieKernel A R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup A)).toAddCommMonoid

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom U.toGrp.X.hom]

theorem CentralSequence.lie_exact (h : CentralSequence i p) (v : Additive (lieKernel G K)) :
    Lie.targetMapLinear p K v = 0 ↔ ∃ u, Lie.targetMapLinear i K u = v := by
  have : Mono i.hom.hom := h.1.mono_overHom
  let A := CommAlgCat.of F (DualNumber K)
  constructor
  · intro hv
    have hv' : v.toMul.val ∈ (G.affinePointsTarget p A).ker :=
      congrArg (fun x : Additive (lieKernel H K) => x.toMul.val) hv
    rw [← h.points_exact] at hv'
    obtain ⟨y, hy⟩ := hv'
    have hy' : y ≫ i.hom.hom = v.toMul.val := hy
    refine ⟨Additive.ofMul ⟨y, mem_lieKernel_of_comp i y ?_⟩, ?_⟩
    · rw [hy']; exact v.toMul.property
    · exact Additive.toMul.injective (Subtype.ext hy')
  · rintro ⟨u, rfl⟩
    exact Additive.toMul.injective (Subtype.ext (h.points_kernel A u.toMul.val))

omit [IsAffineHom U.toGrp.X.hom] in
theorem CentralSequence.lie_surjective (h : CentralSequence i p) (hU : IsTorus U.toGrp)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) :
    Function.Surjective (Lie.targetMapLinear p K) := by
  have := hG.smooth
  have := hH.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact p.hom.hom.left := inferInstance
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨h.1.mono_overHom, rfl⟩
  exact Lie.targetMapLinear_surjective_of_smooth p K
    (h.2.2.smooth_of_smooth_kernel hrep hU.isConnectedReductive_of_fieldSplitting.smooth)

variable {k d m : ℕ}

/-- The transverse matrices of the pulled-back representation are evaluated
on a basis of the quotient Lie algebra. In particular the Gram determinant
is nonzero for a representation with nondegenerate tangent trace. -/
theorem CentralSequence.quotient_gram (h : CentralSequence i p) (hU : IsTorus U.toGrp)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (s : (Fin k → K) ≃ₗ[K] Additive (lieKernel U.toGrp K))
    (t : (Fin (k + d) → K) ≃ₗ[K] Additive (lieKernel G K))
    (ht : ∀ a, t ((splitParameters K k d).symm (a, 0)) = Lie.targetMapLinear i K (s a))
    (ρ : MatrixRepresentation H (Fin m)) (hρ : (tangentTrace ρ K).Nondegenerate)
    (X : Fin d → Matrix (Fin m) (Fin m) K)
    (hx : ∀ j, X j = (ρ.restrict p).kernelDifferential K
      (t (Pi.single (finSumFinEquiv (Sum.inr j)) 1))) :
    (gramOf X).det ≠ 0 ∧ Nonempty (Module.Basis (Fin d) K (Additive (lieKernel H K))) := by
  obtain ⟨e, he⟩ := exists_transverse_equiv _ _ s t h.lie_exact (h.lie_surjective hU hG hH) ht
  let b := (Pi.basisFun K (Fin d)).map e
  have hb : X = fun j => ρ.kernelDifferential K (b j) := by
    funext j
    rw [hx]
    let v : Fin (k + d) → K := Pi.single (finSumFinEquiv (Sum.inr j) : Fin (k + d)) (1 : K)
    have hv : Lie.targetMapLinear p K (t v) = b j := by
      rw [he, Module.Basis.map_apply, Pi.basisFun_apply]
      dsimp only [v]
      rw [splitParameters_inr]
    exact (ρ.tangentMatrix_restrict p (t v).toMul).trans (congrArg (ρ.kernelDifferential K) hv)
  rw [hb]
  exact ⟨(tangentTrace_det_iff ρ K b).mp hρ, ⟨b⟩⟩

omit [IsAffineHom U.toGrp.X.hom] in
/-- Use a geometric isomorphism to compare the parameter dimension of the
reference subgroup with that of the projected rational image. -/
theorem TraceDensity.dim_of_geometric (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : overClosure G ≅ overClosure H)
    (a : Module.Basis (Fin d) K (Additive (lieKernel G K)))
    (b : Module.Basis (Fin m) K (Additive (lieKernel H K))) : d = m := by
  let E := AlgebraicClosure F
  have := hG.smooth
  have := hH.smooth
  have : IsAffineHom (overClosure G).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd G.X.hom (toAlgebraicClosure F)))
  have : IsAffineHom (overClosure H).X.hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.snd H.X.hom (toAlgebraicClosure F)))
  let : AddCommMonoid (Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F E)).obj G) E)) :=
    (@Additive.addCommGroup _ (lieKernelCommGroup (overClosure G))).toAddCommMonoid
  let : AddCommMonoid (Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F E)).obj H) E)) :=
    (@Additive.addCommGroup _ (lieKernelCommGroup (overClosure H))).toAddCommMonoid
  let u := Lie.kernelBaseChangeLinearEquiv F E G E
  let v := Lie.kernelBaseChangeLinearEquiv F E H E
  let t := Lie.targetEquiv e E
  let A := Module.finBasis F (Additive (lieKernel G F))
  let B := Module.finBasis F (Additive (lieKernel H F))
  have hg := Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis G K A)
  have hh := Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis H K B)
  rw [Module.finrank_eq_card_basis a, Fintype.card_fin] at hg
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hh
  have ht := u.finrank_eq.symm.trans (t.finrank_eq.trans v.finrank_eq)
  rw [Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis G E A),
    Module.finrank_eq_card_basis (Lie.kernelBaseChangeBasis H E B)] at ht
  exact hg.trans (ht.trans hh.symm)

end Langlands.Stabilization.TwistedElliptic
