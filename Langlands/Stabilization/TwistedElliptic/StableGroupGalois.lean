import Langlands.Stabilization.TwistedElliptic.StableGroupTorus
import Langlands.GroupScheme.Rational.RootSubgroupGaloisTransport

/-! # Galois conjugation of the stable centralizer at a geometric point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer GaloisPointComparison
open StableGroupTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableGroupGalois

/-- Descent of points is natural in the test object. -/
theorem descentPoint_naturality {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    (G : GroupScheme B) {T T' : Over S} (f : T' ⟶ T)
    (y : T ⟶ ((GroupScheme.baseChange b).obj G).X) :
    descentPoint b a ha G T' (f ≫ y) = (Over.map a).map f ≫ descentPoint b a ha G T y := by
  apply (baseChangePointsEquiv b G ((Over.map a).obj T')).injective
  rw [baseChangePointsEquiv_descentPoint, baseChangePointsEquiv_naturality,
    baseChangePointsEquiv_naturality, baseChangePointsEquiv_descentPoint,
    ← Category.assoc, ← Category.assoc]
  congr 1

theorem descentPoint_one {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    (G : GroupScheme B) (T : Over S) : descentPoint b a ha G T 1 = 1 := by
  have h := descentPoint_mul b a ha G T 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

/-- The descent of a constant point along `Spec σ` is the constant point of its
conjugate by `σ⁻¹`. -/
theorem descentPoint_constantPoint (σ : K ≃ₐ[k] K) (q : rationalPoints (baseChanged k K G))
    (T : Over (Spec (CommRingCat.of K))) :
    descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G T
        ((baseChanged k K G).constantPoint (rationalConjugate k K G σ q) T) =
      (baseChanged k K G).constantPoint q ((Over.map (galoisBaseMap k K σ)).obj T) := by
  unfold GroupScheme.constantPoint
  rw [descentPoint_naturality, descentPoint_rationalConjugate, ← Category.assoc]
  congr 1

/-- Descent along `Spec σ` carries the centralizer of `σ q` to the centralizer of `q`. -/
theorem descentPoint_mem_fixed (σ : K ≃ₐ[k] K) (q : rationalPoints (baseChanged k K G))
    {T : Over (Spec (CommRingCat.of K))} {y : T ⟶ (baseChanged k K G).X}
    (hy : y ∈ (endomorphismFixedSubgroup
      (adjointAt (Iso.refl _) (rationalConjugate k K G σ q)).hom).carrier T) :
    descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G T y ∈
      (endomorphismFixedSubgroup (adjointAt (Iso.refl _) q).hom).carrier
        ((Over.map (galoisBaseMap k K σ)).obj T) := by
  rw [mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, Iso.refl_hom,
    Grp.id_hom_hom, Category.id_comp, comp_innerIso_hom] at hy ⊢
  rw [← descentPoint_constantPoint, ← descentPoint_inv, ← descentPoint_mul, ← descentPoint_mul, hy]

variable {k K} [CharZero K]

/-- Descent along `Spec σ` carries the neutral part at `σ q` to the neutral part at `q`. -/
theorem descentPoint_mem_neutral (hG : IsConnectedReductive (baseChanged k K G))
    (σ : K ≃ₐ[k] K) (q : rationalPoints (baseChanged k K G))
    {T : Over (Spec (CommRingCat.of K))} {x : T ⟶ (baseChanged k K G).X}
    (hx : x ∈ (neutral (full hG (Iso.refl _) (rationalConjugate k K G σ q)).hom).carrier T) :
    descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G T x ∈
      (neutral (full hG (Iso.refl _) q).hom).carrier ((Over.map (galoisBaseMap k K σ)).obj T) := by
  set C₁ := full hG (Iso.refl _) (rationalConjugate k K G σ q)
  set C₂ := full hG (Iso.refl _) q
  let a := galoisBaseMap k K σ
  let V := (identityComponent C₁.group).X
  let y : V ⟶ (baseChanged k K G).X := (identityComponentι C₁.group ≫ C₁.hom).hom.hom
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [descentPoint_naturality]
  apply SubgroupFunctor.comp_mem
  have hy : y ∈ (endomorphismFixedSubgroup
      (adjointAt (Iso.refl _) (rationalConjugate k K G σ q)).hom).carrier V := by
    rw [← C₁.represents.2]
    exact SubgroupFunctor.mem_range.mpr ⟨(identityComponentι C₁.group).hom.hom, by
      simp only [y, Grp.comp_hom_hom]⟩
  have hy' := descentPoint_mem_fixed k K σ q hy
  rw [← C₂.represents.2] at hy'
  obtain ⟨g, hg⟩ := SubgroupFunctor.mem_range.mp hy'
  let e : pt ⟶ (Over.map a).obj V :=
    (galoisIdentityTestIso k K σ).inv ≫ (Over.map a).map (1 : pt ⟶ V)
  have he : e ≫ g = 1 := by
    apply C₂.represents.1.right_cancellation
    rw [Category.assoc, hg, MonObj.one_comp, Category.assoc, ← descentPoint_naturality,
      MonObj.one_comp, descentPoint_one, MonObj.comp_one]
  have : ConnectedSpace ((Over.map a).obj V).left :=
    inferInstanceAs (ConnectedSpace (identityComponent C₁.group).X.left)
  obtain ⟨d, hd⟩ := StableGroupTorus.neutral_lift g e he
  refine SubgroupFunctor.mem_range.mpr ⟨d, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, hd, hg]

omit [CharZero K] in
/-- Coefficient conjugation preserves central rational points. -/
theorem rationalConjugate_mem_center (σ : K ≃ₐ[k] K) {c : rationalPoints (baseChanged k K G)}
    (hc : c ∈ (center (baseChanged k K G)).carrier pt) :
    rationalConjugate k K G σ c ∈ (center (baseChanged k K G)).carrier pt := by
  have h : SubgroupFunctor.galoisTransport k K G σ (center (baseChanged k K G)) =
      center (baseChanged k K G) := by
    rw [center_baseChange]
    exact SubgroupFunctor.descentTransport_baseChange _ _ _ _ _
  have h' := (rationalConjugate_mem_galoisTransport_iff k K G σ _ c).mpr hc
  rwa [h] at h'

/-- Coefficient conjugation carries the neutral part at `p` to the neutral part at `σ p`. -/
theorem rationalConjugate_mem_neutral (hG : IsConnectedReductive (baseChanged k K G))
    (σ : K ≃ₐ[k] K) {p x : rationalPoints (baseChanged k K G)}
    (hx : x ∈ (neutral (full hG (Iso.refl _) p).hom).carrier pt) :
    rationalConjugate k K G σ x ∈
      (neutral (full hG (Iso.refl _) (rationalConjugate k K G σ p)).hom).carrier pt := by
  have hp : p = rationalConjugate k K G σ⁻¹ (rationalConjugate k K G σ p) := by
    rw [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one]
  rw [hp] at hx
  have h := descentPoint_mem_neutral hG σ⁻¹ (rationalConjugate k K G σ p) hx
  have hx' : x ∈ (SubgroupFunctor.galoisTransport k K G σ⁻¹
      (neutral (full hG (Iso.refl _) (rationalConjugate k K G σ p)).hom)).carrier pt :=
    (SubgroupFunctor.mem_descentTransport_iff_descentPoint _ _ _ _ _).mpr h
  have hx'' : x = rationalConjugate k K G σ⁻¹ (rationalConjugate k K G σ x) := by
    rw [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one]
  rw [hx''] at hx'
  exact (rationalConjugate_mem_galoisTransport_iff k K G σ⁻¹ _ _).mp hx'

variable [IsAlgClosed K]

/-- Coefficient conjugation carries the stable centralizer at `p` to the stable
centralizer at `σ p`. -/
theorem rationalConjugate_mem_stablePoints (hG : IsConnectedReductive (baseChanged k K G))
    (σ : K ≃ₐ[k] K) {p x : rationalPoints (baseChanged k K G)}
    (hx : x ∈ stablePoints hG (Iso.refl _) p) :
    rationalConjugate k K G σ x ∈ stablePoints hG (Iso.refl _) (rationalConjugate k K G σ p) := by
  rw [stable_points_product] at hx ⊢
  obtain ⟨c, hc, d, hd, rfl⟩ := hx
  refine ⟨rationalConjugate k K G σ c, ?_, rationalConjugate k K G σ d,
    rationalConjugate_mem_neutral hG σ hd, (map_mul _ c d).symm⟩
  have hc' := rationalConjugate_mem_center σ hc.1
  refine ⟨hc', ?_⟩
  change _ ∈ (SubgroupFunctor.range
    (full hG (Iso.refl _) (rationalConjugate k K G σ p)).hom).carrier pt
  rw [(full hG (Iso.refl _) _).represents.2]
  change _ ≫ _ = _
  rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, Iso.refl_hom, Grp.id_hom_hom, Category.id_comp,
    comp_innerIso_hom, ← (commute_of_mem_center hc' _).eq, mul_inv_cancel_right]

end StableGroupGalois

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

omit [NumberField F] in
/-- Inverse geometric comparison is Galois-equivariant. -/
theorem geomEquiv_symm_smul (G : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) (x : Geom G) :
    (geomEquiv G).symm (σ • x) =
      rationalConjugate F (AlgebraicClosure F) G σ ((geomEquiv G).symm x) := by
  apply (geomEquiv G).injective
  rw [MulEquiv.apply_symm_apply]
  have h := baseChangeCoeffEquiv_rationalConjugate F (AlgebraicClosure F) G σ
    ((geomEquiv G).symm x)
  change _ = baseChangeCoeffEquiv F (AlgebraicClosure F) G _
  rw [h]
  change σ • x = σ • geomEquiv G ((geomEquiv G).symm x)
  rw [MulEquiv.apply_symm_apply]

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

/-- The Galois action carries stable centralizers to stable centralizers. -/
theorem smul_mem_stableGroup {p z : Geom A.M.group} (hz : z ∈ A.stableGroup p) (σ : Gal F) :
    σ • z ∈ A.stableGroup (σ • p) := by
  rw [mem_stableGroup_iff] at hz ⊢
  rw [geomEquiv_symm_smul, geomEquiv_symm_smul]
  exact StableGroupGalois.rationalConjugate_mem_stablePoints A.geomReductive σ hz

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
