import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.Stabilization.TwistedElliptic.SpecialObstruction

/-! # Recovering the infinite endpoints from geometric transporters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Adelic

/-- Specialize just the adelic factor at an infinite place. -/
def infiniteProjection (w : NumberField.InfinitePlace F) :
    GeomAdeles F →ₐ[AlgebraicClosure F] AlgebraicClosure F ⊗[F] w.Completion :=
  Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure F) (AlgebraicClosure F))
    (adeleProjection F (.inl w))

/-- Specialization of a geometric adelic point without choosing an embedding of `F̄`. -/
def atInfinity (G : GroupScheme (Spec (CommRingCat.of F))) (w : NumberField.InfinitePlace F) :
    WidePoints G →* Lie.AffinePoints G (AlgebraicClosure F ⊗[F] w.Completion) :=
  Lie.affineMap G ((infiniteProjection w).restrictScalars F)

theorem atInfinity_wideMap (f : G ⟶ H) (w : NumberField.InfinitePlace F) (x : WidePoints G) :
    atInfinity H w (wideMap f x) = atInfinity G w x ≫ f.hom.hom :=
  (Category.assoc _ x f.hom.hom).symm

theorem atInfinity_extend (w : NumberField.InfinitePlace F) (δ : AdelicGroupPoints F G) :
    atInfinity G w (extend G δ) =
      Lie.affineMap G Algebra.TensorProduct.includeRight
        (AdelicGroupPoints.atInfinitePlace F G w δ) := by
  let r : w.Completion →ₐ[F] AlgebraicClosure F ⊗[F] w.Completion :=
    Algebra.TensorProduct.includeRight
  have e : AdelicGroupPoints.atInfinitePlace F G w δ =
      Lie.affineMap G (adeleProjection F (.inl w)) δ := rfl
  rw [e]
  unfold atInfinity extend
  rw [← Lie.affineMap_comp]
  refine Eq.trans ?_ (Lie.affineMap_comp G (adeleProjection F (.inl w)) r δ)
  exact congrArg (fun f : 𝔸[F] →ₐ[F] AlgebraicClosure F ⊗[F] w.Completion => Lie.affineMap G f δ)
    (Algebra.TensorProduct.map_restrictScalars_comp_includeRight
      (AlgHom.id (AlgebraicClosure F) (AlgebraicClosure F)) (adeleProjection F (.inl w)))

end Adelic

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

theorem atInfinity_psiAdelic_inj (w : NumberField.InfinitePlace F) (a b : WidePoints G)
    (h : atInfinity L.group w (D.psiAdelic a) = atInfinity L.group w (D.psiAdelic b)) :
    atInfinity G w a = atInfinity G w b := by
  let e := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  let f := infiniteProjection w
  unfold atInfinity at h
  rw [psiAdelic_apply, psiAdelic_apply, ← Lie.affineBaseChangeEquiv_naturality,
    ← Lie.affineBaseChangeEquiv_naturality] at h
  have h' := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group
    (AlgebraicClosure F ⊗[F] w.Completion)).injective h
  have eq (x : WidePoints G) : Lie.affineMap (overClosure L.group) f
      (e.symm x ≫ D.groupIso.hom.hom.hom) ≫ D.groupIso.inv.hom.hom =
      Lie.affineMap (overClosure G) f (e.symm x) := by
    have hi : D.groupIso.hom.hom.hom ≫ D.groupIso.inv.hom.hom = 𝟙 _ :=
      congrArg (fun g => g.hom.hom) D.groupIso.hom_inv_id
    rw [Lie.affineMap_apply, Category.assoc, Category.assoc, hi, Category.comp_id]
    rfl
  have he := (eq a).symm.trans ((congrArg (· ≫ D.groupIso.inv.hom.hom) h').trans (eq b))
  apply_fun Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G
    (AlgebraicClosure F ⊗[F] w.Completion) at he
  unfold e at he
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_naturality,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at he
  exact he

theorem atInfinitePlace_eq_of_phiAdelic (hG : IsConnectedReductive G)
    (w : NumberField.InfinitePlace F) {δ δ' : AdelicGroupPoints F G}
    (h : atInfinity L.group w (D.phiAdelic δ) = atInfinity L.group w (D.phiAdelic δ')) :
    AdelicGroupPoints.atInfinitePlace F G w δ = AdelicGroupPoints.atInfinitePlace F G w δ' := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rw [phiAdelic_eq, phiAdelic_eq, map_mul, map_mul] at h
  have he := D.atInfinity_psiAdelic_inj w _ _ (mul_right_cancel h)
  rw [atInfinity_extend, atInfinity_extend] at he
  exact CocharacterDatum.affineMap_injective (G := G) _
    (Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective) he

end TwistedInnerForm

/-- Agreement of geometric transporters at `w` forces agreement of their original
adelic endpoints there. -/
theorem Enlargement.endpoint_eq_at_infinity (hG : IsConnectedReductive G)
    {P : Enlargement M R} {D : TwistedInnerForm θ L} {x y : WidePoints P.H}
    {δ δ' : AdelicGroupPoints F G} (hx : P.IsTransporter D δ x) (hy : P.IsTransporter D δ' y)
    (w : NumberField.InfinitePlace F) (h : atInfinity P.H w x = atInfinity P.H w y) :
    AdelicGroupPoints.atInfinitePlace F G w δ = AdelicGroupPoints.atInfinitePlace F G w δ' := by
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  have e := congrArg (atInfinity P.H w) (hx.1.trans hy.1.symm)
  simp only [map_mul, map_inv, atInfinity_wideMap, h] at e
  exact D.atInfinitePlace_eq_of_phiAdelic hG w
    ((cancel_mono P.j.hom.hom).mp (mul_left_cancel (mul_right_cancel e)))

end Langlands.Stabilization.TwistedElliptic
