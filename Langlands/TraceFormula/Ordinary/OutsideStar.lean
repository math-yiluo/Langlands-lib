import Langlands.TraceFormula.Ordinary.OutsideAdjointChamber

/-! # Conjugate transpose and opposite adjoint weights -/

noncomputable section
set_option autoImplicit false
open Classical Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters
open scoped ComplexConjugate Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint

section Determinant
variable {U T : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

omit [FiniteDimensional ℂ T] in
private theorem det_star (e : U ≃ₗ⋆[ℂ] T) (A : Module.End ℂ U) (B : Module.End ℂ T)
    (h : ∀ x, B (e x) = e (A x)) : B.det = conj A.det := by
  let b := Module.finBasis ℂ U
  let c : T ≃ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    (e.symm.trans b.equivFun).trans (starLinearEquiv ℂ)
  let d := Module.Basis.ofEquivFun c
  have hd (j) : d j = e (b j) := by
    apply c.injective
    funext i
    rw [← Module.Basis.ofEquivFun_repr_apply]
    change d.repr (d j) i = star (b.equivFun (e.symm (e (b j))) i)
    rw [e.symm_apply_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self,
      Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix d, ← LinearMap.det_toMatrix b, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix_apply, hd, h, RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply]
  change star (b.equivFun (e.symm (e (A (b j)))) i) = _
  rw [e.symm_apply_apply, Module.Basis.equivFun_apply]
  rfl

theorem euler_star (e : U ≃ₗ⋆[ℂ] T) (A : Module.End ℂ U) (B : Module.End ℂ T)
    (h : ∀ x, B (e x) = e (A x)) (z : ℂ) :
    (eulerPolynomial B).eval (conj z) = conj ((eulerPolynomial A).eval z) := by
  rw [eulerPolynomial_eval, eulerPolynomial_eval]
  exact det_star e _ _ fun x => by simp [h, e.map_smulₛₗ]

end Determinant

variable {n : ℕ} {W : Type*} [Group W] {R : TwistedMatrixLGroup W}

theorem ad_star (g : ComplexGL n) (X : Mat n) :
    matrixAd (star g)⁻¹ (star X) = star (matrixAd g X) := by
  change ((star g)⁻¹).val * (star X * (((star g)⁻¹)⁻¹).val) = star (g.val * (X * (g⁻¹).val))
  rw [inv_inv, Units.coe_star_inv, Units.coe_star, star_mul, star_mul, mul_assoc]

/-- The same ambient group with the inverse central character. -/
def inverseTest (A : AdjointTest R) : AdjointTest R where
  G := A.G
  inc := A.inc
  twist := A.twist
  normal := A.normal
  α := A.α⁻¹
  onto := by
    intro y
    obtain ⟨z, hz⟩ := A.onto y⁻¹
    exact ⟨z, by change (A.α z)⁻¹ = y; rw [hz, inv_inv]⟩

/-- Compatibility of a matrix realization and its weight with conjugate transpose. -/
def StarCompatible (A : AdjointTest R) : Prop :=
  (∀ g ∈ A.G, star g ∈ A.G) ∧
  ∀ z : twistFixed R, ∃ w : twistFixed R,
    (star w.val)⁻¹ = z.val ∧ conj (A.α w : ℂ) = ((A.α z)⁻¹ : ℂˣ).val

variable {A : AdjointTest R}

theorem StarCompatible.inverse (h : StarCompatible A) : StarCompatible (inverseTest A) := by
  refine ⟨h.1, fun z => ?_⟩
  obtain ⟨w, hw, he⟩ := h.2 z
  refine ⟨w, hw, ?_⟩
  change conj ((A.α w)⁻¹ : ℂˣ).val = (((A.α z)⁻¹)⁻¹ : ℂˣ).val
  rw [Units.val_inv_eq_inv_val, map_inv₀, he, Units.val_inv_eq_inv_val, inv_inv, inv_inv]

theorem StarCompatible.mem_space (h : StarCompatible A) {X : Mat R.n} (hx : X ∈ A.space) :
    star X ∈ (inverseTest A).space := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun z => Module.End.mem_eigenspace_iff.mpr ?_⟩
  · obtain ⟨c, hc, h0, hd⟩ := hx.1
    refine ⟨fun t => star (c (conj t)), fun t => h.1 _ (hc _), by simp [h0], ?_⟩
    let s : Mat R.n →ₗ[ℝ] Mat R.n :=
      { toFun := star
        map_add' := star_add
        map_smul' := by intro c x; simp [star_smul] }
    have cs : ContinuousStar (Mat R.n) := ⟨s.continuous_of_finiteDimensional⟩
    have hs := @HasDerivAt.star_conj ℂ _ _ (Mat R.n) _ _ _ _ cs _ _ _ _ hd
    rw [map_zero] at hs
    exact hs
  · obtain ⟨w, hw, he⟩ := h.2 z
    have heig := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx.2 w)
    rw [← hw, ad_star, heig, star_smul, ← starRingEnd_apply, he]
    rfl

def starEquiv (h : StarCompatible A) : A.space ≃ₗ⋆[ℂ] (inverseTest A).space where
  toFun X := ⟨star X.val, h.mem_space X.property⟩
  invFun Y := ⟨star Y.val, h.inverse.mem_space Y.property⟩
  left_inv X := Subtype.ext (star_star X.val)
  right_inv Y := Subtype.ext (star_star Y.val)
  map_add' X Y := Subtype.ext (star_add X.val Y.val)
  map_smul' z X := Subtype.ext (star_smul z X.val)

/-- The unramified class is fixed by inverse conjugate transpose up to dual
conjugacy. This condition does not require its eigenvalues to have norm one. -/
def UnitaryClass (R : TwistedMatrixLGroup W) (g : ComplexGL R.n) : Prop :=
  ∃ u : R.dual, u.val * (star g)⁻¹ = g * u.val

theorem StarCompatible.euler (h : StarCompatible A) {w : W} {g : ComplexGL R.n}
    (hg : (g,w) ∈ R.group) (hu : UnitaryClass R g) (z : ℂ) :
    (eulerPolynomial (action (inverseTest A) g hg)).eval (conj z) =
      conj ((eulerPolynomial (action A g hg)).eval z) := by
  obtain ⟨u, hu⟩ := hu
  refine euler_star ((starEquiv h).trans (basisChange (inverseTest A) u)) _ _ (fun X => ?_) z
  apply Subtype.ext
  change matrixAd g (matrixAd u.val (star X.val)) = matrixAd u.val (star (matrixAd g X.val))
  rw [← ad_star, ← ad_mul, ← ad_mul, hu]

end Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint
