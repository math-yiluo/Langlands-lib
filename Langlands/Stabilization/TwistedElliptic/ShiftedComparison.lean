import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.Stabilization.TwistedElliptic.TransportBijective

/-! # Comparing two torus resolutions by transports up to homotopy -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace CoeffComplex

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

namespace Transport

/-- Two transports intertwined by two cochain maps commute on degree-zero
hypercohomology, when the discrepancy of the two composites is the total
boundary of the one-cochain `σ ↦ Y σ z`. -/
theorem onH0_comm {D D' E E' : CoeffComplex Γ} (j : D.Map D') (j' : E.Map E')
    (φ : D.Transport E) (ψ : D'.Transport E') (Y : Γ → D.C →* E'.A)
    (lcY : ∀ z, IsLocallyConstant fun σ => Y σ z)
    (ha : ∀ x, j'.a (φ.a x) = ψ.a (j.a x)) (hb : ∀ y, j'.b (φ.b y) = ψ.b (j.b y))
    (hc : ∀ z, j'.c (φ.c z) = ψ.c (j.c z))
    (hU : ∀ σ y, j'.a (φ.U σ y) = ψ.U σ (j.b y) / Y σ (D.g y))
    (hV : ∀ σ z, j'.b (φ.V σ z) = ψ.V σ (j.c z) * E'.f (Y σ z))
    (hW : ∀ σ τ z, j'.a (φ.W σ τ z) =
      ψ.W σ τ (j.c z) * E'.α σ (Y τ z) * Y σ (D.γ τ z) / Y (σ * τ) z) :
    j'.onH0.comp φ.onH0 = ψ.onH0.comp j.onH0 := by
  apply QuotientGroup.monoidHom_ext
  ext x
  change (QuotientGroup.mk (j'.cycles (φ.cycles x)) : E'.H0) =
    QuotientGroup.mk (ψ.cycles (j.cycles x))
  obtain ⟨⟨a, b, c⟩, hx⟩ := x
  have dc : ∀ σ, D.γ σ c = D.g (b σ) * c := hx.2.2.2.2
  let u : LocallyConstant Γ E'.A := ⟨fun σ => Y σ c, lcY c⟩
  have key : (j'.cycles (φ.cycles ⟨(a, b, c), hx⟩)).val =
      (ψ.cycles (j.cycles ⟨(a, b, c), hx⟩)).val * E'.boundary (u, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      change j'.a (φ.a (a p) * φ.U p.1 (b p.2) * φ.W p.1 p.2 c) =
        ψ.a (j.a (a p)) * ψ.U p.1 (j.b (b p.2)) * ψ.W p.1 p.2 (j.c c) *
          (E'.α p.1 (Y p.2 c) * Y p.1 c / Y (p.1 * p.2) c)
      simp only [map_mul, ha, hU, hW, dc p.2]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    · funext σ
      change j'.b (φ.b (b σ) * φ.V σ c) =
        ψ.b (j.b (b σ)) * ψ.V σ (j.c c) * (E'.f (Y σ c) * E'.β σ 1 / 1)
      simp only [map_mul, hb, hV, map_one, div_one, mul_one]
      rw [mul_assoc]
    · change j'.c (φ.c c) = ψ.c (j.c c) * E'.g 1
      rw [hc, map_one, mul_one]
  rw [QuotientGroup.eq]
  refine ⟨(u, 1)⁻¹, ?_⟩
  rw [map_inv]
  change (E'.boundary (u, 1))⁻¹ =
    ((j'.cycles (φ.cycles ⟨(a, b, c), hx⟩)).val)⁻¹ * (ψ.cycles (j.cycles ⟨(a, b, c), hx⟩)).val
  rw [key, mul_inv_rev, inv_mul_cancel_right]

end Transport

end CoeffComplex

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}

namespace TorusResolution

open Adelic

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}

/-- Transports of the shifted stable and ambient complexes from one torus
resolution to another, with bijective coefficient maps. The family `Y`
makes the two transports compatible with the maps induced by `I → G`:
the two composites differ by the total boundary of `σ ↦ Y σ z`. -/
structure ShiftedComparison (R S : TorusResolution i) where
  stable : R.shiftedStable.classes.Transport S.shiftedStable.classes
  ambient : R.shiftedAmbient.Transport S.shiftedAmbient
  Y : Gal F → Classes R.V →* Classes S.Tsc
  lcY : ∀ z, IsLocallyConstant fun σ => Y σ z
  bijStableA : Function.Bijective stable.a
  bijStableB : Function.Bijective stable.b
  bijStableC : Function.Bijective stable.c
  bijAmbientA : Function.Bijective ambient.a
  bijAmbientB : Function.Bijective ambient.b
  squareA : ∀ x, ambient.a (classMap R.f x) = classMap S.f (stable.a x)
  squareB : ∀ y, ambient.b y = stable.b y
  squareU : ∀ σ y, ambient.U σ y = classMap S.f (stable.U σ y) * Y σ (classMap R.v y)
  squareV : ∀ σ z, stable.V σ z = classMap S.r (Y σ z)
  squareW : ∀ σ τ z, classMap S.f (stable.W σ τ z) =
    classAction S.Tsc σ (Y τ z) * Y σ (classAction R.V τ z) / Y (σ * τ) z

namespace ShiftedComparison

variable {R S : TorusResolution i} (C : R.ShiftedComparison S)

/-- The comparison commutes with the maps on `H¹ab` induced by `I → G`. -/
theorem onH0_comm : C.ambient.onH0.comp R.shiftedInclusion.onH0 =
    S.shiftedInclusion.onH0.comp C.stable.onH0 := by
  refine (CoeffComplex.Transport.onH0_comm R.shiftedInclusion S.shiftedInclusion C.stable
    C.ambient C.Y C.lcY ?_ ?_ ?_ ?_ ?_ ?_).symm
  · intro x
    exact (C.squareA x).symm
  · intro y
    exact (C.squareB y).symm
  · intro z
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · intro σ y
    apply eq_div_of_mul_eq'
    exact (C.squareU σ y).symm
  · intro σ z
    rw [show R.shiftedInclusion.c z = 1 from rfl, map_one, one_mul]
    exact C.squareV σ z
  · intro σ τ z
    rw [show R.shiftedInclusion.c z = 1 from rfl, map_one, one_mul]
    exact C.squareW σ τ z

/-- The ambient transport identifies the two degree-one cokernels. -/
def cokernelEquiv (C : R.ShiftedComparison S) :
    R.DegreeOneCokernel ≃* S.DegreeOneCokernel := by
  have hφ : Function.Bijective C.ambient.onH0 :=
    C.ambient.onH0_bijective C.bijAmbientA C.bijAmbientB
      ⟨fun _ _ _ => Subsingleton.elim (α := PUnit.{u+1}) _ _,
        fun _ => ⟨(1 : PUnit.{u+1}), Subsingleton.elim (α := PUnit.{u+1}) _ _⟩⟩
  have hψ : Function.Surjective C.stable.onH0 :=
    (C.stable.onH0_bijective C.bijStableA C.bijStableB C.bijStableC).2
  let e := MulEquiv.ofBijective C.ambient.onH0 hφ
  have hmap : R.shiftedInclusion.onH0.range.map e.toMonoidHom =
      S.shiftedInclusion.onH0.range := by
    change R.shiftedInclusion.onH0.range.map C.ambient.onH0 = _
    rw [MonoidHom.map_range, C.onH0_comm, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr hψ, ← MonoidHom.range_eq_map]
  exact QuotientGroup.congr _ _ e hmap

/-- Comparable resolutions have degree-one cokernels of the same order. -/
theorem d_eq (C : R.ShiftedComparison S) : R.d = S.d :=
  Nat.card_congr C.cokernelEquiv.toEquiv

end ShiftedComparison

end TorusResolution

end Langlands.Stabilization.TwistedElliptic
