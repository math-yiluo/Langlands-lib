import Langlands.Stabilization.TwistedElliptic.SpecialPrenormAlternating
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormDuality
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois

/-! # Realization of the unitary obstruction data in degree four -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Matrix hiding J
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "K" => AlgebraicClosure ℝ
local notation "M" => Matrix (Fin 4) (Fin 4) K

namespace SpecialPrenormRealization

local notation "V" => model K
variable {G H : GroupScheme (Spec (CommRingCat.of ℝ))}

private def pointChart (e : overClosure G ≅ V) : Geom G ≃* rationalPoints V :=
  (geomEquiv G).symm.trans (rationalPoints.mapEquiv e)

private theorem pointChart_iso (e : overClosure G ≅ overClosure H) (f : overClosure H ≅ V)
    (t : Geom G) : pointChart f (geomIso e t) = pointChart (e ≪≫ f) t := by
  simp only [pointChart, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact (map_composite e f _).symm

private theorem pointChart_smul (e : overClosure G ≅ V) (σ : Gal ℝ) (t : Geom G) :
    pointChart e (σ • t) = rationalPoints.map e.hom
      (rationalConjugate ℝ K G σ ((geomEquiv G).symm t)) := by
  rw [pointChart, MulEquiv.trans_apply, geomEquiv_symm_smul]
  rfl

private theorem combine (hG : IsConnectedReductive G) (hH : IsQuasiSplit H)
    (θ : G ≅ G) (hθ : IsQuasiSemisimple θ 1)
    (e : overClosure G ≅ V) (f : overClosure H ≅ V)
    (φ : V ≅ V) (hφ : ∀ x, coord (rationalPoints.map φ.hom x) * P * (coord x)ᵀ = P)
    (ht : (GroupScheme.baseChange (toAlgebraicClosure ℝ)).mapIso θ ≪≫ e = e ≪≫ φ)
    (σ : Gal ℝ) (hσ : σ * σ = 1) (hne : σ ≠ 1) (hall : ∀ τ : Gal ℝ, τ = 1 ∨ τ = σ)
    (a : K) (ha : a ^ 4 = -1) (hbar : σ a * a = 1)
    (he : ∀ x, coord (rationalPoints.map e.hom (rationalConjugate ℝ K G σ x)) * P *
      ((coord (rationalPoints.map e.hom x)).map σ)ᵀ = P)
    (hf : ∀ x, coord (rationalPoints.map f.hom (rationalConjugate ℝ K H σ x)) * J *
      ((coord (rationalPoints.map f.hom x)).map σ)ᵀ = J) :
    SpecialPrenormRealizationStatement := by
  let ρ : Geom G →* M := coord.comp (pointChart e).toMonoidHom
  have hinj : Function.Injective ρ := coord_injective.comp (pointChart e).injective
  let d := e ≪≫ f.symm
  have hd (t : Geom G) : pointChart f (geomIso d t) = pointChart e t := by
    rw [pointChart_iso, show d ≪≫ f = e by simp [d]]
  refine of_forms hG hH θ hθ d σ hσ hne hall a ha hbar ρ hinj
    (fun _ => coord_det _) ?_ ?_ ?_ (full_one hG θ ρ hinj ?_)
  · intro X hX
    obtain ⟨x, hx⟩ := coord_surjective X hX
    obtain ⟨t, rfl⟩ := (pointChart e).surjective x
    exact ⟨t, hx⟩
  · intro t
    change coord (pointChart e (σ • t)) * P * _ = _
    rw [pointChart_smul]
    exact he _
  · intro t
    change coord (pointChart e ((geomIso d).symm (σ • geomIso d t))) * J *
      ((coord (pointChart e t)).map σ)ᵀ = _
    rw [← hd, MulEquiv.apply_symm_apply, ← hd t, pointChart_smul]
    exact hf _
  · intro t
    change coord (pointChart e (geomIso _ t)) * P * _ = _
    rw [pointChart_iso, ht]
    have hc : pointChart (e ≪≫ φ) t = rationalPoints.map φ.hom (pointChart e t) :=
      map_composite e φ _
    rw [hc]
    exact hφ _

private theorem det_P_ne : P.det ≠ 0 := by
  simp [P, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem det_J_ne : J.det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det J_mul_neg
  rw [Matrix.det_mul, h, zero_mul, det_one] at he
  exact zero_ne_one he

end SpecialPrenormRealization

open SpecialPrenormRealization

/-- The two degree-four real forms, with their pinned inner twist and
matrix description of the full centralizer of the identity. -/
theorem specialPrenormRealization : SpecialPrenormRealizationStatement := by
  obtain ⟨σ, a, hσ, hne, hall, ha, hbar⟩ := real_data
  have hp : Pᵀ = P ∨ Pᵀ = -P := Or.inl (by simp [P])
  have hj : Jᵀ = J ∨ Jᵀ = -J := Or.inr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J])
  have hsp : P.map σ = P := by
    rw [P, Matrix.diagonal_map (map_zero σ)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hsj : J.map σ = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  obtain ⟨φ, hφ⟩ := exists_duality P det_P_ne
  obtain ⟨ψ, hψ⟩ := exists_duality J det_J_ne
  obtain ⟨G, hG, e, he⟩ := unitary_form σ hσ hne hall P det_P_ne hp hsp φ hφ
  obtain ⟨H, hH, f, hf⟩ := unitary_form σ hσ hne hall J det_J_ne hj hsj ψ hψ
  obtain ⟨θ, ht⟩ := rational_duality σ hall P det_P_ne hsp φ hφ hG e he
  have hθ := quasiSemisimple_duality θ (model_reductive K) e φ ht
    (duality_twice P det_P_ne hp φ hφ)
  exact combine hG (quasiSplit_alternating σ hall hH f hf) θ hθ e f φ hφ ht
    σ hσ hne hall a ha hbar he hf

end Langlands.Stabilization.TwistedElliptic
