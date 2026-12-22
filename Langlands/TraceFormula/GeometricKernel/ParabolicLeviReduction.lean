import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Rational.StandardCocharacterProof

/-! # Reduction of radical semisimple conjugacy from a standard parabolic to its Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

/-- **Reduction to the standard Levi.** Suppose every rational point has a quasi-semisimple
part, and that for every rational point `m` of the standard Levi `M_J` and every rational point
`n` of the standard unipotent radical `N_J`, any quasi-semisimple part of `m * n` is obtained
from any quasi-semisimple part of `m` by `θ`-twisted conjugation by a rational point of `N_J`.
Then the same holds with `m` replaced by any rational point `d` of the standard parabolic `P_J`.

The proof writes `d = m * w` with `m` the limit of `d` along a standard cocharacter for `J`
(a rational point of `M_J`) and `w = m⁻¹ * d` a rational point of `N_J`, and applies the Levi
case to `m * w` and to `m * (w * n)`. -/
theorem semisimpleConjugacy_of_levi {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) (θ : G ≅ G)
    (hex : ∀ d : rationalPoints G, ∃ s, IsSemisimplePart θ d s)
    (hlevi : ∀ m ∈ standardLeviPoints i ν J, ∀ n ∈ standardUnipotentPoints i ν J,
      ∀ s t : rationalPoints G, IsSemisimplePart θ m s → IsSemisimplePart θ (m * n) t →
        ∃ r ∈ standardUnipotentPoints i ν J, t = r⁻¹ * s * rationalPoints.mapEquiv θ r)
    {d : rationalPoints G} (hd : d ∈ standardParabolicPoints i ν J)
    {n : rationalPoints G} (hn : n ∈ standardUnipotentPoints i ν J) {s t : rationalPoints G}
    (hs : IsSemisimplePart θ d s) (ht : IsSemisimplePart θ (d * n) t) :
    ∃ r ∈ standardUnipotentPoints i ν J, t = r⁻¹ * s * rationalPoints.mapEquiv θ r := by
  obtain ⟨⟨ζ, hζ⟩, hstd⟩ := standardCocharacter F G hG T i hi ν hν J hJ
  obtain ⟨hP, hM, hN⟩ := hstd ζ hζ
  set χ := CommGroupScheme.groupHom ζ ≫ i
  have hd' : d ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hP]
    exact hd
  set m : rationalPoints G := Dynamic.limit χ ⟨d, hd'⟩ with hm_def
  have hmZ : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) :=
    Dynamic.limit_mem_centralizer χ ⟨d, hd'⟩
  have hm : m ∈ standardLeviPoints i ν J := by
    show m ∈ (standardLevi i ν J).carrier (Over.mk (𝟙 _))
    rw [hM]
    exact hmZ
  have hw : m⁻¹ * d ∈ standardUnipotentPoints i ν J := by
    show m⁻¹ * d ∈ (standardUnipotent i ν J).carrier (Over.mk (𝟙 _))
    rw [hN, Dynamic.mem_unipotent]
    have h := (Dynamic.hasLimit_of_mem_centralizer χ hmZ).inv χ |>.mul χ
      (Dynamic.hasLimit_limit χ ⟨d, hd'⟩)
    rwa [← hm_def, inv_mul_cancel] at h
  obtain ⟨s0, hs0⟩ := hex m
  obtain ⟨r0, hr0, hr0s⟩ := hlevi m hm (m⁻¹ * d) hw s0 s hs0 (by rwa [mul_inv_cancel_left])
  obtain ⟨r1, hr1, hr1t⟩ := hlevi m hm (m⁻¹ * d * n) (mul_mem hw hn) s0 t hs0
    (by rwa [mul_assoc, mul_inv_cancel_left])
  refine ⟨r0⁻¹ * r1, mul_mem (inv_mem hr0) hr1, ?_⟩
  rw [hr1t, hr0s, map_mul, map_inv]
  group

end Langlands.TraceFormula.GeometricKernel
