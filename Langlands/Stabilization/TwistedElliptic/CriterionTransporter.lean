import Langlands.Stabilization.TwistedElliptic.CriterionGalois
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # The transporter of a global prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

section Points

variable {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem wideMap_comp (f : G ⟶ H) (g : H ⟶ K) (x : WidePoints G) :
    wideMap (f ≫ g) x = wideMap g (wideMap f x) := by
  simp only [wideMap, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

theorem wideMap_diagonal (f : G ⟶ H) (x : Geom G) :
    wideMap f (diagonal G x) = diagonal H (G.affinePointsTarget f _ x) := by
  simp only [wideMap, diagonal, affinePointsTarget_apply]
  exact Category.assoc _ _ _

theorem action_wideMap (f : G ⟶ H) (σ : Gal F) (x : WidePoints G) :
    action H σ (wideMap f x) = wideMap f (action G σ x) := by
  change Lie.affineMap H (sigma σ) _ = _
  simp only [wideMap, Lie.affineMap_apply, affinePointsTarget_apply]
  rfl

theorem action_diagonal_smul (σ : Gal F) (x : Geom G) :
    action G σ (diagonal G x) = diagonal G (σ • x) :=
  action_diagonal G σ x

end Points

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R)

theorem wideMap_twist_j (g : WidePoints L.group) :
    wideMap P.twist.hom (wideMap P.j g) = wideMap P.j (wideMap L.twist.hom g) := by
  rw [← wideMap_comp, ← wideMap_comp, P.onGroup]

/-- A geometric point of the stable centralizer `I_q`, seen diagonally in the
enlarged group, comes from a geometric adelic point of the enlarged stable group. -/
theorem exists_widePoint_of_mem_I {c : Geom L.group} (hc : c ∈ L.I q) :
    ∃ c' : WidePoints P.I, wideMap P.i c' = wideMap P.j (diagonal L.group c) := by
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hc
  have hmem : rationalPoints.map (L.stableInclusion q) r ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i)).carrier
        (Over.mk (𝟙 _)) := by
    rw [M.geometric]
    exact ⟨r, rfl⟩
  obtain ⟨r', hr'⟩ := SubgroupFunctor.mem_range.1 hmem
  have hc'' : geomEquiv L.group (rationalPoints.map (L.stableInclusion q) r) =
      M.I.affinePointsTarget M.i _ (geomEquiv M.I r') := by
    have h := GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i r'
    change geomEquiv L.group (rationalPoints.map
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i) r') = _ at h
    rw [← hr']
    exact h
  have hT : wideMap M.i (diagonal M.I (geomEquiv M.I r')) ∈
      (SubgroupFunctor.range M.i).carrier _ := ⟨_, rfl⟩
  rw [← P.restrict] at hT
  obtain ⟨c', hc'⟩ := hT
  refine ⟨c', hc'.trans ?_⟩
  change wideMap P.j (wideMap M.i (diagonal M.I (geomEquiv M.I r'))) = _
  rw [wideMap_diagonal, ← hc'']
  rfl

end Enlargement

namespace LPair

variable {D : TwistedInnerForm θ L}

/-- The coordinate of a special pair is a central element of `J_q` times an
element of `I_q`, given that `I_q ≤ J_q` and that the elements of `J_q`
centralizing `I_q` are central in `J_q`. Both factors are locally constant. -/
theorem exists_centre_factor (A : LPair D) (hA : A.Special)
    (hIJ : L.I A.point ≤ L.J A.point)
    (hcent : ∀ b ∈ L.J A.point, (∀ t ∈ L.I A.point, b * t = t * b) →
      b ∈ L.centerJ A.point) :
    ∃ b c : Gal F → Geom L.group, IsLocallyConstant b ∧ IsLocallyConstant c ∧
      (∀ σ, b σ ∈ L.centerJ A.point) ∧ (∀ σ, c σ ∈ L.I A.point) ∧
      ∀ σ, A.a σ = b σ * c σ := by
  classical
  have key : ∀ g : Geom L.group, ∃ c : Geom L.group, (∃ σ, A.a σ = g) →
      c ∈ L.I A.point ∧ ∀ t ∈ L.I A.point, g * t * g⁻¹ = c * t * c⁻¹ := by
    intro g
    by_cases h : ∃ σ, A.a σ = g
    · obtain ⟨σ, rfl⟩ := h
      obtain ⟨c, hc, ht⟩ := hA.2 σ
      exact ⟨c, fun _ => ⟨hc, ht⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose cf hcf using key
  refine ⟨fun σ => A.a σ * (cf (A.a σ))⁻¹, fun σ => cf (A.a σ),
    A.continuous.comp₂ (A.continuous.comp cf) (fun a c => a * c⁻¹),
    A.continuous.comp cf, fun σ => ?_, fun σ => (hcf _ ⟨σ, rfl⟩).1, fun σ => by group⟩
  obtain ⟨hcI, ht⟩ := hcf (A.a σ) ⟨σ, rfl⟩
  refine hcent _ ((L.J A.point).mul_mem (A.mem σ) ((L.J A.point).inv_mem (hIJ hcI)))
    fun t htI => ?_
  have h1 := ht ((cf (A.a σ))⁻¹ * t * cf (A.a σ))
    ((L.I A.point).mul_mem ((L.I A.point).mul_mem ((L.I A.point).inv_mem hcI) htI) hcI)
  calc A.a σ * (cf (A.a σ))⁻¹ * t
      = (A.a σ * ((cf (A.a σ))⁻¹ * t * cf (A.a σ)) * (A.a σ)⁻¹) *
          (A.a σ * (cf (A.a σ))⁻¹) := by group
    _ = (cf (A.a σ) * ((cf (A.a σ))⁻¹ * t * cf (A.a σ)) * (cf (A.a σ))⁻¹) *
          (A.a σ * (cf (A.a σ))⁻¹) := by rw [h1]
    _ = t * (A.a σ * (cf (A.a σ))⁻¹) := by group

end LPair

namespace Enlargement

variable (P : Enlargement M R)

/-- The product of a geometric point with the inverse of an adelic group
point in chart coordinates, mapped to the enlargement. -/
def prenormTransporter (D : TwistedInnerForm θ L) (x₀ : Geom L.group)
    (y : Lie.AffinePoints G 𝔸[F]) : WidePoints P.H :=
  wideMap P.j (diagonal L.group x₀ * (D.psiAdelic (extend G y))⁻¹)

/-- Cancel the closed inclusion of the chart group and move the adelic
factor of the transporter into the twisted point. -/
theorem diagonal_of_prenormTransporter (D : TwistedInnerForm θ L)
    {δ y : Lie.AffinePoints G 𝔸[F]} {x₀ : Geom L.group}
    (h : P.IsTransporter D δ (P.prenormTransporter D x₀ y)) :
    diagonal L.group x₀ *
        D.phiAdelic (y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) *
        (wideMap L.twist.hom (diagonal L.group x₀))⁻¹ = diagonal L.group q := by
  have hinj : Function.Injective (wideMap P.j) := by
    have : IsClosedImmersion P.j.hom.hom.left := P.closedJ
    have : Mono P.j.hom.hom := Over.mono_of_mono_left _
    exact fun _ _ he => (cancel_mono P.j.hom.hom).mp he
  have hx := h.1
  rw [prenormTransporter, P.wideMap_twist_j, ← map_mul, ← map_inv (wideMap P.j),
    ← map_mul] at hx
  rw [D.phiAdelic_conj, ← hinj hx, map_mul (wideMap L.twist.hom),
    map_inv (wideMap L.twist.hom)]
  group

/-- A global special prenorm gives a transporter in the enlarged group. If
`y⁻¹ δ θ(y)` is the rational point `p` and `x₀` transports the prenorm of `p`
to `q`, then `x = j(x₀ ψ(y)⁻¹)` satisfies both transporter requirements. -/
theorem isTransporter_of_prenorm (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    {δ y : Lie.AffinePoints G 𝔸[F]} {p : rationalPoints G}
    (hy : y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y = adelicPoint p)
    {A : LPair D} (hAq : A.point = q) (hA : A.Special) (hpre : A.IsPrenorm p)
    (hIJ : L.I q ≤ L.J q)
    (hcent : ∀ b ∈ L.J q, (∀ t ∈ L.I q, b * t = t * b) → b ∈ L.centerJ q) :
    ∃ x₀ : Geom L.group, P.IsTransporter D δ (P.prenormTransporter D x₀ y) ∧
      ∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₀ σ = b * c := by
  classical
  subst hAq
  obtain ⟨x0, hx0, hcoc⟩ := hpre
  obtain ⟨b, c, hb, hc, hbJ, hcI, hbc⟩ := A.exists_centre_factor hA hIJ hcent
  refine ⟨x0, ⟨?_, ?_⟩, fun σ =>
    ⟨b σ, hbJ σ, c σ, hcI σ, (congrFun hcoc σ).trans (hbc σ)⟩⟩
  all_goals unfold prenormTransporter
  · have hφ : D.phiAdelic δ = D.psiAdelic (extend G y) *
        diagonal L.group (D.phi (geometricPoint p)) *
          (wideMap L.twist.hom (D.psiAdelic (extend G y)))⁻¹ := by
      have h := D.phiAdelic_conj δ y
      rw [hy, D.phiAdelic_adelicPoint] at h
      rw [h]
      group
    have hq : A.point = x0 * D.phi (geometricPoint p) *
        (L.group.affinePointsTarget L.twist.hom _ x0)⁻¹ := by
      rw [← hx0]
      change x0⁻¹⁻¹ * D.phi _ * geomAut L.twist x0⁻¹ = _
      rw [inv_inv, map_inv, InnerFormTransport.geomAut_apply]
    have hq' := congrArg (diagonal L.group) hq
    rw [P.wideMap_twist_j, hφ, hq']
    simp only [map_mul, map_inv, wideMap_diagonal]
    group
  · have key : ∀ g : Geom L.group, ∃ c' : WidePoints P.I, g ∈ L.I A.point →
        wideMap P.i c' = wideMap P.j (diagonal L.group g) := by
      intro g
      by_cases h : g ∈ L.I A.point
      · obtain ⟨c', hc'⟩ := P.exists_widePoint_of_mem_I h
        exact ⟨c', fun _ => hc'⟩
      · exact ⟨1, fun h' => absurd h' h⟩
    choose cf hcf using key
    refine ⟨b, fun σ => cf (c σ), hb, hc.comp cf, hbJ, fun σ => ?_⟩
    have hdisc : P.discrepancy D
        (wideMap P.j (diagonal L.group x0 * (D.psiAdelic (extend G y))⁻¹)) σ =
          wideMap P.j (diagonal L.group (D.translatedCochain x0 σ)) := by
      simp only [discrepancy, TwistedInnerForm.translatedCochain, action_wideMap, map_mul,
        map_inv, action_diagonal_smul, D.psiAdelic_action_extend hG]
      group
    rw [hdisc, congrFun hcoc σ, hbc σ, map_mul, map_mul, hcf _ (hcI σ)]

end Enlargement

end Langlands.Stabilization.TwistedElliptic
