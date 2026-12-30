import Langlands.TraceFormula.GeometricKernel.Jordan
import Langlands.TraceFormula.GeometricKernel.SemisimplePartStatement
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The partition by rational classes from the rational Jordan decomposition -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Endoscopy.SimultaneousTransfer Global AdelicGroupPoints TwistedParabolic

section Field

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The identity point is unipotent. -/
theorem IsUnipotentSection.one : IsUnipotentSection (1 : rationalPoints G) := by
  intro r ρ
  rw [map_one, Units.val_one, sub_self]
  exact IsNilpotent.zero

/-- Unipotence is invariant under conjugation by a rational point. -/
theorem IsUnipotentSection.conj_matrix {u : rationalPoints G} (hu : IsUnipotentSection u)
    (g : rationalPoints G) : IsUnipotentSection (g⁻¹ * u * g) := by
  intro r ρ
  obtain ⟨n, hn⟩ := hu r ρ
  refine ⟨n, ?_⟩
  have h : ((ρ.rationalMatrix (g⁻¹ * u * g) : Matrix (Fin r) (Fin r) F) - 1) =
      (((ρ.rationalMatrix g)⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) *
        ((ρ.rationalMatrix u : Matrix (Fin r) (Fin r) F) - 1) *
          ((ρ.rationalMatrix g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul,
      mul_one, Units.inv_mul]
  rw [h, Units.conj_pow', hn, mul_zero, zero_mul]

/-- Quasi-semisimplicity is invariant under twisted conjugation `s ↦ g⁻¹ s θ(g)`. -/
theorem TwistedSemisimple.conj {θ : G ≅ G} {s : rationalPoints G} (hs : TwistedSemisimple θ s)
    (g : rationalPoints G) :
    TwistedSemisimple θ (g⁻¹ * s * rationalPoints.mapEquiv θ g) := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let c := G.innerIso g
  have hc : c.inv ≫ (adjointAt θ (g⁻¹ * s * rationalPoints.mapEquiv θ g)).hom =
      (adjointAt θ s).hom ≫ c.inv := by
    simp only [adjointAt, Iso.trans_hom, rationalPoints.mapEquiv_apply,
      rationalPoints.map_apply]
    rw [innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc θ.hom,
      ← innerIso_hom_comp]
    simp only [c, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, e, d, hie, hjd⟩ := hs
  refine ⟨B, T, i ≫ b.map c.inv, j ≫ b.map c.inv,
    ⟨hi.comp_iso (b.mapIso c.symm), hj.comp_iso (b.mapIso c.symm), f,
      by rw [← Category.assoc, hf]⟩, e, d, ?_, ?_⟩
  · change (i ≫ b.map c.inv) ≫ b.map (adjointAt θ (g⁻¹ * s * rationalPoints.mapEquiv θ g)).hom = _
    rw [Category.assoc, ← b.map_comp, hc, b.map_comp, ← Category.assoc]
    change (i ≫ (b.mapIso (adjointAt θ s)).hom) ≫ _ = _
    rw [hie, Category.assoc]
  · change (j ≫ b.map c.inv) ≫ b.map (adjointAt θ (g⁻¹ * s * rationalPoints.mapEquiv θ g)).hom = _
    rw [Category.assoc, ← b.map_comp, hc, b.map_comp, ← Category.assoc]
    change (j ≫ (b.mapIso (adjointAt θ s)).hom) ≫ _ = _
    rw [hjd, Category.assoc]

/-- A quasi-semisimple point is its own quasi-semisimple part. -/
theorem IsSemisimplePart.self {θ : G ≅ G} {s : rationalPoints G} (hs : TwistedSemisimple θ s) :
    IsSemisimplePart θ s s :=
  ⟨hs, 1, IsUnipotentSection.one, by rw [one_mul], by rw [map_one, mul_one]⟩

/-- The decomposition is equivariant for twisted conjugation. -/
theorem IsSemisimplePart.conj {θ : G ≅ G} {d s : rationalPoints G}
    (h : IsSemisimplePart θ d s) (g : rationalPoints G) :
    IsSemisimplePart θ (g⁻¹ * d * rationalPoints.mapEquiv θ g)
      (g⁻¹ * s * rationalPoints.mapEquiv θ g) := by
  obtain ⟨hs, u, hu, h₁, h₂⟩ := h
  refine ⟨TwistedSemisimple.conj hs g, g⁻¹ * u * g, IsUnipotentSection.conj_matrix hu g, ?_, ?_⟩
  · rw [h₁]
    group
  · rw [h₂, map_mul, map_mul, map_inv]
    group

end Field

section NumberField

variable {F : Type w} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The principal map is injective on an affine group. -/
theorem principal_injective [IsAffine G.X.left] : Function.Injective (principal F G) :=
  (rational_injective F G).comp (basePointEquiv (G := G)).injective

/-- The rational subgroup is the image of the principal map. -/
theorem mem_rationalSubgroup_iff_principal {x : AdelicGroupPoints F G} :
    x ∈ rationalSubgroup F G ↔ ∃ d : rationalPoints G, principal F G d = x := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(basePointEquiv (G := G)).symm q, ?_⟩
    change rational F G (basePointEquiv ((basePointEquiv (G := G)).symm q)) = _
    rw [MulEquiv.apply_symm_apply]
  · rintro ⟨d, rfl⟩
    exact ⟨basePointEquiv d, rfl⟩

/-- The principal map is natural along homomorphisms. -/
theorem principal_comp {H : GroupScheme (Spec (CommRingCat.of F))} (j : H ⟶ G)
    (x : rationalPoints H) :
    principal F G (x ≫ j.hom.hom) = AdelicGroupPoints.map F H G j (principal F H x) := by
  change AdelicGroupPoints.rational F G (basePointEquiv (x ≫ j.hom.hom)) = _
  rw [basePointEquiv_comp]
  exact DFunLike.congr_fun (rational_naturality F H j) (basePointEquiv x)

/-- The adelic automorphism induced by `θ` restricts to the rational one. -/
theorem adelicPointsIso_principal (θ : G ≅ G) (g : rationalPoints G) :
    adelicPointsIso F θ (principal F G g) = principal F G (rationalPoints.mapEquiv θ g) := by
  rw [adelicPointsIso_apply, rationalPoints.mapEquiv_apply, rationalPoints.map_apply,
    principal_comp]

/-- Membership of a principal point in a coarse class. -/
theorem principal_mem_coarseClass_iff [IsAffine G.X.left] {θ : G ≅ G}
    {s d : rationalPoints G} :
    principal F G d ∈ coarseClass θ s ↔
      ∃ g : rationalPoints G, IsSemisimplePart θ d (g⁻¹ * s * rationalPoints.mapEquiv θ g) := by
  constructor
  · rintro ⟨d', g, hd, h⟩
    obtain rfl := principal_injective hd
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨d, g, rfl, h⟩

/-- Coarse classes depend only on the rational twisted conjugacy class. -/
theorem coarseClass_conj (θ : G ≅ G) (s g : rationalPoints G) :
    coarseClass θ (g⁻¹ * s * rationalPoints.mapEquiv θ g) = coarseClass θ s := by
  ext x
  constructor
  · rintro ⟨d, h, hd, hp⟩
    refine ⟨d, g * h, hd, ?_⟩
    have e : (g * h)⁻¹ * s * rationalPoints.mapEquiv θ (g * h) =
        h⁻¹ * (g⁻¹ * s * rationalPoints.mapEquiv θ g) * rationalPoints.mapEquiv θ h := by
      rw [map_mul]
      group
    rw [e]
    exact hp
  · rintro ⟨d, h, hd, hp⟩
    refine ⟨d, g⁻¹ * h, hd, ?_⟩
    have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * s * rationalPoints.mapEquiv θ g) *
        rationalPoints.mapEquiv θ (g⁻¹ * h) = h⁻¹ * s * rationalPoints.mapEquiv θ h := by
      rw [map_mul, map_inv]
      group
    rw [e]
    exact hp

/-- `JordanStatement` follows from the existence and uniqueness of the rational
quasi-semisimple part. -/
theorem jordanStatement_of_semisimplePart (h : SemisimplePartStatement) :
    JordanStatement := by
  intro F _ _ G _ _ hG θ Γ
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have key := h F G hG θ
  refine ⟨key, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, rfl⟩ := mem_rationalSubgroup_iff_principal.mp hx
    obtain ⟨s, hs, hu⟩ := key d
    refine ⟨⟨coarseClass θ s, s, hs.1, rfl⟩, ?_, ?_⟩
    · exact principal_mem_coarseClass_iff.mpr ⟨1, by simpa using hs⟩
    · intro o hmem
      obtain ⟨t, -, hCt⟩ := o.2
      have hmem' : principal F G d ∈ coarseClass θ t := by
        rw [hCt]
        exact hmem
      obtain ⟨g, hg⟩ := principal_mem_coarseClass_iff.mp hmem'
      apply Subtype.ext
      change o.val = coarseClass θ s
      rw [← hCt, ← hu _ hg, coarseClass_conj]
  · rintro ⟨_, s, hs, rfl⟩
    refine ⟨⟨principal F G s, principal_mem_coarseClass_iff.mpr ⟨1, ?_⟩⟩, ?_, ?_⟩
    · simpa using IsSemisimplePart.self hs
    · rintro x ⟨d, g, rfl, -⟩
      exact mem_rationalSubgroup_iff_principal.mpr ⟨d, rfl⟩
    · intro g hg x hx
      obtain ⟨g₀, rfl⟩ := mem_rationalSubgroup_iff_principal.mp hg
      obtain ⟨d₀, rfl⟩ := mem_rationalSubgroup_iff_principal.mp hx
      rw [adelicPointsIso_principal, ← map_inv, ← map_mul, ← map_mul]
      change principal F G _ ∈ coarseClass θ s ↔ principal F G d₀ ∈ coarseClass θ s
      rw [principal_mem_coarseClass_iff, principal_mem_coarseClass_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k * g₀⁻¹, ?_⟩
        have e₁ : g₀⁻¹⁻¹ * (g₀⁻¹ * d₀ * rationalPoints.mapEquiv θ g₀) *
            rationalPoints.mapEquiv θ g₀⁻¹ = d₀ := by
          rw [map_inv]
          group
        have e₂ : g₀⁻¹⁻¹ * (k⁻¹ * s * rationalPoints.mapEquiv θ k) *
            rationalPoints.mapEquiv θ g₀⁻¹ =
              (k * g₀⁻¹)⁻¹ * s * rationalPoints.mapEquiv θ (k * g₀⁻¹) := by
          rw [map_mul, map_inv]
          group
        have := hk.conj g₀⁻¹
        rwa [e₁, e₂] at this
      · rintro ⟨k, hk⟩
        refine ⟨k * g₀, ?_⟩
        have e : g₀⁻¹ * (k⁻¹ * s * rationalPoints.mapEquiv θ k) * rationalPoints.mapEquiv θ g₀ =
            (k * g₀)⁻¹ * s * rationalPoints.mapEquiv θ (k * g₀) := by
          rw [map_mul]
          group
        have := hk.conj g₀
        rwa [e] at this

end NumberField

end Langlands.TraceFormula.GeometricKernel
