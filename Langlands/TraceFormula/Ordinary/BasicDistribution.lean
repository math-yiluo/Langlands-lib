import Langlands.TraceFormula.Ordinary.Truncation
import Langlands.TraceFormula.Ordinary.NormOneTest
import Langlands.TraceFormula.Ordinary.CentralFibre
import Langlands.TraceFormula.Ordinary.CentralProjection
import Langlands.TraceFormula.Ordinary.Global

/-! # The ordinary geometric value and its central average on a norm-one lift -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

namespace CentralFibre

variable {B : GroupScheme (Spec (CommRingCat.of F))} (i : B ⟶ G)

/-- Rational points of the group mapping into the centre, mapped into the
intersection of the adelic image with the norm-one subgroup of `G`. -/
def principal : RationalGroupPoints F B →*
    kernel (AdelicGroupPoints.map F B G i).toMonoidHom.range :=
  ((mapNormOne F B G i).toMonoidHom.comp (rationalNormOne F B)).codRestrict _
    (fun b => ⟨rational F B b, rfl⟩)

theorem principal_val (b : RationalGroupPoints F B) :
    (principal i b).val = rationalNormOne F G (B.affinePointsTarget i (CommAlgCat.of F F) b) :=
  mapNormOne_rationalNormOne F B G i b

theorem principal_le : (principal i).range ≤ (rationalNormOne F G).range.subgroupOf
    (kernel (AdelicGroupPoints.map F B G i).toMonoidHom.range) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨_, (principal_val i b).symm⟩

theorem kernel_bot_subsingleton : Subsingleton (kernel (⊥ : Subgroup A)) := by
  have he (z : kernel (⊥ : Subgroup A)) : z = 1 :=
    Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp z.property))
  exact ⟨fun z w => (he z).trans (he w).symm⟩

end CentralFibre

namespace Truncation.Data

open GeometricKernel.Adelic

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (T : Truncation.Data F G)

/-- The geometric value at the Weyl origin on the norm-one group. The
auxiliary ambient function is used only through its restriction. -/
def normOneJ (t : C_c(H, ℂ)) : ℂ := T.value (extendByZero (normOneSubgroup F G) t)

theorem normOneJ_eq (t : C_c(H, ℂ)) (f : A → ℂ) (hf : ∀ x : H, t x = f x.val) :
    T.normOneJ t = T.value f := by
  apply T.value_congr
  intro x hx
  rw [extendByZero_of_mem _ hx]
  exact hf ⟨x, hx⟩

theorem normOneJ_of_continues (t : C_c(H, ℂ)) {g : A → ℂ}
    (hg : ∀ x : H, average T.reductive g x.val = t x)
    {p : _ → ℂ}
    (hp : T.chamber.Continues T.degree (T.integrated T.identityAction 1 Set.univ g) p) :
    T.normOneJ t = p T.origin := by
  apply T.valueOn_eq
  rw [T.truncated_eq_integrated _ (g := g)]
  · exact hp
  · intro x hx
    rw [extendByZero_of_mem _ hx]
    exact hg ⟨x, hx⟩

variable (D : TestCompacts F G)

@[simp] theorem normOneJ_restrict (f : D.ordinary.space) :
    T.normOneJ (D.restrict f) = T.value f.val :=
  T.normOneJ_eq _ _ (fun _ => rfl)

theorem normOneJ_translate (Z₀ : Subgroup A) (f : D.ordinary.space)
    (z : CentralFibre.kernel Z₀) :
    T.normOneJ (CentralLift.translate z (D.restrict f)) = T.value (fun x => f.val (z.val.val * x)) :=
  T.normOneJ_eq _ _ (fun _ => rfl)

variable (Z₀ : Subgroup (AdelicGroupPoints F G)) (Γ : Subgroup (CentralFibre.kernel Z₀))
  [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ)) (ζ : Z₀ →* Circle)

/-- Central average of the geometric value on a given norm-one lift. For
an adelic image the rational subgroup is `(CentralFibre.principal i).range`. -/
def projectedJ (t : C_c(H, ℂ)) : ℂ :=
  CentralProjection.average Γ ν (ζ.comp (CentralFibre.inclusion Z₀))
    (fun z => T.normOneJ (CentralLift.translate z t))

theorem projectedJ_restrict (f : D.ordinary.space) :
    T.projectedJ Z₀ Γ ν ζ (D.restrict f) =
      CentralProjection.average Γ ν (ζ.comp (CentralFibre.inclusion Z₀))
        (fun z => T.value (fun x => f.val (z.val.val * x))) := by
  simp only [projectedJ, normOneJ_translate T D Z₀]

theorem projectedJ_translate {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hZ : Z₀ ≤ Subgroup.center A) (t : D.normOne) :
    T.projectedJ Z₀ Γ ν ζ t.val =
      CentralProjection.average Γ ν (ζ.comp (CentralFibre.inclusion Z₀))
        (fun z => T.normOneJ (D.translate hd z.val
          (fun x => (Subgroup.mem_center_iff.mp (hZ z.property) x).symm) t).val) := rfl

/-- If the central kernel is trivial, projection by a probability measure
recovers the unprojected geometric value. -/
theorem projectedJ_of_subsingleton [Subsingleton (CentralFibre.kernel Z₀)]
    [IsProbabilityMeasure ν] (t : C_c(H, ℂ)) : T.projectedJ Z₀ Γ ν ζ t = T.normOneJ t := by
  have ht (z : CentralFibre.kernel Z₀) : CentralLift.translate z t = t := by
    rw [Subsingleton.elim z 1]
    ext x
    change t (1 * x) = t x
    rw [one_mul]
  have hζ (z : CentralFibre.kernel Z₀) : (ζ.comp (CentralFibre.inclusion Z₀)) z = 1 :=
    (congrArg _ (Subsingleton.elim z 1)).trans (map_one _)
  simp only [projectedJ, CentralProjection.average, ht, hζ, Circle.coe_one, mul_one,
    integral_const, probReal_univ, one_smul]

theorem projectedJ_congr_of_subsingleton [Subsingleton (CentralFibre.kernel Z₀)]
    (dz : Measure (CentralFibre.kernel Z₀)) [Measure.IsMulRightInvariant dz]
    [IsProbabilityMeasure dz] {t u : C_c(H, ℂ)}
    (he : CentralFibre.project Z₀ dz ζ t = CentralFibre.project Z₀ dz ζ u) :
    T.projectedJ Z₀ Γ ν ζ t = T.projectedJ Z₀ Γ ν ζ u := by
  have hp (f : C_c(H, ℂ)) (x : H) :
      CentralFibre.project Z₀ dz ζ f (CentralFibre.ofNormOne Z₀ x) = f x := by
    rw [CentralFibre.project_normOne, CentralLift.project]
    have hh (z : CentralFibre.kernel Z₀) : f (z.val * x) * (ζ.comp (CentralFibre.inclusion Z₀) z : ℂ) =
        f x := by rw [Subsingleton.elim z 1]; simp
    simp only [hh, integral_const, probReal_univ, one_smul]
  have ht : t = u := by
    ext x
    rw [← hp t x, ← hp u x, he]
  rw [ht]

theorem projectedJ_bot_restrict (Γ₁ : Subgroup (CentralFibre.kernel (⊥ : Subgroup A)))
    [MeasurableSpace (LeftQuotient Γ₁)] (ν₁ : Measure (LeftQuotient Γ₁))
    [IsProbabilityMeasure ν₁] (f : D.ordinary.space) :
    T.projectedJ ⊥ Γ₁ ν₁ 1 (D.restrict f) = T.value f.val := by
  letI : Subsingleton (CentralFibre.kernel (⊥ : Subgroup A)) := CentralFibre.kernel_bot_subsingleton
  rw [T.projectedJ_of_subsingleton, T.normOneJ_restrict]

end Truncation.Data

end Langlands.TraceFormula.Ordinary
