import Langlands.Stabilization.TwistedElliptic.WeylHomotopy
import Langlands.Stabilization.TwistedElliptic.FixedTateClasses
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # The Weyl homotopy on adelic classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylHomotopy

open GroupScheme GeometricRoot Adelic TorusResolution FixedTate EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem onClasses_id (x : Classes S) : onClasses (𝟙 (geometric S)) x = x := by
  induction x using QuotientGroup.induction_on with
  | _ y => exact congrArg (proj S) (atWide_id y)

theorem onClasses_sub (f g : geometric S ⟶ geometric U) (x : Classes S) :
    onClasses (f - g) x = onClasses f x / onClasses g x := by
  rw [eq_div_iff_mul_eq', ← onClasses_add, sub_add_cancel]

theorem onClasses_eq (φ : Classes S →* Classes U) (f : overClosure S.toGrp ⟶ overClosure U.toGrp)
    (h : ∀ y, φ (proj S y) = proj U (atWide f y)) :
    φ = onClasses (arrow f : geometric S ⟶ geometric U) := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y => exact h y

theorem onClasses_act (φ : Classes S →* Classes U) (f : overClosure S.toGrp ⟶ overClosure U.toGrp)
    (σ : Gal F) (h : ∀ y, φ (proj S y) = proj U (atWide f (action S.toGrp σ y)))
    (x : Classes S) : φ x = onClasses (arrow f : geometric S ⟶ geometric U)
      (classAction S σ x) := by
  induction x using QuotientGroup.induction_on with
  | _ y => exact h y

theorem classAction_mul (σ τ : Gal F) (x : Classes S) :
    classAction S (σ * τ) x = classAction S σ (classAction S τ x) := by
  rw [map_mul]; rfl

variable {I : PreIndex L} {w : I.TorusMap I} (l : I.Lift I w) (q : l.Correction)
  (φ : (preClasses I.P).Transport (preClasses I.P))

local notation "R" => geomTorusMap I.T.R.r
local notation "V" => geomTorusMap I.T.R.v
local notation "P" => step I
local notation "T" => geometric I.T.R.T
local notation "B" => geometric I.T.R.Tsc
local notation "A" => geometric I.P.A
local notation "C" => geometric I.T.R.V

theorem onClasses_U (hφ : l.Induces q φ) (σ : Gal F) (x : Classes I.T.R.Tsc) :
    φ.U σ x = onClasses (arrow (q.Z σ) : T ⟶ A)
      (classAction I.T.R.T σ (classMap I.T.R.r x)) := by
  rw [← classMap_action]
  induction x using QuotientGroup.induction_on with
  | _ y => exact hφ.2.2.2.1 σ y

/-- The homotopy arising from a split displacement acts on the three coefficient
groups by evaluating its two maps and its Galois-indexed correction. -/
theorem trivial_of_split (hI : I.Good) (hφ : l.Induces q φ)
    (H : T ⟶ A) (k : C ⟶ B)
    (ht : (arrow l.t.hom : T ⟶ T) - 𝟙 T = (H ≫ P + V ≫ k) ≫ R)
    (K : Gal F → (C ⟶ A)) (hlc : IsLocallyConstant K)
    (hK : ∀ σ, V ≫ K σ = (arrow (q.Z σ) : T ⟶ A) - (conjugate σ H - H)) :
    ∀ z, φ.onH0 z = z := by
  obtain ⟨ha, hb, hc⟩ := chain l hI H k ht
  obtain ⟨hZ, hV, hW⟩ := higher l q H k hI ht K hK
  let u := (onClasses H).comp (classMap I.T.R.r)
  let d (σ : Gal F) := (onClasses (K σ)).comp (classAction I.T.R.V σ)
  have hd (z : Classes I.T.R.V) : IsLocallyConstant fun σ => d σ z :=
    (hlc.prodMk (AdelicCoefficient.isLocallyConstant_classes _ I.T.R.torusV z)).comp
      fun p => onClasses p.1 p.2
  suffices e : φ.onH0 = (CoeffComplex.Transport.refl (preClasses I.P)).onH0 by
    rw [e, CoeffComplex.Transport.onH0_refl]
    exact fun _ => rfl
  apply CoeffComplex.Transport.onH0_eq_of_homotopy (CoeffComplex.Transport.refl (preClasses I.P))
    φ u (onClasses k) d hd
  · intro x
    change Classes I.P.A at x
    change φ.a x = x * onClasses H (classMap I.T.R.r (classMap (I.P.i ≫ I.T.j) x))
    refine (DFunLike.congr_fun (onClasses_eq (S := I.P.A) (U := I.P.A) φ.a l.a.hom hφ.1) x).trans ?_
    rw [ha]
    simp only [step, onClasses_add, onClasses_id, onClasses_comp, onClasses_base]
  · intro y
    change Classes I.T.R.Tsc at y
    change φ.b y = y * classMap (I.P.i ≫ I.T.j) (onClasses H (classMap I.T.R.r y)) *
      onClasses k (classMap (I.T.R.r ≫ I.T.R.v) y)
    refine (DFunLike.congr_fun (onClasses_eq (S := I.T.R.Tsc) (U := I.T.R.Tsc) φ.b l.b.hom hφ.2.1) y).trans ?_
    rw [hb]
    simp only [step, onClasses_add, onClasses_id, onClasses_comp, onClasses_base, classMap_comp]
  · intro z
    change Classes I.T.R.V at z
    change φ.c z = z * classMap (I.T.R.r ≫ I.T.R.v) (onClasses k z)
    refine (DFunLike.congr_fun (onClasses_eq (S := I.T.R.V) (U := I.T.R.V) φ.c l.c.hom hφ.2.2.1) z).trans ?_
    rw [hc]
    simp only [onClasses_add, onClasses_id, onClasses_comp, onClasses_base, classMap_comp]
  · intro σ y
    change φ.U σ y = (1 : Classes I.P.A) * classAction I.P.A σ (onClasses H (classMap I.T.R.r y)) /
      onClasses H (classMap I.T.R.r (classAction I.T.R.Tsc σ y)) *
      onClasses (K σ) (classAction I.T.R.V σ (classMap (I.T.R.r ≫ I.T.R.v) y))
    refine (onClasses_U l q φ hφ σ y).trans ?_
    rw [one_mul, hZ, onClasses_add, onClasses_sub,
      ← onClasses_action, onClasses_comp, onClasses_base,
      classMap_action, classMap_action, classMap_comp]
  · intro σ z
    change φ.V σ z = (1 : Classes I.T.R.Tsc) * classAction I.T.R.Tsc σ (onClasses k z) /
      onClasses k (classAction I.T.R.V σ z) /
      classMap (I.P.i ≫ I.T.j) (onClasses (K σ) (classAction I.T.R.V σ z))
    refine (onClasses_act (S := I.T.R.V) (U := I.T.R.Tsc) (φ.V σ) (q.V σ) σ (hφ.2.2.2.2.1 σ) z).trans ?_
    rw [one_mul, hV,
      onClasses_sub, onClasses_sub, ← onClasses_action,
      onClasses_comp, step, onClasses_base]
  · intro σ τ z
    change φ.W σ τ z = (1 : Classes I.P.A) * onClasses (K (σ * τ)) (classAction I.T.R.V (σ * τ) z) /
      (classAction I.P.A σ (onClasses (K τ) (classAction I.T.R.V τ z)) *
        onClasses (K σ) (classAction I.T.R.V σ (classAction I.T.R.V τ z)))
    refine (onClasses_act (S := I.T.R.V) (U := I.P.A) (φ.W σ τ) (q.W σ τ) (σ * τ) (hφ.2.2.2.2.2 σ τ) z).trans ?_
    rw [one_mul, hW, onClasses_sub, onClasses_add, classAction_mul,
      ← onClasses_action]

end Langlands.Stabilization.TwistedElliptic.WeylHomotopy
