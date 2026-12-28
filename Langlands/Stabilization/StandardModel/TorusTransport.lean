import Langlands.Stabilization.StandardModel.TorusFamily
import Langlands.Stabilization.StandardModel.SigmaMatrixReduction

/-! Transport of maximal tori by an element of any prescribed component. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusTransport

open Endoscopy.Parameter Coefficient LaurentImage WeylCoordinates SigmaUnionReduction
  CentralQuotientReduction SigmaRecursion SigmaMatrixReduction

variable {n : ℕ} {G T : Subgroup (ComplexGL n)}

theorem continuous (c : TorusChart T) : Continuous (fun z => (c.coord z).val) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_matrix fun i j => RegularTorsion.continuous (entries c (true,i,j)),
    continuous_matrix fun i j => RegularTorsion.continuous (entries c (false,i,j))⟩

theorem into_of_commutes (hr : Reductive G) (c : TorusChart T) (hl : T ≤ neutral G)
    (Q : BasedTorus G) {x t u : ComplexGL n} (hx : x ∈ G)
    (ht : ∀ y ∈ T, y*t = t*y)
    (hu : Subgroup.centralizer {u} = Subgroup.centralizer (Q.T : Set _))
    (he : x*t*x⁻¹ = u) : ∀ y ∈ T, x*y*x⁻¹ ∈ Q.T := by
  let C := G ⊓ Subgroup.centralizer (Q.T : Set _)
  have hm (z) : x*(c.coord z).val*x⁻¹ ∈ C := by
    have h := (c.coord z).property
    refine ⟨neutral_le_self _ (WeylIndependence.conj_mem hx (hl h)),?_⟩
    rw [← hu]
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← he]
    simp only [mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc (c.coord z).val,ht _ h,mul_assoc]
  let f (z : Points c.rank) : C := ⟨_,hm z⟩
  have hf : Continuous f :=
    ((continuous_const.mul (continuous c)).mul continuous_const).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  intro y hy
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨y,hy⟩
  have hc := hf.mapsTo_connectedComponent 1
    (show z ∈ connectedComponent (1 : Points c.rank) by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [h1] at hc
  apply MaximalTorus.centralizer hr Q.chart Q.le Q.maximal
  exact ⟨f z,hc,by simp [f,hz]⟩

theorem into (hr : Reductive G) (P Q : BasedTorus G) {x t u : ComplexGL n}
    (hx : x ∈ G) (ht : t ∈ P.T)
    (hu : Subgroup.centralizer {u} = Subgroup.centralizer (Q.T : Set _))
    (he : x*t*x⁻¹ = u) : ∀ y ∈ P.T, x*y*x⁻¹ ∈ Q.T :=
  into_of_commutes hr P.chart P.le Q hx (fun _ h => commutes P.chart h ht) hu he

theorem carries (hr : Reductive G) (P Q : BasedTorus G) {x t u : ComplexGL n}
    (hx : x ∈ G) (ht : t ∈ P.T) (hu : u ∈ Q.T)
    (ht' : Subgroup.centralizer {t} = Subgroup.centralizer (P.T : Set _))
    (hu' : Subgroup.centralizer {u} = Subgroup.centralizer (Q.T : Set _))
    (he : x*t*x⁻¹ = u) : Carries P.T Q.T x := by
  have e : x⁻¹*u*x⁻¹⁻¹ = t := by rw [← he]; group
  intro y
  exact ⟨into hr P Q hx ht hu' he y,fun h => by
    simpa [mul_assoc] using into hr Q P (G.inv_mem hx) hu ht' e _ h⟩

theorem conjugacy : TorusConjugacy := by
  intro n G hr P Q g hg
  obtain ⟨I,F,hF⟩ := TorusFamily.family hr P hg
  obtain ⟨J,H,hH⟩ := TorusFamily.family hr Q G.one_mem
  obtain ⟨φ,ψ,h⟩ := F.common H (neutral_idem G)
  obtain ⟨a,ha,t,ht,ht',he⟩ := hF φ
  obtain ⟨b,hb,u,hu,hu',he'⟩ := hH ψ
  have e : g*(a*t*a⁻¹)*g⁻¹ = b*u*b⁻¹ := by
    simp only [one_mul,inv_one,mul_one] at he'
    apply Units.ext
    ext i j
    exact (he (i,j)).symm.trans ((h (i,j)).trans (he' (i,j)))
  let d := b⁻¹*(g*a*g⁻¹)
  have hd : d ∈ neutral G :=
    (neutral G).mul_mem ((neutral G).inv_mem hb) (WeylIndependence.conj_mem hg ha)
  refine ⟨d,hd,carries hr P Q (G.mul_mem (neutral_le_self _ hd) hg) ht hu ht' hu' ?_⟩
  calc
    _ = b⁻¹*(g*(a*t*a⁻¹)*g⁻¹)*b := by unfold d; group
    _ = u := by rw [e]; group

theorem reduce (h : ConnectedReps) (t : TorusComparisonStatement)
    (r : CentralQuotientRealizations) (hd : SigmaConnected.Disconnected (value (system h))) :
    SigmaStatement :=
  SigmaMatrixReduction.reduce conjugacy h t r hd

end Langlands.Stabilization.StandardModel.TorusTransport
