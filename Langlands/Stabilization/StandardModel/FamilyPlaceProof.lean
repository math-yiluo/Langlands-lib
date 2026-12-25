import Langlands.Stabilization.StandardModel.FamilyPlace

/-! # Supplementary vanishing and individual coefficients -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

universe u v i t r k y w b l m j n z

theorem familyPlace : FamilyPlaceStatement.{u,v,i,t,r,k,y,w,b,l,m,j,n,z} := by
  intro hp h2 hl ht hc hd hr hv ho hs ha W _ L R _ ψ F _ _ G _ D p q U _ _ N a A e X V
    I _ S d B E hg hx hV hπ hε hf rot hk hm he hpres hb hi hint
  obtain ⟨ε, hrel, hfac, hexp, htriv, hreg⟩ :=
    hp h2 hl ht hc hd hr hs ha X V d hx hV hπ hε hf rot hk
  let P := V.expansion hs ha ε
  have hgen := hx.2.2.2.1 hg
  obtain ⟨hemb, hsupp, hcoeff⟩ := hv ho A e q B P E
    (CriticalPlace.atMember hs ha A e V ε) hm he hpres hb (hi ε hrel) hint
  refine ⟨ε, hrel, ⟨hgen, hemb, hfac, hexp, htriv, hreg, hsupp⟩, ?_⟩
  intro c h
  let s := (X.terms hs ha).ell
  apply hcoeff (P.support s) (P.coeff c s)
  · exact fun _ _ hτ g => P.coeff_eq_zero_of_trivialR htriv hreg c hτ g
  · intro Y f g hY
    rw [h, hY]
    exact P.signedSum_prod_eq hfac hexp hgen c s f g

end Langlands.Stabilization.StandardModel
