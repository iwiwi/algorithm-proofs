module

public import Shellsort.Prefix

/-! The one- and two-comparison-chain cases needed for gaps 47 and 26. -/

@[expose] public section
namespace Shellsort.Rank

def Paired (x : List Nat) := ∀ j < 22, key x j ≤ key x (j+26)
def Endpoints (x : List Nat) := key x 0 ≤ key x 47

variable {h j : Nat} {x : List Nat}

theorem two_chain (a b : Nat) : chain [a,b] = ([min a b,max a b],1) := by
  simp [chain,back]
  split <;> simp <;> omega

theorem short_stride (hx : Input 48 x) (hh : h = 26 ∨ h = 47) (hj : j < h) :
    stride x h j = if j < 48-h then [key x j,key x (j+h)] else [key x j] := by
  have he : ∀ g : Fin 48, ∀ r : Fin 48, (g.val = 26 ∨ g.val = 47) → r.val < g.val →
      positions 48 g r = if r.val < 48-g.val then [r.val,r.val+g.val] else [r.val] :=
    by decide +kernel
  have hf : positions 48 h j = if j < 48-h then [j,j+h] else [j] :=
    he ⟨h,by omega⟩ ⟨j,by omega⟩ hh hj
  rw [stride,length48 hx,hf]
  split <;> rfl

theorem short_cost (hx : Input 48 x) (hh : h = 26 ∨ h = 47) :
    (pass x h).2 = 48-h := by
  have he : (((List.range h).map fun j => chain (stride x h j)).map Prod.snd) =
      (List.range h).map (fun j => if j < 48-h then 1 else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply,short_stride hx hh (List.mem_range.mp hj)]
    split
    · rw [two_chain]
    · rfl
  unfold pass
  simp only [he]
  rcases hh with rfl|rfl <;> decide +kernel

theorem ordered_pair (hx : Input 48 x) (hh : h = 26 ∨ h = 47) (hj : j < 48-h) :
    let y := (pass x h).1
    key y j = min (key x j) (key x (j+h)) ∧
    key y (j+h) = max (key x j) (key x (j+h)) := by
  have hp : 0 < h := by omega
  have hr : j < h := by omega
  have he := pass_row x hp hr
  rw [short_stride (after hx hp) hh hr,short_stride hx hh hr,
      ite_eq_left hj,ite_eq_left hj,two_chain] at he
  simpa using he

theorem pass26 (hx : Input 48 x) : Paired (pass x 26).1 := by
  intro j hj
  obtain ⟨hl,hr⟩ := ordered_pair hx (h:=26) (.inl rfl) hj
  rw [hl,hr]
  omega

theorem pass47 (hx : Input 48 x) : Endpoints (pass x 47).1 := by
  obtain ⟨hl,hr⟩ := ordered_pair hx (j:=0) (h:=47) (.inr rfl) (by decide)
  unfold Endpoints
  rw [hl,hr]
  omega

theorem keep_endpoints (hx : Input 48 x) (he : Endpoints x) : Endpoints (pass x 26).1 := by
  have hl := (ordered_pair hx (j:=0) (h:=26) (.inl rfl) (by decide)).1
  have hr := (ordered_pair hx (j:=21) (h:=26) (.inl rfl) (by decide)).2
  unfold Endpoints at *
  rw [hl,hr]
  change min (key x 0) _ ≤ max _ (key x 47)
  omega

end Shellsort.Rank
