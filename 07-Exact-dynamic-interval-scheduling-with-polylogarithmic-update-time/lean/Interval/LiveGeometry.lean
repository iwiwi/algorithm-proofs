module

public import Interval.LiveRevise

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}


open Retention (Weights PatchTree mergePools outputs mass)

def views (X : Times τ) (f : Fresh) (p q : Pool τ.T) :=
  Compact.three (image X p) (image X q) f

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {k n m a b : Nat} {p q : Pool τ.T} {f : Fresh}

theorem expand_views (X : Times τ) (f : Fresh) (x : Token τ)
    (before : InOrder p) (after : InOrder q) :
    views X f p q =
      mergePools (views X f (lower x p) (lower x q)) (views X f (upper x p) (upper x q)) := by
  funext v
  cases v <;> simp only [views,Compact.three,mergePools]
  · rw [mapped_parts X x before]
  · rw [← image_base,← image_base,← image_base,← older_lower,← older_upper,
      mapped_parts X x (p:=older X f q) (after.filter _)]
  · rw [mapped_parts X x after]

theorem branches (before : Region X z (.node n x l r) p)
    (after : Region X z (.node n x l r) q) :
    ∀ v, Sorted (views X f (lower x p) (lower x q) v ++ views X f (upper x p) (upper x q) v) ∧
      Starts ((bound z).val X) (views X f (lower x p) (lower x q) v ++
        views X f (upper x p) (upper x q) v) ∧
      Ends (coord X x.time) (views X f (lower x p) (lower x q) v) := by
  intro v
  cases v
  · simp only [views,Compact.three,mapped_parts X x before.order]
    exact ⟨before.sorted,before.starts,before.ends x⟩
  · simp only [views,Compact.three,← image_base,← older_lower,← older_upper,
      mapped_parts X x (after.older f).order]
    exact ⟨(after.older f).sorted,(after.older f).starts,(after.older f).ends x⟩
  · simp only [views,Compact.three,mapped_parts X x after.order]
    exact ⟨after.sorted,after.starts,after.ends x⟩

/-- In addition to three projected page weights use the unit output
at every interior node. This covers sparse locator and owner copies
even when no two jobs of the region fit together. -/
theorem Bill.geometry (e : Bill X f z t p q a k)
    (before : Region X z t p) (after : Region X z t q) (bal : t.balanced)
    (size : Compact.volume t.size ≤ m) (load : a ≤ b) :
    ∃ x w u y j, PatchTree m b ((bound z).val X) (views X f p q) x w ∧
      Retention.Region m b u y j ∧ 1 ≤ u ∧ k ≤ 1+2*j+4096*w := by
  induction t generalizing z p q a k m b with
  | empty =>
    have small : k ≤ 1 := by cases e; assumption
    have pos : 1 ≤ m := Nat.le_trans (Nat.le_max_left ..) size
    refine ⟨_,_,_,_,_,.tip ?_,.low m b,by omega,by omega⟩
    intro v
    cases v
    · exact ⟨(Compact.gap before).1,Nat.le_trans (Compact.gap before).2 pos⟩
    · simp only [views,Compact.three,← image_base]
      exact ⟨(Compact.gap (after.older f)).1,Nat.le_trans (Compact.gap (after.older f)).2 pos⟩
    · exact ⟨(Compact.gap after).1,Nat.le_trans (Compact.gap after).2 pos⟩
  | node n x l r il ir =>
    obtain ⟨eq,bl,br,al,ar⟩ := bal
    obtain ⟨ml,mr,sum,sl,sr,cl,cr⟩ := Compact.distribute size eq bl br
    obtain ⟨d,g,i,j,h,left,right,caps,charge,tot⟩ := e.split
    obtain ⟨xl,wl,ul,yl,jl,pl,tl,pol,lel⟩ := il left before.left after.left al sl (Nat.le_refl _)
    obtain ⟨xr,wr,ur,yr,jr,pr,tr,por,ler⟩ := ir right before.right after.right ar sr
      (b:=b-d) (by omega)
    obtain ⟨w,pay,space⟩ := charge b load
    change Retention.Apply b (fun v => outputs ((bound z).val X) (views X f p q v)) w at pay
    have add : d+(b-d)=b := by omega
    have pos : 1 ≤ m := Nat.le_trans (Nat.le_max_left ..) size
    rw [← sum] at cl cr
    have expand := expand_views X f x before.order after.order
    rw [expand] at pay
    have made := PatchTree.node pl pr (branches before after) before.axis.le cl cr
      (w:=w) (by rw [add]; exact pay)
    have unit := Retention.Region.high tl tr (u:=1) (by omega) pol por cl cr
    rw [sum,add] at made unit
    rw [expand]
    exact ⟨_,_,_,_,_,made,unit,Nat.le_refl _,by omega⟩

theorem Bill.mass_bound (e : Bill X f z t p q a k)
    (before : Region X z t p) (after : Region X z t q) (bal : t.balanced)
    (size : Compact.volume t.size ≤ m) (load : a ≤ b) :
    k ≤ 1+410000000*mass (b*(4*m)) := by
  obtain ⟨x,w,u,y,j,proj,unit,_,le⟩ := e.geometry before after bal size load
  have h (v) : x v ≤ 64*mass (b*(4*m)) := by
    obtain ⟨_,tree⟩ := (proj.projection v).1
    exact tree.bound.2
  have := h .prior
  have := h .base
  have := h .current
  have cost := proj.charge
  unfold Retention.allViews at cost
  have := unit.packed
  omega

end Interval.Live
