module
public import Reach.PollWheel

@[expose] public section

/-! Cut at last-write arcs. The path may alternate arbitrarily often between journal edges and the remaining part of the snapshot. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

theorem migrate {E F X Y : Rel Nat} {T : PredV Nat} {f r : Nat → Nat}
    (cut : ∀ i j, X i j → ∃ u v, T u ∧ T v ∧ f u = i ∧ f v = j ∧ Y (r u) (r v))
    (same : ∀ u v, T u → T v → Path E (f u) (f v) → Path F (r u) (r v))
    (a : T x) (b : T y) (w : Path (add E X) (f x) (f y)) :
    Path (add F Y) (r x) (r y) := by
  have segment {i j} (m : T i) (n : T j) (t : Path E (f i) (f j)) :
      Path (add F Y) (r i) (r j) :=
    (same i j m n t).expand (fun _ _ e => .edge (.inl e))
  suffices ∀ j, Path (add E X) (f x) j →
      ∃ i, T i ∧ Path (add F Y) (r x) (r i) ∧ Path E (f i) j by
    obtain ⟨_,m,p,q⟩ := this _ w
    exact p.trans (segment m b q)
  intro j q
  induction q with
  | nil => exact ⟨_,a,.nil,.nil⟩
  | step _ h ih =>
    obtain ⟨i,m,l,t⟩ := ih
    rcases h with e|e
    · exact ⟨_,m,l,t.step e⟩
    obtain ⟨u,v,a,b,rfl,rfl,ey⟩ := cut _ _ e
    exact ⟨_,b,(l.trans (segment m a t)).step (.inr ey),.nil⟩

def placed (g : Source) (L : List Cmd) :=
  (extra L).map (fun e => (node g e.1,node g e.2))

theorem placed_length (g L) : (placed g L).length ≤ L.length := by
  rw [placed,List.length_map]; exact extra_length _

theorem pasted {G : Arcs}
    (s : ∀ x y, mention L x → mention L y →
      (Path (Wave.arc G) (node g x) (node g y) ↔ Path (still g.raw L) x y))
    (a : mention L x) (b : mention L y) :
    Path (Wave.arc (G ++ placed g L)) (node g x) (node g y) ↔ Path (target g.raw L) x y := by
  have e : Wave.arc (G ++ placed g L) = add (Wave.arc G) (Wave.arc (placed g L)) :=
    funext fun _ => funext fun _ => propext List.mem_append
  rw [e,separate]
  constructor
  · refine migrate (r:=id) (f:=node g) ?_ (fun i j m t => (s _ _ m t).mp) a b
    intro i j h
    obtain ⟨⟨u,v⟩,q,z⟩ := List.mem_map.mp h
    obtain ⟨c,d⟩ := extra_touched q
    exact ⟨_,_,c,d,(Prod.mk.inj z).1,(Prod.mk.inj z).2,q⟩
  refine migrate (r:=node g) (f:=id) ?_ (fun i j m t => (s _ _ m t).mpr) a b
  intro i j h
  obtain ⟨c,d⟩ := extra_touched h
  exact ⟨_,_,c,d,rfl,rfl,List.mem_map.mpr ⟨_,h,rfl⟩⟩

end
end Reach.Poll
