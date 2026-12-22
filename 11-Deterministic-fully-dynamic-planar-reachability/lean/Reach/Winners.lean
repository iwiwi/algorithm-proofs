module
public import Reach.Sectors

@[expose] public section

/-! Scan a list of candidate rows. The winner has the earliest
first-sector hit among all rows hitting both given sectors. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}
variable {R : Fin n → Row} {c : Nat} {F G : Nat → Option Nat}

structure Hit where
  source : Nat
  left : Nat
  right : Nat

def prefer (w : Hit) : Option Hit → Option Hit
  | none => some w
  | some y => if w.left ≤ y.left then some w else some y

def candidates (F G : Nat → Option Nat) : List Nat → Option Hit
  | [] => none
  | i::L =>
    let h := candidates F G L
    match F i,G i with
    | some x,some y => prefer ⟨i,x,y⟩ h
    | _,_ => h

def allowed (R : Fin n → Row) (a b c d : Nat) (L : List Nat) (w : Hit) :=
  w.source ∈ L ∧ Slice R a b w.source w.left ∧ Slice R c d w.source w.right

structure Winner (R : Fin n → Row) (a b c d : Nat) (L : List Nat) (u : Option Hit) : Prop where
  sound : ∀ w, u = some w → allowed R a b c d L w
  low : ∀ w, allowed R a b c d L w → ∃ z, u = some z ∧ z.left ≤ w.left

theorem opt {u} (w y : Hit) (e : prefer w u = some y) :
    y = w ∨ u = some y := by
  cases u <;> simp [prefer] at * <;> grind

theorem both (w : Hit) (u : Option Hit) :
    ∃ y, prefer w u = some y ∧ y.left ≤ w.left ∧ ∀ z, u = some z → y.left ≤ z.left := by
  cases u with
  | none => exact ⟨_,rfl,Nat.le_refl _,by simp⟩
  | some z =>
    simp only [prefer]
    split
    · rename_i t
      exact ⟨_,rfl,Nat.le_refl _,fun _ e => Option.some.inj e ▸ t⟩
    exact ⟨_,rfl,by omega,fun _ e => Option.some.inj e ▸ Nat.le_refl _⟩

theorem best (f : Hits R a b F) (g : Hits R c d G) (q : ∀ i, i ∈ v → i < n) :
    Winner R a b c d v (candidates F G v) := by
  induction v with
  | nil => unfold candidates; exact ⟨by simp,by simp [allowed]⟩
  | cons i L ih =>
    have u : i < n := q _ (.head _)
    have r := ih (fun _ t => q _ (.tail _ t))
    have keep (w) (m : candidates F G L = some w) : allowed R a b c d (i::L) w := by
      obtain ⟨s,t,z⟩ := r.sound w m
      exact ⟨.tail _ s,t,z⟩
    have lose (w) (t : allowed R a b c d (i::L) w) :
        (∃ x y, F i = some x ∧ G i = some y ∧ x ≤ w.left) ∨
        ∃ z, candidates F G L = some z ∧ z.left ≤ w.left := by
      obtain ⟨h,t,v⟩ := t
      rcases List.mem_cons.mp h with e|e
      · subst i
        obtain ⟨_,m,j⟩ := f.min _ _ t
        obtain ⟨_,p,_⟩ := g.min _ _ v
        exact .inl ⟨_,_,m,p,j⟩
      exact .inr (r.low w ⟨e,t,v⟩)
    rw [candidates]
    split
    · rename_i x y ef eg
      constructor
      · intro w m
        rcases opt _ _ m with e|e
        · subst w; exact ⟨.head _,f.exact _ _ u ef,g.exact _ _ u eg⟩
        exact keep _ e
      intro w t
      obtain ⟨h,p,s,l⟩ := both ⟨i,x,y⟩ (candidates F G L)
      refine ⟨h,p,?_⟩
      rcases lose _ t with ⟨x',_,m,_,o⟩|⟨z,m,o⟩
      · obtain rfl := Option.some.inj (m.symm.trans ef)
        exact Nat.le_trans s o
      exact Nat.le_trans (l _ m) o
    refine ⟨keep,fun w t => (lose _ t).resolve_left ?_⟩
    rintro ⟨x,y,m,o,_⟩; grind

end Reach.Brush
