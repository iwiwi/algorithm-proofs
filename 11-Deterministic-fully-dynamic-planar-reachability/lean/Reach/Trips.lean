module
public import Reach.Double

@[expose] public section

/-! A closed facial walk marked at a list of stops in traversal order.
Unmarked vertices, and subwalks repeated on the same face, are allowed. -/
namespace Reach.Words
open Flux

variable {V E A B : Type} {p : Ends V E} {x y z : V} {l k : List E} {s t : List V}

inductive Trip (p : Ends V E) : V → V → List E → List V → Prop where
  | endAt {x y w} : Walk p x y w → Trip p x y w []
  | visit {x y u a b v} : Walk p x u a → Trip p u y b v → Trip p x y (a++b) (u::v)

theorem Trip.walk (h : Trip p x y l s) : Walk p x y l := by
  induction h with
  | endAt h => exact h
  | visit r _ ih => exact compose r ih

theorem Trip.before (a : Walk p z x k) (h : Trip p x y l s) :
    Trip p z y (k++l) s := by
  cases h with
  | endAt w => exact .endAt (compose a w)
  | visit u r => rw [← List.append_assoc]; exact .visit (compose a u) r

theorem Trip.follow (a : Trip p x y l s) (b : Trip p y z k t) :
    Trip p x z (l++k) (s++t) := by
  induction a with
  | endAt w => exact b.before w
  | visit u _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .visit u (ih b)

theorem Trip.restrict (h : Trip p x y l s) (m : t.Sublist s) :
    Trip p x y l t := by
  induction m generalizing x l with
  | slnil => exact h
  | cons _ _ ih =>
    cases h with
    | visit w v => exact (ih v).before w
  | cons_cons _ _ ih =>
    cases h with
    | visit w v => exact .visit w (ih v)

theorem Trip.pair {a b : V} (h : Trip p x x l [a,b]) :
    ∃ i j, l.Perm (i++j) ∧ Walk p a b i ∧ Walk p b a j := by
  classical
  cases h with
  | @visit _ _ _ a1 _ _ first next =>
    cases next with
    | @visit _ _ _ a2 a3 _ second endw =>
      cases endw with
      | endAt last =>
        exact ⟨a2,a3++a1,List.perm_append_comm.trans
          (by simp [List.append_assoc]),second,compose last first⟩

theorem Trip.four {a b c d : V} (h : Trip p x x l [a,b,c,d]) :
    Circuit p l a b c d := by
  classical
  cases h with
  | @visit _ _ _ i _ _ w h =>
    cases h with
    | @visit _ _ _ j _ _ u h =>
      cases h with
      | @visit _ _ _ k _ _ v h =>
        cases h with
        | @visit _ _ _ r t _ s h =>
          cases h with
          | endAt last =>
            exact ⟨j,k,r,t++i,List.perm_append_comm.trans
              (by simp [List.append_assoc]),u,v,s,compose last w⟩

theorem Trip.rename (q : Ends A B) (f : V → A) (g : E → B)
    (h : ∀ e x y, joins p e x y → joins q (g e) (f x) (f y)) (a : Trip p x y l s) :
    Trip q (f x) (f y) (l.map g) (s.map f) := by
  induction a with
  | endAt w => exact .endAt (convert _ _ _ h w)
  | visit w _ ih =>
    rw [List.map_append,List.map_cons]
    exact .visit (convert _ _ _ h w) ih

def stops (pos : Nat → V) (n : Nat) := (List.range n).map pos

theorem stops_member (pos : Nat → V) {n i : Nat} (lt : i < n) : pos i ∈ stops pos n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩

theorem subrange {i n : Nat} (h : i ≤ n) : (List.range i).Sublist (List.range n) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | @step n _ ih =>
    rw [List.range_succ]
    exact ih.trans (List.sublist_append_left _ _)

theorem next_index {m : List Nat} {i n : Nat} (h : m.Sublist (List.range i))
    (lt : i < n) : (m++[i]).Sublist (List.range n) := by
  have t := subrange lt
  rw [List.range_succ] at t
  exact (h.append_right _).trans t

theorem indices {i j k r n : Nat} (a : i < j) (b : j < k) (c : k < r) (d : r < n) :
    [i,j,k,r].Sublist (List.range n) :=
  next_index (m := [i,j,k])
    (next_index (m := [i,j]) (next_index (m := [i]) (List.singleton_sublist.mpr
      (List.mem_range.mpr a)) b) c) d

theorem rim {pos : Nat → V} {n : Nat} (h : Trip p x x l (stops pos n)) : Rim p l pos n := by
  intro i j k r a b c d
  exact (h.restrict ((indices a b c d).map pos)).four

theorem order_pair {a b : V} (f : a ∈ s) (g : b ∈ s) (d : a ≠ b) :
    [a,b].Sublist s ∨ [b,a].Sublist s := by
  induction s with
  | nil => contradiction
  | cons u t ih =>
    rcases List.mem_cons.mp f with rfl|kf
    · exact .inl ((List.singleton_sublist.mpr
        ((List.mem_cons.mp g).resolve_left (Ne.symm d))).cons_cons _)
    rcases List.mem_cons.mp g with rfl|kg
    · exact .inr ((List.singleton_sublist.mpr kf).cons_cons _)
    · exact (ih kf kg).imp (fun h => h.cons _) (fun h => h.cons _)

theorem chord {a b : V} (h : Trip p x x l s) (f : a ∈ s) (g : b ∈ s) :
    ∃ i j, l.Perm (i++j) ∧ Walk p a b i ∧ Walk p b a j := by
  by_cases k : a = b
  · subst b
    have e := h.restrict (List.singleton_sublist.mpr f)
    cases e with
    | visit first last => exact ⟨[],_,List.perm_append_comm,.nil _,compose last.walk first⟩
  rcases order_pair f g k with t|t
  · exact (h.restrict t).pair
  · obtain ⟨u,v,m,r,s⟩ := (h.restrict t).pair
    exact ⟨v,u,m.trans List.perm_append_comm,s,r⟩

end Reach.Words
