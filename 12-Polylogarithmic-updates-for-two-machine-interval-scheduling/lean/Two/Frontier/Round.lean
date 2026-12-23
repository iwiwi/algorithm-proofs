module
public import Two.Frontier.LabelFind

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

def play (b : Bool) : List Ticket → Shelf → Result
  | [],s => ⟨s,[],1⟩
  | x::xs,s =>
    let p := step ⟨x,b⟩ s
    let q := play b xs p.tree
    ⟨q.tree,p.affected++q.affected,p.fee+q.fee⟩

def initial (b : Bool) (xs l : List Ticket) := if b then l else xs++l
def finalList (b : Bool) (xs l : List Ticket) := if b then xs++l else l
def rest (b : Bool) (x : Ticket) (l : List Ticket) := if b then x::l else l

structure Recipe (s : Shelf) (b : Bool) (xs l : List Ticket) : Prop where
  good : s.Good
  small : Small xs
  perm : s.items.Perm (initial b xs l)
  nodup : ((xs++l).map Ticket.key).Nodup
  room : (xs++l).length ≤ s.room

structure Played (s : Shelf) (b : Bool) (xs l : List Ticket) (p : Result) : Prop where
  good : p.tree.Good
  height : p.tree.height=s.height
  content : p.tree.items.Perm (finalList b xs l)
  subset : p.affected ⊆ xs++l
  stable : ∀ z x, x ∈ data z s → x.tag ∉ p.affected → x ∈ data z p.tree
  len : p.affected.length+1 ≤ p.fee
  bound : p.fee+2*p.tree.reserve ≤ 2*s.reserve+14*(s.height+1)*xs.length+1

variable {s : Shelf} {b : Bool} {x : Ticket} {xs l : List Ticket}

theorem Recipe.legal (h : Recipe s b (x::xs) l) :
    (Mark.mk x b).fresh s.items ∧ s.fits ⟨x,b⟩ := by
  have g := h.room
  have u := h.perm
  have v := h.nodup
  rw [List.cons_append,List.map_cons,List.nodup_cons] at v
  rw [List.cons_append,List.length_cons,List.length_append] at g
  cases b
  · exact ⟨by simp [Mark.fresh],by
      have e : s.count=(x::xs++l).length := u.length_eq
      simp only [fits,e,Bool.toNat_false,Nat.add_zero]; exact h.room⟩
  · have e : s.items.Perm l := u
    refine ⟨fun _ t m q => v.1 (List.mem_map.mpr
      ⟨t,List.mem_append_right _ (e.mem_iff.mp m),q⟩),?_⟩
    simp only [fits,count,e.length_eq,Bool.toNat_true]
    omega

theorem Recipe.first (h : Recipe s b (x::xs) l) :
    Correct ⟨x,b⟩ s (step ⟨x,b⟩ s) :=
  step_correct h.good (h.small _ (.head _)) h.legal.1 h.legal.2

theorem rest_perm (b : Bool) (xs : List Ticket) (x : Ticket) (l : List Ticket) :
    (xs++rest b x l).Perm (if b then (x::xs)++l else xs++l) := by
  cases b
  · exact List.Perm.refl _
  · exact List.perm_middle

theorem Recipe.tail (h : Recipe s b (x::xs) l) :
    Recipe (step ⟨x,b⟩ s).tree b xs (rest b x l) := by
  have h₁ := h.first
  have v := h.nodup
  have k := h.room
  rw [List.cons_append,List.map_cons,List.nodup_cons] at v
  refine ⟨h₁.good,fun t m => h.small t (.tail _ m),h₁.content.trans ?_,?_,?_⟩
  · have u := h.perm
    cases b
    · let a := Mark.mk x false
      have p : (xs++l).filter a.keep=xs++l := List.filter_eq_self.mpr
        (fun t m => decide_eq_true (fun q => v.1 (List.mem_map.mpr ⟨t,m,q⟩)))
      change (s.items.filter a.keep).Perm (xs++l)
      apply (u.filter a.keep).trans
      change ((x::(xs++l)).filter a.keep).Perm _
      rw [List.filter_cons,ite_eq_right (by simp [a,Mark.keep]),p]
    · exact List.Perm.cons _ u
  · rw [((rest_perm b xs x l).map Ticket.key).nodup_iff]
    split
    · exact h.nodup
    · exact v.2
  · rw [Shelf.room,h₁.height,(rest_perm b xs x l).length_eq]
    split
    · exact k
    · exact Nat.le_trans (Nat.le_succ _) k

theorem Recipe.play (h : Recipe s b xs l) : Played s b xs l (Shelf.play b xs s) := by
  induction xs generalizing s l with
  | nil =>
    rw [Shelf.play]
    have y : initial b [] l = finalList b [] l := by cases b <;> rfl
    exact ⟨h.good,rfl,by rw [←y]; exact h.perm,List.nil_subset _,fun _ _ m _ => m,
      Nat.le_refl _,by simp [Nat.add_comm]⟩
  | cons x xs ih =>
    have u := h.first
    have y := ih h.tail
    have p : (finalList b xs (rest b x l)).Perm (finalList b (x::xs) l) := by
      cases b
      · exact List.Perm.refl _
      · exact List.perm_middle
    have a : initial b (x::xs) l ⊆ (x::xs)++l := by
      unfold initial; split
      · exact fun _ m => List.mem_append_right _ m
      · exact List.Subset.refl _
    rw [Shelf.play]
    refine ⟨y.good,y.height.trans u.height,y.content.trans p,?_,?_,?_,?_⟩
    · intro t m
      rw [List.mem_append] at m
      rcases m with m|m
      · exact a (h.perm.mem_iff.mp (u.subset m))
      · have w := (rest_perm b xs x l).mem_iff.mp (y.subset m)
        split at w
        · exact w
        · exact .tail _ w
    · intro z v m r
      rw [List.mem_append,not_or] at r
      exact y.stable z v (u.stable z v m r.1) r.2
    · have := u.len; have := y.len
      simp only [List.length_append]; omega
    · have v := y.bound
      rw [u.height] at v
      have := u.bound
      simp only [List.length_cons,Nat.mul_succ _ xs.length]
      omega

end Two.Label.Shelf
