module
public import Two.Frontier.Shelf

@[expose] public section
namespace Two.Label

def routes (l : List Ticket) (k : Letter) : Bool :=
  match l with
  | [] => true
  | x::_ => decide (k < x.key)

theorem before_right {l : List Ticket} {k : Letter} (h : Rising l) (r : routes l k) :
    ∀ a ∈ l, k < a.key := by
  cases l with
  | nil => simp
  | cons t l =>
    have q := of_decide_eq_true r
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact q
    · exact lt_trans q ((List.pairwise_cons.mp h).1 _ m)

theorem after_left {a b : List Ticket} {k : Letter} (h : apart a b) (r : ¬routes b k) :
    ∀ x ∈ a, x.key < k := by
  cases b with
  | nil => exact False.elim (r rfl)
  | cons t l =>
    intro x m
    have e := h _ m t (.head _)
    rcases tri k t.key with s|s|s
    · exact False.elim (r (decide_eq_true s))
    · rwa [s]
    · exact lt_trans e s

/-- Insertion of a fresh key or removal of a key. Redundant removals
are harmless for this local operation. -/
structure Mark where
  tag : Ticket
  add : Bool

namespace Mark

variable (u : Mark)

def keep (t : Ticket) := decide (t.key ≠ u.tag.key)
def splice (l : List Ticket) := if u.add then u.tag::l else l.filter u.keep
def sorted (l : List Ticket) := (u.splice l).mergeSort priority
def fresh (l : List Ticket) := u.add → ∀ t ∈ l, t.key ≠ u.tag.key

theorem perm (l : List Ticket) : (u.sorted l).Perm (u.splice l) := List.mergeSort_perm ..

theorem sub {l : List Ticket} {t : Ticket} (m : t ∈ u.splice l) :
    t = u.tag ∨ t ∈ l := by
  rw [splice] at m
  split at m
  · exact List.mem_cons.mp m
  · exact .inr (List.mem_filter.mp m).1

theorem len (l : List Ticket) :
    (u.splice l).length ≤ l.length + u.add.toNat := by
  rw [splice]
  split
  next h => simp [h]
  next h => exact Nat.le_trans (List.length_filter_le ..) (Nat.le_add_right ..)

theorem left {a b : List Ticket} (h : ∀ t ∈ b, u.tag.key < t.key) :
    (u.splice a ++ b).Perm (u.splice (a++b)) := by
  unfold splice
  have e : b.filter u.keep = b := List.filter_eq_self.mpr
    (fun t m => decide_eq_true (fun q => irrefl _ (show u.tag.key < u.tag.key by
      have := h t m; rwa [q] at this)))
  split <;> simp [e]

theorem right {a b : List Ticket} (h : ∀ t ∈ a, t.key < u.tag.key) :
    (a ++ u.splice b).Perm (u.splice (a++b)) := by
  unfold splice
  have e : a.filter u.keep = a := List.filter_eq_self.mpr
    (fun t m => decide_eq_true (fun q => irrefl _ (show u.tag.key < u.tag.key by
      have := h t m; rwa [q] at this)))
  split
  · exact List.perm_middle
  · simp [e]

theorem small {l : List Ticket} (h : Small l) (k : u.tag.role<3) : Small (u.sorted l) := by
  intro t m
  rcases u.sub ((u.perm l).mem_iff.mp m) with rfl|m
  · exact k
  · exact h _ m

theorem order {l : List Ticket} (h : Rising l) (k : u.fresh l) : Rising (u.sorted l) := by
  have n : ((u.splice l).map Ticket.key).Nodup := by
    have f : l.Pairwise (fun a b => a.key ≠ b.key) :=
      h.imp (fun {a b} r (q : a.key=b.key) => irrefl _ (show a.key < a.key by rwa [←q] at r))
    rw [splice]
    split
    next p =>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr f)⟩
      intro e
      obtain ⟨a,m,x⟩ := List.mem_map.mp e
      exact k p a m x
    · exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (f.filter _))
  have x := List.pairwise_mergeSort priority_trans
    (fun a b => Bool.or_eq_true_iff.mpr (priority_total a b)) (u.splice l)
  have y := n.perm ((u.perm l).map _).symm
  have z := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp y)
  apply (x.and z).imp
  rintro a b ⟨m,r⟩
  exact (lt_or_gt r).resolve_right (of_decide_eq_true m)

end Mark

namespace Shelf

structure Result where
  tree : Shelf
  affected : List Ticket
  fee : Nat

def pack (u : Mark) (s : Shelf) : Result :=
  ⟨balance s.height (u.sorted s.items),s.items,s.count+1⟩

def fits (s : Shelf) (u : Mark) := s.count+u.add.toNat≤s.room
instance (s : Shelf) (u : Mark) : Decidable (fits s u) := by unfold fits; infer_instance

def Result.onLeft (p : Result) (b : Shelf) : Result :=
  ⟨fork p.tree b,p.affected,p.fee+1⟩

def Result.onRight (a : Shelf) (p : Result) : Result :=
  ⟨fork a p.tree,p.affected,p.fee+1⟩

def step (u : Mark) : Shelf → Result
  | tray l => pack u (tray l)
  | fork a b =>
    if routes b.items u.tag.key then
      if a.fits u then (step u a).onLeft b else pack u (fork a b)
    else
      if b.fits u then (step u b).onRight a else pack u (fork a b)

variable {u : Mark} {s a b : Shelf} {p : Result}

structure Correct (u : Mark) (s : Shelf) (p : Result) : Prop where
  good : p.tree.Good
  height : p.tree.height=s.height
  content : p.tree.items.Perm (u.splice s.items)
  subset : p.affected ⊆ s.items
  stable : ∀ z x, x ∈ data z s → x.tag ∉ p.affected → x ∈ data z p.tree
  len : p.affected.length+1 ≤ p.fee
  bound : p.fee+2*p.tree.reserve ≤ 2*s.reserve+14*(s.height+1)

theorem Correct.limit (r : Correct u s p) :
    p.tree.count ≤ s.count + u.add.toNat := by
  rw [count,r.content.length_eq]
  exact u.len _

theorem pack_correct (h : s.Good) (k : u.tag.role<3) (f : u.fresh s.items)
    (g : s.fits u) (w : s.count ≤ 4+2*(s.reserve-s.debt)) :
    Correct u s (pack u s) := by
  have m : (u.sorted s.items).length ≤ s.count+u.add.toNat := by
    rw [(u.perm _).length_eq]; exact u.len _
  obtain ⟨c,d⟩ := balanced_good (Nat.le_trans m g) (u.small h.small k) (u.order h.order f)
  refine ⟨c,balanced_height ..,?_,List.Subset.refl _,?_,Nat.le_refl _,?_⟩
  · simp only [pack,balanced_items]; exact u.perm _
  · intro z x y n
    apply False.elim
    apply n
    change x.tag ∈ s.items
    rw [← data_tags z s]; exact List.mem_map_of_mem y
  · simp only [pack,d,excess]
    have := owes s
    unfold debt excess at *
    have : u.add.toNat≤1 := by cases u.add <;> decide
    omega

theorem full_child {a b : Shelf} (h : (fork a b).Good)
    (e : ¬ a.fits u ∨ ¬ b.fits u) :
    (fork a b).count ≤ 4+2*((fork a b).reserve-(fork a b).debt) := by
  rw [Good] at h
  have l := ratio a.height
  rw [reserve]
  have k := h.2.2.2.2
  rw [room,height] at k
  have c := owes a
  have d := owes b
  have : u.add.toNat≤1 := by cases u.add <;> decide
  unfold fits room at e
  unfold debt excess at c d
  rw [←h.2.2.1] at e d
  omega

theorem fork_count (a b : Shelf) : (fork a b).count=a.count+b.count := List.length_append

theorem step_correct (h : s.Good) (k : u.tag.role<3) (f : u.fresh s.items)
    (g : s.fits u) : Correct u s (step u s) := by
  induction s with
  | tray l =>
    rw [step]
    refine pack_correct h k f g ?_
    have y := h.limit
    simp [room,height,capacity] at y
    omega
  | fork a b x y =>
    have good := h
    rw [Good] at h
    rw [step]
    have ra : u.add.toNat ≤ 1 := by cases u.add <;> decide
    have fits := g
    rw [Shelf.fits,fork_count,room,height] at g
    split
    next left =>
      split
      next ga =>
        have t := x h.1 (fun r t m => f r _ (List.mem_append_left _ m)) ga
        have l := before_right h.2.1.order left
        have p : apart (step u a).tree.items b.items := by
          intro v m z n
          rcases u.sub (t.content.mem_iff.mp m) with rfl|m
          · exact l _ n
          · exact h.2.2.2.1 _ m _ n
        have d := t.limit
        refine ⟨?_,?_,?_,?_,?_,Nat.le.step t.len,?_⟩
        · simp only [Result.onLeft,Good,fork_count,room,height,t.height]
          exact ⟨t.good,h.2.1,h.2.2.1,p,by omega⟩
        · simp [Result.onLeft,height,t.height]
        · exact (t.content.append_right _).trans (u.left l)
        · exact fun _ m => List.mem_append_left _ (t.subset m)
        · intro z v m n
          rw [data,List.mem_append] at m
          simp only [Result.onLeft,data,List.mem_append,t.height]
          exact m.imp_left (fun q => t.stable z v q n)
        · have w := t.bound
          simp only [Result.onLeft,reserve,debt,excess,height,t.height,fork_count]
          omega
      next no => exact pack_correct good k f fits (full_child good (.inl no))
    next right =>
      split
      next gb =>
        have t := y h.2.1 (fun r t m => f r _ (List.mem_append_right _ m)) gb
        have l := after_left h.2.2.2.1 right
        have p : apart a.items (step u b).tree.items := by
          intro v m z n
          rcases u.sub (t.content.mem_iff.mp n) with rfl|n
          · exact l _ m
          · exact h.2.2.2.1 _ m _ n
        have d := t.limit
        refine ⟨?_,?_,?_,?_,?_,Nat.le.step t.len,?_⟩
        · simp only [Result.onRight,Good,fork_count,room,height,t.height]
          exact ⟨h.1,t.good,h.2.2.1,p,by omega⟩
        · rfl
        · exact (t.content.append_left _).trans (u.right l)
        · exact fun _ m => List.mem_append_right _ (t.subset m)
        · intro z v m n
          rw [data,List.mem_append] at m
          simp only [Result.onRight,data,List.mem_append]
          exact m.imp_right (fun q => t.stable _ v q n)
        · have w := t.bound
          simp only [Result.onRight,reserve,debt,excess,height,fork_count]
          omega
      next no => exact pack_correct good k f fits (full_child good (.inr no))

end Shelf
end Two.Label
