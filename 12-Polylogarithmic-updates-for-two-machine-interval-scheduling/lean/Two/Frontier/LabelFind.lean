module
public import Two.Frontier.BindingsRun

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

def upto (k : Letter) (t : Ticket) := decide (¬ k<t.key)
def matchKey (k : Letter) (t : Ticket) := decide (t.key=k)

theorem lay_found {z : Int} {l : List Ticket} {x : Row} (h : Rising l) (m : x ∈ lay z l) :
    x.pos=z+(l.filter (upto x.key)).length ∧ l.filter (matchKey x.key)=[x.tag] := by
  induction l generalizing z with
  | nil => contradiction
  | cons t l ih =>
    rw [lay,List.mem_cons] at m
    rw [Rising,List.pairwise_cons] at h
    rcases m with rfl|m
    · have f : l.filter (upto t.key)=[] := List.filter_eq_nil_iff.mpr (by
        intro y g; simp [upto,h.1 _ g])
      have e : l.filter (matchKey t.key)=[] := List.filter_eq_nil_iff.mpr (by
        intro y g; have p := h.1 y g
        simp only [matchKey,decide_eq_true_eq]
        intro r; rw [r] at p; exact irrefl _ p)
      rw [List.filter_cons,List.filter_cons]
      simp [Row.key,f,e,show upto t.key t=true by simp [upto,irrefl],
        show matchKey t.key t=true by simp [matchKey]]
    have r : x.tag ∈ l := by rw [←lay_tags (z+1) l]; exact List.mem_map_of_mem m
    have p : t.key < x.key := h.1 _ r
    have e : x.key < t.key → False := fun q => irrefl _ (lt_trans p q)
    have n : t.key ≠ x.key := fun q => irrefl _ (show x.key < x.key by rwa [q] at p)
    have a := ih h.2 m
    rw [List.filter_cons,List.filter_cons]
    simp [show upto x.key t=true from decide_eq_true e,show matchKey x.key t=false by simp [matchKey,n],a.2]
    omega

def go (s : Shelf) (z : Int) (k : Letter) :=
  if routes s.second.items k then z else z+span s.first.height

theorem select_found {z : Int} {s : Shelf} {x : Row} (h : s.Good) (b : ¬s.bottom)
    (m : x∈data z s) :
    x ∈ data (s.go z x.key) (s.select x.key) := by
  have v := parts h b
  rw [above b,data,List.mem_append] at m
  unfold go select
  split
  next q =>
    refine m.resolve_right (fun n => ?_)
    have k := before_right v.2.1.order q x.tag
    rw [←data_tags (z+span s.first.height) s.second] at k
    exact irrefl _ (k (List.mem_map_of_mem n))
  next q =>
    refine m.resolve_left (fun n => ?_)
    have k := after_left v.2.2.2.2.1 q x.tag
    rw [←data_tags z s.first] at k
    exact irrefl _ (k (List.mem_map_of_mem n))

def letter (k : Letter) := pair (sym k.value) (pair (num k.role) (sym k.id))
def row (x : Row) := pair (num x.pos) x.tag.cell

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {s : I → Shelf} {k : I → Letter} {z : I → Int} {x : I → Row}

def View.go (v : View 0 D s) (a : Word 0 D z) (w : Seen 0 D k) (b : ∀ i, ¬(s i).bottom) :
    Word 1 D (fun i => (s i).go (z i) (k i)) := by
  obtain ⟨l,r⟩ := v.fork b
  exact ((r.route w).raiseTo 1).word a.next (a.next.add ((Word.int D 4).mul (l.level.power l.small)))

def View.findLeaf (v : View 0 D s) (a : Word 0 D z) (w : Seen 0 D (fun i => (x i).key))
    (b : ∀ i, (s i).bottom) (m : ∀ i, x i∈data (z i) (s i)) :
    Fast 0 D (fun i => row (x i)) := by
  have g (i : I) : Small (s i).items ∧ Rising (s i).items ∧ (s i).items.length≤4 := by
    have t := v.good i
    rw [Shelf.leaf (b i),Good] at t
    exact t
  have d := fun i => lay_found (z:=z i) (x:=x i) (g i).2.1 (by
    have t := m i; rw [Shelf.leaf (b i)] at t; exact t)
  have u : Stream 0 D (fun _ => 1) (fun i => (s i).items) (fun _ => Ticket.cell) :=
    ⟨v.leaf b,((Poly.fixed D 4).mono (fun i => (g i).2.2)).budget⟩
  have f : Stream 0 D (fun _ => 1) (fun i => (s i).items.filter (upto (x i).key))
      (fun _ => Ticket.cell) := by
    apply u.filter
    intro J E e r t l h
    exact ((w.atCtx r).lt (seenTicket h (fun j => (g _).1 _ (l j)))).neg.iff (by simp [upto])
  have p : Word 0 D (fun i => ((s i).items.filter (upto (x i).key)).length) := by
    have y : Short D (fun i => ((s i).items.filter (upto (x i).key)).length) := v.len.small.mono
      (by intro i; simp [count,List.length_filter_le])
    exact ⟨f.length y,y⟩
  have y : Stream 0 D (fun _ => 1) (fun i => (s i).items.filter (matchKey (x i).key))
      (fun _ => Ticket.cell) := by
    apply u.filter
    intro J E e r t l h
    have q := seenTicket h (fun j => (g _).1 _ (l j))
    have a := w.atCtx r
    apply ((a.lt q).or (q.lt a)).neg.iff
    intro j
    rw [matchKey,decide_eq_true_eq]
    rcases tri (t j).key (x (e j)).key with g|g|g
    · exact iff_of_false (fun q => q (.inr g)) (fun p => by rw [p] at g; exact irrefl _ g)
    · rw [g]; simp [irrefl]
    · exact iff_of_false (fun q => q (.inl g)) (fun p => by rw [p] at g; exact irrefl _ g)
  have r : Fast 0 D (fun i => pair (x i).tag.cell nil) :=
    y.read.eq (fun i => by rw [(d i).2]; rfl)
  exact ((a.add p).eq (fun i => (d i).1.symm)).read.both r.left

structure Find where
  s : Shelf
  z : Int
  x : Row
  good : s.Good
  hit : x∈data z s
  cap : Nat
  enough : s.height+bits x.pos+2 ≤ cap
  nonneg : 0 ≤ z

namespace Find

def ctx : Context Find where
  input i := pair (letter i.x.key) (pair (num i.z) (pair (num i.s.height) i.s.bytes))
  size i := i.cap
  ample i := by have := i.enough; omega

def more (i : Find) := ¬i.s.bottom
def price (i : Find) := i.s.height+1

def view : View 0 ctx Find.s := by
  have u : Poly ctx (fun i => i.s.height) := (Poly.size ctx).mono (fun i => by
    change i.s.height≤i.cap; have := i.enough; omega)
  exact ⟨Find.good,⟨(Fast.input ctx).right.right.left,Short.nat u⟩,u,(Fast.input ctx).right.right.right⟩

def start : Word 0 ctx Find.z :=
  ⟨(Fast.input ctx).right.left,Short.toShort (fun i => Nat.le_trans (bits_mono (by
    have := i.nonneg; have := (data_bounds i.good i.hit).1; omega)) (show bits i.x.pos ≤ i.cap by
      have := i.enough; omega))⟩

def key : Seen 0 ctx (fun i => i.x.key) := by
  have v : Fast 0 ctx (fun i => pair (sym i.x.key.value)
      (pair (num i.x.key.role) (sym i.x.key.id))) := (Fast.input ctx).left
  refine ⟨v.left,⟨v.right.left,(Short.int ctx 3).mono ?_⟩,v.right.right⟩
  intro i
  have h := i.good.small i.x.tag (by
    rw [← data_tags i.z i.s]; exact List.mem_map_of_mem i.hit)
  change Int.natAbs (i.x.tag.role : Int) ≤ _
  simp; omega

def child (i : Subtype more) : Find :=
  let p := select_props i.val.good i.property i.val.x.key
  ⟨i.val.s.select i.val.x.key,i.val.s.go i.val.z i.val.x.key,i.val.x,p.1,
    select_found i.val.good i.property i.val.hit,i.val.cap,by
      rw [p.2.1]; have := i.val.enough; omega,by
      have := i.val.nonneg
      have := span_pos i.val.s.first.height
      unfold go; split <;> omega⟩

def algo : Work 1 ctx price (fun i => row i.x) := by
  apply Work.path (p:=more) (view.stop.neg.raiseTo 1) child (fun _ => rfl) (fun _ => 1)
  · intro i
    have v := select_props i.val.good i.property i.val.x.key
    have a : i.val.s.height≠0 := i.property
    simp only [price,child,v.2.1]; omega
  · have r := Access.reject ctx more
    exact ((view.atCtx r).findLeaf (start.atCtx r) (key.atCtx r)
      (fun i => Classical.byContradiction i.property)
      (fun i => i.val.hit)).raiseTo 1 |>.weaken (fun _ => Nat.succ_pos _)
  · have r := Access.keep ctx more
    have b := (view.atCtx r).select (key.atCtx r) (fun i => i.property)
    have z := (view.atCtx r).go (start.atCtx r) (key.atCtx r) (fun i => i.property)
    exact ((Fast.input (d:=1) (ctx.keep more)).left).both (z.read.both ((b.level.read.both b.read).raiseTo 1))
  · exact Fast.last _ _

end Find

def View.find (v : View 1 D s) (w : Seen 2 D (fun i => (x i).key))
    (m : ∀ i, x i∈data 0 (s i)) : Fast 2 D (fun i => row (x i)) := by
  have b : Short D (fun i => (x i).pos) :=
    ((Short.int D 4).mul v.small.powTwo).mono (fun i => by
      have := data_bounds (v.good i) (m i)
      have := span_pos (s i).height
      unfold span at *; omega)
  have y := (Find.algo.fast ((Poly.size Find.ctx).mono (by
    intro i; change i.s.height+1≤i.cap; have := i.enough; omega))).fromContext (E:=D)
    (fun i => ⟨s i,0,x i,v.good i,m i,_,Nat.le_refl _,Int.le_refl _⟩)
    ((w.value.both (w.role.read.both w.id)).both ((Word.int D 0).read.both ((v.level.read.both v.read).raiseTo 2)))
    ((v.small.add b).add (.const D 2))
  exact y

end Two.Label.Shelf
