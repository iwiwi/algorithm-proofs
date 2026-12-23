module
public import Two.Listing.Join

@[expose] public section

variable {δ : Nat}
namespace Two.Label.Shelf

open Machine Cell

def top : List Ticket → Cell
  | [] => nil
  | a::_ => a.cell

/-- Body fields are always pairs. At a leaf or an empty subtree the
first component is null. At any populated branch it is a child record.
The constant blank can be shared by all empty subtrees. -/
def frame (n : Nat) (head body hi : Cell) :=
  pair hi (pair (num n) (pair head (if n=0 then pair nil nil else body)))

def bytes : Shelf → Cell
  | tray l => frame l.length (top l) (pair nil (serial Ticket.cell l)) (Rope.page l).bytes
  | fork a b => frame (a.count+b.count) (top (a.items++b.items)) (pair a.bytes b.bytes)
      (fork a b).packed.bytes

def body : Shelf → Cell
  | tray l => pair nil (serial Ticket.cell l)
  | fork a b => pair a.bytes b.bytes

def first : Shelf → Shelf
  | tray l => tray l
  | fork a _ => a

def second : Shelf → Shelf
  | tray _ => tray []
  | fork _ b => b

def bottom (s : Shelf) := s.height = 0

theorem format (s : Shelf) : s.bytes=frame s.count (top s.items) s.body s.packed.bytes := by
  cases s with
  | tray => rfl
  | fork => rw [bytes,fork_count]; rfl

def blank := frame 0 nil nil (Rope.page []).bytes

theorem vacant {s : Shelf} (e : s.count=0) : s.bytes=blank := by
  have v : s.items=[] := List.length_eq_zero_iff.mp e
  simp [format,e,v,top,blank,frame,packed_empty e]

theorem above {s : Shelf} (g : ¬s.bottom) : s=fork s.first s.second := by
  cases s
  · exact False.elim (g rfl)
  · rfl

theorem leaf {s : Shelf} (g : s.bottom) : s=tray s.items := by
  cases s
  · rfl
  · contradiction

theorem parts {s : Shelf} (g : s.Good) (r : ¬s.bottom) :
    s.first.Good ∧ s.second.Good ∧ s.first.height=s.height-1 ∧
    s.second.height=s.height-1 ∧ apart s.first.items s.second.items ∧
    s.count=s.first.count+s.second.count := by
  cases s with
  | tray => exact False.elim (r rfl)
  | fork a b =>
    rw [Good] at g
    simp only [first,second,height,Nat.add_sub_cancel,fork_count]
    exact ⟨g.1,g.2.1,trivial,g.2.2.1.symm,g.2.2.2.1,trivial⟩

theorem get_body {s : Shelf} (h : ¬s.bottom) :
    (if s.count=0 then pair blank blank else if s.count=0 then pair nil nil else s.body) =
      pair s.first.bytes s.second.bytes := by
  cases s with
  | tray => exact False.elim (h rfl)
  | fork a b =>
    rw [fork_count]
    by_cases z : a.count+b.count=0
    · simp [z,first,second,vacant (s:=a) (by omega),vacant (s:=b) (by omega)]
    · rw [ite_eq_right z,ite_eq_right z]; rfl

theorem get_leaf {s : Shelf} (h : s.bottom) :
    (if s.count=0 then pair nil nil else s.body) = pair nil (serial Ticket.cell s.items) := by
  cases s with
  | tray l => cases l <;> rfl
  | fork => contradiction

theorem top_append (l r : List Ticket) :
    top (l++r) = if l.length=0 then top r else top l := by cases l <;> rfl

structure View (δ : Nat) {I : Type} (D : Context I) (s : I → Shelf) where
  good : ∀ i, (s i).Good
  level : Word δ D (fun i => (s i).height)
  small : Poly D (fun i => (s i).height)
  read : Fast δ D (fun i => (s i).bytes)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {s a b : I → Shelf} {l : I → List Ticket} {n h : I → Nat} {x y z : I → Cell}

def make_frame (len : Word δ D (fun i => n i)) (v : Fast δ D x) (r : Fast δ D y)
    {m : I → Nat} (hi : Work δ D m z) :
    Work δ D m (fun i => frame (n i) (x i) (y i) (z i)) :=
  hi.both ((len.read.both (v.both
    ((len.eqNat (m:=fun _ => 0) (Word.int D 0)).ite ((Fast.nil D).both (Fast.nil D)) r))).weaken hi.pos)

def make_top (v : Fast δ D (fun i => serial Ticket.cell (l i))) :
    Fast δ D (fun i => top (l i)) := by
  apply (isEmpty v).choose
  · intro J E e r h; exact (Fast.nil E).eq (fun j => by rw [h]; rfl)
  · intro J E e r h
    exact ((seeHead (v.atCtx r) h).1).eq (fun j => by
      conv => rhs; rw [← List.cons_head_tail (h j)]
      rfl)

def View.atCtx (v : View δ D s) (r : Access E D e) : View δ E (fun j => s (e j)) :=
  ⟨fun _ => v.good _,v.level.atCtx r,v.small.atCtx r,v.read.atCtx r⟩

def View.fields (v : View δ D s) :
    Fast δ D (fun i => pair (num (s i).count) (pair (top (s i).items)
      (if (s i).count=0 then pair nil nil else (s i).body))) :=
  (v.read.eq (fun _ => format _)).right

def readPacked (v : Fast δ D (fun i => (s i).bytes)) :
    Fast δ D (fun i => (s i).packed.bytes) :=
  (v.eq (fun _ => format _)).left

def emptyPacked (D : Context I) : Fast δ D (fun _ => (Rope.page []).bytes) :=
  let n := Fast.nil (d:=δ) D
  (Word.int D 0).read.both (n.both (n.both n))

def combinePacked (x : Fast 0 D (fun i => (a i).bytes)) (y : Fast 0 D (fun i => (b i).bytes))
    (u : Short D (fun i => (a i).count)) (v : Short D (fun i => (b i).count))
    (p : Poly D (fun i => (a i).packed.rank)) (q : Poly D (fun i => (b i).packed.rank)) :
    Fast 1 D (fun i => (fork (a i) (b i)).packed.bytes) := by
  have getLength {s : I → Shelf} (w : Fast 0 D (fun i => (s i).bytes))
      (t : Short D (fun i => (s i).count)) : Word 0 D (fun i => (s i).count) :=
    ⟨(w.eq (fun _ => format _)).right.left,t⟩
  have z := (getLength x u).eqNat (m:=fun _ => 0) (Word.int D 0)
  have w := (getLength y v).eqNat (m:=fun _ => 0) (Word.int D 0)
  have g := Rope.merge (readPacked x) (readPacked y) p q
    (fun _ => packed_level _) (fun _ => packed_level _)
  exact ((z.raiseTo 1).ite ((readPacked y).raiseTo 1) ((w.raiseTo 1).ite ((readPacked x).raiseTo 1) g)).eq fun i => by
    rw [packed,bundle]; split <;> first | rfl | split <;> rfl

def View.len (v : View δ D s) : Word δ D (fun i => (s i).count) := by
  refine ⟨v.fields.left,Short.powLess (v.small.add (.const D 3)) ?_⟩
  intro i
  rw [Int.natAbs_natCast,Nat.pow_add]
  have u := Nat.le_trans (v.good i).limit (cap_bound (s i).height)
  omega

def View.stop (v : View δ D s) : Test δ D (fun i => (s i).bottom) :=
  v.level.eqNat (m:=fun _ => 0) (Word.int D 0)

def View.leaf (v : View δ D s) (r : ∀ i, (s i).bottom) :
    Fast δ D (fun i => serial Ticket.cell (s i).items) :=
  (v.fields.right.right.eq (fun i => get_leaf (r i))).right

def View.fork (v : View δ D s) (r : ∀ i, ¬(s i).bottom) :
    View δ D (fun i => (s i).first) × View δ D (fun i => (s i).second) := by
  have z := v.level.natSub (m:=fun _ => 1) (Word.int D 1)
  have y := (v.len.eqNat (m:=fun _ => 0) (Word.int D 0)).ite
    ((make_frame (n:=fun _ => 0) (Word.int D 0) (Fast.nil D) (Fast.nil D) (emptyPacked D)).both
      (make_frame (n:=fun _ => 0) (Word.int D 0) (Fast.nil D) (Fast.nil D) (emptyPacked D))) v.fields.right.right
  have w := y.eq (fun i => get_body (r i))
  have u := fun i => parts (v.good i) (r i)
  exact ⟨⟨fun i => (u i).1,z.eq (fun i => by rw [(u i).2.2.1]),
    v.small.mono (fun i => by rw [(u i).2.2.1]; omega),w.left⟩,
    ⟨fun i => (u i).2.1,z.eq (fun i => by rw [(u i).2.2.2.1]),
    v.small.mono (fun i => by rw [(u i).2.2.2.1]; omega),w.right⟩⟩

def join (v : View 0 D a) (w : View 0 D b) :
    Fast 1 D (fun i => (Shelf.fork (a i) (b i)).bytes) := by
  have p := (v.len.eqNat (m:=fun _ => 0) (Word.int D 0)).ite w.fields.right.left v.fields.right.left
  have combined := combinePacked v.read w.read v.len.small w.len.small
    (v.small.mono (fun i => (v.good i).packed_rank))
    (w.small.mono (fun i => (w.good i).packed_rank))
  exact (make_frame ((v.len.natAdd w.len).raiseTo 1) (p.raiseTo 1) ((v.read.both w.read).raiseTo 1) combined).eq
    (fun i => by rw [bytes,top_append]; rfl)

def View.route {k : I → Letter} (v : View δ D s) (w : Seen δ D k) :
    Test δ D (fun i => routes (s i).items (k i)) := by
  let z := fun i => (s i).items
  have a : Test δ D (fun i => z i=[]) :=
    (v.len.eqNat (m:=fun _ => 0) (Word.int _ 0)).iff (fun _ => List.length_eq_zero_iff)
  have b : Fast δ D (fun i => bit (routes (z i) (k i))) := by
    apply a.choose
    · intro J E e r g
      exact (Word.int E 1).read.eq (fun j => by rw [g j]; rfl)
    · intro J E e r g
      let t := fun j => (z (e j)).head (g j)
      have q : Fast δ E (fun j => (t j).cell) := (v.atCtx r).fields.right.left.eq (by
        intro j; change top (z (e j)) = _
        conv => lhs; rw [← List.cons_head_tail (g j)]
        rfl)
      have x := (w.atCtx r).lt (seenTicket q (fun j =>
        (v.good _).small _ (List.head_mem (g j))))
      refine (x.ite (Word.int E 1).read (Word.int E 0).read).eq ?_
      intro j
      conv => rhs; rw [← List.cons_head_tail (g j)]
      simp [bit,routes,t]; split <;> rfl
  exact (b.digit.eqNat (m:=fun _ => 1) (Word.int D 1)).iff
    (fun i => by unfold z digit; split <;> simp_all)

end Two.Label.Shelf
