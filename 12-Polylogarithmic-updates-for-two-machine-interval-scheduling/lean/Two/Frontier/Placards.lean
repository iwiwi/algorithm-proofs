module
public import Two.Frontier.ShipRead

@[expose] public section
namespace Two.Duo
open Keys Parcel

def Marks.Valid (P : Int) (u : Marks) :=
  Inside P u.fronts ∧ Inside P u.high ∧ Inside P u.middle
def Marks.total (u : Marks) := u.fronts.size+u.high.size+u.middle.size
def Marks.blank : Marks := ⟨empty,empty,empty⟩
def Marks.Spread (P : Int) (s : Change Marks) :=
  (s.map fronts).Grows P ∧ (s.map high).Grows P ∧ (s.map middle).Grows P

def Marks.mix (t u : Marks) : Marks :=
  ⟨t.fronts.union u.fronts,t.high.union u.high,t.middle.union u.middle⟩

def Marks.pure (u : Marks) : Book := ⟨u.fronts,u.high,u.middle⟩

def Book.asMarks (t : Book) : Marks := ⟨t.base,t.mid,t.endpts⟩

def Marks.more (t : Marks) (p : Shipment) := (t.pure.feed p).asMarks

def placards (P : Int) (a b : Duo) (v : Int → Int) (l r : Marks) : Shipment :=
  let latter := fun y => v (through P a b y)
  ⟨(image P b.f l.fronts).mix (bank r.fronts),
   (((image P b.f l.high).mix (bank r.high)).mix
     (paired P b.f b.d l.fronts)).mix (bank r.fronts),
   (((image P v l.middle).mix (bank r.middle)).mix
     (image P (fun x => latter (b.f x)) l.fronts)).mix
     (image P latter r.fronts)⟩

variable {P : Int} {a b : Duo} {u v : Int → Int} {l r t : Marks} {k j : Keys}

theorem Marks.Valid.mix (g : l.Valid P) (h : r.Valid P) : (l.mix r).Valid P :=
  ⟨g.1.union h.1,g.2.1.union h.2.1,g.2.2.union h.2.2⟩

theorem Marks.Spread.start {s : Change Marks} (g : Spread P s) : s.src.Valid P :=
  ⟨g.1.1,g.2.1.1,g.2.2.1⟩

theorem Marks.Spread.stop {s : Change Marks} (g : Spread P s) : s.dst.Valid P :=
  ⟨g.1.2.1,g.2.1.2.1,g.2.2.2.1⟩

theorem Marks.Spread.mix {s t : Change Marks} (g : Spread P s) (h : Spread P t) :
    Spread P (s.zip t Marks.mix) :=
  ⟨g.1.union h.1,g.2.1.union h.2.1,g.2.2.union h.2.2⟩

theorem Tags.mix (q : Tags P a u l) (r : Marks) : Tags P a u (l.mix r) :=
  ⟨q.above,fun _ h => (mem_union ..).mpr (.inl (q.low _ h)),
    fun _ h => (mem_union ..).mpr (.inl (q.high _ h)),
    fun _ x y => (mem_union ..).mpr (.inl (q.mid _ x y))⟩

theorem placards_safe (hp : 0 < P) (a b : Duo) (v : Int → Int) (l : Marks)
    (w : r.Valid P) : (placards P a b v l r).Safe P :=
  ⟨(Safe.image hp ..).mix (Safe.bank w.1),
    (((Safe.image hp ..).mix (Safe.bank w.2.1)).mix (Safe.paired hp ..)).mix (Safe.bank w.1),
    (((Safe.image hp ..).mix (Safe.bank w.2.2)).mix (Safe.image hp ..)).mix
      (Safe.image hp ..)⟩

theorem placards_limits (P : Int) (a b : Duo) (v : Int → Int) (l r : Marks) :
    let q := placards P a b v l r
    q.base.mass ≤ l.fronts.size+r.fronts.size ∧
    q.mid.mass ≤ l.high.size+r.high.size+11*l.fronts.size+r.fronts.size ∧
    q.endpts.mass ≤ l.middle.size+r.middle.size+l.fronts.size+r.fronts.size := by
  have := image_bound P b.f l.fronts
  have := image_bound P b.f l.high
  have := image_bound P v l.middle
  have := paired_bound P b.f b.d l.fronts
  have := image_bound P (fun x => v (through P a b (b.f x))) l.fronts
  have := image_bound P (fun x => v (through P a b x)) r.fronts
  simp only [placards,Parcel.mix,bank]
  omega

theorem placards_tags (hp : 0 < P) (i : a.Ok P) (j : b.Ok P) (cu : Circle P v)
    (m : Tags P a u l) (n : Tags P b v r)
    (w : (placards P a b v l r).Ready P t.pure) :
    Tags P (a.cat b) (fun x => v (u x)) t := by
  let z := placards P a b v l r
  have e : Tags P (a.cat b) (fun x => v (u x)) z.keys.asMarks := by
    apply m.cat hp i j cu n
    simp only [z,placards,Shipment.keys,Book.asMarks,Parcel.mix,Parcel.bank,Parcel.image,
      Parcel.paired]
    have o := (i.through hp j).cat cu
    constructor
    · exact fun _ h => (mem_union ..).mpr (.inl (trans_hit j.base h))
    · exact fun _ h => (mem_union ..).mpr (.inr h)
    · exact fun _ h => (mem_union ..).mpr (.inl ((mem_union ..).mpr
        (.inl ((mem_union ..).mpr (.inl (trans_hit j.base h))))))
    · exact fun _ h => (mem_union ..).mpr (.inl ((mem_union ..).mpr
        (.inl ((mem_union ..).mpr (.inr h)))))
    · exact fun _ h => (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr (trans_hit j.high h))))
    · exact fun _ h => (mem_union ..).mpr (.inr h)
    · exact fun _ h => (mem_union ..).mpr (.inl ((mem_union ..).mpr
        (.inl ((mem_union ..).mpr (.inl (trans_hit cu h))))))
    · exact fun _ h => (mem_union ..).mpr (.inl ((mem_union ..).mpr
        (.inl ((mem_union ..).mpr (.inr h)))))
    · intro x h
      rcases (mem_union ..).mp h with q|q
      · obtain ⟨y,a',h⟩ := (mem_image ..).mp q
        refine (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr
          ((mem_image ..).mpr ⟨y,a',o.congr h⟩))))
      exact (mem_union ..).mpr (.inr (trans_hit o q))
  exact ⟨e.above,fun _ h => w.1.2 _ (e.low _ h),
    fun _ h => w.2.1.2 _ (e.high _ h),fun _ h g => w.2.2.2 _ (e.mid _ h g)⟩

end Two.Duo
