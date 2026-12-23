module
public import Two.Frontier.Sorting

@[expose] public section

namespace Two.Label

open Machine Cell

structure Row where
  pos : Int
  tag : Ticket
  deriving DecidableEq

def Row.key (a : Row) := a.tag.key

abbrev Data := List Row

def tags (d : Data) := d.map Row.tag
def jobs (d : Data) := owners (tags d)

@[simp] theorem tags_append (d e : Data) : tags (d++e) = tags d ++ tags e := by simp [tags]
@[simp] theorem jobs_append (d e : Data) : jobs (d++e) = jobs d ++ jobs e := by simp [jobs,owners]

def place (d : Data) (x : Letter) : Int :=
  d.foldr (fun a v => if x < a.key then v else max a.pos v) 0

def named (d : Data) (j : Job) : Job :=
  ⟨(place d (handle j.id)).toNat,(place d (start j)).toNat,(place d (finish j)).toNat⟩

def coded (d : Data) := (jobs d).map (named d)

def Increasing (d : Data) := d.Pairwise (fun a b => a.pos < b.pos)
def Grouped (d : Data) := (tags d).Perm (tickets (jobs d))

/-- All comparisons, including comparisons across buckets, agree with
the order of the assigned integer labels. -/
structure Aligned (P : Int) (d : Data) : Prop where
  bounds : ∀ a ∈ d, 0 < a.pos ∧ a.pos < P
  order : ∀ a ∈ d, ∀ b ∈ d, a.pos < b.pos ↔ a.key < b.key

variable {P z : Int} {d e : Data} {x y : Letter} {a b : Row} {j : Job}

@[simp] theorem place_nil (x : Letter) : place [] x = 0 := rfl
@[simp] theorem place_cons (a : Row) (d : Data) (x : Letter) :
    place (a::d) x = if x < a.key then place d x else max a.pos (place d x) := rfl

theorem place_max (d : Data) (x : Letter) :
    place d x = 0 ∨ ∃ a ∈ d, ¬x < a.key ∧ place d x = a.pos := by
  induction d with
  | nil => exact .inl rfl
  | cons a d ih =>
    by_cases h : x < a.key
    · rw [place_cons,ite_eq_left h]
      rcases ih with e|⟨b,m,u,v⟩
      · exact .inl e
      · exact .inr ⟨b,.tail _ m,u,v⟩
    rw [place_cons,ite_eq_right h]
    by_cases q : place d x ≤ a.pos
    · exact .inr ⟨a,.head _,h,Int.max_eq_left q⟩
    rw [Int.max_eq_right (by omega)]
    rcases ih with e|⟨b,m,u,v⟩
    · exact .inl e
    · exact .inr ⟨b,.tail _ m,u,v⟩

theorem place_nonneg (d : Data) (x : Letter) : 0 ≤ place d x := by
  induction d with
  | nil => exact Int.le_refl _
  | cons a d ih => rw [place_cons]; split <;> omega

theorem place_ge (m : a ∈ d) (h : ¬ x < a.key) : a.pos ≤ place d x := by
  induction d with
  | nil => contradiction
  | cons b d ih =>
    rw [place_cons]
    rcases List.mem_cons.mp m with rfl|m
    · rw [ite_eq_right h]; omega
    · have := ih m; split <;> omega

theorem place_mono (d : Data) (h : x < y) : place d x ≤ place d y := by
  rcases place_max d x with k|⟨a,m,u,w⟩
  · rw [k]; exact place_nonneg ..
  rw [w]
  exact place_ge m (fun v => u (lt_trans h v))

theorem place_append (d e : Data) (x : Letter) :
    place (d++e) x = max (place d x) (place e x) := by
  induction d with
  | nil => simp [Int.max_eq_right (place_nonneg e x)]
  | cons a d ih => rw [List.cons_append,place_cons,place_cons,ih]; split <;> omega

theorem Aligned.sub (v : Aligned P d) (m : e ⊆ d) : Aligned P e :=
  ⟨fun _ k => v.bounds _ (m k),fun _ k _ u => v.order _ (m k) _ (m u)⟩

theorem Aligned.before (v : Aligned P d) (m : a ∈ d) (h : x < a.key) :
    place d x < a.pos := by
  rcases place_max d x with r|⟨b,u,w,t⟩
  · rw [r]; exact (v.bounds a m).1
  rw [t]
  apply (v.order _ u _ m).mpr
  rcases tri x b.key with g|g|g
  · contradiction
  · exact g ▸ h
  · exact lt_trans g h

theorem Aligned.atRow (v : Aligned P d) (m : a ∈ d) : place d a.key = a.pos := by
  apply Int.le_antisymm _ (place_ge m (irrefl _))
  rcases place_max d a.key with r|⟨b,u,w,t⟩
  · rw [r]; exact Int.le_of_lt (v.bounds a m).1
  rw [t]
  exact Int.not_lt.mp (fun q => w ((v.order _ m _ u).mp q))

theorem Aligned.high (v : Aligned P d) (hp : 0 < P) (x : Letter) : place d x < P := by
  rcases place_max d x with r|⟨a,m,_,w⟩
  · rwa [r]
  rw [w]; exact (v.bounds _ m).2

theorem Grouped.hit (f : Grouped d) (m : j ∈ jobs d) (r : Nat) (k : r < 3) :
    ∃ a ∈ d, a.tag = ⟨j,r⟩ :=
  List.mem_map.mp (f.mem_iff.mpr ((mem_tickets ..).mpr ⟨m,k⟩))

theorem Grouped.mem (f : Grouped d) (m : a ∈ d) :
    a.tag.job ∈ jobs d ∧ a.tag.role < 3 :=
  (mem_tickets ..).mp (f.mem_iff.mp (List.mem_map_of_mem m))

theorem Grouped.handle (f : Grouped d) (m : j ∈ jobs d) :
    ∃ a ∈ d, a.key = Label.handle j.id := by
  obtain ⟨a,h,r⟩ := f.hit m 0 (by decide)
  exact ⟨a,h,by rw [Row.key,r]; rfl⟩

theorem Grouped.append (f : Grouped d) (g : Grouped e) : Grouped (d++e) := by
  rw [Grouped,jobs_append,tags_append,tickets,List.flatMap_append]; exact List.Perm.append f g

theorem Grouped.of_perm {s : List Job} (p : (tags d).Perm (tickets s)) : Grouped d := by
  have h : (jobs d).Perm s := by simpa [jobs] using owners_perm p
  exact p.trans ((h.symm.map three).flatten)

theorem Aligned.tests (v : Aligned P d) (f : Grouped d) : SameTests (jobs d) (named d) := by
  intro i mi j mj
  obtain ⟨a,h,t⟩ := f.hit mi 2 (by decide)
  obtain ⟨b,k,r⟩ := f.hit mj 1 (by decide)
  have l : a.key = start i := by rw [Row.key,t]; rfl
  have u : b.key = finish j := by rw [Row.key,r]; rfl
  have p := v.order _ h _ k
  have g := (v.bounds _ h).1
  have z := (v.bounds _ k).1
  change (place d (start i)).toNat < (place d (finish j)).toNat ↔ _
  rw [← l,← u,v.atRow h,v.atRow k,← start_lt_finish,← l,← u,← p]
  omega

theorem Aligned.id_ne (v : Aligned P d) (f : Grouped d) {i j : Job}
    (h : i ∈ jobs d) (m : j ∈ jobs d) (t : (named d i).id = (named d j).id) :
    i.id = j.id := by
  obtain ⟨a,p,l⟩ := f.handle h
  obtain ⟨b,q,r⟩ := f.handle m
  change (place d (handle i.id)).toNat = (place d (handle j.id)).toNat at t
  rw [← l,← r,v.atRow p,v.atRow q] at t
  have x := (v.bounds _ p).1
  have y := (v.bounds _ q).1
  have e : a.key = b.key := by
    rcases tri a.key b.key with k|k|k
    · have := (v.order _ p _ q).mpr k; omega
    · exact k
    · have := (v.order _ q _ p).mpr k; omega
  rw [l,r] at e
  exact congrArg Letter.id e

theorem Aligned.active (v : Aligned P d) (hp : 0 < P) (f : Grouped d)
    (c : Clean (jobs d)) : Active P (coded d) := by
  constructor
  · rw [coded,List.map_map]
    have h := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp c.1)
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact (h.imp_of_mem fun x y k e => k (v.id_ne f x y e))
  · intro j m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    refine ⟨?_,(v.tests f i h i h).mpr (c.2 i h),?_⟩
    · change ((place d (handle i.id)).toNat : Int) < P
      have := v.high hp (handle i.id); omega
    · change ((place d (finish i)).toNat : Int) < P
      have := v.high hp (finish i); omega

theorem Aligned.restrict (v : Aligned P d) (f : Grouped e) (p : e ⊆ d)
    (m : j ∈ jobs e) : named d j = named e j := by
  obtain ⟨a,u,h⟩ := f.handle m
  obtain ⟨b,w,l⟩ := f.hit m 2 (by decide)
  obtain ⟨c,x,r⟩ := f.hit m 1 (by decide)
  have hl : b.key = start j := by rw [Row.key,l]; rfl
  have hr : c.key = finish j := by rw [Row.key,r]; rfl
  unfold named
  rw [← h,← hl,← hr,v.atRow (p u),v.atRow (p w),v.atRow (p x),
    (v.sub p).atRow u,(v.sub p).atRow w,(v.sub p).atRow x]

theorem Aligned.coded_append (v : Aligned P (d++e)) (f : Grouped d) (g : Grouped e) :
    coded (d++e) = coded d ++ coded e := by
  rw [coded,jobs_append,List.map_append,coded,coded]
  congr 1
  · exact List.map_congr_left (fun _ m => v.restrict f (List.sublist_append_left ..).subset m)
  · exact List.map_congr_left (fun _ m => v.restrict g (List.sublist_append_right ..).subset m)

end Two.Label
