module
public import Two.Frontier.RoundRun

@[expose] public section
namespace Two

def Request.common (u : Request) (s : List Job) :=
  if u.add then s else u.apply s

theorem Request.split {u : Request} {s : List Job} (v : Clean s) (r : RawLegal s u) :
    s.Perm (if u.add then u.common s else u.job s::u.common s) ∧
    (u.apply s).Perm (if u.add then u.job s::u.common s else u.common s) ∧
    (u.job s).id ∉ (u.common s).map Job.id := by
  cases u with
  | insert j => exact ⟨List.Perm.refl _,List.Perm.refl _,r.1⟩
  | erase i =>
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp r
    simp only [Request.add,Request.common,Request.apply,Request.job,(known v.1 m).1,
      Bool.false_eq_true,ite_false]
    refine ⟨?_,List.Perm.refl _,?_⟩
    · have y := List.perm_cons_erase m
      have z : j.id ∉ (s.erase j).map Job.id :=
        (List.nodup_cons.mp (v.1.perm (y.map Job.id))).1
      have h : (s.erase j).filter (fun x => decide (x.id≠j.id))=s.erase j :=
        List.filter_eq_self.mpr (fun x n => decide_eq_true
          (fun e => z (List.mem_map.mpr ⟨x,n,e⟩)))
      have p := y.filter (fun x => decide (x.id≠j.id))
      rw [List.filter_cons,ite_eq_right (by simp),h] at p
      exact y.trans (.cons _ p.symm)
    · intro a
      obtain ⟨x,h,e⟩ := List.mem_map.mp a
      exact of_decide_eq_true (List.mem_filter.mp h).2 e

theorem RawLegal.len {u : Request} {s : List Job} (r : RawLegal s u) (v : Clean s) :
    (u.apply s).length ≤ s.length+1 ∧ s.length ≤ (u.apply s).length+1 := by
  have h := (Request.split v r).1.length_eq
  have y := (Request.split v r).2.1.length_eq
  split at h <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,List.length_cons] <;> omega

namespace Label.Shelf

def ledger (s : Shelf) := data 0 s
def pool (s : Shelf) := jobs s.ledger
def labels (s : Shelf) := coded s.ledger
def encode (s : Shelf) (j : Job) := named s.ledger j

structure Open (P : Int) (s : Shelf) : Prop where
  good : s.Good
  width : span s.height < P
  group : Grouped s.ledger
  clean : Clean s.pool

def run (s : Shelf) (u : Request) := play u.add (three (u.job s.pool)) s
def after (s : Shelf) (u : Request) := (s.run u).tree
def fee (s : Shelf) (u : Request) := (s.run u).fee
def changed (s : Shelf) (u : Request) :=
  (((s.run u).affected.map Ticket.job).filter (fun j => decide (j.id ≠ (u.job s.pool).id)))
def removals (s : Shelf) (u : Request) :=
  if u.add then s.changed u else (u.job s.pool)::s.changed u
def additions (s : Shelf) (u : Request) :=
  if u.add then (u.job s.pool)::s.changed u else s.changed u

structure Update (P : Int) (s : Shelf) (u : Request) : Prop where
  book : s.Open P
  valid : RawLegal s.pool u
  fits : 3*(u.apply s.pool).length ≤ s.room

variable {s : Shelf} {P : Int} {u : Request} {j : Job}

theorem Open.pos (v : s.Open P) : 0<P := Int.lt_trans (span_pos _) v.width
theorem Open.aligned (v : s.Open P) : Aligned P s.ledger := v.good.aligned v.width
theorem Open.active (v : s.Open P) : Active P s.labels :=
  v.aligned.active v.pos v.group v.clean

theorem pool_def (s : Shelf) : s.pool=owners s.items := by rw [pool,ledger,jobs,data_tags]

theorem Open.items (v : s.Open P) : s.items.Perm (tickets s.pool) := by
  conv => lhs; rw [←data_tags 0 s]
  exact v.group

theorem Open.len (v : s.Open P) : s.count=3*s.pool.length := by
  rw [count,v.items.length_eq,tickets_len]

theorem Open.hit (_v : s.Open P) (m : j ∈ s.pool) : s.encode j ∈ s.labels :=
  List.mem_map_of_mem m

theorem Open.sound (v : s.Open P) (m : j∈s.pool) : Sound P (s.encode j) :=
  v.active.2 _ (v.hit m)

theorem Open.of_perm {l : List Job} (g : s.Good) (w : span s.height < P)
    (r : s.items.Perm (tickets l)) (c : Clean l) : s.Open P ∧ s.pool.Perm l := by
  have p : s.pool.Perm l := by rw [pool_def]; simpa using owners_perm r
  exact ⟨⟨g,w,Grouped.of_perm (by rw [ledger,data_tags]; exact r),c.perm p.symm⟩,p⟩

namespace Update
variable (v : Update P s u)
include v

theorem sides :
    s.items.Perm (initial u.add (three (u.job s.pool)) (tickets (u.common s.pool))) ∧
    (finalList u.add (three (u.job s.pool)) (tickets (u.common s.pool))).Perm
      (tickets (u.apply s.pool)) := by
  have p := Request.split v.book.clean v.valid
  have a := v.book.items.trans ((p.1.map three).flatten)
  have b := (p.2.1.map three).flatten
  unfold initial finalList
  split <;> simp_all only [ite_true] <;> exact ⟨a,b.symm⟩

theorem recipe : s.Recipe u.add (three (u.job s.pool)) (tickets (u.common s.pool)) := by
  have a := v.sides
  refine ⟨v.book.good,fun _ m => ((mem_three ..).mp m).2,a.1,?_,?_⟩
  · by_cases e : u.add
    · have p := a.2; rw [finalList,ite_eq_left e] at p
      exact (ticket_nodup (v.book.clean.after v.valid)).perm (p.map _).symm
    · have p := a.1; rw [initial,ite_eq_right e] at p
      exact ((ticket_nodup v.book.clean).perm (v.book.items.map _).symm).perm (p.map _)
  · by_cases e : u.add
    · have p := a.2; rw [finalList,ite_eq_left e] at p
      rw [p.length_eq,tickets_len]; exact v.fits
    · have p := a.1; rw [initial,ite_eq_right e] at p
      rw [←p.length_eq]; exact v.book.good.limit

theorem correct : (s.after u).Open P ∧ (s.after u).pool.Perm (u.apply s.pool) := by
  have a := v.recipe.play
  exact Open.of_perm a.good (by rw [after,run,a.height]; exact v.book.width)
    (a.content.trans v.sides.2) (v.book.clean.after v.valid)

theorem level : (s.after u).height=s.height := v.recipe.play.height

theorem charge : s.fee u + 2*(s.after u).reserve ≤ 2*s.reserve+42*(s.height+1)+1 := by
  have h := v.recipe.play.bound
  rw [show (three (u.job s.pool)).length=3 from rfl] at h
  unfold fee after run
  omega

theorem touched : (s.run u).affected.length+1 ≤ s.fee u := v.recipe.play.len

theorem cost : 1 ≤ s.fee u := Nat.le_trans (Nat.succ_pos _) v.touched

end Update
end Label.Shelf
end Two
