module
public import Two.Frontier.Canopy

@[expose] public section
namespace Two.Machine
open Cell
open scoped List

/-! Scalar queries used to allocate child requests. The stream is a
partition of the jobs in reverse execution order. For a new instance
these pieces are single jobs. For one changed address they are the
unchanged siblings on its path and the replacement at the leaf. -/

theorem first_limit {P : Int} {s : List Job} (p : 0<P) (g : Valid s) (x : Int) :
    x-s.length*P ≤ first P s x := by
  induction s with
  | nil => simp [first]
  | cons j s ih =>
    obtain ⟨d,e⟩ := valid_cons g
    have := ih e
    have := gate_turn_up p (by omega : (j.l:Int)-P<j.r-P) (first P s x)
    rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,first,Job.single]
    omega

theorem first_adj_cat {P : Int} {s t : List Job} (p : 0<P) (a : Valid s) (b : Valid t)
    (x : Int) : adj P (first P (s++t)) x = adj P (first P t) (adj P (first P s) x) := by
  have c := (first_lift p a).circle
  have d := (first_lift p b).circle
  rw [show first P (s++t) = fun y => first P s (first P t y) from funext (first_cat P t s)]
  apply Int.le_antisymm
  · exact (adj_le p d ..).mpr ((adj_le p c ..).mpr (adj_at p (d.cat c) _))
  exact (adj_le p (d.cat c) ..).mpr (Int.le_trans (c.mono (adj_at p d _)) (adj_at p c _))

variable {I J α : Type} {δ : Nat} {D : Context I} {E : Context J} {e : J → I}
  {P x : I → Int} {m : I → Nat} {s t : I → List Job}

structure Probe (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (s : I → List Job) (α : Type) where
  per : Period δ D P
  valid : ∀ i, Valid (s i)
  size : Short D (fun i => (s i).length)
  pieces : I → List α
  jobs : I → α → List Job
  bytes : I → α → Cell
  read : Stream δ D m pieces bytes
  split : ∀ i, (pieces i).flatMap (jobs i) = s i
  part : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
    ∀ {a : J → α}, (∀ j, a j ∈ pieces (e j)) → Fast 0 E (fun j => bytes (e j) (a j)) →
    Fibre δ E (fun j => P (e j)) (fun j => first (P (e j)) (jobs (e j) (a j)))

def Probe.atCtx (v : Probe δ D m P s α) (r : Access E D e) :
    Probe δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => s (e j)) α :=
  ⟨v.per.atCtx r,fun _ => v.valid _,v.size.atCtx r,_,_,_,v.read.atCtx r,
    fun _ => v.split _,fun k => v.part (r.comp k)⟩

theorem Probe.displace (v : Probe δ D m P s α) (l : ∀ i, (t i).Sublist (s i))
    (w : Word δ D x) :
    Short D (fun i => first (P i) (t i) (x i)) ∧
    Short D (fun i => adj (P i) (first (P i) (t i)) (x i)) := by
  have h (i : I) : Valid (t i) := fun j m => v.valid i j ((l i).subset m)
  have u : Short D (fun i => (t i).length) :=
    v.size.mono (fun i => by simpa using (l i).length_le)
  have a := u.mul v.per.read.small
  have b (i : I) := first_lift (v.per.pos i) (h i)
  refine ⟨(w.small.sub a).inside w.small (fun i => first_limit (v.per.pos i) (h i) _)
    (fun i => (b i).down _),w.small.inside (w.small.add a)
      (fun i => (adj_le (v.per.pos i) (b i).circle ..).mpr ((b i).down _)) ?_⟩
  intro i
  have := Int.le_trans (first_limit (v.per.pos i) (h i) _) (adj_at (v.per.pos i) (b i).circle (x i))
  omega

structure Metered (δ : Nat) (D : Context I) (m : I → Nat) (x : I → Int) where
  read : Work δ D m (fun i => num (x i))
  small : Short D x

def Metered.save {a : I → Cell} (v : Metered δ D m x)
    (k : ∀ {E : Context I}, Access E D id → Word δ E x → Work δ E m a) :
    Work δ D m a := by
  apply v.read.save δ
  intro E e r
  exact k e ⟨r,v.small.atCtx e⟩

def Probe.forward (v : Probe δ D m P s α) (w : Word δ D x) :
    Metered δ D m (fun i => first (P i) (s i) (x i)) := by
  refine ⟨?_,(v.displace (fun _ => List.Sublist.refl _) w).1⟩
  let out := fun i (l : List α) => num (first (P i) (l.flatMap (v.jobs i)) (x i))
  have h : Work δ D m (fun i => out i (v.pieces i)) := by
    apply v.read.foldRight 0 out (w.read.weaken v.read.read.pos) (fun _ _ => 1) (by simpa using v.read.size)
    intro J E e r l t a h u k
    have b (j : J) : (t j).flatMap (v.jobs (e j)) <+ s (e j) := by
      rw [←v.split,h,List.flatMap_append,List.flatMap_cons]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)
    have y := v.part r (a:=a) (fun j => by rw [h]; simp) u
    have z := ((v.atCtx r).displace b (w.atCtx r)).1
    apply (y.forward (.refl E) ⟨k.raiseTo δ (Nat.zero_le _),z⟩).read.eq
    intro j
    simp only [id_eq,out,List.flatMap_cons,first_cat]
  exact h.eq (by intro i; simp only [out,v.split])

def Probe.backward (v : Probe δ D m P s α) (w : Word δ D x) :
    Metered δ D m (fun i => adj (P i) (first (P i) (s i)) (x i)) := by
  refine ⟨?_,(v.displace (fun _ => List.Sublist.refl _) w).2⟩
  let out := fun i (l : List α) => num (adj (P i) (first (P i) (l.flatMap (v.jobs i))) (x i))
  have h : Work δ D m (fun i => out i (v.pieces i)) := by
    apply v.read.fold (acc:=out)
    · exact (w.read.weaken v.read.read.pos).eq (by
        intro i; exact congrArg num (adjIdentity (v.per.pos i) _).symm)
    have r := Access.item D v.pieces v.bytes out
    have b (j : Item v.pieces) :
        (j.l.flatMap (v.jobs j.i) ++ v.jobs j.i j.x) <+ s j.i := by
      rw [←v.split,j.eq,List.flatMap_append,List.flatMap_cons,←List.append_assoc]
      exact List.sublist_append_left ..
    have c (j : Item v.pieces) :
        j.l.flatMap (v.jobs j.i) <+ s j.i := (List.sublist_append_left ..).trans (b j)
    have y := v.part r (a:=Item.x) Item.mem (foldEnv.item ..)
    have z := ((v.atCtx r).displace c (w.atCtx r)).2
    apply (y.upper (.refl _) ⟨foldEnv.value ..,z⟩).read.eq
    intro j
    have l : Valid (j.l.flatMap (v.jobs j.i)) := fun k m => v.valid _ k ((c j).subset m)
    have t : Valid (v.jobs j.i j.x) :=
      fun k m => v.valid _ k ((b j).subset (List.mem_append_right _ m))
    simp only [id_eq,out,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      first_adj_cat (v.per.pos _) l t]
  exact h.eq (by intro i; simp only [out,v.split])

end Two.Machine
