module

public import Two.JobGrid

@[expose] public section

variable {δ : Nat}

namespace Two

open Machine Cell Keys

def Job.bytes (j : Job) := pair (num j.id) (pair (num j.l) (num j.r))

def Sound (P : Int) (j : Job) :=
  (j.id : Int) < P ∧ j.l < j.r ∧ (j.r : Int) < P

def Legal (P : Int) (l : List Job) := ∀ j ∈ l, Sound P j

theorem Legal.valid {P : Int} {l : List Job} (a : Legal P l) : Valid l :=
  fun j m => (a j m).2.1

theorem Legal.fits {P : Int} {l : List Job} (a : Legal P l) : Fits P l :=
  fun j m => (a j m).2.2

theorem Tape.Within.legal {P : Int} {t : Tape} (hp : 0 < P) (h : t.Within P) :
    Legal P (t.jobs P) := by
  intro j m
  refine ⟨?_,h.valid _ m,h.fits hp _ m⟩
  obtain ⟨z,_,rfl⟩ := (Tape.mem_jobs ..).mp m
  have := Int.emod_lt_of_pos z hp
  simp only [Tape.wave]; omega

namespace Machine

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P x y : I → Int} {m : I → Nat} {s : I → Keys} {t : I → Tape}
  {a : I → Job} {l : I → List Job}

def Period.square (h : Period δ D P) : Period δ D (fun i => P i * P i) :=
  ⟨h.read.mul h.read,fun _ => Int.mul_pos (h.pos _) (h.pos _)⟩

theorem Period.member (h : Period δ D P) (u : ∀ i, Inside (P i) (s i))
    (m : ∀ i, x i ∈ s i) : Short D x :=
  h.short (fun i => (u i _ (m i)).1) (fun i => (u i _ (m i)).2)

def Period.word (h : Period δ D P) (u : ∀ i, Inside (P i) (s i))
    (m : ∀ i, x i ∈ s i) (r : Fast δ D (fun i => num (x i))) : Word δ D x :=
  ⟨r,h.member u m⟩

def Batch.list (q : Batch δ D m s) (h : Period δ D P) (dom : ∀ i, Inside (P i) (s i)) :
    Stream δ D m (fun i => (s i).list) (numbers I) := by
  have b := q.size.add (n:=fun _ => 1) (Budget.le q.pos)
  refine ⟨q.store.bind ?_,q.size⟩
  have k := Access.plus D (fun i => (s i).index)
  have z := h.atCtx k
  have u : SetRead δ _ s := Fast.last D (fun i => (s i).index)
  have w := Stored.scan u (Word.int _ 0) (z.read.sub (Word.int _ 1)) (by
    intro i
    refine ⟨by have := h.pos i; simp; omega,?_⟩
    intro x hx; have := dom i x hx; simp; omega)
  exact w.read.adjust (b.atCtx k)

def Batch.down (q : Batch δ D m s) (h : Period δ D P) (dom : ∀ i, Inside (P i) (s i)) :
    Stream δ D m (fun i => (s i).down) (numbers I) :=
  (q.list h dom).reverse

abbrev JobRead (δ : Nat) (D : Context I) (j : I → Job) := Fast δ D (fun i => (j i).bytes)

structure JobWords (δ : Nat) (D : Context I) (a : I → Job) where
  id : Word δ D (fun i => (a i).id)
  l : Word δ D (fun i => (a i).l)
  r : Word δ D (fun i => (a i).r)

def JobWords.raiseTo (v : JobWords δ D a) (j : Nat) (le : δ ≤ j := by decide) :
    JobWords j D a := ⟨v.id.raiseTo j le,v.l.raiseTo j le,v.r.raiseTo j le⟩

def JobWords.bytes (v : JobWords δ D a) : JobRead δ D a :=
  v.id.read.both (v.l.read.both v.r.read)

def JobWords.atCtx (v : JobWords δ D a) (k : Access E D e) :
    JobWords δ E (fun j => a (e j)) := ⟨v.id.atCtx k,v.l.atCtx k,v.r.atCtx k⟩

def JobWords.tag (v : JobWords δ D a) (h : Period δ D P) :
    Word δ D (fun i => Two.tag (P i) (a i)) := (v.r.mul h.read).add v.id

def JobRead.words (v : JobRead δ D a) (h : Period δ D P) (z : ∀ i, Sound (P i) (a i)) :
    JobWords δ D a := by
  unfold JobRead Job.bytes at v
  exact ⟨⟨v.left,h.short (by simp) (fun i => (z i).1)⟩,
    ⟨v.right.left,h.short (by simp) (fun i => by have := (z i).2; omega)⟩,
    ⟨v.right.right,h.short (by simp) (fun i => (z i).2.2)⟩⟩

abbrev jobsRep (I : Type) : I → Job → Cell := fun _ => Job.bytes

structure TapeRead (δ : Nat) (D : Context I) (P : I → Int) (t : I → Tape) where
  per : Period δ D P
  ok : ∀ i, (t i).Within (P i)
  read : Fast δ D (fun i => (t i).bytes)

def TapeRead.raiseTo (h : TapeRead δ D P t) (j : Nat) (le : δ ≤ j := by decide) :
    TapeRead j D P t := ⟨h.per.raiseTo j le,h.ok,h.read.raiseTo j le⟩

def TapeRead.atCtx (h : TapeRead δ D P t) (k : Access E D e) :
    TapeRead δ E (fun j => P (e j)) (fun j => t (e j)) :=
  ⟨h.per.atCtx k,fun _ => h.ok _,h.read.atCtx k⟩

def TapeRead.table (h : TapeRead δ D P t) :
    Stored δ D (fun i => (t i).dom) (fun i z => num ((t i).start z)) := h.read

def TapeRead.present (h : TapeRead δ D P t) (a : Word δ D x) :
    Test δ D (fun i => x i ∈ (t i).dom) := Stored.member h.table a

def TapeRead.start (h : TapeRead δ D P t) (a : Word δ D x) :
    Word δ D (fun i => (t i).start (x i)) := by
  refine ⟨(h.present a).choose ?_ ?_,h.per.short (by simp)
    (fun i => (h.ok i).startBound (h.per.pos _) _)⟩
  · intro J E e k y
    exact Stored.value (l:=fun j => x (e j)) (h.atCtx k).table (a.atCtx k) y
  · intro J E e k y
    exact (Word.int E 0).read.eq (fun j => by rw [(t (e j)).vacant _ (y j)]; rfl)

def TapeRead.wave (h : TapeRead δ D P t) (a : Word δ D x) :
    JobWords δ D (fun i => (t i).wave (P i) (x i)) :=
  ⟨(a.mod h.per.read).toNat,h.start a,(a.div h.per.read).toNat⟩

def TapeRead.dom (h : TapeRead δ D P t) :
    Batch δ D (fun i => (t i).size+1) (fun i => (t i).dom) :=
  Stored.batch h.table h.per.square.read h.per.square.pos (fun i => (h.ok i).inside)

def TapeRead.jobs (h : TapeRead δ D P t) :
    Stream δ D (fun i => (t i).size+1) (fun i => (t i).jobs (P i)) (jobsRep I) := by
  apply (h.dom.down h.per.square (fun i => (h.ok i).inside)).map
    (fun i => (t i).wave (P i))
  intro J E e k z hz r
  have s := h.atCtx k
  exact (s.wave (s.per.square.word (fun i => (s.ok i).inside)
    (fun i => (mem_down ..).mp (hz i)) r)).bytes

end Machine
end Two
