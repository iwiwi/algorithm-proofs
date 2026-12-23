module
public import Two.Frontier.Campus

@[expose] public section
namespace Two
open Machine Cell Label Label.Shelf

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {z : I → Campus} {s : I → List Job}

namespace Clock

def wordHeight (v : Word 0 D (fun i => m i)) :
    Word 1 D (fun i => height (m i)) ×' Poly D (fun i => height (m i)) :=
  ⟨(Word.natMul (n:=fun _ => 2) (Word.int D 2) v.succ.bits).natAdd
    (m:=fun _ => 4) (Word.int D 4),
    ((Poly.fixed D 2).mul v.succ.small).add (.const D 4)⟩

def scheme (v : Word 0 D (fun i => m i)) : Scheme D (fun i => config (m i)) := by
  obtain ⟨a,b⟩ := wordHeight v
  have p : Period 1 D (fun i => period (m i)) :=
    ⟨(a.natAdd (m:=fun _ => 3) (Word.int D 3)).bind (ε:=0) (by decide)
      (fun y => y.power (b.add (.const D 3))),
      fun _ => twoPos _⟩
  exact ⟨fun _ => config_ok _,p,
    (Poly.fixed D 100000000).mul v.succ.small⟩

end Clock

namespace Campus

theorem raw_serial (s : List Job) : rawList s=serial rawJob s := by
  induction s <;> simp [rawList, *]

structure Read (D : Context I) (z : I → Campus) where
  ok : ∀ i, (z i).Stable
  size : Word 0 D (fun i => (z i).m)
  age : Word 0 D (fun i => (z i).age)
  book : Registry D (fun i => (z i).P) (fun i => (z i).book)
  core : GroveRead D (fun i => (z i).conf) (fun i => (z i).g)

def Read.of_bytes (q : ∀ i, (z i).Stable) (a : Fast 0 D (fun i => (z i).bytes))
    (b : Poly D (fun i => Clock.L (z i).m)) : Read D z := by
  unfold bytes at a
  have v : Word 0 D (fun i => (z i).m) :=
    ⟨a.left.left,Poly.mono b (fun i => Clock.low _)⟩
  have y := Clock.scheme v
  refine ⟨q,v,⟨a.left.right,v.small.mono (fun i => by simp; exact (q i).age)⟩,
    ⟨y.per,fun i => (q i).book,fun i => (q i).book.good,?_,?_,a.right.left.raiseTo 1⟩,
    ⟨y,fun i => (q i).valid,a.right.right.raiseTo 1⟩⟩
  · exact (Clock.wordHeight v).1.eq (fun i => by rw [(q i).height])
  · exact (Clock.wordHeight v).2.mono (fun i => Nat.le_of_eq (q i).height)

def Read.atCtx (v : Read D z) (a : Access E D e) : Read E (fun j => z (e j)) :=
  ⟨fun _ => v.ok _,v.size.atCtx a,v.age.atCtx a,v.book.atCtx a,v.core.atCtx a⟩

def Read.stay (v : Read D z) : Test 0 D (fun i => (z i).stay) :=
  v.age.succ.ltNat v.size.succ

def Read.reply (v : Read D z) : Fast 3 D (fun i => num (z i).reply) :=
  v.core.answer.read

def setup (c : ∀ i, Clean (s i)) (b : Poly D (fun i => Clock.L (s i).length))
    (a : Fast 0 D (fun i => rawList (s i))) :
    Work 3 D (fun i => (s i).length+1) (fun i => (start (s i)).bytes) := by
  have r : Stream 0 D (fun i => (s i).length+1) s (fun _ => rawJob) :=
    ⟨(a.eq (fun _ => raw_serial _)).weaken (fun _ => Nat.succ_pos _),.le (fun _ => Nat.le_succ _)⟩
  have k : Short D (fun i => (s i).length) := Poly.mono b (fun _ => Clock.low _)
  apply ((r.length k).raiseTo 3).save 0
  intro E q w
  have len : Word 0 E (fun i => (s i).length) := ⟨w,k.atCtx q⟩
  obtain ⟨y,p⟩ := Clock.wordHeight len
  have u := Clock.scheme len
  have r' : Stream 1 D (fun i => (s i).length+1) s (fun _ => rawJob) := ⟨r.read.raiseTo 1,r.size⟩
  have read := readCensus (r'.atCtx q) len.small y p
  apply (((w.both (Word.int E 0).read).weaken read.pos).raiseTo 3).both
  apply (read.raiseTo 3).save 1
  intro F e x
  have o := fun i => begin_ok (c i) (List.Perm.refl _)
  have v : Registry F (fun i => (start (s i)).P) (fun i => (start (s i)).book) :=
    ⟨u.per.atCtx e,fun i => (o i).book,fun i => (o i).book.good,
      (y.atCtx e).eq (fun i => by rw [(o i).height]; rfl),
      (p.atCtx e).mono (fun i => Nat.le_of_eq (o i).height),x⟩
  exact v.load (u.atCtx e)
    (Budget.le (fun i => Nat.le_succ_of_le (Nat.le_of_eq (o i).perm.length_eq))) read.pos

variable {u : I → Request}

def Read.keep (v : Read D z) (x : Fast 0 D (fun i => rawEdit (u i)))
    (a : ∀ i, RawLegal (z i).book.pool (u i)) (r : ∀ i, (z i).stay) :
    Work 3 D (fun i => (z i).book.fee (u i)+(z i).g.total (z i).conf ((z i).script (u i)))
      (fun i => pair (num 0) ((z i).next (u i)).bytes) := by
  let f := fun i => (z i).book.fee (u i)+(z i).g.total (z i).conf ((z i).script (u i))
  have h := fun i => (v.ok i).update (a i)
  have p := (v.book.update h (x.raiseTo 2)).weaken (n:=f) (fun _ => Nat.le_add_right ..)
  have g := (v.size.read.both v.age.succ.read).weaken p.pos
  apply ((Word.int D 0).read.weaken p.pos).both
  apply (g.raiseTo 3).both
  apply (p.raiseTo 3).save 1
  intro E e y
  have w := (v.book.atCtx e).script h ((x.atCtx e).raiseTo 2) y (Budget.le (m:=f)
    (fun _ => Nat.le_add_right ..))
  unfold Result.cell at y
  exact ((y.left.weaken p.pos).raiseTo 3).both ((v.core.atCtx e).sweep (fun i => (v.ok i).legal (a i))
    (fun i => (v.ok i).space (a i) (r i)) ⟨w.read.raiseTo 3,w.size⟩ (Budget.le (fun _ => Nat.le_add_left ..)))

def Read.exportList (v : Read D z) (x : Fast 0 D (fun i => rawEdit (u i)))
    (a : ∀ i, RawLegal (z i).book.pool (u i)) :
    Work 3 D (fun i => (z i).m+1) (fun i => pair (num 1) (rawList ((z i).exportList (u i)))) := by
  have p : Budget D (fun i => (z i).m+1) (fun i => (z i).book.pool.length) := by
    apply Budget.enough (Poly.fixed D 2)
    intro i; have := (v.ok i).few; have := (v.ok i).age; omega
  exact ((Word.int _ 1).read.weaken (fun _ => Nat.succ_pos _)).both
    (((v.book.renew a (x.raiseTo 2) p (fun _ => Nat.succ_pos _)).read.eq
      (fun i => (raw_serial _).symm)).raiseTo 3)

def Read.update (v : Read D z) (x : Fast 0 D (fun i => rawEdit (u i)))
    (a : ∀ i, RawLegal (z i).book.pool (u i)) :
    Work 3 D (fun i => (z i).charge (u i)) (fun i => (z i).result (u i)) := by
  apply (v.stay.raiseTo 3).choose
  · intro J E e g h
    exact (((v.atCtx g).keep (x.atCtx g) (fun _ => a _) h).eq
      (b:=fun j => (z (e j)).result (u (e j)))
      (fun j => by rw [result,ite_eq_left (h j)])).weaken
      (n:=fun j => (z (e j)).charge (u (e j))) (fun j => by rw [charge,ite_eq_left (h j)]; exact Nat.le_refl _)
  · intro J E e g h
    exact (((v.atCtx g).exportList (x.atCtx g) (fun _ => a _)).eq
      (b:=fun j => (z (e j)).result (u (e j)))
      (fun j => by rw [result,ite_eq_right (h j)])).weaken
      (n:=fun j => (z (e j)).charge (u (e j))) (fun j => by rw [charge,ite_eq_right (h j)]; exact Nat.le_refl _)

end Campus
end Two
