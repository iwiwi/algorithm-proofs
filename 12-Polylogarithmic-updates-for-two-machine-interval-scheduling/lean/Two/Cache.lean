module

public import Two.Reporting
public import Two.Frontier.CampusTrace

@[expose] public section

namespace Two

open Machine Cell

/-! Cache the result in the right component of the externally visible
state. This transformation also accounts for the extra copy at export. -/

namespace Cache

def attach (A : Algorithm) := Code.both .copy A.report

def cache (A : Algorithm) : Algorithm :=
  let edit := Code.seq (.both (.seq .left .left) .right) A.update
  let post := Code.branch .left .copy (.both .left (.seq .right (attach A)))
  ⟨.seq A.init (attach A), .seq edit post, .right, .seq .left A.listing⟩

def state (z : Cell) (k : Nat) := pair z (num k)

variable {A : Algorithm} {s : List Job} {n R V k b d used newUsed amt cost t : Nat}
  {z y : Cell} {u : Request}

theorem read (h : Maximum s k) (p : Listed A s z R k) :
    Counted (cache A) n s (state z k) (32*R) (delivery n 0+bits (n+1)) := by
  refine ⟨k,_,.right,h,rfl,?_⟩
  obtain ⟨jobs,q,t,r,u,v,w,d,e⟩ := p
  refine ⟨jobs,q,_,.seq .left r,u,v,w,d,?_⟩
  have pos := Run.pos r
  rw [Nat.mul_assoc]
  omega

theorem init (h : Opened A n s z b) (q : Counted A n s z R d) :
    ∃ k i, Opened (cache A) n s (state z k) i ∧
      Counted (cache A) n s (state z k) (32*R) (delivery n 0+bits (n+1)) ∧
      i+(delivery n 0+bits (n+1)) ≤ 32*(b+d) := by
  obtain ⟨_,r,rfl⟩ := h
  obtain ⟨k,_,e,x,rfl,p⟩ := q
  have pos := Run.pos e
  exact ⟨k,_,⟨_,.seq r (.both .copy e),rfl⟩,read x p,by omega⟩

theorem turn (h : Edited A n u s z used y amt cost) (q : Counted A n (u.apply s) y R d)
    (r : newUsed ≤ 32*used) (k : Nat) :
    ∃ l a w, Edited (cache A) n u s (state z k) newUsed (state y l) a w ∧
      Counted (cache A) n (u.apply s) (state y l) (32*R) (delivery n 0+bits (n+1)) ∧
      w+(delivery n 0+bits (n+1)) ≤ 32*(cost+d) ∧
      a+(delivery n 0+bits (n+1)) ≤ 32*(amt+d) := by
  cases h with
  | keep h =>
    obtain ⟨l,_,e,x,rfl,p⟩ := q
    have pos := Run.pos e
    refine ⟨l,_,_,.keep (.seq (.seq (.both (.seq .left .left) .right) h)
      (.no .left (.both .left (.seq .right (.both .copy e))))),read x p,?_,?_⟩ <;> omega
  | renew h p a =>
    obtain ⟨l,i,out,m,w⟩ := init a (q.perm p.symm)
    have pos := Run.pos h
    refine ⟨l,_,_,.renew (.seq (.seq (.both (.seq .left .left) .right) h) (.yes .left .copy))
      p out,m.perm p,?_,?_⟩ <;> omega

theorem trace {us : List Request} (p : Trace A n R V s us z used t) (k : Nat)
    (r : newUsed ≤ 32*used) :
    ∃ v, Trace (cache A) n (32*R) (32*V) s us (state z k) newUsed v ∧
      v ≤ 32*t := by
  induction us generalizing s z used newUsed t k with
  | nil =>
    obtain ⟨a,y⟩ := p
    exact ⟨0,⟨by omega,rfl⟩,by omega⟩
  | cons u us ih =>
    obtain ⟨y,b,w,d,tail,h,q,cost,eq,path⟩ := p
    obtain ⟨l,a,x,edit,m,step,bound⟩ := turn h q r k
    obtain ⟨t',g,u'⟩ := ih path l bound
    exact ⟨_,⟨_,_,_,_,_,edit,m,by omega,rfl,g⟩,by omega⟩

theorem traceUp {us : List Request} {W S : Nat}
    (p : Trace A n R V s us z used t) (c : V ≤ W) (d : R ≤ S) :
    Trace A n S W s us z used t := by
  induction us generalizing s z used t with
  | nil => exact ⟨Nat.le_trans p.1 c,p.2⟩
  | cons u us ih =>
    obtain ⟨_,_,_,_,_,e,h,q,z,g⟩ := p
    exact ⟨_,_,_,_,_,e,h.up d,Nat.le_trans q c,z,ih g⟩

theorem result {C : Nat} (h : ComparisonBound A k C) : SchedulesOnline (cache A) (32*k) (32*C) := by
  refine ⟨rfl,?_⟩
  intro n s us clean fit
  obtain ⟨z,b,d,t,openA,q,x,g,e⟩ := h n s us clean fit
  obtain ⟨j,i,w,a,c⟩ := init openA q
  obtain ⟨v,path,y⟩ := trace g j c
  have scale (p m : Nat) : 32*(k*bits (n+1)^p*m) ≤ 32*k*bits (n+1)^p*m :=
    Nat.le_of_eq (by simp only [Nat.mul_assoc])
  have single : 32*C ≤ 32*C := Nat.le_refl _
  refine ⟨_,_,_,_,w,a.up single,Nat.le_trans c (Nat.le_trans
    (Nat.mul_le_mul_left 32 x) (scale 6 _)),traceUp path (scale 9 _) single,?_⟩
  have w := Nat.add_le_add (scale 6 (s.length+1)) (scale 9 us.length)
  omega

end Cache

/-- Four closed programs, expressed only in the first-order instruction set. -/
def scheduler : Algorithm := Cache.cache Campus.compiled.val

theorem cached_schedule : ∃ k C, SchedulesOnline scheduler k C := by
  obtain ⟨k,C,a⟩ := ordered_schedule
  exact ⟨32*k,32*C,Cache.result a⟩

end Two
