module
public import Two.Frontier.CampusBill

@[expose] public section
namespace Two
open Machine Cell

theorem Listed.up {A : Algorithm} {x y k : Nat} {s : List Job} {z : Cell}
    (h : Listed A s z x k) (e : x ≤ y) : Listed A s z y k := by
  obtain ⟨a,p,t,r,u,v,w,d,b⟩ := h
  exact ⟨a,p,t,r,u,v,w,d,Nat.le_trans b (Nat.mul_le_mul_right _ e)⟩

theorem Listed.perm {A : Algorithm} {x k : Nat} {s l : List Job} {z : Cell}
    (h : Listed A s z x k) (e : s.Perm l) : Listed A l z x k := by
  obtain ⟨a,p,t,r,u,v,w,d,b⟩ := h
  obtain ⟨p',g,q⟩ := List.exists_perm_sublist v e
  rw [e.length_eq] at b
  exact ⟨a,p',t,r,g.trans u,q,w,d,b⟩

theorem Counted.up {A : Algorithm} {n x y d : Nat} {s : List Job} {z : Cell}
    (h : Counted A n s z x d) (e : x ≤ y) : Counted A n s z y d := by
  obtain ⟨k,t,r,a,b,l⟩ := h
  exact ⟨k,t,r,a,b,l.up e⟩

theorem Counted.perm {A : Algorithm} {n x d : Nat} {s l : List Job} {z : Cell}
    (h : Counted A n s z x d) (e : s.Perm l) : Counted A n l z x d := by
  obtain ⟨k,t,r,a,b,p⟩ := h
  exact ⟨k,t,r,a.perm e,b,p.perm e⟩

def ComparisonBound (A : Algorithm) (k C : Nat) : Prop :=
  ∀ (n : Nat) (s : List Job) (us : List Request),
    Clean s → TracesFit n s us →
    let factor := k * (bits (n+1))^9
    ∃ z b d t, Opened A n s z b ∧ Counted A n s z C d ∧
      b+d ≤ k * (bits (n+1))^6 * (s.length+1) ∧
      Trace A n C (factor*(n+1)) s us z (b+d) t ∧
      b+d+t ≤ k * (bits (n+1))^6 * (s.length+1) + factor*us.length

namespace Campus

open Clock

variable {n k C r b i w d used : Nat} {z : Campus} {s l : List Job} {u : Request} {A : Algorithm}

theorem initial_credit (s : List Job) (n k : Nat) :
    credit n k (start s)=basis n k*(s.length+1) := by
  rw [credit,show (start s).age=0 from rfl,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]
  rfl

namespace Program

variable (f : Program A k C)
include f

theorem openWorld (a : Clean s) (p : s.Perm l) (y : s.length≤n) :
    ∃ b d, Opened A n s (start s).bytes b ∧
      Counted A n l (start s).bytes C d ∧ b+d≤occupied n k (start s) ∧
      b+d ≤ (8*rate k)*L n^6*(s.length+1) := by
  have u := begin_ok a p
  obtain ⟨b,h,e⟩ := f.openList y a
  obtain ⟨d,g,v⟩ := f.query (z:=start s) y u
  refine ⟨b,d,h,g,?_,?_⟩
  have t : s.length+1 ≤ (start s).spend :=
    Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have := Nat.mul_le_mul_left (factor n k) t
  have : factor n k ≤ factor n k*(s.length+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos s.length)
  rw [occupied,Nat.mul_assoc,show (start s).m=s.length from rfl]
  omega
  have q : factor n k ≤ startup n k := raise n (Nat.le_refl _) (by decide)
  have p : startup n k ≤ startup n k*(s.length+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine Nat.le_trans (Nat.add_le_add e (Nat.le_trans v (Nat.le_trans q p))) ?_
  rw [←Nat.two_mul,startup,←Nat.mul_assoc 2,←Nat.mul_assoc 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by decide : 2≤8) (show k ≤ rate k from Nat.le_add_left ..)))

theorem trace (us : List Request) (a : TracesFit n s us)
    (v : z.Holds s) (y : z.m≤n) (h : used≤occupied n k z) :
    ∃ total, Trace A n C (full n k*(n+1)) s us z.bytes used total ∧
      used+total ≤ credit n k z + full n k*us.length := by
  induction us generalizing s z used with
  | nil =>
    exact ⟨0,⟨Nat.le_trans h (v.openPeak y k),rfl⟩,by
      rw [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
      exact Nat.le_trans h (v.credit y k)⟩
  | cons u us ih =>
    obtain ⟨_,ok,later⟩ := a
    have p := v.legal ok
    obtain ⟨t,w,c⟩ := f.step y v.toStable p
    rw [List.length_cons,Nat.mul_succ _ us.length]
    by_cases q : z.stay
    · have g := v.after ok q
      have b : (z.next u).m≤n := y
      obtain ⟨d,hq,lim⟩ := f.query b g
      have nextUse := keep_used z u v.toStable p q h c lim
      obtain ⟨m,x,e⟩ := ih later g b nextUse
      rw [result,ite_eq_left q] at w
      refine ⟨_,⟨_,_,_,_,_,.keep w,hq,Nat.le_trans nextUse (g.openPeak b _),rfl,x⟩,?_⟩
      have := keep_credit z u n k
      omega
    · have l : (z.exportList u).Perm (u.apply s) := u.apply_perm v.perm
      have o : Clean (z.exportList u) := v.book.clean.after p
      have b : (z.exportList u).length≤n := Nat.le_trans (Nat.le_of_eq l.length_eq) later.size
      obtain ⟨i,d,a,r',cost,_⟩ := f.openWorld o l b
      have g := begin_ok o l
      obtain ⟨m,x,e⟩ := ih later g b cost
      rw [result,ite_eq_right q] at w
      rw [charge,ite_eq_right q] at c
      have peak := renew_peak v.toStable y g.toStable b h c cost
      refine ⟨_,⟨_,_,_,_,_,.renew w l a,r',?_,rfl,x⟩,?_⟩
      · omega
      have := renew_credit (y:=start (z.exportList u)) v.toStable y q (v.exportSize p) rfl h c
      omega

theorem proof : ComparisonBound A (8*rate k) C := by
  intro n s us a t
  rw [covers]
  have v := begin_ok a (List.Perm.refl _)
  obtain ⟨b,d,h,p,y,first⟩ := f.openWorld a (List.Perm.refl _) t.size
  obtain ⟨l,g,z⟩ := f.trace us t v t.size y
  rw [initial_credit] at z
  have c : basis n k*(s.length+1)≤(8*rate k)*L n^6*(s.length+1) :=
    Nat.mul_le_mul_right _ (raise n (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_refl _))
  exact ⟨_,b,d,l,h,p,first,g,Nat.le_trans z (Nat.add_le_add_right c _)⟩

end Program
end Campus

theorem ordered_schedule : ∃ k C, ComparisonBound Campus.compiled.val k C := by
  obtain ⟨k,C,f⟩ := Campus.compiled.property
  exact ⟨_,_,f.proof⟩

end Two
