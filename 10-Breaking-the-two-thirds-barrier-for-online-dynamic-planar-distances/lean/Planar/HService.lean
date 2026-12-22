module
public import Planar.HDevice

@[expose] public section

noncomputable section
namespace Planar.SCPU.Heap
open Cell Target
variable {D E W : Nat}

structure Scheme (D E W : Nat) where
  core : Uniform D E W
  data : Size D E

namespace Scheme
variable (v : Scheme D E W) (a : Problem D E)

def device : Device :=
  ⟨v.core.p,v.core.space+v.data.input+v.data.outer+v.core.h+17⟩
def poly := (a.n+2)^v.device.exponent
def h := v.core.h+v.data.outer+5
def bound (k : Nat) := allowance a.n v.h k
def cash (u : Version W a) := 21*(lg v.core.rate a.n*u.credit)
def invariant (w : Weights a.m) (s : Store) (b : Nat) :=
  ∃ u : Version W a, u.w = w ∧ Live (v.device.cap a.n) (v.poly a) s u.data ∧ v.cash a u = b

theorem room : (a.n+2)^v.core.space ≤ v.poly a :=
  Nat.pow_le_pow_right (by omega) (by unfold device;simp only;omega)

theorem live (u : Version W a) : arena [] u.data (v.poly a) := (v.core.store a u).grow (v.room a)

theorem pair : lg v.data.outer a.n ≤ v.poly a := by
  have l : v.data.outer+0 ≤ v.device.exponent := by simp only [device];omega
  simpa only [allowance,Nat.pow_zero,Nat.mul_one] using! poly_allowance a.two l

theorem paid {k} (q : k ≤ 17) : lg v.core.h a.n * a.z^k ≤ v.poly a :=
  poly_allowance a.two (by simp only [device];omega)

theorem budget (u : Version W a) : v.cash a u ≤ v.bound a 24 := by
  have h := v.core.bank a u
  have p : 21*(lg v.core.h a.n*a.z^24) + lg v.data.outer a.n ≤ v.bound a 24 :=
    add_allowance _ _ _ _
  unfold cash;omega

theorem launch (w : Weights a.m) (l : a.legal w) :
    ∃ r, SafeCall (v.device.cap a.n) v.device.p.init (Store.start (v.device.cap a.n))
      (.tape (tape a.g w)) false r ∧
      Live (v.device.cap a.n) (v.poly a) r.heap (a.first W w l).data := by
  have t : (Feed.tape (tape a.g w)).price + bits 0 ≤ v.poly a :=
    Nat.le_trans (v.data.first a w l) (Nat.pow_le_pow_right (by omega) (by simp only [device];omega))
  obtain ⟨n,k,d⟩ := v.core.start a w l
  have b := Live.init (v.device.cap a.n) (v.poly a)
  obtain ⟨r,h,_,_,g⟩ := b.run (f:=.tape (tape a.g w)) (a:=false) rfl k
    (v.live a (a.first W w l)) (by omega) (Nat.le_trans d (v.room a)) (by change bits 0 ≤ _;omega)
  exact ⟨r,h,g⟩

theorem change (u : Assignment W a) {s : Store}
    (m : Live (v.device.cap a.n) (v.poly a) s u.old.data) :
    ∃ r, r.cost ≤ v.bound a 17 ∧ r.cost + v.cash a u.next ≤ v.bound a 15 + v.cash a u.old ∧
      SafeCall (v.device.cap a.n) v.device.p.change s (.pair u.e.val u.v) false r ∧
      Live (v.device.cap a.n) (v.poly a) r.heap u.next.data := by
  have t := v.data.edit a u.e u.v u.legal
  have f := v.pair a
  obtain ⟨n,k,d,b⟩ := v.core.write a u
  obtain ⟨r,h,o,_,g⟩ := m.run (f:=.pair u.e.val u.v) (a:=false) rfl k (v.live a u.next)
    (by omega) (Nat.le_trans d (v.paid a (Nat.le_refl _))) (by change bits 0 ≤ _;omega)
  have p (j) : 21*(lg v.core.h a.n*a.z^j) + lg v.data.outer a.n ≤ v.bound a j :=
    add_allowance _ _ _ _
  have := p 17;have := p 15
  change r.cost ≤ 21*n + 2*(Feed.pair u.e.val u.v).price + bits 0 + 3 at o
  exact ⟨r,by omega,by unfold cash;omega,h,g⟩

theorem read (u : Version W a) {s : Store} (m : Live (v.device.cap a.n) (v.poly a) s u.data)
    (x y : Fin a.n) :
    ∃ r, r.cost ≤ v.bound a 15 ∧
      SafeCall (v.device.cap a.n) v.device.p.ask s (.pair x.val y.val) true r ∧
      r.result = (encode (a.response u.w x y) : Int) ∧
      Live (v.device.cap a.n) (v.poly a) r.heap u.data := by
  have t := v.data.query a u.w x y
  have f := v.pair a
  obtain ⟨n,k,d⟩ := v.core.read a u x y
  obtain ⟨r,h,o,w,g⟩ := m.run (f:=.pair x.val y.val) (a:=true) rfl k (v.live a u)
    (by omega) (Nat.le_trans d (v.paid a (by decide)))
    (by change bits (encode (a.response u.w x y)) ≤ _;omega)
  have p : 21*(lg v.core.h a.n*a.z^15) + lg v.data.outer a.n ≤ v.bound a 15 :=
    add_allowance _ _ _ _
  change r.cost ≤ 21*n + 2*(Feed.pair x.val y.val).price + bits (encode (a.response u.w x y)) + 3 at o
  exact ⟨r,by omega,h,w,g⟩

def service (w : Weights a.m) (l : a.legal w) :
    Service a.g w v.device a.W (v.device.words a.n + v.device.cap a.n)
      (v.bound a 24) (v.bound a 17) (v.bound a 15) (v.bound a 15) where
  inv := v.invariant a
  space := Nat.le_add_right ..
  fits := by
    rintro _ _ _ ⟨_,_,h,_⟩
    exact h.fits (by change 2*v.poly a ≤ 64*(v.poly a+1);omega)
  start := by
    obtain ⟨r,h,g⟩ := v.launch a w l
    exact ⟨r,_,v.budget a (a.first W w l),Nat.add_le_add_left h.spent _,h,a.first W w l,rfl,g,rfl⟩
  edit := by
    rintro _ _ _ ⟨u,rfl,m,rfl⟩ e x l
    let q : Assignment W a := ⟨u,e,x,l⟩
    obtain ⟨r,y,t,h,g⟩ := v.change a q m
    exact ⟨r,_,y,t,h,q.next,rfl,g,rfl⟩
  ask := by
    rintro _ _ _ ⟨u,rfl,m,rfl⟩ x y
    obtain ⟨r,y',h,d,g⟩ := v.read a u m x y
    exact ⟨r,_,y',h,d,a.exact u.legal x y,u,rfl,g,rfl⟩

end Scheme
end Planar.SCPU.Heap
