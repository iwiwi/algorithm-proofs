module
public import Reach.Receive

@[expose] public section

/-! One staged execution. Decode the reset flag, answer word and payload, preserving the old permanent root and the saved pointer. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}
variable {o : Op n}

def stage (h : Term) := receive ;; h.block 9 ;; unpack 9 ;; .lit 12 3

structure Staged (w s D n : Nat) (M N : Mem) (o : Op n) (a b : Nat) (x : Data) : Prop where
  ready : Ready w s D n N x
  frame : Frame (floorAt D n) 0 M N
  which : N 0 = tagOf o.kind
  root : N 4 = M 4
  back : N 8 = M ptr
  flag : N 10 = a
  out : N 11 = b
  cmp : N 12 = 3

theorem stage_run (r : Live w s D n M x) (l : 13 ≤ D) (g : 9+h.width ≤ D)
    (f : Eval (2^w) h (request x o) t (test a b y)) (c : M ptr+6+2*t < s) :
    ∃ N, Spent w s (stage h) (command M o) N (10*t+26) ∧
      Staged w s D n M N o a b y ∧ N ptr ≤ M ptr+6+2*t := by
  have z : 13 ≤ floorAt D n := by unfold floorAt; omega
  obtain ⟨u,p,e⟩ := r.commanded o
  obtain ⟨U,A,pa,a₁,v⟩ := u.pack (by omega) (by omega)
  obtain ⟨a₀,b₀,c₀,d₀⟩ := command_words M o
  rw [a₀,b₀,c₀] at v
  obtain ⟨V,B,w₁,pb⟩ := v.run g f (by omega)
  obtain ⟨W,C,pc,k,j,m⟩ := test_action w₁.ok (by decide : first ≤ 9) (by omega) w₁.data
  have y₃ : 3 < 2^w := C.ok.bound (C.ok.slot (by omega))
  have D₀ := word_lit w W 12 3 (C.ok.slot (by omega)) y₃
  have H := act_reg C.ok (by decide : first ≤ 12) (Nat.le_refl _) (by omega) D₀
  let N := put W 12 3
  have q := B.chain (C.chain (H.trim (by decide)))
  have all := A.chain (q.trim (by decide))
  have result : Ready w s D n N y := ⟨H.ok,all.safe u.safe,
    (all.low u.ok (by omega) (by decide : 3 < 8) (by decide)).trans u.count,
    by rw [show N 9 = W 9 from put_ne (by decide) ..]; exact H.old m⟩
  refine ⟨N,(Spent.ofAct all).bump (by omega),⟨result,e.seq (all.frame.lower (by decide)),?_,?_,?_,
    (put_ne (by decide) ..).trans k,(put_ne (by decide) ..).trans j,put_eq ..⟩,?_⟩
  · exact (all.low u.ok (by omega) (by decide : 0 < 8) (by decide)).trans a₀
  · exact (all.low u.ok (by omega) (by decide : 4 < 8) (by decide)).trans (d₀ _ (by decide))
  · exact (q.low A.ok (by omega) (by decide : 8 < 9) (by decide)).trans (a₁.trans p)
  rw [show N ptr = W ptr from put_ne (by decide) ..]; omega

def rollback := move ptr 8 ;; move 0 11

theorem Staged.rollback (p : Staged w s D n M N o a b y) (r : Live w s D n M x) (l : 13 ≤ D) :
    ∃ Q, Exec w s Word.rollback N 2 Q ∧ Live w s D n Q x ∧ Q ptr = M ptr ∧ Q 0 = b := by
  have z : 13 ≤ floorAt D n := by unfold floorAt; omega
  have g := p.ready.ok
  have u := g.copy g.regs (by omega : 8 < floorAt D n) (p.ready.safe _)
  rw [p.back] at u
  let U := put N ptr (M ptr)
  have e : Good w s (floorAt D n) U :=
    ⟨(put_ne (by decide) ..).trans g.zeroed,(put_ne (by decide) ..).trans g.unit,
      g.regs,by rw [show U ptr = M ptr from put_eq ..]; exact r.ok.floor,
      by rw [show U ptr = M ptr from put_eq ..]; exact r.ok.room,g.words⟩
  have v := e.copy (by omega : 0 < floorAt D n) (by omega : 11 < floorAt D n)
    (u.safe p.ready.safe _)
  rw [show U 11 = b from (put_ne (by decide) ..).trans p.out] at v
  let Q := put U 0 b
  have l₁ : Q ptr = M ptr := (put_ne (by decide) ..).trans (put_eq ..)
  have a₁ (j) (a : 3 ≤ j) (k : j ≠ ptr) : Q j = N j :=
    (put_ne (by omega) ..).trans (put_ne (Ne.symm k) ..)
  have f : Frame (floorAt D n) 0 M Q := by
    refine ⟨Nat.le_of_eq l₁.symm,?_⟩
    intro j h k l
    exact (a₁ j (by omega) k).trans (p.frame.fixed _ h k l)
  have act : Exec w s Word.rollback N 2 Q := .seq u v
  exact ⟨Q,act,⟨⟨(put_ne (by decide) ..).trans e.zeroed,
    (put_ne (by decide) ..).trans e.unit,e.regs,by rw [l₁]; exact r.ok.floor,
    by rw [l₁]; exact r.ok.room,e.words⟩,act.safe p.ready.safe,
    (a₁ _ (by decide) (by decide)).trans p.ready.count,by
      rw [a₁ 4 (by decide) (by decide),p.root]; exact r.data.later f g.regs⟩,l₁,put_eq ..⟩

end Reach.Word
