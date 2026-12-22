module
public import Planar.SForest

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout Cell

def Net.tickets (b : Net) (n : Nat) : Menu (Ticket b.F n) :=
  let f := b.f.menu
  let v := Menu.fin (n+1)
  Menu.bool.product (v.product (v.product (f.product (f.product (f.product f)))))

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Net}
  {d : I → Bool} {p q : I → Prop} {k n : I → Nat} {w x y z : ∀ i, (b i).F}
  {a : ∀ i, (b i).A.Tree} {t : ∀ i, (b i).dual.A.Tree}
  {r : ∀ i, Ticket (b i).F (n i)}

theorem Test.byCase (h : G.Test d) (m : G.Check p) (l : G.Check q) :
    G.Check (fun i => if d i then p i else q i) := by
  exact (Ctx.cond h m.asFast l.asFast).same (by
    intro i
    dsimp only
    by_cases hd : d i = true <;> by_cases hp : p i <;> by_cases hq : q i <;> simp [hd,hp,hq])

theorem Network.tickets (m : G.Network b) (h : G.Idx n) (e : G.Small n) :
    G.Browse (fun i => (b i).tickets (n i)) := by
  have v := Browse.fin h.increment (e.add (Small.const G 1))
  have d := m.f.menu
  exact (Browse.bool G).product (v.product (v.product (d.product (d.product (d.product d)))))

theorem TreeRead.cold (u : G.TreeRead b a) (m : G.Idx k) :
    G.Inspect (fun i => (b i).f) (fun i => Cold (a i) (b i).face (k i)) := by
  intro J H f x h l
  have e := u.net.d.pull h
  apply e.all
  have g := h.comp e.access
  have v := u.pull g
  exact (v.net.f.eq (v.net.face e.idx) (l.pull e.access)).imp
    (Check.le (m.pull g) (v.depth (v.net.vertex e.idx)))

theorem TreeRead.ice (u : G.TreeRead b a) (m : G.Idx k)
    (l : G.Idx (fun i => (b i).f.key (x i))) :
    G.Inspect (fun i => (b i).f) (fun i => Ice (a i) (b i).face (k i) (x i)) :=
  u.net.dual.part (u.cold m) l

theorem TreeRead.mask (u : G.TreeRead b a) (v : G.TreeRead (fun i => (b i).dual) t)
    (l : G.Idx k) (h : G.Idx n) (x : G.Idx (fun i => (b i).f.key (w i)))
    (y : G.Idx (fun i => (b i).f.key (z i))) :
    G.Inspect (fun i => (b i).f) (fun i => Ticket.mask (a i) (t i) (k i) (n i) (w i) (z i)) := by
  have e := u.ice l x
  have p := u.ice h (u.net.face (v.pick y))
  intro J H f j g m
  exact ((e g m).and (p g m).neg).and ((v.pull g).under (y.pull g) m)

theorem TreeRead.color (u : G.TreeRead b a) (v : G.TreeRead (fun i => (b i).dual) t)
    (h : G.Count n) (m : G.Fast (fun i => ((b i).tickets (n i)).code (r i))) :
    G.Inspect (fun i => (b i).f) (fun i => Ticket.color (a i) (t i) (r i)) := by
  have mode : G.Test (fun i => (r i).1) := m.left
  have l : G.Idx (fun i => (r i).2.1.val) :=
    ⟨m.right.left,h.mono (fun i => Nat.le_of_lt_succ (r i).2.1.isLt)⟩
  have k : G.Idx (fun i => (r i).2.2.1.val) :=
    ⟨m.right.right.left,h.mono (fun i => Nat.le_of_lt_succ (r i).2.2.1.isLt)⟩
  let w i := (r i).2.2.2
  have y := m.right.right.right
  have x : G.Idx (fun i => (b i).f.key (w i).1) := ⟨y.left,u.net.f.codes.count _⟩
  have z : G.Idx (fun i => (b i).f.key (w i).2.1) := ⟨y.right.left,u.net.f.codes.count _⟩
  have j : G.Idx (fun i => (b i).f.key (w i).2.2.1) := ⟨y.right.right.left,u.net.f.codes.count _⟩
  have p : G.Idx (fun i => (b i).f.key (w i).2.2.2) := ⟨y.right.right.right,u.net.f.codes.count _⟩
  have left := u.ice l x
  have right := u.net.dual.fill (u.mask v l k x z) j p
  intro J H f e g s
  apply Check.same ((mode.pull g).byCase (left g s) (right g s))
  intro i
  simp only [w,Ticket.color]
  rcases r (f i) with ⟨_ | _,_,_,_,_,_,_⟩ <;> rfl

end Ctx
end Planar.SCPU
