module
public import Two.Frontier.Journey
public import Two.Frontier.Preload

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Orchard Agenda

variable {I : Type} {D : Context I} {a : I → Walk} {f : I → Orchard}
  {m : I → Nat}

/-- The only remaining input to a busy spatial node is its children's
two records, with the virtual inputs used at an address leaf. -/
def Dispatch (δ ζ : Nat) (D : Context I) (m : I → Nat) (a : I → Walk) (f : I → Orchard)
    (b : Bool) :=
  Connection δ ζ D m (fun i => (a i).src.P) (fun i => (a i).src.H)
    (fun i => (a i).src.depth) (fun i => (a i).src.rank)
    (fun i => (a i).d) (fun i => (a i).e) (fun i => (a i).k)
    (fun i => (if b then Transition.right else Transition.left) ((a i).trans (f i)))
    (fun i => (if b then Transition.newR else Transition.newL) ((a i).trans (f i)))
    (fun i => (if b then Transition.dy else Transition.dx) ((a i).trans (f i)))

def Journey.desk (v : Journey δ D a f)
    (x : Dispatch δ 0 D m a f false) (y : Dispatch δ 0 D m a f true)
    (p : ∀ i, ((a i).run (f i)).fee ≤ m i) :
    Desk δ D m (fun i => (a i).src.P) (fun i => (a i).src.tag) (fun i => (a i).src.H)
      (fun i => (a i).src.depth) (fun i => (a i).src.rank)
      (fun i => (a i).d) (fun i => (a i).e) (fun i => (a i).w.mass)
      (fun i => (a i).w.n) (fun i => (a i).trans (f i)) := by
  refine ⟨v.nav.tag,?_,?_,?_,fun i => (v.valid i).proceed.ready,?_,?_,?_⟩
  · simp only [Walk.point]; exact v.nav.signal
  · simp only [Walk.prior]; exact v.state.deck
  · simp only [Walk.prior]; exact fun i => (v.valid i).good.crown.safe
  · simp only [Walk.keep]; exact x
  · simp only [Walk.keep]; exact y
  · simp only [Walk.price] at p; exact p

def Journey.build (v : Journey 0 D a f) (h : ∀ i, 0<(a i).volume (f i))
    (x : Dispatch 0 2 D (fun i => (a i).src.H^2*(2*m i)) a f false)
    (y : Dispatch 0 2 D (fun i => (a i).src.H^2*(2*m i)) a f true)
    (pos : ∀ i, 1≤m i) (p : ∀ i, ((a i).run (f i)).fee ≤ (a i).src.H^2*(2*m i))
    (u : Fast 3 D (fun i => ((a i).next (f i)).rest (a i).dst (a i).e)) :
    Work 3 D m (fun i => shipment (a i) (f i)) := by
  unfold Dispatch at x y
  have c := v.len
  apply ((((x.prepare c).both (y.prepare c)).raiseTo 3).weaken pos).save 0
  intro E k r
  have g := (v.atCtx k).desk ((x.atCtx k).useTable r.left) ((y.atCtx k).useTable r.right) p
  have z := g.run ((v.skip.atCtx k).iff (fun _ => by rw [Walk.vol]))
    (fun i _ => (v.valid i).proceed.marks (v.valid i))
  have scale : Poly E (fun i => (a i).src.H^2 * 2) 2 := ((v.nav.large.atCtx k).pow 2).mul (Poly.fixed _ 2)
  apply (z.spend (r:=2) (m:=m) (Budget.enough scale (fun i => Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))).save 0
  intro F q w
  have d := k.comp q
  have len := (v.keep.succ.eq (y:=fun i => (a i).e.len)
    (by intro i; rw [(v.valid i).tick.len])).read.atCtx d
  unfold spendRow at w
  have y := ((((len.both w.left).raiseTo 3).both (u.atCtx d)).both (w.right.raiseTo 3)).raiseTo 3
  apply (y.weaken pos).eq
  intro i
  have s := v.valid i
  have b := s.count
  rw [ite_eq_right (Nat.ne_of_gt (h i))] at b
  have r : ((a i).next (f i)).head.header (a i).dst.P (a i).dst.tag (a i).e =
      pair (num (a i).e.len) (row (a i).src.P (a i).src.tag (a i).e
        ((a i).send ((a i).trans (f i)))) := by
    rw [Deck.header,b,Walk.top]; rfl
  rw [shipment,Orchard.store,bundle,b,ite_eq_right (Nat.ne_of_gt s.tick.live.positive),r,news,
    Walk.release,Walk.new,showTo,Walk.top,Walk.prior,Walk.keep]
  rfl

end Two.Machine
