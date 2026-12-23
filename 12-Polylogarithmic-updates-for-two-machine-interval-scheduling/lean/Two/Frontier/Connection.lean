module
public import Two.Frontier.ShortRow

@[expose] public section

variable {δ ζ : Nat}
namespace Two.Machine
open Keys Cell Duo Change Agenda

def mailItem (x y : Ribbon) (q : Nat → Notice) (k : Nat) :=
  message ⟨x.face k,y.face k⟩ (q k)

def mail (x y : Ribbon) (q : Nat → Notice) (n : Nat) := rack (mailItem x y q) n

def postage (x y : Ribbon) (q : Nat → Notice) (i : Nat) :=
  reportFee ⟨x.face i,y.face i⟩ (q i)

def affordable (x y : Ribbon) (q : Nat → Notice) (k m : Nat) :=
  postage x y q 0 + portion 0 (postage x y q) k ≤ m

theorem affordable.mono {x y : Ribbon} {q : Nat → Notice} {k m r : Nat}
    (v : affordable x y q k m) (w : m ≤ r) : affordable x y q k r :=
  Nat.le_trans v w

theorem affordable.fixed {x y : Ribbon} {q : Nat → Notice} {k m r : Nat}
    (v : ∀ i, i ≤ k → postage x y q i ≤ r) (w : (k+1)*r ≤ m) :
    affordable x y q k m := by
  rw [Nat.succ_mul] at w
  exact Nat.le_trans (Nat.add_le_add (v _ (Nat.zero_le k))
    (portion_bound (fun i _ => v i))) (by omega)

structure Connection (δ ζ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (H h j : I → Nat)
    (d e : I → Agenda) (k : I → Nat) (l r : I → Ribbon) (q : I → Nat → Notice) where
  start : Column δ ζ D P H h j d l
  stop : Column δ ζ D P H h j e r
  time : Word δ D (fun i => k i)
  clock : ∀ i, Next (H i) (d i) (e i) (k i)
  pos : ∀ i, 1 ≤ m i
  read : Fast δ D (fun i => mail (l i) (r i) (q i) (k i))
  sound : ∀ i n, n ≤ k i → Notice.Sound (P i) ⟨(l i).face n,(r i).face n⟩ (q i n)
  paid : ∀ i, affordable (l i) (r i) (q i) (k i) (m i)

variable {I J : Type} {D : Context I} {E : Context J} {a : J → I}
  {P : I → Int} {m n H h j k : I → Nat} {d e : I → Agenda} {l r : I → Ribbon}
  {q : I → Nat → Notice}

def Connection.atCtx (v : Connection δ ζ D m P H h j d e k l r q) (z : Access E D a) :
    Connection δ ζ E (fun i => m (a i)) (fun i => P (a i)) (fun i => H (a i)) (fun i => h (a i))
      (fun i => j (a i)) (fun i => d (a i)) (fun i => e (a i)) (fun i => k (a i))
      (fun i => l (a i)) (fun i => r (a i)) (fun i => q (a i)) :=
  ⟨v.start.atCtx z,v.stop.atCtx z,v.time.atCtx z,fun _ => v.clock _,fun _ => v.pos _,
    v.read.atCtx z,fun _ => v.sound _,fun _ => v.paid _⟩

def PublicView.raiseTo {x : I → Face} (u : PublicView δ D P x) (γ : Nat)
    (le : δ ≤ γ := by decide) : PublicView γ D P x :=
  ⟨u.good,u.cell.raiseTo γ le,u.ask.raiseTo γ le⟩

def Connection.get {γ : Nat} {weight : I → Nat} (v : Connection δ ζ D m P H h j d e k l r q)
    (y : Word δ D (fun i => n i)) (g : ∀ i, n i ≤ k i) (le : δ+ζ+1 ≤ γ)
    (pos : ∀ i, 1 ≤ weight i) (paid : Budget D weight (fun i => postage (l i) (r i) (q i) (n i))) :
    Channel γ D weight P (fun i => ⟨(l i).face (n i),(r i).face (n i)⟩) (fun i => q i (n i)) := by
  have h₀ (i : I) := Nat.le_trans (g i) (v.clock i).stop
  have h₁ (i : I) : n i ≤ (e i).len := by rw [(v.clock i).len]; exact Nat.le_succ_of_le (g i)
  have b := v.start.clock.mono (n:=k) (fun i => (v.clock i).stop)
  have c := loadRack (f:=fun i => mailItem (l i) (r i) (q i)) v.read v.time b y g
  exact Channel.unpack (v.start.perm.raiseTo γ (by omega)) (fun i => v.sound i _ (g i))
    ((v.start.view y h₀).raiseTo γ le) ((v.stop.view y h₁).raiseTo γ le) (c.raiseTo γ (by omega)) paid pos

def quietMail (w : Word δ D (fun i => k i)) (p : Poly D k)
    (z : ∀ i n, n ≤ k i → (l i).face n=(r i).face n ∧ q i n=Notice.quiet) :
    Fast (δ+1) D (fun i => mail (l i) (r i) (q i) (k i)) := by
  have e (i : I) (n : Nat) (b : n ≤ k i) :
      message (same Face.unit) Notice.quiet=mailItem (l i) (r i) (q i) n := by
    rw [mailItem,←(z i n b).1,(z i n b).2]
    simp only [message,faceDelta,same,map,voidDiff,voidDelta]
  apply fillRack w p (Nat.le_refl _)
  · exact (stillPacket D (fun _ => Face.unit)).eq (fun i => e i 0 (Nat.zero_le _))
  · intro J E u _ j _ _ t
    exact (stillPacket E (fun _ => Face.unit)).eq (fun i => e _ _ (t i))

end Two.Machine
