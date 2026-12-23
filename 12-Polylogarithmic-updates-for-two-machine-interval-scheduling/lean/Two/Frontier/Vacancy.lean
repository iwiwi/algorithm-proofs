module
public import Two.Frontier.ChargeRow

@[expose] public section
namespace Two
open Duo Agenda Keys

def Agenda.initial : Agenda := ⟨1,fun _ => 1⟩
theorem Agenda.startup {H : Nat} (p : Large H) : Agenda.Valid H Agenda.initial :=
  ⟨Nat.le_refl _,p.pos,fun _ _ h => h,fun _ _ _ => Nat.le_refl _,fun _ _ _ => p.pos⟩

theorem Agenda.plainZero (d : Agenda) (i : Nat) : d.after (fun _ => 0) i=0 := portion_zero ..

theorem Agenda.zero (d : Agenda) (i : Nat) : d.age (fun _ => 0) i=0 := by
  have z : d.load (fun _ => 0)=fun _ => 0 := by funext; simp [load]
  rw [age,after,z,portion_zero]

def Ribbon.nil : Ribbon := ⟨fun _ => Face.unit,fun _ => 0,fun _ => 0,fun _ => 0⟩
def Deck.empty : Deck := ⟨fun _ => Site.unit,fun _ => 0,fun _ => 0,fun _ => 0⟩

theorem Deck.blank (P : Int) (b : Bool) : empty.ribbon P b = Ribbon.nil := by
  simp only [ribbon,empty,Ribbon.nil,Site.unit_face]

theorem Ribbon.vacant {P : Int} (hp : 0<P) (H h j : Nat) (d : Agenda) :
    nil.Valid P H h j d := by
  have tiny : Face.unit.signs.Tiny := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨rfl,fun _ _ => Face.pure _,fun _ _ => Triple.emptyRange (radius_nonneg hp _),
    fun _ _ _ => Face.self _,?_,fun _ _ _ => tiny,fun _ _ _ _ => rfl,
    fun _ _ => Settled.small (Face.pure P).tags (by exact Nat.zero_le _),fun _ _ _ _ => id,
    fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,fun _ _ _ _ h => (not_mem _ h).elim,fun _ _ => Nat.zero_le _,
    fun _ _ _ => ⟨Nat.zero_le _,by simp [nil]⟩,
    fun _ _ _ => ⟨Omit.empty hp _,empty,(Face.self _).kept,Nat.zero_le _⟩,fun _ _ _ => Nat.zero_le _⟩
  intro i _ _
  exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,tiny.modest ..,Nat.zero_le _,Nat.zero_le _,
    tiny.light ..,Nat.zero_le _,Face.small (Face.pure _) tiny _ _ _⟩

theorem Deck.vacant {P : Int} (hp : 0<P) (b : Bool) (H : Nat) (d : Agenda) :
    empty.State P b H d Ribbon.nil Ribbon.nil := by
  have f (i : Nat) : empty.atRank Ribbon.nil Ribbon.nil i =
      ⟨Face.unit.copy,Face.unit.copy,Face.unit,Site.unit,Site.unit.echo⟩ := rfl
  have g := Site.echo_station hp (Face.pure P) rfl (Site.initial hp b) (Site.unit_fit P)
  have y := Site.copyCold hp (Face.pure P) rfl (Site.initial hp b) (Site.unit_fit P)
    (Site.void_tags P).symm
  refine ⟨rfl,fun _ _ _ => Nat.le_refl _,fun _ _ _ => g,?_,
    fun _ _ _ _ => id,fun _ _ _ _ => id,fun _ _ _ => by change H*0≤_; simp,?_,
    fun _ _ _ _ => ⟨rfl,rfl,(Site.void_tags P).symm⟩,fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_,fun _ _ _ => Nat.zero_le _⟩
  · intro i _ _
    exact Site.echo_peer P b Site.unit
  · intro i _ _
    rw [f,show empty.width = fun _ => 0 from rfl,exposure,d.zero,d.plainZero]
    simp only [amp,Nat.mul_zero,Nat.add_zero]
    exact y
  · intro i _ _
    exact ⟨Keys.card_diff Keys.empty ((empty.atRank Ribbon.nil Ribbon.nil i).link P).base.keys,
      by simp [empty]⟩

theorem Deck.noScore (P : Int) (b : Bool) (H j : Nat) (d : Agenda) :
    empty.score P b H j d Ribbon.nil Ribbon.nil = 0 := by
  have n (i : Nat) : d.span empty.width i=0 := by simp [span,empty,d.plainZero]
  have q : empty.bank P b d Ribbon.nil Ribbon.nil = fun _ => 0 := by
    funext i
    rw [bank,n,Station.ledger_zero]
  rw [score,Agenda.score,q,portion_zero,show empty.width = fun _ => 0 from rfl,d.zero,group_zero]
  rfl

theorem Ribbon.noCharge (P : Int) (H h k n : Nat) (d : Agenda) :
    nil.Alter P H h d k 0 n nil (fun _ => Notice.quiet) := by
  refine ⟨?_,fun _ _ => Notice.still (Face.pure _),fun _ _ => Notice.calm ..,
    fun _ _ _ => Nat.le_refl _,fun _ _ _ => ⟨rfl,rfl,rfl⟩,fun _ _ _ => Nat.zero_le _⟩
  funext i
  simp only [nil,renew,arrive,after,portion_zero,Nat.add_zero,ite_self]

end Two
