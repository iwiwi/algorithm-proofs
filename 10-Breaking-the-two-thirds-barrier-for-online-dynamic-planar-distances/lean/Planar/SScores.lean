module
public import Planar.SFollowChart

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Reporting
open scoped Classical

theorem subline {F D : Nat → Int} {u n m : Nat} (h : Circular F m)
    (b : ∀ i, i < n → u+i < m) (e : ∀ i, i < n → D i = F (u+i)) :
    Circular D n := by
  intro z i j k l ij jk kl ln a
  apply h z (u+i) (u+j) (u+k) (u+l) (by omega) (by omega) (by omega) (b l ln)
  dsimp only
  rwa [←e i (by omega),←e j (by omega),←e k (by omega),←e l ln]

namespace Shore
variable (a : Shore) (u : a.U) (v : a.V) (p : a.R → Prop)

abbrev sourceAt (k : Nat) := a.line.point (a.B.lo u+k)
theorem source_mem (k : Nat) (h : k < a.len u) : a.sourceAt u k ∈ a.points u :=
  a.point_mem u _ (a.side u _ h)

def score (l : Nat) (x : a.R) :=
  if l < a.len u then a.price (a.sourceAt u l) (a.join u (a.addr x)) else 0

def profile : Profile where
  A := a.R
  e := a.d.rows.key
  inj := a.d.rows.inj
  L := a.sites u
  n := a.len u
  cap := a.d.ceiling
  d := a.score u
  bounded i x _ := by unfold score;split;exact a.ceiling _ _;exact Nat.zero_le _
  shape x y _ _ := subline (u:=a.B.lo u)
    (a.d.b.model.E.circular a.d.b.model.G a.line (a.join u (a.addr x)) (a.join u (a.addr y)))
    (fun _ h => a.B.valid (a.side u _ h)) (by intro i h;simp only [score,ite_eq_left h];rfl)

def shiftTo : (a.profile u).Offset := fun x => a.price (a.join u (a.addr x)) v
def routes := sparse a.d.b.a.v (fun x => (a.profile u).chart (a.shiftTo u x)) (a.outlets u p)
def chartData := pair (a.profile u).cache (a.routes u p)

theorem value_at (k : Nat) (h : k < a.len u) :
    (a.profile u).value (a.shiftTo u v) k = a.detour u (a.sourceAt u k) v := by
  apply Minimum.substitute
  intro x _
  change a.score u k x + _ = _
  simp only [score,ite_eq_left h];rfl

theorem unnamed (h : a.unknown u p v) : a.d.plain v := by
  obtain ⟨x,rfl,_⟩ := h;exact a.shown _

end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop}
  {v : ∀ i, (a i).V} {x : ∀ i, (a i).R} {l : I → Nat}

theorem Station.sourceAt (b : G.Station a u) (w : G.Idx l)
    (h : ∀ i, l i < (a i).len (u i)) :
    G.Port a (fun i => (a i).sourceAt (u i) (l i)) :=
  b.area.atPos ((b.area.lo b.index).add w) (fun i => (a i).B.valid ((a i).side _ _ (h i)))

theorem Guard.score (b : G.Guard a u) (m : G.Slot a x)
    (q : ∀ i, x i ∈ (a i).sites (u i)) (k : G.Idx l) :
    G.Idx (fun i => (a i).score (u i) (l i) (x i)) := by
  refine ⟨(Check.lt k (b.area.len b.loc.index)).sides ?_ ?_,
    b.area.atlas.ceiling.2.mono (fun i => ((a i).profile _).bounded _ _ (q i))⟩
  · have h := Access.use G (Subtype.val : {i // l i < (a i).len (u i)} → I)
    have y := (b.loc.pull h).sourceAt (k.pull h) (fun i => i.property)
    have t := (b.pull h).atSite (x:=fun j => x (Subtype.val j)) (Idx.pull m h) (fun _ => q _)
    refine (t.arrive (y:=fun j => (a j.val).sourceAt (u j.val) (l j.val))
      (fun i => (a i.val).plain _ _ ((a i.val).source_mem _ _ i.property)) y).1.same ?_
    intro i;dsimp only;rw [Shore.score,ite_eq_left i.property]
  · refine (Idx.const _ 0).1.same ?_
    intro i;dsimp only;rw [Shore.score,ite_eq_right i.property]

theorem Guard.profile (b : G.Guard a u) :
    G.Basis (fun i => (a i).profile (u i)) :=
  ⟨b.sites,b.area.len b.loc.index,b.area.atlas.ceiling,
    fun ⦃_ _ _ x _⦄ h m q k => (b.pull h).score (x:=x) q m k⟩

end Ctx
end Planar.SCPU
