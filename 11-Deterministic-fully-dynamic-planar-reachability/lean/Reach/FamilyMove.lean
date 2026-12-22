module
public import Reach.FamilyCost

@[expose] public section

/-! The state of one phase, spanning any number of components.
The group drawings and local order changes are the inputs. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}
open Model

structure Current (p : Ends V E) (N : V → Nat) (U : List V) (inv : Live E → Prop)
    (z : Live E) (B : V → VertexTree V) (G : List (Group n V E)) (old bank : Cache)
    (bytes : Nat) : Prop where
  state : inv z
  tree : tracks p U z.tree B
  family : Family p N G
  support : z.live = member (labelsOf G)
  budget : z.additions ≤ radius (6*n)
  data : ∃ o x y, Collection N B o G old bank bytes x y
  space : bound n 1 1 (price*4^3*6) 3 bytes

theorem Current.advance (now : Current p N U inv z B G old bank pay)
    (ctrl : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (ij : Inject p) (u : Inject N) (size : U.length ≤ 6*n)
    (toMap : Family p N H) (op : OrderedEdit G H D)
    (mark : Budget D k) (chg : introducedAll G H ≤ k)
    (room : z.additions + 3*k ≤ radius (6*n)) :
    ∃ z' C a w bytes total built,
      Current p N U inv z' C H a w bytes ∧
      Collection N C bank H a w bytes built total ∧
      bound n 1 2 (k*perPort) 5 total ∧ z'.additions ≤ z.additions + 3*k ∧
      ∃ i, i ≤ 6*k ∧ Batch p next step z B i z' C := by
  obtain ⟨_,_,_,prev⟩ := now.data
  obtain ⟨⟨L,t,q⟩,⟨M,b,x⟩⟩ := op.count now.family toMap ij u mark
  have last := now.family.draw now.support (ctrl.valid _ now.state).subset
  have del : ∀ e, z.live e → ¬member (labelsOf H) e → e ∈ L :=
    fun e g h => q _ ⟨show member (labelsOf G) e from now.support ▸ g,h⟩
  have ins : ∀ e, member (labelsOf H) e → ¬z.live e → e ∈ M :=
    fun e g h => x _ ⟨g,fun r => h (now.support.symm ▸ r)⟩
  obtain ⟨i,z',C,run,eq,h,g⟩ := trim ctrl toMap.small now.state B last.small del ins
  obtain ⟨f,r,l⟩ := ctrl.batch run now.state now.tree
  have draw := toMap.draw eq (ctrl.valid _ f).subset
  obtain ⟨marks,m,all⟩ := Naming.center_budget mark
  have roots := prev.banked (ctrl.valid _ now.state).subset now.tree last
  have few : z'.additions ≤ radius (6*n) := by omega
  obtain ⟨a,w,bytes,built,total,saved,recpt⟩ :=
    update_groups ctrl f few r size draw.disjoint draw.atGroup prev (scope:=zone G)
      (fun g b => prev.compatible last.disjoint (fun _ y => op.aligned _ y _ b)) all
  obtain ⟨_,P,_⟩ := ctrl.starts
  have len : i ≤ 6*k := by omega
  exact ⟨_,_,_,_,_,_,_,⟨f,r,toMap,eq,few,⟨_,_,_,saved⟩,saved.space draw P.all size⟩,saved,
    paid_total size len chg (recpt.limit roots l m),by omega,_,len,run⟩

theorem launch [DecidableEq E] [Inhabited E] (start : Family p N G)
    (u : Universe U) (size : U.length ≤ 6*n) :
    ∃ s B next inv step old bank bytes time built,
      Controller p U (1+4*radius (6*n)) (member (labelsOf G)) s B next inv step ∧
      Current p N U inv s B G old bank bytes ∧
      Collection N B EmptyCache G old bank bytes built time ∧ time ≤ 6*bytes := by
  obtain ⟨s,next,inv,r,_⟩ := phases start.pack
  obtain ⟨B,step,ctrl⟩ := online u r start.small
  have draw := start.draw ctrl.start (ctrl.valid _ ctrl.init).subset
  obtain ⟨_,_,_,_,_,save,q,b⟩ := cold ctrl size draw
  exact ⟨_,_,_,_,_,_,_,_,_,_,ctrl,
    ⟨ctrl.init,ctrl.starts,start,ctrl.start,by rw [ctrl.none]; exact Nat.zero_le _,
      ⟨_,_,_,save⟩,b⟩,save,q⟩

end Reach.Pairs
