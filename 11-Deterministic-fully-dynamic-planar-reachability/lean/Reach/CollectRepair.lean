module
public import Reach.LocalSum

@[expose] public section

/-! Simultaneously rebuild every surviving, newly split or merged
component from a common bank. Old component types are arbitrary. -/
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
open Naming

theorem collect (ctrl : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (m : inv z) (few : z.additions ≤ radius (6*n)) (r : tracks p U z.tree C)
    (size : U.length ≤ 6*n) (q : clean H) (d : ∀ g, g ∈ H → Fits p N z g)
    (layers : ∀ g, g ∈ H → Component.Compatible g.c D scope old bank)
    {marks : List Nat} (all : ∀ x, centers D x → x ∈ marks) :
    ∃ a u pay work time, Collection N C bank H a u pay work time ∧
      paid (zone H) N C old marks work n := by
  induction H with
  | nil => exact ⟨_,_,_,_,_,.empty,fun _ _ _ _ => Nat.zero_le _⟩
  | cons g G ih =>
    obtain ⟨v,w,e⟩ := fresh_tree ctrl m few r size (d g (.head _)).image (d g (.head _)).name
    have l := layers g (.head _)
    obtain ⟨b,t,x,y,ready,spent,cost⟩ :=
      do_work (d g (.head _)).image (ctrl.valid _ m) few w l all
    have ok : loaded N C g v b t := ⟨ready,w.height,e⟩
    obtain ⟨a,u,pay,work,time,saved,price⟩ :=
      ih q.2 (fun _ h => d _ (.tail _ h)) (fun _ h => layers _ (.tail _ h))
    exact ⟨_,_,_,_,_,.add t ok spent saved,
      add_paid q.1 (one_paid ok r l.library.1 cost) price⟩

theorem cold (ctrl : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (size : U.length ≤ 6*n) (draw : Draw p N s H) :
    ∃ old bank pay work time, Collection N A EmptyCache H old bank pay work time ∧
      time ≤ 6*pay ∧ Model.bound n 1 1 (price*4^3*6) 3 pay := by
  have few : s.additions ≤ radius (6*n) := by rw [ctrl.none]; exact Nat.zero_le _
  have quiet : ∀ x, centers (fun _ => False) x → x ∈ ([] : List Nat) :=
    fun _ ⟨_,h,_⟩ => h.elim
  obtain ⟨a,u,pay,work,time,saved,_⟩ :=
    collect ctrl ctrl.init few ctrl.starts size draw.disjoint draw.atGroup
      (fun _ _ => .empty) quiet
  obtain ⟨L,P,_⟩ := ctrl.starts
  exact ⟨_,_,_,_,_,saved,saved.total.2.2,saved.space draw P.all size⟩

theorem move_all (ctrl : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (size : U.length ≤ 6*n) (m : inv z) (t : tracks p U z.tree B)
    (prev : Collection N B o G old bank pay work time) (last : Draw p N z G)
    (ops : Batch p next step z B i z' C) (draw : Draw p N z' H) (align : changesTo G H D)
    (few : z'.additions ≤ radius (6*n)) (mark : Budget D k) :
    inv z' ∧ tracks p U z'.tree C ∧
    ∃ a u bytes active total, Collection N C bank H a u bytes active total ∧
      Model.bound n 1 1 (price*4^3*6) 3 bytes ∧
      active ≤ (3*(i*(2*toll U.length))+k)*rateStep n ∧ total ≤ active+H.length := by
  obtain ⟨f,r,l⟩ := ctrl.batch ops m t
  obtain ⟨marks,h,all⟩ := center_budget mark
  have roots := prev.banked (ctrl.valid _ m).subset t last
  obtain ⟨_,_,_,_,_,saved,price⟩ :=
    collect ctrl f few r size draw.disjoint draw.atGroup (scope:=zone G)
      (fun g b => prev.compatible last.disjoint (fun _ u => align _ u _ b)) all
  obtain ⟨L,P,_⟩ := ctrl.starts
  exact ⟨f,r,_,_,_,_,_,saved,saved.space draw P.all size,
    price.bound roots l h,saved.total.2.1⟩

end Reach.Pairs
