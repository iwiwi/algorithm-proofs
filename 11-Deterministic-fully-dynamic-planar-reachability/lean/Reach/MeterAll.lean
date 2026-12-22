module
public import Reach.KeepWhole

@[expose] public section

/-! Bound every new component handle and use the existing handles
for literal unchanged components with no hierarchy edits. -/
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
variable {marks : List Nat}

def receipts (N : V → Nat) (C : V → VertexTree V) (G H : List (Group n V E))
    (old : Cache) (marks : List Nat) (time : Nat) :=
  ∀ B T, SavedRoots N B old → (∀ t, diff B C t → t ∈ T) →
    time ≤ 2*(share (zone H) N T marks*rateStep n)+introducedAll G H

theorem add_receipts (r : receipts N C G H old marks time)
    (z : paid g.c.dom N C old marks i n)
    (d : leavesApart g.c.dom (zone H)) (b : j ≤ 2*i+introduced G g) :
    receipts N C G (g::H) old marks (j+time) := by
  intro B T h l
  have t := z _ _ h l
  have u := r _ _ h l
  have eq : share (zone (g::H)) N T marks =
      share g.c.dom N T marks + share (zone H) N T marks := by
    rw [zone,share,split_count d,split_count d,share,share]; omega
  have g : introducedAll G (g::H) = introduced G g + introducedAll G H := by
    rw [introducedAll,List.map_cons,List.sum_cons]; rfl
  rw [eq,g,Nat.add_mul]
  omega

theorem update_groups (ctrl : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (m : inv z) (few : z.additions ≤ radius (6*n)) (r : tracks p U z.tree C)
    (size : U.length ≤ 6*n) (q : clean H) (d : ∀ g, g ∈ H → Fits p N z g)
    (prev : Collection N B o G old bank pay work time)
    (layers : ∀ g, g ∈ H → Component.Compatible g.c D scope old bank)
    (all : ∀ x, centers D x → x ∈ marks) :
    ∃ a u bytes built total, Collection N C bank H a u bytes built total ∧
      receipts N C G H old marks total := by
  induction H with
  | nil => exact ⟨_,_,_,_,_,.empty,fun _ _ _ _ => Nat.zero_le _⟩
  | cons g H ih =>
    obtain ⟨v,w,e⟩ := fresh_tree ctrl m few r size (d g (.head _)).image (d g (.head _)).name
    have l := layers g (.head _)
    obtain ⟨a,u,pay,work,time,saved,score⟩ :=
      ih q.2 (fun _ h => d _ (.tail _ h)) (fun _ h => layers _ (.tail _ h))
    by_cases stay : g ∈ G ∧ edits old (g.c.shape v) = 0
    · obtain ⟨b,t,x,h,p⟩ := prev.keep stay.1 l.library.1 w.top e stay.2
      have z : paid g.c.dom N C old marks 0 n := fun _ _ _ _ => Nat.zero_le _
      exact ⟨_,_,_,_,_,.add x h p saved,add_receipts score z q.1 (Nat.zero_le _)⟩
    obtain ⟨b,t,x,y,ready,spent,cost⟩ :=
      do_work (d g (.head _)).image (ctrl.valid _ m) few w l all
    have ok : loaded N C g v b t := ⟨ready,w.height,e⟩
    have bill := visit_cost (G:=G) (g:=g) (payment spent).2.1 cost (fun b e => stay ⟨b,e⟩)
    exact ⟨_,_,_,_,_,.add t ok spent saved,
      add_receipts score (one_paid ok r l.library.1 (Nat.le_refl _)) q.1 bill⟩

theorem receipts.limit (r : receipts N C G H old marks time)
    (u : SavedRoots N B old) (d : Budget (diff B C) i) (z : marks.length ≤ j) :
    time ≤ 2*((3*i+j)*rateStep n)+introducedAll G H := by
  obtain ⟨T,l,f⟩ := d
  apply Nat.le_trans (r _ _ u f)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  have t := List.length_filter_le (zone H) (T.map (N ∘ pin))
  rw [List.length_map] at t
  have := List.length_filter_le (zone H) marks
  unfold share count
  omega

end Reach.Pairs
