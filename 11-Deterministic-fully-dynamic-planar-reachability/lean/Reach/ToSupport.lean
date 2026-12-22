module
public import Reach.MeterAll

@[expose] public section

/-! Apply the symmetric difference against the new support.
The two input drawings are enough to certify every intermediate
degree bound. No intermediate drawing is required. -/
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
variable {W : Nat} {T : PredV E} {L M : List E}

theorem small.restrict (u : small p S) (h : ∀ f, T f → S f) : small p T := by
  obtain ⟨l,w,t,a⟩ := u
  exact ⟨_,w,t,fun _ b => a _ (h _ b)⟩

theorem Family.small (h : Family p N H) : Pairs.small p (member (labelsOf H)) := by
  obtain ⟨_,d,t⟩ := h.initial
  rw [← t]; exact d.small

theorem fill (ctrl : Controller p U W S s A next inv step)
    (st : small p T) (m : inv z) (B : V → VertexTree V)
    (sub : ∀ f, z.live f → T f) (q : ∀ f, T f → ¬z.live f → f ∈ L) :
    ∃ i z' C, Batch p next step z B i z' C ∧ z'.live = T ∧ i ≤ L.length ∧
      z'.additions ≤ z.additions + L.length := by
  induction L generalizing z B with
  | nil =>
    refine ⟨_,_,_,.nil _ _,?_,Nat.le_refl _,Nat.le_refl _⟩
    funext f
    exact propext ⟨sub _,fun t => Classical.byContradiction fun b => nomatch q f t b⟩
  | cons e L ih =>
    by_cases u : T e ∧ ¬z.live e
    · obtain ⟨m',c⟩ := ctrl.step _ (.insert e) m
      have sub' : ∀ f, (next z (.insert e)).live f → T f := by
        rw [c.graph]
        rintro f (l|rfl)
        · exact sub _ l
        exact u.1
      have q' : ∀ f, T f → ¬(next z (.insert e)).live f → f ∈ L := by
        rw [c.graph]
        intro f t d
        exact (List.mem_cons.mp (q f t (fun k => d (.inl k)))).resolve_left (fun l => d (.inr l))
      obtain ⟨i,z',C,r,a,h,w⟩ := ih m' (step z B _) sub' q'
      rw [c.count,increment] at w
      exact ⟨_,_,_,.cons (st.restrict sub') r,a,by simp [h],by rw [List.length_cons]; omega⟩
    have q' (f) (t : T f) (d : ¬z.live f) : f ∈ L :=
      (List.mem_cons.mp (q f t d)).resolve_left (fun l => u (l ▸ (show T f ∧ ¬z.live f from ⟨t,d⟩)))
    obtain ⟨i,z',C,r,a,h,w⟩ := ih m B sub q'
    exact ⟨_,_,_,r,a,by rw [List.length_cons]; omega,by rw [List.length_cons]; omega⟩

theorem trim (ctrl : Controller p U W S s A next inv step)
    (st : small p T) (m : inv z) (B : V → VertexTree V) (now : small p z.live)
    (q : ∀ f, z.live f → ¬T f → f ∈ L) (x : ∀ f, T f → ¬z.live f → f ∈ M) :
    ∃ i z' C, Batch p next step z B i z' C ∧ z'.live = T ∧ i ≤ L.length+M.length ∧
      z'.additions ≤ z.additions + M.length := by
  induction L generalizing z B with
  | nil =>
    have sub (f) (a : z.live f) : T f := Classical.byContradiction fun t => nomatch q f a t
    rw [List.length_nil,Nat.zero_add]
    exact fill ctrl st m B sub x
  | cons e L ih =>
    by_cases u : z.live e ∧ ¬T e
    · obtain ⟨m',c⟩ := ctrl.step _ (.erase e) m
      have fit : small p (next z (.erase e)).live := by
        rw [c.graph]; exact now.restrict (fun _ b => b.1)
      have q' : ∀ f, (next z (.erase e)).live f → ¬T f → f ∈ L := by
        rw [c.graph]; exact fun f l w => (List.mem_cons.mp (q _ l.1 w)).resolve_left l.2
      have x' : ∀ f, T f → ¬(next z (.erase e)).live f → f ∈ M := by
        rw [c.graph]
        exact fun f t d => x f t (fun a => d ⟨a,fun l => u.2 (l ▸ t)⟩)
      obtain ⟨i,z',C,r,a,h,w⟩ := ih m' (step z B _) fit q' x'
      rw [c.count,increment] at w
      exact ⟨_,_,_,.cons fit r,a,by rw [List.length_cons]; omega,w⟩
    have q' (f) (t : z.live f) (d : ¬T f) : f ∈ L :=
      (List.mem_cons.mp (q f t d)).resolve_left (fun l => u (l ▸ (show z.live f ∧ ¬T f from ⟨t,d⟩)))
    obtain ⟨i,z',C,r,a,h,w⟩ := ih m B now q' x
    exact ⟨_,_,_,r,a,by rw [List.length_cons]; omega,w⟩

end Reach.Pairs
