module
public import Reach.Contractible

@[expose] public section

/-! The smaller graph for a useful edge. The residual graph
has a path avoiding any prescribed residual vertex, and the
two endpoints each contribute a neighbor at the contracted hub. -/
namespace Reach.Wagner
variable {V : Type} {G : Rel V} {a b x y : V}

theorem end_ne (k : clean G) (e : G a b) : a ≠ b := fun h => k _ (h ▸ e : G b b)

theorem more (k : clean G) (r : robust G)
    (e : G a b) (w : leftOver G (two a b) x) :
    ∃ y, G a y ∧ y ≠ b := by
  have ab := end_ne k e
  have p := r b a x ⟨⟨b,e⟩,ab⟩ ⟨w.1,fun n => w.2 (.inr n)⟩
  obtain ⟨z,v,t,_,f,q,_⟩ := first_exit (A:=one a) p rfl (fun n => w.2 (.inl n))
  change z = a at t
  subst z
  exact ⟨v,f,q.2⟩

structure Hub (G : Rel V) (a b : V) : Prop where
  sym : both G
  irr : clean G
  graph : linked G
  ok : allowed G
  well : strong G
  choose : useful G a b
  left : ∃ y, G a y ∧ y ≠ b
  right : ∃ y, G b y ∧ y ≠ a

def rest (G : Rel V) (a b : V) := leftOver G (two a b)

namespace Hub
variable (h : Hub G a b)
include h

theorem ab : a ≠ b := end_ne h.irr h.choose.1

theorem adjacent : contract G a b a x ↔
    x ≠ a ∧ x ≠ b ∧ (G a x ∨ G b x) := by
  constructor
  · rintro ⟨n,_,m,f|⟨_,f⟩|⟨e,_⟩⟩
    · exact ⟨n.symm,m,.inl f⟩
    · exact ⟨n.symm,m,.inr f⟩
    exact (n e.symm).elim
  rintro ⟨n,m,t⟩
  exact ⟨n.symm,h.ab,m,t.imp id (fun f => .inl ⟨rfl,f⟩)⟩

theorem survives (t : G x y) (m : x ≠ b) (n : y ≠ b) : contract G a b x y :=
  ⟨end_ne h.irr t,m,n,.inl t⟩

omit h in
theorem same_edge (m : x ≠ a) (n : y ≠ a) (t : contract G a b x y) : G x y :=
  t.2.2.2.resolve_right (fun w => w.elim (fun z => m z.1) (fun z => n z.1))

theorem hub_live : endAt (contract G a b) a := by
  obtain ⟨x,e,n⟩ := h.left
  exact ⟨x,h.survives e h.ab n⟩

theorem live (l : endAt (contract G a b) x) : endAt G x ∧ x ≠ b := by
  obtain ⟨y,_,m,_,t⟩ := l
  refine ⟨?_,m⟩
  rcases t with e|⟨rfl,_⟩|⟨_,e⟩
  · exact ⟨y,e⟩
  · exact ⟨_,h.choose.1⟩
  exact ⟨_,e⟩

theorem aside (l : endAt (contract G a b) x) (m : x ≠ a) : rest G a b x :=
  ⟨(h.live l).1,fun t => t.elim m (h.live l).2⟩

theorem nodrop (l : rest G a b x) : endAt (contract G a b) x := by
  obtain ⟨⟨y,t⟩,m⟩ := l
  by_cases p : y = b
  · subst y
    exact ⟨a,contract_sym h.sym _ _ (h.adjacent.mpr
      ⟨fun e => m (.inl e),fun e => m (.inr e),.inr (h.sym t)⟩)⟩
  exact ⟨y,h.survives t (fun e => m (.inr e)) p⟩

theorem passes (l : rest G a b x) (r : rest G a b y) :
    Within (contract G a b) (rest G a b) x y :=
  (h.well a b x y l r).expand fun _ _ t =>
    .edge ⟨t.1,t.2.1,h.survives t.2.2 (fun e => t.1.2 (.inr e))
      (fun e => t.2.1.2 (.inr e))⟩

theorem joined : linked (contract G a b) := by
  have path (z) (m : endAt (contract G a b) z) : Path (contract G a b) a z := by
    by_cases e : z = a
    · subst z; exact .nil
    obtain ⟨x,t⟩ := h.hub_live
    have l := h.aside ((contract_sym h.sym a b).at_right t) t.1.symm
    exact (Path.edge t).trans (walk_forget (h.passes l (h.aside m e)))
  exact fun _ _ l r => ((contract_sym h.sym a b).rev (path _ l)).trans (path _ r)

theorem shrinks [Listed V] : size (endAt (contract G a b)) < size (endAt G) :=
  size_lt (fun _ w => (h.live w).1)
    ⟨b,h.sym.at_right h.choose.1,fun t => (h.live t).2 rfl⟩

theorem draw [Listed V] (ih : Smaller G) : Nonempty (Drawing (contract G a b)) :=
  ih _ h.shrinks (contract_sym h.sym a b) (contract_clean G a b)
    (contract_allowed h.sym h.ok h.choose.1) h.joined ⟨a,h.hub_live⟩

end Hub

def Expansion (V : Type) := ∀ G : Rel V, ∀ a b, Hub G a b →
    Drawing (contract G a b) → Nonempty (Drawing G)

theorem draw_connected [Listed V] (expand : Expansion V)
    (G : Rel V) (s : both G) (k : clean G) (ok : allowed G)
    (l : linked G) (live : ∃ x, endAt G x) : Nonempty (Drawing G) := by
  have step : Smaller G := by
    intro H lt t c r u w
    exact draw_connected expand H t c r u w
  by_cases r : robust G
  · by_cases j : strong G
    · obtain ⟨x,y,edge⟩ := live
      obtain ⟨a,b,f⟩ := useful_edge s k j edge
      by_cases w : ∃ z, leftOver G (two a b) z
      · obtain ⟨z,m⟩ := w
        have n : leftOver G (two b a) z := ⟨m.1,fun e => m.2 e.symm⟩
        have h : Hub G a b :=
          ⟨s,k,l,ok,j,f,more k r f.1 m,more k r (s f.1) n⟩
        obtain ⟨d⟩ := h.draw step
        exact expand _ _ _ h d
      exact two_nodes s k l f.1 (fun v e => Classical.byContradiction fun t => w ⟨v,e,t⟩)
    exact draw_cut_pair step s k ok l r j
  exact draw_cut_vertex step s k ok l r
termination_by size (endAt G)

end Reach.Wagner
