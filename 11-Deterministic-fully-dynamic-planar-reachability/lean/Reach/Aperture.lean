module
public import Reach.Tours
public import Reach.Material

@[expose] public section

/-! A finite-map sufficient condition for the two-boundary merge. There
are no noncrossing or odd-barrier hypotheses at the conclusion. -/
namespace Reach.Words
open Flux Signs Contours
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L R A B : List E}
    {x y : V} {G : Net V} {s : Signal E} {W : List F} {T : PredV V}
    {first second : F} {q : F → List E} {c : Frame V}

theorem edge_after {e : E} (h : Walk p x y (e::L)) :
    meets p e x := by
  cases h with
  | step j _ => exact (meet_edge j).1

theorem edge_before {e : E} (h : Walk p x y (e::L)) :
    ∃ a, a ∈ e::L ∧ meets p a y := by
  induction L generalizing e x with
  | nil =>
    cases h with
    | step j u => cases u; exact ⟨_,.head _,(meet_edge j).2⟩
  | cons a l ih =>
    cases h with
    | step _ u =>
      obtain ⟨b,m,t⟩ := ih u
      exact ⟨_,.tail _ m,t⟩

theorem touches_mark (h : Trip p x x L [y]) (odd : parity L s = true) :
    ∃ a, a ∈ L ∧ meets p a y := by
  cases h with
  | @visit _ _ _ l r _ w z =>
    cases l with
    | nil =>
      cases r with
      | nil => contradiction
      | cons a r => exact ⟨_,.head _,edge_after z.walk⟩
    | cons e l =>
      obtain ⟨a,m,t⟩ := edge_before w
      exact ⟨_,List.mem_append.mpr (.inl m),t⟩

variable [DecidableEq F]

theorem incident_mark (t : Tours p d L q) {a : F} {pos : Nat → V} {n i : Nat}
    (ordered : Trip p x x (q a) (stops pos n)) (odd : parity (q a) s = true)
    (h : i < n) : incident p d L (pos i) a := by
  obtain ⟨e,m,v⟩ := touches_mark (ordered.restrict
    (List.singleton_sublist.mpr (stops_member pos h))) odd
  have eq := (star_mem _ _ _ _).mp ((t.edges a).mem_iff.mp m)
  exact ⟨e,eq.1,v,eq.2⟩

theorem incidence_read (t : Tours p d L q) (a : F) (s : Signal E) :
    parity (q a) s = balance d L s a := by rw [perm (t.edges _),local_parity]

theorem charge_words (t : Tours p d L q) (unique : (first::second::W).Nodup)
    (h : balance d L s = plus (unit first) (unit second)) :
    branch s (q first) (q second) (W.map q) := by
  obtain ⟨e,n⟩ := List.nodup_cons.mp unique
  obtain ⟨r,_⟩ := List.nodup_cons.mp n
  have ne : first ≠ second := fun eq => e (eq ▸ List.mem_cons_self)
  refine ⟨by simp [incidence_read t,h,plus,unit,ne],
    by simp [incidence_read t,h,plus,unit,Ne.symm ne],?_⟩
  intro w m
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp m
  have na : a ≠ first := fun eq => e (.tail _ (eq ▸ l))
  have nb : a ≠ second := fun eq => r (eq ▸ l)
  simp [incidence_read t,h,plus,unit,na,nb]

variable [DecidableEq V] [DecidableEq E]
    {a : Bool → F} {u : Bool → List (Sheet E)} {b : Bool → V}

structure Ports (c : Frame V) (T : PredV V) (p : Ends V E) (d : Ends F E)
    (L : List E) (s : Signal E) (a : Bool → F) (W : List F)
    (q : F → List E) (b : Bool → V) (u : Bool → List (Sheet E)) : Prop where
  fit : Fitted c T
  nonempty : ∀ j, 0 < c.len j
  filled : Tours p d L q
  faces : ∀ j, Universe (a (!j) :: a j :: W)
  ordered : ∀ j, Normal p s (u j) (c.port j) (c.len j) (b j)
  word : ∀ j, forget (u j) = q (a j)
  voltage : balance d L s = plus (unit (a false)) (unit (a true))

omit [DecidableEq V] [DecidableEq E] in
theorem Ports.charge (o : Ports c T p d L s a W q b u) (j : Bool) :
    balance d L s = plus (unit (a (!j))) (unit (a j)) := by
  rw [o.voltage]
  cases j
  · exact swap _ _
  · rfl

omit [DecidableEq V] [DecidableEq E] in
theorem Ports.site (o : Ports c T p d L s a W q b u) (j : Bool) (i : Nat)
    (h : i < c.len j) : incident p d L (c.port j i) (a j) := by
  have k := normal_plain (o.ordered j)
  rw [o.word] at k
  exact incident_mark o.filled k (charge_words o.filled (o.faces j).unique (o.charge j)).2.1 h

theorem geometry (pl : Plane p d L) (o : Ports c T p d L s a W q b u)
    (r : Respects G L p s) : Drawn c T G := by
  have info (j : Bool) :
      Gap.Facial (plain G) (c.port j) (c.len j) ∧
      Gap.Facial G (fun i => (c.port j i,false)) (c.len j) ∧
      Extract.HubFace G (on c T (!j)) (c.port j) (c.len j) := by
    have h := as_words pl (o.faces j) o.filled
    have z := charge_words o.filled (o.faces j).unique (o.charge j)
    simp only [List.map_cons] at h
    rw [← o.word,← o.word] at h z
    obtain ⟨t,k,_⟩ := o.fit.inside (!j) _ (o.nonempty _)
    refine lifted_face h pl.distinct z r (o.ordered _) (o.ordered _) ⟨_,t,k⟩ ?_
    intro v m
    obtain ⟨l,y⟩ := reverse_index o.fit m
    exact ⟨_,l,y⟩
  refine ⟨o.fit,fun j => (info j).1,fun j => (info j).2.1,fun j _ _ => (info j).2.2,?_⟩
  intro j _ _
  apply barrier pl r (o.charge j) _ (o.site j)
  · intro v m i l eq
    have k := (o.fit.inside _ _ l).2.1
    rw [← eq,m.2] at k
    cases j <;> contradiction
  · intro v m
    obtain ⟨l,k⟩ := reverse_index o.fit m
    rw [← k]
    exact o.site _ _ l

end Reach.Words
