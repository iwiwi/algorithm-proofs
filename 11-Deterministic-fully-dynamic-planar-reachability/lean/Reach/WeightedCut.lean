module
public import Reach.ThinCuts

@[expose] public section

/-! A weighted separator from the excluded-minor condition, with disconnected graphs and isolated items. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v : V} {C P Q : PredV V}

theorem component_closed (a : Path G u v) (t : region G P) (e : P v) :
    P ⊑ Path G u := fun _ k => a.trans (walk_forget (t _ _ e k))

theorem component_live (s : both G) (a : endAt G u)
    (b : Path G u v) : endAt (onSet G (Path G u)) v := by
  cases b with
  | nil =>
    obtain ⟨w,t⟩ := a
    exact ⟨w,.nil,.edge t,t⟩
  | step p e => exact ⟨_,p.step e,p,s e⟩

theorem component_link (s : both G) (u : V) : linked (onSet G (Path G u)) := by
  apply region_linked
  have k (v) (h : Path G u v) : Within G (Path G u) u v := by
    induction h with
    | nil => exact .nil
    | step p e ih => exact ih.step ⟨p,p.step e,e⟩
  exact fun _ _ a b => ((s.on _).rev (k _ a)).trans (k _ b)

variable [Listed V] [Listed E] {A : PredV E} {p : E → V} {R : Nat}

theorem weighted_cut (a : allowed G) (s : both G) (k : clean G) (pos : 0 < R)
    (A : PredV E) (p : E → V) :
    ∃ Z, balanced G A p Z ∧ size Z ≤ size (endAt G) / R + 4*R := by
  let O := fun _ : V => False
  by_cases t : balanced G A p O
  · exact ⟨O,t,by rw [size_empty]; exact Nat.zero_le _⟩
  obtain ⟨P,t⟩ := Classical.not_forall.mp t
  obtain ⟨reg,t⟩ := Classical.not_imp.mp t
  obtain ⟨_,large⟩ := Classical.not_imp.mp t
  obtain ⟨u,m,_⟩ := heavy_meet large large
  let C := Path G u
  have stay (Q : PredV V) (j : region G Q) (w : ¬light A p Q) : Q ⊑ C := by
    obtain ⟨x,r,t⟩ := heavy_meet large w
    exact component_closed (walk_forget (reg _ _ m r)) j t
  by_cases l : endAt G u
  · let B := fun e => A e ∧ C (p e)
    have link := component_link s u
    have live := component_live s l (Path.nil : Path G u u)
    obtain ⟨c⟩ := connected_drawing _ _ (s.on C) (fun x e => k _ e.2.2)
      (a.sub (fun _ _ e => e.2.2)) link ⟨_,live⟩
    obtain ⟨Z,b,q⟩ := strip_separator (A:=B) (p:=p) c (s.on C) link pos
      (fun _ t => component_live s l t.2)
    have d : size (endAt (onSet G C)) ≤ size (endAt G) :=
      size_mono (fun _ h => ⟨_,h.choose_spec.2.2⟩)
    refine ⟨Z,?_,Nat.le_trans q (Nat.add_le_add (Nat.div_le_div_right d) (Nat.le_refl _))⟩
    intro Q j f
    apply Classical.byContradiction
    intro w
    have h := stay Q j w
    have g := b Q (fun _ _ x y => within_on (j _ _ x y) h) f
    apply w
    have e : mass A p Q ≤ mass B p Q := size_mono fun _ t => ⟨⟨t.1,h _ t.2⟩,t.2⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ e)
      (Nat.le_trans g (size_mono fun _ t => t.1))
  refine ⟨atom u,?_,by rw [atom_size]; exact Nat.le_trans (show 1 ≤ 4*R by omega) (Nat.le_add_left ..)⟩
  intro Q j f
  apply Classical.byContradiction
  intro w
  obtain ⟨x,g,_⟩ := heavy_meet w w
  have t := stay Q j w _ g
  have b {y} (t : Path G u y) : y=u := by
    induction t with
    | nil => rfl
    | step _ e ih => exact (l ⟨_,ih ▸ e⟩).elim
  exact f _ g (b t)

end Reach.Paths
