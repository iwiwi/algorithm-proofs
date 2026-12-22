module
public import Reach.KeyLift

@[expose] public section

/-! A reflected region only pays for the old successors cut at its boundary. Every listed key accounts for one wedge of the edit certificate. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}
variable {r s : Key n → Key n} {c d : Key n → Nat} {g h : Block n}

def single {E : Type} (r s : Dart E → Dart E) (t : Signal (Dart E)) (x : Dart E) :
    Wedge r s t :=
  ⟨[],x,t x,⟨x,r x,.go (.stop _)⟩,
    ⟨x,s x,by simp only [List.nil_append]; have q : orderList (t x) [x] = [x] := by
                cases t x <;> rfl
              rw [q]; exact .go (.stop _)⟩,
    by intro z w; simp only [List.nil_append,List.mem_singleton] at w; rw [w]⟩

structure Cuts (G : Graph n) (r s : Key n → Key n) (t : Key n → Bool)
    (L : List (Key n)) : Prop where
  pair : ∀ e, active G e → t e = t e.swap
  spare : ∀ e, active G e → e ∉ L →
    t e = t (r e) ∧ (if t e then s (r e) = e else s e = r e)

open Classical in
noncomputable def backKey (g : Block n) (e : Key n) : g.c.ports :=
  if m : ran (key g) e then Classical.choose m else (Classical.choice g.c.root,false)

theorem back_key (l : Fitted G X r c g) (z) : backKey g (key g z) = z := by
  have p : ran (key g) (key g z) := ⟨z,rfl⟩
  rw [backKey,dite_eq_left p]
  exact l.unique (Classical.choose_spec p)

theorem port_flip (l : Fitted G X r c g) (u : Fitted G X s d h)
    (z : Replace a.atlas.groups b.atlas.groups g h)
    (name : ∀ f, active G f → c f = d f)
    {t L} (cuts : Cuts G r s t L) :
    PlaneSteps a.atlas b.atlas (2*L.length+1) := by
  obtain ⟨j,m⟩ := link_ports l u (fun _ v => v)
  obtain ⟨k,q⟩ := Classical.axiomOfChoice (port_onto l u m)
  let turn := t ∘ key g
  let after := fun x => k (h.c.f.r (j x))
  have conj (x) : h.c.f.r (j x) = j (after x) := (q _).symm
  have jump (x) : key g (after x) = s (key g x) := by
    rw [←m (after x),←conj,u.turn,m _]
  let W := L.map (single g.c.f.r after turn ∘ backKey g)
  have raw : PlaneSteps a.atlas b.atlas (2*W.length+1) := by
    refine .flip z j turn after W (fun w => port_name l u m w (name _ (l.edge w)))
      (port_onto l u m) (port_mate u m) (fun w => port_flag l u m w Iff.rfl) ?_ conj ?_
    · intro w
      simp only [turn,Function.comp_apply,key_twin,cuts.pair _ (l.edge w)]
    intro w
    by_cases p : key g w ∈ L
    · right
      refine ⟨single _ _ _ w,List.mem_map.mpr ⟨_,p,?_⟩,by simp [single]⟩
      rw [Function.comp_apply,back_key l]
    obtain ⟨v,y⟩ := cuts.spare _ (l.edge _) p
    left
    refine ⟨by simp only [turn,Function.comp_apply,l.turn]; exact v,?_⟩
    unfold Naming.neighbors turn
    simp only [Function.comp_apply]
    split at y <;> rename_i i
    · rw [ite_eq_left i]
      apply l.unique
      rw [jump,l.turn,y]
    rw [ite_eq_right i]
    apply l.unique
    rw [jump,l.turn,y]
  simpa only [W,List.length_map] using raw

end Reach.Rotation
