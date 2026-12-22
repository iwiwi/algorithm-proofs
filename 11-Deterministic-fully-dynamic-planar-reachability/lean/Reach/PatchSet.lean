module
public import Reach.HighDegree

@[expose] public section

/-! A new component can combine any number of disjoint old archives.
The names for all new incidences can be chosen after seeing this edit. -/
namespace Reach.Ports
open Flux Tape Thirds Naming Cost Model
open Classical
variable {n : Nat} {c d : Component n} {T : Places} {D : PredV Nat} {old bank : Cache}
    {g : c.Alloc} {h : d.Alloc} {v : c.Tree} {z : d.Tree}

namespace Component
variable {scope root : Signal Nat}

inductive Compatible (d : Component n) (D : PredV Nat) :
    Signal Nat → Cache → Cache → Prop where
  | empty : Compatible d D (fun _ => false) EmptyCache EmptyCache
  | one {c : Component n} {v : c.Tree} {g : c.Alloc} (l : c.Saved v g)
      {turn : Signal c.ports} :
      Edit c.f.ends d.f.ends c.f.rot d.f.rot (c.f.dir c.M) (d.f.dir d.M) c.a d.a D turn →
      Compatible d D c.dom (c.trace v) l.info.bank
  | both {s t : Signal Nat} {x y u w : Cache} :
      Compatible d D s x y → Compatible d D t u w → leavesApart s t →
      Compatible d D (fun v => s v || t v) (combined x u) (combined y w)

theorem Compatible.library (f : Compatible d D scope old bank) :
    Consistent old ∧ domains old scope := by
  induction f with
  | empty =>
    exact ⟨empty_consistent,fun _ h => h.elim (fun _ t => t.elim)⟩
  | one l => exact l.library
  | both _ _ apart a b =>
    exact ⟨combined_ok a.2 b.2 apart a.1 b.1,combined_domains a.2 b.2⟩

def usedAt (scope : Signal Nat) (T : Places) :=
  ∀ x z, T x = some z → scope (4*x.1) = true

def unionTable (s : Signal Nat) (T U : Places) : Places :=
  fun x => if s (4*x.1) then T x else U x

theorem join_places {U : Places} (s : Signal Nat) (m : Valid T) (z : Valid U) :
    Valid (unionTable s T U) := by
  constructor
  · intro x v k
    rw [unionTable] at k
    split at k
    · exact m.small _ _ k
    exact z.small _ _ k
  intro x y v e l h
  rw [unionTable,e] at l
  rw [unionTable] at h
  split at h
  · rename_i t; rw [ite_eq_left t] at l
    exact m.apart x y _ e l h
  rename_i t; rw [ite_eq_right t] at l
  exact z.apart x y _ e l h

def Imports (d : Component n) (D : PredV Nat) (s : Signal Nat) (old bank : Cache) :=
  ∃ T : Places, Valid T ∧ usedAt s T ∧
    ∀ h : d.Alloc, d.places h → preserves T d.f.ends d.a h → d.Accept h old bank D

theorem Saved.imports (l : c.Saved v g) {turn : Signal c.ports}
    (edit : Edit c.f.ends d.f.ends c.f.rot d.f.rot (c.f.dir c.M) (d.f.dir d.M) c.a d.a D turn) :
    d.Imports D c.dom (c.trace v) l.info.bank := by
  obtain ⟨T,m,read⟩ := c.encode l.named
  refine ⟨unionTable c.dom T (fun _ => none),join_places _ m empty_valid,?_,?_⟩
  · intro x z t
    rw [unionTable] at t; split at t <;> first | assumption | contradiction
  intro h p e
  apply l.welcome p _ edit
  apply complies _ e
  intro x
  have l : c.dom (4*(key c.f.ends c.a x).1) = true :=
    tag_on.mpr ⟨site c.f.ends x,rfl,rfl⟩
  rw [unionTable,ite_eq_left l]
  exact read x

theorem Imports.both {left right : Cache} (l : d.Imports D scope old bank)
    (r : d.Imports D root left right) (apart : leavesApart scope root) :
    d.Imports D (fun v => scope v || root v) (combined old left) (combined bank right) := by
  obtain ⟨T,m,u,h⟩ := l
  obtain ⟨U,k,z,t⟩ := r
  refine ⟨unionTable scope T U,join_places _ m k,?_,?_⟩
  · intro x e w
    unfold unionTable at w
    apply Bool.or_eq_true_iff.mpr
    split at w
    · exact .inl (by assumption)
    exact .inr (z _ _ w)
  intro a j f
  apply Welcome.both
  · apply h _ j
    intro x v p
    apply f x
    rw [unionTable,ite_eq_left (u _ _ p),p]
  apply t _ j
  intro x v p
  apply f x
  rw [unionTable,ite_eq_right (fun y => apart _ y (z _ _ p)),p]

theorem Compatible.inputs (l : Compatible d D scope old bank) : d.Imports D scope old bank := by
  induction l with
  | empty =>
    exact ⟨_,empty_valid,fun _ _ a => by contradiction,fun _ _ _ => Welcome.empty⟩
  | one h e => exact h.imports e
  | both _ _ z l r => exact l.both r z

theorem Compatible.places (l : Compatible d D scope old bank) :
    ∃ h, d.places h ∧ d.Accept h old bank D := by
  obtain ⟨_,v,_,t⟩ := l.inputs
  obtain ⟨_,z,k⟩ := d.assign v
  exact ⟨_,z,t _ z k⟩

end Component
end Reach.Ports
