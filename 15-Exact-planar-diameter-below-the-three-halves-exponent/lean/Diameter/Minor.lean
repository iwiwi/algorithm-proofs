module

public import Diameter.Facial
public import Diameter.Rotation.QEuler

@[expose] public section

/-!
# Deleting one connected color from a complete contact graph

Every other color has a representative on the same face of the
remaining spherical map. This argument uses corner occurrences and
allows repeated vertices of the exposed face.
-/

namespace Diameter.Minor

open Planar.QCircuit Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {c : V → Nat}
  {x y : V} {i j n h f : Nat}

def Contact (A : Layout V D) (c : V → Nat) (i j : Nat) :=
  ∃ d, c (A.vertex d) = i ∧ c (A.End d) = j

structure Complete (A : Layout V D) (c : V → Nat) : Prop where
  small : ∀ v, c v < 5
  connected : ∀ i, A.Connected (fun v => c v = i)
  contact : ∀ i j, i < 5 → j < 5 → i ≠ j → Contact A c i j

def keep (A : Layout V D) (c : V → Nat) (d : D) :=
  c (A.vertex d) ≠ 0 ∧ c (A.End d) ≠ 0

theorem keep_sym (ok : A.Valid face) (c : V → Nat) : A.Sym (keep A c) := by
  intro d
  simp only [keep,Layout.End,ok.dual,and_comm]

theorem complete_path {P : V → Prop} (cl : ∀ i, A.Connected (fun v => c v = i))
    (edge : Contact A c i j) (u : c x = i) (v : c y = j)
    (inc : ∀ v, c v = i ∨ c v = j → P v) :
    A.Component P x y := by
  obtain ⟨d,p,q⟩ := edge
  refine ⟨inc _ (.inl u),inc _ (.inr v),?_⟩
  intro Q inside
  have l : Q x = Q (A.vertex d) := cl i Q
    (fun _ a b => inside _ (inc _ (.inl a)) (inc _ (.inl b))) _ _ u p
  have r : Q (A.End d) = Q y := cl j Q
    (fun _ a b => inside _ (inc _ (.inr a)) (inc _ (.inr b))) _ _ q v
  exact l.trans ((inside _ (inc _ (.inl p)) (inc _ (.inr q))).trans r)

theorem Complete.outside (cl : Complete A c) : A.Connected (fun x => c x ≠ 0) := by
  intro Q inside x y a b
  by_cases same : c x = c y
  · apply cl.connected (c x) Q _ x y rfl same.symm
    intro d l r
    apply inside d <;> omega
  have p := complete_path (P:=fun z => c z ≠ 0) cl.connected
    (cl.contact (c x) (c y) (cl.small _) (cl.small _) same) (x:=x) (y:=y)
    rfl rfl (fun _ _ => by omega)
  exact p.2.2 _ inside

theorem Complete.joined (cl : Complete A c) (ok : A.Valid face) : A.Joined (keep A c) := by
  intro P step x y mx my px
  have alive (x) (m : A.Active (keep A c) x) : c x ≠ 0 := by
    obtain ⟨d,h,rfl⟩ := m
    exact h.1
  have same : A.Inside (fun x => c x ≠ 0) P := by
    intro d l r
    have h : keep A c d := ⟨l,r⟩
    refine propext ⟨step _ h,?_⟩
    intro p
    have q := step _ ((keep_sym ok c d).mp h) p
    rwa [Layout.End,ok.dual] at q
  exact Eq.mp (cl.outside P same x y (alive x mx) (alive y my)) px

theorem Complete.active (cl : Complete A c) (ok : A.Valid face)
    (a : c x ≠ 0) : A.Active (keep A c) x := by
  let j := if c x = 1 then 2 else 1
  have lt : j < 5 := by unfold j; split <;> omega
  have ne : c x ≠ j := by unfold j; split <;> omega
  obtain ⟨d,atx,aty⟩ := cl.contact (c x) j (cl.small _) lt ne
  have inside : A.Inside (fun z => c z ≠ 0) (A.Active (keep A c)) := by
    intro e u v
    have k : keep A c e := ⟨u,v⟩
    exact propext (iff_of_true ⟨e,k,rfl⟩ ⟨A.rev e,(keep_sym ok c e).mp k,rfl⟩)
  have p : A.Active (keep A c) (A.vertex d) :=
    ⟨d,⟨atx ▸ a,by rw [aty]; unfold j; split <;> omega⟩,rfl⟩
  exact Eq.mp (cl.outside _ inside _ _ (show c (A.vertex d) ≠ 0 by omega) a) p

def remove (cl : Complete A c) (ok : A.Valid face) : A.Restriction face where
  keep := keep A c
  ok := ok
  sym := keep_sym ok c
  joined := cl.joined ok
  has := by
    obtain ⟨d,l,r⟩ := cl.contact 1 2 (by decide) (by decide) (by decide)
    exact ⟨d,by unfold keep; omega⟩

theorem kept_classes (cl : Complete A c) (ok : A.Valid face) :
    let s := remove cl ok
    ∀ i, s.small.Connected (fun v => c v.val = i) := by
  intro s i Q inside x y a b
  have pos : i ≠ 0 := by
    obtain ⟨d,p,e⟩ := x.property
    have : c (A.vertex d) = i := by rw [e]; exact a
    exact this ▸ p.1
  let P (v : V) := ∀ h, Q (⟨v,h⟩ : s.Vertex)
  have step : A.Inside (fun v => c v = i) P := by
    intro d l r
    have k : s.keep d := ⟨by omega,by omega⟩
    have e := inside (⟨d,k⟩ : s.Dart) l r
    exact propext ⟨fun p _ => Eq.mp e (p _),fun p _ => Eq.mpr e (p _)⟩
  have e := cl.connected i P step x.val y.val a b
  exact propext ⟨fun p => (Eq.mp e (fun _ => p)) _,fun p => (Eq.mpr e (fun _ => p)) _⟩

theorem kept_edges (cl : Complete A c) (ok : A.Valid face)
    (p : i ≠ 0) (q : j ≠ 0) (m : i < 5) (l : j < 5) (e : i ≠ j) :
    let s := remove cl ok
    Contact s.small (fun v => c v.val) i j := by
  obtain ⟨d,a,b⟩ := cl.contact i j m l e
  exact ⟨⟨d,by change keep A c d; unfold keep; omega⟩,a,b⟩

end Diameter.Minor
