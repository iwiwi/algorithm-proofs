module
public import Planar.SRect

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QFast
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {T A : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → A i → A i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {z : ∀ i, Rect (T i) (A i)}
    {L : ∀ i, List (A i)} {s : ∀ i, A i} {j : I → Nat}

def Codes (G : Ctx I) {A : I → Type} (e : ∀ i, A i → Nat) :=
  ∃ m : I → Nat, G.Count m ∧ ∀ i x, e i x ≤ m i

theorem Codes.pull (w : G.Codes e) (h : Access G H f) :
    H.Codes (A:=fun j => A (f j)) (fun j => e (f j)) := by
  obtain ⟨m,c,p⟩ := w
  exact ⟨_,c.pull h,fun _ => p _⟩

theorem Codes.count (w : G.Codes e) (s : ∀ i, A i) :
    G.Count (fun i => e i (s i)) := by
  obtain ⟨m,c,p⟩ := w;exact c.mono (fun _ => p ..)

theorem Codes.unit (G : Ctx I) : G.Codes (A:=fun _ => Unit) (fun _ _ => 0) :=
  ⟨_,Count.const _ 0,fun _ _ => Nat.le_refl _⟩
theorem Codes.map (w : G.Codes e) (x : ∀ i, T i → A i) :
    G.Codes (A:=T) (fun i y => e i (x i y)) := by
  obtain ⟨m,c,p⟩ := w;exact ⟨m,c,fun _ _ => p ..⟩

theorem Codes.lookup (q : G.Codes e)
    (v : G.Vec (A:=A) (fun i x => nat (e i x)) L) (k : G.Idx j)
    (u : G.Idx (fun i => e i (s i))) :
    G.Idx (fun i => e i ((L i)[j i]?.getD (s i))) :=
  ⟨v.lookup k u.1,q.count _⟩

structure SheetBox (G : Ctx I) {T A : I → Type} (g : ∀ i, T i → Nat) (e : ∀ i, A i → Nat)
    (z : ∀ i, Rect (T i) (A i)) : Prop where
  id : G.Idx (fun i => g i (z i).id)
  rows : G.Vec (A:=A) (fun i x => nat (e i x)) (fun i => (z i).row)
  cols : G.Vec (A:=A) (fun i x => nat (e i x)) (fun i => (z i).col)

theorem SheetBox.pull (a : G.SheetBox g e z) (h : Access G H f) :
    H.SheetBox (T:=fun j => T (f j)) (A:=fun j => A (f j))
      (fun j => g (f j)) (fun j => e (f j)) (fun j => z (f j)) :=
  ⟨a.id.pull h,a.rows.pull h,a.cols.pull h⟩
theorem SheetBox.rep (a : G.SheetBox g e z) :
    G.Fast (fun i => Rect.store (g i) (e i) (z i)) :=
  a.id.1.pair (a.rows.rep.pair a.cols.rep)

theorem SheetBox.make (m : G.Fast (fun i => Rect.store (g i) (e i) (z i)))
    (w : G.Codes g) (u : G.Count (fun i => (z i).dim)) :
    G.SheetBox g e z :=
  ⟨⟨m.left,w.count _⟩,⟨m.right.left,u.mono (fun _ => Nat.le_add_right ..)⟩,
     ⟨m.right.right,u.mono (fun _ => Nat.le_add_left ..)⟩⟩

def Entries (G : Ctx I) {T A : I → Type} (g : ∀ i, T i → Nat) (e : ∀ i, A i → Nat)
    (R : ∀ i, List (Rect (T i) (A i))) (d : ∀ i, T i → A i → A i → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄
    ⦃z : ∀ j, Rect (T (f j)) (A (f j))⦄ ⦃x y : ∀ j, A (f j)⦄,
    Access G H f → (∀ j, z j ∈ R (f j)) → (∀ j, x j ∈ (z j).row) →
      (∀ j, y j ∈ (z j).col) → H.Idx (fun j => g (f j) (z j).id) →
      H.Idx (fun j => e (f j) (x j)) → H.Idx (fun j => e (f j) (y j)) →
      H.Idx (fun j => d (f j) (z j).id (x j) (y j))

theorem Entries.pull (a : G.Entries g e R d) (h : Access G H f) :
    H.Entries (T:=fun j => T (f j)) (A:=fun j => A (f j))
      (fun j => g (f j)) (fun j => e (f j)) (fun j => R (f j)) (fun j => d (f j)) :=
  fun ⦃_ _ _ _ _ _⦄ q => a (h.comp q)

theorem SheetBox.grid (a : G.SheetBox g e z) (v : G.Codes e)
    (w : G.Entries g e R d) (m : ∀ i, z i ∈ R i) (s : ∀ i, A i) :
    G.Grid (fun i => ((z i).tile (s i) (d i)).score) := by
  intro J H f j k q r c
  have u := a.pull q
  let p := fun l => j l < (z (f l)).row.length ∧ k l < (z (f l)).col.length
  have ok : H.Test (fun l => decide (p l)) :=
    ((r.lt u.rows.size).and (c.lt u.cols.size)).same
      (by intro l;apply Bool.eq_iff_iff.mpr;simp [p])
  apply Num.sides ok
  · let D := {l // decide (p l) = true}
    let b := (Subtype.val : D → J)
    have h := q.comp (Access.use H b)
    have h₁ (l : D) : j l.val < (z (f l.val)).row.length := (of_decide_eq_true l.property : p _).1
    have h₂ (l : D) : k l.val < (z (f l.val)).col.length := (of_decide_eq_true l.property : p _).2
    have a₁ := a.pull h
    let x := fun l : D => (z (f l.val)).row[j l.val]'(h₁ l)
    let y := fun l : D => (z (f l.val)).col[k l.val]'(h₂ l)
    have y₁ := w (z:=fun l => z (f l.val)) (x:=x) (y:=y) h (fun _ => m _)
      (fun l => List.getElem_mem (h₁ l)) (fun l => List.getElem_mem (h₂ l)) a₁.id
      ⟨a₁.rows.read (r.use b) h₁,(v.pull h).count _⟩
      ⟨a₁.cols.read (c.use b) h₂,(v.pull h).count _⟩
    apply Num.same y₁.int
    intro l; simp [x,y,Tile.score,Rect.tile,h₁ l,h₂ l]
  · apply Num.same (Num.const _ 0)
    intro l
    have z₁ : ¬p l.val := of_decide_eq_false l.property
    unfold p at z₁
    simp only [Tile.score,Rect.tile,ite_eq_right z₁,Int.natCast_zero]

theorem SheetBox.page (a : G.SheetBox g e z) (v : G.Codes e)
    (w : G.Entries g e R d) (m : ∀ i, z i ∈ R i) (c : G.Idx (fun i => e i (s i))) :
    G.Sheet e (fun i => .rect ((z i).tile (s i) (d i))) := by
  refine ⟨Test.const _ false,Opt.none _,a.rows.size,a.cols.size,a.grid v w m s,?_⟩
  intro J H f j u k
  have y := a.pull u
  have h := v.pull u
  have b := h.lookup y.rows k (c.pull u)
  have d₁ := h.lookup y.cols (k.sub y.rows.size) (c.pull u)
  apply Idx.same (Idx.choose (k.lt y.rows.size) b d₁)
  intro l
  simp only [Page.vertex,Rect.tile,decide_eq_true_eq]
  by_cases hj : j l < (z (f l)).row.length <;> simp [hj]

end Planar.SCPU.Ctx
