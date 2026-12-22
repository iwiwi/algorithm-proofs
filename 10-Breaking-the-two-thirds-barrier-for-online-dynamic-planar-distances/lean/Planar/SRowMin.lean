module
public import Planar.SGrove

@[expose] public section

noncomputable section
namespace Planar.SCPU.Pane
open QFast QMinimum
open scoped Classical
variable (b : Pane) {i j k : Nat}

theorem col_size (r : i < b.book.count) :
    (b.page i).size = b.nr i + b.nc i := by
  obtain ⟨z,_,h⟩ := b.page_rect r
  rw [nr,nc,h];rfl

theorem price_at (r : i < b.book.count) (s : j < b.nr i) (t : k < b.nc i) :
    Sheet.price (b.page i) j k = b.cost (b.point i j) (b.point i (b.nr i+k)) := by
  obtain ⟨z,_,h⟩ := b.page_rect r
  simp only [point,nr,nc,h,Sheet.nr,Sheet.nc,Page.vertex,Rect.tile,Sheet.price] at *
  rw [ite_eq_left s,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,ite_eq_left ⟨s,t⟩]

theorem appears {x y : b.V} (u : b.p.active x) (v : b.p.active y) :
    ∃ i j k, i < b.book.count ∧ j < b.nr i ∧ k < b.nc i ∧
      b.point i j = x ∧ b.point i (b.nr i+k) = y := by
  obtain ⟨z,m,_,l,r⟩ := (b.marked.all () x y).mpr ⟨(b.a.active _).mpr u,(b.a.active _).mpr v⟩
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,s,rfl⟩ := List.mem_iff_getElem.mp l
  obtain ⟨k,t,rfl⟩ := List.mem_iff_getElem.mp r
  have w : b.page i = Page.rect (b.plates[i].tile b.origin (fun _ => b.cost)) :=
    Rect.rect_at (Nat.zero_le _) h
  refine ⟨i,j,k,by rwa [catalog_size],?_⟩
  simp only [point,nr,nc,w,Sheet.nr,Sheet.nc,Page.vertex,Rect.tile]
  simp [s,t,Nat.not_lt.mpr (Nat.le_add_right ..)]

variable (w : b.V → Nat) (p : b.V → Prop) (C : Nat)
theorem certified (r : i < b.book.count) (l : j < b.nc i) :
    Min (Sheet.fee (b.page i) w) (fun k => k < b.nr i ∧ p (b.point i k)) j
      ((b.rowTree w (b.paint p) i).pick j) := by
  have z := Sheet.sound (b.page i) w (fun k => b.paint p (i,k)) (b.actual r)
  apply Min.same (z.1.sound j l) _ (fun _ _ => rfl)
  intro k
  rw [z.2]
  simp [paint,Book.atKey,point,page,nr]
  exact fun _ => @decide_eq_true_iff _ _

theorem as_sample (i k : Nat) :
    b.sample w p C (i,b.nr i+k) =
      match (b.rowTree w (b.paint p) i).pick k with
      | none => C
      | some j => w (b.point i j) + Sheet.price (b.page i) j k := by
  simp only [sample,Sheet.offerAt,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right ..),
    Bool.true_and,rowTree]
  cases (Sheet.plant (b.page i) w (fun j => b.paint p (i,j))).pick k with
  | none => rfl
  | some j => simp only [Option.isSome_some,Option.getD_some,↓reduceIte,Sheet.nat_fee,Int.toNat_natCast];exact Nat.add_comm ..

theorem lower {v : b.V} {d : Nat} (cap : d ≤ C)
    (e : ∀ y, b.p.active y → p y → d ≤ w y + b.cost y v) : d ≤ b.cheapest w p C v := by
  apply Minimum.limit cap
  rintro ⟨i,l⟩ h
  obtain ⟨⟨u,t⟩,rfl⟩ := (Book.mem_index ..).mp h
  change i < b.book.count at u
  change l < (b.page i).size at t
  rw [b.col_size u] at t
  by_cases r : b.nr i ≤ l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
    have z : k < b.nc i := by omega
    have a := b.certified w p u z
    rw [as_sample]
    cases q : (b.rowTree w (b.paint p) i).pick k with
    | none => exact cap
    | some j =>
      rw [q] at a
      unfold QMinimum.Min at a;have m := a.1
      dsimp only
      rw [b.price_at u m.1 z]
      exact e _ (b.real u j) m.2
  · simp only [sample,Sheet.offerAt,show Sheet.nr (b.page i) = b.nr i from rfl,
      decide_eq_false r,Bool.false_and,Bool.false_eq_true,ite_false];exact cap

theorem upper {x y : b.V} (m : b.p.active x) (r : p x) (u : b.p.active y) :
    b.cheapest w p C y ≤ w x + b.cost x y := by
  obtain ⟨i,j,k,a,z,v,rfl,rfl⟩ := b.appears m u
  have h : (i,b.nr i+k) ∈ b.book.index (b.point i (b.nr i+k)) := by
    apply (Book.mem_index ..).mpr
    refine ⟨⟨a,?_⟩,rfl⟩
    change b.nr i+k < (b.page i).size
    rw [b.col_size a];omega
  apply Nat.le_trans (Minimum.below _ C h)
  rw [as_sample]
  obtain ⟨l,f,g⟩ := (b.certified w p a v).get (i:=j) ⟨z,r⟩
  rw [f,←b.price_at a z v]
  have e := (g.2 j ⟨z,r⟩).le
  rw [Sheet.nat_fee,Sheet.nat_fee] at e
  change w ((b.page i).vertex l) + Sheet.price (b.page i) l k ≤ w ((b.page i).vertex j) + Sheet.price (b.page i) j k
  omega

end Planar.SCPU.Pane
