module
public import Planar.STicket

@[expose] public section

namespace Planar.SCPU
open QCircuit Cell
open scoped Classical
namespace Dict
variable {A B : Type}

def transfer (d : Dict A) (f : A → B) (g : B → A)
    (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a) : Dict B where
  key b := d.key (g b)
  inj x y h := by rw [←fg x,←fg y,d.inj _ _ h]
  xs := d.xs.map f
  full b := List.mem_map.mpr ⟨_,d.full _,fg b⟩
  uniq := map_nodup d.uniq (fun x y h => by rw [←gf x,←gf y,h])

theorem transfer_seq (d : Dict A) (f : A → B) (g : B → A) (fg gf) :
    let v := d.transfer f g fg gf
    seq (fun x => nat (v.key x)) v.xs = seq (fun x => nat (d.key x)) d.xs := by
  simp [transfer,seq_map,gf]

theorem distinct_map {l : List A} {f : A → B} (u : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at u
    exact List.nodup_cons.mpr ⟨fun h => u.1 (List.mem_map.mpr ⟨x,h,rfl⟩),ih u.2⟩

noncomputable def restrict (d : Dict A) (p : A → Prop) : Dict {x // p x} :=
  let v := d.menu.kept p
  let e : ∀ x ∈ v, p x := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  ⟨fun x => d.key x.val,fun _ _ h => Subtype.ext (d.inj _ _ h),v.attachWith p e,
    fun x => (List.mem_attachWith _ _).mpr (List.mem_filter.mpr ⟨d.full _,decide_eq_true x.property⟩),
    by
      apply distinct_map (f:=fun x => id x.val)
      rw [List.attachWith_map_val,List.map_id]
      exact d.uniq.filter _⟩

theorem restrict_seq (d : Dict A) (p : A → Prop) :
    seq (fun x => nat ((d.restrict p).key x)) (d.restrict p).xs =
    seq (fun x => nat (d.key x)) (d.menu.kept p) := by
  let e : ∀ x ∈ d.menu.kept p, p x := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have t := List.attachWith_map_val (p:=p) (f:=d.key) e
  rw [←seq_map nat (d.restrict p).key,←seq_map nat d.key]
  exact congrArg (seq nat) t

theorem restrict_size (d : Dict A) (p : A → Prop) :
    (d.restrict p).size ≤ d.size := by
  simp only [size,restrict,List.length_attachWith]
  exact List.length_filter_le ..

def alt (d : Dict A) (t : Dict B) : A ⊕ B → Nat
  | .inl x => 2*d.key x
  | .inr y => 2*t.key y+1

def sum (d : Dict A) (t : Dict B) : Dict (A ⊕ B) where
  key := d.alt t
  inj := by
    rintro (x|y) (v|w) e <;> simp only [alt] at e
    · exact congrArg Sum.inl (d.inj _ _ (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (t.inj _ _ (by omega))
  xs := d.xs.map Sum.inl ++ t.xs.map Sum.inr
  full := by
    rintro (x|x)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,d.full x,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,t.full x,rfl⟩))
  uniq := by
    refine List.nodup_append.mpr ⟨map_nodup d.uniq (fun _ _ => Sum.inl.inj),
      map_nodup t.uniq (fun _ _ => Sum.inr.inj),?_⟩
    intro x h y m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun e => nomatch e

end Dict
namespace Ctx
variable {I : Type} {G : Ctx I} {A B : I → Type}
    {d : ∀ i, Dict (A i)} {t : ∀ i, Dict (B i)} {p : ∀ i, A i → Prop} {x : I → Nat}

theorem Idx.timesTwo (a : G.Idx x) : G.Idx (fun i => 2*x i) := (Idx.const _ _).mul a
theorem Idx.timesTwoPlus (a : G.Idx x) : G.Idx (fun i => 2*x i+1) := a.timesTwo.increment

theorem Enum.transfer (a : G.Enum d) (f : ∀ i, A i → B i) (g : ∀ i, B i → A i) (fg : ∀ i b, f i (g i b) = b) (gf : ∀ i a, g i (f i a) = a) :
    G.Enum (fun i => (d i).transfer (f i) (g i) (fg i) (gf i)) := by
  refine ⟨⟨a.codes.map g,a.ro.list.same (fun i => (Dict.transfer_seq ..).symm)⟩,
    a.few.le ?_⟩
  simp [Dict.size,Dict.transfer]

theorem Enum.restrict (a : G.Enum d) (k : G.Inspect d p) :
    G.Enum (fun i => (d i).restrict (p i)) :=
  ⟨⟨a.codes.map (fun _ => Subtype.val),
    (a.menu.keep p (k.each a)).same (fun _ => (Dict.restrict_seq ..).symm)⟩,
    a.few.le (fun _ => Dict.restrict_size ..)⟩

theorem Enum.sum (a : G.Enum d) (v : G.Enum t) :
    G.Enum (fun i => (d i).sum (t i)) := by
  let k i := ((d i).sum (t i)).key
  have h : G.Codes k := by
    obtain ⟨x,m,g⟩ := a.codes
    obtain ⟨y,n,l⟩ := v.codes
    refine ⟨_,((Count.const G 2).mul (m.add n)).add (Count.const G 1),?_⟩
    intro i z
    cases z with
    | inl u => have := g i u; change 2*(d i).key u ≤ _;dsimp only at this;omega
    | inr r => have := l i r; change 2*(t i).key r+1 ≤ _;dsimp only at this;omega
  have r : G.Roster k (fun i => (d i).xs.map Sum.inl) :=
    ⟨h,(a.ro.map k (fun _ => Sum.inl) a.idx.timesTwo).quick a.few⟩
  have s : G.Roster k (fun i => (t i).xs.map Sum.inr) :=
    ⟨h,(v.ro.map k (fun _ => Sum.inr) v.idx.timesTwoPlus).quick v.few⟩
  exact ⟨⟨h,(r.join s).quick (a.few.le (by simp [Dict.size]))⟩,
    (a.few.add v.few).le (by simp [Dict.sum,Dict.size])⟩

end Ctx
end Planar.SCPU
