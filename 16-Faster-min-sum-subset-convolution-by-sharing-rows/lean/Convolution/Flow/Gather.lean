module

public import Convolution.Flow.Feeds

@[expose] public section
set_option autoImplicit false

/-! Charging insertion by the stream length and live storage by the
cover size. The key cover is solely a counting argument. -/

namespace MSSC
variable {A B C D I : Type} [Model A] [Model B] [Model C] [Model D]

theorem Key.represent {k : A → Nat} (hk : Key k) (x : A) : ∃ d, fits x d := by
  induction hk with
  | bool => exact ⟨_,fits_bool.mpr rfl⟩
  | nat => exact ⟨_,fits_nat.mpr rfl⟩
  | int => exact ⟨_,fits_int.mpr rfl⟩
  | prod _ _ f g =>
    obtain ⟨u,hu⟩ := f x.1
    obtain ⟨v,hv⟩ := g x.2
    exact ⟨_,fits_pair hu hv⟩
  | list _ f =>
    induction x with
    | nil => exact ⟨_,fits_nil⟩
    | cons a l h =>
      obtain ⟨u,hu⟩ := f a
      obtain ⟨v,hv⟩ := h
      exact ⟨_,fits_cons hu hv⟩

theorem Linked.item {xs : List B} {l : List Datum} (h : Linked xs l) {d} (hd : d ∈ l) :
    ∃ y ∈ xs, fits y d := by
  induction h with
  | nil => cases hd
  | cons h _ ih =>
    rcases List.mem_cons.mp hd with rfl|e
    · exact ⟨_,by simp,h⟩
    · obtain ⟨y,hy,g⟩ := ih e
      exact ⟨_,List.mem_cons_of_mem _ hy,g⟩

theorem Linked.key_cover [Sized B] {xs : List (B × C)} {l : List Datum}
    (h : Linked xs l) (ks : List B) (hc : ∀ z ∈ xs, z.1 ∈ ks) : Slots true l ks.length := by
  let rep : B → Datum := fun z => Classical.choose (Sized.law.represent z)
  refine ⟨ks.map rep,by simp,?_⟩
  intro z hz
  obtain ⟨y,hy,u,v,rfl,hu,_⟩ := h.item hz
  exact List.mem_map.mpr ⟨_,hc y hy,(Sized.law.faithful
    (Classical.choose_spec (Sized.law.represent y.1)) hu).mp rfl⟩

namespace Feeds
variable {n v b r s t : I → Nat} {x : I → A} {y : I → B} {l : I → List C}

theorem joint (ht : Within n t (fun i => (v i+1)*b i)) (hs : Within n s b) :
    ∃ e : Nat, ∀ i, t i ≤ (v i+1) * ((n i+2)^e * (b i+1)) ∧
      s i ≤ (n i+2)^e * (b i+1) := by
  obtain ⟨d,h⟩ := ht
  obtain ⟨f,g⟩ := hs
  refine ⟨d+f,fun i => ⟨Nat.le_trans (h i) ?_, Nat.le_trans (g i) ?_⟩⟩
  · rw [Nat.mul_left_comm (v i+1),Nat.mul_add (v i+1),Nat.mul_one]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
      (by dsimp only; omega)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

def gather [Sized C] {add : Bool} (h : Feeds n x l t s) (hs : ShortRows n l) (ht : Small n t)
    (supply : Within n t (fun i => (v i+1)*b i)) (scratch : Within n s b) (ret : Within n r b)
    (ok : ∀ i u, Linked (l i) u → Slots add u (r i) ∧ fits (y i) (Datum.build add u)) :
    Act n v x y b := by
  refine ⟨.gather add h.producer,?_⟩
  obtain ⟨e,f,hp⟩ := h.realized
  obtain ⟨d,hd⟩ := hs
  let w i := (n i+2)^d + bits (l i).length + 1
  have hw : Poly n w := ((((Poly.base n).add (.const 2)).pow d).add
    (Small.ofWithin h.count ht).bits_nat).add (.const 1)
  have hw' := (hw.add (.const 1)).pow 2
  have ha : Within n (fun i => (n i+2)^e*(t i+1)) t := ⟨e,fun _ => Nat.le_refl _⟩
  have hb : Within n (fun i => (n i+2)^f*(s i+1)) s := ⟨f,fun _ => Nat.le_refl _⟩
  have hc := (ha.plus ((h.count.add ((Poly.const 1).within _)).factor hw')).trans supply
  have hg := (hb.trans scratch).plus ((ret.add ((Poly.const 1).within _)).factor hw')
  obtain ⟨k,hk⟩ := joint hc hg
  refine ⟨k,fun i a h₀ => ?_⟩
  obtain ⟨u,hu,he⟩ := hp i a h₀
  obtain ⟨h₁,h₂⟩ := ok i u hu
  have hwidth : ∀ z ∈ u, z.width + bits u.length + 1 ≤ w i := by
    intro z hz
    obtain ⟨y,hy,hz⟩ := hu.item hz
    rw [← Sized.law.width hz,← hu.length]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hd ⟨i,y,hy⟩) _) _
  refine ⟨_,h₂,.gather he h₁ hwidth (fun _ e => Flow.retained h₁ hwidth e a) ?_ (hk i).2⟩
  · rw [← hu.length]
    exact (hk i).1

def group [Sized C] [DecidableEq C] [Sized D] {xs : I → List (C × D)}
    (h : Feeds n x xs t b) (hs : ShortRows n xs) (ht : Small n t)
    (supply : Within n t (fun i => (v i+1)*b i)) (ret : Within n (fun i => (xs i).length) b) :
    Act n v x (fun i => MSSC.group (xs i)) b :=
  h.gather (add := false) hs ht supply (.refl _ _) ret
    (fun _ _ g => ⟨Nat.le_of_eq g.length.symm,Sized.law.group g⟩)

def scatter [Sized C] [DecidableEq C] {xs : I → List (C × Int)} (h : Feeds n x xs t b)
    (hs : ShortRows n xs) (ht : Small n t) (supply : Within n t (fun i => (v i+1)*b i))
    (ks : I → List C) (ret : Within n (fun i => (ks i).length) b)
    (hc : ∀ i z, z ∈ xs i → z.1 ∈ ks i) :
    Act n v x (fun i => MSSC.scatter (xs i)) b :=
  h.gather (add := true) hs ht supply (.refl _ _) ret
    (fun i _ g => ⟨g.key_cover (ks i) (hc i),Sized.law.scatter g⟩)

end Feeds
end MSSC
