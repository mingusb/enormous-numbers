import TicketsLine

namespace Tickets
open Classical
noncomputable section

open Bindery (Spin Site Energy)
universe u

def enters (r : Display) := r ∈ doubles (doubles cards)

def models {A : Type u} (l : List (A → Spin)) :=
  ∃ π : Valuation → A, (∀ a, ∃ t, π t = a) ∧
    ∀ f ∈ l, enters (fun t => write (f (π t)))

theorem panelLamp {r v : Display} (h : enters r) (k : enters v) (i j) :
    lit (starts r v i j) 0 := by
  exact List.mem_flatMap.mpr ⟨r,h,List.mem_flatMap.mpr ⟨i,axis i,
    List.mem_flatMap.mpr ⟨j,axis j,List.mem_map.mpr ⟨v,k,rfl⟩⟩⟩⟩

variable {A : Type u} {l : List (A → Spin)} {f g : A → Spin} {s t : Cell}

def agreesAt (f g : A → Spin) (i j : Axis) (s : Cell) :=
  ∃ a, read (s i) = f a ∧ read (s j) = g a

theorem models.together (d : models l) (a : f ∈ l) (b : g ∈ l) (i j : Axis) :
    lit (agreesAt f g i j) 0 := by
  obtain ⟨π,p,e⟩ := d
  apply (panelLamp (e _ a) (e _ b) i j).congr
  intro s
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨π x,by rw [h,readWrite],by rw [k,readWrite]⟩
  rintro ⟨x,h,k⟩
  obtain ⟨t,rfl⟩ := p x
  exact ⟨t,by dsimp; rw [← h,writeRead],by dsimp; rw [← k,writeRead]⟩

theorem models.imitate (d : models l) (a : f ∈ l) (b : g ∈ l) (i j)
    (h : alike 0 s t) (x : A) :
    ∃ y, (read (s i) = f x → read (t i) = f y) ∧ (read (s j) = g x → read (t j) = g y) := by
  by_cases l : read (s i) = f x
  · by_cases r : read (s j) = g x
    · obtain ⟨y,u,v⟩ := (h _ (d.together a b i j)).mp ⟨x,l,r⟩
      exact ⟨_,fun _ => u,fun _ => v⟩
    obtain ⟨y,u,_⟩ := (h _ (d.together a a i i)).mp ⟨x,l,l⟩
    exact ⟨y,fun _ => u,fun e => absurd e r⟩
  by_cases r : read (s j) = g x
  · obtain ⟨y,u,_⟩ := (h _ (d.together b b j j)).mp ⟨x,r,r⟩
    exact ⟨y,fun e => absurd e l,fun _ => u⟩
  exact ⟨x,fun e => absurd e l,fun e => absurd e r⟩

theorem lessMiss {x y z w} (p : x = y → z = w) :
    Bindery.miss z w ≤ Bindery.miss x y := by
  unfold Bindery.miss
  split <;> split <;> first | omega | contradiction | solve_by_elim

theorem models.less (d : models l) (o : A) (a : f ∈ l) (b : g ∈ l)
    (i j : Site) (p : Site → Axis) (h : alike 0 s t) :
    Bindery.test f g i j (project p t) ≤ Bindery.test f g i j (project p s) := by
  let C := fun (s : Cell) x => Bindery.miss (read (s (p i))) (f x) + Bindery.miss (read (s (p j))) (g x)
  obtain ⟨x,r⟩ := (Bindery.attains (C s) o).1
  obtain ⟨y,l,k⟩ := d.imitate a b (p i) (p j) h x
  change Bindery.low (C t) ≤ Bindery.low (C s)
  rw [← r]
  exact Nat.le_trans ((Bindery.attains (C t) o).2 y) (Nat.add_le_add (lessMiss l) (lessMiss k))

end
end Tickets
