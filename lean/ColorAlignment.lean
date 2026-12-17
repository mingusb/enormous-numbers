import ColorPivot

namespace TreeColors
noncomputable section
namespace MatchBox
open Sign Rewrite

/-- Partial equality after some tiles. u remains to be read on this
line, v has already been printed for the next line. -/
def Bal (u v : Text) (xs : List Pair) :=
  tick :: (right u ++ bar :: tick :: (right v ++ top xs)) = bot xs

theorem peel {u v w y xs} (e : Bal u v (tile w y::xs)) :
    ∃ r, u = w++r ∧ Bal r (v++y) xs := by
  change tick :: (right u ++ bar :: tick :: (right v ++ (right y ++ top xs))) =
    left w ++ bot xs at e
  induction w generalizing u with
  | nil =>
    refine ⟨u,rfl,?_⟩
    simpa [Bal,right,List.flatMap_append,List.append_assoc,left] using e
  | cons a w ih =>
    cases u with
    | nil => cases e
    | cons b u =>
      change tick :: ink b :: tick :: (right u ++ bar :: tick ::
        (right v ++ (right y ++ top xs))) = tick :: ink a :: (left w ++ bot xs) at e
      obtain ⟨i,t⟩ := List.cons.inj (List.cons.inj e).2
      obtain ⟨r,d,z⟩ := ih t
      exact ⟨r,by rw [Sign.ink.inj i,d]; rfl,z⟩

theorem breakLine {u v xs} (e : Bal u v (border::xs)) :
    u = [] ∧ Bal v [] xs := by
  cases u with
  | nil =>
    have h : tick :: (right v ++ bar::tick::top xs) = bot xs :=
      (List.cons.inj (List.cons.inj e).2).2
    exact ⟨rfl,h⟩
  | cons a u => cases e

theorem lastLine {u v xs} (e : Bal u v (ending::xs)) :
    u = [none] ∧ v = [] := by
  cases u with
  | nil => cases e
  | cons a u =>
    cases a with
    | some => cases e
    | none =>
      cases u with
      | cons => cases e
      | nil =>
        cases v with
        | nil => exact ⟨rfl,rfl⟩
        | cons => cases e

theorem tailLegal {D q x} (p : Legal D (q::x)) :
    q ∈ D ∧ Legal D x := List.forall_mem_cons.mp p

theorem kind {q n G} (m : q ∈ code n G) :
    q = startAt G.1 ∨ q = ending ∨ q = border ∨
    (∃ a, q = copy a) ∨ ∃ p ∈ G.2, q = turn p := by
  simp only [code,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at m
  rcases m with (rfl|rfl|rfl)|⟨a,_,rfl⟩|⟨p,l,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl ⟨a,rfl⟩)))
  exact .inr (.inr (.inr (.inr ⟨p,l,rfl⟩)))

def Advances (D : List Duet.Tile) (q : Pair) :=
  ∃ w y, q = tile w y ∧ y ≠ [] ∧ ∃ k ≤ 1, Path (Replace D) k w y

theorem choices {q n G} (m : q ∈ code n G) :
    q = startAt G.1 ∨ q = ending ∨ q = border ∨ Advances G.2 q := by
  rcases kind m with z|z|z|⟨a,rfl⟩|⟨p,l,rfl⟩
  · exact .inl z
  · exact .inr (.inl z)
  · exact .inr (.inr (.inl z))
  · exact .inr (.inr (.inr ⟨_,_,rfl,by simp,0,by decide,.stay⟩))
  have e : Replace G.2 (read p) (write p) := by
    simpa using Replace.step l [] []
  exact .inr (.inr (.inr ⟨_,_,rfl,by simp [write,state],1,Nat.le_refl _,.via e .stay⟩))

theorem line {n G xs} (p : Legal (code n G) xs) {u v} (e : Bal u v xs) :
    (u = [none] ∧ v = []) ∨
    ∃ y t k, k + t.length < xs.length ∧ Path (Replace G.2) k u y ∧
      Legal (code n G) t ∧ Bal (v++y) [] t := by
  induction xs generalizing u v with
  | nil => cases e
  | cons q xs ih =>
    obtain ⟨m,b⟩ := tailLegal p
    rcases choices m with rfl|rfl|rfl|⟨w,y,rfl,a,k,l,j⟩
    · cases e
    · exact .inl (lastLine e)
    · obtain ⟨rfl,c⟩ := breakLine e
      exact .inr ⟨[],xs,0,by simp,.stay,b,by rw [List.append_nil]; exact c⟩
    obtain ⟨r,rfl,z⟩ := peel e
    rcases ih b z with ⟨_,t⟩|⟨w',t,h,hh,path,g,r⟩
    · exact False.elim (a (List.append_eq_nil_iff.mp t).2)
    refine .inr ⟨y++w',t,k+h,by simp only [List.length_cons]; omega,merge j path,g,?_⟩
    rwa [← List.append_assoc]

theorem allLines {n G xs} (p : Legal (code n G) xs) {u} (e : Bal u [] xs) :
    ∃ k ≤ xs.length, Path (Replace G.2) k u [none] := by
  generalize r : xs.length = m
  induction m using Nat.strongRecOn generalizing xs u with
  | ind m ih =>
    rcases line p e with ⟨rfl,_⟩|⟨y,t,k,l,a,b,c⟩
    · exact ⟨0,Nat.zero_le _,.stay⟩
    obtain ⟨j,h,d⟩ := ih t.length (by omega) b c rfl
    exact ⟨k+j,by omega,chain a d⟩

theorem rightHead {s v} (h : v ≠ []) (t b : Strip) :
    right v ++ t ≠ left s ++ b ∨ s = [] := by
  cases v with
  | nil => exact False.elim (h rfl)
  | cons a v =>
    cases s with
    | nil => exact .inr rfl
    | cons => exact .inl (fun p => by cases p)

theorem sound {n G k} (p : Match (code n G) k) :
    ∃ i < k, Duet.Clears G i := by
  obtain ⟨xs,l,rfl,h,e⟩ := p
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons q xs =>
    obtain ⟨m,b⟩ := tailLegal l
    rcases kind m with rfl|rfl|rfl|⟨a,rfl⟩|⟨p,_,rfl⟩
    · change start :: tick :: ((right (state G.1) ++ [bar,tick]) ++ top xs) =
        start :: bot xs at e
      have a : Bal (state G.1) [] xs := by
        simpa [Bal,right,List.append_assoc] using (List.cons.inj e).2
      obtain ⟨k,c,z⟩ := allLines b a
      exact ⟨k,Nat.lt_succ_of_le c,simulate (s:=G.1) (t:=([],[])) z⟩
    · cases e
    · cases e
    · cases e
    have ne : write p ≠ [] := by simp [write,state]
    have ni : read p ≠ [] := by simp [read,state]
    exact False.elim ((rightHead (s:=read p) ne (top xs) (bot xs)).elim (fun f => f e) ni)

end MatchBox

end
end TreeColors
