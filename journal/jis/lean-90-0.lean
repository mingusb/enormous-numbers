def values : List Nat → List Int
  | [] => [0]
  | w::l =>
    let s := values l
    (s.map (fun x : Int => x-w)) ++ s ++ (s.map (fun x : Int => x+w))
def measures (n : Nat) (l : List Nat) :=
  ∀ x : Int, -(n:Int) ≤ x → x ≤ n → x ∈ values l
def radius : Nat → Nat
  | 0 => 0
  | k+1 => 3*radius k + 1
def weights : Nat → List Nat
  | 0 => []
  | k+1 => (2*radius k + 1)::weights k
