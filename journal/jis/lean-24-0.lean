def dot (u v : Column) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def act (m : Matrix) (v : Column) := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)
def applyAll (ms : List Matrix) (v : Column) := ms.foldr act v
