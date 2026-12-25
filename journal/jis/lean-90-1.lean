def meaning (H : Operator) : Cmd → Operator
  | .ask => id
  | .inc => H
  | .call p => fun g => alongTree g (plan g p)
  | .seq p q => fun g => meaning H q (meaning H p g)
  | .loop p => fun g => cap (fun k => repeatOp (meaning H p) k g)
  | _ => id
def book (H : Operator) : Operator := fun g => cap (menu H g)

def run := Levels.control90 price Deletion.run
