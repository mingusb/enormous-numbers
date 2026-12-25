def loop (p k : Code) := feed (feed (feed (hold iter) ident) (hold p)) k
def raiseBy (p) := loop p ident
def clock := loop arrowCode (raiseBy (raiseBy arrowCode))
def timer := feed (hold (iter ⬝ zero ⬝ ident)) clock
