inductive Request where
  | stop
  | ask (go : Nat → Request)
def value : Request → Rate
  | stop => fun x => x+1
  | ask go => fun x =>
    let y := value (go 0) x
    value (go y) (x+y)
