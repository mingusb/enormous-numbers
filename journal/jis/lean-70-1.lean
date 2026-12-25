def level : Nat → Request → Request
  | 0 => fun s => ask (fun _ => s)
  | j+1 => fun s => ask (fun a => repeatOp (level j) a s)
def schedule (s : Request) := ask (fun y => repeatOp (level y) y s)
def cost (n : Nat) := value (repeatOp schedule n stop) n
def seventiethEntry := Quotes.cost sixtyNinthEntry
