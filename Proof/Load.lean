import Proof.Book

/-!
# Reading a book from a text

The search writes two numbers for each position: which move to play (its place in `Position.tries`) and how many more moves it takes.
The positions themselves aren't written down. They turn up again in the same order when you begin with the given ones and
go on like this: take the next position, play the book's move, and put every answer that hasn't come up yet at the end of the queue.
Mirror images count as the same position.

Nothing has to be proven about this file: every line of the book it returns is checked.
-/

/-- The numbers in a text. A number is one sign: `#` is 0, `$` is 1, and so on up to `}`, which is 90.
    A `~` in front of it adds 91. The largest number is 255. -/
def numbers (text : String) : ByteArray := Id.run do
  let mut all := ByteArray.emptyWithCapacity text.utf8ByteSize
  let mut more : UInt8 := 0
  for sign in text.toUTF8 do
    if sign = 126 then more := more + 91
    else
      all := all.push (more + (sign - 35))
      more := 0
  return all

/-- What can be on the board after the move `play` and an answer to it. -/
private def answers (r : Room) (side : Side) (c : Nat) (play : UInt8) : List Nat :=
  let p := decode r side c
  match p.tries[play.toNat]? with
  | none => []
  | some m => match p.result m with
    | none => []
    | some q => q.moves.map (name r)

def Book.load (side : Side) (room : Room) (starts : Array Nat) (text : String) : Book := Id.run do
  let given := numbers text
  let n := given.size / 2
  let mut plays := ByteArray.emptyWithCapacity n
  let mut left := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    plays := plays.push (given.get! (2 * i))
    left := left.push (given.get! (2 * i + 1))
  let mut codes : Array Nat := Array.emptyWithCapacity n
  let mut index : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity n
  for c in starts do
    unless index.contains c do
      index := index.insert c codes.size
      codes := codes.push c
  -- The answers are worked out by eight tasks at a time, and numbered in order.
  let mut done := 0
  while done < min codes.size n do
    let size := min 40000 (min codes.size n - done)
    let part := codes.extract done (done + size)
    let first := done
    let share := size / 8 + 1
    let tasks := (List.range 8).map fun k => Task.spawn fun _ =>
      (Array.range (min share (size - k * share))).map fun i =>
        answers room side (part.getD (k * share + i) 0) (given.get! (2 * (first + k * share + i)))
    for t in tasks do
      for l in t.get do
        for c in l do
          unless index.contains c do
            index := index.insert c codes.size
            codes := codes.push c
    done := done + size
  return { side, room, codes, plays, left, index }
