import Solver.Solved
import Proof.Load

/-!
# Lists that end where the solver takes over

The solver knows a win only if White's plan is simple. For the few placements where he needs more than that, there is a list as in `Proof/Book.lean`:
positions with White to move, a move for each, and every answer is in the list again. But here a line may also end in a position
that the solver knows, and the 50-move rule is part of the game.

A line says how many more rounds it takes at most until a pawn moves or a man is taken. That number gets smaller with every round.
When a pawn moves or a man is taken, it may start again, because that can't go on forever: `weight` gets smaller.

The solver takes over at any time, not only when the clock is at zero. So he only gets 24 rounds here, and the list 23:
together that stays below the 50 moves.
-/

namespace Solve

open Men

variable {memo : Memo} {m : Men}

/-! ## The solver with 24 rounds -/

/-- What the memo says is true even if the clock has already run for 50 half-moves. -/
structure Memo.Good (memo : Memo) : Prop where
  w : ∀ {m K k X c}, c ≤ 50 → mem (rd (memo.w m) (idx K k)) X = true → WinW m K k X c
  b : ∀ {m K k X c}, c ≤ 50 → mem (rd (memo.b m) (idx K k)) X = true → WinB m K k X c

theorem Memo.Good.true (G : memo.Good) : memo.True := ⟨G.w (by omega), G.b (by omega)⟩

/-- Only what the memo says about these structures. -/
def Memo.only (memo : Memo) (l : List Men) : Memo := l.foldl (fun M n => match memo[n]? with | some r => M.insert n r | none => M) {}

theorem only_true (T : memo.True) (l : List Men) : (memo.only l).True := by
  refine foldl_inv (P := Memo.True) _ _ (fun M n _ hM => ?_) empty_true
  split
  · rename_i r hr
    refine insert_true hM (fun K k X h => T.w (m := n) ?_) (fun K k X h => T.b (m := n) ?_)
    · simp only [Memo.w, hr]; exact h
    · simp only [Memo.b, hr]; exact h
  · exact hM

/-- As `solveOne`, with fewer rounds. And what it finds only depends on the plan and the structure, not on what else is in the memo. -/
def solveSoon (memo : Memo) (P : Plan) (m : Men) : Stored :=
  if m.W &&& m.B == 0 && m.W &&& m.S == 0 && m.B &&& m.S == 0 then
    let S := setting (memo.only (P.next m)) P.posts m
    let r := rounds S 24 (Vector.replicate 64 all) ⟨S.outW, noWords, noRows⟩ ⟨noWords, noWords, noRows⟩
    { w := keep r.1, b := keep r.2 }
  else { w := .empty, b := .empty }

theorem rounds_soon (T : memo.True) (ap : m.Apart) {posts : List Square} {c : Nat} (hc : c ≤ 50) : ∀ (f n : Nat) (todo : Rows) (w b : Known), n + f ≤ 24 → KnownW m n w → KnownB m n b →
    Each (fun K k X => WinW m K k X c) (rounds (setting memo posts m) f todo w b).1 ∧ Each (fun K k X => WinB m K k X c) (rounds (setting memo posts m) f todo w b).2 := by
  intro f
  induction f with
  | zero => intro n todo w b hn hw hb; rw [rounds_zero]; exact ⟨(hw c (by omega)).1, (hb c (by omega)).1⟩
  | succ f ih =>
    intro n todo w b hn hw hb
    obtain ⟨b1, w1, e1, e2, h⟩ := rounds_succ (setting memo posts m) f todo w b
    have hb1 : KnownB m n b1 := by rw [e1]; exact half_B T ap hw hb
    have hw1 : KnownW m (n + 1) w1 := by rw [e2]; exact half_W hw hb1
    rcases h with h | h | h <;> rw [h]
    · exact ⟨(hw c (by omega)).1, (hb1 c (by omega)).1⟩
    · exact ⟨(hw1 c (by omega)).1, (hb1 c (by omega)).1⟩
    · exact ih (n + 1) _ _ _ (by omega) hw1 fun c hc => hb1 c (by omega)

attribute [local irreducible] rounds keep

theorem solveSoon_good (T : memo.True) (P : Plan) (m : Men) {c : Nat} (hc : c ≤ 50) :
    (∀ K k X, mem (rd (solveSoon memo P m).w (idx K k)) X = true → WinW m K k X c) ∧ (∀ K k X, mem (rd (solveSoon memo P m).b (idx K k)) X = true → WinB m K k X c) := by
  have T := only_true T (P.next m)
  unfold solveSoon
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ap := apart_of h.1.1 h.1.2 h.2
    have r := rounds_soon (posts := P.posts) T ap hc 24 0 (Vector.replicate 64 all) ⟨(setting (memo.only (P.next m)) P.posts m).outW, noWords, noRows⟩ ⟨noWords, noWords, noRows⟩ (by omega)
      (fun c hc => ⟨fun K k X hX => outW_win T ap (by omega) hX, each_none⟩) (fun c hc => ⟨each_none, each_none⟩)
    exact ⟨fun K k X hX => r.1 K k X (rd_keep hX), fun K k X hX => r.2 K k X (rd_keep hX)⟩
  · exact ⟨fun K k X hX => (by rw [rd_empty] at hX; cases hX), fun K k X hX => (by rw [rd_empty] at hX; cases hX)⟩

theorem empty_good : Memo.Good {} := by
  constructor <;> intro m K k X c _ h
  · simp only [Memo.w, Std.HashMap.getElem?_empty] at h; rw [rd_empty] at h; cases h
  · simp only [Memo.b, Std.HashMap.getElem?_empty] at h; rw [rd_empty] at h; cases h

theorem insert_good (G : memo.Good) {r : Stored} (hr : ∀ c, c ≤ 50 → (∀ K k X, mem (rd r.w (idx K k)) X = true → WinW m K k X c) ∧ (∀ K k X, mem (rd r.b (idx K k)) X = true → WinB m K k X c)) :
    Memo.Good (memo.insert m r) := by
  constructor <;> intro m' K k X c hc h
  · simp only [Memo.w, Std.HashMap.getElem?_insert, beq_iff_eq] at h
    by_cases e : m = m'
    · subst e; simp only [ite_true] at h; exact (hr c hc).1 K k X h
    · simp only [e, ite_false] at h; exact G.w hc h
  · simp only [Memo.b, Std.HashMap.getElem?_insert, beq_iff_eq] at h
    by_cases e : m = m'
    · subst e; simp only [ite_true] at h; exact (hr c hc).2 K k X h
    · simp only [e, ite_false] at h; exact G.b hc h

theorem erase_good (G : memo.Good) : Memo.Good (memo.erase m) := by
  constructor <;> intro m' K k X c hc h
  · simp only [Memo.w, Std.HashMap.getElem?_erase, beq_iff_eq] at h
    by_cases e : m = m'
    · simp only [e, ite_true] at h; rw [rd_empty] at h; cases h
    · simp only [e, ite_false] at h; exact G.w hc h
  · simp only [Memo.b, Std.HashMap.getElem?_erase, beq_iff_eq] at h
    by_cases e : m = m'
    · simp only [e, ite_true] at h; rw [rd_empty] at h; cases h
    · simp only [e, ite_false] at h; exact G.b hc h

/-- One layer of structures, shared out among `tasks` tasks. -/
def soonLayer (tasks : Nat) (P : Plan) (memo : Memo) (l : List Men) : Memo :=
  ((parts tasks l).map fun p => Task.spawn fun _ => p.map fun m => (m, solveSoon memo P m)).foldl (fun memo t => t.get.foldl (fun memo (m, r) => memo.insert m r) memo) memo

/-- One layer after the other, and in the end only the structures that were asked for. -/
def solveAll (tasks : Nat) (P : Plan) (start : List Men) : Memo :=
  let memo := (P.layers start).foldl (fun memo l => soonLayer tasks P memo l.2) {}
  let asked := Std.HashSet.ofList start
  memo.toList.foldl (fun memo x => if asked.contains x.1 then memo else memo.erase x.1) memo

theorem solveAll_good (tasks : Nat) (P : Plan) (start : List Men) : (solveAll tasks P start).Good := by
  unfold solveAll
  refine foldl_inv (P := Memo.Good) _ _ (fun M x _ hM => ?_) (foldl_inv (P := Memo.Good) _ _ (fun M l _ hM => ?_) empty_good)
  · split
    · exact hM
    · exact erase_good hM
  · unfold soonLayer
    refine foldl_inv (P := Memo.Good) _ _ (fun N t ht hN => ?_) hM
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht
    refine foldl_inv (P := Memo.Good) _ _ (fun N r hr hN => ?_) hN
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hr
    exact insert_good hN fun c hc => solveSoon_good hM.true P m hc

/-! ## What the solver knows about a position -/

/-- The men of a position, sorted. This only says where to look: the board is compared afterwards. -/
def look (b : Board) : Men × Square × Square × Square := Id.run do
  let mut W : UInt64 := 0; let mut B : UInt64 := 0; let mut K : Square := 0; let mut k : Square := 0
  let mut knight : Option Square := none; let mut queen : Option Square := none
  for s in Square.all do
    match b[s] with
    | none => pure ()
    | some ⟨.white, .king⟩ => K := s
    | some ⟨.black, .king⟩ => k := s
    | some ⟨.white, .pawn⟩ => W := W ||| single s
    | some ⟨.black, .pawn⟩ => B := B ||| single s
    | some ⟨.white, .knight⟩ => knight := some s
    | some ⟨.white, .queen⟩ => queen := some s
    | some _ => pure ()
  return match queen, knight with
    | some q, some n => ({ W, B, S := single n, queen := true }, K, k, q)
    | some q, none => ({ W, B, queen := true }, K, k, q)
    | none, some n => ({ W, B }, K, k, n)
    | none, none => ({ W, B }, K, k, K)

/-- White is to move, and the memo says that he wins. (If he could take in passing, he doesn't have to.) -/
def Memo.knowsW (memo : Memo) (p : Position) : Bool :=
  let (m, K, k, X) := look p.board
  mem (rd (memo.w m) (idx K k)) X && decide (p.turn = .white) && decide (p.board = m.board K k X)

/-- Black is to move, and the memo says that White wins. -/
def Memo.knowsB (memo : Memo) (p : Position) : Bool :=
  let (m, K, k, X) := look p.board
  mem (rd (memo.b m) (idx K k)) X && decide (p.turn = .black) && decide (p.jumped = none) && decide (p.board = m.board K k X)

theorem knowsW_true (G : memo.Good) {p : Position} {c : Nat} (hc : c ≤ 50) (h : memo.knowsW p = true) : Wins .white (⟨p, c⟩ : Clocked) := by
  obtain ⟨b, t, j⟩ := p
  unfold Memo.knowsW at h
  generalize look _ = l at h
  obtain ⟨m, K, k, X⟩ := l
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h, rfl⟩, rfl⟩ := h
  exact wins_jumped (G.w hc h).2

theorem knowsB_true (G : memo.Good) {p : Position} {c : Nat} (hc : c ≤ 50) (h : memo.knowsB p = true) : Wins .white (⟨p, c⟩ : Clocked) := by
  obtain ⟨b, t, j⟩ := p
  unfold Memo.knowsB at h
  generalize look _ = l at h
  obtain ⟨m, K, k, X⟩ := l
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h, rfl⟩, rfl⟩, rfl⟩ := h
  exact (G.b hc h).2.2

/-! ## The list -/

/-- White is to move in every position of the list. -/
structure Tree where
  room : Room
  codes : Array Nat
  /-- The move to play in each line: its place in the list `Position.tries`. -/
  plays : ByteArray
  /-- How many more rounds at most until a pawn moves or a man is taken. -/
  left : ByteArray
  /-- In which line a position is. -/
  index : Std.HashMap Nat Nat

/-- Every step of a pawn and every capture makes it smaller. (Nobody has to believe that: `Tree.line` looks.) -/
def weight (p : Position) : Nat := Square.all.foldl (fun n s => n + match p.board[s] with
  | none | some ⟨_, .king⟩ => 0
  | some ⟨.white, .pawn⟩ => 9 - s.rank
  | some ⟨.black, .pawn⟩ => 2 + s.rank
  | some _ => 1) 0

namespace Tree

def size (t : Tree) : Nat := t.codes.size
def position (t : Tree) (i : Nat) : Position := decode t.room .white (t.codes.getD i 0)
def play (t : Tree) (i : Nat) : Nat := (t.plays.get! i).toNat
def rest (t : Tree) (i : Nat) : Nat := (t.left.get! i).toNat
def find (t : Tree) (p : Position) : Nat := t.index.getD (encode t.room p) 0
/-- Does the position have a line? -/
def has (t : Tree) (p : Position) : Bool := decide (t.find p < t.size) && decide (t.position (t.find p) = p)
/-- What gets smaller from line to line. -/
def number (t : Tree) (i : Nat) : Nat := 64 * weight (t.position i) + t.rest i

/-- Black's answers, and whether they start the clock again. -/
def answers (q : Position) : List (Bool × Position) := q.tries.filterMap fun a => (q.result a).map fun r => (q.fresh a, r)

/-- Line `i` is fine: the move is legal, and either the solver knows that White wins then, or it is checkmate, or every answer leads on. -/
def line (memo : Memo) (t : Tree) (i : Nat) : Bool :=
  let p := t.position i
  decide (t.rest i ≤ 23) && match p.tries[t.play i]? with
  | none => false
  | some m => match p.result m with
    | none => false
    | some q =>
      let f := p.fresh m
      memo.knowsB q ||
      (let l := answers q
       if l.isEmpty then q.board.inCheck q.turn else
         let n := t.number i
         l.all fun (g, r) => memo.knowsW r || (t.has r && decide (t.number (t.find r) < n) && ((f || g) || decide (t.rest (t.find r) < t.rest i))))

theorem has_spec {t : Tree} {p : Position} (h : t.has p = true) : t.find p < t.size ∧ t.position (t.find p) = p := by
  simpa only [has, Bool.and_eq_true, decide_eq_true_eq] using h

theorem turn_position (t : Tree) (i : Nat) : (t.position i).turn = .white := rfl

theorem result_turn {p q : Position} {m : Move} (h : p.result m = some q) : q.turn = p.turn.other := by
  simp only [Position.result] at h; split at h
  · cases h
  · cases h; rfl

theorem mem_answers {q r : Position} {g : Bool} : (g, r) ∈ answers q ↔ ∃ a ∈ q.tries, q.result a = some r ∧ q.fresh a = g := by
  simp only [answers, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, r', hr, rfl, rfl⟩; exact ⟨a, ha, hr, rfl⟩
  · rintro ⟨a, ha, hr, rfl⟩; exact ⟨a, ha, r, hr, rfl, rfl⟩

/-- **Theorem 11.** If the memo is true and every line of the list is fine, White wins from each of its positions, although the 50-move rule is played. -/
theorem wins (G : memo.Good) {t : Tree} (ok : ∀ i, i < t.size → t.line memo i = true) :
    ∀ n i c, i < t.size → t.number i < n → c + 2 * t.rest i ≤ 48 → Wins .white (⟨t.position i, c⟩ : Clocked) := by
  intro n
  induction n with
  | zero => intro i c _ h; omega
  | succ n ih =>
    intro i c hi hn hc
    have h := ok i hi
    simp only [line, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, h⟩ := h
    split at h
    · cases h
    rename_i m hm
    split at h
    · cases h
    rename_i q hq
    have lt : c < 100 := by omega
    have mv : (⟨q, if (t.position i).fresh m then 0 else c + 1⟩ : Clocked) ∈ Game.moves (⟨t.position i, c⟩ : Clocked) :=
      Clocked.mem_moves.2 ⟨lt, m, List.mem_of_getElem? hm, hq, rfl⟩
    refine wins_of_move (turn_position t i) mv ?_
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact knowsB_true G (by split <;> omega) h
    have black : q.turn ≠ .white := by rw [result_turn hq, turn_position]; decide
    have lt2 : (if (t.position i).fresh m then 0 else c + 1) < 100 := by split <;> omega
    split at h
    · -- checkmate
      rename_i none
      have nil : Game.moves (⟨q, if (t.position i).fresh m then 0 else c + 1⟩ : Clocked) = [] := by
        apply List.eq_nil_iff_forall_not_mem.2; intro r hr
        obtain ⟨_, a, ha, hr, _⟩ := Clocked.mem_moves.1 hr
        have := mem_answers.2 ⟨a, ha, hr, rfl⟩
        rw [List.isEmpty_iff.1 none] at this; cases this
      refine wins_of_all black (fun r hr => by rw [nil] at hr; cases hr) (Or.inr ?_)
      show (q.board.inCheck q.turn && (decide (_ < 100) || _)) = true
      rw [h, decide_eq_true lt2]; rfl
    · rename_i some
      simp only [List.all_eq_true] at h
      refine wins_of_all black (fun r hr => ?_) (Or.inl fun e => ?_)
      · obtain ⟨_, a, ha, hr, hk⟩ := Clocked.mem_moves.1 hr
        obtain ⟨r, k⟩ := r
        simp only at hr hk
        have := h _ (mem_answers.2 ⟨a, ha, hr, rfl⟩)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        rcases this with w | ⟨⟨hs, less⟩, clock⟩
        · exact knowsW_true G (by rw [hk]; split <;> (try split) <;> omega) w
        · obtain ⟨hj, e⟩ := has_spec hs
          have small : t.rest (t.find r) ≤ 23 := by
            have := ok _ hj
            simp only [line, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
          have w := ih (t.find r) k hj (by omega) (by
            rw [hk]
            by_cases g : q.fresh a = true
            · rw [ite_eq_left g]; omega
            · rw [ite_eq_right g]
              by_cases f : (t.position i).fresh m = true
              · rw [ite_eq_left f]; omega
              · rw [ite_eq_right f]
                rcases clock with (c | c) | c
                · exact absurd c f
                · exact absurd c g
                · omega)
          rw [e] at w; exact w
      · obtain ⟨⟨g, r⟩, hr⟩ := List.exists_mem_of_ne_nil _ (fun e => some (List.isEmpty_iff.2 e))
        obtain ⟨a, ha, hr, _⟩ := mem_answers.1 hr
        have : (⟨r, if q.fresh a then 0 else (if (t.position i).fresh m then 0 else c + 1) + 1⟩ : Clocked) ∈ Game.moves (⟨q, if (t.position i).fresh m then 0 else c + 1⟩ : Clocked) :=
          Clocked.mem_moves.2 ⟨lt2, a, ha, hr, rfl⟩
        rw [e] at this; cases this

/-! ## Reading a list from a text

As in `Proof/Load.lean`, a line is two numbers: which move to play, and how many more rounds. The positions turn up again in the same order.
Nothing has to be proven about this part. -/

/-- What a line leads to and the solver doesn't know: these positions need lines of their own. -/
private def leads (memo : Memo) (r : Room) (c : Nat) (play : UInt8) : List Nat :=
  let p := decode r .white c
  match p.tries[play.toNat]? with
  | none => []
  | some m => match p.result m with
    | none => []
    | some q => if memo.knowsB q then [] else
      (answers q).filterMap fun (_, x) => if memo.knowsW x then none else some (encode r x)

def load (memo : Memo) (room : Room) (starts : List Nat) (text : String) : Tree := Id.run do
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
  let mut done := 0
  while done < min codes.size n do
    let size := min 40000 (min codes.size n - done)
    let part := codes.extract done (done + size)
    let first := done
    let share := size / 8 + 1
    let tasks := (List.range 8).map fun k => Task.spawn fun _ =>
      (Array.range (min share (size - k * share))).map fun i =>
        leads memo room (part.getD (k * share + i) 0) (given.get! (2 * (first + k * share + i)))
    for t in tasks do
      for l in t.get do
        for c in l do
          unless index.contains c do
            index := index.insert c codes.size
            codes := codes.push c
    done := done + size
  return { room, codes, plays, left, index }

/-- Is every line fine? -/
def fine (memo : Memo) (t : Tree) : Bool := Book.allBelow t.size 8 (t.line memo)

end Tree

/-- Pawn structures from a text: how many white pawns, how many black ones, whether there is a queen, where a knight stands still (0: nowhere, 1: a1), and the pawns' squares. -/
def readMen (text : String) : List Men := Id.run do
  let d := numbers text
  let mut all : Array Men := #[]
  let mut i := 0
  while i + 3 < d.size do
    let a := (d.get! i).toNat; let b := (d.get! (i + 1)).toNat; let q := d.get! (i + 2); let n := (d.get! (i + 3)).toNat
    let set (from_ many : Nat) : UInt64 := (List.range many).foldl (fun x j => x ||| ((1 : UInt64) <<< (d.get! (from_ + j)).toUInt64)) 0
    all := all.push { W := set (i + 4) a, B := set (i + 4 + a) b, S := if n = 0 then 0 else (1 : UInt64) <<< (n - 1).toUInt64, queen := q ≠ 0 }
    i := i + 4 + a + b
  return all.toList

/-- Does the list show that White wins all of these? `men` are the structures in which the solver has to take over, `P` is its plan. -/
def listWins (tasks : Nat) (P : Plan) (men text : String) (l : List Start) : Bool :=
  let memo := solveAll tasks P (readMen men)
  let room := (l.head?.map fun s => s.pos.room).getD ⟨2, 3⟩
  let t := Tree.load memo room (l.map fun s => encode room s.pos) text
  t.fine memo && l.all fun s => t.has s.pos

/-- **Theorem 12.** If it says so, White wins all of them, although the 50-move rule is played. -/
theorem listWins_true {tasks : Nat} {P : Plan} {men text : String} {l : List Start} (h : listWins tasks P men text l = true) :
    ∀ s ∈ l, Wins .white (⟨s.pos, 0⟩ : Clocked) := by
  intro s hs
  simp only [listWins, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hj, e⟩ := Tree.has_spec (h.2 s hs)
  have ok := Book.allBelow_spec (by decide) h.1
  have small := ok _ hj
  simp only [Tree.line, Bool.and_eq_true, decide_eq_true_eq] at small
  have w := Tree.wins (solveAll_good tasks P (readMen men)) ok _ _ 0 hj (Nat.lt_succ_self _) (by omega)
  rw [e] at w; exact w

end Solve
